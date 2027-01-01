#!/usr/bin/env python3
"""`ci_local_persistence.sh fetch` downloads from GitHub over many connections."""

from __future__ import annotations

import hashlib
import http.server
import io
import json
import os
import re
import subprocess
import tempfile
import threading
import unittest
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = "lean-workspace-build"
TOKEN = "test-token"


class FakeGitHub(http.server.ThreadingHTTPServer):
    """The artifact API, and a storage host that answers range requests."""

    def __init__(self, archive: bytes, digest: str, *, ranges: bool = True) -> None:
        super().__init__(("127.0.0.1", 0), Handler)
        self.archive, self.digest, self.ranges = archive, digest, ranges
        self.lock = threading.Lock()
        self.range_requests = 0
        self.storage_saw_token = False
        self.url = f"http://127.0.0.1:{self.server_port}"

    def handle_error(self, *args) -> None:
        """The client may hang up first: no traceback in the test log."""


class Handler(http.server.BaseHTTPRequestHandler):
    server: FakeGitHub

    def log_message(self, *args) -> None:
        pass

    def reply(self, status: int, body: bytes = b"", **headers: str) -> None:
        self.send_response(status)
        for key, value in headers.items():
            self.send_header(key, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        srv = self.server
        authorized = self.headers.get("Authorization") == f"Bearer {TOKEN}"
        if self.path.startswith("/storage"):
            with srv.lock:
                srv.range_requests += 1
                first = srv.range_requests == 1
                srv.storage_saw_token |= "Authorization" in self.headers
            if not srv.ranges:
                return self.reply(200, srv.archive)
            start, end = map(int, re.fullmatch(r"bytes=(\d+)-(\d+)", self.headers["Range"]).groups())
            body = srv.archive[start:end + 1]
            if first:  # a connection that breaks halfway must be resumed
                self.send_response(206)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body[:len(body) // 2])
                self.close_connection = True
                return None
            return self.reply(206, body)
        if not authorized:
            return self.reply(403)
        if self.path.startswith("/repos/o/r/actions/runs/7/artifacts"):
            entry = {"name": NAME, "expired": False, "size_in_bytes": len(srv.archive), "digest": srv.digest}
            # The older upload of an earlier attempt must not be chosen.
            return self.reply(200, json.dumps({"artifacts": [
                dict(entry, id=1, digest="sha256:old"), dict(entry, id=2)]}).encode())
        if self.path == "/repos/o/r/actions/artifacts/2/zip":
            return self.reply(302, Location=f"{srv.url}/storage?sig=secret")
        return self.reply(404)


class FetchGitHubArtifactTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.work = self.tmp / "work"
        self.work.mkdir()
        # Random content: several 8 MB ranges, whatever the compression.
        content = self.tmp / "content"
        content.mkdir()
        self.payload = os.urandom(20 * 1024 * 1024)
        (content / "payload.bin").write_bytes(self.payload)
        tarball = self.tmp / f"{NAME}.tar.zst"
        subprocess.run(["tar", "-I", "zstd", "-cf", str(tarball), "-C", str(content), "."], check=True)
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as bundle:
            bundle.write(tarball, tarball.name)
        self.archive = buffer.getvalue()

    def fetch(self, *, token: str | None = TOKEN, digest: str | None = None, ranges: bool = True,
              cas_miss: bool = False):
        server = FakeGitHub(self.archive, digest or f"sha256:{hashlib.sha256(self.archive).hexdigest()}",
                            ranges=ranges)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        env = dict(os.environ, GITHUB_API_URL=server.url, GITHUB_REPOSITORY="o/r",
                   VERITY_CI_HUB_ENV=str(self.tmp / "absent.env"), VERITY_CI_CAS_ARTIFACTS="0",
                   VERITY_CI_ARTIFACT_ROOT=str(self.tmp / "store"), RUNNER_TEMP=str(self.tmp / "runner"))
        env.pop("VERITY_CI_ACTIONS_TOKEN", None)
        if token is not None:
            env["VERITY_CI_ACTIONS_TOKEN"] = token
        if cas_miss:
            shim = self.tmp / "turbo-lean"
            shim.write_text('#!/bin/sh\n[ "$4" != "" ] && exit 1\nexit 0\n')
            shim.chmod(0o755)
            env.update(VERITY_CI_CAS_ARTIFACTS="1", TURBO_LEAN=str(shim), GITHUB_EVENT_NAME="push")
        result = subprocess.run(
            ["bash", str(ROOT / "scripts" / "ci_local_persistence.sh"), "fetch", "--run-id", "7", "--name", NAME],
            cwd=self.work, env=env, capture_output=True, text=True)
        self.assertNotIn("sig=secret", result.stdout + result.stderr)
        # Nothing stays behind, neither in the local store nor in the temporary directory.
        self.assertFalse((self.tmp / "store" / "7" / NAME).exists())
        self.assertFalse((self.tmp / "runner" / "verity-ci-github-artifact" / "7" / NAME).exists())
        return server, result

    def assert_falls_back(self, result: subprocess.CompletedProcess) -> None:
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertEqual(list(self.work.iterdir()), [])

    def test_restores_the_newest_artifact_over_ranges(self) -> None:
        server, result = self.fetch()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.work / "payload.bin").read_bytes(), self.payload)
        self.assertEqual([p.name for p in self.work.iterdir()], ["payload.bin"])
        self.assertEqual(server.range_requests, 4)  # three ranges, one of them resumed
        self.assertFalse(server.storage_saw_token)

    def test_cas_miss_leaves_no_directory_behind(self) -> None:
        """The next consumer on the host must try GitHub too, not wait for a local producer."""
        server, result = self.fetch(cas_miss=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(server.range_requests, 4)

    def test_without_token_github_is_not_asked(self) -> None:
        server, result = self.fetch(token=None)
        self.assert_falls_back(result)
        self.assertEqual(server.range_requests, 0)

    def test_refused_token_falls_back(self) -> None:
        self.assert_falls_back(self.fetch(token="wrong")[1])

    def test_wrong_digest_falls_back(self) -> None:
        result = self.fetch(digest="sha256:" + "0" * 64)[1]
        self.assert_falls_back(result)
        self.assertIn("digest mismatch", result.stderr)

    def test_storage_without_ranges_falls_back(self) -> None:
        self.assert_falls_back(self.fetch(ranges=False)[1])


if __name__ == "__main__":
    unittest.main()
