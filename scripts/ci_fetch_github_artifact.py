#!/usr/bin/env python3
"""Download an artifact of a workflow run from GitHub over many connections.

`actions/download-artifact` uses one connection. Some rented runner hosts have a
lossy route to GitHub's storage, which holds one connection near 1 MB/s (11 min
for an 800 MB workspace), while 32 connections together reach 17 MB/s there and
100 MB/s on ordinary hosts.

The archive is checked against the SHA-256 digest GitHub recorded at upload.
Any failure exits nonzero, and the caller uses `actions/download-artifact`.
Needs GITHUB_REPOSITORY and a token with `actions: read` in
VERITY_CI_ACTIONS_TOKEN.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import http.client
import json
import os
import shutil
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

CONNECTIONS = 32
CHUNK_BYTES = 8 * 1024 * 1024
ATTEMPTS = 4
READ_TIMEOUT_SECS = 30


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def api_request(path: str, token: str) -> urllib.request.Request:
    base = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    return urllib.request.Request(
        f"{base}/repos/{os.environ['GITHUB_REPOSITORY']}/{path}",
        headers={"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"},
    )


def find_artifact(run_id: str, name: str, token: str) -> dict:
    query = urllib.parse.urlencode({"name": name, "per_page": 100})
    request = api_request(f"actions/runs/{run_id}/artifacts?{query}", token)
    with urllib.request.urlopen(request, timeout=READ_TIMEOUT_SECS) as response:
        artifacts = json.load(response)["artifacts"]
    artifacts = [a for a in artifacts if a["name"] == name and not a["expired"]]
    if not artifacts:
        raise RuntimeError(f"run {run_id} has no artifact '{name}'")
    # A re-run may upload the same name again: the newest one counts.
    return max(artifacts, key=lambda a: a["id"])


def signed_url(artifact_id: int, token: str) -> str:
    """The short-lived storage URL; the token itself never goes to the storage host."""
    opener = urllib.request.build_opener(NoRedirect)
    try:
        opener.open(api_request(f"actions/artifacts/{artifact_id}/zip", token),
                    timeout=READ_TIMEOUT_SECS).close()
    except urllib.error.HTTPError as error:
        if error.code == 302 and error.headers.get("Location"):
            return error.headers["Location"]
        raise RuntimeError(f"no download URL for artifact {artifact_id}: HTTP {error.code}") from None
    raise RuntimeError(f"no download URL for artifact {artifact_id}")


def download_chunk(url: str, fd: int, start: int, end: int, deadline: float) -> None:
    """Write bytes [start, end) of `url` at the same offset of `fd`."""
    offset = start
    for attempt in range(1, ATTEMPTS + 1):
        try:
            request = urllib.request.Request(url, headers={"Range": f"bytes={offset}-{end - 1}"})
            with urllib.request.urlopen(request, timeout=READ_TIMEOUT_SECS) as response:
                if response.status != 206:
                    raise RuntimeError(f"storage ignored the range request: HTTP {response.status}")
                while offset < end:
                    if time.monotonic() > deadline:
                        raise TimeoutError("download deadline passed")
                    # read1: one receive at a time, so a trickle cannot outlast the deadline.
                    data = response.read1(min(1 << 20, end - offset))
                    if not data:
                        raise OSError("connection closed early")
                    os.pwrite(fd, data, offset)
                    offset += len(data)
            return
        except (OSError, http.client.HTTPException):
            if attempt == ATTEMPTS or time.monotonic() > deadline:
                raise
            time.sleep(attempt)


def download(url: str, size: int, path: Path, deadline: float) -> None:
    with open(path, "wb") as out, concurrent.futures.ThreadPoolExecutor(CONNECTIONS) as pool:
        out.truncate(size)
        chunks = [
            pool.submit(download_chunk, url, out.fileno(), start, min(start + CHUNK_BYTES, size), deadline)
            for start in range(0, size, CHUNK_BYTES)
        ]
        try:
            for chunk in concurrent.futures.as_completed(chunks):
                chunk.result()
        except BaseException:
            pool.shutdown(wait=False, cancel_futures=True)
            raise


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        while data := stream.read(1 << 20):
            digest.update(data)
    return f"sha256:{digest.hexdigest()}"


def fetch(run_id: str, name: str, out: Path, token: str, timeout: float) -> None:
    started = time.monotonic()
    artifact = find_artifact(run_id, name, token)
    size = artifact["size_in_bytes"]
    if not artifact.get("digest"):
        raise RuntimeError("GitHub recorded no digest for this artifact")
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    archive = out / ".artifact.zip"
    download(signed_url(artifact["id"], token), size, archive, started + timeout)
    if sha256(archive) != artifact["digest"]:
        raise RuntimeError("digest mismatch")
    with zipfile.ZipFile(archive) as bundle:
        bundle.extractall(out)
    archive.unlink()
    print(f"Downloaded artifact '{name}' ({size / 1e6:.0f} MB) from GitHub "
          f"in {time.monotonic() - started:.0f}s")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--out", required=True, type=Path, help="directory to create with the content")
    parser.add_argument("--timeout", type=float, default=300, help="seconds for the whole download")
    args = parser.parse_args()
    try:
        fetch(args.run_id, args.name, args.out, os.environ["VERITY_CI_ACTIONS_TOKEN"], args.timeout)
    except Exception as error:  # every failure has the same answer: the action's download
        shutil.rmtree(args.out, ignore_errors=True)
        # Never print the signed URL: it grants access to the artifact.
        print(f"::warning::Parallel download of '{args.name}' failed "
              f"({type(error).__name__}: {error}); using actions/download-artifact", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
