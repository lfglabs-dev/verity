#!/usr/bin/env python3
"""Unit tests for scripts/setup_solc_import.py and cross-file solc pin sync."""

from __future__ import annotations

import hashlib
import io
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import setup_solc_import
from solidity_differential.mutations import copy_compilers

REPO = SCRIPT_DIR.parent


class _FakeResponse(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.close()
        return False


class SetupSolcImportTests(unittest.TestCase):
    def test_releases_match_importer_and_docs(self):
        import_lean = (REPO / "Compiler/SolidityImport/Import.lean").read_text(encoding="utf-8")
        block = import_lean[
            import_lean.index("private def solcReleases") : import_lean.index(
                "private def resolveSolcRelease"
            )
        ]
        lean_versions = re.findall(r'longVersion := "([^"]+)"', block)
        self.assertEqual(
            lean_versions,
            [entry["long_version"] for entry in setup_solc_import.RELEASES.values()],
        )

        for short_ver, entry in setup_solc_import.RELEASES.items():
            long_ver = entry["long_version"]
            self.assertTrue(long_ver.startswith(short_ver + "+commit."))
            self.assertEqual(entry["binary_name"], f"solc-{short_ver}")
            section = block[block.index(f'longVersion := "{long_ver}"') :]
            section = section[: section.index("supportsViaIR")]
            lean_shas = re.findall(r'"([0-9a-f]{64})"', section)
            self.assertEqual(
                lean_shas,
                [entry["sha256"]["linux-amd64"], entry["sha256"]["macosx-amd64"]],
            )

        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)
            destination = source / "snapshot"
            for entry in setup_solc_import.RELEASES.values():
                (source / entry["binary_name"]).write_text(entry["long_version"])
            copy_compilers(source, destination)
            for entry in setup_solc_import.RELEASES.values():
                self.assertEqual((destination / entry["binary_name"]).read_text(), entry["long_version"])

        trust_md = (REPO / "docs/TRUST_ASSUMPTIONS.md").read_text(encoding="utf-8")
        matrix_md = (REPO / "docs/SOLIDITY_IMPORT_COMPILER_MATRIX.md").read_text(
            encoding="utf-8"
        )
        for entry in setup_solc_import.RELEASES.values():
            self.assertIn(f"`{entry['long_version']}`", trust_md)
            self.assertIn(f"| `{entry['long_version']}` |", matrix_md)

    def test_install_verifies_sha256_and_writes_executable(self):
        payload = b"synthetic-solc-0830-binary"
        digest = hashlib.sha256(payload).hexdigest()
        fake_releases = {
            "0.8.30": {
                "binary_name": "solc-0.8.30",
                "long_version": "0.8.30+commit.73712a01",
                "sha256": {"linux-amd64": digest, "macosx-amd64": digest},
            }
        }
        list_json = json.dumps(
            {
                "builds": [
                    {
                        "path": "solc-linux-amd64-v0.8.30+commit.73712a01",
                        "longVersion": "0.8.30+commit.73712a01",
                        "sha256": "0x" + digest,
                    }
                ]
            }
        ).encode("utf-8")

        def fake_urlopen(request, timeout=60):
            if request.full_url.endswith("/list.json"):
                return _FakeResponse(list_json)
            return _FakeResponse(payload)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dest = root / ".lake/solidity-import/solc-0.8.30"
            with patch.object(setup_solc_import, "ROOT", root), patch.dict(
                setup_solc_import.RELEASES, fake_releases, clear=True
            ), patch("urllib.request.urlopen", side_effect=fake_urlopen), patch.object(
                setup_solc_import, "host_platform", return_value="linux-amd64"
            ), patch.object(
                sys, "argv", ["setup_solc_import.py", "--version", "0.8.30"]
            ):
                self.assertEqual(setup_solc_import.main(), 0)
            self.assertEqual(dest.read_bytes(), payload)

    def test_install_rejects_list_or_binary_sha256_mismatch(self):
        good = b"expected-binary"
        good_sha = hashlib.sha256(good).hexdigest()
        bad = b"tampered-binary"
        bad_sha = hashlib.sha256(bad).hexdigest()
        fake_releases = {
            "0.8.30": {
                "binary_name": "solc-0.8.30",
                "long_version": "0.8.30+commit.73712a01",
                "sha256": {"linux-amd64": good_sha},
            }
        }

        def list_mismatch_urlopen(request, timeout=60):
            return _FakeResponse(
                json.dumps(
                    {
                        "builds": [
                            {
                                "path": "solc-linux-amd64-v0.8.30+commit.73712a01",
                                "longVersion": "0.8.30+commit.73712a01",
                                "sha256": "0x" + bad_sha,
                            }
                        ]
                    }
                ).encode("utf-8")
            )

        def binary_mismatch_urlopen(request, timeout=60):
            if request.full_url.endswith("/list.json"):
                return _FakeResponse(
                    json.dumps(
                        {
                            "builds": [
                                {
                                    "path": "solc-linux-amd64-v0.8.30+commit.73712a01",
                                    "longVersion": "0.8.30+commit.73712a01",
                                    "sha256": "0x" + good_sha,
                                }
                            ]
                        }
                    ).encode("utf-8")
                )
            return _FakeResponse(bad)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dest = root / "solc-0.8.30"
            with patch.object(setup_solc_import, "ROOT", root), patch.dict(
                setup_solc_import.RELEASES, fake_releases, clear=True
            ):
                with patch("urllib.request.urlopen", side_effect=list_mismatch_urlopen):
                    with self.assertRaisesRegex(RuntimeError, "list.json SHA-256"):
                        setup_solc_import.install("0.8.30", "linux-amd64", dest)
                self.assertFalse(dest.exists())
                with patch("urllib.request.urlopen", side_effect=binary_mismatch_urlopen):
                    with self.assertRaisesRegex(RuntimeError, "downloaded SHA-256"):
                        setup_solc_import.install("0.8.30", "linux-amd64", dest)
                self.assertFalse(dest.exists())


if __name__ == "__main__":
    unittest.main()
