#!/usr/bin/env python3
"""Tests for generate_evmyullean_fork_audit.py."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import generate_evmyullean_fork_audit as audit


def _manifest(url: str, rev: str, input_rev: str) -> dict[str, object]:
    return {
        "packages": [
            {
                "name": "evmyul",
                "url": url,
                "rev": rev,
                "inputRev": input_rev,
            }
        ]
    }


class ForkAuditValidationTests(unittest.TestCase):
    def test_solidcore_pin_is_scoped_and_checked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bridge = root / audit.FORK_AUDIT["solidcore"]["manifest"]
            bridge.parent.mkdir(parents=True)
            main = root / "lake-manifest.json"
            url = audit.FORK_AUDIT["fork_url"] + ".git"
            tip = audit.FORK_AUDIT["pinned_commit"]
            alt = audit.FORK_AUDIT["solidcore"]["pinned_commit"]
            with patch.object(audit, "ROOT", root), patch.object(audit, "SOLIDCORE_MANIFEST", bridge), \
                 patch.object(audit, "LAKE_MANIFESTS", [main]), patch.object(audit, "EVMYUL_FREE_MANIFESTS", []):
                main.write_text(json.dumps(_manifest(url, tip, tip)))
                bridge.write_text(json.dumps(_manifest(url, alt, alt)))
                audit._validate_audit()
                audit._cross_check_manifest_pin()
                for bad in [_manifest(url, tip, tip), _manifest(url, alt, tip), _manifest(url+"x", alt, alt)]:
                    bridge.write_text(json.dumps(bad))
                    with self.assertRaises(RuntimeError):
                        audit._cross_check_manifest_pin()
                bridge.write_text(json.dumps(_manifest(url, alt, alt)))
                main.write_text(json.dumps(_manifest(url, alt, alt)))
                with self.assertRaises(RuntimeError):
                    audit._cross_check_manifest_pin()

    def test_validate_audit_rejects_unsupported_category(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        fork_audit["commits"][0]["category"] = "unreviewed"
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            with self.assertRaisesRegex(RuntimeError, "unsupported category"):
                audit._validate_audit()

    def test_validate_audit_rejects_semantic_change_without_conformance_fix(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        fork_audit["commits"][0]["semantic_change"] = True
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            with self.assertRaisesRegex(RuntimeError, "must be non-semantic"):
                audit._validate_audit()

    def test_validate_audit_rejects_conformance_fix_without_tests(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        fix = next(c for c in fork_audit["commits"] if c.get("conformance_fix"))
        fix["conformance_fix"]["tests"] = []
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            with self.assertRaisesRegex(RuntimeError, "must be non-semantic"):
                audit._validate_audit()

    def test_validate_audit_accepts_conformance_fix_with_eip_and_tests(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        self.assertTrue(any(c.get("semantic_change") for c in fork_audit["commits"]))
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            audit._validate_audit()

    def test_validate_audit_rejects_conformance_fix_with_unknown_spec(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        fix = next(c for c in fork_audit["commits"] if c.get("conformance_fix", {}).get("spec"))
        fix["conformance_fix"]["spec"] = "Unreviewed-Spec"
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            with self.assertRaisesRegex(RuntimeError, "must be non-semantic"):
                audit._validate_audit()

    def test_validate_audit_requires_pinned_commit_to_match_audited_tip(self) -> None:
        fork_audit = deepcopy(audit.FORK_AUDIT)
        fork_audit["pinned_commit"] = fork_audit["commits"][0]["sha"]
        with patch.object(audit, "FORK_AUDIT", fork_audit):
            with self.assertRaisesRegex(RuntimeError, "must match the audited fork tip"):
                audit._validate_audit()

    def test_cross_check_manifest_pin_checks_all_tracked_manifests(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main_manifest = root / "lake-manifest.json"
            package_manifest = root / "packages" / "verity-compiler" / "lake-manifest.json"
            package_manifest.parent.mkdir(parents=True)
            expected_url = audit.FORK_AUDIT["fork_url"] + ".git"
            expected_rev = audit.FORK_AUDIT["pinned_commit"]
            main_manifest.write_text(
                json.dumps(_manifest(expected_url, expected_rev, expected_rev)),
                encoding="utf-8",
            )
            package_manifest.write_text(
                json.dumps(_manifest(expected_url, "0" * 40, expected_rev)),
                encoding="utf-8",
            )
            with patch.object(audit, "ROOT", root), \
                 patch.object(audit, "LAKE_MANIFESTS", [main_manifest, package_manifest]):
                with self.assertRaisesRegex(RuntimeError, "packages/verity-compiler/lake-manifest.json pins"):
                    audit._cross_check_manifest_pin()

    def test_cross_check_manifest_pin_checks_input_rev(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = root / "lake-manifest.json"
            expected_url = audit.FORK_AUDIT["fork_url"] + ".git"
            expected_rev = audit.FORK_AUDIT["pinned_commit"]
            manifest.write_text(
                json.dumps(_manifest(expected_url, expected_rev, "0" * 40)),
                encoding="utf-8",
            )
            with patch.object(audit, "ROOT", root), \
                 patch.object(audit, "LAKE_MANIFESTS", [manifest]):
                with self.assertRaisesRegex(RuntimeError, "inputRev"):
                    audit._cross_check_manifest_pin()

    def test_cross_check_manifest_pin_rejects_evmyul_in_evmyul_free_package(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            core_manifest = root / "packages" / "verity-core" / "lake-manifest.json"
            core_manifest.parent.mkdir(parents=True)
            expected_url = audit.FORK_AUDIT["fork_url"] + ".git"
            expected_rev = audit.FORK_AUDIT["pinned_commit"]
            core_manifest.write_text(
                json.dumps(_manifest(expected_url, expected_rev, expected_rev)),
                encoding="utf-8",
            )
            with patch.object(audit, "ROOT", root), \
                 patch.object(audit, "LAKE_MANIFESTS", []), \
                 patch.object(audit, "EVMYUL_FREE_MANIFESTS", [core_manifest]):
                with self.assertRaisesRegex(RuntimeError, "evmyul/mathlib-free package"):
                    audit._cross_check_manifest_pin()


if __name__ == "__main__":
    unittest.main()
