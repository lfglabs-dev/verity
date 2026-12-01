#!/usr/bin/env python3
"""Unit tests for Lake R2 cache config, CI gating, and verity-import-check (#3042)."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lake_cache_evmyul_mappings import (
    CACHE_MAP_SCHEMA_VERSION,
    read_manifest_rev,
    write_cache_map_jsonl,
)

ROOT = Path(__file__).resolve().parents[1]
LAKE_CACHE_TOML = ROOT / "lake-cache.toml"
VERIFY_YML = ROOT / ".github" / "workflows" / "verify.yml"
IMPORTER_CLI_YML = ROOT / ".github" / "workflows" / "importer-cli-cache.yml"
LAKE_MANIFEST = ROOT / "lake-manifest.json"
IMPORT_CHECK_BIN = ROOT / ".lake" / "build" / "bin" / "verity-import-check"
SOLC_0834 = ROOT / ".lake" / "solidity-import" / "solc-0.8.34"


class LakeCacheConfigTests(unittest.TestCase):
    def test_lake_cache_toml_schema_and_public_r2_endpoints(self) -> None:
        self.assertTrue(LAKE_CACHE_TOML.is_file(), "lake-cache.toml must exist at repo root")
        data = tomllib.loads(LAKE_CACHE_TOML.read_text(encoding="utf-8"))
        cache = data.get("cache", {})
        self.assertEqual(cache.get("defaultService"), "verity")
        self.assertNotIn("defaultUploadService", cache)
        services = cache.get("service", [])
        self.assertIsInstance(services, list)
        verity_services = [s for s in services if s.get("name") == "verity"]
        self.assertEqual(len(verity_services), 1)
        svc = verity_services[0]
        self.assertEqual(svc.get("kind"), "s3")
        self.assertEqual(svc.get("artifactEndpoint"), "https://verity.lfg.rs/a0")
        self.assertEqual(svc.get("revisionEndpoint"), "https://verity.lfg.rs/r0")
        self.assertNotIn("key", svc)

    def test_verify_yml_r2_upload_is_main_push_only_and_non_blocking(self) -> None:
        text = VERIFY_YML.read_text(encoding="utf-8")
        # Extract the R2 upload step block from the build job
        step_match = re.search(
            r"      - name: Upload prebuilt Lake \.olean cache to R2\n(?P<body>(?:        .*\n|\n)+)",
            text,
        )
        self.assertIsNotNone(step_match, "Missing R2 upload step in verify.yml")
        step_body = step_match.group("body")

        # Must run AFTER packaging the workspace tarball so downstream jobs are unaffected
        pkg_idx = text.index("- name: Package prepared Lean workspace build")
        upload_idx = text.index("- name: Upload prebuilt Lake .olean cache to R2")
        self.assertGreater(upload_idx, pkg_idx)

        # Strictly gated to push on refs/heads/main and non-blocking
        self.assertIn("github.event_name == 'push'", step_body)
        self.assertIn("github.ref == 'refs/heads/main'", step_body)
        self.assertIn("continue-on-error: true", step_body)

        # Must guard cleanly when secrets are unset and set exact Lake v4.31.0 env vars
        self.assertIn('if [ -z "${LAKE_CACHE_KEY:-}" ] || [ -z "${LAKE_CACHE_S3_ENDPOINT:-}" ]', step_body)
        self.assertIn("LAKE_ARTIFACT_CACHE=true", step_body)
        self.assertIn("LAKE_RESTORE_ARTIFACTS=true", step_body)
        self.assertIn('LAKE_CACHE_ARTIFACT_ENDPOINT="${endpoint}/a0"', step_body)
        self.assertIn('LAKE_CACHE_REVISION_ENDPOINT="${endpoint}/r0"', step_body)
        self.assertIn("lake cache put", step_body)

        # Secrets must NEVER be referenced anywhere else in verify.yml (zero PR/fork exposure)
        without_step = text[: step_match.start()] + text[step_match.end() :]
        without_comments = "\n".join(
            line for line in without_step.splitlines() if not line.lstrip().startswith("#")
        )
        self.assertNotIn("LAKE_CACHE_KEY", without_comments)
        self.assertNotIn("LAKE_CACHE_S3_ENDPOINT", without_comments)

    def test_importer_cli_workflow_triggers_and_permissions(self) -> None:
        self.assertTrue(IMPORTER_CLI_YML.is_file(), "importer-cli-cache.yml must exist")
        text = IMPORTER_CLI_YML.read_text(encoding="utf-8")

        # Must NEVER trigger on pull_request (0s added to PR CI)
        self.assertNotRegex(text, r"(?m)^  pull_request:")
        self.assertRegex(text, r"(?m)^  push:\n    branches: \[main\]")
        self.assertRegex(text, r"(?m)^  workflow_dispatch:")

        # Required path filters
        for path_glob in (
            "Compiler/SolidityImport/**",
            "Compiler/CompilationModel/**",
            "Compiler/ImportCheckMain.lean",
            "lean-toolchain",
            "lakefile.lean",
            "lake-cache.toml",
            ".github/workflows/importer-cli-cache.yml",
        ):
            self.assertIn(f"'{path_glob}'", text)

        # Least-privilege top-level permissions; contents: write only in publish job
        self.assertRegex(text, r"(?m)^permissions:\n  contents: read")
        self.assertIn("target: linux-x86_64", text)
        self.assertIn("target: darwin-arm64", text)
        self.assertIn("cache-main", text)
        self.assertIn("SHA256SUMS.txt", text)
        self.assertIn('os.environ["GITHUB_SHA"]', text)
        # On-demand --mappings-only build must keep LAKE_CONFIG=./lake-cache.toml set
        self.assertIn("export LAKE_CONFIG=./lake-cache.toml", text)
        # Publish job runs without checkout so it must set GH_REPO and gate dispatch to main
        self.assertIn("GH_REPO: ${{ github.repository }}", text)
        self.assertIn(
            "if: (github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'",
            text,
        )

    def test_evmyul_mappings_helper(self) -> None:
        rev = read_manifest_rev(LAKE_MANIFEST, "evmyul")
        self.assertEqual(len(rev), 40)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            outputs_dir = tmp_path / "outputs" / "evmyul"
            outputs_dir.mkdir(parents=True)
            (outputs_dir / "0121d37612f326d0.json").write_text(
                json.dumps(
                    {
                        "service": None,
                        "schemaVersion": "2026-02-25",
                        "data": {"o": ["abc.olean"], "i": "def.ilean", "c": "ghi.c", "m": False},
                    }
                ),
                encoding="utf-8",
            )
            out_jsonl = tmp_path / "evmyul.jsonl"
            count = write_cache_map_jsonl(outputs_dir, out_jsonl)
            self.assertEqual(count, 1)
            lines = out_jsonl.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 2)
            self.assertEqual(json.loads(lines[0]), CACHE_MAP_SCHEMA_VERSION)
            entry = json.loads(lines[1])
            self.assertEqual(entry[0], "0121d37612f326d0")
            self.assertEqual(entry[1]["o"], ["abc.olean"])

    def test_verity_import_check_cli_end_to_end_and_staleness_warning(self) -> None:
        if not IMPORT_CHECK_BIN.is_file() or not SOLC_0834.is_file():
            self.skipTest("verity-import-check binary or pinned solc not present in this environment")

        ver_proc = subprocess.run(
            [str(IMPORT_CHECK_BIN), "--version"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(ver_proc.returncode, 0, ver_proc.stderr)
        self.assertTrue(ver_proc.stdout.strip().startswith("verity-import-check "))

        env = os.environ.copy()
        env["VERITY_IMPORT_CHECK_BUILD_SHA"] = "0000000000000000000000000000000000000000"
        survey_proc = subprocess.run(
            [
                str(IMPORT_CHECK_BIN),
                str(ROOT / "Contracts" / "SolidityImportSmoke" / "AbiCanonicality.sol"),
                "--json",
            ],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(survey_proc.returncode, 0, survey_proc.stderr + survey_proc.stdout)
        # Staleness warning must be emitted to stderr for mismatched embedded SHA
        self.assertIn("warning: verity-import-check", survey_proc.stderr)
        payload = json.loads(survey_proc.stdout)
        self.assertTrue(payload["allSupported"])
        self.assertGreaterEqual(len(payload["results"]), 1)
        self.assertEqual(payload["results"][0]["status"], "supported")

        # Foundry project directory auto-discovery with remappings.txt (no manual --remapping)
        foundry_proc = subprocess.run(
            [
                str(IMPORT_CHECK_BIN),
                str(ROOT / "Contracts" / "SolidityImportSmoke" / "inferred-remappings"),
                "--json",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(foundry_proc.returncode, 0, foundry_proc.stderr + foundry_proc.stdout)
        foundry_payload = json.loads(foundry_proc.stdout)
        self.assertTrue(foundry_payload["allSupported"])
        self.assertGreaterEqual(len(foundry_payload["results"]), 1)


if __name__ == "__main__":
    unittest.main()
