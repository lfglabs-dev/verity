#!/usr/bin/env python3
"""Tests for scripts/solidity_import_smoke_cache.py (hermetic SolidityImportSmoke cache)."""
from __future__ import annotations

import os
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import solidity_import_smoke_cache as sisc


class SmokeCacheHarness:
    """A fake project root plus a fake `turbo-lean` binary and CAS store."""

    def __init__(self, tmp: Path) -> None:
        self.root = tmp / "project"
        self.root.mkdir()
        self.store = tmp / "cas-store"
        self.store.mkdir()
        self.log = tmp / "cas-calls.log"
        self.shim_dir = tmp / "shim"
        self.shim_dir.mkdir()
        self.shim = self.shim_dir / "turbo-lean"
        self.shim.write_text(
            "#!/usr/bin/env bash\n"
            'cmd="$1"; sub="$2"; shift 2\n'
            f'echo "$cmd $sub $*" >> "{self.log}"\n'
            'for arg in "$@"; do [ "$arg" = "--help" ] && exit 0; done\n'
            'key=""; out=""; path=""\n'
            'while [ "$#" -gt 0 ]; do\n'
            '  case "$1" in\n'
            '    --key) key="$2"; shift 2 ;;\n'
            '    --out) out="$2"; shift 2 ;;\n'
            '    --keep) shift 2 ;;\n'
            '    *) path="$1"; shift ;;\n'
            '  esac\n'
            'done\n'
            f'entry="{self.store}/${{key}}"\n'
            'if [ "$cmd $sub" = "cache artifact-push" ]; then\n'
            '  cp -f "$path" "$entry" || exit 1\n'
            '  exit 0\n'
            'fi\n'
            'if [ "$cmd $sub" = "cache artifact-pull" ]; then\n'
            '  [ -f "$entry" ] || exit 1\n'
            '  mkdir -p "$(dirname "$out")"\n'
            '  cp -f "$entry" "$out" || exit 1\n'
            '  exit 0\n'
            'fi\n'
            'exit 1\n',
            encoding="utf-8",
        )
        self.shim.chmod(self.shim.stat().st_mode | stat.S_IEXEC)

    def seed_project(self) -> None:
        files = {
            "lean-toolchain": "leanprover/lean4:v4.37.1\n",
            "lake-manifest.json": '{"packagesDir": ".lake/packages", "packages": []}\n',
            "lakefile.lean": "import Lake\n",
            "scripts/setup_solc_import.py": "print('solc')\n",
            "Compiler/SolidityImport/Import.lean": "import Compiler.SolidityImport.Abis\n",
            "Compiler/SolidityImport/Abis.lean": "def x := 1\n",
            "Contracts/SolidityImportSmoke/AbiCoverageChecks.lean": "def y := 2\n",
            "Contracts/SolidityImportSmoke/remapping-fixtures/link.sol": "contract C {}\n",
            "Verity/Core.lean": "import Verity.Core.Uint256\n",
            "Verity/Core/Uint256.lean": "theorem t : True := trivial\n",
            "Compiler/MainTest.lean": "def z := 3\n",
        }
        for rel, content in files.items():
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")

    def run(self, *args: str, github_output: Path | None = None) -> subprocess.CompletedProcess:
        env = dict(os.environ, TURBO_LEAN=str(self.shim))
        env.pop("GITHUB_OUTPUT", None)
        if github_output is not None:
            env["GITHUB_OUTPUT"] = str(github_output)
        return subprocess.run(
            [sys.executable, str(SCRIPTS / "solidity_import_smoke_cache.py"), *args,
             "--root", str(self.root)],
            capture_output=True, text=True, env=env,
        )


class SolidityImportSmokeCacheTests(unittest.TestCase):
    # One changed-content case per digest input family.
    DIGEST_INPUT_CASES = [
        ("lean-toolchain", "leanprover/lean4:v4.38.0\n"),
        ("lakefile.lean", "import Lake\nimport Bulky\n"),
        ("scripts/setup_solc_import.py", "print('solc2')\n"),
        ("Compiler/SolidityImport/Import.lean", "-- changed\n"),
        ("Contracts/SolidityImportSmoke/AbiCoverageChecks.lean", "def y := 3\n"),
        ("Verity/Core.lean", "-- changed core root\n"),
        ("Verity/Core/Uint256.lean", "-- changed core\n"),
        ("Compiler/MainTest.lean", "-- changed compiler\n"),
    ]

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.harness = SmokeCacheHarness(Path(self._tmp.name))
        self.harness.seed_project()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_digest_is_deterministic_and_complete(self) -> None:
        first = sisc.input_digest(self.harness.root)
        second = sisc.input_digest(self.harness.root)
        self.assertEqual(first, second)
        result = self.harness.run("digest")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), first)

    def test_digest_changes_with_each_input_family(self) -> None:
        baseline = sisc.input_digest(self.harness.root)
        originals = {
            rel: (self.harness.root / rel).read_text(encoding="utf-8")
            for rel, _ in self.DIGEST_INPUT_CASES
        }
        for rel, content in self.DIGEST_INPUT_CASES:
            with self.subTest(input=rel):
                (self.harness.root / rel).write_text(content, encoding="utf-8")
                self.assertNotEqual(sisc.input_digest(self.harness.root), baseline)
                (self.harness.root / rel).write_text(originals[rel], encoding="utf-8")
        self.assertEqual(sisc.input_digest(self.harness.root), baseline)

    def test_digest_ignores_olean_outputs_and_new_unrelated_files(self) -> None:
        baseline = sisc.input_digest(self.harness.root)
        stale = self.harness.root / "Contracts/SolidityImportSmoke/AbiCoverageChecks.olean"
        stale.write_bytes(b"\x07stale")
        docs = self.harness.root / "docs"
        docs.mkdir(exist_ok=True)
        (docs / "index.md").write_text("docs do not matter\n", encoding="utf-8")
        self.assertEqual(sisc.input_digest(self.harness.root), baseline)

    def test_digest_hashes_symlink_targets(self) -> None:
        baseline = sisc.input_digest(self.harness.root)
        link = self.harness.root / "Contracts/SolidityImportSmoke/remapping-fixtures/alias.sol"
        link.symlink_to("link.sol")
        with_link = sisc.input_digest(self.harness.root)
        self.assertNotEqual(with_link, baseline)
        # Re-pointing the symlink (same path, different target) changes the digest.
        link.unlink()
        link.symlink_to("../AbiCoverageChecks.lean")
        self.assertNotEqual(sisc.input_digest(self.harness.root), with_link)

    def test_save_packs_exact_paths_and_pushes_with_keep_5(self) -> None:
        smoke = self.harness.root / ".lake/build/lib/lean/Contracts/SolidityImportSmoke"
        smoke.mkdir(parents=True)
        (smoke / "AbiCoverageChecks.olean").write_bytes(b"olean-bytes")
        ir = self.harness.root / ".lake/build/ir/Contracts/SolidityImportSmoke"
        ir.mkdir(parents=True)
        (ir / "AbiCoverageChecks.c").write_text("int main() { return 0; }\n", encoding="utf-8")
        digest = sisc.input_digest(self.harness.root)
        result = self.harness.run("save")
        self.assertEqual(result.returncode, 0, result.stderr)
        log = self.harness.log.read_text()
        self.assertIn(f"artifact-push --key {sisc.cache_key(digest)}", log)
        self.assertIn("--keep 5", log)
        payload = (self.harness.store / sisc.cache_key(digest)).read_bytes()
        with tempfile.TemporaryDirectory() as unpacked:
            tar_path = Path(unpacked) / "payload.tar.zst"
            tar_path.write_bytes(payload)
            listing = subprocess.run(
                ["tar", "-I", "zstd", "-tf", str(tar_path)], capture_output=True, text=True, check=True
            )
            names = listing.stdout.split()
        self.assertIn(".lake/build/lib/lean/Contracts/SolidityImportSmoke/AbiCoverageChecks.olean", names)
        self.assertIn(".lake/build/ir/Contracts/SolidityImportSmoke/AbiCoverageChecks.c", names)
        # The packing archive is transient: no stray .tar.zst in the worktree.
        self.assertFalse(list(self.harness.root.glob(".lake/*.tar.zst")))

    def test_save_fails_without_build_outputs(self) -> None:
        result = self.harness.run("save")
        self.assertEqual(result.returncode, 1)
        self.assertIn("no SolidityImportSmoke build outputs", result.stderr)

    def test_restore_extracts_smoke_outputs_on_digest_hit(self) -> None:
        smoke = self.harness.root / ".lake/build/lib/lean/Contracts/SolidityImportSmoke"
        smoke.mkdir(parents=True)
        (smoke / "AbiCoverageChecks.olean").write_bytes(b"olean-bytes")
        digest = sisc.input_digest(self.harness.root)
        self.assertEqual(self.harness.run("save").returncode, 0)
        # A cold consumer: same inputs, no build outputs.
        consumer_root = self.harness.root
        shutil.rmtree(consumer_root / ".lake")
        output = Path(self._tmp.name) / "github-output"
        self.assertEqual(self.harness.run("restore", github_output=output).returncode, 0)
        self.assertEqual(output.read_text(encoding="utf-8"), "cache-hit=true\n")
        self.assertTrue((consumer_root / ".lake/build/lib/lean/Contracts/SolidityImportSmoke/AbiCoverageChecks.olean").is_file())
        log = self.harness.log.read_text()
        self.assertIn(f"artifact-pull --key {sisc.cache_key(digest)}", log)
        # restore is itself transient: no stray .tar.zst in the worktree.
        self.assertFalse(list(consumer_root.glob(".lake/*.tar.zst")))

    def test_restore_exits_zero_on_digest_miss(self) -> None:
        # A normal cache miss is not an error: the CI step that runs restore
        # just builds the smoke targets, so exit 0 must not raise a red
        # "Process completed with exit code 1" annotation in GitHub Actions.
        output = Path(self._tmp.name) / "github-output"
        result = self.harness.run("restore", github_output=output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(output.exists(), "a miss must not report cache-hit")
        self.assertIn("SolidityImportSmoke cache miss", result.stdout)
        self.assertIn("; building it", result.stdout)

    def test_graceful_noop_without_artifact_support(self) -> None:
        with patch.object(sisc, "supports", return_value=False):
            self.assertEqual(sisc.restore(self.harness.root, "turbo-lean"), 0)
            self.assertEqual(sisc.save(self.harness.root, "turbo-lean"), 0)


if __name__ == "__main__":
    unittest.main()
