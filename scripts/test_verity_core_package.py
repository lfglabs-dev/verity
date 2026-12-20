#!/usr/bin/env python3
"""Regression tests for the Mathlib-free `packages/verity-core` subpackage (#3131)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from check_verity_core_package import (
    collect_verity_core_failures,
    find_external_import_chains,
    find_uncovered_local_imports,
)


class VerityCorePackageTests(unittest.TestCase):
    def test_repo_verity_core_package_passes(self) -> None:
        self.assertEqual(collect_verity_core_failures(), [])

    def test_rejects_transitive_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Verity" / "Core").mkdir(parents=True)
            (root / "Verity" / "Core.lean").write_text("import Verity.Core.Helper\n", encoding="utf-8")
            (root / "Verity" / "Core" / "Helper.lean").write_text(
                "import Mathlib.Data.Nat.Basic\n", encoding="utf-8"
            )
            violations = find_external_import_chains(root, ["Verity.Core"])
            self.assertEqual(len(violations), 1)
            ext_mod, chain = violations[0]
            self.assertEqual(ext_mod, "Mathlib.Data.Nat.Basic")
            self.assertEqual(chain, ["Verity.Core", "Verity.Core.Helper", "Mathlib.Data.Nat.Basic"])

    def test_rejects_uncovered_local_import_in_declared_globs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Verity" / "Core").mkdir(parents=True)
            (root / "Verity" / "Core.lean").write_text("import Verity.Core.Address\n", encoding="utf-8")
            (root / "Verity" / "Core" / "Address.lean").write_text("def x : Nat := 1\n", encoding="utf-8")
            missing = find_uncovered_local_imports(root, ["Verity.Core"])
            self.assertEqual(missing, [("Verity.Core", "Verity.Core.Address")])

    def test_rejects_require_missing_default_target_and_non_empty_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "packages" / "verity-core"
            pkg.mkdir(parents=True)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n", encoding="utf-8")
            (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n", encoding="utf-8")
            (root / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "evmyul"}, {"name": "mathlib"}]}),
                encoding="utf-8",
            )
            (pkg / "lakefile.lean").write_text(
                'import Lake\nopen Lake DSL\npackage «verity-core»\nrequire evmyul from git "x"\n',
                encoding="utf-8",
            )
            (pkg / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "evmyul"}]}),
                encoding="utf-8",
            )
            failures = collect_verity_core_failures(root)
            self.assertTrue(any("must not contain `require`" in f for f in failures), failures)
            self.assertTrue(any("must have empty packages list" in f for f in failures), failures)
            self.assertTrue(any("@[default_target]" in f for f in failures), failures)


if __name__ == "__main__":
    unittest.main()
