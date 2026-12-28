#!/usr/bin/env python3
from __future__ import annotations

import argparse
import io
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import check_yul
import property_utils


class YulChecksTests(unittest.TestCase):
    NATIVE_BODY = """import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanBuiltinSemantics
def evalExpr :=
  Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext
"""

    def _run_boundary_check(self, ir_body: str, extra_body: str | None = None) -> list[str]:
        with tempfile.TemporaryDirectory(dir=property_utils.ROOT) as tmpdir:
            root = Path(tmpdir)
            proofs = root / "Compiler" / "Proofs"
            ir = proofs / "IRGeneration" / "IRInterpreter.lean"
            extra = proofs / "IRGeneration" / "ExtraInterpreter.lean"
            ir.parent.mkdir(parents=True, exist_ok=True)
            extra.parent.mkdir(parents=True, exist_ok=True)

            ir.write_text(ir_body, encoding="utf-8")
            if extra_body is not None:
                extra.write_text(extra_body, encoding="utf-8")

            old_root = check_yul.ROOT
            old_proofs = check_yul.PROOFS_DIR
            old_runtime = check_yul.RUNTIME_INTERPRETERS
            check_yul.ROOT = root
            check_yul.PROOFS_DIR = proofs
            check_yul.RUNTIME_INTERPRETERS = [ir] if extra_body is None else [ir, extra]
            try:
                return check_yul.collect_builtin_boundary_failures()
            finally:
                check_yul.ROOT = old_root
                check_yul.PROOFS_DIR = old_proofs
                check_yul.RUNTIME_INTERPRETERS = old_runtime

    def test_comment_only_decoy_does_not_satisfy_boundary(self) -> None:
        body = """import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanBuiltinSemantics
-- decoy only: Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext
def evalExpr := 0
"""
        failures = self._run_boundary_check(body)
        self.assertTrue(any("missing call" in failure for failure in failures))

    def test_string_literal_decoy_does_not_satisfy_boundary(self) -> None:
        body = """import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanBuiltinSemantics
def evalExpr := "Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext"
"""
        failures = self._run_boundary_check(body)
        self.assertTrue(any("missing call" in failure for failure in failures))

    def test_native_builtin_call_satisfies_boundary(self) -> None:
        body = """import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanBuiltinSemantics
def evalExpr :=
  Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext
"""
        failures = self._run_boundary_check(body)
        self.assertEqual(failures, [])

    def test_module_system_import_forms_satisfy_boundary(self) -> None:
        for prefix in ("public import", "meta import", "public meta import", "import all"):
            with self.subTest(prefix=prefix):
                body = "module\n\n" + self.NATIVE_BODY.replace("import", prefix, 1)
                self.assertEqual(self._run_boundary_check(body), [])

    def test_missing_native_import_is_reported(self) -> None:
        body = self.NATIVE_BODY.split("\n", 1)[1]
        failures = self._run_boundary_check(body)
        self.assertTrue(any("missing import" in failure for failure in failures))

    def test_backend_wrapper_call_no_longer_satisfies_boundary(self) -> None:
        body = """import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanBuiltinSemantics
def evalExpr :=
  Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithNonNativeContext
"""
        failures = self._run_boundary_check(body)
        self.assertTrue(any("missing call" in failure for failure in failures))

    def test_native_ir_interpreter_boundary(self) -> None:
        failures = self._run_boundary_check(self.NATIVE_BODY)
        self.assertEqual(failures, [])

    def test_inline_dispatch_regex_covers_env_builtins(self) -> None:
        self.assertIsNotNone(check_yul.INLINE_DISPATCH_RE.search('func = "address"'))
        self.assertIsNotNone(check_yul.INLINE_DISPATCH_RE.search('func = "timestamp"'))
        self.assertIsNotNone(check_yul.INLINE_DISPATCH_RE.search('func = "number"'))

    def test_run_compilation_checks_reports_same_file_pair_mismatch(self) -> None:
        with tempfile.TemporaryDirectory(dir=property_utils.ROOT) as tmpdir:
            root = Path(tmpdir)
            dir_a = root / "a"
            dir_b = root / "b"
            dir_a.mkdir()
            dir_b.mkdir()
            (dir_a / "One.yul").write_text("{ }", encoding="utf-8")
            (dir_b / "Two.yul").write_text("{ }", encoding="utf-8")

            old_root = check_yul.ROOT
            old_run_solc = check_yul.run_solc
            check_yul.ROOT = root
            check_yul.run_solc = lambda _path, optimize=False: (0, "Binary representation:\n00\n", "")
            try:
                args = argparse.Namespace(
                    dirs=["a"],
                    compare_dirs=None,
                    same_file_pairs=[["a", "b"]],
                    allow_compare_diff_file=None,
                    skip_optimize_check=False,
                )
                failures, checked_files, compare_count = check_yul.run_compilation_checks(args)
            finally:
                check_yul.ROOT = old_root
                check_yul.run_solc = old_run_solc

        self.assertEqual(checked_files, 1)
        self.assertEqual(compare_count, 1)
        self.assertIn(f"{dir_b} missing file present in {dir_a}: One.yul", failures)
        self.assertIn(f"{dir_a} missing file present in {dir_b}: Two.yul", failures)

    def test_run_compilation_checks_defaults_to_artifacts_yul(self) -> None:
        with tempfile.TemporaryDirectory(dir=property_utils.ROOT) as tmpdir:
            root = Path(tmpdir)
            artifacts_yul = root / "artifacts" / "yul"
            artifacts_yul.mkdir(parents=True)
            (artifacts_yul / "One.yul").write_text("{ }", encoding="utf-8")

            old_root = check_yul.ROOT
            old_default_yul_dir = check_yul.DEFAULT_YUL_DIR
            old_run_solc = check_yul.run_solc
            check_yul.ROOT = root
            check_yul.DEFAULT_YUL_DIR = root / "artifacts" / "yul"
            check_yul.run_solc = lambda _path, optimize=False: (0, "Binary representation:\n00\n", "")
            try:
                args = argparse.Namespace(
                    dirs=None,
                    compare_dirs=None,
                    same_file_pairs=None,
                    allow_compare_diff_file=None,
                    skip_optimize_check=False,
                )
                failures, checked_files, compare_count = check_yul.run_compilation_checks(args)
            finally:
                check_yul.ROOT = old_root
                check_yul.DEFAULT_YUL_DIR = old_default_yul_dir
                check_yul.run_solc = old_run_solc

        self.assertEqual(failures, [])
        self.assertEqual(checked_files, 1)
        self.assertEqual(compare_count, 0)

    def test_main_builtin_boundary_only_skips_solc_checks(self) -> None:
        old_collect = check_yul.collect_builtin_boundary_failures
        old_run_compilation = check_yul.run_compilation_checks
        check_yul.collect_builtin_boundary_failures = lambda: []
        called = {"compile": False}

        def _unexpected_compile(_args: argparse.Namespace) -> tuple[list[str], int, int]:
            called["compile"] = True
            return [], 0, 0

        check_yul.run_compilation_checks = _unexpected_compile
        try:
            stdout = io.StringIO()
            with redirect_stdout(stdout):
                check_yul.main(["--builtin-boundary-only"])
        finally:
            check_yul.collect_builtin_boundary_failures = old_collect
            check_yul.run_compilation_checks = old_run_compilation

        self.assertFalse(called["compile"])
        self.assertIn("builtin boundary is enforced", stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
