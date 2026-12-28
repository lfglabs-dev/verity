#!/usr/bin/env python3
"""Tests for check_lean_hygiene.py.

Validates the four hygiene checks using temporary fixture trees:
1. Debug command detection (#eval, #check, #print, #reduce)
2. allowUnsafeReducibility count enforcement
3. Sorry allowlist (per-file caps, unexpected-file detection)
4. native_decide exclusion from proof files
"""
from __future__ import annotations

import io
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import check_lean_hygiene as hygiene


class LineStartsWithCommandTests(unittest.TestCase):
    def test_exact_match(self) -> None:
        self.assertTrue(hygiene.line_starts_with_command("#eval", "#eval"))

    def test_with_argument(self) -> None:
        self.assertTrue(hygiene.line_starts_with_command("#eval Nat", "#eval"))

    def test_leading_whitespace(self) -> None:
        self.assertTrue(hygiene.line_starts_with_command("  #check Nat", "#check"))

    def test_no_match(self) -> None:
        self.assertFalse(hygiene.line_starts_with_command("-- #eval Nat", "#eval"))

    def test_prefix_not_matched(self) -> None:
        self.assertFalse(hygiene.line_starts_with_command("#evaluate", "#eval"))


class HygieneFixtureTestBase(unittest.TestCase):
    """Base class that builds a temporary fixture tree and patches ROOT."""

    def setUp(self) -> None:
        import tempfile

        self._tmpdir_obj = tempfile.TemporaryDirectory()
        self.root = Path(self._tmpdir_obj.name)

        # Proof directories
        (self.root / "Compiler" / "Proofs").mkdir(parents=True)
        (self.root / "Verity" / "Proofs").mkdir(parents=True)
        (self.root / "Contracts").mkdir(parents=True)

        # Default: zero allowUnsafeReducibility (the proof chain no longer
        # has any unsafe-reducibility uses).
        self._unsafe_file = self.root / "Compiler" / "Unsafe.lean"
        self._unsafe_file.write_text(
            "-- no unsafe here\n", encoding="utf-8"
        )

        # Patch ROOT so the script operates on the fixture
        self._root_patcher = patch.object(hygiene, "ROOT", self.root)
        self._root_patcher.start()

    def tearDown(self) -> None:
        self._root_patcher.stop()
        self._tmpdir_obj.cleanup()

    def _run_main(self) -> tuple[int, str]:
        """Run hygiene.main() capturing output. Returns (exit_code, combined_output)."""
        stdout = io.StringIO()
        stderr = io.StringIO()
        try:
            with redirect_stdout(stdout), redirect_stderr(stderr):
                hygiene.main()
            return 0, stdout.getvalue() + stderr.getvalue()
        except SystemExit as e:
            return e.code or 0, stdout.getvalue() + stderr.getvalue()


class DebugCommandTests(HygieneFixtureTestBase):
    """Check 1: debug commands in proof files."""

    def test_eval_in_proof_file_detected(self) -> None:
        proof = self.root / "Compiler" / "Proofs" / "Foo.lean"
        proof.write_text("#eval 42\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("#eval", output)

    def test_check_in_proof_file_detected(self) -> None:
        proof = self.root / "Verity" / "Proofs" / "Bar.lean"
        proof.write_text("#check Nat\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("#check", output)

    def test_debug_in_comment_ignored(self) -> None:
        proof = self.root / "Compiler" / "Proofs" / "Ok.lean"
        proof.write_text("-- #eval 42\ntheorem foo := rfl\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_debug_outside_proof_dirs_ignored(self) -> None:
        non_proof = self.root / "Compiler" / "Debug.lean"
        non_proof.write_text("#eval 42\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_clean_proof_passes(self) -> None:
        proof = self.root / "Compiler" / "Proofs" / "Clean.lean"
        proof.write_text("theorem foo := rfl\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)
        self.assertIn("0 debug commands", output)


class UnsafeReducibilityTests(HygieneFixtureTestBase):
    """Check 2: allowUnsafeReducibility count (expected = 0 after legacy removal)."""

    def test_exactly_zero_passes(self) -> None:
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)
        self.assertIn("0 allowUnsafeReducibility", output)

    def test_one_fails(self) -> None:
        self._unsafe_file.write_text(
            "set_option allowUnsafeReducibility true\n", encoding="utf-8"
        )
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("Expected 0 allowUnsafeReducibility, found 1", output)

    def test_two_fails(self) -> None:
        self._unsafe_file.write_text(
            "set_option allowUnsafeReducibility true\n", encoding="utf-8"
        )
        extra = self.root / "Verity" / "Extra.lean"
        extra.write_text(
            "set_option allowUnsafeReducibility true\n", encoding="utf-8"
        )
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("Expected 0 allowUnsafeReducibility, found 2", output)

    def test_lake_dir_excluded(self) -> None:
        lake = self.root / ".lake" / "packages" / "lib" / "Hack.lean"
        lake.parent.mkdir(parents=True)
        lake.write_text(
            "set_option allowUnsafeReducibility true\n", encoding="utf-8"
        )
        # Still exactly 1 from the base fixture
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)


class SorryAllowlistTests(HygieneFixtureTestBase):
    """Check 3: sorry allowlist enforcement."""

    BRIDGE_PATH = (
        "Compiler/Proofs/YulGeneration/Backends/EvmYulLeanBridgeLemmas.lean"
    )

    # The bridge stack is now sorry-free. Keep a former pinned theorem around
    # so the tests prove old allowlist entries do not silently come back.
    PINNED_THEOREMS: list[str] = []
    FORMER_PINNED_THEOREM = "sar_int256_eq_uint256Sar"

    def _make_bridge_file(self, theorems: list[str]) -> None:
        """Write a bridge lemmas file with sorry'd theorems."""
        bridge = self.root / Path(self.BRIDGE_PATH)
        bridge.parent.mkdir(parents=True, exist_ok=True)
        lines = []
        for thm in theorems:
            lines.append(f"private theorem {thm} (a b : Nat) : True := by")
            lines.append("  sorry")
        bridge.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def _write_bridge_lines(self, lines: list[str]) -> None:
        bridge = self.root / Path(self.BRIDGE_PATH)
        bridge.parent.mkdir(parents=True, exist_ok=True)
        bridge.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def test_sorry_in_pinned_theorems_passes(self) -> None:
        self._make_bridge_file(self.PINNED_THEOREMS)
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)
        self.assertIn("0 sorry", output)

    def test_sorry_in_pinned_theorems_within_cap(self) -> None:
        self._make_bridge_file([])
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)
        self.assertIn("0 sorry", output)

    def test_sorry_exceeding_cap_fails(self) -> None:
        # Pinned + 1 extra theorem should fail as non-pinned, before the cap matters.
        extra = self.PINNED_THEOREMS + ["extra_fake_theorem"]
        self._make_bridge_file(extra)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_duplicate_sorry_in_pinned_theorem_fails_cap(self) -> None:
        duplicate = [self.FORMER_PINNED_THEOREM, self.FORMER_PINNED_THEOREM]
        self._make_bridge_file(duplicate)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_former_pinned_theorem_now_fails(self) -> None:
        self._make_bridge_file([self.FORMER_PINNED_THEOREM])
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_two_sorries_in_one_pinned_theorem_body_fail_even_when_total_matches(self) -> None:
        lines = []
        lines.append(f"private theorem {self.FORMER_PINNED_THEOREM} (a b : Nat) : True := by")
        lines.append("  have h1 : True := by")
        lines.append("    sorry")
        lines.append("  have h2 : True := by")
        lines.append("    sorry")
        lines.append("  exact trivial")
        self._write_bridge_lines(lines)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_sorry_in_non_pinned_theorem_fails(self) -> None:
        # Replace one pinned theorem with an unpinned one
        swapped = ["rogue_theorem_xyz"]
        self._make_bridge_file(swapped)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_sorry_swap_detected(self) -> None:
        # Same count, but one theorem swapped — must fail
        swapped = ["different_sorry_theorem"]
        self._make_bridge_file(swapped)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)

    def test_primed_theorem_name_does_not_match_pinned_base_name(self) -> None:
        primed = [
            "sar_int256_eq_uint256Sar'",
        ]
        self._make_bridge_file(primed)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_sorry_in_non_allowlisted_file_fails(self) -> None:
        rogue = self.root / "Compiler" / "Rogue.lean"
        rogue.write_text("sorry\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_multiple_sorry_tokens_on_one_line_are_counted(self) -> None:
        rogue = self.root / "Compiler" / "Rogue.lean"
        rogue.write_text("theorem bad : True := by sorry; sorry\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("Compiler/Rogue.lean:1:26", output)
        self.assertIn("Compiler/Rogue.lean:1:33", output)

    def test_sorry_in_comment_ignored(self) -> None:
        lean_file = self.root / "Compiler" / "Commented.lean"
        lean_file.write_text("-- sorry this is a comment\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_sorry_in_string_ignored(self) -> None:
        lean_file = self.root / "Compiler" / "Stringy.lean"
        lean_file.write_text('def msg := "sorry not sorry"\n', encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_sorry_in_example_after_pinned_theorem_fails(self) -> None:
        """A sorry in an `example` block must not be attributed to the prior theorem."""
        bridge = self.root / Path(self.BRIDGE_PATH)
        bridge.parent.mkdir(parents=True, exist_ok=True)
        # Write all pinned theorems (at cap of 1), then an example with sorry.
        # The example sorry must NOT be attributed to sar_int256_eq_uint256Sar.
        lines = []
        for thm in self.PINNED_THEOREMS:
            lines.append(f"private theorem {thm} (a b : Nat) : True := by")
            lines.append("  sorry")
        lines.append("")
        lines.append("example : True := by")
        lines.append("  sorry")
        bridge.write_text("\n".join(lines) + "\n", encoding="utf-8")
        rc, output = self._run_main()
        # The example sorry has no enclosing theorem → flagged as unexpected
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted", output)

    def test_sorry_in_abbrev_after_pinned_theorem_fails(self) -> None:
        """A sorry in an `abbrev` block must not be attributed to the prior theorem."""
        bridge = self.root / Path(self.BRIDGE_PATH)
        bridge.parent.mkdir(parents=True, exist_ok=True)
        lines = []
        for thm in self.PINNED_THEOREMS[:-1]:
            lines.append(f"private theorem {thm} (a b : Nat) : True := by")
            lines.append("  sorry")
        lines.append("")
        lines.append(f"private theorem {self.FORMER_PINNED_THEOREM} (a b : Nat) : True := by")
        lines.append("  exact trivial")
        lines.append("")
        lines.append("abbrev helper : True := by")
        lines.append("  sorry")
        bridge.write_text("\n".join(lines) + "\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted", output)

    def test_sorry_in_local_def_after_pinned_theorem_fails(self) -> None:
        """A sorry in a top-level `local def` must not be attributed to a prior theorem."""
        lines = []
        for thm in self.PINNED_THEOREMS[:-1]:
            lines.append(f"private theorem {thm} (a b : Nat) : True := by")
            lines.append("  sorry")
        lines.append("")
        lines.append(f"private theorem {self.FORMER_PINNED_THEOREM} (a b : Nat) : True := by")
        lines.append("  exact trivial")
        lines.append("")
        lines.append("local def helper : True := by")
        lines.append("  sorry")
        self._write_bridge_lines(lines)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted", output)

    def test_sorry_in_local_theorem_is_own_non_pinned_theorem(self) -> None:
        """A `local theorem` with sorry should be recognized as its own theorem."""
        lines = []
        lines.append("local theorem rogue_local_theorem : True := by")
        lines.append("  sorry")
        self._write_bridge_lines(lines)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_indented_local_theorem_inside_former_pinned_theorem_fails(self) -> None:
        """An indented local helper theorem now belongs to a non-pinned theorem."""
        lines = []
        lines.append(f"private theorem {self.FORMER_PINNED_THEOREM} (a b : Nat) : True := by")
        lines.append("  local theorem helper : True := by")
        lines.append("    sorry")
        lines.append("  exact helper")
        self._write_bridge_lines(lines)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted files", output)

    def test_sorry_in_def_named_like_pinned_theorem_fails(self) -> None:
        """A pinned name is allowed only on theorem/lemma declarations, not defs."""
        lines = []
        for thm in self.PINNED_THEOREMS[:-1]:
            lines.append(f"private theorem {thm} (a b : Nat) : True := by")
            lines.append("  sorry")
        lines.append("")
        lines.append(f"private def {self.FORMER_PINNED_THEOREM} : True := by")
        lines.append("  sorry")
        self._write_bridge_lines(lines)
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("non-allowlisted", output)

    def test_no_sorry_passes(self) -> None:
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)
        self.assertIn("0 sorry", output)

    def test_lake_sorry_excluded(self) -> None:
        lake = self.root / ".lake" / "packages" / "lib" / "Oops.lean"
        lake.parent.mkdir(parents=True)
        lake.write_text("sorry\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_union_axioms_fixture_sorry_excluded_only_there(self) -> None:
        fixture = (
            self.root
            / "scripts"
            / ".assurance_fixtures"
            / "UnionAxiomsFixture"
            / "NativeAndAttrs.lean"
        )
        fixture.parent.mkdir(parents=True, exist_ok=True)
        fixture.write_text("theorem thmSorry : False := by sorry\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

        sibling = self.root / "scripts" / "OtherScript.lean"
        sibling.write_text("theorem bad : False := by sorry\n", encoding="utf-8")
        rc2, output2 = self._run_main()
        self.assertNotEqual(rc2, 0)
        self.assertIn("scripts/OtherScript.lean", output2)


class NativeDecideTests(HygieneFixtureTestBase):
    """Check 4: native_decide anywhere in Verity/, Compiler/ or Contracts/."""

    def test_native_decide_in_proof_detected(self) -> None:
        proof = self.root / "Compiler" / "Proofs" / "Theorem.lean"
        proof.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)

    def test_native_decide_in_test_file_detected(self) -> None:
        test = self.root / "Compiler" / "Proofs" / "FooTest.lean"
        test.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)

    def test_native_decide_in_profile_file_detected(self) -> None:
        profile = self.root / "Compiler" / "Proofs" / "BarProfile.lean"
        profile.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)

    def test_native_decide_in_smoke_file_detected(self) -> None:
        smoke = self.root / "Contracts" / "Smoke" / "BarSmoke.lean"
        smoke.parent.mkdir(parents=True, exist_ok=True)
        smoke.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)

    def test_native_decide_outside_proof_dirs_detected(self) -> None:
        lib = self.root / "Compiler" / "Lib.lean"
        lib.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)

    def test_native_decide_in_verity_core_detected(self) -> None:
        core = self.root / "Verity" / "Core" / "Word.lean"
        core.parent.mkdir(parents=True, exist_ok=True)
        core.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("Verity/Core/Word.lean:1", output)

    def test_native_decide_in_comment_or_string_ignored(self) -> None:
        lib = self.root / "Compiler" / "Lib.lean"
        lib.write_text(
            '-- no native_decide here\ndef s := "native_decide"\n', encoding="utf-8"
        )
        rc, output = self._run_main()
        self.assertEqual(rc, 0, output)

    def test_native_decide_in_contracts_detected(self) -> None:
        contract = self.root / "Contracts" / "ERC20.lean"
        contract.write_text("theorem foo := by native_decide\n", encoding="utf-8")
        rc, output = self._run_main()
        self.assertNotEqual(rc, 0)
        self.assertIn("native_decide", output)


if __name__ == "__main__":
    unittest.main()
