#!/usr/bin/env python3
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

import check_contract_structure


class CheckContractStructureDifferentialTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tempdir = tempfile.TemporaryDirectory()
        self.root = Path(self.tempdir.name)
        self.old_root = check_contract_structure.ROOT
        check_contract_structure.ROOT = self.root

        (self.root / "test").mkdir(parents=True, exist_ok=True)

    def tearDown(self) -> None:
        check_contract_structure.ROOT = self.old_root
        self.tempdir.cleanup()

    def test_missing_non_excluded_differential_is_reported(self) -> None:
        issues = check_contract_structure.check_differential_tests(["Counter"])
        self.assertEqual(issues, ["Counter: missing test/DifferentialCounter.t.sol"])

    def test_excluded_contract_missing_differential_is_not_reported(self) -> None:
        issues = check_contract_structure.check_differential_tests(["ReentrancyExample", "CryptoHash", "Vault"])
        self.assertEqual(issues, [])

    def test_existing_differential_file_clears_issue(self) -> None:
        path = self.root / "test" / "DifferentialCounter.t.sol"
        path.write_text("// placeholder", encoding="utf-8")
        issues = check_contract_structure.check_differential_tests(["Counter"])
        self.assertEqual(issues, [])

    def test_erc20_and_erc721_are_now_required(self) -> None:
        issues = check_contract_structure.check_differential_tests(["ERC20", "ERC721"])
        self.assertEqual(
            issues,
            [
                "ERC20: missing test/DifferentialERC20.t.sol",
                "ERC721: missing test/DifferentialERC721.t.sol",
            ],
        )


class CheckContractStructurePropertyTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tempdir = tempfile.TemporaryDirectory()
        self.root = Path(self.tempdir.name)
        self.old_root = check_contract_structure.ROOT
        check_contract_structure.ROOT = self.root

        (self.root / "test").mkdir(parents=True, exist_ok=True)

    def tearDown(self) -> None:
        check_contract_structure.ROOT = self.old_root
        self.tempdir.cleanup()

    def test_missing_non_excluded_property_is_reported(self) -> None:
        issues = check_contract_structure.check_property_tests(["Counter"])
        self.assertEqual(issues, ["Counter: missing test/PropertyCounter.t.sol"])

    def test_excluded_contract_missing_property_is_not_reported(self) -> None:
        issues = check_contract_structure.check_property_tests(["CryptoHash", "ReentrancyRelyGuarantee"])
        self.assertEqual(issues, [])

    def test_existing_property_file_clears_issue(self) -> None:
        path = self.root / "test" / "PropertyCounter.t.sol"
        path.write_text("// placeholder", encoding="utf-8")
        issues = check_contract_structure.check_property_tests(["Counter"])
        self.assertEqual(issues, [])


class CheckContractStructureImportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tempdir = tempfile.TemporaryDirectory()
        self.root = Path(self.tempdir.name)
        self.old_root = check_contract_structure.ROOT
        check_contract_structure.ROOT = self.root

        (self.root / "Contracts").mkdir(parents=True, exist_ok=True)

    def tearDown(self) -> None:
        check_contract_structure.ROOT = self.old_root
        self.tempdir.cleanup()

    def test_check_all_lean_imports_uses_contracts_lean(self) -> None:
        (self.root / "Contracts.lean").write_text(
            "import Contracts.Counter\n",
            encoding="utf-8",
        )
        issues = check_contract_structure.check_all_lean_imports(["Counter"])
        self.assertEqual(issues, [])

    def test_check_all_lean_imports_missing_entry_is_reported(self) -> None:
        (self.root / "Contracts.lean").write_text("", encoding="utf-8")
        issues = check_contract_structure.check_all_lean_imports(["Counter"])
        self.assertEqual(issues, ["Contracts.lean missing: import Contracts.Counter"])

    def test_check_all_lean_imports_exist_reports_missing_module_file(self) -> None:
        (self.root / "Contracts.lean").write_text(
            "import Contracts.Counter\n",
            encoding="utf-8",
        )
        issues = check_contract_structure.check_all_lean_imports_exist()
        self.assertEqual(
            issues,
            ["Contracts.lean imports Contracts.Counter but Contracts/Counter.lean does not exist"],
        )

    def test_module_system_import_forms_are_recognized(self) -> None:
        for prefix in ("public import", "meta import", "public meta import", "import all"):
            with self.subTest(prefix=prefix):
                (self.root / "Contracts.lean").write_text(
                    f"module\n\n{prefix} Contracts.Counter\n", encoding="utf-8"
                )
                self.assertEqual(check_contract_structure.check_all_lean_imports(["Counter"]), [])
                self.assertEqual(
                    check_contract_structure.check_all_lean_imports_exist(),
                    ["Contracts.lean imports Contracts.Counter but "
                     "Contracts/Counter.lean does not exist"],
                )

    def test_block_commented_imports_are_ignored_and_trailing_comments_stripped(self) -> None:
        (self.root / "Contracts.lean").write_text(
            "module\n\n/-\npublic import Contracts.Counter -- example\n-/\n"
            "public import Contracts.Vault -- trailing comment\n",
            encoding="utf-8",
        )
        self.assertEqual(
            check_contract_structure.check_all_lean_imports(["Counter", "Vault"]),
            ["Contracts.lean missing: import Contracts.Counter"],
        )
        self.assertEqual(
            check_contract_structure.check_all_lean_imports_exist(),
            ["Contracts.lean imports Contracts.Vault but Contracts/Vault.lean does not exist"],
        )


if __name__ == "__main__":
    unittest.main()
