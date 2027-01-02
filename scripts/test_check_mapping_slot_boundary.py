#!/usr/bin/env python3
from __future__ import annotations

import io
import sys
import tempfile
import textwrap
import unittest
from contextlib import redirect_stderr
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import check_mapping_slot_boundary
import property_utils


class MappingSlotBoundaryTests(unittest.TestCase):
    def test_comment_decoys_do_not_satisfy_required_markers(self) -> None:
        with tempfile.TemporaryDirectory(dir=property_utils.ROOT) as tmpdir:
            root = Path(tmpdir)
            proofs = root / "Compiler" / "Proofs"
            (proofs / "IRGeneration").mkdir(parents=True)

            mapping_slot = proofs / "MappingSlot.lean"
            ir = proofs / "IRGeneration" / "IRInterpreter.lean"
            trust = root / "TRUST_ASSUMPTIONS.md"

            mapping_slot.write_text(
                textwrap.dedent(
                    """
                    -- def activeMappingSlotBackend : MappingSlotBackend := .keccak
                    -- def activeMappingSlotBackendIsEvmFaithful : Bool := true
                    -- def abiEncodeMappingSlot (
                    -- def solidityMappingSlot (
                    -- | .keccak => solidityMappingSlot baseSlot key
                    -- def abstractLoadMappingEntry
                    -- | .keccak => storage (solidityMappingSlot baseSlot key)
                    -- def abstractStoreMappingEntry
                    -- | .keccak =>
                    -- s = solidityMappingSlot baseSlot key, mappings)
                    """
                ),
                encoding="utf-8",
            )
            ir.write_text(
                "import Compiler.Proofs.MappingSlot\n"
                "def x := Compiler.Proofs.abstractStoreStorageOrMapping\n"
                "def y := Compiler.Proofs.abstractStoreMappingEntry\n",
                encoding="utf-8",
            )
            trust.write_text(
                "activeMappingSlotBackend = .keccak\nffi.KEC\n",
                encoding="utf-8",
            )

            old_root = check_mapping_slot_boundary.ROOT
            old_proofs = check_mapping_slot_boundary.PROOFS_DIR
            old_mapping_slot = check_mapping_slot_boundary.MAPPING_SLOT_FILE
            old_trust = check_mapping_slot_boundary.TRUST_ASSUMPTIONS_FILE
            old_allowed = check_mapping_slot_boundary.ALLOWED_MAPPING_ENCODING_IMPORTERS
            old_required = check_mapping_slot_boundary.REQUIRED_ABSTRACTION_IMPORTS
            old_forbidden = check_mapping_slot_boundary.LEGACY_SYMBOL_FORBIDDEN_FILES
            old_ir = check_mapping_slot_boundary.IR_INTERPRETER_FILE
            check_mapping_slot_boundary.ROOT = root
            check_mapping_slot_boundary.PROOFS_DIR = proofs
            check_mapping_slot_boundary.MAPPING_SLOT_FILE = mapping_slot
            check_mapping_slot_boundary.TRUST_ASSUMPTIONS_FILE = trust
            check_mapping_slot_boundary.ALLOWED_MAPPING_ENCODING_IMPORTERS = set()
            check_mapping_slot_boundary.REQUIRED_ABSTRACTION_IMPORTS = {ir}
            check_mapping_slot_boundary.LEGACY_SYMBOL_FORBIDDEN_FILES = {ir}
            check_mapping_slot_boundary.IR_INTERPRETER_FILE = ir
            try:
                stderr = io.StringIO()
                with redirect_stderr(stderr):
                    rc = check_mapping_slot_boundary.main()
                self.assertEqual(rc, 1)
                err = stderr.getvalue()
                self.assertIn("expected explicit active backend marker", err)
                self.assertIn("missing `abiEncodeMappingSlot` helper", err)
            finally:
                check_mapping_slot_boundary.ROOT = old_root
                check_mapping_slot_boundary.PROOFS_DIR = old_proofs
                check_mapping_slot_boundary.MAPPING_SLOT_FILE = old_mapping_slot
                check_mapping_slot_boundary.TRUST_ASSUMPTIONS_FILE = old_trust
                check_mapping_slot_boundary.ALLOWED_MAPPING_ENCODING_IMPORTERS = old_allowed
                check_mapping_slot_boundary.REQUIRED_ABSTRACTION_IMPORTS = old_required
                check_mapping_slot_boundary.LEGACY_SYMBOL_FORBIDDEN_FILES = old_forbidden
                check_mapping_slot_boundary.IR_INTERPRETER_FILE = old_ir

    def test_import_patterns_accept_module_system_forms(self) -> None:
        patterns = {
            "Compiler.Proofs.MappingSlot": check_mapping_slot_boundary.IMPORT_MAPPING_SLOT_RE,
            "Compiler.Proofs.MappingEncoding":
                check_mapping_slot_boundary.IMPORT_MAPPING_ENCODING_RE,
        }
        prefixes = ("import", "public import", "meta import", "public meta import", "import all")
        for module, pattern in patterns.items():
            for prefix in prefixes:
                with self.subTest(module=module, prefix=prefix):
                    self.assertIsNotNone(pattern.search(f"module\n\n{prefix} {module}\n"))
                    self.assertIsNone(pattern.search(f"module\n\n{prefix} {module}Extra\n"))


if __name__ == "__main__":
    unittest.main()
