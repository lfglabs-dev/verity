"""Compile actual importer/Denote mutants in isolated source/cache snapshots."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from .engine import ROOT, WORKSPACE, MUTANT_BUILD_TIMEOUT, HarnessError, command, write_json

MUTANTS = {
    "import-legacy-root-checked": ("Compiler/SolidityImport/Import.lean", 'legacyWrapping := legacy, unchecked := legacy', 'legacyWrapping := legacy, unchecked := false'),
    "import-legacy-helper-checked": ("Compiler/SolidityImport/Import.lean", 'legacyWrapping := legacy, unchecked := legacy', 'legacyWrapping := false, unchecked := legacy'),
    "import-helper-scalar-mutable-snapshot": ("Compiler/SolidityImport/Import.lean", 'calleeMayWriteMemory at_ body (← get) then', 'false && calleeMayWriteMemory at_ body (← get) then'),
    "import-helper-scalar-snapshot-super": ("Compiler/SolidityImport/Import.lean", 'own != blockId body || memoryWriteIn body env ||', 'own != blockId body || memoryWriteIn at_ env ||'),
    "import-helper-scalar-snapshot-modifier": ("Compiler/SolidityImport/Import.lean", '((field? fn "modifiers").map (memoryWriteIn · env)).getD false', 'false'),
    "import-legacy-asm-clean-param": ("Compiler/SolidityImport/Import.lean", 'let word := if strictAbi then rawWord else\n              cleanScalarWord (paramTypeToSolidityString ty) rawWord', 'let word := rawWord'),
    "import-legacy-bytes-v1-decoder": ("Compiler/SolidityImport/Import.lean", 'AbiLowering.legacyBytesMemoryHead cb.memoryPointer', 'AbiLowering.bytesMemoryHead cb.memoryPointer'),
    "import-legacy-bytes-offset-bound": ("Compiler/SolidityImport/AbiLowering.lean", 'guard (.le (.localVar offsetBinding) (.literal (2^32)))', 'guard (.le (.localVar offsetBinding) (.literal (2^256 - 1)))'),
    "import-legacy-bytes-tail-bound": ("Compiler/SolidityImport/AbiLowering.lean", 'guard (.le (.add (.localVar dataBinding) length) .calldatasize)', 'guard (.le (.add (.localVar dataBinding) length) (.add .calldatasize (.literal 1)))'),
    "import-legacy-bytes-padding": ("Compiler/SolidityImport/AbiLowering.lean", '  , .mstore (.add data length) (.literal 0) ]', '  ]'),
    "import-legacy-type-bound-max": ("Compiler/SolidityImport/Import.lean", '    let bound := if member == "max" then 2 ^ bits - 1 else 0', '    let bound := if member == "max" then 2 ^ bits - 2 else 0'),
    "import-legacy-type-bound-min": ("Compiler/SolidityImport/Import.lean", '    let bound := if member == "max" then 2 ^ bits - 1 else 0', '    let bound := if member == "max" then 2 ^ bits - 1 else 1'),
    "import-require-condition": ("Compiler/SolidityImport/Import.lean", 'return condition.pre.push (.require condition.expr value)', 'return condition.pre.push (.require (.literal 1) value)'),
    "denote-require-selector": ("Verity/Core/Model/Denote.lean", '[0x08, 0xc3, 0x79, 0xa0]', '[0x08, 0xc3, 0x79, 0xa1]'),
    "import-custom-require-condition": ("Compiler/SolidityImport/Import.lean", '(.requireError condition.expr name values)', '(.requireError (.literal 1) name values)'),
    "denote-custom-require-selector": ("Verity/Core/Model/Denote.lean", '(wordBytes hash).take 4', '((wordBytes hash).drop 1).take 4'),
    "denote-custom-require-argument": ("Verity/Core/Model/Denote.lean", 'fun pair => wordBytes (customErrorArgWord pair.1 pair.2)', 'fun pair => wordBytes (customErrorArgWord pair.1 pair.2 + 1)'),
    "denote-panic-selector": ("Verity/Core/Model/Denote.lean", '[0x4e, 0x48, 0x7b, 0x71]', '[0x4e, 0x48, 0x7b, 0x70]'),
    "denote-panic-endian": ("Verity/Core/Model/Denote.lean", 'value / 2^(8*(31-i))', 'value / 2^(8*i)'),
    "import-comparison": ("Compiler/SolidityImport/Import.lean", '| "<" =>\n      if isSigned then cmp .slt left right else cmp .lt left right', '| "<" =>\n      if isSigned then cmp .slt left right else cmp .gt left right'),
    "import-field-slot": ("Compiler/SolidityImport/Import.lean", '    | none => .mappingStruct key1 members\'.toList\n  let field : Field := { name, ty, slot := some slot }', '    | none => .mappingStruct key1 members\'.toList\n  let field : Field := { name, ty, slot := some (slot + 1) }'),
    "denote-packed-mask": ("Verity/Core/Model/Denote.lean", '(2 ^ packed.width) - 1', '(2 ^ packed.width) - 2'),
    "denote-storage-read": ("Verity/Core/Model/Denote.lean", '    world.readSlot (wordNormalize slot)\n', '    world.readSlot (wordNormalize (slot + 1))\n'),
}


def snapshot(destination):
    destination.mkdir(parents=True, exist_ok=False)
    paths = command(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT).split("\0")
    for name in paths:
        if not name or not (ROOT / name).is_file():
            continue
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    cache = destination / ".lake"
    cache.mkdir(exist_ok=True)
    (cache / "packages").symlink_to(WORKSPACE / ".lake/packages", target_is_directory=True)
    # Private copy-on-write cache: no hardlinks/symlinks to mutable parent oleans.
    # CI attaches its persistent build cache through a symlink. Copy the target
    # directory, not that link, or mutants overwrite the parent's compiled code.
    build = (WORKSPACE / ".lake/build").resolve(strict=True)
    if sys.platform == "darwin":
        command(["/bin/cp", "-cRL", build, cache / "build"], timeout=300)
    else:
        command(["cp", "-aL", "--reflink=auto", build, cache / "build"], timeout=300)
    (cache / "solidity-import").mkdir()
    for compiler_name in ("solc-0.7.6", "solc-0.8.38", "solc-0.8.35", "solc-0.8.34", "solc-0.8.33", "solc-0.8.30", "solc-0.8.28", "solc-0.8.27", "solc-0.8.26", "solc-0.8.24", "solc-0.8.20", "solc-0.8.19", "solc-0.8.10"):
        compiler_src = WORKSPACE / ".lake/solidity-import" / compiler_name
        if compiler_src.exists():
            shutil.copy2(compiler_src, cache / "solidity-import" / compiler_name)


def release(destination):
    """Drop the private build copy once a mutant is scored; sources, logs and reports stay.

    Without reflinks (ext4) every snapshot is a full copy of `.lake/build`, so
    campaigns otherwise leak ~1.4 GiB per mutant.
    """
    shutil.rmtree(destination / ".lake/build", ignore_errors=True)


def mutation_campaign(output, selected=None):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    from .check_environment_mutations import MUTANTS as CONTEXT_MUTANTS
    from .check_environment_mutations import mutation_campaign as context_campaign
    from .check_storage_mutations import MUTANTS as STORAGE_MUTANTS
    from .check_storage_mutations import mutation_campaign as storage_campaign
    from .check_abi_mutations import MUTANTS as ABI_MUTANTS
    from .check_abi_mutations import mutation_campaign as abi_campaign
    from .check_struct_abi_mutations import MUTANTS as STRUCT_ABI_MUTANTS
    from .check_struct_abi_mutations import mutation_campaign as struct_abi_campaign
    from .check_abi_length_for_mutations import MUTANTS as ARRAY_FOR_MUTANTS
    from .check_abi_length_for_mutations import mutation_campaign as array_for_campaign
    from .check_scalar_array_abi_mutations import MUTANTS as SCALAR_ARRAY_MUTANTS
    from .check_scalar_array_abi_mutations import mutation_campaign as scalar_array_campaign
    from .check_nested_dynamic_struct_abi_mutations import MUTANTS as NESTED_STRUCT_ABI_MUTANTS
    from .check_nested_dynamic_struct_abi_mutations import mutation_campaign as nested_struct_abi_campaign
    from .check_multiple_dynamic_abi_mutations import MUTANTS as MULTIPLE_ABI_MUTANTS
    from .check_multiple_dynamic_abi_mutations import mutation_campaign as multiple_abi_campaign
    for name in selected or [*MUTANTS, *CONTEXT_MUTANTS, *STORAGE_MUTANTS, *ABI_MUTANTS, *STRUCT_ABI_MUTANTS, *SCALAR_ARRAY_MUTANTS, *ARRAY_FOR_MUTANTS, *NESTED_STRUCT_ABI_MUTANTS, *MULTIPLE_ABI_MUTANTS]:
        if name in MULTIPLE_ABI_MUTANTS:
            result = multiple_abi_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in NESTED_STRUCT_ABI_MUTANTS:
            result = nested_struct_abi_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in ARRAY_FOR_MUTANTS:
            result = array_for_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / 'mutation-results.json', reports)
            continue
        if name in SCALAR_ARRAY_MUTANTS:
            result = scalar_array_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in STRUCT_ABI_MUTANTS:
            result = struct_abi_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in ABI_MUTANTS:
            result = abi_campaign(output, [name])
            reports.extend(result['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in STORAGE_MUTANTS:
            storage = storage_campaign(output, [name])
            reports.extend(storage['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        if name in CONTEXT_MUTANTS:
            context = context_campaign(output, [name])
            reports.extend(context['mutants'])
            write_json(output / "mutation-results.json", reports)
            continue
        relative, before, after = MUTANTS[name]
        directory = output / name
        if directory.exists():
            raise HarnessError("mutation output already exists; choose a fresh output: " + str(directory))
        snapshot(directory)
        try:
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError("mutation anchor drifted: " + name)
            config = "differential-require.json" if "require" in name else "differential.json"
            if name == "import-legacy-root-checked":
                config = "differential-legacy-arithmetic.json"
            elif name == "import-legacy-helper-checked":
                config = "differential-legacy-helper.json"
            elif name in ("import-legacy-type-bound-max", "import-legacy-type-bound-min"):
                config = "differential-legacy-type-bounds.json"
            if "custom-require" in name:
                config = "differential-require-custom.json"
            argv = ([sys.executable, "-m", "solidity_differential.check_legacy",
                     "--fixture", "asm-scalars", "--fixtures-only", "--cases", "4",
                     "--output", str(directory / ".lake/campaign")]
                    if name == "import-legacy-asm-clean-param" else
                    [sys.executable, "-m", "solidity_differential.check_legacy",
                     "--bytes-only", "--skip-rejections",
                     "--output", str(directory / ".lake/campaign")]
                    if name.startswith("import-legacy-bytes-") else
                    [sys.executable, "-m", "solidity_differential.check_legacy_memory_structs",
                     str(directory / ".lake/campaign")]
                    if name.startswith("import-helper-scalar-") else
                    [sys.executable, str(directory / "scripts/solidity_import_differential.py"),
                     "--config", str(directory / "Contracts/SolidityImportSmoke" / config),
                     "--output", str(directory / ".lake/campaign"), "--cases", "8"])
            env = {**os.environ, "PYTHONPATH": str(directory / "scripts")}
            def load_report(path):
                data = json.loads(path.read_text()) if path.exists() else {}
                return data[0] if isinstance(data, list) and data else data
            # A pre-existing fixture divergence is not evidence that a mutation was
            # detected. Run the identical inputs in the private snapshot first.
            baseline_argv = [str(directory / ".lake/baseline") if arg == str(directory / ".lake/campaign")
                             else arg for arg in argv]
            baseline = subprocess.run(baseline_argv, cwd=directory, env=env, text=True,
                                      capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
            (directory / "baseline.log").write_text(baseline.stdout + baseline.stderr)
            baseline_report = load_report(directory / ".lake/baseline/results.json")
            if (baseline.returncode != 0 or baseline_report.get("divergences") != [] or
                    baseline_report.get("cases", 0) <= 0):
                raise HarnessError(
                    f"mutation positive control failed: {name} (exit {baseline.returncode}); "
                    f"inspect {directory / 'baseline.log'}\n"
                    + (baseline.stdout + baseline.stderr)[-4000:])
            source.write_text(text.replace(before, after))
            try:
                result = subprocess.run(argv, cwd=directory, env=env, text=True, capture_output=True, timeout=MUTANT_BUILD_TIMEOUT)
                (directory / "mutation.log").write_text(result.stdout + result.stderr)
                report = load_report(directory / ".lake/campaign/results.json")
                if result.returncode == 1 and report.get("divergences"):
                    status = "detected"
                elif result.returncode == 0:
                    status = "survived"
                else:
                    status = "invalid"  # compilation/tool failure does not kill a mutant
            except subprocess.TimeoutExpired:
                status = "invalid"
        finally:
            release(directory)
        reports.append({"mutant": name, "status": status, "path": relative, "output": str(directory)})
        write_json(output / "mutation-results.json", reports)
        print(f"{name}: {status}", flush=True)
    return {"mutants": reports, "divergences": [r for r in reports if r["status"] != "detected"]}
