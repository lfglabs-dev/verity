"""Admission-guard mutants and located rejections for memory-writing struct-mapping inner keys."""
import argparse, subprocess, tempfile
from pathlib import Path
from solidity_differential.engine import HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

IMPORT = 'Compiler/SolidityImport/Import.lean'
DIAG = 'effectful inner mapping key requires outer key capture'
FIXTURE = Path('Contracts/SolidityImportSmoke/StructMappingMemoryKeySequence.sol')
BLOCK = (
    '          let memoryKeyAdmissible :=\n            outerKeysImmutable &&\n'
    '              !statefulCallIn indexExpression env &&\n              !nonInternalCallIn indexExpression env &&\n'
    '              !assignmentIn baseExpression &&\n              !statefulCallIn baseExpression env &&\n'
    '              !nonInternalCallIn baseExpression env &&\n'
    '              !memoryWriteOrderHazard baseExpression indexExpression env'
)
REJECTIONS = {
    'assign-inner': ('rejAssignInner(uint256)', 'UnaryOperation', 'k++'),
    'writable-local-outer': ('rejWritableLocalOuter(uint256,address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
    'reassigned-ptr': ('rejReassignedPtr(bool,address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
    'mem-struct-outer': ('rejMemStructOuter(uint256)', 'FunctionCall', '_bumpCfg(c)'),
    'mem-alloc-outer': ('rejMemAllocOuter(uint256,address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
    'stateful-inner': ('rejStatefulInner(address)', 'FunctionCall', '_statefulKey(a)'),
    'interface-inner': ('rejInterfaceInner(address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(IPeekOracle(o).who(), 0, 1, 0)'),
    'assign-outer': ('rejAssignOuter(uint256,address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
    'stateful-outer': ('rejStatefulOuter(address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
    'interface-outer': ('rejInterfaceOuter(address,address)', 'FunctionCall', 'LedgerKeyLib.packedPartial(a, 0, 1, 0)'),
}
MUTANTS = {
    'import-struct-map-memkey-outer-mutable-guard': (IMPORT, BLOCK, BLOCK.replace('outerKeysImmutable', 'true', 1), 'writable-local-outer'),
    'import-struct-map-memkey-inner-stateful-guard': (IMPORT, BLOCK, BLOCK.replace('!statefulCallIn indexExpression env', 'true', 1), 'stateful-inner'),
    'import-struct-map-memkey-inner-external-guard': (IMPORT, BLOCK, BLOCK.replace('!nonInternalCallIn indexExpression env', 'true', 1), 'interface-inner'),
    'import-struct-map-memkey-outer-assign-guard': (IMPORT, BLOCK, BLOCK.replace('!assignmentIn baseExpression', 'true', 1), 'assign-outer'),
    'import-struct-map-memkey-outer-stateful-guard': (IMPORT, BLOCK, BLOCK.replace('!statefulCallIn baseExpression env', 'true', 1), 'stateful-outer'),
    'import-struct-map-memkey-outer-external-guard': (IMPORT, BLOCK, BLOCK.replace('!nonInternalCallIn baseExpression env', 'true', 1), 'interface-outer'),
    'import-struct-map-memkey-hazard-guard': (IMPORT, BLOCK, BLOCK.replace('!memoryWriteOrderHazard baseExpression indexExpression env', 'true', 1), 'mem-alloc-outer'),
}

def check_rejection(cwd: Path, case: str, out_dir: Path) -> tuple[bool, str]:
    sig, node, marker = REJECTIONS[case]
    src = (cwd / FIXTURE).read_text()
    idx = src.index(marker, src.index(f'function {sig.split("(")[0]}'))
    line, col = src.count('\n', 0, idx) + 1, idx - src.rfind('\n', 0, idx)
    out_dir.mkdir(parents=True, exist_ok=True)
    drv, olean = out_dir / f'{case}.lean', out_dir / f'{case}.olean'
    olean.unlink(missing_ok=True)
    drv.write_text(
        'import Compiler.SolidityImport.Import\n'
        'solidity_import checked from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"\n'
        '  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }\n'
        f'  contract StructMappingMemoryKeyRejections function {sig}\n')
    res = subprocess.run(['lake', 'env', 'lean', str(drv), '-o', str(olean)], cwd=cwd, text=True, capture_output=True, timeout=900)
    log = res.stdout + res.stderr
    (out_dir / f'{case}.log').write_text(log)
    needle = f'{FIXTURE.name}:{line}:{col}: {node}: [solidity-import:unsupported] {DIAG}'
    return (res.returncode != 0 and not olean.exists() and needle in log), log

def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--only'); ap.add_argument('--rejections-only', action='store_true'); ap.add_argument('--output', type=Path)
    args = ap.parse_args(); root = Path.cwd(); Path('.lake').mkdir(exist_ok=True)
    out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='smmk-mut-', dir='.lake')).resolve())
    out.mkdir(parents=True, exist_ok=True)
    if args.rejections_only:
        for case in REJECTIONS:
            ok, log = check_rejection(root, case, out / 'rejections')
            if not ok: raise HarnessError(f'{case}: expected located rejection\n{log[-1200:]}')
            print(f'pass struct-mapping-memory-key-{case}', flush=True)
        print(out); return
    selected = [args.only] if args.only else list(MUTANTS)
    if any(m not in MUTANTS for m in selected) or (root / IMPORT).read_text().count(BLOCK) != 1:
        raise HarnessError(f'invalid selection or nonunique anchor: {selected}')
    results = []
    for name in selected:
        rel, before, after, case = MUTANTS[name]; work = out / name; snapshot(work)
        try:
            command(['lake', 'build', 'Compiler.SolidityImport.Import'], cwd=work, timeout=1800, log=work / 'base-build.log')
            ok, log = check_rejection(work, case, work / '.lake/base')
            if not ok: raise HarnessError(f'{name}: baseline rejection {case} failed\n{log[-1200:]}')
            (work / rel).write_text((work / rel).read_text().replace(before, after, 1))
            command(['lake', 'build', 'Compiler.SolidityImport.Import'], cwd=work, timeout=1800, log=work / 'mut-build.log')
            if check_rejection(work, case, work / '.lake/mut')[0]:
                raise HarnessError(f'{name}: guard mutant survived on {case}')
        finally:
            release(work)
        results.append({'mutant': name, 'status': 'detected', 'detected': True, 'baselinePassed': True, 'case': case})
        print(f'{name}: detected ({case})', flush=True)
    write_json(out / 'complete.json', {'exit': 0, 'selected': selected, 'results': results}); print(out)

if __name__ == '__main__':
    main()
