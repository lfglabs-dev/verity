"""Mutation tests for bounded non-bumping Yul scratch-base call inputs."""
import argparse, os, subprocess, sys, tempfile
from pathlib import Path
from solidity_differential.engine import HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot
IMPORT = 'Compiler/SolidityImport/Import.lean'
MODULES = ('Compiler.SolidityImport.Import', 'Compiler.SolidityImport.Differential', 'Compiler.SolidityImport.SequenceRunner', 'Compiler.SolidityImport.CallResponderMocks', 'Compiler.Codegen', 'Compiler.Yul.PrettyPrint')
MUTANTS = {
    'import-yul-scratch-call-input-offset': (IMPORT, '      let addrExpr :=\n        if off == 0 then Expr.localVar sb.binding else .add (.localVar sb.binding) (.literal off)\n      return some (addrExpr, .literal size)', '      return some (Expr.localVar sb.binding, .literal size)', 'runtime', None),
    'import-yul-scratch-call-input-written-guard': (IMPORT, '      unless (List.range size).all (fun b => sb.writtenBytes.testBit (off + b)) do', '      unless true do', 'admission', 'unwritten-gap'),
    'import-yul-scratch-call-input-bound-guard': (IMPORT, '      unless size ≤ yulScratchBaseMaxBytes && off + size ≤ yulScratchBaseMaxBytes do\n        failAt callNode s!"Yul scratch {fname} input range', '      unless true do\n        failAt callNode s!"Yul scratch {fname} input range', 'admission', 'oob-offset-zero'),
    'import-yul-scratch-call-input-dirty-fp-guard': (IMPORT, '      if envNow.arenaState.yulFreePointerDirty then\n        failAt callNode s!"Yul scratch {fname} cannot use', '      if false then\n        failAt callNode s!"Yul scratch {fname} cannot use', 'admission', 'dirty-fp-after'),
    'import-yul-scratch-call-input-out-pos-guard': (IMPORT, '      | 1, some (addrExpr, _) => pure { pre := #[], expr := addrExpr }', '      | 1, some (addrExpr, _) | 3, some (addrExpr, _) => pure { pre := #[], expr := addrExpr }', 'admission', 'ptr-as-out-zero'),
    'import-yul-scratch-call-input-saw-call-exit': (IMPORT, '      unless sb.sawKeccak || sb.sawRevert || sb.sawCall do', '      unless true do', 'admission', 'sibling-no-call'),
}
def run_check(d, args, out):
    env = {**os.environ, 'PYTHONPATH': str(d / 'scripts') + os.pathsep + os.environ.get('PYTHONPATH', '')}
    res = subprocess.run([sys.executable, '-m', 'solidity_differential.check_yul_scratch_call_input', *args, '--output', str(out)], cwd=d, env=env, text=True, capture_output=True, timeout=1800)
    out.with_suffix('.log').write_text(res.stdout + res.stderr); return res.returncode, res.stdout + res.stderr
def main():
    p = argparse.ArgumentParser(description=__doc__); p.add_argument('--only'); p.add_argument('--output', type=Path); a = p.parse_args()
    selected = [a.only] if a.only else list(MUTANTS)
    if a.only and a.only not in MUTANTS: raise HarnessError(f'no mutants matched --only {a.only}')
    for name in selected:
        if (Path.cwd() / MUTANTS[name][0]).read_text().count(MUTANTS[name][1]) != 1: raise HarnessError(f'{name}: nonunique anchor')
    output = (a.output.resolve() if a.output else Path(tempfile.mkdtemp(prefix='yul-scratch-call-in-mut-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True); reports = []
    for name in selected:
        rel, before, after, kind, case = MUTANTS[name]; d = output / name; snapshot(d)
        try:
            command(['lake', 'build', *MODULES], cwd=d, timeout=3600, log=d / 'baseline-build.log')
            cargs = ['--profile', 'oracle', '--transactions', '32', '--shrink-attempts', '20'] if kind == 'runtime' else ['--rejections', '--only', case]
            bc, bl = run_check(d, cargs, d / '.lake/baseline')
            if bc != 0 or (kind == 'runtime' and not (d / '.lake/baseline/summary.json').exists()): raise HarnessError(f'{name}: baseline failed\n{bl[-1500:]}')
            (d / rel).write_text((d / rel).read_text().replace(before, after, 1))
            command(['lake', 'build', *MODULES], cwd=d, timeout=3600, log=d / 'build.log')
            mc, ml = run_check(d, cargs, d / '.lake/mutated')
            if kind == 'runtime' and (mc != 1 or not (d / '.lake/mutated/divergence.json').exists()):
                raise HarnessError(f'{name}: {"mutation survived" if mc == 0 else "no differential verdict"}\n{ml[-1500:]}')
            if kind != 'runtime' and (mc == 0 or f'{case}: expected exact located rejection' not in ml):
                raise HarnessError(f'{name}: guard removal escaped {case}\n{ml[-1500:]}')
        finally: release(d)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True, 'baselinePassed': True, 'path': rel}); print(f'{name}: detected', flush=True)
    write_json(output / 'complete.json', {'exit': 0, 'selected': selected, 'results': reports}); print(output)
if __name__ == '__main__': sys.exit(main())
