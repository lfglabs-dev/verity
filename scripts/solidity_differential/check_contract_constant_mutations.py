"""Contract-constant (#3265) importer mutants in isolated source/cache snapshots.

A runtime mutant must survive an unmodified positive control and then make the
`check_contract_constant` A/B/C replay diverge. A mutant that fails to build is invalid,
never detected.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from solidity_differential.engine import HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

IMPORT = 'Compiler/SolidityImport/Import.lean'
# name: (file, anchor, replacement)
MUTANTS = {
    # A contract-typed constant read as an identifier lowers to the zero address instead of
    # its initializer: calls through it hit an account without code.
    'import-contract-constant-address': (IMPORT,
        '            declared.startsWith "contract " do\n'
        '          failAt j s!"unsupported numeric constant type {declared}"\n'
        '        modify fun e => { e with constantStack := n :: e.constantStack }\n'
        '        let rawValue ← lowerExpr initializer\n',
        '            declared.startsWith "contract " do\n'
        '          failAt j s!"unsupported numeric constant type {declared}"\n'
        '        modify fun e => { e with constantStack := n :: e.constantStack }\n'
        '        let rawValue ← lowerExpr initializer\n'
        '        let rawValue := if declared.startsWith "contract " then\n'
        '          { rawValue with expr := .literal 0 } else rawValue\n'),
}
MODULES = ['Compiler.SolidityImport.Import', 'Compiler.SolidityImport.Differential',
           'Compiler.SolidityImport.SequenceRunner', 'Compiler.SolidityImport.StaticOracleMocks',
           'Compiler.Codegen', 'Compiler.Yul.PrettyPrint']


def runtime(directory, output):
    environment = dict(os.environ)
    environment['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + environment.get('PYTHONPATH', '')
    argv = [sys.executable, '-m', 'solidity_differential.check_contract_constant',
            '--transactions', '32', '--seed', '3265', '--shrink-attempts', '40', '--output', str(output)]
    result = subprocess.run(argv, cwd=directory, env=environment, text=True,
                            capture_output=True, timeout=10800)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    if result.returncode == 0 and (output / 'summary.json').exists():
        return 0
    if result.returncode == 1 and (output / 'divergence.json').exists():
        return 1
    raise HarnessError(f'no differential verdict; tool failure is not detection: {output.with_suffix(".log")}')


def mutation_campaign(output, selected=None):
    root = Path.cwd()
    for name in selected or MUTANTS:
        relative, before, _ = MUTANTS[name]
        if (root / relative).read_text().count(before) != 1:
            raise HarnessError(f'{name}: mutation anchor must occur exactly once in {relative}')
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        relative, before, after = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            command(['lake', 'build', *MODULES], cwd=directory, timeout=3600, log=directory / 'baseline-build.log')
            if runtime(directory, directory / '.lake/baseline'):
                raise HarnessError(f'{name}: unmodified positive control failed')
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique mutation anchor')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', *MODULES], cwd=directory, timeout=3600, log=directory / 'build.log')
            campaign = directory / '.lake/mutated'
            if runtime(directory, campaign) == 0:
                raise HarnessError(f'{name}: mutation survived')
            entry = {'divergence': json.loads((campaign / 'divergence.json').read_text()),
                     'campaign': str(campaign)}
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                        'baselinePassed': True, 'path': relative, **entry})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected', flush=True)
    return {'mutants': reports, 'divergences': []}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    selected = None
    if args.only:
        selected = [name for name in MUTANTS if args.only == name]
        if not selected:
            raise HarnessError(f'no mutants matched --only {args.only}')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='contract-constant-mutations-', dir='.lake')).resolve())
    result = mutation_campaign(output, selected)
    write_json(output / 'complete.json', {'exit': 0, 'selected': selected or list(MUTANTS),
                                          'results': result['mutants']})
    print(output)


if __name__ == '__main__':
    main()
