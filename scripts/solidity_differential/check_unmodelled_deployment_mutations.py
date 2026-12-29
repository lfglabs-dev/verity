"""Mutants of the deployment-code report (`report.unmodelledDeployment`, #3265 B01).

Reporting changes no model, so no runtime differential can see these mutants. They are scored by
`UnmodelledDeploymentChecks`, which pins every reported site, the warning of an import without
`deployment_not_modelled` and the error of a stale clause. Each mutant runs in a private snapshot:
the unmodified checks must build there first, then the mutated importer must make the checks fail
at the exact `#guard` / `#guard_msgs` lines that pin the behaviour the mutant breaks.

- `import-deployment-statement-drop` stops reporting constructor statements: an import of a
  contract whose constructor writes storage would again be silent.
- `import-deployment-immutable-write-reported` no longer recognizes writes to bound immutables:
  modelled immutables would be reported as missing.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from solidity_differential.engine import MUTANT_BUILD_TIMEOUT, HarnessError, write_json
from solidity_differential.mutations import release, snapshot

MODULE = 'Contracts.SolidityImportSmoke.UnmodelledDeploymentChecks'
CHECKS = 'Contracts/SolidityImportSmoke/UnmodelledDeploymentChecks.lean'

# name: (anchor in Import.lean, replacement, lines of CHECKS whose check must fail, each named by
# a unique text on that line)
MUTANTS = {
    'import-deployment-statement-drop': (
        '            if !deploymentEffectFree bound s then\n',
        '            if false then\n',
        ['#guard sites ctorWrites.report ==', '#guard sites inheritedOnly.report ==',
         '#guard sites disabledInitializers.report ==']),
    'import-deployment-immutable-write-reported': (
        '        | some "Assignment" => boundTarget (field? j "leftHandSide")\n',
        '        | some "Assignment" => false\n',
        ['#guard immutablesOnly.report.unmodelledDeployment.isEmpty']),
}


def line_of(text, needle):
    lines = [i + 1 for i, line in enumerate(text.splitlines()) if needle in line]
    if len(lines) != 1:
        raise HarnessError(f'check anchor {needle!r} is not on exactly one line')
    return lines[0]


def build(directory, log):
    result = subprocess.run(['lake', 'build', MODULE], cwd=directory, capture_output=True,
                            text=True, timeout=MUTANT_BUILD_TIMEOUT,
                            env=dict(os.environ, PYTHONPATH=str(directory / 'scripts')))
    log.write_text(result.stdout + result.stderr)
    return result.returncode, result.stdout + result.stderr


def run_mutant(output, name):
    anchor, replacement, expected = MUTANTS[name]
    directory = output / name
    snapshot(directory)
    try:
        code, _ = build(directory, output / f'{name}-baseline.log')
        if code:
            raise HarnessError(f'{name}: unmodified checks failed to build')
        source = directory / 'Compiler/SolidityImport/Import.lean'
        original = source.read_text()
        if original.count(anchor) != 1:
            raise HarnessError(f'{name}: mutation anchor not unique')
        source.write_text(original.replace(anchor, replacement))
        code, log = build(directory, output / f'{name}-mutated.log')
        checks = (directory / CHECKS).read_text()
        failed = [needle for needle in expected
                  if f'UnmodelledDeploymentChecks.lean:{line_of(checks, needle)}:' not in log]
        # A tool or compile error is not detection: the importer must build and the named
        # checks must be the ones that fail.
        if code == 0 or failed or 'Built Compiler.SolidityImport.Import' not in log:
            raise HarnessError(f'{name}: escaped detection (unfailed checks: {failed})')
        return {'mutant': name, 'detected': True, 'baselinePassed': True,
                'failedChecks': expected}
    finally:
        release(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--mutant', action='append', choices=sorted(MUTANTS))
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name in args.mutant or sorted(MUTANTS):
        results.append(run_mutant(output, name))
        print(f'pass {name}', flush=True)
    write_json(output / 'mutation-results.json', results)
    return 0


if __name__ == '__main__':
    sys.exit(main())
