"""Located near-miss rejections and positive controls for stateful internal helper calls
in arithmetic binary operations and multi-argument helper calls (#3050).

Each case is imported on its own inside `.lake/` (never `/tmp`, one case per file).
A positive control must elaborate and leave an `.olean`; a near miss must fail with
the exact `Fixture.sol:line:column` position, AST construct, and diagnostic message,
and leave no `.olean`.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from .engine import WORKSPACE, HarnessError, write_json

FIXTURE = Path('Contracts/SolidityImportSmoke/StatefulBinaryAndCallArgsRejections.sol')
POSITIVE_FIXTURE = Path('Contracts/SolidityImportSmoke/StatefulBinaryAndCallArgs.sol')

PROFILE_IR = '{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }'
PROFILE_LINKED = ('{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
                  'bytecodeHash := "none", linkedLibrariesMatchSource := true }')
PROFILE_LEGACY = '{ evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }'

# (name, source_path, contract, function_sig, profile, expected)
# expected is None for positive controls, or (marker, construct, diagnostic_substring).
CASES = [
    ('positive-scale-down-via-ir', POSITIVE_FIXTURE, 'CounterMathExample',
     'scaleDown(uint256)', PROFILE_IR, None),
    ('positive-scale-down-legacy', POSITIVE_FIXTURE, 'CounterMathExample',
     'scaleDown(uint256)', PROFILE_LEGACY, None),
    ('positive-scale-up-via-ir', POSITIVE_FIXTURE, 'CounterMathExample',
     'scaleUp(uint256)', PROFILE_IR, None),
    ('positive-scale-up-legacy', POSITIVE_FIXTURE, 'CounterMathExample',
     'scaleUp(uint256)', PROFILE_LEGACY, None),
    ('binary-stateful-memory-hazard', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryStatefulMemoryHazard(uint256)', PROFILE_IR,
     ('arr[0] + _writeMemStateful(arr, 1)', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('binary-pure-memory-hazard', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryPureMemoryHazard(uint256)', PROFILE_IR,
     ('arr[0] + _writeMemPure(arr)', 'BinaryOperation',
      'memory-writing helper operands require explicit evaluation-order support')),
    ('binary-inline-assignment-stateful', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryInlineAssignmentAndStateful(uint256)', PROFILE_IR,
     ('(y = x + 1) + _step(1)', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('binary-bitwise-stateful', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryBitwiseStateful(uint256)', PROFILE_IR,
     ('x | _step(2)', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('binary-external-interface-call', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryExternalInterfaceCall(address)', PROFILE_IR,
     ('counter + IExternalStepPeer(peer).nextWord()', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('call-stateful-memory-hazard', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'callStatefulMemoryHazard(uint256)', PROFILE_IR,
     ('_writeMemStateful(arr, 2)', 'FunctionCall',
      'stateful helper call arguments require explicit evaluation-order support')),
    ('call-inline-assignment-stateful', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'callInlineAssignmentAndStateful(uint256)', PROFILE_IR,
     ('y = x + 2', 'Assignment',
      'assignment expression in multi-argument call requires explicit evaluation-order support')),
    ('call-non-scalar-sibling-stateful', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'callNonScalarSiblingStateful(uint256)', PROFILE_IR,
     ('_step(4)', 'FunctionCall',
      'stateful helper call arguments require explicit evaluation-order support')),
    ('call-using-receiver-stateful', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'callUsingReceiverStateful(uint256)', PROFILE_IR,
     ('_step(5)', 'FunctionCall',
      'stateful helper call arguments require explicit evaluation-order support')),
    ('binary-modifier-super-external-call', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryModifierSuperExternalCall(address)', PROFILE_IR,
     ('counter + _stepViaModifierSuper(peer)', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    ('binary-helper-udvt-delegatecall', FIXTURE, 'StatefulBinaryAndCallArgsRejections',
     'binaryHelperUdvtDelegateCall(uint256)', PROFILE_LINKED,
     ('counter + _stepViaUdvtDelegate(x)', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
]


def marker_location(source: str, marker: str) -> tuple[int, int]:
    idx = source.find(marker)
    if idx < 0 or source.find(marker, idx + 1) >= 0:
        raise HarnessError(f'marker {marker!r} must occur exactly once in fixture')
    prefix = source[:idx]
    line = prefix.count('\n') + 1
    col = idx - prefix.rfind('\n')
    return line, col


def run_case(base: Path, case: tuple) -> dict:
    name, fixture_rel, contract, fn_sig, profile, expected = case
    case_dir = base / name
    case_dir.mkdir(parents=True, exist_ok=True)
    source = (WORKSPACE / fixture_rel).read_text()
    (case_dir / 'Fixture.sol').write_text(source)
    driver = case_dir / 'Check.lean'
    olean = case_dir / 'Check.olean'
    driver.write_text(f'''import Compiler.SolidityImport.Import

solidity_import checked from "{case_dir}" entry "Fixture.sol"
  using {profile}
  contract {contract}
  function {fn_sig}
''')
    proc = subprocess.run(
        ['lake', 'env', 'lean', str(driver), '-o', str(olean)],
        cwd=WORKSPACE,
        text=True,
        capture_output=True,
        timeout=300,
    )
    log = proc.stdout + proc.stderr
    (case_dir / 'lean.log').write_text(log)
    if expected is None:
        if proc.returncode != 0 or not olean.exists():
            raise HarnessError(f'positive control {name} failed to import:\n{log}')
        return {'case': name, 'positive': True, 'passed': True}
    marker, construct, diagnostic = expected
    line, col = marker_location(source, marker)
    expected_prefix = f'Fixture.sol:{line}:{col}: {construct}: [solidity-import:unsupported] {diagnostic}'
    if proc.returncode == 0 or olean.exists():
        raise HarnessError(f'rejection control {name} unexpectedly imported cleanly')
    if expected_prefix not in log:
        raise HarnessError(
            f'rejection control {name} mismatch:\nexpected: {expected_prefix}\nactual:\n{log}'
        )
    return {'case': name, 'positive': False, 'location': f'{line}:{col}', 'passed': True}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', help='run only the named control')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='stateful-binary-call-args-rejections-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [c for c in CASES if not args.only or c[0] == args.only]
    if args.only and not selected:
        raise HarnessError(f'unknown case {args.only}')
    results = []
    for case in selected:
        results.append(run_case(output, case))
        print(f'pass {case[0]}', flush=True)
    write_json(output / 'summary.json', {'passed': True, 'cases': results})
    print(f'all {len(results)} stateful binary/call-arg controls passed: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
