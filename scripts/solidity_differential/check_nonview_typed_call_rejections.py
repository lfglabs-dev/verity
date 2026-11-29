"""Positive controls and located rejections for state-changing typed interface calls (#2842).

`nonpayable` typed interface calls with return values import, under via-IR and legacy, when
they return one `uint256`, `bytes32`, `bool` or `address` (with or without parameters, the
result used or discarded, also as a conditional arm) or a tuple of two or more static scalar
words; each admitted shape is a positive control here. `check_nonview_typed_call.py` runs A/B/C
on the `uint256`, `bool` and `address` words (used and discarded), the conditional arm and the
`(uint256, address)` tuple in a contract with state variables; the `bytes32` word, the
`(uint256, uint256)` tuple and the tuple in a contract without state variables are compile-time
positive controls only (the same transports, with no word validation for `bytes32`). The shapes left out fail with an exact
`Fixture.sol:line:column` diagnostic: a dynamic (`bytes`) return, used (`external contract calls
are outside this slice`) or discarded (solc
validates the ABI head and tail and allocates the copy, `Panic(0x41)` included, even when the
result is unused), a `payable` callee, and single-word return types the call route does not
decode (`uint8`..`uint248`, `int256`, `bytes4`), the single-word form in a contract without
state variables (the multi-word form imports there), and, as for every stateful call, a
state-variable operand beside the call (the existing evaluation-order guard).
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

NONVIEW = 'typed interface calls to non-view functions are outside this slice'

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('zero-param-word', 'last = ITarget(target).next();', None),
    ('zero-param-word-discarded', 'ITarget(target).next();\n        last = 1;', None),
    ('param-word-discarded', 'ITarget(target).word(value);\n        last = 1;', None),
    ('zero-param-bool-discarded', 'ITarget(target).flag();', None),
    ('zero-param-address', 'last = uint160(ITarget(target).owner());', None),
    ('conditional-arm', 'last = value > 3 ? ITarget(target).next() : ITarget(target).peek();', None),
    ('multi-word', '(uint256 a, address b) = ITarget(target).pair();\n        last = a + uint160(b);',
     None),
    ('multi-word-param', '(uint256 a, uint256 b) = ITarget(target).two(value);\n        last = a + b;',
     None),
    ('multi-word-discarded', 'ITarget(target).two(value);', None),
    ('bytes-discarded', 'ITarget(target).run(value);',
     ('ITarget(target).run', 'MemberAccess', NONVIEW)),
    ('bytes-used', 'last = ITarget(target).run(value).length;',
     ('ITarget(target).run', 'MemberAccess', 'external contract calls are outside this slice')),
    ('payable-word', 'last = ITarget(target).pay();',
     ('ITarget(target).pay', 'MemberAccess', NONVIEW)),
    ('narrow-word', 'last = ITarget(target).narrow();',
     ('ITarget(target).narrow', 'MemberAccess', NONVIEW)),
    ('signed-word', 'last = uint256(ITarget(target).signed());',
     ('ITarget(target).signed', 'MemberAccess', NONVIEW)),
    # A state-variable operand beside the call: legacy and via-IR read it at different times.
    ('state-operand', 'last = last + ITarget(target).next();',
     ('last + ITarget(target).next()', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    # A contract without state variables (`stateless-` cases drop `last`).
    ('stateless-zero-param-word', 'ITarget(target).next();',
     ('ITarget(target).next', 'MemberAccess', NONVIEW)),
    ('stateless-multi-word', 'ITarget(target).two(value);', None),
]


def source(statements, stateless=False):
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
            'interface ITarget {\n'
            '    function next() external returns (uint256);\n'
            '    function word(uint256 x) external returns (uint256);\n'
            '    function flag() external returns (bool);\n'
            '    function owner() external returns (address);\n'
            '    function peek() external view returns (uint256);\n'
            '    function pair() external returns (uint256, address);\n'
            '    function two(uint256 x) external returns (uint256, uint256);\n'
            '    function run(uint256 x) external returns (bytes memory);\n'
            '    function pay() external payable returns (uint256);\n'
            '    function narrow() external returns (uint8);\n'
            '    function signed() external returns (int256);\n'
            '}\n\n'
            'contract C {\n' + ('' if stateless else '    uint256 private last;\n') + '\n'
            '    function run(address target, uint256 value) external {\n'
            f'        {statements}\n    }}\n}}\n')


def location(text, marker):
    start = text.index(marker)
    before = text.encode()[:len(text[:start].encode())]
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='nonview-typed-call-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    if args.only and args.only not in {name for name, _, _ in CASES}:
        parser.error(f'unknown case {args.only}')
    results = []
    for name, statements, expected in CASES:
        if args.only and args.only != name:
            continue
        for via_ir in (True, False):
            pipeline = 'via-ir' if via_ir else 'legacy'
            directory = output / name / pipeline
            directory.mkdir(parents=True, exist_ok=True)
            text = source(statements, stateless=name.startswith('stateless-'))
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {str(via_ir).lower()}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function run(address,uint256)
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=root, text=True, capture_output=True, timeout=300)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{name}: positive control failed [{pipeline}]\n{log}')
                diagnostic = None
            else:
                marker, construct, message = expected
                line, column = location(text, marker)
                diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {message}')
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    # `{name}: <reason>` is the prefix `check_memory_call_mutations.py` matches.
                    raise SystemExit(f'{name}: expected exact located rejection [{pipeline}] '
                                     f'{diagnostic!r}\n{log}')
            results.append({'case': name, 'pipeline': pipeline, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass nonview-typed-call-{name} [{pipeline}]', flush=True)
    print(f'nonview typed call rejections passed: {output}')


if __name__ == '__main__':
    main()
