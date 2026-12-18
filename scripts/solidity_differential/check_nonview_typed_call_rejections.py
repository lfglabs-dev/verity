"""Positive controls and located rejections for state-changing typed interface calls (#2842).

`nonpayable` typed interface calls, and `payable` ones called without value, import under
via-IR and legacy when they return one word (`uint256`, `int256`, `bytes32`, `bool`, `address`
and contract types, `uint8`..`uint248`, `int8`..`int248`, `bytes1`..`bytes31`, an `enum`), with
or without parameters, the result used or discarded, also as a conditional arm and in a contract
without state variables, or a tuple of two or more static scalar words. Each admitted shape is a
positive control here. `check_nonview_typed_call.py` runs A/B/C on the `uint256`, `bool` and
`address` words, the conditional arm and the `(uint256, address)` tuple (`word`); on `uint8`,
`int8`, `int128`, `int256`, `bytes1`, `bytes4`, `bytes16`, an `enum`, a contract type and the
`payable` word and tuple (`narrow`); and on a contract without state variables (`stateless`).
The `bytes32` word and the `(uint256, uint256)` tuple of a `nonpayable` callee are compile-time
positive controls only (the same transports, with no word validation for `bytes32`).

The shapes left out fail with an exact `Fixture.sol:line:column` diagnostic: a dynamic (`bytes`)
return, used (`external contract calls are outside this slice`) or discarded when the call is
not the admitted scalar-arguments-plus-`abi.encodeCall`-payload statement shape (`check_discarded_bytes_call.py`
covers that route; the scalar-only `run(uint256)` case here stays rejected); a call with
`{value: ...}` (no typed call-options lowering); under ABI coder v1 a word that needs a check,
alone or in a tuple (legacy's v1 decoder cleans it instead; via-IR still checks it, and is
rejected too for simplicity); and, as for every stateful call, a state-variable operand beside
the call (the existing evaluation-order guard).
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
    ('narrow-word', 'last = ITarget(target).narrow();', None),
    ('narrow-word-discarded', 'ITarget(target).narrow();', None),
    ('signed-word', 'last = uint256(ITarget(target).signed());', None),
    ('signed-small-word', 'last = uint256(int256(ITarget(target).signedSmall()));', None),
    ('fixed-half-word', 'last = uint256(bytes32(ITarget(target).fixedHalf()));', None),
    ('enum-word', 'last = uint256(ITarget(target).mode());', None),
    ('payable-word', 'last = ITarget(target).pay();', None),
    ('payable-multi-word', '(uint256 a, uint256 b) = ITarget(target).payPair();\n        last = a + b;',
     None),
    ('bytes-discarded', 'ITarget(target).run(value);',
     ('ITarget(target).run', 'MemberAccess', NONVIEW)),
    ('bytes-used', 'last = ITarget(target).run(value).length;',
     ('ITarget(target).run', 'MemberAccess', 'external contract calls are outside this slice')),
    ('payable-value', 'last = ITarget(target).pay{value: 1}();',
     ('ITarget(target).pay{value: 1}', 'FunctionCallOptions',
      'external contract calls are outside this slice')),
    # A state-variable operand beside the call: legacy and via-IR read it at different times.
    ('state-operand', 'last = last + ITarget(target).next();',
     ('last + ITarget(target).next()', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    # ABI coder v1 (`coder-v1-` cases add `pragma abicoder v1;`): only `uint256`, `int256` and
    # `bytes32` words, and tuples of them, keep the call route.
    ('coder-v1-narrow-word', 'last = ITarget(target).narrow();',
     ('ITarget(target).narrow', 'MemberAccess', NONVIEW)),
    ('coder-v1-zero-param-word', 'last = ITarget(target).next();', None),
    ('coder-v1-multi-word-address',
     '(uint256 a, address b) = ITarget(target).pair();\n        last = a + uint160(b);',
     ('ITarget(target).pair', 'MemberAccess', NONVIEW)),
    ('coder-v1-multi-word', '(uint256 a, uint256 b) = ITarget(target).two(value);\n        last = a + b;',
     None),
    # A contract without state variables (`stateless-` cases drop `last`).
    ('stateless-zero-param-word', 'ITarget(target).next();', None),
    ('stateless-narrow-word', 'ITarget(target).narrow();', None),
    ('stateless-multi-word', 'ITarget(target).two(value);', None),
]


def source(statements, stateless=False, coder_v1=False):
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n'
            + ('pragma abicoder v1;\n' if coder_v1 else '') + '\n'
            'enum Mode { First, Second, Third }\n\n'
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
            '    function signedSmall() external returns (int8);\n'
            '    function fixedHalf() external returns (bytes16);\n'
            '    function mode() external returns (Mode);\n'
            '    function payPair() external payable returns (uint256, uint256);\n'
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
            text = source(statements, stateless=name.startswith('stateless-'),
                          coder_v1=name.startswith('coder-v1-'))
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
