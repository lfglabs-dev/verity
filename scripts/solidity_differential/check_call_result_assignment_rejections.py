"""Positive controls and located rejections for a typed call's result assigned to an element or
a member (#3265).

Admitted (positive controls, via-IR and legacy): a typed interface call (`view` or state-changing,
direct or inside an inlined helper) as the whole right-hand side, or inside a scalar right-hand
side, of `=` or a compound assignment to a memory array element (constant and computed index), a
storage array element, a storage struct-array element member, a mapping value with a computed
key, and a whole-word or packed struct member reached through a storage slot helper. solc
evaluates the right-hand side first, so the importer binds it to a temporary before the target
(`interfaceCallAssignmentHoist?`). `check_call_result_assignment.py` runs these shapes A/B/C.

The neighbouring shapes stay rejected with an exact `Fixture.sol:line:column` diagnostic that
names the call, the target and the reason: a call in the target's own index, a tuple target, a
chained assignment, a `bytes memory` or `enum` right-hand side. A mapping target keyed by a state
variable under a compound update or a member write, a call with options, and a right-hand side or
an assignment used as a value that the importer rejects elsewhere keep their own rejection.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

FIRST = 'solc evaluates the right-hand side first, and '
CALL_ELEMENT = 'typed interface call in an assignment to an array element is unsupported: ' + FIRST
STATIC_ELEMENT = 'typed interface staticcall in an assignment to an array element is unsupported: ' + FIRST
CALL_OPTIONS = 'external contract calls are outside this slice'

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('memory-constant-index',
     'uint256[] memory a = new uint256[](1);\n        a[0] = ITarget(target).next();\n'
     '        last = a[0];', None),
    ('memory-computed-index',
     'uint256[] memory a = new uint256[](2);\n        a[value % 2] = ITarget(target).next();\n'
     '        last = a[0] + a[1];', None),
    ('storage-element', 'values[value] = ITarget(target).next();', None),
    ('storage-struct-array-member', 'pairs[value].left = ITarget(target).next();', None),
    ('mapping-computed-key', 'entries[address(uint160(value + 1))] = ITarget(target).next();', None),
    ('namespaced-member', '_data().left = ITarget(target).next();', None),
    ('namespaced-packed-member', '_packed().lo = uint128(ITarget(target).next());', None),
    ('compound-element', 'values[value] += ITarget(target).next();', None),
    ('compound-namespaced-member', '_data().right -= ITarget(target).next();', None),
    ('view-callee', 'values[value] = ITarget(target).peek();', None),
    ('narrow-return', 'values[value] = ITarget(target).narrow();', None),
    ('helper-right-hand-side', 'values[value] = _next(target);', None),
    # The call in the target's own index runs after the right-hand side.
    ('call-in-index', 'values[ITarget(target).next()] = value;',
     ('ITarget(target).next()', 'FunctionCall', CALL_ELEMENT + 'this call is in the assignment target')),
    ('tuple-target', '(values[0], last) = (ITarget(target).next(), 1);',
     ('ITarget(target).next()', 'FunctionCall',
      'typed interface call in an assignment to a tuple is unsupported: ' + FIRST +
      'tuple assignments are outside this slice')),
    ('chained-assignment', 'values[0] = values[1] = ITarget(target).next();',
     ('ITarget(target).next()', 'FunctionCall', CALL_ELEMENT +
      'a chained assignment or an assignment inside the right-hand side is outside this slice')),
    ('bytes-right-hand-side', 'blobs[value] = ITarget(target).blob();',
     ('ITarget(target).blob()', 'FunctionCall', CALL_ELEMENT +
      'its right-hand side type bytes memory is not a non-enum scalar value type')),
    ('enum-right-hand-side', 'modes[value] = ITarget(target).mode();',
     ('ITarget(target).mode()', 'FunctionCall', STATIC_ELEMENT +
      'its right-hand side type enum Mode is not a non-enum scalar value type')),
    # A right-hand side that a scalar local initializer rejects keeps that rejection.
    ('call-beside-operand', 'values[value] = ITarget(target).next() + value;',
     ('ITarget(target).next() + value', 'BinaryOperation',
      'stateful helper operands require explicit evaluation-order support')),
    # Targets that cannot revert, keyed by a state variable the callee can move: the key would be
    # read before the call, so the existing key-prelude guards keep them out.
    ('state-key-compound', 'counts[last] += ITarget(target).next();',
     ('counts[last]', 'IndexAccess',
      'compound mapping write key prelude with stateful RHS is unsupported')),
    ('state-key-member', 'halves[last].lo = uint128(ITarget(target).next());',
     ('halves[last].lo', 'MemberAccess', 'member write key prelude is unsupported')),
    ('state-key-member-compound', 'halves[last].lo += uint128(ITarget(target).next());',
     ('halves[last].lo', 'MemberAccess', 'member write key prelude is unsupported')),
    ('call-options', 'values[value] = ITarget(target).pay{value: 1}();',
     ('ITarget(target).pay{value: 1}', 'FunctionCallOptions', CALL_OPTIONS)),
    ('assignment-as-value', 'last = (values[value] = ITarget(target).next());',
     ('values[value]', 'IndexAccess',
      'assignment expressions currently require a scalar local or storage identifier')),
]

SOURCE_HEAD = '''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

enum Mode { First, Second }

struct Pair { uint256 left; uint256 right; }

struct Halves { uint128 lo; uint128 hi; }

interface ITarget {
    function next() external returns (uint256);
    function peek() external view returns (uint256);
    function narrow() external view returns (uint8);
    function blob() external returns (bytes memory);
    function mode() external view returns (Mode);
    function pay() external payable returns (uint256);
}

contract C {
    uint256 private last;
    uint256[] private values;
    mapping(address => uint256) private entries;
    Pair[] private pairs;
    Mode[] private modes;
    bytes[] private blobs;
    mapping(uint256 => uint256) private counts;
    mapping(uint256 => Halves) private halves;

    function _data() private pure returns (Pair storage $) {
        assembly {
            $.slot := 0x1000
        }
    }

    function _packed() private pure returns (Halves storage $) {
        assembly {
            $.slot := 0x2000
        }
    }

    function _next(address target) internal returns (uint256) {
        ITarget callee = ITarget(target);
        return callee.next();
    }

'''


def source(statements):
    return (SOURCE_HEAD + '    function run(address target, uint256 value) external payable {\n'
            f'        {statements}\n    }}\n}}\n')


def location(text, marker):
    start = text.index(marker)
    if text.find(marker, start + 1) >= 0:
        raise SystemExit(f'marker {marker!r} must occur exactly once')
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
              Path(tempfile.mkdtemp(prefix='call-result-assignment-rejections-', dir=root / '.lake')))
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
            text = source(statements)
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
            print(f'pass call-result-assignment-{name} [{pipeline}]', flush=True)
    print(f'call result assignment rejections passed: {output}')


if __name__ == '__main__':
    main()
