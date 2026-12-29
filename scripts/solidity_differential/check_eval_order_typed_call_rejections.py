"""Positive controls and located rejections for sibling evaluation order (#3265).

Admitted (positive controls, via-IR and legacy): a state-changing typed interface call, direct or
inside an inlined helper, as an argument of an internal helper call beside scalar siblings (a
storage read, `msg.sender`, a second call) and as a component of a multi-value `return` or tuple
declaration beside scalar components (`orderedScalarSiblings`); `type(T).max` / `type(T).min`
as an argument of a typed external call or of `abi.encode`; and indexed reads (`a[i]`, `m[k]`,
`s[i].f`) among `abi.encode` arguments, which then take the ordered route (each word bound at
its position). `check_eval_order_typed_call.py` runs these shapes A/B/C.

The neighbouring shapes stay rejected with an exact `Fixture.sol:line:column` diagnostic: an
assignment or `x++` beside the call (a written local), a memory-reference sibling (a pointer the
call's callee could write through), a call with `{value: ...}` or a bare low-level call in a
helper argument, a reference-typed tuple component beside the call, a struct argument beside an
indexed read in `abi.encode` (a struct is read only while encoding) and an `enum` storage
element (validated only while encoding).
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

STATEFUL_ARGS = 'stateful helper call arguments require explicit evaluation-order support'
ASSIGNMENT_ARGS = 'assignment expression in multi-argument call requires explicit evaluation-order support'
TUPLE = 'stateful or assignment expression in multi-return tuple requires explicit evaluation-order support'
EFFECTFUL_ENCODING = 'effectful ABI encoding argument is unsupported'
CALL_OPTIONS = 'external contract calls are outside this slice'

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('args-read-then-call', '_record(last, ITarget(target).next());', None),
    ('args-call-then-read', '_record(ITarget(target).next(), last);', None),
    ('args-sender-then-helper', '_record(uint160(msg.sender), _next(target));', None),
    ('args-two-calls', '_record(_next(target), ITarget(target).word(value));', None),
    ('args-three-siblings', '_record3(value, _next(target), last);', None),
    # The callee's own body (here a bare low-level call) runs after every argument is bound.
    ('args-callee-low-level-call', '_recordAndPing(last, _next(target), target);', None),
    ('tuple-helper-call', '(uint256 a, uint256 b) = _pairCall(target, value);\n        last = a + b;',
     None),
    ('tuple-helper-read', '(uint256 a, uint256 b) = _pairRead(target);\n        last = a + b;', None),
    ('tuple-declaration', '(uint256 a, uint256 b) = (last, ITarget(target).next());\n        last = a + b;',
     None),
    ('type-max-argument', 'last = ITarget(target).word(type(uint256).max);', None),
    ('type-min-argument', 'last = ITarget(target).word(type(uint256).min);', None),
    ('type-max-abi-encode', 'last = uint256(keccak256(abi.encode(type(uint256).max, value)));', None),
    ('indexed-read-abi-encode',
     'last = uint256(keccak256(abi.encode(values[value], entries[msg.sender])));', None),
    ('indexed-member-abi-encode',
     'last = uint256(keccak256(abi.encode(value, pairs[value].left, pairs[value].right)));', None),
    # A written local beside the call keeps its rejection.
    ('args-assignment-beside-call', '_record(value = 3, ITarget(target).next());',
     ('value = 3', 'Assignment', ASSIGNMENT_ARGS)),
    ('args-increment-beside-call', '_record(value++, _next(target));',
     ('value++', 'UnaryOperation', ASSIGNMENT_ARGS)),
    # A memory reference sibling: the callee of the call could write through the pointer.
    ('args-memory-sibling', 'uint256[] memory buf = new uint256[](1);\n        last = _sumFirst(buf, ITarget(target).word(value));',
     ('ITarget(target).word(value)', 'FunctionCall', STATEFUL_ARGS)),
    # Calls other than an inlined helper or a typed call without options.
    # A call with options is rejected by itself, before the argument order is considered.
    ('args-value-call', '_record(last, ITarget(target).pay{value: 1}());',
     ('ITarget(target).pay{value: 1}', 'FunctionCallOptions', CALL_OPTIONS)),
    ('args-low-level-helper', '_record(last, _raw(target));',
     ('_raw(target)', 'FunctionCall', STATEFUL_ARGS)),
    # A self call is not a typed interface call: the argument order does not admit it.
    ('args-self-call', '_record(last, this.current());',
     ('this.current()', 'FunctionCall', STATEFUL_ARGS)),
    # A reference-typed tuple component beside the call.
    ('tuple-memory-component', '(uint256[] memory a, uint256 b) = _arrayPair(target);\n        last = a.length + b;',
     ('ITarget(target).word(7)', 'FunctionCall', TUPLE)),
    # An assignment component beside the call.
    ('tuple-assignment-component', '(uint256 a, uint256 b) = _assignPair(target, value);\n        last = a + b;',
     ('(value = 1)', 'TupleExpression', TUPLE)),
    # A struct argument is read only while encoding: the indexed sibling keeps its rejection.
    ('indexed-read-beside-struct', 'Pair memory p = Pair(value, value);\n        last = uint256(keccak256(abi.encode(values[value], p)));',
     ('values[value]', 'IndexAccess', EFFECTFUL_ENCODING)),
    # A storage `enum` element is validated only while encoding.
    ('indexed-enum-abi-encode', 'last = uint256(keccak256(abi.encode(value, modes[value])));',
     ('modes[value]', 'IndexAccess', EFFECTFUL_ENCODING)),
]

SOURCE_HEAD = '''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

enum Mode { First, Second }

struct Pair { uint256 left; uint256 right; }

interface ITarget {
    function next() external returns (uint256);
    function word(uint256 x) external returns (uint256);
    function pay() external payable returns (uint256);
}

contract C {
    uint256 private last;
    uint256[] private values;
    mapping(address => uint256) private entries;
    Pair[] private pairs;
    Mode[] private modes;

    function current() external returns (uint256) {
        last += 1;
        return last;
    }

    function _next(address target) internal returns (uint256) {
        return ITarget(target).next();
    }

    function _record(uint256 a, uint256 b) internal {
        last = a * 1000 + b;
    }

    function _record3(uint256 a, uint256 b, uint256 c) internal {
        last = a + b + c;
    }

    function _sumFirst(uint256[] memory buf, uint256 b) internal pure returns (uint256) {
        return buf[0] + b;
    }

    function _recordAndPing(uint256 a, uint256 b, address target) internal {
        last = a * 1000 + b;
        (bool ok, ) = target.call("");
        require(ok);
    }

    function _raw(address target) internal returns (uint256) {
        (bool ok, ) = target.call("");
        return ok ? 1 : 0;
    }

    function _pairCall(address target, uint256 value) internal returns (uint256, uint256) {
        return (ITarget(target).next(), value);
    }

    function _pairRead(address target) internal returns (uint256, uint256) {
        return (last, _next(target));
    }

    function _arrayPair(address target) internal returns (uint256[] memory, uint256) {
        return (new uint256[](1), ITarget(target).word(7));
    }

    function _assignPair(address target, uint256 value) internal returns (uint256, uint256) {
        return ((value = 1), _next(target));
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
              Path(tempfile.mkdtemp(prefix='eval-order-typed-call-rejections-', dir=root / '.lake')))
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
            print(f'pass eval-order-typed-call-{name} [{pipeline}]', flush=True)
    print(f'eval-order typed call rejections passed: {output}')


if __name__ == '__main__':
    main()
