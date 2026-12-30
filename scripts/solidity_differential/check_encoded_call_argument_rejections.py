"""Positive controls and located rejections for calls inside encoded arguments (#3265).

Admitted (positive controls, via-IR and legacy): a typed `view` interface call without options as
a scalar argument of another typed external call, of `abi.encode*`, of event data or of a root
`return` tuple, alone, inside arithmetic or through an internal helper of an outer typed call.
`check_encoded_call_argument.py` runs these shapes A/B/C.

The neighbouring shapes stay rejected with an exact `Fixture.sol:line:column` diagnostic: an inner
call that is not `view` (it commits state the barriers must see), a `pure` interface call, a
self-call, call options, reordered named arguments, an inner call whose own arguments write, a call inside
an index, an assigned value, a struct constructor or either side of a computed using-for receiver
(unless hashed), a using-for receiver or argument that writes what the other side reads, a reverting
view helper in an unordered `abi.encode*` list, a storage string beside the call in a typed call's
arguments, and a call returning an array.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ENCODING = 'effectful ABI encoding argument is unsupported'
EXTERNAL = 'external contract calls are outside this slice'
STATEFUL = 'stateful helper call arguments require explicit evaluation-order support'
MEMORY = 'computed receiver with memory-writing argument requires explicit evaluation-order support'

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('typed-call-product', 'ITarget(target).put(value, value * source.rate(1));', None),
    ('typed-call-first', 'ITarget(target).put(source.rate(1), _guard(value));', None),
    ('typed-call-helper', 'ITarget(target).put(_rate(1), value);', None),
    ('typed-call-getter', 'ITarget(target).put(C(target).last(), value);', None),
    ('encode-call', 'bytes memory data = abi.encodeCall(ITarget.put, (source.rate(1), value));', None),
    ('encode', 'bytes memory data = abi.encode(value, source.rate(1));', None),
    ('encode-packed', 'bytes memory data = abi.encodePacked(value, source.rate(1));', None),
    ('encode-selector', 'bytes memory data = abi.encodeWithSelector(ITarget.put.selector, source.rate(1), value);',
     None),
    ('named-argument', 'bytes memory data = abi.encode(source.rate({id: value}));', None),
    ('nested-view', 'bytes memory data = abi.encode(source.rate(source.rate(1)));', None),
    # A hash of an encoded call on either side of `receiver.f(argument)`.
    ('using-for-hashed-receiver',
     'bytes memory data = abi.encode(uint256(keccak256(abi.encode(source.rate(1)))).plus(10 / value));',
     None),
    ('using-for-hashed-argument',
     'bytes memory data = abi.encode((10 / value).plus(uint256(keccak256(abi.encode(source.rate(1))))));',
     None),
    ('using-for-unencoded', 'last = source.rate(1).plus(10 / value);', None),
    ('return-tuple', '(uint256 a, uint256 b) = _pair(value);\n        last = a + b;', None),
    # A state-changing inner call.
    ('nonview-typed-call', 'ITarget(target).put(ITarget(target).next(), value);',
     ('ITarget(target).next()', 'FunctionCall', ENCODING)),
    ('nonview-encode-call', 'bytes memory data = abi.encodeCall(ITarget.put, (ITarget(target).next(), value));',
     ('ITarget(target).next()', 'FunctionCall', ENCODING)),
    ('nonview-encode', 'bytes memory data = abi.encode(value * ITarget(target).next());',
     ('ITarget(target).next()', 'FunctionCall', ENCODING)),
    ('pure-call', 'bytes memory data = abi.encode(source.twice(value));',
     ('source.twice(value)', 'FunctionCall', ENCODING)),
    ('self-call', 'bytes memory data = abi.encode(this.current());',
     ('this.current', 'MemberAccess', EXTERNAL)),
    ('call-options', 'bytes memory data = abi.encode(source.rate{gas: 5000}(1));',
     ('source.rate{gas: 5000}(1)', 'FunctionCall', ENCODING)),
    # Named arguments are admitted where they can be put in declaration order beforehand.
    ('named-arguments-reordered',
     'bytes memory data = abi.encode(source.sum({b: _guard(value), a: value + 1}));',
     ('source.sum({', 'FunctionCall', ENCODING)),
    # The inner call's own argument or receiver writes.
    ('stateful-inner-argument', 'bytes memory data = abi.encode(source.rate(_bump()));',
     ('source.rate(_bump())', 'FunctionCall', ENCODING)),
    ('assigned-inner-argument', 'bytes memory data = abi.encode(source.rate(value = 1));',
     ('source.rate(value = 1)', 'FunctionCall', ENCODING)),
    # Positions whose order beside the call is not established.
    ('index', 'bytes memory data = abi.encode(value, entries[source.rate(1)]);',
     ('source.rate(1)', 'FunctionCall', ENCODING)),
    ('assigned-value', 'bytes memory data = abi.encode(value = source.rate(1));',
     ('source.rate(1)', 'FunctionCall', ENCODING)),
    ('struct-constructor', 'bytes memory data = abi.encode(Pair(source.rate(1), value));',
     ('source.rate(1)', 'FunctionCall', ENCODING)),
    ('using-for-receiver', 'bytes memory data = abi.encode(source.rate(1).plus(value));',
     ('source.rate(1)', 'FunctionCall', ENCODING)),
    ('using-for-argument', 'bytes memory data = abi.encode((10 / value).plus(source.rate(1)));',
     ('source.rate(1)', 'FunctionCall', ENCODING)),
    # One side of `receiver.f(argument)` writes what the other reads.
    ('using-for-writing-argument', 'last = last.plus(_bump());',
     ('_bump());', 'FunctionCall', STATEFUL)),
    ('using-for-writing-receiver', 'last = _bump().plus(last);',
     ('_bump().plus', 'FunctionCall', STATEFUL)),
    ('using-for-memory-writing-receiver',
     'uint256[] memory items = new uint256[](1);\n        last = _fill(items).plus(items[0]);',
     ('_fill(items).plus', 'FunctionCall', MEMORY)),
    # A reverting view helper is ordered only in a typed call's arguments.
    ('helper-encode-call', 'bytes memory data = abi.encodeCall(ITarget.put, (_rate(1), value));',
     ('_rate(1)', 'FunctionCall', ENCODING)),
    # A sibling solc reads or validates only while encoding, before the call.
    ('storage-string-sibling', 'last = ITarget(target).text(label, source.rate(1));',
     ('label, ', 'Identifier', 'storage ABI encoding argument beside a reverting helper is unsupported')),
    # An array result is not a scalar word.
    ('array-result', '(address[] memory a, uint256 b) = _signers(value);\n        last = a.length + b;',
     ('source.signers(id', 'MemberAccess', EXTERNAL)),
    ('array-result-encode', 'bytes memory data = abi.encode(source.signers(value));',
     ('source.signers(value', 'MemberAccess', EXTERNAL)),
]

SOURCE_HEAD = '''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

struct Pair { uint256 left; uint256 right; }

interface ISource {
    function rate(uint256 id) external view returns (uint256);
    function sum(uint256 a, uint256 b) external view returns (uint256);
    function twice(uint256 x) external pure returns (uint256);
    function signers(uint256 id) external view returns (address[] memory);
}

interface ITarget {
    function next() external returns (uint256);
    function put(uint256 a, uint256 b) external;
    function text(string calldata a, uint256 b) external returns (uint256);
}

library Sums {
    function plus(uint256 a, uint256 b) internal pure returns (uint256) {
        return a + b;
    }
}

contract C {
    using Sums for uint256;

    error Refused(uint256 code);

    uint256 public last;
    mapping(uint256 => uint256) private entries;
    ISource private source;
    string private label;

    function current() external view returns (uint256) {
        return last;
    }

    function _bump() internal returns (uint256) {
        last += 1;
        return last;
    }

    function _fill(uint256[] memory items) internal pure returns (uint256) {
        items[0] = 7;
        return 1;
    }

    function _guard(uint256 x) internal pure returns (uint256) {
        if (x == 0) revert Refused(x);
        return x;
    }

    function _rate(uint256 id) internal view returns (uint256) {
        return source.rate(id);
    }

    function _pair(uint256 id) internal view returns (uint256, uint256) {
        return (source.rate(id), id + 1);
    }

    function _signers(uint256 id) internal view returns (address[] memory, uint256) {
        return (source.signers(id), source.rate(id));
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
              Path(tempfile.mkdtemp(prefix='encoded-call-argument-rejections-', dir=root / '.lake')))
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
            print(f'pass encoded-call-argument-{name} [{pipeline}]', flush=True)
    print(f'encoded call argument rejections passed: {output}')


if __name__ == '__main__':
    main()
