"""Positive controls and located rejections for calldata elements as typed call arguments (#3265).

Admitted, via-IR and legacy: an array element or a struct member read from calldata or memory as a
whole argument of a typed interface call (`check_calldata_element_call_argument.py` runs these
shapes A/B/C). The neighbouring shapes stay rejected with an exact `Fixture.sol:line:column`
diagnostic: a storage element or a code length as the only argument that needs a prelude, an
element of a helper's result, an index that makes an external call, assigns or
calls a function that writes, an element assigned in the argument list, and an array element of a
non-scalar type.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from .check_encoded_call_argument_rejections import location

EFFECTS = 'typed interface staticcall arguments must lower without side effects'
ENCODING = 'effectful ABI encoding argument is unsupported'

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('bytes32-element', 'last = view_.rate(uint256(handles[value]), 1);', None),
    ('word-element', 'last = view_.rate(words[value], 1);', None),
    ('element-statement', 'view_.allowed(handles[value], msg.sender);', None),
    ('element-condition', 'if (!view_.allowed(handles[value], msg.sender)) revert();', None),
    ('member', 'last = view_.allowed(pairs[value].handle, pairs[0].account) ? 1 : 0;', None),
    ('memory-element', 'uint256[] memory items = new uint256[](2);\n        last = view_.rate(items[value], 1);',
     None),
    ('incremented-sibling', 'last = view_.rate(words[value], value++);', None),
    ('nonview-element', 'last = ITarget(address(view_)).put(words[value], words[0]);', None),
    # A storage element, or a code length, has its own rules.
    ('storage-element', 'last = view_.rate(entries[value], 1);', ('entries[value]', 'IndexAccess', EFFECTS)),
    ('storage-mapping-struct', 'last = view_.rate(saved[value].left, saved[value].items[0]);',
     ('saved[value].items[0]', 'IndexAccess', EFFECTS)),
    ('code-length', 'last = view_.rate(address(view_).code.length, 1);',
     ('address(view_).code.length', 'MemberAccess', EFFECTS)),
    # The array is not a variable.
    ('helper-result', 'last = view_.rate(_items(value)[0], 1);',
     ('_items(value)[0]', 'FunctionCall',
      'unsupported reference FunctionCall (functionCall : uint256[] memory)')),
    # The index is not effect-free, or is itself an element.
    ('incremented-index', 'last = view_.rate(words[value++], value);', ('value++', 'UnaryOperation', ENCODING)),
    ('incremented-index-nonview', 'last = ITarget(address(view_)).put(words[value++], value);',
     ('value++', 'UnaryOperation', ENCODING)),
    ('element-index', 'last = view_.rate(words[words[value]], value);',
     ('words[value]', 'IndexAccess', ENCODING)),
    ('view-call-index', 'last = view_.rate(words[view_.rate(1, 2)], 1);',
     ('view_.rate(1, 2)', 'FunctionCall', ENCODING)),
    ('writing-helper-index', 'last = view_.rate(words[_bump()], last);', ('_bump()]', 'FunctionCall', ENCODING)),
    ('assigned-element', 'uint256[] memory items = new uint256[](2);\n'
     '        last = view_.rate(items[0], items[1] = value);',
     ('items[1] = value', 'Assignment', ENCODING)),
]

SOURCE_HEAD = '''// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IElement {
    function rate(uint256 a, uint256 b) external view returns (uint256);
    function allowed(bytes32 handle, address account) external view returns (bool);
}

interface ITarget {
    function put(uint256 a, uint256 b) external returns (uint256);
}

contract C {
    struct Pair { bytes32 handle; address account; }
    struct Saved { uint256 left; uint256[] items; }

    uint256 public last;
    uint256[] internal entries;
    mapping(uint256 => Saved) internal saved;

    function _bump() internal returns (uint256) {
        last += 1;
        return last;
    }

    function _items(uint256 n) internal pure returns (uint256[] memory items) {
        items = new uint256[](n);
    }

'''


def source(statements):
    return (SOURCE_HEAD + '    function run(IElement view_, bytes32[] calldata handles, uint256[] calldata words,\n'
            '        Pair[] calldata pairs, uint256 value) external {\n'
            f'        {statements}\n    }}\n}}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--keep-going', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='calldata-element-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    if args.only and args.only not in {name for name, _, _ in CASES}:
        parser.error(f'unknown case {args.only}')
    results, problems = [], []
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
  function run(address,bytes32[],uint256[],(bytes32,address)[],uint256)
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=root, text=True, capture_output=True, timeout=300)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            # `{name}: <reason>` is the prefix `check_memory_call_mutations.py` matches.
            diagnostic = problem = None
            if expected is None:
                if result.returncode or not artifact.exists():
                    problem = f'{name}: positive control failed [{pipeline}]\n{log}'
            else:
                marker, construct, message = expected
                line, column = location(text, marker)
                diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {message}')
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    problem = f'{name}: expected exact located rejection [{pipeline}] {diagnostic!r}\n{log}'
            if problem and not args.keep_going:
                raise SystemExit(problem)
            if problem:
                problems.append(problem)
                continue
            results.append({'case': name, 'pipeline': pipeline, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass calldata-element-call-argument-{name} [{pipeline}]', flush=True)
    if problems:
        raise SystemExit('\n'.join(problems))
    print(f'calldata element call argument rejections passed: {output}')


if __name__ == '__main__':
    main()
