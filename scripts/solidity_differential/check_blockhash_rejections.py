"""Positive controls and located rejections for `blockhash(n)` (#3265).

`check_blockhash.py` runs the admitted shapes A/B/C. The neighbours stay rejected on both pipelines
with an exact `Fixture.sol:line:column` diagnostic: a block number that changes state beside other
`abi.encodePacked` arguments, the Yul builtins `blockhash` and `blobhash`, the Solidity globals
`blobhash(i)` and `gasleft()`, and any `blockhash` under solc 0.7.6.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from .check_encoded_call_argument_rejections import location

ENCODING = 'effectful ABI encoding argument is unsupported'
BUILTIN = 'builtin call is outside this slice'
CURRENT = ('0.8.34+commit.80d5c536', 'osaka', (True, False))
ISTANBUL = ('0.7.6+commit.7338295f', 'istanbul', (False,))

# name, body of `run`, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('bare', 'last = blockhash(value);', None),
    ('incremented-number', 'last = blockhash(value++);', None),
    ('parenthesized', 'last = (blockhash(value));', None),
    ('packed', 'last = keccak256(abi.encodePacked(blockhash(value), value));', None),
    ('packed-nested', 'last = keccak256(abi.encodePacked(blockhash(uint256(blockhash(value)))));', None),
    ('encoded-writing-number', 'last = keccak256(abi.encode(blockhash(_bump()), count));', None),
    ('packed-writing-number', 'last = keccak256(abi.encodePacked(blockhash(_bump()), count));',
     ('_bump()),', 'FunctionCall', ENCODING)),
    ('packed-incremented-number', 'last = keccak256(abi.encodePacked(blockhash(value++), value));',
     ('value++', 'UnaryOperation', ENCODING)),
    ('packed-assigned-number', 'last = keccak256(abi.encodePacked(blockhash(value = 1), value));',
     ('value = 1', 'Assignment', ENCODING)),
    ('yul-blockhash', 'bytes32 found;\n        assembly { found := blockhash(value) }\n        last = found;',
     ('blockhash(value)', 'YulFunctionCall', 'unsupported Yul builtin blockhash')),
    ('yul-blobhash', 'bytes32 found;\n        assembly { found := blobhash(value) }\n        last = found;',
     ('blobhash(value)', 'YulFunctionCall', 'unsupported Yul builtin blobhash')),
    ('blobhash', 'last = blobhash(value);', ('blobhash', 'Identifier', BUILTIN)),
    ('packed-blobhash', 'last = keccak256(abi.encodePacked(blobhash(value), value));',
     ('blobhash(value)', 'FunctionCall', ENCODING)),
    ('gasleft', 'count = gasleft();', ('gasleft', 'Identifier', BUILTIN)),
    ('packed-gasleft', 'last = keccak256(abi.encodePacked(blockhash(value), gasleft()));',
     ('gasleft()', 'FunctionCall', ENCODING)),
]
ISTANBUL_CASES = [
    ('solc-0.7.6', 'last = blockhash(value);', ('blockhash(value)', 'FunctionCall',
     'Solidity 0.7.6 builtin call is outside the scalar slice')),
]


def source(version, statements):
    return ('// SPDX-License-Identifier: MIT\n'
            f'pragma solidity {version.split("+")[0]};\n\n'
            'contract C {\n    bytes32 public last;\n    uint256 public count;\n\n'
            '    function _bump() internal returns (uint256) {\n        count += 1;\n        return count;\n    }\n\n'
            f'    function run(uint256 value) external {{\n        {statements}\n    }}\n}}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--keep-going', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='blockhash-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    cases = [(*case, CURRENT) for case in CASES] + [(*case, ISTANBUL) for case in ISTANBUL_CASES]
    if args.only and args.only not in {case[0] for case in cases}:
        parser.error(f'unknown case {args.only}')
    results, problems = [], []
    for name, statements, expected, (version, evm, pipelines) in cases:
        if args.only and args.only != name:
            continue
        for via_ir in pipelines:
            pipeline = 'via-ir' if via_ir else 'legacy'
            directory = output / name / pipeline
            directory.mkdir(parents=True, exist_ok=True)
            text = source(version, statements)
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ solc := "{version}", evmVersion := "{evm}", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function run(uint256)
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
            print(f'pass blockhash-{name} [{pipeline}]', flush=True)
    if problems:
        raise SystemExit('\n'.join(problems))
    print(f'block hash rejections passed: {output}')


if __name__ == '__main__':
    main()
