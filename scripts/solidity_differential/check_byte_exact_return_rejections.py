"""Located rejections and positive controls for the byte-exact `return(offset, size)` slice.

Each case is imported on its own (solc 0.8.34, via-IR and legacy). A positive control must
elaborate and leave an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the rejected node, its construct and message, and leave no olean.

The positive control pins the admitted shape: a literal slice of scratch bytes the block wrote on
every path. The near misses pin what stays out — a range the block never wrote, a range above the
scratch words, and a non-literal (dynamic) range.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'unwritten': ('Yul return of a memory slice requires a preceding scratch write covering '
                  'every returned byte'),
    'unsupported': 'unsupported Yul expression statement return',
}

WORD = '0xff00a500fe' + '00' * 27

# name, body of `f`, expected: None (positive control) or (marker, message key, construct).
CASES = [
    # A literal three-byte slice of a word this block wrote.
    ('slice-written', f'assembly {{ mstore(0, {WORD}) return(1, 3) }}', None),
    # A zero length reads nothing, so it is admitted without a preceding write.
    ('slice-zero-length', 'assembly { return(64, 0) }', None),
    # The bytes were never written by this block.
    ('slice-unwritten', 'assembly { mstore(32, 0x11) return(1, 3) }',
     ('return(1, 3)', 'unwritten', 'YulExpressionStatement')),
    # Above the scratch words: `return(64, 3)` reads past the modelled scratch range.
    ('slice-above-scratch', 'assembly { mstore(64, 0x11) return(64, 3) }',
     ('return(64, 3)', 'unsupported', 'YulExpressionStatement')),
    # A non-literal range is outside this slice.
    ('slice-dynamic', 'assembly { mstore(0, 0x11) return(returndatasize(), 3) }',
     ('return(returndatasize(), 3)', 'unsupported', 'YulExpressionStatement')),
    # A `return` that does not end the function: code after it in the same root.
    ('slice-non-terminal', f'assembly {{ mstore(0, {WORD}) return(1, 3) }} ok = 1;',
     ('return(1, 3)', 'unsupported', 'YulExpressionStatement')),
    # Bytes written only inside an `if`: that write does not count after the branch.
    ('slice-conditional-write',
     f'assembly {{ if calldatasize() {{ mstore(0, {WORD}) }} return(1, 3) }}',
     ('return(1, 3)', 'unwritten', 'YulExpressionStatement')),
]

PIPELINES = {'via-ir': 'true', 'legacy': 'false'}

SOURCE = ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
          'contract Fixture {\n'
          '    error Late(uint256 value);\n'
          '    uint256 public stored;\n\n'
          '    function f() external returns (uint256 ok) {\n'
          '        BODY\n'
          '    }\n'
          '}\n')


def location(text, marker):
    start = text.index(marker)
    before = text[:start].encode()
    line = before.count(b'\n') + 1
    column = len(before) - (before.rfind(b'\n') + 1) + 1
    return line, column


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only')
    parser.add_argument('--pipeline', action='append', choices=sorted(PIPELINES))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='byte-exact-return-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for pipeline in args.pipeline or sorted(PIPELINES):
        for name, body, expected in CASES:
            if args.only and args.only != name:
                continue
            text = SOURCE.replace('        BODY\n', f'        {body}\n')
            directory = output / pipeline / name
            directory.mkdir(parents=True)
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {PIPELINES[pipeline]},
           optimizerRuns := some 466, bytecodeHash := "none" }}
  contract Fixture
  function f()
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=root, text=True, capture_output=True, timeout=900)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{pipeline}/{name}: positive control failed\n{log}')
                diagnostic = None
            else:
                marker, key, construct = expected
                line, column = location(text, marker)
                diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {MESSAGES[key]}')
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    raise SystemExit(f'{pipeline}/{name}: expected exact located rejection '
                                     f'{diagnostic!r}\n{log}')
            results.append({'pipeline': pipeline, 'case': name, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass byte-exact-return-rejections-{pipeline}-{name}', flush=True)
    print(f'byte-exact return rejections passed: {output}')


if __name__ == '__main__':
    main()
