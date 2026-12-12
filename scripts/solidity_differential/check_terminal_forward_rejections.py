"""Located rejections and positive controls for the Yul `delegatecall` transport.

Each case is imported on its own (solc 0.8.34, via-IR and legacy). A positive control must
elaborate and leave an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the rejected node, its construct and message, and leave no olean.

The positive control pins the admitted shape: a `bytes memory` payload delegated with forwarded
`gas()` and no output range. The near misses pin the two ways a delegate must not be admitted —
a literal gas allowance instead of the call boundary's, and an input range that is neither a
payload nor bytes this block wrote. The arity is not a case here: solc rejects a five-argument
`delegatecall` before the importer sees it.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'gas': 'Yul delegatecall must forward gas(); the call boundary supplies the allowance',
    'input': ('Yul delegatecall input must be a bytes memory payload or bytes this block wrote '
              'below 0x80'),
    'post-call-write': ('storage reads, storage writes and logs after an external CALL are '
                        'supported only when every external interaction of the function is a '
                        'closed transport: another interaction follows a CALL that may re-enter '
                        'this contract'),
}

# name, body of `f`, expected: None (positive control) or
# (marker, message key, construct).
CASES = [
    # A payload delegated with the call boundary's allowance and no output range.
    ('delegatecall-payload',
     'assembly { ok := delegatecall(gas(), target, add(payload, 0x20), mload(payload), 0, 0) }',
     None),
    # A literal allowance is a different call, not the frame's own.
    ('delegatecall-no-gas',
     'assembly { ok := delegatecall(5000, target, add(payload, 0x20), mload(payload), 0, 0) }',
     ('5000', 'gas', 'YulLiteral')),
    # Reading a literal range this block never wrote would send compiler scratch bytes.
    ('delegatecall-input-range',
     'assembly { ok := delegatecall(gas(), target, 0x99, 32, 0, 0) }',
     ('0x99', 'input', 'YulLiteral')),
    # An arbitrary-target delegate opens a reentrancy window: a storage write after it is
    # rejected rather than treated as the closed self-dispatch the `multicall` loop allows.
    ('delegatecall-post-call-write',
     'assembly { ok := delegatecall(gas(), target, add(payload, 0x20), mload(payload), 0, 0) } '
     'stored = 1;',
     ('function f(address target, bytes memory payload)', 'post-call-write', 'FunctionDefinition')),
    # The same delegate inside a loop is not a self-dispatch `multicall` loop: it stays an
    # arbitrary interaction and the loop body is rejected, not admitted as a batch.
    ('delegatecall-in-loop',
     'for (uint256 i = 0; i < 2; i++) { assembly { ok := delegatecall(gas(), target, '
     'add(payload, 0x20), mload(payload), 0, 0) } }',
     ('function f(address target, bytes memory payload)', 'post-call-write', 'FunctionDefinition')),
]

PIPELINES = {'via-ir': 'true', 'legacy': 'false'}

SOURCE = ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
          'contract Fixture {\n'
          '    error Late(uint256 value);\n'
          '    uint256 public stored;\n\n'
          '    function f(address target, bytes memory payload) external returns (uint256 ok) {\n'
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
              Path(tempfile.mkdtemp(prefix='terminal-forward-rejections-', dir=root / '.lake')))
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
  function f(address,bytes)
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
            print(f'pass terminal-forward-rejections-{pipeline}-{name}', flush=True)
    print(f'terminal forward rejections passed: {output}')


if __name__ == '__main__':
    main()
