"""Positive controls and located rejections around `return msg.data` (#3017).

Each case is imported on its own, via-IR and legacy. A positive control (`return msg.data`
from a zero-parameter root, `return _msgData()`) must elaborate and leave an olean; a
rejection must fail with the exact `Fixture.sol:line:column` position, its construct and
message, and leave no olean. The rejections are the near misses whose return data the
importer does not produce: `msg.data` returned from a root with parameters or through a named
return parameter, a `msg.data` slice returned or ABI encoded, a conditional mixing a slice,
and a `msg.data` helper taking an argument. Their exact runtime behaviour is covered by
`check_msg_data_return.py` for every admitted shape.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HEADER = '// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\n\ncontract C {\n'
CONTEXT = ('    function _msgData() internal pure returns (bytes calldata) {\n'
           '        return msg.data;\n    }\n\n')
CONTEXT_MEMBER = 'unsupported message context member data'
BYTES_RETURN = 'bytes return requires msg.data or an inlined _msgData() helper'

# name, signature, contract body, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('root-return', '',
     '    function f() external pure returns (bytes memory) {\n        return msg.data;\n    }\n',
     None),
    ('helper-return', '',
     CONTEXT + '    function f() external pure returns (bytes memory) {\n'
     '        return _msgData();\n    }\n', None),
    ('parameterized-root', 'uint256',
     '    function f(uint256 x) external pure returns (bytes memory) {\n'
     '        x;\n        return msg.data;\n    }\n',
     ('msg.data;', 'MemberAccess', CONTEXT_MEMBER)),
    ('named-return-parameter', '',
     '    function f() external pure returns (bytes memory b) {\n        return msg.data;\n    }\n',
     ('msg.data;', 'MemberAccess', CONTEXT_MEMBER)),
    ('slice-return', '',
     '    function f() external pure returns (bytes memory) {\n        return msg.data[4:];\n    }\n',
     ('msg.data[4:]', 'IndexRangeAccess', BYTES_RETURN)),
    ('slice-encoding', '',
     '    function f() external pure returns (bytes memory) {\n'
     '        return abi.encode(msg.data[4:]);\n    }\n',
     ('msg.data[4:]', 'IndexRangeAccess', 'unsupported ABI encoding argument type bytes calldata slice')),
    ('conditional-slice', 'bool',
     '    function f(bool c) external pure returns (bytes memory) {\n'
     '        return c ? msg.data : msg.data[4:];\n    }\n',
     ('msg.data :', 'MemberAccess', CONTEXT_MEMBER)),
    ('helper-argument', '',
     '    function _withArg(uint256) internal pure returns (bytes calldata) {\n'
     '        return msg.data;\n    }\n\n'
     '    function f() external pure returns (bytes memory) {\n        return _withArg(1);\n    }\n',
     ('_withArg(1)', 'FunctionCall', 'msg.data helper call must take zero arguments')),
]
PROFILES = {
    'via-ir': 'using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }',
    'legacy': 'using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }',
}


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
    workspace = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='msg-data-return-rejections-', dir=workspace / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, signature, body, expected in CASES:
        if args.only and args.only != name:
            continue
        text = HEADER + body + '}\n'
        for pipeline, profile in PROFILES.items():
            directory = output / f'{name}-{pipeline}'
            directory.mkdir()
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  {profile}
  contract C
  function f({signature})
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=workspace, text=True, capture_output=True, timeout=600)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{name} ({pipeline}): positive control failed\n{log}')
                diagnostic = None
            else:
                marker, construct, message = expected
                line, column = location(text, marker)
                diagnostic = f'Fixture.sol:{line}:{column}: {construct}: [solidity-import:unsupported] {message}'
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    raise SystemExit(f'{name} ({pipeline}): expected exact located rejection {diagnostic!r}\n{log}')
            results.append({'case': name, 'pipeline': pipeline, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass msg-data-return-rejections-{name}-{pipeline}', flush=True)
    print(f'msg.data return rejections passed: {output}')


if __name__ == '__main__':
    main()
