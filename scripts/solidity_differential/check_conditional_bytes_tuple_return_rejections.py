"""Positive control and located rejections for conditional multi-result tuples whose
components include `bytes memory` (`ConditionalBytesTupleSequence.sol`).

Each case is imported on its own (solc 0.8.34, via-IR and legacy). The positive control must
elaborate and leave an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the rejected node, its construct and message, and leave no olean.

The positive control pins the admitted shape: `return cond ? (true, bytes("")) : (false, data);`
from a low-level `.call`, where the `bytes` component expands into the helper's pointer and size
result slots. The near misses pin that the buffer expansion does not admit a component the
multi-result lowering rejects — a stateful call and an assignment in a tuple position stay
rejected with the same located diagnostic, because both branches of a conditional are lowered
with the source's evaluation order. An arity or component-type mismatch between the branches and
the helper's results is not a case here: solc rejects such a conditional before the importer
sees the AST.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'order': ('stateful or assignment expression in multi-return tuple requires explicit '
              'evaluation-order support'),
}

# name, body of `f`, expected: None (positive control) or
# (marker, message key, construct).
CASES = [
    # The admitted shape: the buffer component is the call's own returndata.
    ('conditional-bytes-tuple',
     '(bool success, bytes memory data) = target.call(payload);\n'
     '        return success && data.length == 0 ? (true, bytes("")) : (false, data);',
     None),
    # A stateful call in a tuple position is still rejected: the conditional does not make
    # its evaluation order explicit.
    ('stateful-component',
     '(bool success, bytes memory data) = target.call(payload);\n'
     '        return success && data.length == 0 ? (true, bytes("")) : (false, rewrite(data));',
     ('rewrite(data)', 'order', 'FunctionCall')),
    # An assignment in a tuple position is rejected the same way.
    ('assignment-component',
     '(bool success, bytes memory data) = target.call(payload);\n'
     '        bytes memory scratch;\n'
     '        return success && data.length == 0 ? (true, bytes("")) '
     ': (false, (scratch = data));',
     ('(scratch = data)', 'order', 'TupleExpression')),
]

PIPELINES = {'via-ir': 'true', 'legacy': 'false'}

SOURCE = ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
          'contract Fixture {\n'
          '    uint256 public stored;\n\n'
          '    function rewrite(bytes memory data) internal returns (bytes memory) {\n'
          '        stored = stored + 1;\n'
          '        return data;\n'
          '    }\n\n'
          '    function helper(address target, bytes memory payload)\n'
          '        internal\n'
          '        returns (bool, bytes memory)\n'
          '    {\n'
          '        BODY\n'
          '    }\n\n'
          '    function f(address target, bytes memory payload)\n'
          '        external\n'
          '        returns (bool, uint256)\n'
          '    {\n'
          '        (bool ok, bytes memory data) = helper(target, payload);\n'
          '        return (ok, data.length);\n'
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
              Path(tempfile.mkdtemp(prefix='conditional-bytes-tuple-rejections-',
                                    dir=root / '.lake')))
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
            print(f'pass conditional-bytes-tuple-rejections-{pipeline}-{name}', flush=True)
    print(f'conditional bytes tuple rejections passed: {output}')


if __name__ == '__main__':
    main()
