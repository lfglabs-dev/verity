"""Located rejections and positive controls for the definite-revert analysis of a block.

Each case is imported on its own (solc 0.8.34, via-IR and legacy). A positive control must
elaborate and leave an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the rejected node, its construct and message, and leave no olean.

The positive controls pin the block rule: a body that returns on one path and reverts on
another is not unconditionally reverting, so a caller may run on after it. The near miss pins
the other side — a statement after a revert that no `return`, `break` or `continue` precedes is
still unreachable.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'after-root-return': 'statement after root return',
    'after-helper-revert': 'statement after helper revert',
}

# name, body of `f`, expected: None (positive control) or
# (marker, message key, construct).
CASES = [
    # A helper that returns on one path and reverts on another, called as a statement: the
    # caller continues. The call is an `ExpressionStatement`, so the root walk asks
    # `stmtAlwaysReverts` about it and the block rule decides.
    ('early-return-helper-caller',
     'gate(flag ? 0 : 5); stored = 7; ok = true;',
     None),
    # The same helper through a declaration initializer.
    ('early-return-helper-declaration',
     'uint256 v = pick(flag ? 0 : 5); stored = v; ok = v == 7;',
     None),
    # The same two statements in the root body: the guarded `return` leaves a live path.
    ('early-return-root-body',
     'if (flag) { return; } revert Late(1);',
     None),
    # A trailing revert with no earlier jump still ends the body.
    ('revert-then-statement',
     'revert Late(1); stored = 2;',
     ('stored = 2;', 'after-root-return', 'ExpressionStatement')),
    # An always-reverting helper is inlined, so the statement after the call is unreachable
    # in the root body too.
    ('helper-revert-then-statement',
     'always(); stored = 3;',
     ('stored = 3;', 'after-root-return', 'ExpressionStatement')),
    # Inside a scalar-returning helper the same protocol stops at its own revert.
    ('helper-statement-after-revert',
     'uint256 v = helper(); stored = v;',
     ('return 1;', 'after-helper-revert', 'Return')),
]

PIPELINES = {'via-ir': 'true', 'legacy': 'false'}

HELPER_SOURCE = ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
                 'contract Fixture {\n'
                 '    error Late(uint256 value);\n'
                 '    uint256 public stored;\n'
                 '    bool public ok;\n\n'
                 '    function pick(uint256 a) internal pure returns (uint256) {\n'
                 '        if (a == 0) return 7;\n'
                 '        revert Late(a);\n'
                 '    }\n\n'
                 '    function gate(uint256 a) internal pure {\n'
                 '        if (a == 0) return;\n'
                 '        revert Late(a);\n'
                 '    }\n\n'
                 '    function always() internal pure {\n'
                 '        revert Late(0);\n'
                 '    }\n\n'
                 '    function helper() internal returns (uint256) {\n'
                 '        always();\n'
                 '        return 1;\n'
                 '    }\n\n'
                 '    function f(bool flag) external {\n'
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
              Path(tempfile.mkdtemp(prefix='early-return-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for pipeline in args.pipeline or sorted(PIPELINES):
        for name, body, expected in CASES:
            if args.only and args.only != name:
                continue
            text = HELPER_SOURCE.replace('        BODY\n', f'        {body}\n')
            directory = output / pipeline / name
            directory.mkdir(parents=True)
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {PIPELINES[pipeline]},
           optimizerRuns := some 466, bytecodeHash := "none" }}
  contract Fixture
  function f(bool)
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
            print(f'pass early-return-rejections-{pipeline}-{name}', flush=True)
    print(f'early-return rejections passed: {output}')


if __name__ == '__main__':
    main()
