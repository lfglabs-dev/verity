"""Located rejections and positive controls for selecting a real `fallback()`, payable or not.

Selection is by declaration kind (`FunctionDefinition.kind == "fallback"` with an empty name), never
by the spelling of a function name and never by a fabricated selector. Each case is imported on its
own (solc 0.8.34, via-IR and legacy): a positive control must elaborate and leave an olean, a near
miss must fail at the exact `Fixture.sol:line:column` of the rejected declaration.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

WORD_RETURN = 'assembly { mstore(0, calldatasize()) return(0, 32) }'

# name, source, expected: None (positive control) or (marker, message, construct), spelling
# (empty string means whole-contract discovery: no `function` clause at all).
CASES = [
    # An ordinary function named `fallback` beside the real fallback: the declaration kind wins.
    ('fallback-collision',
     'contract Fixture {\n'
     '    function fallback() external payable returns (uint256) { return 7; }\n'
     f'    fallback() external payable {{ {WORD_RETURN} }}\n'
     '}\n',
     None, 'function fallback()'),
    # A contract whose only entry point is the payable fallback, discovered whole-contract.
    ('fallback-only',
     'contract Fixture {\n'
     f'    fallback() external payable {{ {WORD_RETURN} }}\n'
     '}\n',
     None, ''),
    # An overridden fallback: the derived declaration is the effective one and is admitted.
    ('fallback-overridden',
     'abstract contract Base {\n'
     '    fallback() external payable virtual;\n'
     '}\n'
     'contract Fixture is Base {\n'
     f'    fallback() external payable override {{ {WORD_RETURN} }}\n'
     '}\n',
     None, 'function fallback()'),
    # A typed fallback is a different declaration: it takes an argument the root does not.
    ('fallback-typed',
     'contract Fixture {\n'
     '    fallback(bytes calldata data) external payable returns (bytes memory) { return data; }\n'
     '}\n',
     ('fallback(bytes calldata data) external payable',
      'only a parameterless fallback() is supported', 'FunctionDefinition'), 'function fallback()'),
    # A non-payable fallback is admitted: its `stateMutability` keeps solc's value guard.
    ('fallback-nonpayable',
     'contract Fixture {\n'
     f'    fallback() external {{ {WORD_RETURN} }}\n'
     '}\n',
     None, 'function fallback()'),
    # The same through whole-contract discovery, beside an ordinary root.
    ('fallback-nonpayable-whole-contract',
     'contract Fixture {\n'
     '    function named(uint256 x) external pure returns (uint256) { return x; }\n'
     f'    fallback() external {{ {WORD_RETURN} }}\n'
     '}\n',
     None, ''),
    # A non-payable fallback overriding a non-payable virtual one.
    ('fallback-nonpayable-overridden',
     'abstract contract Base {\n'
     '    fallback() external virtual;\n'
     '}\n'
     'contract Fixture is Base {\n'
     f'    fallback() external override {{ {WORD_RETURN} }}\n'
     '}\n',
     None, ''),
    # Payability does not lift the remaining shape rejections: a typed non-payable fallback...
    ('fallback-nonpayable-typed',
     'contract Fixture {\n'
     '    fallback(bytes calldata data) external returns (bytes memory) { return data; }\n'
     '}\n',
     ('fallback(bytes calldata data) external returns',
      'only a parameterless fallback() is supported', 'FunctionDefinition'), ''),
    # ...and a non-payable fallback beside `receive()`.
    ('fallback-nonpayable-with-receive',
     'contract Fixture {\n'
     '    receive() external payable {}\n'
     f'    fallback() external {{ {WORD_RETURN} }}\n'
     '}\n',
     ('fallback() external {',
      'a contract with receive() and fallback() is outside this slice',
      'FunctionDefinition'), 'function fallback()'),
    # `receive()` and `fallback()` route empty calldata differently on the EVM.
    ('fallback-with-receive',
     'contract Fixture {\n'
     '    receive() external payable {}\n'
     f'    fallback() external payable {{ {WORD_RETURN} }}\n'
     '}\n',
     ('fallback() external payable {',
      'a contract with receive() and fallback() is outside this slice',
      'FunctionDefinition'), 'function fallback()'),
    # An ordinary function spelled `receive` would compile as a special entrypoint.
    ('ordinary-function-receive',
     'contract Fixture {\n'
     '    function receive() external payable {}\n'
     '}\n',
     ('function receive() external payable',
      'a function named receive is a dispatch kind, not an ordinary entrypoint',
      'FunctionDefinition'), 'function receive()'),
    # The same collision reached through whole-contract discovery.
    ('ordinary-function-fallback-whole-contract',
     'contract Fixture {\n'
     '    function fallback() external payable returns (uint256) { return 7; }\n'
     '}\n',
     ('function fallback() external payable',
      'a function named fallback is a dispatch kind, not an ordinary entrypoint',
      'FunctionDefinition'), ''),
    # A receive-only contract has no fallback to select.
    ('fallback-missing-receive-only',
     'contract Fixture {\n'
     '    receive() external payable {}\n'
     '}\n',
     ('no function Fixture.fallback(); candidates: []',
      'no function Fixture.fallback(); candidates: []', 'error'), 'function fallback()'),
]

PIPELINES = {'via-ir': 'true', 'legacy': 'false'}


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
              Path(tempfile.mkdtemp(prefix='fallback-root-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for pipeline in args.pipeline or sorted(PIPELINES):
        for name, source, expected, spelling in CASES:
            if args.only and args.only != name:
                continue
            text = '// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n' + source
            directory = output / pipeline / name
            directory.mkdir(parents=True)
            (directory / 'Fixture.sol').write_text(text)
            clause = f'\n  {spelling}' if spelling else ''
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {PIPELINES[pipeline]},
           optimizerRuns := some 466, bytecodeHash := "none" }}
  contract Fixture{clause}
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
                marker, message, construct = expected
                if construct == 'error':
                    # A selection error has no source node of its own.
                    diagnostic = message
                    if result.returncode == 0 or artifact.exists() or message not in log:
                        raise SystemExit(f'{pipeline}/{name}: expected {message!r}\n{log}')
                else:
                    line, column = location(text, marker)
                    diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                                  f'[solidity-import:unsupported] {message}')
                    if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                        raise SystemExit(f'{pipeline}/{name}: expected exact located rejection '
                                         f'{diagnostic!r}\n{log}')
            results.append({'pipeline': pipeline, 'case': name, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass fallback-root-rejections-{pipeline}-{name}', flush=True)
    print(f'fallback root rejections passed: {output}')


if __name__ == '__main__':
    main()
