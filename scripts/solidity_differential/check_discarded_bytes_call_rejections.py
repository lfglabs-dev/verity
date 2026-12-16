"""Positive controls and located rejections for discarded `bytes memory` results of
typed non-static interface calls.

A `payable` or `nonpayable` typed interface call used as a whole expression statement,
with at least one scalar argument plus one `abi.encodeCall` bytes payload and a single
discarded `bytes memory` result, imports under via-IR and legacy. The positive controls
also pin that existing void and static/non-view word paths are unchanged.

Unsupported shapes fail with an exact `Fixture.sol:line:column` diagnostic: a
scalar-only `bytes` return, a concrete contract method, an interface method taking only
the encoded payload (no scalar), a plain `bytes` argument that is not `abi.encodeCall`,
two `abi.encodeCall` payloads, a dynamic-parameter `abi.encodeCall` payload, a `string`
or `view bytes` return, two return values, call options, a used `bytes` result, and the
admitted shape under `pragma abicoder v1` (both pipelines fail closed with a located
diagnostic). `check_discarded_bytes_call.py` runs the
admitted shapes A/B/C against solc.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

NONVIEW = 'typed interface calls to non-view functions are outside this slice'
EXTERNAL = 'external contract calls are outside this slice'
OPTIONS = EXTERNAL
TUPLE = ('typed interface staticcall tuple return elements must be uint256, '
         'uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address')
SINGLE = ('typed interface staticcall must return exactly one uint256, '
          'uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address')

# name, statements, expected: None (positive control) or (marker, construct, message)
CASES = [
    ('payable-encodecall', 'ITarget(target).runWithCall(value, abi.encodeCall(ILeaf.forward, (target, value)));\n'
     '        last = 1;', None),
    ('nonpayable-encodecall', 'ITarget(target).runNonpayable(value, abi.encodeCall(ILeaf.forward, (target, value)));\n'
     '        last = 1;', None),
    ('void-call', 'ITarget(target).ping(value);\n        last = 1;', None),
    ('void-call-bytes', 'ITarget(target).pingData(data);\n        last = 1;', None),
    ('static-word', 'last = ITarget(target).peek();', None),
    ('nonview-word', 'last = ITarget(target).next();', None),
    ('scalar-only-bytes', 'ITarget(target).run(value);',
     ('ITarget(target).run', 'MemberAccess', NONVIEW)),
    ('plain-bytes-arg', 'ITarget(target).runWithData(value, data);',
     ('ITarget(target).runWithData', 'MemberAccess', NONVIEW)),
    ('only-encoded-payload',
     'ITarget(target).runOnlyPayload(abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runOnlyPayload', 'MemberAccess', NONVIEW)),
    ('concrete-contract-method',
     'CTarget(target).runWithCall(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('CTarget(target).runWithCall', 'MemberAccess', NONVIEW)),
    ('two-encodecall-payloads',
     'ITarget(target).runWithTwoPayloads(value, abi.encodeCall(ILeaf.forward, (target, value)), '
     'abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runWithTwoPayloads', 'MemberAccess', NONVIEW)),
    ('string-return',
     'ITarget(target).runString(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runString', 'MemberAccess', NONVIEW)),
    ('two-returns',
     'ITarget(target).runTwo(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runTwo', 'MemberAccess', TUPLE)),
    ('view-bytes-return',
     'ITarget(target).runView(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runView', 'MemberAccess', SINGLE)),
    ('call-options',
     'ITarget(target).runWithCall{value: 1}(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runWithCall{value: 1}', 'FunctionCallOptions', OPTIONS)),
    ('used-bytes-result',
     'bytes memory b = ITarget(target).runWithCall(value, abi.encodeCall(ILeaf.forward, (target, value)));\n'
     '        last = b.length;',
     ('ITarget(target).runWithCall', 'MemberAccess', EXTERNAL)),
    ('indirect-payload',
     'bytes memory p = abi.encodeCall(ILeaf.forward, (target, value));\n'
     '        ITarget(target).runWithCall(value, p);',
     ('ITarget(target).runWithCall', 'MemberAccess', NONVIEW)),
    ('dynamic-encodecall-payload',
     'ITarget(target).runWithCall(value, abi.encodeCall(ILeaf.forwardData, (target, data)));',
     ('abi.encodeCall(ILeaf.forwardData', 'FunctionCall',
      'abi.encodeCall payload parameter type bytes is outside this slice')),
    ('coder-v1-discarded-bytes',
     'ITarget(target).runWithCall(value, abi.encodeCall(ILeaf.forward, (target, value)));',
     ('ITarget(target).runWithCall', 'FunctionCall',
      'typed interface call with a discarded bytes result under ABI coder v1 is outside this slice')),
]
ABICODER_V1_CASES = {'coder-v1-discarded-bytes'}


def source(statements, abicoder_v1=False):
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n'
            + ('pragma abicoder v1;\n' if abicoder_v1 else '') + '\n'
            'interface ILeaf {\n'
            '    function forward(address to, uint256 amount) external returns (bool);\n'
            '    function forwardData(address to, bytes calldata data) external returns (bool);\n'
            '}\n\n'
            'interface ITarget {\n'
            '    function next() external returns (uint256);\n'
            '    function ping(uint256 value) external;\n'
            '    function pingData(bytes calldata data) external;\n'
            '    function peek() external view returns (uint256);\n'
            '    function run(uint256 value) external returns (bytes memory);\n'
            '    function runWithData(uint256 value, bytes calldata data) external returns (bytes memory);\n'
            '    function runOnlyPayload(bytes calldata data) external returns (bytes memory);\n'
            '    function runWithCall(uint256 value, bytes calldata data) external payable returns (bytes memory);\n'
            '    function runNonpayable(uint256 value, bytes calldata data) external returns (bytes memory);\n'
            '    function runWithTwoPayloads(uint256 value, bytes calldata a, bytes calldata b) external returns (bytes memory);\n'
            '    function runString(uint256 value, bytes calldata data) external returns (string memory);\n'
            '    function runTwo(uint256 value, bytes calldata data) external returns (bytes memory, uint256);\n'
            '    function runView(uint256 value, bytes calldata data) external view returns (bytes memory);\n'
            '}\n\n'
            'contract CTarget {\n'
            '    function runWithCall(uint256 value, bytes calldata data) external returns (bytes memory) {\n'
            '        return abi.encode(value, data);\n'
            '    }\n'
            '}\n\n'
            'contract C {\n'
            '    uint256 private last;\n'
            '    function run(address target, uint256 value, bytes calldata data) external {\n'
            f'        {statements}\n    }}\n}}\n')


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
    root = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='discarded-bytes-rejections-', dir=root / '.lake')))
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
            text = source(statements, abicoder_v1=name in ABICODER_V1_CASES)
            (directory / 'Fixture.sol').write_text(text)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {str(via_ir).lower()}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function run(address,uint256,bytes)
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
                    raise SystemExit(f'{name}: expected rejection missing [{pipeline}]\n'
                                     f'want: {diagnostic}\nlog:\n{log}')
            results.append({'name': name, 'pipeline': pipeline, 'diagnostic': diagnostic})
            print(f'pass discarded-bytes-{name} [{pipeline}]', flush=True)
    (output / 'results.json').write_text(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
