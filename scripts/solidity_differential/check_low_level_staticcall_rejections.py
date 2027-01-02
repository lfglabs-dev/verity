"""Located rejections and positive controls for `this` as a value and low-level `staticcall`.

Each case is imported on its own (solc 0.8.34, via-IR and legacy). A positive control must
elaborate and leave an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the rejected node, its construct and message, and leave no olean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'options': 'low-level staticcall options are outside this slice',
    'external': 'external contract calls are outside this slice',
    'this-member': 'member {member} of this is outside this slice',
    'reassigned': 'reassigned low-level staticcall return data is outside this slice',
    'assign-reassigned': 'reassigned call return data locals are outside this slice',
    'assign-success': 'low-level call success must be assigned to a bool local declared earlier',
    'assign-options': 'low-level call options other than a single `value` are outside this slice',
    'assign-order': 'low-level call operands require explicit evaluation-order support',
    'assign-nonliteral': 'call return data must be assigned to a non-literal bytes memory local',
    'assign-delegatecall-reassigned':
        'reassigned self-delegatecall return data is outside this slice',
    'zero-slot': 'Yul word load from a default-empty or struct bytes buffer is outside this slice',
    # A self-delegatecall rebind now materializes solc's `extract_returndata`, so its pointer is
    # a call-return-data buffer and takes that word-load barrier first.
    'call-return-data': 'Yul word load from low-level staticcall return data is outside this slice',
    'payload': 'low-level staticcall payload must be bytes memory, found {found}',
    'yul-mload': 'Yul word load from low-level staticcall return data is outside this slice',
    'effectful-abi': 'effectful ABI encoding argument is unsupported',
    'codehash-after-call': 'code hash read after an external call or create2 is unsupported',
}

# name, statements of `f`'s body, expected: None (positive control) or
# (marker, message key, construct, format arguments).
CASES = [
    ('this-encode', 'ok = keccak256(abi.encode(h, this)) != bytes32(0);', None),
    ('this-compare', 'ok = this == C(token);', None),
    ('staticcall-tuple',
     '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); ok = s && r.length > 0;',
     None),
    ('staticcall-success-only', '(bool s, ) = token.staticcall(abi.encode(h)); ok = s;',
     None),
    ('staticcall-store-after', '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'stored = r.length; ok = s;', None),
    ('staticcall-struct-selector-member',
     'Box memory b = Box(bytes4(h)); '
     '(bool s, ) = token.staticcall(abi.encodeWithSelector(b.selector, h)); ok = s;',
     None),
    ('staticcall-yul-mload-length',
     '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'uint256 n; assembly { n := mload(r) } ok = s && n > 0;',
     None),
    ('staticcall-then-codehash',
     '(bool s, ) = token.staticcall(abi.encode(h)); ok = s && token.codehash != bytes32(0);',
     None),
    ('call-then-staticcall-store',
     'IHook(token).hook(); (bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'stored = r.length; ok = s;',
     None),
    ('staticcall-erc1271-bytes-calldata',
     '(bool s, bytes memory r) = token.staticcall('
     'abi.encodeWithSelector(bytes4(0x1626ba7e), h, msg.data)); '
     'ok = s && bytes4(r) == bytes4(0x1626ba7e);',
     None),
    ('self-delegatecall-coexists',
     '(bool s, ) = address(this).delegatecall(abi.encodeWithSelector(C.g.selector)); ok = s;',
     None),
    # An external CALL to this contract, not its address word.
    ('this-call', 'ok = this.g() > 0;', ('this.g', 'external', 'MemberAccess', {})),
    ('this-paren-call', 'ok = (this).g() > 0;', ('(this).g', 'external', 'MemberAccess', {})),
    ('this-function-address', 'ok = this.g.address == token;',
     ('this.g.address', 'this-member', 'MemberAccess', {'member': 'g'})),
    ('staticcall-gas-option', '(bool s, ) = token.staticcall{gas: 5000}(abi.encode(h)); ok = s;',
     ('token.staticcall{gas: 5000}', 'options', 'FunctionCallOptions', {})),
    ('staticcall-statement', 'token.staticcall(abi.encode(h)); ok = true;',
     ('token.staticcall', 'external', 'MemberAccess', {})),
    # `(s, r) = ...` over locals declared earlier is admitted (the assignment form); the
    # near misses below pin the slice's edges.
    ('staticcall-assignment',
     'bool s; bytes memory r; (s, r) = token.staticcall(abi.encode(h)); ok = s;',
     None),
    ('assignment-call',
     'bool s; bytes memory r; (s, r) = token.call(abi.encode(h)); ok = s;',
     None),
    ('assignment-value-call',
     'bool s; bytes memory r; (s, r) = token.call{value: 1}(abi.encode(h)); ok = s;',
     None),
    ('assignment-success-only',
     'bool s; (s, ) = token.call(abi.encode(h)); ok = s;',
     None),
    ('assignment-data-only',
     'bytes memory r; (, r) = token.call(abi.encode(h)); ok = r.length > 0;',
     None),
    ('assignment-rebound',
     'bool s; bytes memory r; (s, r) = token.call(abi.encode(h)); '
     '(s, r) = token.staticcall(abi.encode(h)); ok = s;',
     None),
    ('assignment-reassigned-declaration',
     '(bool s, bytes memory r) = token.call(abi.encode(h)); '
     '(s, r) = token.call(abi.encode(h)); ok = s;',
     ('bytes memory r)', 'assign-reassigned', 'VariableDeclaration', {})),
    ('assignment-storage-target',
     'bool s; bytes memory r; (flag, r) = token.call(abi.encode(h)); ok = s;',
     ('flag, r)', 'assign-success', 'Identifier', {})),
    ('assignment-gas-option',
     'bool s; bytes memory r; (s, r) = token.call{gas: 5000}(abi.encode(h)); ok = s;',
     ('token.call{gas: 5000}', 'assign-options', 'FunctionCallOptions', {})),
    ('assignment-effectful-operand',
     'bool s; bytes memory r; (s, r) = token.call(abi.encode(h = bytes32(0))); ok = s;',
     ('abi.encode(h = bytes32(0))', 'assign-order', 'FunctionCall', {})),
    # The assignment form carries the same word-load barriers as the declaration form, and the
    # zero-slot taint is flow-insensitive: a conditional rebind does not clear it.
    ('assignment-yul-mload',
     'bool s; bytes memory r; (s, r) = token.call(abi.encode(h)); '
     'bytes32 w; assembly { w := mload(add(r, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(r, 0x20))', 'yul-mload', 'YulFunctionCall', {})),
    ('assignment-delegatecall-conditional-mload',
     'bytes memory r; bool s; bytes memory p = abi.encodeWithSelector(C.g.selector); '
     'if (h != bytes32(0)) { (s, r) = address(this).delegatecall(p); } '
     'bytes32 w; assembly { w := mload(add(r, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(r, 0x20))', 'call-return-data', 'YulFunctionCall', {})),
    # The declaration form's packed buffer takes the word-load barrier too: a load at `add(r, 0x20)`
    # over a self-delegatecall declaration bound in a plain `bytes memory` local rejects.
    ('declaration-delegatecall-yul-mload',
     'bytes memory p = abi.encodeWithSelector(C.g.selector); '
     '(bool s, bytes memory r) = address(this).delegatecall(p); '
     'bytes32 w; assembly { w := mload(add(r, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(r, 0x20))', 'call-return-data', 'YulFunctionCall', {})),
    # A local that starts with `abi.encode(...)` and is then rebound by a self-delegatecall
    # assignment: the rebind marks the pointer unpadded, so the same load rejects.
    ('assignment-initialized-delegatecall-yul-mload',
     'bytes memory r = abi.encode(uint256(1)); '
     'bytes memory p = abi.encodeWithSelector(C.g.selector); '
     'bool s; (s, r) = address(this).delegatecall(p); '
     'bytes32 w; assembly { w := mload(add(r, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(r, 0x20))', 'call-return-data', 'YulFunctionCall', {})),
    # Declaration/assignment exclusivity also holds for the self-delegatecall declaration.
    ('assignment-delegatecall-declaration-reassigned',
     'bytes memory p = abi.encodeWithSelector(C.g.selector); '
     '(bool s2, bytes memory r2) = address(this).delegatecall(p); '
     '(s2, r2) = token.call(p); ok = s2;',
     ('bytes memory r2)', 'assign-delegatecall-reassigned', 'VariableDeclaration', {})),
    # A literal-initialised buffer is not a rebindable target.
    ('assignment-literal-target',
     'bool s; bytes memory r = ""; (s, r) = token.call(abi.encode(h)); ok = s;',
     ('r) = token.call', 'assign-nonliteral', 'Identifier', {})),
    ('staticcall-reassigned-data', '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'r = abi.encode(s); ok = r.length > 0;',
     ('bytes memory r)', 'reassigned', 'VariableDeclaration', {})),
    ('staticcall-yul-mload',
     '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'bytes32 w; assembly { w := mload(add(r, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(r, 0x20))', 'yul-mload', 'YulFunctionCall', {})),
    ('staticcall-yul-mload-alias',
     '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); bytes memory c = r; '
     'bytes32 w; assembly { w := mload(add(c, 0x20)) } ok = s && w != bytes32(0);',
     ('mload(add(c, 0x20))', 'yul-mload', 'YulFunctionCall', {})),
    ('staticcall-yul-mload-cross-file',
     '(bool s, bytes memory r) = token.staticcall(abi.encode(h)); '
     'ok = s && Helper.readWord(r) != bytes32(0);',
     ('mload(add(r, 0x20))', 'yul-mload', 'YulFunctionCall',
      {'file': 'Helper.sol', 'closure': 'C.f -> Helper.readWord'})),
    ('selector-struct-effect',
     'uint256 y = 1; bytes32 d = keccak256(abi.encodeWithSelector('
     'bytes4(0x11223344), y, ((y = 2) > 0 ? Box(bytes4(h)) : Box(bytes4(0))).selector)); '
     'ok = d != bytes32(0);',
     ('y = 2)', 'effectful-abi', 'Assignment', {})),
    ('selector-value-effect',
     'bytes4 y = 0x00000001; bytes32 d = keccak256(abi.encodeWithSelector('
     'bytes4(0xaaaaaaaa), y, keccak256(abi.encodeWithSelector(y = 0x11223344)))); '
     'ok = d != bytes32(0);',
     ('keccak256(abi.encodeWithSelector(y = 0x11223344))', 'effectful-abi', 'FunctionCall', {})),
    # The selector operand itself: the nested row above stops at the outer argument check.
    ('selector-value-assignment',
     'bytes4 y = 0x00000001; bytes32 d = keccak256(abi.encodeWithSelector(y = 0x11223344, y)); '
     'ok = d != bytes32(0);',
     ('y = 0x11223344', 'effectful-abi', 'Assignment', {})),
    ('staticcall-calldata-payload', '(bool s, ) = token.staticcall(msg.data); ok = s;',
     ('msg.data)', 'payload', 'MemberAccess', {'found': 'bytes calldata'})),
    # Imports since #3265 (closed `YulMemoryDelegateCall` transport); its `gas` option does not.
    ('delegatecall', '(bool s, ) = token.delegatecall(abi.encode(h)); ok = s;', None),
    ('delegatecall-gas', '(bool s, ) = token.delegatecall{gas: 1000}(abi.encode(h)); ok = s;',
     ('token.delegatecall{gas: 1000}', 'external', 'FunctionCallOptions', {})),
    ('call-then-staticcall-codehash',
     'IHook(token).hook(); (bool s, ) = token.staticcall(abi.encode(h)); '
     'ok = s && token.codehash != bytes32(0);',
     ('token.codehash', 'codehash-after-call', 'MemberAccess', {})),
]
PIPELINES = {'via-ir': 'true', 'legacy': 'false'}


HELPER_SOURCE = ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
                 'library Helper {\n'
                 '    function readWord(bytes memory r) internal pure returns (bytes32 w) {\n'
                 '        assembly { w := mload(add(r, 0x20)) }\n'
                 '    }\n}\n')


def source(body):
    header = 'import {Helper} from "./Helper.sol";\n\n' if 'Helper.' in body else ''
    hook = 'interface IHook { function hook() external; }\n\n' if 'IHook(' in body else ''
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
            f'{header}{hook}'
            'contract C {\n    struct Box { bytes4 selector; }\n    uint256 private stored;\n'
            '    bool private flag;\n\n'
            '    function g() external view returns (uint256) {\n        return stored;\n    }\n\n'
            '    function f(address token, bytes32 h) external returns (bool ok) {\n'
            f'        {body}\n'
            '    }\n}\n')


def location(text, marker):
    start = text.index(marker)
    before = text.encode()[:len(text[:start].encode())]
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
              Path(tempfile.mkdtemp(prefix='low-level-staticcall-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for pipeline in args.pipeline or sorted(PIPELINES):
        for name, body, expected in CASES:
            if args.only and args.only != name:
                continue
            text = source(body)
            directory = output / pipeline / name
            directory.mkdir(parents=True)
            (directory / 'Fixture.sol').write_text(text)
            if 'Helper.' in body:
                (directory / 'Helper.sol').write_text(HELPER_SOURCE)
            driver = directory / 'Check.lean'
            driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := {PIPELINES[pipeline]},
           optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function f(address,bytes32)
''')
            artifact = directory / 'Check.olean'
            result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                    cwd=root, text=True, capture_output=True, timeout=300)
            log = result.stdout + result.stderr
            (directory / 'check.log').write_text(log)
            if expected is None:
                if result.returncode or not artifact.exists():
                    raise SystemExit(f'{pipeline}/{name}: positive control failed\n{log}')
                diagnostic = None
            else:
                marker, key, construct, values = expected
                target_file = values.get('file', 'Fixture.sol')
                target_text = HELPER_SOURCE if target_file == 'Helper.sol' else text
                line, column = location(target_text, marker)
                fmt_values = {k: v for k, v in values.items() if k not in ('file', 'closure')}
                diagnostic = (f'{target_file}:{line}:{column}: {construct}: '
                              f'[solidity-import:unsupported] {MESSAGES[key].format(**fmt_values)}')
                closure = values.get('closure')
                if closure:
                    diagnostic += f'\nclosure: {closure}'
                if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                    raise SystemExit(f'{pipeline}/{name}: expected exact located rejection '
                                     f'{diagnostic!r}\n{log}')
            results.append({'pipeline': pipeline, 'case': name, 'diagnostic': diagnostic,
                            'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(f'pass low-level-staticcall-rejections-{pipeline}-{name}', flush=True)
    print(f'low-level staticcall rejections passed: {output}')


if __name__ == '__main__':
    main()
