"""Located near-miss rejections and positive controls for code-length reads and low-level calls.

Each case is imported on its own. A positive control must elaborate and leave
an olean; a near miss must fail with the exact `Fixture.sol:line:column`
position of the named node, its construct and message, and leave no olean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'external': 'external contract calls are outside this slice',
    'options': 'low-level call options other than a single `value` are outside this slice',
    'placement': ('low-level call must be a (bool success, bytes memory returndata) declaration '
                  'followed by returndata forwarding and optional-bool validation'),
    'order': 'low-level call operands require explicit evaluation-order support',
    'reassigned': 'reassigned call return data locals are outside this slice',
    'yul-revert': ('Yul revert with revert data is supported only for a literal range below 0x40 '
                   'that this Yul block wrote on every path'),
    'this-code': 'code length of the executing contract is unsupported outside a zero test',
    'code-read': 'external contract code reads are outside this slice',
}

INTERFACE = ('interface IToken {\n'
             '    function transfer(address to, uint256 amount) external returns (bool);\n'
             '    function transferFrom(address from, address to, uint256 amount) external returns (bool);\n'
             '    function approveAndCall(address to, bytes memory data) external returns (bool);\n'
             '}\n')
DECLARE = 'bytes memory returndata'
CALL = 'token.call(abi.encodeCall(IToken.transfer, (to, amount)))'
FORWARD = ('if (!success) {\n            assembly ("memory-safe") {\n'
           '                revert(add(returndata, 0x20), mload(returndata))\n            }\n        }')
VALIDATE = 'require(returndata.length == 0 || abi.decode(returndata, (bool)), TransferFailed());'


def sequence(call=CALL, declare=f'(bool success, {DECLARE})', forward=FORWARD, validate=VALIDATE):
    return f'{declare} = {call};\n        {forward}\n        {validate}'


# An internal `view` helper that calls an external interface function: it reads no storage enum
# of this contract, so its result is not an effectful ABI-encoding argument.
FLAG_INTERFACES = ('interface IFlag { function flag() external view returns (bool); }\n'
                   'interface ISink { function setFlag(address to, bool flag) external; }\n')
FLAG_MEMBERS = ('    function flagOf(address oracle) internal view returns (bool) {\n'
                '        return IFlag(oracle).flag();\n    }\n'
                '    function sinkCall(address target, address to) internal {\n'
                '        ISink(target).setFlag(to, flagOf(target));\n    }\n')

LIBRARY = ('library SafeCalls {\n    error Failed();\n'
           '    function push(address token, address to, uint256 amount) internal {\n'
           '        require(token.code.length > 0, Failed());\n'
           f'        (bool success, {DECLARE}) = {CALL};\n        {FORWARD}\n'
           '        require(returndata.length == 0 || abi.decode(returndata, (bool)), Failed());\n'
           '    }\n}\n')

# name, declarations, contract members, body, expected
# expected: None (positive control) or (marker, occurrence, construct, message key)
CASES = [
    ('root-sequence', '', '', sequence(), None),
    ('code-length-check', '', '',
     'require(token.code.length > 0, NoCode());\n        ' + sequence(), None),
    ('library-helper', LIBRARY, '', 'counter += 1;\n        SafeCalls.push(token, to, amount);',
     None),
    ('reversed-offset', '', '',
     sequence(forward=FORWARD.replace('add(returndata, 0x20)', 'add(32, returndata)')), None),
    ('string-reason', '', '',
     sequence(validate='require(returndata.length == 0 || abi.decode(returndata, (bool)), "failed");'),
     None),
    ('transfer-from', '', '',
     sequence(call='token.call(abi.encodeCall(IToken.transferFrom, (msg.sender, to, amount)))'), None),
    ('code-length-branch', '', '',
     'if (token.code.length == 0) revert NoCode();\n        counter = to.code.length;', None),
    # A `{value: ...}` call is a standalone declaration (`lowerValueCallDeclaration`): the
    # forwarding and optional-bool validation that follow lower as ordinary statements.
    ('call-value', '', '',
     sequence(call='token.call{value: 1}(abi.encodeCall(IToken.transfer, (to, amount)))'), None),
    ('call-value-zero', '', '',
     sequence(call='token.call{value: 0}(abi.encodeCall(IToken.transfer, (to, amount)))'), None),
    ('call-value-success-only', '', '',
     '(bool success, ) = to.call{value: amount}("");\n        require(success, TransferFailed());',
     None),
    ('call-value-returndata-only', '', '',
     '(, bytes memory returndata) = to.call{value: amount}("");\n'
     '        require(returndata.length == 0, TransferFailed());',
     None),
    ('call-gas', '', '',
     sequence(call='token.call{gas: 50000}(abi.encodeCall(IToken.transfer, (to, amount)))'),
     ('token.call{gas: 50000}', 0, 'FunctionCallOptions', 'options')),
    ('call-value-and-gas', '', '',
     sequence(call='token.call{value: 1, gas: 50000}(abi.encodeCall(IToken.transfer, (to, amount)))'),
     ('token.call{value: 1, gas: 50000}', 0, 'FunctionCallOptions', 'options')),
    ('call-value-stateful-operand', '', '',
     '(bool success, ) = to.call{value: bump()}("");\n        require(success, TransferFailed());',
     ('bump()', 0, 'FunctionCall', 'order')),
    ('call-value-after-write', '', '',
     'counter += 1;\n        (bool success, ) = to.call{value: amount}("");\n'
     '        require(success, TransferFailed());', None),
    # State access and further value calls after a value call are admitted since #2997
    # (`onlyClosedCallStateWindows` over `YulMemoryValueCall`). These three exact fixtures are
    # checked against a re-entering, reverting, gas-exhausting and code-less callee on source EVM,
    # Denote and compiled model, via-IR and legacy, solc 0.8.34 and 0.8.38, with a no-callback
    # negative control (`check_value_call_post_state.py`).
    ('call-value-then-write', '', '',
     '(bool success, ) = to.call{value: amount}("");\n        counter += 1;\n'
     '        require(success, TransferFailed());', None),
    ('call-value-then-foreach-storage-read', '', '',
     '(bool success, ) = to.call{value: amount}("");\n'
     '        require(success, TransferFailed());\n'
     '        uint256 acc = 0;\n'
     '        for (uint256 i = 0; i < 2; i++) {\n'
     '            acc += counter;\n'
     '        }', None),
    ('call-value-then-value-loop', '', '',
     '(bool success, ) = to.call{value: amount}("");\n'
     '        require(success, TransferFailed());\n'
     '        for (uint256 i = 0; i < 2; i++) {\n'
     '            (bool ok2, ) = to.call{value: 1}("");\n'
     '            require(ok2, TransferFailed());\n'
     '        }', None),
    # A value-free `target.call(payload)` declaration that is not the two-statement
    # Solady/OpenZeppelin optional-bool sequence is an ordinary declaration: `success` is a
    # `bool` local and `returndata` solc's `extract_returndata` buffer, so an unbound component, a
    # caller-decided failure policy, a strict validation, a later read of either local and any
    # `bytes` payload all lower (`lowerValueFreeCallDeclaration`, `YulMemoryCall.module false`).
    ('missing-returndata', '', '',
     f'(bool success, ) = {CALL};\n        require(success, TransferFailed());', None),
    ('missing-validation', '', '', f'(bool success, {DECLARE}) = {CALL};\n        {FORWARD}', None),
    ('strict-bool-validation', '', '',
     sequence(validate='require(abi.decode(returndata, (bool)), TransferFailed());'), None),
    ('unchecked-success', '', '', sequence(forward='require(success, TransferFailed());'), None),
    ('returndata-reuse', '', '', sequence() + '\n        counter = returndata.length;', None),
    ('encode-with-selector', '', '',
     sequence(call='token.call(abi.encodeWithSelector(IToken.transfer.selector, to, amount))'),
     None),
    ('encode-signature', '', '',
     sequence(call='token.call(abi.encodeWithSignature("transfer(address,uint256)", to, amount))'),
     None),
    ('raw-calldata', '', '', sequence(call='token.call("")'), None),
    ('bytes-parameter', '', '',
     sequence(call='token.call(abi.encodeCall(IToken.approveAndCall, (to, "")))'), None),
    ('stateful-operand', '', '',
     sequence(call='token.call(abi.encodeCall(IToken.transfer, (to, bump())))'),
     ('abi.encodeCall(IToken.transfer, (to, bump()))', 0, 'FunctionCall', 'order')),
    # Forwarding a range the block did not write (`mload(returndata)` replaced by `4`) is a
    # Yul-level rejection: the returndata buffer is not a literal scratch range.
    ('truncated-forward', '', '',
     sequence(forward=FORWARD.replace('mload(returndata)', '4')),
     ('revert(add(returndata, 0x20), 4)', 0, 'YulFunctionCall', 'yul-revert')),
    ('reassigned-returndata', '', '',
     sequence() + '\n        returndata = "";',
     (DECLARE + ')', 0, 'VariableDeclaration', 'reassigned')),
    ('call-statement', '', '', f'{CALL};', ('token.call', 0, 'MemberAccess', 'placement')),
    # A scalar-returning helper body admits the same low-level call declaration a void helper
    # and a root body admit (`lowerHelperFrom` binds the whole sequence); the declaration is no
    # longer an `ExpressionStatement`-only placement. A non-`view`/`pure` helper still counts as
    # a stateful operand, so sibling evaluation-order hazards stay fail-closed.
    ('helper-with-return', '', '', 'counter = send(token, to, amount);', None),
    # An external interface call inside an internal `view` helper has no body of its own; it is
    # not a storage-enum read, so the helper's result may be ABI-encoded as a call argument.
    ('external-flag-argument', FLAG_INTERFACES, FLAG_MEMBERS, 'sinkCall(token, to);', None),
    ('staticcall', '', '',
     sequence(call='token.staticcall(abi.encodeCall(IToken.transfer, (to, amount)))'), None),
    # The low-level `delegatecall` declaration imports since #3265 (closed
    # `YulMemoryDelegateCall` transport, `check_low_level_delegatecall.py`). A `gas` option,
    # the bare statement form and a storage write after it keep located rejections.
    ('delegatecall', '', '',
     sequence(call='token.delegatecall(abi.encodeCall(IToken.transfer, (to, amount)))'), None),
    ('delegatecall-gas', '', '',
     sequence(call='token.delegatecall{gas: 50000}(abi.encodeCall(IToken.transfer, (to, amount)))'),
     ('token.delegatecall{gas: 50000}', 0, 'FunctionCallOptions', 'external')),
    ('delegatecall-statement', '', '',
     'token.delegatecall(abi.encodeCall(IToken.transfer, (to, amount)));',
     ('token.delegatecall', 0, 'MemberAccess', 'external')),
    # A zero test of the executing contract's code length is admitted (check_self_code_length);
    # the length itself differs between the source and compiled routes.
    ('this-code-length', '', '', 'counter = address(this).code.length;',
     ('address(this).code', 0, 'MemberAccess', 'this-code')),
    ('code-bytes', '', '', 'counter = uint8(token.code[0]);',
     ('token.code', 0, 'MemberAccess', 'code-read')),
]

HELPERS = (
    '    function bump() internal returns (uint256) {\n        counter += 1;\n        return counter;\n    }\n'
    '    function send(address token, address to, uint256 amount) internal returns (uint256) {\n'
    f'        (bool success, {DECLARE}) = {CALL};\n        {FORWARD}\n        {VALIDATE}\n'
    '        return amount;\n    }\n')


def source(declarations, members, statements):
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
            f'{INTERFACE}\n{declarations}\ncontract C {{\n'
            '    error NoCode();\n    error TransferFailed();\n    uint256 private counter;\n'
            f'    {members}\n'
            '    function checked(address token, address to, uint256 amount) external {\n'
            f'        {statements}\n    }}\n{HELPERS}}}\n')


def location(text, marker, occurrence):
    start = -1
    for _ in range(occurrence + 1):
        start = text.index(marker, start + 1)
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
              Path(tempfile.mkdtemp(prefix='external-code-low-level-call-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, declarations, members, statements, expected in CASES:
        if args.only and args.only != name:
            continue
        directory = output / name
        directory.mkdir()
        text = source(declarations, members, statements)
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function checked(address,address,uint256)
''')
        artifact = directory / 'Check.olean'
        result = subprocess.run(['lake', 'env', 'lean', str(driver), '-o', str(artifact)],
                                cwd=root, text=True, capture_output=True, timeout=300)
        log = result.stdout + result.stderr
        (directory / 'check.log').write_text(log)
        if expected is None:
            if result.returncode or not artifact.exists():
                raise SystemExit(f'{name}: positive control failed\n{log}')
            diagnostic = None
        else:
            marker, occurrence, construct, key = expected
            line, column = location(text, marker, occurrence)
            diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                          f'[solidity-import:unsupported] {MESSAGES[key]}')
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass external-code-low-level-call-{name}', flush=True)
    print(f'code-length/low-level call rejections passed: {output}')


if __name__ == '__main__':
    main()
