"""Located evaluation-order rejections and positive controls for inline-assembly `call`.

Yul evaluates the operands of a builtin right to left, while the importer hoists a `call`
ahead of its enclosing expression. Each case is imported on its own. A positive control
(the call is the rightmost operand, or its siblings are call-independent) must elaborate and
leave an olean; a near miss (a sibling that reads memory or returndata, a second call, an
operand that would be hoisted ahead of the call) must fail with the exact
`Fixture.sol:line:column` position of the enclosing builtin, its construct and message, and
leave no olean.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

MESSAGES = {
    'observer': 'Yul external call is evaluated after an operand that could observe it; '
                'assign the call to a variable first',
    'hoisted': 'Yul operands left of an external call must not need hoisting; '
               'assign the call to a variable first',
    'input': 'Yul call input must be a bytes memory payload or bytes this block wrote below 0x80',
    'static-input': 'Yul staticcall input must be a bytes memory payload or bytes this block wrote '
                    'below 0x80',
    'static-output': 'Yul staticcall output must be a bytes memory payload or scratch bytes this block '
                     'wrote below 0x40',
    'output': 'Yul call output must be a bytes memory payload or scratch bytes this block '
              'wrote below 0x40',
    'leftover-shared': 'Yul call output shares scratch word 0x00 with an earlier call of this block',
    'leftover-part': 'Yul read of part of a scratch word holding call output over leftover bytes; '
                     'read the whole word with mload(0x00)',
    'leftover-hash': 'keccak256 requires scratch-space words 0x00..0x3f to be written in the same '
                     'Yul block',
    'leftover-return': 'Yul return of a memory slice requires a preceding scratch write covering '
                       'every returned byte',
    'mload': 'Yul mload below 0x80 must read a scratch word this block wrote or the zero slot',
    'free-pointer': 'Yul reads of the free-memory pointer may only restore it or place a bubbled revert',
    'cursor-value': 'Yul byte-buffer cursor p may only be used in mcopy, mload or keccak256',
    'returndatacopy': 'unsupported Yul expression statement returndatacopy (unsupported statement InlineAssembly)',
    'rd-unwritten-fp': 'Yul scratch revert range [0, 64) reads unwritten bytes above mload(0x40)',
    'rd-unwritten-scratch': 'Yul revert with returndata requires every prefix scratch byte below 0x40 to be written on every path',
    'rd-len-mismatch': 'Yul revert length must equal the copied returndata length plus prefix bytes',
    'rd-src-overflow': 'Yul returndatacopy source offset exceeds 2^64 - 1',
    'rd-len-overflow': 'Yul returndatacopy length exceeds 2^64 - 1',
    'rd-dst-overflow': 'Yul scratch offset from p exceeds static bound 4096',
    'rd-bad-bump': 'Yul free-memory pointer update before returndatacopy revert must advance past the copied bytes',
    'rd-impure': 'Yul returndatacopy source and length must be pure scalar expressions',
    'sr-unwritten-32': 'Yul scratch revert range [0, 32) reads unwritten bytes above mload(0x40)',
    'sr-unwritten-33': 'Yul scratch revert range [0, 33) reads unwritten bytes above mload(0x40)',
    'sr-unwritten-34': 'Yul scratch revert range [0, 34) reads unwritten bytes above mload(0x40)',
    'sr-unwritten-64': 'Yul scratch revert range [0, 64) reads unwritten bytes above mload(0x40)',
    'sr-unwritten-96': 'Yul scratch revert range [0, 96) reads unwritten bytes above mload(0x40)',
    'sr-dyn-len': 'Yul scratch revert length must be a compile-time constant',
    'sr-dyn-off': 'Yul scratch offset from p must be a compile-time constant',
    'sr-oob': 'Yul scratch revert range [0, 4097) exceeds static bound 4096',
    'sr-bump-short': 'Yul scratch revert range [0, 32) exceeds free-memory pointer advance 16',
    'sr-bump-oob': 'Yul scratch free-memory pointer advance 4097 exceeds static bound 4096',
    'sr-dirty-fp': 'Yul scratch revert cannot use a dirtied free-memory pointer',
    'sr-dirty-read': 'Yul mload(0x40) cannot read a dirtied free-memory pointer',
    'sr-escape': 'Yul scratch base pointer p cannot escape or be used outside bounded mstore, keccak256, revert or a call input',
    'sr-reassign': 'Yul scratch base pointer p cannot be reassigned',
    'sr-mload': 'unsupported Yul builtin mload',
    'sr-revert-lit': 'Yul revert with revert data is supported only for a literal range below 0x40 '
                     'that this Yul block wrote on every path',
    'sr-extcodecopy': 'Yul extcodecopy cannot run while an unbumped scratch-base pointer is active',
    'sr-non-num-lit': 'only numeric Yul literals are supported',
}

CALL = 'call(gas(), token, 0, 0x00, 0x20, 0x00, 0x20)'

# name, assembly expression assigned to `ok`, expected
# expected: None (positive control) or (marker, message key)
CASES = [
    ('call-only', CALL, None),
    ('call-rightmost', f'and(eq(mload(0x00), 1), {CALL})', None),
    ('call-with-call-independent-sibling', f'and({CALL}, amount)', None),
    ('call-with-hoisted-call', f'iszero(iszero({CALL}))', None),
    ('memory-sibling', f'and({CALL}, eq(mload(0x00), 1))', ('and(call(', 'observer')),
    ('returndata-sibling', f'and({CALL}, iszero(returndatasize()))', ('and(call(', 'observer')),
    # The left call must be hoisted ahead of the right one, which Yul evaluates first.
    ('two-calls', f'and({CALL}, {CALL})', ('and(call(', 'hoisted')),
    ('nested-memory-sibling', f'and(or({CALL}, 0), eq(mload(0x00), 1))', ('and(or(', 'observer')),
    ('hoisted-sibling', f'and(extcodesize(token), {CALL})', ('and(extcodesize(', 'hoisted')),
]


# Whole assembly blocks: name, Solidity statements before the block, Yul statements, expected.
# expected: None (positive control) or (marker, message key, construct). Memory a call sends or
# receives must be a `bytes memory` payload or bytes the block itself wrote unconditionally.
BLOCK_CASES = [
    # solc's mapping hash leaves (msg.sender, slot) in scratch; the model's scratch is zero.
    ('unwritten-input', 'm[msg.sender] = 1;', ['ok := call(gas(), token, 0, 0x00, 0x40, 0, 0)'],
     ('0x00, 0x40, 0, 0)', 'input', 'YulLiteral')),
    ('partially-written-input', '', ['mstore(0x00, amount)',
                                     'ok := call(gas(), token, 0, 0x00, 0x24, 0x00, 0x20)'],
     ('0x00, 0x24,', 'input', 'YulLiteral')),
    ('conditional-write-input', '', ['if amount { mstore(0x00, amount) }',
                                     'ok := call(gas(), token, 0, 0x00, 0x20, 0, 0)'],
     ('0x00, 0x20, 0, 0)', 'input', 'YulLiteral')),
    ('conditional-write-mload', '', ['if amount { mstore(0x00, amount) }', 'ok := eq(mload(0x00), 1)'],
     ('mload(0x00)', 'mload', 'YulFunctionCall')),
    # The callee's word would become the free-memory pointer or the zero slot.
    ('free-pointer-output', '', ['ok := staticcall(gas(), token, 0, 0, 0x40, 0x20)'],
     ('0x40, 0x20)', 'static-output', 'YulLiteral')),
    ('zero-slot-output', '', ['ok := staticcall(gas(), token, 0, 0, 0x60, 0x20)'],
     ('0x60, 0x20)', 'static-output', 'YulLiteral')),
    ('heap-input', '', ['ok := staticcall(gas(), token, 0x80, 0x20, 0, 0)'],
     ('0x80, 0x20, 0, 0)', 'static-input', 'YulLiteral')),
    # The model's payload address is not solc's; it is admitted only as a call operand. Since
    # the Yul mcopy support (55101a0b3), `add(data, 0x20)` binds a cursor that only `mcopy` may
    # read, so using the address as a value is refused at the read of `p`.
    ('payload-address-value', 'bytes memory data = abi.encode(amount);',
     ['let p := add(data, 0x20)', 'ok := gt(p, 0)'], ('p, 0)', 'cursor-value', 'YulIdentifier')),
    # A free-pointer revert outside the returndatacopy + revert bubble pair.
    ('free-pointer-revert', '', ['let fmp := mload(0x40)', 'mstore(0x00, amount)',
                                 'ok := call(gas(), token, 0, 0x00, 0x20, 0x00, 0x20)',
                                 'if iszero(ok) { revert(fmp, returndatasize()) }'],
     ('mload(0x40)', 'free-pointer', 'YulFunctionCall')),
    # The bubble's destination must be a saved free-memory pointer: a caller-chosen huge
    # pointer is an out-of-gas halt on the EVM.
    ('bubble-foreign-pointer', '', ['mstore(0x00, amount)',
                                    'ok := call(gas(), token, 0, 0x00, 0x20, 0x00, 0x20)',
                                    'if iszero(ok) { returndatacopy(amount, 0, returndatasize()) '
                                    'revert(amount, returndatasize()) }'],
     ('returndatacopy(amount', 'returndatacopy', 'YulExpressionStatement')),
    ('bubbled-revert', '', ['let fmp := mload(0x40)', 'mstore(0x00, amount)',
                            'ok := call(gas(), token, 0, 0x00, 0x20, 0x00, 0x20)',
                            'if iszero(ok) { returndatacopy(fmp, 0, returndatasize()) '
                            'revert(fmp, returndatasize()) }'], None),
    ('payload-input', 'bytes memory data = abi.encode(amount);',
     ['mstore(0x00, 0)', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x00, 0x20)'], None),
    # Output in a scratch word the block did not write: its leftover bytes are arbitrary, so only
    # a whole-word read after the only such call is admitted.
    ('leftover-output', 'bytes memory data = abi.encode(amount);', ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, eq(mload(0), 1))'], None),
    ('leftover-output-bubbled', 'bytes memory data = abi.encode(amount);',
     ['let done := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)',
      'if iszero(done) { let p := mload(0x40) returndatacopy(p, 0, returndatasize()) revert(p, returndatasize()) }',
      'ok := eq(mload(0), 1)'], None),
    ('leftover-short-output', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x1f)', 'ok := eq(mload(0), 1)'],
     ('0, 0x1f)', 'output', 'YulLiteral')),
    ('leftover-long-output', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x40)', 'ok := eq(mload(0), 1)'],
     ('0, 0x40)', 'output', 'YulLiteral')),
    ('leftover-second-word', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x20, 0x20)', 'ok := eq(mload(0x20), 1)'],
     ('0x20, 0x20)', 'output', 'YulLiteral')),
    ('leftover-shifted-output', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x01, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0x01, 0x20)', 'output', 'YulLiteral')),
    ('leftover-free-pointer-output', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x40, 0x20)', 'ok := 1'],
     ('0x40, 0x20)', 'output', 'YulLiteral')),
    ('leftover-reaches-free-pointer', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x21, 0x20)', 'ok := 1'],
     ('0x21, 0x20)', 'output', 'YulLiteral')),
    ('leftover-computed-size', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, amount)', 'ok := eq(mload(0), 1)'],
     ('0, amount)', 'output', 'YulLiteral')),
    ('leftover-output-over-input', 'bytes memory data = abi.encode(amount);',
     ['mstore(0x04, amount)', 'ok := call(gas(), token, 0, 0x04, 0x20, 0, 0x20)'],
     ('0, 0x20)', 'output', 'YulLiteral')),
    ('leftover-partly-written', 'bytes memory data = abi.encode(amount);',
     ['mstore(0x10, amount)', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0, 0x20)', 'output', 'YulLiteral')),
    ('leftover-byte-write', 'bytes memory data = abi.encode(amount);',
     ['mstore8(0, 7)', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0, 0x20)', 'output', 'YulLiteral')),
    # Written in one branch only: arbitrary, as documented.
    ('leftover-branch-write', 'bytes memory data = abi.encode(amount);',
     ['if amount { mstore(0, 5) }', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := eq(mload(0), 1)'],
     None),
    ('leftover-staticcall', 'bytes memory data = abi.encode(amount);',
     ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-value-call', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, amount, add(data, 0x20), mload(data), 0, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0, 0x20)', 'output', 'YulLiteral')),
    ('leftover-two-calls', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0x00, 0x20)', 'ok := eq(mload(0), 1)'],
     ('0x00, 0x20)', 'leftover-shared', 'YulLiteral')),
    ('leftover-read-before-call', 'bytes memory data = abi.encode(amount);',
     ['let old := mload(0)', 'ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := old'],
     ('mload(0)', 'mload', 'YulFunctionCall')),
    ('leftover-conditional-call', 'bytes memory data = abi.encode(amount);',
     ['if amount { ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20) }', 'ok := eq(mload(0), 1)'],
     ('mload(0)', 'mload', 'YulFunctionCall')),
    ('leftover-shifted-read', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := shr(248, mload(0))'],
     ('shr(248', 'leftover-part', 'YulFunctionCall')),
    ('leftover-masked-read', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(mload(0x00), 0xff)'],
     ('and(mload(0x00)', 'leftover-part', 'YulFunctionCall')),
    ('leftover-byte-read', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := byte(31, mload(0))'],
     ('byte(31', 'leftover-part', 'YulFunctionCall')),
    ('leftover-offset-read', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := mload(1)'],
     ('mload(1)', 'mload', 'YulFunctionCall')),
    ('leftover-hash', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := keccak256(0, 0x20)'],
     ('keccak256(', 'leftover-hash', 'YulFunctionCall')),
    ('leftover-return', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'return(0, 0x20)'],
     ('return(0, 0x20)', 'leftover-return', 'YulExpressionStatement')),
    ('leftover-next-input', 'bytes memory data = abi.encode(amount);',
     ['ok := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)', 'ok := call(gas(), token, 0, 0x00, 0x20, 0, 0)'],
     ('0x00, 0x20, 0, 0)', 'input', 'YulLiteral')),
    # Prefixed `returndatacopy` + `revert` and `bytes memory` copy near misses + positive control.
    ('returndata-unwritten-free-ptr', '', ['let p := mload(0x40) mstore(p, 1) returndatacopy(add(p, 0x40), 0, returndatasize()) revert(p, add(returndatasize(), 0x40))'], ('revert(p,', 'rd-unwritten-fp', 'YulExpressionStatement')),
    ('returndata-unwritten-scratch', '', ['mstore(0x00, 1) returndatacopy(0x40, 0, returndatasize()) revert(0, add(returndatasize(), 0x40))'], ('revert(0,', 'rd-unwritten-scratch', 'YulExpressionStatement')),
    ('returndata-conditional-scratch', '', ['if amount { mstore(0x00, 1) } returndatacopy(0x20, 0, returndatasize()) revert(0, add(returndatasize(), 0x20))'], ('revert(0,', 'rd-unwritten-scratch', 'YulExpressionStatement')),
    ('returndata-revert-len-over', '', ['let p := mload(0x40) mstore(p, 1) returndatacopy(add(p, 0x20), 0, returndatasize()) revert(p, add(returndatasize(), 0x40))'], ('revert(p,', 'rd-len-mismatch', 'YulExpressionStatement')),
    ('returndata-revert-len-under', '', ['let p := mload(0x40) mstore(p, 1) mstore(add(p, 0x20), 2) returndatacopy(add(p, 0x40), 0, returndatasize()) revert(p, add(returndatasize(), 0x20))'], ('revert(p,', 'rd-len-mismatch', 'YulExpressionStatement')),
    ('returndata-scratch-beyond-0x40', '', ['mstore(0x00, 1) mstore(0x20, 2) mstore(0x40, 3) returndatacopy(0x60, 0, returndatasize()) revert(0, add(returndatasize(), 0x60))'], ('returndatacopy(0x60', 'returndatacopy', 'YulExpressionStatement')),
    ('returndata-src-overflow', '', [f'mstore(0x00, 1) returndatacopy(0x20, {2**256 - 1}, 1) revert(0, 0x21)'], (str(2**256 - 1), 'rd-src-overflow', 'YulLiteral')),
    ('returndata-len-overflow', '', [f'mstore(0x00, 1) returndatacopy(0x20, 0, {2**256 - 1}) revert(0, 0x20)'], (str(2**256 - 1), 'rd-len-overflow', 'YulLiteral')),
    ('returndata-dst-overflow', '', [f'let p := mload(0x40) mstore(p, 1) returndatacopy(add(p, {2**256 - 1}), 0, 0) revert(p, 0)'], (str(2**256 - 1), 'rd-dst-overflow', 'YulLiteral')),
    ('returndata-bad-bump', '', ['let p := mload(0x40) mstore(p, 1) returndatacopy(add(p, 0x20), 0, returndatasize()) mstore(0x40, add(p, 0x10)) revert(p, add(returndatasize(), 0x20))'], ('mstore(0x40,', 'rd-bad-bump', 'YulExpressionStatement')),
    ('returndata-impure-mload-len', '', ['mstore(0x00, 4) returndatacopy(0x00, 0, mload(0x00)) revert(0, mload(0x00))'], ('returndatacopy(0x00', 'rd-impure', 'YulExpressionStatement')),
    ('copy-bump-first-temp', 'bytes memory ret;', ['let p := mload(0x40) mstore(0x40, add(p, add(returndatasize(), 0x20))) mstore(p, returndatasize()) returndatacopy(add(p, 0x20), 0, returndatasize()) ret := p'], None),
    ('copy-missing-len-bump', 'bytes memory ret;', ['let p := mload(0x40) mstore(0x40, add(p, 0x20)) mstore(p, returndatasize()) returndatacopy(add(p, 0x20), 0, returndatasize()) ret := p'], ('returndatacopy(add(p', 'returndatacopy', 'YulExpressionStatement')),
    ('copy-nonzero-src', 'bytes memory ret;', ['let p := mload(0x40) mstore(0x40, add(p, add(returndatasize(), 0x20))) mstore(p, returndatasize()) returndatacopy(add(p, 0x20), 1, returndatasize()) ret := p'], ('returndatacopy(add(p', 'returndatacopy', 'YulExpressionStatement')),
    # Bounded scratch-base revert payloads at `mload(0x40)` (positive control + near misses).
    ('scratch-revert-ok', '', ['let p := mload(0x40) mstore(p, 1) mstore(add(p, 4), amount) revert(p, 36)'], None),
    ('scratch-revert-unwritten', '', ['let p := mload(0x40) revert(p, 0x20)'], ('revert(p,', 'sr-unwritten-32', 'YulFunctionCall')),
    ('scratch-revert-tail', '', ['let p := mload(0x40) mstore(p, 1) revert(p, 33)'], ('revert(p,', 'sr-unwritten-33', 'YulFunctionCall')),
    ('scratch-revert-gap', '', ['let p := mload(0x40) mstore(p, 1) mstore(add(p, 0x40), 2) revert(p, 0x60)'], ('revert(p,', 'sr-unwritten-96', 'YulFunctionCall')),
    ('scratch-revert-cond-write', '', ['let p := mload(0x40) mstore(p, 1) if amount { mstore(add(p, 0x20), 2) } revert(p, 0x40)'], ('revert(p,', 'sr-unwritten-64', 'YulFunctionCall')),
    ('scratch-revert-switch-no-default', '', ['let p := mload(0x40) mstore(p, 1) switch amount case 0 { mstore(add(p, 0x20), 2) } revert(p, 0x40)'], ('revert(p,', 'sr-unwritten-64', 'YulFunctionCall')),
    ('scratch-revert-switch-missing-arm', '', ['let p := mload(0x40) mstore(p, 1) switch amount case 0 { mstore(add(p, 0x20), 2) } default {} revert(p, 0x40)'], ('revert(p,', 'sr-unwritten-64', 'YulFunctionCall')),
    ('scratch-revert-for-only', '', ['let p := mload(0x40) mstore(p, 1) for { let i := 0 } lt(i, 1) { i := add(i, 1) } { mstore(add(p, 0x20), 2) } revert(p, 0x40)'], ('revert(p,', 'sr-unwritten-64', 'YulFunctionCall')),
    ('scratch-revert-dyn-len', '', ['let p := mload(0x40) let sz := amount mstore(p, 1) revert(p, sz)'], ('sz)', 'sr-dyn-len', 'YulIdentifier')),
    ('scratch-revert-dyn-off', '', ['let p := mload(0x40) let off := and(amount, 31) mstore(p, amount) mstore(add(p, 0x20), not(0)) revert(add(p, off), amount)'], ('off),', 'sr-dyn-off', 'YulIdentifier')),
    ('scratch-revert-oob', '', ['let p := mload(0x40) mstore(p, 1) revert(p, 4097)'], ('revert(p,', 'sr-oob', 'YulFunctionCall')),
    ('scratch-revert-bump-short', '', ['let p := mload(0x40) mstore(p, 1) mstore(0x40, add(p, 16)) revert(p, 32)'], ('revert(p,', 'sr-bump-short', 'YulFunctionCall')),
    ('scratch-revert-bump-oob', '', ['let p := mload(0x40) mstore(p, 1) mstore(0x40, add(p, 4097)) revert(p, 32)'], ('mstore(0x40,', 'sr-bump-oob', 'YulFunctionCall')),
    ('scratch-revert-bump-nonterminal', '', ['let p := mload(0x40) mstore(0x40, add(p, 32)) mstore(p, 1) if amount { revert(p, 32) }'], ('revert(p,', 'sr-revert-lit', 'YulFunctionCall')),
    ('scratch-revert-dirty-before', '', ['mstore(0x21, 1) let p := mload(0x40) mstore(p, 1) revert(p, 32)'], ('mload(0x40)', 'sr-dirty-read', 'YulFunctionCall')),
    ('scratch-revert-dirty-mid', '', ['let p := mload(0x40) mstore(0x21, 1) revert(p, 0)'], ('revert(p,', 'sr-dirty-fp', 'YulFunctionCall')),
    ('scratch-revert-escape-alias', '', ['let p := mload(0x40) let q := p mstore(p, 1) revert(p, 32)'], ('p mstore', 'sr-escape', 'YulIdentifier')),
    ('scratch-revert-escape-val', '', ['let p := mload(0x40) mstore(p, p) revert(p, 32)'], ('p) revert', 'sr-escape', 'YulIdentifier')),
    # `mstore8` writes exactly one byte of the payload.
    ('scratch-revert-mstore8', '', ['let p := mload(0x40) mstore(p, 0) mstore8(add(p, 32), 1) revert(p, 33)'], None),
    ('scratch-revert-mstore8-tail', '', ['let p := mload(0x40) mstore(p, 0) mstore8(add(p, 32), 1) revert(p, 34)'], ('revert(p,', 'sr-unwritten-34', 'YulFunctionCall')),
    ('scratch-revert-bump-mstore8', '', ['let p := mload(0x40) mstore(0x40, add(p, 0x40)) mstore(p, amount) mstore8(add(p, 0x20), amount) revert(p, 0x21)'], ('revert(p,', 'sr-revert-lit', 'YulFunctionCall')),
    ('scratch-revert-mload', '', ['let p := mload(0x40) mstore(p, 1) let v := mload(p) mstore(p, v) revert(p, 32)'], ('mload(p)', 'sr-mload', 'YulFunctionCall')),
    ('scratch-revert-reassign', '', ['let p := mload(0x40) p := add(p, 32) mstore(p, 1) revert(p, 32)'], ('p := add', 'sr-reassign', 'YulAssignment')),
    ('scratch-revert-fn-extcodecopy', '', ['function probe() { extcodecopy(address(), 0, 0, 0x20) } let p := mload(0x40) mstore(p, amount) probe() revert(p, 0x20)'], ('extcodecopy(', 'sr-extcodecopy', 'YulFunctionCall')),
    ('scratch-revert-fn-nested-extcodecopy', '', ['function inner() { extcodecopy(address(), 0, 0, 0x20) } function outer() { inner() } let p := mload(0x40) mstore(p, amount) outer() revert(p, 0x20)'], ('extcodecopy(', 'sr-extcodecopy', 'YulFunctionCall')),
    ('scratch-revert-fn-if-extcodecopy', '', ['function probe() { extcodecopy(address(), 0, 0, 0x20) } let p := mload(0x40) mstore(p, amount) if amount { probe() } revert(p, 0x20)'], ('extcodecopy(', 'sr-extcodecopy', 'YulFunctionCall')),
    ('scratch-keccak-fn-extcodecopy', '', ['function probe() { extcodecopy(address(), 0, 0, 0x20) } let p := mload(0x40) mstore(p, amount) probe() ok := eq(keccak256(p, 0x20), 0)'], ('extcodecopy(', 'sr-extcodecopy', 'YulFunctionCall')),
    ('scratch-revert-str-lit-64', '', ['let p := mload(0x40) mstore("64", add(p, 0x40)) mstore(p, amount) revert(p, 0x20)'], ('"64"', 'sr-non-num-lit', 'YulLiteral')),
    ('scratch-revert-str-lit-hex', '', ['let p := mload(0x40) mstore("0x40", add(p, 0x40)) mstore(p, amount) revert(p, 0x20)'], ('"0x40"', 'sr-non-num-lit', 'YulLiteral')),
    ('scratch-revert-hex-lit', '', ['let p := mload(0x40) mstore(hex"3634", add(p, 0x40)) mstore(p, amount) revert(p, 0x20)'], ('hex"3634"', 'sr-non-num-lit', 'YulLiteral')),
    ('scratch-revert-arena-dyn-off', '', ['let p := mload(0x40) let y := and(amount, 0x1f) mstore(add(p, y), amount) mstore(0x40, add(p, 0x60)) revert(p, 0)'], None),
    ('scratch-revert-arena-large-bump', '', ['let p := mload(0x40) mstore(0x40, add(p, 0x2000)) mstore(add(p, 0x20), amount) revert(p, 0)'], None),
    # `returndatasize() >= 0x20`-guarded `staticcall(..., 0x00, 0x20)` over unwritten scratch `0x00`.
    ('leftover-staticcall-eq-and', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, and(eq(returndatasize(), 0x20), eq(mload(0), 1)))'], None),
    ('leftover-staticcall-gt-if', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if gt(returndatasize(), 0x1f) { ok := eq(mload(0), 1) }'], None),
    ('leftover-staticcall-iszero-lt', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, and(iszero(lt(returndatasize(), 0x20)), eq(mload(0), 1)))'], None),
    ('leftover-staticcall-overwrite-read', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if eq(0x20, returndatasize()) { ok := eq(mload(0), 1) }', 'mstore(0, amount)', 'ok := and(ok, eq(mload(0), amount))'], None),
    ('leftover-staticcall-eq-31', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, and(eq(returndatasize(), 0x1f), eq(mload(0), 1)))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-gt-30', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if gt(returndatasize(), 0x1e) { ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-iszero-lt-31', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, and(iszero(lt(returndatasize(), 0x1f)), eq(mload(0), 1)))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-or', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := or(eq(returndatasize(), 0x20), eq(mload(0), 1))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-inverted-if', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if iszero(eq(returndatasize(), 0x20)) { ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-second-unguarded', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if eq(returndatasize(), 0x20) { ok := eq(mload(0), 1) }', 'ok := eq(mload(0), 1)'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-clobbered-rd', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'let d := staticcall(gas(), token, 0, 0, 0, 0)', 'ok := and(ok, and(eq(returndatasize(), 0x20), eq(mload(0), 1)))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-cond-clobbered-rd', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if amount { let d := staticcall(gas(), token, 0, 0, 0, 0) }', 'if eq(returndatasize(), 0x20) { ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-read-before-guard', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'let x := mload(0)', 'if eq(returndatasize(), 0x20) { ok := eq(x, 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-partial-prewrite', 'bytes memory data = abi.encode(amount);', ['mstore8(0, 7)', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'ok := and(ok, and(eq(returndatasize(), 0x20), eq(mload(0), 1)))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-partial-postwrite', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'mstore8(0, 7)', 'ok := and(ok, and(eq(returndatasize(), 0x20), eq(mload(0), 1)))'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-for-pre-escape', 'bytes memory data = abi.encode(amount);', ['for { let i := 0 ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20) } lt(i, 1) { i := add(i, 1) } { ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-bool-offset', 'bytes memory data = abi.encode(amount);', ['ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if eq(returndatasize(), 0x20) { ok := eq(mload(0), 1) }', 'ok := eq(mload(false), 1)'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-shadowed-clz', 'bytes memory data = abi.encode(amount);', ['function clz(t) { let d := staticcall(gas(), t, 0, 0, 0, 0) }', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'clz(token)', 'if eq(returndatasize(), 0x20) { ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral'), 'prague'),
    ('leftover-staticcall-yul-fn', '', ['function g(t) { let s := staticcall(gas(), t, 0, 0, 0, 0x20) if eq(returndatasize(), 0x20) { s := mload(0) } }', 'mstore(0, amount)', 'g(token)', 'ok := eq(mload(0), 1)'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-yul-fn-nested', '', ['function g(t) { if t { let s := staticcall(gas(), t, 0, 0, 0, 0x20) if eq(returndatasize(), 0x20) { s := mload(0) } } }', 'mstore(0, amount)', 'g(token)', 'ok := eq(mload(0), 1)'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-clobbered-in-if', 'bytes memory data = abi.encode(amount);', ['function g(t) { let d := staticcall(gas(), t, 0, 0, 0, 0) }', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if eq(returndatasize(), 0x20) { g(token) ok := eq(mload(0), 1) }'], ('0, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-deep-shadowed-clz', 'bytes memory data = abi.encode(amount);', ['let y := 1', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0, 0x20)', 'if y { ' * 45 + 'function clz(t) { let d := staticcall(gas(), t, 0, 0, 0, 0) } clz(token) if eq(returndatasize(), 0x20) { ok := eq(mload(0), 1) } ' + '} ' * 45], ('0, 0x20)', 'static-output', 'YulLiteral'), 'prague'),
    ('leftover-staticcall-expr-call-clobber', 'bytes memory data = abi.encode(amount);', ['function g(t) -> r { r := call(gas(), t, 0, 0, 0, 0, 0x20) }', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0x00, 0x20)', 'if eq(returndatasize(), 0x20) { ok := eq(add(mload(0), g(token)), 1) }'], ('0x00, 0x20)', 'static-output', 'YulLiteral')),
    ('leftover-staticcall-stmt-call-clobber', 'bytes memory data = abi.encode(amount);', ['function g(t) -> r { r := call(gas(), t, 0, 0, 0, 0, 0x20) }', 'ok := staticcall(gas(), token, add(data, 0x20), mload(data), 0x00, 0x20)', 'if eq(returndatasize(), 0x20) { sstore(mload(0), g(token)) }'], ('0x00, 0x20)', 'static-output', 'YulLiteral')),
]


def block_source(prelude, lines):
    body = ''.join(f'            {line}\n' for line in lines)
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
            'contract C {\n    uint256 private pushes;\n    uint256 private lastAmount;\n'
            '    mapping(address => uint256) private m;\n\n'
            '    function f(address token, uint256 amount) external returns (bool ok) {\n'
            '        pushes += 1;\n        lastAmount = amount;\n'
            f'        {prelude}\n'
            '        assembly ("memory-safe") {\n'
            f'{body}'
            '        }\n    }\n}\n')


def source(expression):
    return ('// SPDX-License-Identifier: MIT\npragma solidity 0.8.34;\n\n'
            'contract C {\n    uint256 private pushes;\n    uint256 private lastAmount;\n\n'
            '    function f(address token, uint256 amount) external returns (bool ok) {\n'
            '        pushes += 1;\n        lastAmount = amount;\n'
            '        assembly ("memory-safe") {\n'
            '            mstore(0x00, amount)\n'
            f'            ok := {expression}\n'
            '        }\n    }\n}\n')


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
              Path(tempfile.mkdtemp(prefix='yul-memory-call-rejections-', dir=root / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    results = []
    cases = [(name, source(expression), expected, 'osaka') for name, expression, expected in CASES]
    cases += [(name, block_source(prelude, lines), expected, evm[0] if evm else 'osaka')
              for name, prelude, lines, expected, *evm in BLOCK_CASES]
    for name, text, expected, evm_version in cases:
        if args.only and args.only != name:
            continue
        directory = output / name
        directory.mkdir()
        (directory / 'Fixture.sol').write_text(text)
        driver = directory / 'Check.lean'
        driver.write_text(f'''import Compiler.SolidityImport.Import
solidity_import tested from "{directory}" entry "Fixture.sol"
  using {{ evmVersion := "{evm_version}", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract C
  function f(address,uint256)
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
            marker, key, *construct = expected
            line, column = location(text, marker)
            construct = construct[0] if construct else 'YulFunctionCall'
            diagnostic = (f'Fixture.sol:{line}:{column}: {construct}: '
                          f'[solidity-import:unsupported] {MESSAGES[key]}')
            if result.returncode == 0 or artifact.exists() or diagnostic not in log:
                raise SystemExit(f'{name}: expected exact located rejection {diagnostic!r}\n{log}')
        results.append({'case': name, 'diagnostic': diagnostic,
                        'sourceSha256': hashlib.sha256(text.encode()).hexdigest()})
        (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
        print(f'pass yul-memory-call-rejections-{name}', flush=True)
    print(f'yul memory call rejections passed: {output}')


if __name__ == '__main__':
    main()
