"""Real A/B/C sequence regression for the handwritten scalar instrument fixture."""
import argparse
import hashlib
import random
from pathlib import Path
import tempfile

from .anvil import Anvil, SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import HarnessError, SOLC, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence
from .identity import ImplementationIdentity
from .programs import stateful_scalar_source


ENVELOPE_MEM_SIG = 'inspectEnvelopeMem(((uint256,address,address,(address,uint256,uint256,address)[],uint256,uint256,address,address),bool,address,uint256,uint256,uint256,bytes32,address,bytes,address,address,bool,uint128,uint128,uint256),uint256)'
ENVELOPE_CD_SIG = 'inspectEnvelopeCd(((uint256,address,address,(address,uint256,uint256,address)[],uint256,uint256,address,address),bool,address,uint256,uint256,uint256,bytes32,address,bytes,address,address,bool,uint128,uint128,uint256),uint256,address)'
VERIFY_ENVELOPE_CD_SIG = 'verifyEnvelopeCd(((uint256,address,address,(address,uint256,uint256,address)[],uint256,uint256,address,address),bool,address,uint256,uint256,uint256,bytes32,address,bytes,address,address,bool,uint128,uint128,uint256),bytes32,uint256)'


def _encode_mixed_payload_call(
    rate_floor,
    *,
    min_rate=1200,
    allowed_caller=0x3001,
    active=1,
    tag=0xAABBCCDD << 224,
    weights=(10, 20),
    extra_len=None,
    extra_words=(0x11223344 << 224,),
    label_len=None,
    label_words=(0x616c706861 << 216,),
    raw_offset=64,
    raw_len=None,
    weights_rel_offset=None,
    extra_rel_offset=None,
    label_rel_offset=None,
):
    actual_extra_len = (32 * len(extra_words)) if extra_len is None else extra_len
    actual_label_len = (32 * len(label_words)) if label_len is None else label_len
    w_off = (7 * 32) if weights_rel_offset is None else weights_rel_offset
    e_off = (w_off + 32 * (1 + len(weights))) if extra_rel_offset is None else extra_rel_offset
    l_off = (e_off + 32 * (1 + len(extra_words))) if label_rel_offset is None else label_rel_offset
    inner_words = [
        min_rate,
        allowed_caller,
        active,
        tag,
        w_off,
        e_off,
        l_off,
        len(weights),
        *weights,
        actual_extra_len,
        *extra_words,
        actual_label_len,
        *label_words,
    ]
    actual_raw_len = (32 * len(inner_words)) if raw_len is None else raw_len
    return [raw_offset, rate_floor, actual_raw_len, *inner_words]


def _encode_envelope_call(
    extra_scalars,
    *,
    head=1,
    origin=0x1111,
    token=0x2222,
    items=(),
    deadline=1700000000,
    threshold=5000,
    first_gate=0x3333,
    second_gate=0x4444,
    flag=1,
    sender=0x5555,
    start=100,
    expiry=200,
    step=120,
    group=0xABCD,
    hook=0x6666,
    payload_words=(),
    payload_len=None,
    receiver=0x7777,
    validator=0x8888,
    limited=0,
    max_units=1000,
    max_amount=2000,
    rate_cap=300,
    envelope_offset=None,
    record_rel_offset=None,
    items_rel_offset=None,
    payload_rel_offset=None,
):
    head_arity = 1 + len(extra_scalars)
    top_off = (32 * head_arity) if envelope_offset is None else envelope_offset
    record_off = (15 * 32) if record_rel_offset is None else record_rel_offset
    items_off = (8 * 32) if items_rel_offset is None else items_rel_offset
    record_words = [
        head,
        origin,
        token,
        items_off,
        deadline,
        threshold,
        first_gate,
        second_gate,
        len(items),
    ]
    for item in items:
        record_words.extend(item)
    default_payload_off = 15 * 32 + 32 * len(record_words)
    payload_off = default_payload_off if payload_rel_offset is None else payload_rel_offset
    actual_payload_len = (32 * len(payload_words)) if payload_len is None else payload_len
    envelope_head = [
        record_off,
        flag,
        sender,
        start,
        expiry,
        step,
        group,
        hook,
        payload_off,
        receiver,
        validator,
        limited,
        max_units,
        max_amount,
        rate_cap,
    ]
    return [top_off, *extra_scalars, *envelope_head, *record_words, actual_payload_len, *payload_words]


def _encode_verify_envelope_call(
    root,
    actual_rate,
    *,
    min_rate=500,
    allowed_caller=0,
    leaf_index=0,
    proof=(),
    proof_rel_offset=128,
    payload_len=None,
    items=(),
    flag=1,
    limited=0,
    max_units=1000,
):
    payload_words = (min_rate, allowed_caller, leaf_index, proof_rel_offset, len(proof), *proof)
    return _encode_envelope_call(
        [root, actual_rate],
        items=items,
        payload_words=payload_words,
        payload_len=payload_len,
        flag=flag,
        limited=limited,
        max_units=max_units,
    )


def _bytes_words(payload):
    """ABI tail of one `bytes` value: its length and zero-padded words."""
    padded = payload + bytes(-len(payload) % 32)
    return [len(payload)] + [int.from_bytes(padded[i:i + 32], 'big') for i in range(0, len(padded), 32)]


_BYTE_PAYLOADS = {n: bytes(range(1, 1 + n)) for n in (0, 1, 3, 4, 5, 31, 32, 33, 40, 70)}


def _byte_buffer_calls():
    """Named `bytes memory` returns, calldata slices as helper arguments and
    bytes-member structs: empty, short and word-boundary payloads, and slice
    bounds on both sides of `start <= end <= length`."""
    calls = []
    for payload in _BYTE_PAYLOADS.values():
        calls.append(('namedReturnCopy(bytes)', [32] + _bytes_words(payload)))
        calls.append(('bytesStructDigest(bytes)', [32] + _bytes_words(payload)))
    for mode, size in ((0, 5), (1, 0), (1, 5), (2, 4), (3, 33), (255, 70), (256, 1), (257, 32)):
        calls.append(('namedReturnEarly(bytes,uint256)', [64, mode] + _bytes_words(_BYTE_PAYLOADS[size])))
    for size, start, end in ((0, 0, 0), (5, 0, 5), (5, 1, 3), (5, 3, 3), (5, 4, 3), (5, 0, 6),
                             (5, 6, 6), (40, 7, 39), (70, 0, 70), (33, 32, 33), (32, 31, 32),
                             (5, (1 << 256) - 1, 0), (5, 0, (1 << 256) - 1)):
        calls.append(('sliceArgumentDigest(bytes,uint256,uint256)',
                      [96, start, end] + _bytes_words(_BYTE_PAYLOADS[size])))
    # Reassigned `bytes memory` parameters and locals, named-result reads and
    # writes, and struct members beside `bytes` (#2678 review follow-up).
    for size in (0, 1, 5, 32, 33):
        calls.append(('parameterReassign(bytes)', [32] + _bytes_words(_BYTE_PAYLOADS[size])))
    for mode, size in ((0, 5), (1, 5), (2, 33), (3, 5), (4, 33), (3, 0), (1, 0)):
        calls.append(('localReassign(bytes,uint256)', [64, mode] + _bytes_words(_BYTE_PAYLOADS[size])))
    for mode, size in ((0, 0), (0, 5), (1, 5), (1, 0), (2, 33), (1, 70)):
        calls.append(('namedResultAlias(bytes,uint256)', [64, mode] + _bytes_words(_BYTE_PAYLOADS[size])))
    for n, size in ((0, 0), (1, 1), (2, 3), (3, 5), ((1 << 256) - 1, 40), (7, 70)):
        calls.append(('structMembers(bytes,uint256)', [64, n] + _bytes_words(_BYTE_PAYLOADS[size])))
    return calls


def _bytes_args(*payloads):
    """ABI arguments of a call taking only `bytes` values."""
    head, tail = [], []
    for payload in payloads:
        head.append(32 * len(payloads) + 32 * len(tail))
        tail.extend(_bytes_words(payload))
    return head + tail


def _stateless_byte_calls():
    """The stateless #2623 shape: named `bytes memory` / `bytes calldata` root
    returns, a slice-built struct, slice arguments, and both outcomes of the
    tag check (a matching and a mismatching signature)."""
    from eth_hash.auto import keccak
    calls = []
    for payload in _BYTE_PAYLOADS.values():
        calls.append(('echo(bytes)', _bytes_args(payload)))
        calls.append(('first(bytes)', _bytes_args(payload)))
        calls.append(('digestSlice(bytes)', _bytes_args(payload)))
    for size, start in ((0, 0), (5, 0), (5, 2), (5, 5), (5, 6), (40, 33), (70, (1 << 256) - 1)):
        calls.append(('echoCalldata(bytes,uint256)', [64, start] + _bytes_words(_BYTE_PAYLOADS[size])))
    for ctx, m in ((b'', b''), (b'ctx', bytes(range(40))), (bytes(255), b'm'), (bytes(256), b'm')):
        prefix = bytes(range(100, 132))
        m_prime = bytes([0, len(ctx) % 256]) + ctx + m
        tagged = bytes([1]) + keccak(prefix + m_prime)
        calls.append(('check(bytes,bytes,bytes)', _bytes_args(ctx, m, prefix + tagged)))
        calls.append(('check(bytes,bytes,bytes)', _bytes_args(ctx, m, prefix + bytes(33))))
    calls.append(('check(bytes,bytes,bytes)', _bytes_args(b'', b'', bytes(64))))
    for left, right, pick in ((5, 33, 0), (5, 33, 1), (5, 33, 4), (40, 1, 3), (5, 0, 12), (0, 5, 2)):
        words = _bytes_words(_BYTE_PAYLOADS[left])
        calls.append(('conditionalSlice(bytes,bytes,uint256)',
                      [96, 96 + 32 * len(words), pick] + words + _bytes_words(_BYTE_PAYLOADS[right])))
    return calls
def _struct_string_member_calls():
    """`string` members of ABI-decoded struct parameters (#2711): empty, short
    and word-boundary labels, memory and calldata structs, a `string` beside a
    `bytes` member, a `string` written to storage (then read back), a `string`
    inside a nested dynamic struct, and malformed heads: member offsets past
    calldata, beyond 64 bits, or backwards (`2**256 - 32`, which solc accepts
    for calldata structs, signed comparison, and rejects for memory structs),
    lengths past the payload or beyond 64 bits, a dirty `uint16` / `bool`, and
    truncated heads. Signatures first appear in the Model.lean function order."""
    cfg_sigs = ('scalarsBesideString((uint16,bool,string))', 'labelLength((uint16,bool,string))',
                'labelHash((uint16,bool,string))', 'labelLengthCalldata((uint16,bool,string))',
                'labelHashCalldata((uint16,bool,string))')
    tagged_sig = 'taggedDigest((string,uint256,bytes))'
    store_sigs = ('storeLabel((uint16,bool,string))', 'storeLabelCalldata((uint16,bool,string))')
    read_sig = 'readLabel()'
    nested_sigs = ('nestedName((uint256,(string,uint256,bytes)))',
                   'nestedNameCalldata((uint256,(string,uint256,bytes)))')
    partner = {0: 3, 1: 33, 5: 0, 31: 32, 32: 1, 33: 70, 70: 5}
    backwards = (1 << 256) - 32

    def tagged(name, weight, payload):
        # Tagged tuple body: name offset, weight, payload offset, then the tails.
        return [96, weight, 96 + 32 * len(name)] + name + payload

    calls = []
    for size in (0, 1, 5, 31, 32, 33, 70):
        label = _bytes_words(_BYTE_PAYLOADS[size])
        for narrow, flag in ((7, 0), (65535, 1)):
            cfg = [32, narrow, flag, 96] + label
            for sig in cfg_sigs:
                calls.append((sig, cfg))
        payload = _bytes_words(_BYTE_PAYLOADS[partner[size]])
        calls.append((tagged_sig, [32] + tagged(label, size + 1, payload)))
    for size in (0, 5, 32, 70, 1):
        label = _bytes_words(_BYTE_PAYLOADS[size])
        calls.append((store_sigs[0], [32, 3, 1, 96] + label))
        calls.append((read_sig, []))
        calls.append((store_sigs[1], [32, 4, 0, 96] + _bytes_words(_BYTE_PAYLOADS[partner[size]])))
        calls.append((read_sig, []))
    for size in (0, 5, 33, 70):
        name = _bytes_words(_BYTE_PAYLOADS[size])
        outer = [32, 1000 + size, 64] + tagged(name, size, _bytes_words(_BYTE_PAYLOADS[partner[size]]))
        for sig in nested_sigs:
            calls.append((sig, outer))
    label5 = _bytes_words(_BYTE_PAYLOADS[5])
    good = [32, 9, 1, 96] + label5
    malformed = (
        [32, 1 << 16, 0, 96] + label5,   # dirty uint16
        [32, 9, 2, 96] + label5,         # dirty bool
        [32, 9, 1, 4096] + label5,       # label offset past calldata
        [32, 9, 1, 1 << 64] + label5,    # label offset beyond 64 bits
        [32, 9, 1, backwards] + label5,  # backwards label offset: calldata accepts, memory reverts
        [32, 9, 1, 96, 200] + label5[1:],  # length past the payload
        [32, 9, 1, 96, 1 << 64],         # length beyond 64 bits
        [32, 9, 1],                      # truncated tuple head
        good[:-1],                       # truncated label word
    )
    for words in malformed:
        for sig in cfg_sigs + store_sigs:
            calls.append((sig, words))
    calls.append((read_sig, []))
    name5, payload3 = label5, _bytes_words(_BYTE_PAYLOADS[3])
    for name_off, payload_off in ((4096, None), (backwards, None), (None, 4096),
                                  (None, 1 << 64), (None, backwards), (None, (1 << 256) - 64)):
        body = tagged(name5, 7, payload3)
        if name_off is not None:
            body[0] = name_off
        if payload_off is not None:
            body[2] = payload_off
        calls.append((tagged_sig, [32] + body))
    for tag_off in (4096, backwards, (1 << 256) - 64):
        outer = [32, 1005, tag_off] + tagged(name5, 5, payload3)
        for sig in nested_sigs:
            calls.append((sig, outer))
    return calls


def _struct_array_param_calls():
    """Root `S[] calldata` / `S[] memory` parameters (#2708): empty and
    non-empty arrays, in- and out-of-range indices (Panic(0x32)), arrays behind
    scalar, `bytes` and `T[N]` head words, two arrays, dirty `address` /
    `uint64` / `bool` / `uint8` fields, and malformed heads (offset past
    calldata or beyond 64 bits, a length past the payload or beyond 64 bits,
    a truncated head), the `Panic(0x41)` boundary of each memory array
    allocation (no other memory is allocated before it), and `items[i]` bound
    to struct locals and passed to a helper."""
    calls = []
    item_sigs = ('processBatch((address,uint256)[])', 'sumCalldata((address,uint256)[])',
                 'sumMemory((address,uint256)[])')
    def items(n, dirty=False):
        words = [n]
        for k in range(n):
            words += [(0x1111 * (k + 1)) | ((1 << 160) if dirty and k == n - 1 else 0), 10 ** k + k]
        return words
    for n in (0, 1, 2, 5):
        for sig in item_sigs:
            calls.append((sig, [32] + items(n)))
        for i in (0, n - 1 if n else 0, n, (1 << 256) - 1):
            calls.append(('targetAt((address,uint256)[],uint256)', [64, i] + items(n)))
            calls.append(('targetAtMemory((address,uint256)[],uint256)', [64, i] + items(n)))
    for sig in item_sigs:
        calls.append((sig, [32] + items(3, dirty=True)))
    calls.append(('targetAt((address,uint256)[],uint256)', [64, 2] + items(3, dirty=True)))
    calls.append(('targetAt((address,uint256)[],uint256)', [64, 0] + items(3, dirty=True)))
    calls.append(('targetAtMemory((address,uint256)[],uint256)', [64, 0] + items(3, dirty=True)))
    malformed = (
        [4096] + items(2),             # offset past calldata
        [1 << 64] + items(2),          # offset beyond 64 bits
        [32, 3] + items(2)[1:],        # length past the payload
        [32, 1 << 64],                 # length beyond 64 bits
        [32, (1 << 256) - 1],          # length wrapping the payload bound
        [],                            # truncated head
        [32] + items(2)[:-1],          # truncated last element
        [0] + items(1),                # offset aliasing the head word itself
    )
    for words in malformed:
        for sig in item_sigs:
            calls.append((sig, words))
    def packed(n, dirty=None):
        words = [n]
        for k in range(n):
            amount, active, tag = 3 + k, k % 2, 7 * k
            if dirty == k:
                amount, active, tag = amount | (1 << 64), 2, 256
            words += [amount, active, tag]
        return words
    payload = _bytes_words(_BYTE_PAYLOADS[5])
    for n, dirty in ((0, None), (1, None), (4, None), (2, 1)):
        arr = packed(n, dirty)
        # head: a, b offset, c[0], c[1], items offset; tails: b, items
        calls.append(('afterHead(uint256,bytes,uint256[2],(uint64,bool,uint8)[])',
                      [5, 160, 11, 13, 160 + 32 * len(payload)] + payload + arr))
        calls.append(('afterHeadMemory(uint256,(uint64,bool,uint8)[],uint256)', [5, 96, 9] + arr))
    calls.append(('afterHead(uint256,bytes,uint256[2],(uint64,bool,uint8)[])',
                  [5, 160, 11, 13, 1 << 64] + payload + packed(1)))
    calls.append(('afterHeadMemory(uint256,(uint64,bool,uint8)[],uint256)', [5, 96]))
    for xs, ys in ((0, 0), (1, 0), (2, 3), (5, 1)):
        a, b = items(xs), items(ys)
        calls.append(('pairSum((address,uint256)[],(address,uint256)[])', [64, 64 + 32 * len(a)] + a + b))
    # Memory allocation boundary: the pointer array of length L ends at
    # 0x80 + 32*(L+1), which is 2**64 - 32 (fits; then the payload check
    # reverts empty) for L = 2**59 - 6 and 2**64 (Panic(0x41)) for 2**59 - 5.
    for length in ((1 << 59) - 6, (1 << 59) - 5):
        calls.append(('sumMemory((address,uint256)[])', [32, length]))
        calls.append(('targetAtMemory((address,uint256)[],uint256)', [64, 0, length]))
        calls.append(('afterHeadMemory(uint256,(uint64,bool,uint8)[],uint256)', [5, 96, 9, length]))
        calls.append(('pairSum((address,uint256)[],(address,uint256)[])', [64, 96, 0, length]))
    element_sigs = ('elementCalldata((address,uint256)[],uint256)',
                    'elementMemory((address,uint256)[],uint256)',
                    'elementCopied((address,uint256)[],uint256)',
                    'elementHelper((address,uint256)[],uint256)')
    for n in (1, 3):
        for i in (0, n - 1, n):
            for sig in element_sigs:
                calls.append((sig, [64, i] + items(n)))
    for sig in element_sigs:
        calls.append((sig, [64, 2] + items(3, dirty=True)))
        calls.append((sig, [64, 0] + items(3, dirty=True)))
        calls.append((sig, [64, 0, 3] + items(2)[1:]))
    # One element copied into storage (#2708), appended so earlier indices stay:
    # `Mixed` packs uint128, uint64 and bool into one slot and an address into
    # the next. In- and out-of-range indices (Panic(0x32)), an empty array, an
    # all-zero element (clears both slots), a dirty narrow member of the copied
    # element (empty revert) and of another element (a calldata copy reads only
    # the indexed element, a memory array decodes every element), the struct
    # variable read back, and the pushed elements read back in and out of range.
    mixed_sigs = ('keepCalldata((uint128,uint64,bool,address)[],uint256)',
                  'keepMemory((uint128,uint64,bool,address)[],uint256)',
                  'appendCalldata((uint128,uint64,bool,address)[],uint256)',
                  'appendMemory((uint128,uint64,bool,address)[],uint256)')
    def mixed(*elements):
        return [len(elements)] + [word for element in elements for word in element]
    full = ((1 << 128) - 1, (1 << 64) - 1, 1, (1 << 160) - 1)
    small, other, zero = (0x11, 0x22, 1, 0xaaaa), (7, 8, 0, 0xbeef), (0, 0, 0, 0)
    dirty = (((1 << 128) | 5, 1, 1, 1), (5, (1 << 64) | 1, 1, 1), (5, 1, 2, 1), (5, 1, 1, (1 << 160) | 1))
    for sig in mixed_sigs:
        for i in (1, 0, 2, 3, (1 << 256) - 1):
            calls.append((sig, [64, i] + mixed(small, full, other)))
        calls.append(('keptView()', []))
        calls.append((sig, [64, 0] + mixed()))
        calls.append((sig, [64, 0] + mixed(zero)))
        calls.append(('keptView()', []))
        for bad in dirty:
            calls.append((sig, [64, 1] + mixed(small, bad)))
        calls.append((sig, [64, 0] + mixed(full, dirty[2])))
    for k in (0, 4, 8, 9, (1 << 256) - 1):
        calls.append(('keptListAt(uint256)', [k]))
    return calls


def _bytes_array_param_calls():
    """Root `bytes[] calldata` / `bytes[] memory` parameters (#2701): empty,
    short and word-boundary elements, in- and out-of-range indices
    (Panic(0x32)), an array behind scalar and `bytes` head words, and
    malformed heads and element tails (offsets past calldata, beyond 64
    bits or backwards, lengths past the payload or beyond 64 bits, truncated
    calldata), and the `Panic(0x41)` boundaries of the memory pointer array
    and of an element's `bytes` allocation."""
    def array(*sizes):
        head, tail = [len(sizes)], []
        for size in sizes:
            head.append(32 * len(sizes) + 32 * len(tail))
            tail.extend(_bytes_words(_BYTE_PAYLOADS[size]))
        return head + tail
    calls = []
    shapes = ((), (0,), (5,), (31, 32, 33), (70, 0, 1, 4))
    for sizes in shapes:
        arr = array(*sizes)
        calls.append(('arrayLength(bytes[])', [32] + arr))
        calls.append(('digestAll(bytes[])', [32] + arr))
        calls.append(('totalLengthMemory(bytes[])', [32] + arr))
        for i in sorted({0, max(len(sizes) - 1, 0), len(sizes), (1 << 256) - 1}):
            for sig in ('lengthAt(bytes[],uint256)', 'hashAt(bytes[],uint256)',
                        'hashAtMemory(bytes[],uint256)', 'packedAt(bytes[],uint256)'):
                calls.append((sig, [64, i] + arr))
        payload = _bytes_words(_BYTE_PAYLOADS[3])
        calls.append(('afterHead(uint256,bytes,bytes[])',
                      [7, 96, 96 + 32 * len(payload)] + payload + arr))
    good = array(5, 33)
    malformed_heads = (
        [4096] + good,                       # array offset past calldata
        [1 << 64] + good,                    # array offset beyond 64 bits
        [32, 3] + good[1:],                  # length past the head words
        [32, 1 << 64],                       # length beyond 64 bits
        [],                                  # truncated head
    )
    malformed_elements = (
        [32, 2, 4096, 128] + good[3:],       # element offset past calldata
        [32, 2, 64, 1 << 64] + good[3:],     # element offset beyond 64 bits
        [32, 2, 64, 128, 200] + good[4:],    # element length past the payload
        [32, 1, 32, 1 << 64],                # element length beyond 64 bits
        [32] + good[:-1],                    # truncated last element
    )
    for words in malformed_heads + malformed_elements:
        calls.append(('arrayLength(bytes[])', words))
        calls.append(('digestAll(bytes[])', words))
        calls.append(('totalLengthMemory(bytes[])', words))
        calls.append(('lengthAt(bytes[],uint256)', [64, 0] + words[1:] if words else [64]))
        calls.append(('hashAt(bytes[],uint256)', [64, 1] + words[1:] if words else [64]))
    # A backwards element offset (signed): calldata accepts it, like solc's
    # `access_calldata_tail` (the element is the array length word and on),
    # memory rejects it (unsigned 64-bit bound).
    backwards = (1 << 256) - 32
    for index, words in ((0, [32, 2, backwards, 128] + good[3:]),
                         (1, [32, 2, 64, backwards] + good[3:])):
        for sig in ('lengthAt(bytes[],uint256)', 'hashAt(bytes[],uint256)',
                    'hashAtMemory(bytes[],uint256)'):
            calls.append((sig, [64, index] + words[1:]))
        calls.append(('totalLengthMemory(bytes[])', words))
        calls.append(('digestAll(bytes[])', words))
    # Memory allocation boundaries. The pointer array of length L ends at
    # 0x80 + 32*(L+1): 2**64 - 32 (fits; the payload check then reverts empty)
    # for L = 2**59 - 6, and 2**64 (Panic(0x41)) for 2**59 - 5. The only
    # element of a one-element array is allocated at 0xc0 with
    # round_up(len) + 32 bytes: it ends at 2**64 - 32 for len = 2**64 - 0x100
    # and at 2**64 for len = 2**64 - 0xe0.
    for length in ((1 << 59) - 6, (1 << 59) - 5):
        calls.append(('totalLengthMemory(bytes[])', [32, length]))
        calls.append(('hashAtMemory(bytes[],uint256)', [64, 0, length]))
    for length in ((1 << 64) - 0x100, (1 << 64) - 0xe0):
        calls.append(('totalLengthMemory(bytes[])', [32, 1, 32, length]))
        calls.append(('hashAtMemory(bytes[],uint256)', [64, 0, 1, 32, length]))
    return calls


def _calldata_bytes_wrapped_offset_calls():
    """Calldata `bytes`/`string` reached through a signed tail check, at every
    offset boundary (CalldataBytesWrappedOffsetSequence): element / member
    offsets 2^255 (accepted, zero length, data past calldatasize: via-IR's
    conversions revert, legacy and encodings do not), 2^255 - 1, 2^64,
    2^64 - 1 (rejected at the access), the backwards offsets that make the
    data pointer wrap to 0 and 31 or stay past calldatasize, the offset that
    reads the selector word as a length, the largest in-bounds offset and one
    past it, lengths 2^64 - 1, 2^64, exact and one past the payload, and an
    out-of-range index (Panic(0x32)); a nested struct whose inner pointer is
    2^255; a root `bytes calldata` parameter (unsigned entry checks)."""
    M = 1 << 256
    w5 = _bytes_words(_BYTE_PAYLOADS[5])
    w3 = _bytes_words(_BYTE_PAYLOADS[3])
    w33 = _bytes_words(_BYTE_PAYLOADS[33])
    converting = ('elementHash', 'elementLocal', 'elementAssign',
                  'elementMemoryArg', 'elementCalldataArg', 'elementHelperReturn',
                  'elementSliceHash', 'elementSliceLocalHash', 'elementSliceHelperHash',
                  'elementTernaryHash', 'elementTernaryMemoryArg',
                  'elementSliceMemoryArg', 'elementSliceCalldataArg', 'elementStringArg',
                  'elementMixedPacked')
    encoding = ('elementPacked', 'elementEncoded', 'elementLength', 'elementStore', 'elementEmit')
    calls = []
    # `d` = [64, i, 1, rel, tail]: the array data starts at 100, its one head
    # word sits there, so `rel` is relative to 100 and calldatasize is
    # 4 + 32 * len(words).
    element_offsets = (
        (32, w5), (32, [0]), (32, w33), (1 << 255, w5), (M - 200, w5),
        (M - 132, w5), (M - 101, w5), (M - 116, w5), (M - 32, w5), (M - 100, w5),
        ((1 << 255) - 1, w5), (1 << 64, w5), ((1 << 64) - 1, w5), (33, [0]),
        (32, [1 << 64]), (32, [(1 << 64) - 1]), (32, [33] + w5[1:]), (32, [32] + w5[1:]))
    for name in converting + encoding:
        sig = name + '(bytes[],uint256)'
        for rel, tail in element_offsets:
            calls.append((sig, [64, 0, 1, rel % M] + tail))
        calls.append((sig, [64, 1, 1, 32] + w5))
    # Argument order: `two(x, 10 / j)` converts `x` after `10 / j`, so with
    # j = 0 Panic(0x12) wins over a wrapped pointer's conversion revert.
    for name in ('orderElement', 'orderSlice', 'orderTernary', 'orderString', 'orderRelay'):
        sig = name + '(bytes[],uint256,uint256)'
        for rel, tail in ((32, w5), (1 << 255, w5), (M - 200, w5), (M - 132, w5)):
            for j in (0, 1):
                calls.append((sig, [96, 0, j, 1, rel % M] + tail))
    box_sig = '(uint256,bytes,string)'
    for off in (96, 1 << 255, M - 200):
        for j in (0, 1):
            calls.append(('orderMember(' + box_sig + ',uint256)', [64, j, 9, off % M, 160] + w5 + w3))
    member_names = ('memberHash', 'memberReturn', 'memberLocal', 'memberMemoryArg',
                    'memberCalldataArg', 'memberPacked')
    label_names = ('labelHash', 'labelLocal', 'labelMemoryArg', 'labelBytesArg')
    # `b` = [32, tag, payload offset, label offset, payload, label]: the struct
    # starts at 36 and its offsets are relative to it.
    member_offsets = (96, 1 << 255, M - 200, M - 68, M - 37, M - 32, (1 << 255) - 1,
                      1 << 64, (1 << 64) - 1, 4096)
    for name in member_names:
        for off in member_offsets:
            calls.append((name + '(' + box_sig + ')', [32, 9, off % M, 160] + w5 + w3))
    for name in label_names:
        for off in member_offsets:
            calls.append((name + '(' + box_sig + ')', [32, 9, 96, (off + 64) % M if off == 96 else off % M] + w5 + w3))
    outer = 'nestedHash((uint256,' + box_sig + '))'
    for inner, pay in ((64, 96), (1 << 255, 96), (M - 200, 96), (64, 1 << 255), (64, M - 132),
                       ((1 << 255) - 1, 96), (1 << 64, 96)):
        calls.append((outer, [32, 11, inner % M, 9, pay % M, 160] + w5 + w3))
    for name in ('rootHash', 'rootReturn'):
        for words in ([32] + w5, [32, 0], [1 << 255] + w5, [1 << 64] + w5, [(1 << 64) - 1] + w5,
                      [32, 1 << 64], [32, 33] + w5[1:], [64, 0, 0], [96, 0]):
            calls.append((name + '(bytes)', words))
    return calls


def _struct_bytes_array_param_calls():
    """Root `S[] calldata` / `S[] memory` parameters of dynamic structs (#2841):
    `Node` is `(uint16, enum, bytes)`, `Label` is `(string, uint64)`. Empty, one
    and several elements with zero-length, short, word-boundary and >32-byte
    `bytes`; in- and out-of-range indices (Panic(0x32)); the array behind
    scalar and `bytes` head words; dirty `uint16` and out-of-range enum words
    (empty revert); malformed array heads, element offsets and `bytes` tails
    (past calldata, beyond 64 bits, backwards: signed, so calldata accepts and
    memory reverts), aliasing elements (two heads pointing at the same tail),
    an element offset into the head words, unpadded and trailing data, and
    the `Panic(0x41)` boundaries of the pointer array and of an element's
    `bytes` allocation."""
    def nodes(*specs, heads=None):
        tails, offsets = [], []
        for parent, kind, size in specs:
            offsets.append(32 * len(specs) + 32 * len(tails))
            tails += [parent, kind, 96] + _bytes_words(_BYTE_PAYLOADS[size])
        return [len(specs)] + (heads if heads is not None else offsets) + tails
    def labels(*specs):
        tails, offsets = [], []
        for size, weight in specs:
            offsets.append(32 * len(specs) + 32 * len(tails))
            tails += [64, weight] + _bytes_words(_BYTE_PAYLOADS[size])
        return [len(specs)] + offsets + tails
    sigs = ('count((uint16,uint8,bytes)[])', 'countMemory((uint16,uint8,bytes)[])')
    at_sigs = ('nodeAt((uint16,uint8,bytes)[],uint256)', 'nodeAtMemory((uint16,uint8,bytes)[],uint256)')
    all_sigs = ('digestAll((uint16,uint8,bytes)[])', 'digestAllMemory((uint16,uint8,bytes)[])')
    label_sigs = ('weights((string,uint64)[])', 'weightsMemory((string,uint64)[])')
    head_sig = 'afterHead(uint256,bytes,(uint16,uint8,bytes)[])'
    calls = []
    shapes = ((), ((7, 1, 0),), ((65535, 2, 33),), ((1, 0, 5), (2, 1, 32), (3, 2, 70)),
              ((0, 0, 31), (9, 2, 0), (4, 1, 1), (5, 0, 40)))
    for specs in shapes:
        arr = nodes(*specs)
        for sig in sigs + all_sigs:
            calls.append((sig, [32] + arr))
        n = len(specs)
        for i in sorted({0, max(n - 1, 0), n, (1 << 256) - 1}):
            for sig in at_sigs:
                calls.append((sig, [64, i] + arr))
        payload = _bytes_words(_BYTE_PAYLOADS[3])
        calls.append((head_sig, [7, 96, 96 + 32 * len(payload)] + payload + arr))
    for specs in ((), ((0, 5),), ((33, 1 << 63), (32, 2), (70, 3))):
        for sig in label_sigs:
            calls.append((sig, [32] + labels(*specs)))
    good = nodes((1, 1, 5), (2, 2, 33))
    backwards = (1 << 256) - 32
    def at(words, index=0):
        return [(sig, [64, index] + words[1:]) for sig in at_sigs]
    def patch(index, value):
        # `good` = [length, head0, head1, parent0, kind0, bytes0 offset, bytes0 length, ...].
        words = list(good)
        words[index] = value
        return [32] + words
    # First wrapped-field case (the field-signed-tail mutant's killing input):
    # `nodeAt` with the first `bytes` field offset 2^255 reverts only under via-IR.
    calls.append((at_sigs[0], [64, 0] + patch(5, 1 << 255)[1:]))
    # A backwards element offset 2^256 - 64 for a memory copy: the element then
    # starts in the head words, reads well-formed fields, and only the eager
    # copy's 64-bit offset bound rejects it (the offset-bound mutant's killing input).
    for sig in (sigs[1], all_sigs[1]):
        calls.append((sig, patch(2, (1 << 256) - 64)))
    malformed = (
        [4096] + good,                                 # array offset past calldata
        [1 << 64] + good,                              # array offset beyond 64 bits
        [32, 3] + good[1:],                            # length past the head words
        [32, 1 << 64],                                 # length beyond 64 bits
        [],                                            # truncated head
        patch(2, 4096),                                # element offset past calldata
        patch(2, 1 << 64),                             # element offset beyond 64 bits
        patch(2, backwards),                           # backwards element offset
        patch(2, 64 + 32 * 3),                         # element head inside the previous tail
        [32, 1, 4096 - 64],                            # element head truncated by calldatasize
        [32, 1, 32, 7, 1],                             # element head (3 words) past calldata after 2
        patch(5, 1 << 64),                             # first `bytes` offset beyond 64 bits
        patch(5, 4096),                                # first `bytes` offset past calldata
        patch(5, backwards),                           # backwards `bytes` offset
        patch(6, 200),                                 # `bytes` length past the payload
        patch(6, 1 << 64),                             # `bytes` length beyond 64 bits
        patch(3, 1 << 16),                             # dirty uint16 parent
        patch(4, 3),                                   # out-of-range enum
        patch(4, 255),                                 # out-of-range enum (uint8 max)
        patch(4, 1 << 255),                            # out-of-range enum (high bit)
        [32] + good[:-1],                              # truncated last `bytes` word
        [32] + good + [0xdead, 0xbeef],                # trailing data
    )
    for words in malformed:
        for sig in sigs + all_sigs:
            calls.append((sig, words))
        calls.extend(at(words, 1))
    aliased = [2, 64, 64, 9, 1, 96] + _bytes_words(_BYTE_PAYLOADS[4])
    into_heads = [2, 64, 0, 9, 1, 96] + _bytes_words(_BYTE_PAYLOADS[4])
    unpadded = nodes((3, 2, 5))[:-1] + [int.from_bytes(_BYTE_PAYLOADS[5], 'big')]
    for words in (aliased, into_heads):
        for sig in sigs + all_sigs:
            calls.append((sig, [32] + words))
        calls.extend(at(words, 0) + at(words, 1))
    raw_unpadded = [32] + unpadded
    calls.extend((sig, raw_unpadded) for sig in sigs + all_sigs)
    calls.extend(at(unpadded, 0))
    # The `bytes` field returned (calldata, memory), re-encoded, indexed
    # (`Panic(0x32)` past its length) and written to storage, then read back.
    field_sigs = ('payloadAt((uint16,uint8,bytes)[],uint256)',
                  'payloadAtMemory((uint16,uint8,bytes)[],uint256)',
                  'encodedAt((uint16,uint8,bytes)[],uint256)')
    byte_sig = 'byteAt((uint16,uint8,bytes)[],uint256,uint256)'
    store_sig = 'storePayload((uint16,uint8,bytes)[],uint256)'
    stored_sig = 'storedPayloadHash()'
    for specs in shapes[1:]:
        arr = nodes(*specs)
        for i in sorted({0, len(specs) - 1, len(specs)}):
            for sig in field_sigs:
                calls.append((sig, [64, i] + arr))
        size = specs[-1][2]
        for j in sorted({0, max(size - 1, 0), size}):
            calls.append((byte_sig, [96, len(specs) - 1, j] + arr))
        calls.append((store_sig, [64, len(specs) - 1] + arr))
        calls.append((stored_sig, []))
    for words in (patch(5, backwards), patch(6, 200), patch(2, 1 << 64), patch(4, 3)):
        for sig in field_sigs + (store_sig,):
            calls.append((sig, [64, 0] + words[1:]))
        calls.append((byte_sig, [96, 0, 0] + words[1:]))
    calls.append((stored_sig, []))
        # A dirty `string` field offset and a dirty `uint64` weight.
    for words in ([32, 1, 32, 1 << 64, 2, 0], [32, 1, 32, 64, 1 << 64, 0]):
        for sig in label_sigs:
            calls.append((sig, words))
    # Memory allocation boundaries. The pointer array of length L ends at
    # 0x80 + 32*(L+1): 2**64 - 32 (fits; the payload check then reverts
    # empty) for L = 2**59 - 6 and 2**64 (Panic(0x41)) for 2**59 - 5. The one
    # element of a one-element array is allocated at 0xc0 (96 bytes); its
    # `bytes` buffer at 0x120 with round_up(len) + 32 bytes ends at 2**64 - 32
    # for len = 2**64 - 0x160 and at 2**64 for len = 2**64 - 0x140.
    for length in ((1 << 59) - 6, (1 << 59) - 5):
        calls.append((sigs[1], [32, length]))
        calls.append((at_sigs[1], [64, 0, length]))
    for length in ((1 << 64) - 0x160, (1 << 64) - 0x140):
        calls.append((sigs[1], [32, 1, 32, 1, 1, 96, length]))
        calls.append((all_sigs[1], [32, 1, 32, 1, 1, 96, length]))
    # Wrapped element / field offsets (2^255, 2^256 - 300): the element or its
    # `bytes` field passes the signed tail check with length 0 and a data pointer
    # past calldatasize; via-IR's conversions (hash, return) revert, legacy and
    # encodings (`abi.encode`, storage) do not, `f[j]` panics everywhere. Memory
    # copies reject the offset at entry. Appended last: the mutation budget's
    # killing inputs keep their indices (4, 106, 125).
    M = 1 << 256
    for value in (1 << 255, M - 300):
        for index, words in ((2, patch(2, value)), (5, patch(5, value))):
            for sig in at_sigs + field_sigs + (store_sig,):
                calls.append((sig, [64, 0] + words[1:]))
            calls.append((byte_sig, [96, 0, 0] + words[1:]))
    calls.append((stored_sig, []))
    record_sig = 'recordFromMemory((uint16,uint8,bytes)[],uint256)'
    for specs in shapes:
        for i in sorted({0, len(specs)}):
            calls.append((record_sig, [64, i] + nodes(*specs)))
    # An element bound to an `S calldata` local (#3048): every shape at in- and
    # out-of-range indices, then the malformed heads, aliased and unpadded
    # elements and wrapped offsets that `nodeAt` sees. Appended last, so the
    # killing inputs above keep their indices.
    local_sig = 'nodeAtLocal((uint16,uint8,bytes)[],uint256)'
    for specs in shapes:
        n = len(specs)
        for i in sorted({0, max(n - 1, 0), n, M - 1}):
            calls.append((local_sig, [64, i] + nodes(*specs)))
    for words in malformed:
        calls.append((local_sig, [64, 1] + words[1:]))
    for words in (aliased, into_heads, unpadded):
        calls.append((local_sig, [64, 0] + words))
    for value in (1 << 255, M - 300):
        for index in (2, 5):
            calls.append((local_sig, [64, 0] + patch(index, value)[1:]))
    return calls


# Root ABI parameter fixtures (#2711, #2708, #2701): every signature of each
# call list, keyed by the call-list generator that drives it. The selectors are
# passed to the model's `compile` in this order (first appearance in each call
# list), and `compile` maps them positionally onto the Model.lean function list,
# so each fixture's Model.lean lists its roots in that same order.
def _nested_struct_calls():
    return ([('snapshot(uint256)', [k]) for k in (7, (1 << 128) + 3)] +
            [('nestedOrder(uint256)', [x]) for x in (0, 41)])


def _struct_memory_array_root_calls():
    """A root `S[] memory` parameter passed to `S[]` helpers (#2721): empty,
    one and three elements, and a dirty `uint64` field (ABI revert)."""
    def items(n, dirty=False):
        words = [n]
        for k in range(n):
            words += [0x2222 * (k + 1), 10 ** k + k, (k + 1) | ((1 << 64) if dirty and k == n - 1 else 0), k % 2]
        return words
    sig = 'rootShared((address,uint256,uint64,bool)[])'
    return [(sig, [32] + items(n)) for n in (0, 1, 3)] + [(sig, [32] + items(2, dirty=True))]


def _fixed_bytes_width_calls():
    """`bytes1` / `bytes19` / `bytes31` / `bytes16` root parameters (#2832): clean left-aligned
    words (zero, mixed, every value byte set), then a nonzero low padding byte in
    each parameter, including the highest padding bit of `bytes19`, which solc's
    ABI decoder rejects with empty revert data; and a `bytes1` hex-digit parser."""
    a, b, c = 0x61 << 248, 0x0102030405060708090a0b0c0d0e0f10111213 << 104, ((1 << 248) - 3) << 8
    sig = 'widths(bytes1,bytes19,bytes31)'
    calls = [(sig, [a, b, c]), (sig, [0, 0, 0]),
             (sig, [0xff << 248, ((1 << 152) - 1) << 104, ((1 << 248) - 1) << 8]),
             (sig, [a | 1, b, c]), (sig, [a, b | (1 << 103), c]), (sig, [a, b | 1, c]),
             (sig, [a, b, c | 1])]
    calls += [('nibble(bytes1)', [ch << 248]) for ch in (0x30, 0x39, 0x61, 0x66, 0x67, 0xff)]
    calls.append(('nibble(bytes1)', [(0x61 << 248) | 1]))
    # `bytes16` (a width with its own lowering): clean words, then a nonzero low padding
    # byte and the highest padding bit (both revert in solc's decoder); k reaches every
    # byte of the Yul-assigned `bytes16` local, including its dirty low half.
    h = 0x00112233445566778899aabbccddeeff << 128
    sig16 = 'width16(bytes16,uint256)'
    calls += [(sig16, [h, k]) for k in (0, 1, (1 << 128) - 1, 1 << 128, (1 << 256) - 1)]
    calls += [(sig16, [0, 0]), (sig16, [((1 << 128) - 1) << 128, 7]),
              (sig16, [h | 1, 0]), (sig16, [h | (1 << 127), 0]), (sig16, [(1 << 256) - 1, 0])]
    return calls


def _struct_param_fields_calls():
    """Root static/dynamic struct and `S[]` parameters with UDVT (`address`,
    `uint128`, `uint24`, `int24`, `bytes4`, `bool`), file- and contract-scoped
    `enum`, interface, `bytes`, and `string` fields (#2841): valid inputs
    (including negative `int24` values), dirty words for every scalar/UDVT/enum
    field (reverted on read in calldata, eagerly at entry in memory), truncated
    heads, and malformed dynamic offsets."""
    static_cd = 'readStaticCalldata((address,uint24,int24,address,bytes4,bool,uint8,uint8))'
    static_mem = 'readStaticMemory((address,uint24,int24,address,bytes4,bool,uint8,uint8))'
    static_fee = 'readStaticCalldataFee((address,uint24,int24,address,bytes4,bool,uint8,uint8))'
    static_after = 'readStaticAfterHead(uint256,(address,uint24,int24,address,bytes4,bool,uint8,uint8),uint256)'
    static_rec = 'recordStatic((address,uint24,int24,address,bytes4,bool,uint8,uint8))'
    dyn_cd = 'readDynamicCalldata((address,uint128,int24,bytes4,uint8,bytes,string))'
    dyn_mem = 'readDynamicMemory((address,uint128,int24,bytes4,uint8,bytes,string))'
    dyn_amt = 'readDynamicCalldataAmount((address,uint128,int24,bytes4,uint8,bytes,string))'
    entry_cd = 'entryAtCalldata((address,int24,bytes4,uint8)[],uint256)'
    entry_mem = 'entryAtMemory((address,int24,bytes4,uint8)[],uint256)'

    tag_ok = 0xdeadbeef << 224
    neg60 = (1 << 256) - 60
    min_i24 = (1 << 256) - (1 << 23)
    max_i24 = (1 << 23) - 1

    def static_words(acct=0x1111, fee=3000, delta=neg60, target=0x2222,
                     tag=tag_ok, active=1, mode=2, level=1):
        return [acct, fee, delta, target, tag, active, mode, level]

    def dyn_words(acct=0x1111, amount=99, delta=neg60, tag=tag_ok, mode=1,
                  proof_size=5, label_size=3, proof_off=None, label_off=None):
        p_words = _bytes_words(_BYTE_PAYLOADS[proof_size])
        l_words = _bytes_words(_BYTE_PAYLOADS[label_size])
        p_off = 224 if proof_off is None else proof_off
        l_off = 224 + 32 * len(p_words) if label_off is None else label_off
        return [32, acct, amount, delta, tag, mode, p_off, l_off] + p_words + l_words

    def entries(*specs):
        words = [len(specs)]
        for acct, delta, tag, mode in specs:
            words += [acct, delta, tag, mode]
        return words

    calls = []
    # Valid static structs (inline, no offset word) across boundary values.
    for w in (static_words(), static_words(delta=0, active=0, mode=0, level=0),
              static_words(delta=min_i24, fee=(1 << 24) - 1, mode=2, level=1),
              static_words(delta=max_i24, acct=(1 << 160) - 1, tag=0)):
        calls += [(static_cd, w), (static_mem, w), (static_fee, w), (static_rec, w)]
    # Dirty static struct fields: memory rejects every dirty field eagerly;
    # calldata rejects on read; `readStaticCalldataFee` rejects only dirty `fee`.
    dirty_static = (
        static_words(acct=1 << 160),
        static_words(fee=1 << 24),
        static_words(delta=1 << 23),
        static_words(delta=(1 << 256) - (1 << 23) - 1),
        static_words(target=1 << 160),
        static_words(tag=tag_ok | 1),
        static_words(active=2),
        static_words(mode=3),
        static_words(level=2),
    )
    for w in dirty_static:
        calls += [(static_cd, w), (static_mem, w), (static_fee, w), (static_rec, w)]
    # Truncated static struct head.
    calls += [(static_cd, static_words()[:7]), (static_mem, static_words()[:7])]
    # Static struct after a scalar head word and before a trailing scalar.
    calls += [
        (static_after, [7] + static_words() + [11]),
        (static_after, [7] + static_words(delta=1 << 23) + [11]),
        (static_after, [7] + static_words(tag=tag_ok | 1) + [11]),
        (static_after, [7] + static_words(mode=3) + [11]),
        (static_after, [7] + static_words(level=2) + [11]),
    ]
    # Valid dynamic structs with `bytes` and `string` fields.
    for p_sz, l_sz, d in ((0, 0, 0), (5, 3, neg60), (32, 33, min_i24), (70, 1, max_i24)):
        w = dyn_words(proof_size=p_sz, label_size=l_sz, delta=d)
        calls += [(dyn_cd, w), (dyn_mem, w), (dyn_amt, w)]
    # Dirty dynamic struct fields + malformed dynamic offsets/tails.
    for w in (
        dyn_words(acct=1 << 160),
        dyn_words(amount=1 << 128),
        dyn_words(delta=1 << 23),
        dyn_words(tag=tag_ok | 1),
        dyn_words(mode=3),
        dyn_words(proof_off=1 << 64),
        dyn_words(label_off=4096),
        dyn_words()[:6],
    ):
        calls += [(dyn_cd, w), (dyn_mem, w), (dyn_amt, w)]
    # Flat struct array `Entry[]` with UDVT + signed + bytes4 + enum fields.
    good_arr = entries((0x1111, neg60, tag_ok, 1), (0x2222, max_i24, 0, 2))
    for i in (0, 1, 2):
        calls += [(entry_cd, [64, i] + good_arr), (entry_mem, [64, i] + good_arr)]
    for bad_arr in (
        entries((1 << 160, 0, tag_ok, 0)),
        entries((0x1111, 1 << 23, tag_ok, 0)),
        entries((0x1111, 0, tag_ok | 1, 0)),
        entries((0x1111, 0, tag_ok, 3)),
    ):
        calls += [(entry_cd, [64, 0] + bad_arr), (entry_mem, [64, 0] + bad_arr)]
    return calls


def _bytes_concat_rebind_encode_call_calls():
    """Byte-buffer shapes the importer admits on purpose
    (BytesConcatRebindEncodeCallSequence): root `bytes.concat` returns over
    zero, small, high-byte and all-ones words; tuple assignment into a
    `new bytes(n)` local for n = x + 1 short, word-boundary and long, the
    helper's custom-error revert (x = 7), the initialiser's `Panic(0x41)`
    (x = 2^64) and `Panic(0x11)` (x = 2^256 - 1), and the two-step rebinding
    with an empty buffer (`r[0]` panics, x % 70 == 0); `abi.encodeCall` with a
    static struct beside a literal, empty, short, word-boundary and long
    calldata `bytes`, a dirty `bytes` length and an offset past calldata, and
    a packed `(uint8, address, bool)` struct after a `string` of 0 to 65 bytes
    with dirty `uint8` / `address` words; `bytes.concat` used as a value, as a
    `bytes32` conversion and indexed in and past its 36-byte buffer
    (`Panic(0x32)` at 36, 1000 and 2^256 - 1)."""
    M = 1 << 256
    words = (0, 1, 0xff, 1 << 255, (0xdeadbeef << 224) | 0x1234, M - 1)
    calls = [('concatWord(uint256)', [w]) for w in words]
    for x, tag in ((0, 0), (7, 0xab << 248), (M - 1, (0x01020304 << 224) | 0xff), (1 << 128, M - 1)):
        calls.append(('concatWords(uint256,bytes32)', [x, tag]))
    for x in (0, 1, 2, 7, 30, 31, 32, 33, 1000, 1 << 64, M - 1):
        calls.append(('rebindNewBytes(uint256)', [x]))
    for x in (0, 1, 2, 14, 15, 69, 70, 71, 141, 1 << 64, M - 1):
        calls.append(('rebindNewBytesTwice(uint256)', [x]))
    for x in (0, 1, 1 << 255, M - 1):
        calls.append(('encodeStructBesideLiteral(uint256)', [x]))
    sig = 'encodeStructBesideCalldata(uint256,uint256,bytes)'
    for x, y, size in ((0, 0, 0), (1, 2, 1), (M - 1, 1 << 200, 31), (5, 6, 32), (7, 8, 33), (9, 10, 70)):
        calls.append((sig, [x, y, 96] + _bytes_words(_BYTE_PAYLOADS[size])))
    calls.append((sig, [1, 2, 96, 200] + _bytes_words(_BYTE_PAYLOADS[5])[1:]))
    calls.append((sig, [1, 2, 4096]))
    sig = 'encodeStructAfterString(uint8,address,uint256)'
    for tag, who, n in ((0, 0, 0), (0xab, 0x1234, 1), (0xff, (1 << 160) - 1, 31), (7, 0xbeef, 32),
                        (9, 0xcafe, 33), (1, 2, 65), (3, 4, 66), (5, 6, M - 1)):
        calls.append((sig, [tag, who, n]))
    calls.append((sig, [256, 1, 3]))
    calls.append((sig, [1, 1 << 160, 3]))
    for x, tag in ((0, 0), (M - 1, 0xab << 248), ((0xdeadbeef << 224) | 7, (0x01020304 << 224) | 0xff),
                   (1 << 128, M - 1)):
        calls.append(('concatHead(uint256,bytes32)', [x, tag]))
    for x, i in ((M - 1, 0), ((0xdeadbeef << 224) | 0x1234, 31), (0x1234, 32), (0x01020304, 35),
                 (0x01020304, 36), (7, 1000), (M - 1, M - 1), (1 << 255, 3)):
        calls.append(('concatByteAt(uint256,uint256)', [x, i]))
    return calls



def _memory_struct_array_signed_calls():
    """`S[] memory` of structs with signed members (MemoryStructArraySignedSequence):
    member writes of zero, small, negative and both int128 extremes (`Panic(0x11)`
    one below the minimum, `Panic(0x41)` for a 2^64 length), an alias through another
    element, narrowing `int128(int256)` of words around +-2^127 and with high bits
    set, int8 / int64 / int256 members beside a uint16 (zeroed elements, out-of-range
    `Panic(0x32)`), element-to-storage and storage-to-element copies, `delete`, and
    the helper's negation (`Panic(0x11)` at the minimum). Dirty words for every
    narrow signed parameter revert in solc's ABI decoder."""
    M = 1 << 256
    def s(v):
        return v % M
    lo128, hi128 = -(1 << 127), (1 << 127) - 1
    calls = []
    for x, n in ((0, 0), (5, 3), (-1, 1), (-7, 3), (hi128, 2), (lo128, 1), (lo128, 2),
                 (lo128 + 2, 3), (3, 1 << 64)):
        calls.append(('fillCells(int128,uint256)', [s(x), n]))
    calls.append(('fillCells(int128,uint256)', [1 << 200, 1]))
    calls.append(('fillCells(int128,uint256)', [1 << 127, 1]))
    for x, y in ((0, 0), (5, -9), (lo128, hi128), (-1, 1)):
        calls.append(('aliasCells(int128,int128)', [s(x), s(y)]))
    for w in (0, -1, 1 << 127, (1 << 127) - 1, lo128, lo128 - 1, (1 << 200) + 5, -(1 << 255),
              (1 << 255) - 1, (1 << 128) - 1):
        calls.append(('narrowCell(int256)', [s(w)]))
    sig = 'mixed(int8,int64,int256,uint256,uint256)'
    for a8, m64, w256, n, i in ((-1, -1, -1, 1, 0), (-128, -(1 << 63), -(1 << 255), 1, 0),
                                (127, (1 << 63) - 1, (1 << 255) - 1, 2, 1), (5, 6, 7, 0, 0),
                                (5, -6, -7, 3, 0), (1, 2, 3, 2, 2)):
        calls.append((sig, [s(a8), s(m64), s(w256), n, i]))
    calls.append((sig, [128, 0, 0, 1, 0]))
    calls.append((sig, [0, 1 << 63, 0, 1, 0]))
    for x in (0, -3, hi128, lo128):
        calls.append(('keepCell(int128)', [s(x)]))
        calls.append(('loadCell()', []))
    calls.append(('keepCell(int128)', [1 << 130]))
    calls.append(('loadCell()', []))
    for x, wipe in ((5, 0), (-5, 0), (lo128, 0), (lo128, 1), (hi128, 0), (0, 1)):
        calls.append(('negCell(int128,bool)', [s(x), wipe]))
    calls.append(('negCell(int128,bool)', [5, 2]))
    return calls

ROOT_PARAM_CALLS = (_struct_string_member_calls, _struct_array_param_calls, _bytes_array_param_calls,
                    _nested_struct_calls, _struct_memory_array_root_calls, _fixed_bytes_width_calls,
                    _calldata_bytes_wrapped_offset_calls,
                    _struct_bytes_array_param_calls, _struct_param_fields_calls,
                    _bytes_concat_rebind_encode_call_calls, _memory_struct_array_signed_calls)
ROOT_PARAM_SIGNATURES = {sig: gen for gen in ROOT_PARAM_CALLS for sig, _ in gen()}


# Calls of the `NamespacedMappingKeysSequence` and `NamespacedMappingBytesSequence` fixtures, as raw
# calldata words: reads at permuted keys, keys with dirty upper bits (the ABI decoder reverts), and
# `bytes` / `string` calldata of every length class, written over longer and shorter values.
_CALLDATA_TAIL = 0x1122334455667788990011223344556677889900112233445566778899001122
NAMESPACED_MAPPING_CALLS = {
    'order(uint256)': [[0], [5], [1], [16], [11], [3], [18], [2], [7], [12], [27], [42], [4], [9], [14]],
    'mix(uint256)': [[0], [7 * 18], [1], [1 + 18 * 31], [1 + 18 * 32], [1 + 18 * 99], [1 + 18 * 200], [2], [14], [2],
                     [3], [3 + 600], [3 + 1800], [4], [10], [16], [5], [23], [11], [2 ** 256 - 1]],
    'cubeAt(uint256,uint256,uint256)': [[0, 1, 2], [2, 1, 0], [1, 0, 2], [1, 2, 0]],
    'cellAt(address,bytes32,uint8)': [[0, 1, 2], [2, 1, 0], [1, 0, 2], [0, 1, 0x102], [(1 << 160) + 2, 1, 0]],
    'quotaAt(bytes32,int16,bool,address)': [[0, (1 << 256) - 1, 0, 0], [1, 0xffff, 0, 0], [1, 0, 2, 1],
                                            [2, 0, 0, 1 << 160], [1, 0, 0, 1]],
    'listAt(uint256,uint256,uint256)': [[0, 1, 2], [2, 1, 0], [1, 0, 2], [2, 2, 2]],
    'setBlob(uint256,bytes)': [
        [1, 64, 100, _CALLDATA_TAIL, _CALLDATA_TAIL ^ 1, _CALLDATA_TAIL ^ 2, 0xdeadbeef << 224],
        [1, 64, 33, _CALLDATA_TAIL, 0xab << 248], [1, 64, 31, _CALLDATA_TAIL], [1, 64, 32, _CALLDATA_TAIL],
        [1, 64, 5, _CALLDATA_TAIL], [1, 64, 0], [1, 64, 33, 1], [1, 1 << 64, 0]],
    'setNote(bytes32,address,string)': [
        [2, 1, 96, 40, _CALLDATA_TAIL, _CALLDATA_TAIL], [2, 1, 96, 3, 0x616263 << 232],
        [1, 2, 96, 32, _CALLDATA_TAIL], [1, (1 << 160) + 2, 96, 0]],
    'blobAt(uint256)': [[0], [1], [2], [3]],
    'noteAt(bytes32,address)': [[0, 0], [0, 1], [1, 2], [2, 1], [2, 0], [1, 1 << 160]],
    'deepAt(uint256,uint256,uint256)': [[0, 1, 0], [1, 0, 0], [2, 1, 0], [0, 0, 0], [1, 2, 1]],
}


# `T[] calldata` arrays with narrow elements copied to memory (CalldataNarrowArrayCopy*Sequence):
# clean, in-range edge and out-of-range elements. Legacy codegen cleans the copy
# (uint8 256 -> 0, bool 2 -> 1, address / uint64 / bytes4 masked); via-IR reverts.
NARROW_COPY_CALLS = {
    'keepNarrow(uint8[])': [[32, 0], [32, 3, 7, 0, 255], [32, 3, 1, 256, 3], [32, 2, 1, (1 << 256) - 1]],
    'keepWide(uint64[])': [[32, 2, 5, (1 << 64) - 1], [32, 3, 1, 1 << 64, 9], [32, 1, (1 << 64) + 7]],
    'keepAddrs(address[])': [[32, 2, 0x1234, (1 << 160) - 1], [32, 2, 0x1234, (1 << 160) + 0x55]],
    'keepFlags(bool[])': [[32, 3, 1, 0, 1], [32, 3, 1, 2, 0], [32, 1, (1 << 256) - 1]],
    'keepSelectors(bytes4[])': [[32, 2, 0x11223344 << 224, 0xdeadbeef << 224],
                                [32, 2, 0x11223344 << 224, (0xdeadbeef << 224) | 1],
                                [32, 1, (1 << 224) - 1]],
    'weighOnly(uint8[])': [[32, 2, 3, 4], [32, 2, 3, 260]],
    'passFlags(bool[])': [[32, 2, 0, 1], [32, 2, 1, 3]],
}
FIXED_ARRAY_ARGUMENTS = [
    [1, 2, 3, 4, 5, 6],
    [10, 20, 30, 40, 3, 9],
    [(1 << 256) - 1, 0, 0, 0, 2, 0],
    [(1 << 256) - 1, 5, 6, 7, 1, 2],
    [1, 2, 3, 4, 1 << 64, 0],
    [1, 2, 3, 4, 0, (1 << 64) + 1],
    [1, 2, 3, 4, 5],
    [7, 7, 7, 7, (1 << 64) - 1, (1 << 64) - 1],
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--variant', choices=['baseline', 'scoped', 'early-return'], default='baseline')
    parser.add_argument('--dirty-mappings', action='store_true',
        help='seed the MappingDirtySequence layout with noncanonical low bytes and nonzero upper bits')
    parser.add_argument('--argument-bits', type=int, default=256,
        help='unsigned width of the change argument; generates canonical ABI words')
    parser.add_argument('--change-prefix', type=int, nargs='+', default=[],
        help='deterministic initial change arguments before random calls')
    parser.add_argument('--seed', type=int, default=2448)
    parser.add_argument('--transactions', type=int, default=32)
    parser.add_argument('--senders', type=int, default=1, help='number of funded transaction senders (1 to 10)')
    parser.add_argument('--shrink-attempts', type=int, default=1000)
    parser.add_argument('--immutable-sender', action='append', default=[], metavar='NAME=INDEX',
                        help='construct both EVM routes with the funded sender INDEX as the next '
                             'constructor argument, and give the model immutable NAME that value; '
                             'list them in constructor-argument order, which must also be the '
                             "model's immutable declaration order")
    parser.add_argument('--immutable', action='append', default=[], metavar='NAME=SPEC',
                        help='like --immutable-sender, for immutables of any type: SPEC '
                             'sender:INDEX or word:N appends the next constructor argument '
                             '(after any --immutable-sender ones) and gives the model that '
                             'value; deployer, chainid or self only gives the model the deployment '
                             'sender, chain id or contract address, the value an installed '
                             'immutable takes, and '
                             'model:N gives the model N and appends it to the compiled '
                             "constructor's arguments only, for an immutable the source writes "
                             "without a constructor argument (`X++`, a state variable initializer)")
    parser.add_argument('--reverting-constructor-word', action='append', default=[],
                        metavar='INDEX=WORD',
                        help='control, on a separate Anvil node: deploying the source and the '
                             'compiled model with constructor word INDEX replaced by WORD '
                             '(SENDER<i>|N ors N into sender i), a word that is not a valid ABI '
                             'encoding of that argument, must revert on both routes with the same '
                             'revert data, as solc validates constructor arguments')
    parser.add_argument('--model-driver', type=Path,
        default=Path('Contracts/SolidityImportSmoke/SequenceModel.lean'))
    parser.add_argument('--solc-version', choices=('0.8.34', '0.8.10'), default='0.8.34')
    parser.add_argument('--evm-version', choices=('london', 'cancun', 'osaka'), default=None)
    parser.add_argument('--no-via-ir', action='store_true')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--source-fixture', type=Path,
        default=Path(__file__).parent / 'fixtures/Sequence.sol')
    args = parser.parse_args()
    if args.argument_bits not in range(8, 257, 8):
        parser.error('argument width must be a byte-aligned unsigned width from 8 to 256')
    if args.dirty_mappings and args.argument_bits != 256:
        parser.error('dirty mapping fixture requires uint256 arguments')
    if not 1 <= args.senders <= 10:
        parser.error('sender count must be between one and ten')
    if args.transactions < 3 or args.shrink_attempts < 2:
        parser.error('at least three transactions and two shrink attempts required')
    if args.dirty_mappings and args.transactions < 5:
        parser.error('dirty mapping coverage requires at least five transactions')
    if any(value < 0 or value >= (1 << args.argument_bits) for value in args.change_prefix):
        parser.error('change prefix values must fit the argument width')
    if len(args.change_prefix) > args.transactions - 3:
        parser.error('change prefix exceeds the transaction budget')
    if args.dirty_mappings and args.change_prefix:
        parser.error('change prefix cannot replace the dirty mapping witness prefix')
    if args.output is None:
        output = Path(tempfile.mkdtemp(prefix='stateful-abc-', dir='.lake')).resolve()
    else:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=False)
    fixture = args.source_fixture.resolve()
    source_text = stateful_scalar_source(fixture.read_text(), args.variant)
    solc_bin = SOLC if args.solc_version == '0.8.34' else SOLC.with_name('solc-0.8.10')
    evm_version = args.evm_version or ('osaka' if args.solc_version == '0.8.34' else 'london')
    optimizer_runs = 466 if args.solc_version == '0.8.34' else 1
    source_settings = {'evmVersion': evm_version,
        'optimizer': {'enabled': True, 'runs': optimizer_runs},
        'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}
    if args.solc_version == '0.8.34' and not args.no_via_ir:
        source_settings['viaIR'] = True
    request = {'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source_text}},
        'settings': source_settings}
    source = solc_compile(request, fixture.parent, output / 'source', solc=solc_bin)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    names = [f'change(uint{args.argument_bits})', 'fail()', 'read()']
    for extra_name in (
        'inspectBytes(bytes,uint256)',
        'redeemRewards(bytes)',
        'getRewardTokens()',
        'echoMsgData()',
        'applyRounding(uint8,uint256)',
        'inspectStatic((uint128,uint64,bool),uint256)',
        'applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)',
        'inspectArraysAndStrings(uint256[],address[],string,uint256)',
        'inspectNarrowArray(uint64[],uint256)',
        'inspectBytesMemory(bytes,bytes,string,uint256)',
        'concatStrings(string,string,uint256)',
        'buildPayload(bytes,bytes,uint256)',
        'syncStorage(string,bytes,uint256)',
        'getName()',
        'getPayload()',
        'hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)',
        'checkInterface(bytes4,uint256)',
        'lockSelector(bytes4)',
        'label(uint64,string)',
        'royaltyAndHolderCheck(uint256,uint256)',
        'dequeAndBitmapStep(string,uint256)',
        'slotAndShortStringStep(string,uint32,uint32,uint256)',
        'vaultLabel()',
        'trancheHistorySnapshot(uint256)',
        'lookupWindow(uint48,uint256)',
        'quoteLevelRoundtrip(uint256,uint256)',
        'DOMAIN_SEPARATOR()',
        ENVELOPE_MEM_SIG,
        ENVELOPE_CD_SIG,
        'decodeMixedPayload(bytes,uint256)',
        VERIFY_ENVELOPE_CD_SIG,
        'checkpoints(address,uint32)',
        'latestTotalCheckpoint()',
        'pendingDefaultAdminView()',
        'voteWindow(uint256,uint256)',
        'VAULT_NAME()',
        'asset()',
        'currentEpoch()',
        'history(uint256)',
        'tiers(uint256)',
        'positions(address)',
        'probeBuiltins(uint256,uint256)',
        'DOMAIN_TYPEHASH()',
        'AUTHORIZATION_TYPEHASH()',
        'domainSeparator()',
        'hashAuthorization((address,address,bool,uint256,uint256))',
        'hashTypedData((address,address,bool,uint256,uint256))',
        'isAuthorized(address,address)',
        'nonces(address)',
        'latestAuthorization()',
        'lastAuthorizationOf(address)',
        'authorizationHistory(uint256)',
        'verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))',
        'batchCheckAndSum(address[],uint256[])',
        'feeRecipient()',
        'lastReserveId()',
        'summaryCard()',
        'bucketView(bytes32)',
        'reserves(bytes32)',
        'holdings(bytes32,address)',
        'entries(bytes32,address)',
        'slotOf(bytes32,address,uint256)',
        'interpolatedRate(bytes32,uint256)',
        'previewEntry(bytes32,address,uint256)',
        'computeId((address,address,address,address,uint256))',
        'expectedReserveBalances((address,address,address,address,uint256),uint256)',
        'expectedTotalSupplyAssets((address,address,address,address,uint256),uint256)',
        'expectedSupplyAssets((address,address,address,address,uint256),address,uint256)',
        'expectedBorrowAssets((address,address,address,address,uint256),address,uint256)',
        'supportsInterface(bytes4)',
        'hashOperation(address,uint256,bytes,bytes32,bytes32)',
        'getTimestamp(bytes32)',
        'getOperationState(bytes32)',
        'isOperation(bytes32)',
        'isOperationPending(bytes32)',
        'isOperationReady(bytes32)',
        'isOperationDone(bytes32)',
        'getMinDelay()',
        'tokenURI(uint256)',
        'publicTokenURIs(uint256)',
        'scopedPayloads(address,uint256)',
        'formatDecimal(uint256)',
        'formatHex(uint256)',
        'formatAddress(address)',
        'readFallbackTag()',
        'readFallbackTagLength()',
        'formatHexFixed(uint256,uint256)',
        'formatAddressHex(address)',
        'formatSignedDecimal(int256)',
        'checkStringEqual(string,string)',
        'upperBound(uint256)',
        'bitmapBit(uint256)',
        'recoverFromBytes(bytes32,bytes)',
        'recoverFromCompact(bytes32,bytes32,bytes32)',
        'verifyMerkle(bytes32[],bytes32,bytes32)',
        'rawSlotLabel()',
        'rawSlotPayload()',
        'checkpointUpperRecent(uint32)',
        'computeCreate2(bytes32,bytes32,address)',
        'predictClone(address,bytes32,address)',
        'currentMsgDataHash(uint256)',
        'executeGovernanceAction(uint256)',
        'queueLength()',
        'checkProposerDescription(address,string)',
        'decodeSelectorAndTarget(bytes)',
        'setRoleGrantDelay(uint64,uint32,uint32)',
        'computeMulDivPair(uint256,uint256,uint256)',
        'inspectUnsafeMemoryAndTail(address[],uint256[],uint256)',
        'getTargetFunctionRole(address,bytes4)',
        'setSingleTargetFunctionRole(address,bytes4,uint64)',
        'setTargetFunctionRole(address,bytes4[],uint64)',
        'decodeSelectorsAndRole(bytes)',
        'canCall(address,address,bytes4)',
        'checkCallPermission(address,address,bytes)',
        'configureMemberAndTarget(address,address,uint64,uint32,uint32,bool)',
        'parseHexByte(bytes1,bytes)',
        'scalarWords()',
        'scaledEnd()',
        'isCurrentChain()',
        'deployer()',
        'literalWords()',
        'namedReturnCopy(bytes)',
        'namedReturnEarly(bytes,uint256)',
        'sliceArgumentDigest(bytes,uint256,uint256)',
        'bytesStructDigest(bytes)',
        'parameterReassign(bytes)',
        'localReassign(bytes,uint256)',
        'namedResultAlias(bytes,uint256)',
        'structMembers(bytes,uint256)',
        'echo(bytes)',
        'echoCalldata(bytes,uint256)',
        'check(bytes,bytes,bytes)',
        'first(bytes)',
        'digestSlice(bytes)',
        'conditionalSlice(bytes,bytes,uint256)',
        'rotateFixed(uint256[4],uint64[2])',
        *ROOT_PARAM_SIGNATURES,
        'snapshot()',
        'firstMembers()',
        'forwardBytes(uint256)',
        'run(uint256)',
        'runShadow(uint256)',
        'runBranch(uint256)',
        'markBit(uint256)',
        'execAsmGuard(uint256)',
        'execSubstituted(uint256)',
        'execBranch(uint256)',
        'writePartMemory(address,(uint128,bool,int24,uint64,uint256))',
        'writePartCalldata(address,(uint128,bool,int24,uint64,uint256))',
        'readPart(address)',
        'readNamedPart(address)',
        'labelled()',
        'echoNarrow(uint8[])',
        *NARROW_COPY_CALLS,
        'isGuard()',
        'payeeCredit()',
        'notDelegated()',
        'approve(address,uint256)',
        'spend(address,uint256)',
        'allowance(address,address)',
        'membersOf(uint256)',
        'votersOf(uint256,bytes32)',
        'marksOf(address)',
        'nodeCount(uint256)',
        *NAMESPACED_MAPPING_CALLS,
        'scanLarge(uint256,uint256,uint32)',
        'countUntilBreak(uint256,uint256)',
        'packAndSlice(bytes,bytes,uint256)',
        'inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)',
        'inspectMemory((uint8,uint8,uint8,bytes,bool),bytes)',
        'decodeCalldata(bytes)',
        'tinySigned(uint8)',
        'mediumSigned(uint24)',
        'halfSigned(int16)',
        'wideSigned(uint256)',
        'fullSigned(uint256)',
        'nestedSigned(uint8,int16)',
    ):
        if extra_name in source['methodIdentifiers']:
            names.append(extra_name)
    write_json(output / 'selectors.json', [int(source['methodIdentifiers'][name], 16) for name in names])
    driver = args.model_driver.resolve()
    extra_inputs = [fixture]
    imported_dep = fixture.parent / 'Solc0810Imported.sol'
    if imported_dep.exists():
        extra_inputs.append(imported_dep)
    identity = ImplementationIdentity(driver, extra_inputs=extra_inputs)
    write_json(output / 'implementation.json', identity.manifest)
    command(['lake', 'env', 'lean', '--run', driver, 'compile', output / 'selectors.json', output / 'model.yul'],
            timeout=900, log=output / 'compile-model.log')
    identity.verify()
    compiled = solc_compile({'language': 'Yul', 'sources': {'Model.yul': {'content': (output / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': optimizer_runs},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}}, fixture.parent, output / 'compiled', solc=solc_bin)
    objects = list(compiled['contracts']['Model.yul'].values())
    if len(objects) != 1:
        raise HarnessError('expected exactly one Verity-compiled object')
    source_code = '0x' + source['bytecode']['object']
    compiled_code = '0x' + objects[0]['evm']['bytecode']['object']
    with Anvil(output / 'deployment-discovery') as node:
        senders = node.rpc('eth_accounts')[:args.senders]
        if len(senders) != args.senders:
            raise HarnessError('Anvil did not provide the requested funded senders')
        sender = senders[0]
        # Immutables become constructor arguments of the source contract and of the model's
        # synthesized constructor, in the same order; the model receives them by name.
        immutables = []
        for spec in args.immutable_sender:
            name, _, index = spec.partition('=')
            if not name or not index.isdigit() or int(index) >= len(senders):
                raise HarnessError(f'invalid --immutable-sender {spec!r}')
            immutables.append((name, int(senders[int(index)], 16)))
        constructor_words = ''.join(format(value, '064x') for _, value in immutables)
        model_only_words = []
        self_immutables = []
        for spec in args.immutable:
            name, _, value = spec.partition('=')
            kind, _, operand = value.partition(':')
            if kind == 'sender' and operand.isdigit() and int(operand) < len(senders):
                word = int(senders[int(operand)], 16)
            elif kind == 'word' and operand.isdigit() and int(operand) < 2 ** 256:
                word = int(operand)
            elif value == 'deployer' and name:
                immutables.append((name, int(sender, 16)))
                continue
            elif value == 'chainid' and name:
                immutables.append((name, int(node.rpc('eth_chainId'), 16)))
                continue
            elif value == 'self' and name:
                self_immutables.append(name)
                continue
            elif kind == 'model' and name and operand.isdigit() and int(operand) < 2 ** 256:
                immutables.append((name, int(operand)))
                model_only_words.append(format(int(operand), '064x'))
                continue
            else:
                raise HarnessError(f'invalid --immutable {spec!r}')
            if not name:
                raise HarnessError(f'invalid --immutable {spec!r}')
            immutables.append((name, word))
            constructor_words += format(word, '064x')
        # Bytecode without constructor arguments, for the reverting-constructor-word control.
        source_base, compiled_base = source_code, compiled_code
        source_code += constructor_words
        clean_words = [constructor_words[i:i + 64] for i in range(0, len(constructor_words), 64)]
        reverting = []
        for spec in args.reverting_constructor_word:
            index, _, word = spec.partition('=')
            base, _, extra = word.partition('|')
            if base.startswith('SENDER') and base[6:].isdigit() and int(base[6:]) < len(senders):
                dirty = int(senders[int(base[6:])], 16) | int(extra or '0')
            elif base.isdigit() and not extra:
                dirty = int(base)
            else:
                raise HarnessError(f'invalid --reverting-constructor-word {spec!r}')
            if not index.isdigit() or int(index) >= len(clean_words) or dirty >= 2 ** 256:
                raise HarnessError(f'invalid --reverting-constructor-word {spec!r}')
            if format(dirty, '064x') == clean_words[int(index)]:
                raise HarnessError(f'--reverting-constructor-word {spec!r} is the clean word')
            reverting.append((int(index), format(dirty, '064x')))
        # The synthesized constructor takes every argument immutable, so the model-only ones
        # follow the source constructor's arguments (list them in declaration order after those).
        compiled_code += ''.join(clean_words + model_only_words)
        if reverting:
            # Each dirty word alone, on its own node so the discovery node's nonces do not move.
            with Anvil(output / 'reverting-constructor-words') as control:
                for index, dirty in reverting:
                    words = clean_words[:index] + [dirty] + clean_words[index + 1:]
                    outcomes = []
                    for route, data in (('source', source_base + ''.join(words)),
                                        ('compiled', compiled_base + ''.join(words + model_only_words))):
                        record = control.transact({'from': sender, 'data': data, 'gas': hex(10000000)})
                        if (record['receipt'].get('status') != '0x0' or
                                record['call'].get('error') != 'execution reverted'):
                            raise HarnessError(f'{route} deployment with constructor word {index} = '
                                               f'0x{dirty} did not revert')
                        outcomes.append(record['call'].get('output', '0x'))
                    if outcomes[0] != outcomes[1]:
                        raise HarnessError(f'constructor word {index} = 0x{dirty}: source and compiled '
                                           f'revert data differ ({outcomes[0]} vs {outcomes[1]})')
            print(f'{len(reverting)} dirty constructor words revert on the source and compiled routes',
                  flush=True)
        deployed = node.transact({'from': sender, 'data': source_code, 'gas': hex(10000000)})
        if deployed['receipt']['status'] != '0x1':
            raise HarnessError('source fixture deployment failed')
        account = deployed['receipt']['contractAddress']
        immutables.extend((name, int(account, 16)) for name in self_immutables)
        initial_storage = []
        if args.dirty_mappings:
            def mapping_slot(base, key):
                return int(node.rpc('web3_sha3', '0x' + format(key, '064x') + format(base, '064x')), 16)
            dirty = (0xabcdef << 232) | (0x123456 << 128) | 0x102
            slots = {mapping_slot(3, 7)}
            for owner in senders:
                key = int(owner, 16)
                slots.update((mapping_slot(0, key),
                    mapping_slot(mapping_slot(1, key), int(account, 16)),
                    mapping_slot(mapping_slot(2, key), 7)))
            initial_storage = [[account, '0x' + format(slot, '064x'),
                                '0x' + format(dirty, '064x')] for slot in sorted(slots)]
    write_json(output / 'initial-storage.json', initial_storage)
    rng = random.Random(args.seed)
    calls = [(names[0], [7]), ('fail()', []), ('read()', [])]
    calls.extend((names[0], [value]) for value in args.change_prefix)
    if 'markBit(uint256)' in source['methodIdentifiers']:
        # Exercise the renamed `TickBitmap.flipTick` library body from a
        # non-forwarded scalar root: misaligned tick (succeeds vs old empty
        # revert), aligned tick twice (OR bit `tick & 0xff` vs old XOR of
        # `tick / spacing`), and `spacing == 0` (`require(tickSpacing > 0)`).
        mark_bit_prefix = [
            ('markBit(uint256)', [3307]),
            ('markBit(uint256)', [3310]),
            ('markBit(uint256)', [3310]),
            ('markBit(uint256)', [310]),
        ]
        calls.extend(mark_bit_prefix[:max(0, args.transactions - len(calls))])
    if 'readNamedPart(address)' in source['methodIdentifiers']:
        key = int(senders[0], 16)
        for writer, enabled in [('writePartMemory', 1), ('writePartCalldata', 0)]:
            sig = writer + '(address,(uint128,bool,int24,uint64,uint256))'
            words = [key, (1 << 127) + enabled, enabled, (1 << 256) - 3, (1 << 63) + 7, 19]
            part_calls = [(sig, words), ('readPart(address)', [key]),
                          (sig, [key, 0, 2, 0, 0, 0]), ('readNamedPart(address)', [key])]
            calls.extend(part_calls[:max(0, args.transactions - len(calls))])
    if 'spend(address,uint256)' in source['methodIdentifiers']:
        # A two-key mapping member of a namespaced struct: approvals to every sender, reads
        # across owners, then spends that succeed, exhaust and exceed the allowance.
        owners = [int(s, 16) for s in senders]
        two_key_prefix = ([('approve(address,uint256)', [o, 10 + i]) for i, o in enumerate(owners)] +
                          [('allowance(address,address)', [owners[0], o]) for o in owners] +
                          [('spend(address,uint256)', [o, 3]) for o in owners] +
                          [('spend(address,uint256)', [o, 50]) for o in owners] + [('read()', [])])
        calls.extend(two_key_prefix[:max(0, args.transactions - len(calls))])
    if 'votersOf(uint256,bytes32)' in source['methodIdentifiers']:
        # Whole-array returns of array-valued mapping members of a namespaced struct, for every
        # key the `change` prefix writes, then the summary read.
        ids = [1, 2, 1 << 255]
        array_prefix = ([('membersOf(uint256)', [i]) for i in ids + [3]] +
                        [('votersOf(uint256,bytes32)', [i, d]) for i in ids for d in (0, 1, 2)] +
                        [('marksOf(address)', [0x1000 + k]) for k in range(4)] +
                        [('nodeCount(uint256)', [i]) for i in ids] + [('read()', [])])
        calls.extend(array_prefix[:max(0, args.transactions - len(calls))])
    for signature, choices in NAMESPACED_MAPPING_CALLS.items():
        if signature in source['methodIdentifiers']:
            calls.extend([(signature, list(words)) for words in choices][:max(0, args.transactions - len(calls))])
    if 'notDelegated()' in source['methodIdentifiers']:
        # Reads of address immutables: the constructor-argument ones and the address(this) one.
        immutable_prefix = [('isGuard()', []), ('notDelegated()', []), ('payeeCredit()', []),
                            ('read()', [])]
        calls.extend(immutable_prefix[:max(0, args.transactions - len(calls))])
    if 'tinySigned(uint8)' in source['methodIdentifiers']:
        getter_prefix = [('change(uint256)', [(0xff << 16) | (0x800105 << 24) | (1 << 51)]),
                         ('tinySigned(uint8)', [1]), ('mediumSigned(uint24)', [5]),
                         ('nestedSigned(uint8,int16)', [1, (1 << 256) - 2])]
        calls.extend(getter_prefix[:max(0, args.transactions - len(calls))])
    if 'scalarWords()' in source['methodIdentifiers']:
        # Reads of scalar immutables: constructor arguments, installed initializers, a literal
        # initializer and an unwritten one, through a tuple, arithmetic and public getters.
        scalar_prefix = [('scalarWords()', []), ('scaledEnd()', []), ('isCurrentChain()', []),
                         ('asset()', []), ('deployer()', []), ('literalWords()', []),
                         ('read()', [])]
        calls.extend(scalar_prefix[:max(0, args.transactions - len(calls))])
    if 'inspectBytes(bytes,uint256)' in source['methodIdentifiers']:
        bytes_prefix = [
            ('getRewardTokens()', []),
            ('redeemRewards(bytes)', [32, 0]),
            ('redeemRewards(bytes)', [32, 5, 0x1122334455 << 216]),
            ('redeemRewards(bytes)', [32, 33, 1]),
            ('redeemRewards(bytes)', [64, 0]),
            ('inspectBytes(bytes,uint256)', [64, 7, 0]),
            ('inspectBytes(bytes,uint256)', [64, 9, 5, 0xdeadbeef01 << 216]),
            ('inspectBytes(bytes,uint256)', [64, 11, 32, (1 << 256) - 1]),
            ('inspectBytes(bytes,uint256)', [64, 13, 33, 1]),
            ('inspectBytes(bytes,uint256)', [64, 15, 1 << 64, 0]),
            ('inspectBytes(bytes,uint256)', [1 << 64, 17, 0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(bytes_prefix[:remaining_budget])
    if 'applyRounding(uint8,uint256)' in source['methodIdentifiers']:
        enum_prefix = [
            ('echoMsgData()', []),
            ('applyRounding(uint8,uint256)', [0, 10]),
            ('applyRounding(uint8,uint256)', [1, 20]),
            ('applyRounding(uint8,uint256)', [2, 30]),
            ('applyRounding(uint8,uint256)', [3, 40]),
            ('applyRounding(uint8,uint256)', [255, 50]),
            ('applyRounding(uint8,uint256)', [256, 60]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(enum_prefix[:remaining_budget])
    if 'applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)' in source['methodIdentifiers']:
        bundle_prefix = [
            ('inspectStatic((uint128,uint64,bool),uint256)', [3, 5, 1, 10]),
            ('inspectStatic((uint128,uint64,bool),uint256)', [3, 5, 0, 10]),
            ('inspectStatic((uint128,uint64,bool),uint256)', [1 << 128, 5, 1, 10]),
            ('inspectStatic((uint128,uint64,bool),uint256)', [3, 5, 2, 10]),
            ('applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)', [64, 0, 10, 96, 128, 0, 0]),
            ('applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)', [64, 0, 10, 96, 224, 1, 7, 3, 1, 1, 11]),
            ('applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)', [64, 1, 10, 96, 320, 2, 7, 3, 1, 13, 5, 1, 2, 11, 17]),
            ('applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)', [64, 0, 10, 96, 224, 1, 7, 1 << 64, 1, 1, 11]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(bundle_prefix[:remaining_budget])
    if 'inspectArraysAndStrings(uint256[],address[],string,uint256)' in source['methodIdentifiers']:
        array_str_prefix = [
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 160, 192, 7, 0, 0, 0]),
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 192, 256, 11, 1, 100, 1, 0x1234, 5, 0x68656c6c6f << 216]),
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 224, 320, 19, 2, 100, 200, 2, 0x1111, 0x2222, 32, 0x41424344 << 224]),
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 192, 288, 23, 1, 100, 2, 0x1111, 0x2222, 0]),
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 192, 256, 29, 1, 100, 1, 1 << 160, 0]),
            ('inspectArraysAndStrings(uint256[],address[],string,uint256)', [128, 192, 256, 31, 1, 100, 1, 0x1234, 33, 1]),
            ('inspectNarrowArray(uint64[],uint256)', [64, 3, 0]),
            ('inspectNarrowArray(uint64[],uint256)', [64, 5, 2, 10, 25]),
            ('inspectNarrowArray(uint64[],uint256)', [64, 7, 1, (1 << 64) - 1]),
            ('inspectNarrowArray(uint64[],uint256)', [64, 9, 1, 1 << 64]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(array_str_prefix[:remaining_budget])
    if 'forwardBytes(uint256)' in source['methodIdentifiers']:
        # Empty tail, 33-byte padded tail, revert after a write; observe storage.
        prefix = [('forwardBytes(uint256)', [x]) for x in (0, 1, 2, 3)] + [('snapshot()', [])]
        calls.extend(prefix[:max(0, args.transactions - len(calls))])
    if 'run(uint256)' in source['methodIdentifiers']:
        # #2803 named root: empty tail (0), 32-byte tail, require revert (3) and
        # Panic(0x11) after the `total` write (2^256 - 2 is even, so runBranch
        # forwards it; 2^256 - 1 takes its fallthrough); then observe storage.
        prefix = [(f'{name}(uint256)', [x]) for name in ('run', 'runShadow', 'runBranch')
                  for x in (0, 5, 3, 4, (1 << 256) - 2, (1 << 256) - 1)] + [('snapshot()', [])]
        calls.extend(prefix[:max(0, args.transactions - len(calls))])
    if 'echoNarrow(uint8[])' in source['methodIdentifiers']:
        # Empty, in-range and out-of-range `uint8` elements (the last two revert).
        echo_prefix = [
            ('echoNarrow(uint8[])', [32, 0]),
            ('echoNarrow(uint8[])', [32, 3, 7, 0, 255]),
            ('echoNarrow(uint8[])', [32, 1, 256]),
            ('echoNarrow(uint8[])', [32, 2, 1, (1 << 256) - 1]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(echo_prefix[:remaining_budget])
    if 'keepNarrow(uint8[])' in source['methodIdentifiers']:
        narrow_copy_prefix = [(sig, words) for sig, cases in NARROW_COPY_CALLS.items() for words in cases]
        narrow_copy_prefix.append(('read()', []))
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(narrow_copy_prefix[:remaining_budget])
    if 'inspectBytesMemory(bytes,bytes,string,uint256)' in source['methodIdentifiers']:
        bytes_mem_prefix = [
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [128, 160, 192, 7, 0, 0, 0]),
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [128, 192, 256, 11, 4, 0x11223344 << 224, 5, 0xdeadbeef01 << 216, 3, 0x616263 << 232]),
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [128, 192, 288, 19, 32, (1 << 256) - 1, 33, 0x123456789abcdef0, 0xff << 248, 5, 0x68656c6c6f << 216]),
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [128, 160, 192, 23, 65, 0, 0]),
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [96, 160, 192, 29, 0, 0, 0]),
            ('inspectBytesMemory(bytes,bytes,string,uint256)', [128, 160, 192, 31, 0, 1 << 64, 0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(bytes_mem_prefix[:remaining_budget])
    if 'concatStrings(string,string,uint256)' in source['methodIdentifiers']:
        dyn_ret_prefix = [
            ('concatStrings(string,string,uint256)', [96, 128, 0, 0, 0]),
            ('concatStrings(string,string,uint256)', [96, 160, 4, 5, 0x68656c6c6f << 216, 5, 0x776f726c64 << 216]),
            ('concatStrings(string,string,uint256)', [96, 160, 1, 5, 0x616c706861 << 216, 4, 0x62657461 << 224]),
            ('concatStrings(string,string,uint256)', [96, 160, 2, 6, 0x70617265746f << 208, 3, 0x63646f << 232]),
            ('concatStrings(string,string,uint256)', [96, 160, 3, 4, 0x69646c65 << 224, 0]),
            ('concatStrings(string,string,uint256)', [96, 160, 7, 4, 0x69646c65 << 224, 7, 0x7472616e636865 << 200]),
            ('concatStrings(string,string,uint256)', [96, 160, 8, 32, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 3, 0x363738 << 232]),
            ('concatStrings(string,string,uint256)', [64, 128, 0, 0, 0]),
            ('buildPayload(bytes,bytes,uint256)', [96, 160, 0, 4, 0x11223344 << 224, 2, 0xaabb << 240]),
            ('buildPayload(bytes,bytes,uint256)', [96, 128, 1, 0, 0]),
            ('buildPayload(bytes,bytes,uint256)', [96, 128, 2, 0, 0]),
            ('buildPayload(bytes,bytes,uint256)', [96, 160, 3, 5, 0xdeadbeef01 << 216, 3, 0x010203 << 232]),
            ('buildPayload(bytes,bytes,uint256)', [96, 128, 4, 0, 0]),
            ('buildPayload(bytes,bytes,uint256)', [96, 128, 9, 0, 6, 0xfeedfacecafe << 208]),
            ('buildPayload(bytes,bytes,uint256)', [96, 128, 5, 0, 1 << 64]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(dyn_ret_prefix[:remaining_budget])
    if 'syncStorage(string,bytes,uint256)' in source['methodIdentifiers']:
        storage_bytes_prefix = [
            ('getName()', []),
            ('getPayload()', []),
            ('syncStorage(string,bytes,uint256)', [96, 160, 0, 5, 0x616c706861 << 216, 4, 0x11223344 << 224]),
            ('getName()', []),
            ('getPayload()', []),
            ('syncStorage(string,bytes,uint256)', [96, 192, 1, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232, 33, 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20, 0xff << 248]),
            ('getName()', []),
            ('getPayload()', []),
            ('syncStorage(string,bytes,uint256)', [96, 160, 2, 4, 0x62657461 << 224, 3, 0xaabbcc << 232]),
            ('getName()', []),
            ('getPayload()', []),
            ('syncStorage(string,bytes,uint256)', [96, 128, 3, 0, 0]),
            ('getName()', []),
            ('syncStorage(string,bytes,uint256)', [96, 160, 4, 6, 0x70617265746f << 208, 0]),
            ('getPayload()', []),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(storage_bytes_prefix[:remaining_budget])
    if 'hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)' in source['methodIdentifiers']:
        item_bundle_prefix = [
            ('hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)', [64, 100, 10, 64, 0]),
            ('hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)', [64, 100, 10, 64, 1, 7, 3, 1]),
            ('hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)', [64, 250, 15, 64, 2, 7, 3, 1, 13, 5, 0]),
            ('hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)', [64, 100, 10, 64, 1, 7, 1 << 64, 1]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(item_bundle_prefix[:remaining_budget])
    if 'checkInterface(bytes4,uint256)' in source['methodIdentifiers']:
        check_iface_prefix = [
            ('checkInterface(bytes4,uint256)', [0x01ffc9a7 << 224, 7]),
            ('checkInterface(bytes4,uint256)', [0x7965db0b << 224, 11]),
            ('checkInterface(bytes4,uint256)', [0x12345678 << 224, 19]),
            ('checkInterface(bytes4,uint256)', [(0x01ffc9a7 << 224) | 1, 23]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(check_iface_prefix[:remaining_budget])
    if 'lockSelector(bytes4)' in source['methodIdentifiers']:
        # Root `bytes4` custom-error argument: zero (no revert), set bytes, and a dirty low byte
        # (ABI validation reverts before the body).
        lock_selector_prefix = [
            ('lockSelector(bytes4)', [0]),
            ('lockSelector(bytes4)', [0xdeadbeef << 224]),
            ('lockSelector(bytes4)', [0xffffffff << 224]),
            ('lockSelector(bytes4)', [(0x12345678 << 224) | 1]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(lock_selector_prefix[:remaining_budget])
    if 'label(uint64,string)' in source['methodIdentifiers']:
        # Calldata `string` event data: empty, short, exactly one word, longer than a
        # word, a dirty uint64 id and an out-of-range offset (both fail ABI validation).
        label_prefix = [
            ('label(uint64,string)', [3, 64, 0]),
            ('label(uint64,string)', [5, 64, 2, 0x6869 << 240]),
            ('label(uint64,string)', [7, 64, 32, (1 << 256) - 1]),
            ('label(uint64,string)', [9, 64, 33, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x36 << 248]),
            ('label(uint64,string)', [1 << 64, 64, 2, 0x6869 << 240]),
            ('label(uint64,string)', [11, 1 << 64, 0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(label_prefix[:remaining_budget])
    if 'royaltyAndHolderCheck(uint256,uint256)' in source['methodIdentifiers']:
        royalty_prefix = [
            ('royaltyAndHolderCheck(uint256,uint256)', [0, 10000]),
            ('royaltyAndHolderCheck(uint256,uint256)', [1, 25000]),
            ('royaltyAndHolderCheck(uint256,uint256)', [2, 50000]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(royalty_prefix[:remaining_budget])
    if 'dequeAndBitmapStep(string,uint256)' in source['methodIdentifiers']:
        deque_prefix = [
            ('dequeAndBitmapStep(string,uint256)', [64, 5, 5, 0x616c706861 << 216]),
            ('dequeAndBitmapStep(string,uint256)', [64, 14, 0]),
            ('dequeAndBitmapStep(string,uint256)', [64, 9, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232]),
            ('dequeAndBitmapStep(string,uint256)', [64, 3, 4, 0x62657461 << 224]),
            ('dequeAndBitmapStep(string,uint256)', [96, 1, 0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(deque_prefix[:remaining_budget])
    if 'slotAndShortStringStep(string,uint32,uint32,uint256)' in source['methodIdentifiers']:
        slot_short_prefix = [
            ('vaultLabel()', []),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 12, 3, 0, 5, 0x616c706861 << 216]),
            ('vaultLabel()', []),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 6, 4, 1, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232]),
            ('vaultLabel()', []),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 18, 2, 0, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232]),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 8, 2, 99, 0]),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 1 << 32, 2, 0, 0]),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [96, 8, 2, 0, 0]),
            ('slotAndShortStringStep(string,uint32,uint32,uint256)', [128, 9, 1, 2, 4, 0x62657461 << 224]),
            ('vaultLabel()', []),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(slot_short_prefix[:remaining_budget])
    if 'trancheHistorySnapshot(uint256)' in source['methodIdentifiers']:
        tranche_hist_prefix = [
            ('trancheHistorySnapshot(uint256)', [0]),
            ('trancheHistorySnapshot(uint256)', [1]),
            ('trancheHistorySnapshot(uint256)', [2]),
            ('trancheHistorySnapshot(uint256)', [97]),
            ('trancheHistorySnapshot(uint256)', [98]),
            ('trancheHistorySnapshot(uint256)', [99]),
            ('trancheHistorySnapshot(uint256)', [3]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(tranche_hist_prefix[:remaining_budget])
    if 'lookupWindow(uint48,uint256)' in source['methodIdentifiers']:
        lookup_window_prefix = [
            ('lookupWindow(uint48,uint256)', [1, 0]),
            ('lookupWindow(uint48,uint256)', [3, 0]),
            ('lookupWindow(uint48,uint256)', [6, 1]),
            ('lookupWindow(uint48,uint256)', [4, 97]),
            ('lookupWindow(uint48,uint256)', [5, 98]),
            ('lookupWindow(uint48,uint256)', [5, 99]),
            ('lookupWindow(uint48,uint256)', [1 << 48, 0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(lookup_window_prefix[:remaining_budget])
    if 'quoteLevelRoundtrip(uint256,uint256)' in source['methodIdentifiers']:
        quote_level_prefix = [
            ('quoteLevelRoundtrip(uint256,uint256)', [0, 8]),
            ('quoteLevelRoundtrip(uint256,uint256)', [3368, 8]),
            ('quoteLevelRoundtrip(uint256,uint256)', [3376, 8]),
            ('quoteLevelRoundtrip(uint256,uint256)', [6744, 8]),
            ('quoteLevelRoundtrip(uint256,uint256)', [1200, 24]),
            ('quoteLevelRoundtrip(uint256,uint256)', [4800, 0]),
            ('quoteLevelRoundtrip(uint256,uint256)', [6745, 8]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(quote_level_prefix[:remaining_budget])
    if ENVELOPE_MEM_SIG in source['methodIdentifiers']:
        envelope_prefix = [
            ('DOMAIN_SEPARATOR()', []),
            (ENVELOPE_MEM_SIG, _encode_envelope_call([500])),
            (ENVELOPE_MEM_SIG, _encode_envelope_call(
                [750],
                items=((0xA1, 8500, 1500, 0xB1),),
                payload_len=5,
                payload_words=(0x1122334455 << 216,),
            )),
            (ENVELOPE_MEM_SIG, _encode_envelope_call(
                [900],
                flag=0,
                limited=1,
                items=((0xA1, 8000, 1200, 0xB1), (0xA2, 9000, 1800, 0xB2)),
                payload_len=35,
                payload_words=(0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232),
            )),
            (ENVELOPE_MEM_SIG, _encode_envelope_call([500], max_units=1 << 128)),
            (ENVELOPE_MEM_SIG, _encode_envelope_call([500], flag=2)),
            (ENVELOPE_CD_SIG, _encode_envelope_call([600, 0x9999])),
            (ENVELOPE_CD_SIG, _encode_envelope_call(
                [850, 0xAAAA],
                flag=0,
                limited=1,
                items=((0xA1, 8200, 1400, 0xB1), (0xA2, 8800, 1600, 0xB2)),
                payload_len=4,
                payload_words=(0xDEADBEEF << 224,),
            )),
            (ENVELOPE_CD_SIG, _encode_envelope_call([600, 0x9999], items=((0xA1, 8200, 1400, 1 << 160),))),
            (ENVELOPE_CD_SIG, _encode_envelope_call([600, 0x9999], payload_len=65)),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(envelope_prefix[:remaining_budget])
    if 'decodeMixedPayload(bytes,uint256)' in source['methodIdentifiers']:
        verifier_prefix = [
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(
                900,
                min_rate=950,
                allowed_caller=0x3005,
                active=0,
                tag=0x11223344 << 224,
                weights=(5, 15, 25),
                extra_len=35,
                extra_words=(0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232),
                label_len=6,
                label_words=(0x70617265746f << 208,),
            )),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1500, min_rate=1200)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000, active=2)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000, allowed_caller=1 << 160)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000, tag=(0xAABBCCDD << 224) | 1)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000, raw_len=64)),
            ('decodeMixedPayload(bytes,uint256)', _encode_mixed_payload_call(1000, extra_len=65)),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0, 600, min_rate=500, allowed_caller=0, leaf_index=0, proof=())),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(
                0,
                850,
                min_rate=700,
                allowed_caller=0,
                leaf_index=1,
                proof=(0x1111, 0x2222),
                items=((0xA1, 8200, 1400, 0xB1),),
            )),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0, 400, min_rate=500)),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0, 600, min_rate=500, allowed_caller=0x9999)),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0xDEAD, 600, min_rate=500)),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0, 600, min_rate=500, allowed_caller=1 << 160)),
            (VERIFY_ENVELOPE_CD_SIG, _encode_verify_envelope_call(0, 600, min_rate=500, payload_len=64)),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(verifier_prefix[:remaining_budget])
    if 'voteWindow(uint256,uint256)' in source['methodIdentifiers']:
        votes_prefix = [
            ('latestTotalCheckpoint()', []),
            ('pendingDefaultAdminView()', []),
            ('checkpoints(address,uint32)', [0x4000, 0]),
            ('checkpoints(address,uint32)', [0x4001, 0]),
            ('checkpoints(address,uint32)', [0x4000, 99]),
            ('checkpoints(address,uint32)', [1 << 160, 0]),
            ('checkpoints(address,uint32)', [0x4000, 1 << 32]),
            ('voteWindow(uint256,uint256)', [0, 0]),
            ('voteWindow(uint256,uint256)', [100, 1]),
            ('voteWindow(uint256,uint256)', [250, 0]),
            ('voteWindow(uint256,uint256)', [1, 97]),
            ('voteWindow(uint256,uint256)', [1, 98]),
            ('voteWindow(uint256,uint256)', [1, 99]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(votes_prefix[:remaining_budget])
    if 'probeBuiltins(uint256,uint256)' in source['methodIdentifiers']:
        getters_prefix = [
            ('VAULT_NAME()', []),
            ('tiers(uint256)', [3]),
            ('tiers(uint256)', [0]),
            ('asset()', []),
            ('currentEpoch()', []),
            ('history(uint256)', [0]),
            ('history(uint256)', [99]),
            ('positions(address)', [0x3000]),
            ('probeBuiltins(uint256,uint256)', [0, 10]),
            ('probeBuiltins(uint256,uint256)', [96, 10]),
            ('probeBuiltins(uint256,uint256)', [97, 10]),
            ('probeBuiltins(uint256,uint256)', [98, 10]),
            ('probeBuiltins(uint256,uint256)', [99, 10]),
            ('probeBuiltins(uint256,uint256)', [0, 77]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(getters_prefix[:remaining_budget])
    if 'verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))' in source['methodIdentifiers']:
        authorizer_prefix = [
            ('DOMAIN_TYPEHASH()', []),
            ('AUTHORIZATION_TYPEHASH()', []),
            ('domainSeparator()', []),
            ('hashAuthorization((address,address,bool,uint256,uint256))', [0x3000, 0x4000, 1, 0, 2000000000]),
            ('hashTypedData((address,address,bool,uint256,uint256))', [0x3000, 0x4000, 1, 0, 2000000000]),
            ('isAuthorized(address,address)', [0x3000, 0x4000]),
            ('nonces(address)', [0x3000]),
            ('latestAuthorization()', []),
            ('lastAuthorizationOf(address)', [0x3000]),
            ('authorizationHistory(uint256)', [0]),
            ('authorizationHistory(uint256)', [99]),
            ('verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))',
             [0x3002, 0x4002, 1, 0, 2000000000, 27, 0x1111, 0x2222]),
            ('verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))',
             [0x3002, 0x4002, 1, 0, 100, 27, 0x1111, 0x2222]),
            ('verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))',
             [0x3002, 0x4002, 1, 99, 2000000000, 27, 0x1111, 0x2222]),
            ('verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))',
             [0x3002, 0x4002, 1, 0, 2000000000, 256, 0x1111, 0x2222]),
            ('batchCheckAndSum(address[],uint256[])', [64, 160, 2, 0x3000, 0x3002, 2, 15, 50]),
            ('batchCheckAndSum(address[],uint256[])', [64, 128, 1, 0x3000, 2, 15, 50]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(authorizer_prefix[:remaining_budget])
    if 'computeId((address,address,address,address,uint256))' in names:
        mp_a = [0x1001, 0x2001, 0x3001, 0x4001, 800000000000000000]
        mp_b = [0x1002, 0x2002, 0x3002, 0x4002, 860000000000000000]
        struct_params_prefix = [
            ('computeId((address,address,address,address,uint256))', mp_a),
            ('change(uint256)', [0]),
            ('change(uint256)', [5]),
            ('computeId((address,address,address,address,uint256))', mp_a),
            ('expectedReserveBalances((address,address,address,address,uint256),uint256)', mp_a + [31709791983]),
            ('expectedTotalSupplyAssets((address,address,address,address,uint256),uint256)', mp_a + [31709791983]),
            ('expectedSupplyAssets((address,address,address,address,uint256),address,uint256)', mp_a + [int(senders[0], 16), 31709791983]),
            ('expectedBorrowAssets((address,address,address,address,uint256),address,uint256)', mp_a + [int(senders[0], 16), 31709791983]),
            ('expectedReserveBalances((address,address,address,address,uint256),uint256)', mp_b + [0]),
            ('change(uint256)', [12]),
            ('expectedReserveBalances((address,address,address,address,uint256),uint256)', mp_b + [63419583966]),
            ('expectedBorrowAssets((address,address,address,address,uint256),address,uint256)', mp_b + [int(senders[0], 16), 63419583966]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(struct_params_prefix[:remaining_budget])
    if 'interpolatedRate(bytes32,uint256)' in names:
        packed_struct_prefix = [
            ('change(uint256)', [7]),
            ('entries(bytes32,address)', [0, int(senders[0], 16)]),
            ('entries(bytes32,address)', [0, 0x6000]),
            ('entries(bytes32,address)', [0, 1 << 160]),
            ('summaryCard()', []),
            ('bucketView(bytes32)', [0]),
            ('bucketView(bytes32)', [1]),
            ('slotOf(bytes32,address,uint256)', [0, int(senders[0], 16), 0]),
            ('slotOf(bytes32,address,uint256)', [0, int(senders[0], 16), 1]),
            ('slotOf(bytes32,address,uint256)', [0, int(senders[0], 16), 2]),
            ('interpolatedRate(bytes32,uint256)', [99, 3600]),
            ('interpolatedRate(bytes32,uint256)', [0, 12 * 3600]),
            ('interpolatedRate(bytes32,uint256)', [0, 15 * 86400]),
            ('interpolatedRate(bytes32,uint256)', [0, 45 * 86400]),
            ('interpolatedRate(bytes32,uint256)', [0, 120 * 86400]),
            ('previewEntry(bytes32,address,uint256)', [0, int(senders[0], 16), 1000864100]),
            ('change(uint256)', [0]),
            ('entries(bytes32,address)', [1, int(senders[0], 16)]),
            ('previewEntry(bytes32,address,uint256)', [1, int(senders[0], 16), 1000000050]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(packed_struct_prefix[:remaining_budget])
    if 'hashOperation(address,uint256,bytes,bytes32,bytes32)' in names:
        timelock_prefix = [
            ('supportsInterface(bytes4)', [0x49064906 << 224]),
            ('supportsInterface(bytes4)', [0x01ffc9a7 << 224]),
            ('supportsInterface(bytes4)', [0]),
            ('supportsInterface(bytes4)', [0xffffffff << 224]),
            ('supportsInterface(bytes4)', [(0x49064906 << 224) | 1]),
            ('hashOperation(address,uint256,bytes,bytes32,bytes32)', [0x3001, 100, 160, 0, 1, 0]),
            ('hashOperation(address,uint256,bytes,bytes32,bytes32)', [0x3001, 100, 160, 0, 1, 4, 0x49064906 << 224]),
            ('hashOperation(address,uint256,bytes,bytes32,bytes32)', [0x3002, 250, 160, 7, 9, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232]),
            ('hashOperation(address,uint256,bytes,bytes32,bytes32)', [1 << 160, 100, 160, 0, 1, 0]),
            ('getMinDelay()', []),
            ('change(uint256)', [0]),
            ('change(uint256)', [1]),
            ('change(uint256)', [21]),
            ('change(uint256)', [22]),
            ('getMinDelay()', []),
            ('getTimestamp(bytes32)', [0]),
            ('getOperationState(bytes32)', [0]),
            ('isOperation(bytes32)', [0]),
            ('isOperationPending(bytes32)', [0]),
            ('isOperationReady(bytes32)', [0]),
            ('isOperationDone(bytes32)', [0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(timelock_prefix[:remaining_budget])
    if 'tokenURI(uint256)' in names:
        uri_storage_prefix = [
            ('readFallbackTag()', []),
            ('readFallbackTagLength()', []),
            ('formatDecimal(uint256)', [0]),
            ('formatDecimal(uint256)', [42]),
            ('formatDecimal(uint256)', [1234567890]),
            ('formatHex(uint256)', [0]),
            ('formatHex(uint256)', [0xdeadbeef]),
            ('formatAddress(address)', [int(senders[0], 16)]),
            ('formatAddress(address)', [1 << 160]),
            ('tokenURI(uint256)', [0]),
            ('change(uint256)', [0]),
            ('tokenURI(uint256)', [1]),
            ('tokenURI(uint256)', [2]),
            ('publicTokenURIs(uint256)', [1]),
            ('scopedPayloads(address,uint256)', [int(senders[0], 16), 1]),
            ('scopedPayloads(address,uint256)', [1 << 160, 1]),
            ('change(uint256)', [1]),
            ('tokenURI(uint256)', [3]),
            ('publicTokenURIs(uint256)', [3]),
            ('scopedPayloads(address,uint256)', [int(senders[0], 16), 3]),
            ('change(uint256)', [2]),
            ('tokenURI(uint256)', [1]),
            ('publicTokenURIs(uint256)', [1]),
            ('scopedPayloads(address,uint256)', [int(senders[0], 16), 1]),
            ('change(uint256)', [3]),
            ('tokenURI(uint256)', [3]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(uri_storage_prefix[:remaining_budget])
    if 'formatHexFixed(uint256,uint256)' in names:
        strings_hex_prefix = [
            ('formatHex(uint256)', [0]),
            ('formatHex(uint256)', [0xdeadbeef]),
            ('formatHexFixed(uint256,uint256)', [0x1234, 2]),
            ('formatHexFixed(uint256,uint256)', [0x12345, 2]),
            ('formatAddressHex(address)', [int(senders[0], 16)]),
            ('formatAddressHex(address)', [1 << 160]),
            ('formatSignedDecimal(int256)', [0]),
            ('formatSignedDecimal(int256)', [42]),
            ('formatSignedDecimal(int256)', [(1 << 256) - 42]),
            ('checkStringEqual(string,string)', [64, 128, 3, 0x616263 << 232, 3, 0x616263 << 232]),
            ('checkStringEqual(string,string)', [64, 128, 3, 0x616263 << 232, 3, 0x616264 << 232]),
            ('upperBound(uint256)', [10]),
            ('bitmapBit(uint256)', [0]),
            ('change(uint256)', [0]),
            ('upperBound(uint256)', [5]),
            ('upperBound(uint256)', [10]),
            ('upperBound(uint256)', [25]),
            ('bitmapBit(uint256)', [0]),
            ('change(uint256)', [1]),
            ('upperBound(uint256)', [15]),
            ('bitmapBit(uint256)', [1]),
            ('change(uint256)', [2]),
            ('bitmapBit(uint256)', [0]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(strings_hex_prefix[:remaining_budget])
    if 'recoverFromBytes(bytes32,bytes)' in names:
        ecdsa_merkle_prefix = [
            ('recoverFromBytes(bytes32,bytes)', [0x1111, 64, 65, 0x2222, 0x3333, 27 << 248]),
            ('recoverFromBytes(bytes32,bytes)', [0x1111, 64, 65, 0x2222, 0x3333, 28 << 248]),
            ('recoverFromBytes(bytes32,bytes)', [0x1111, 64, 64, 0x2222, 0x3333]),
            ('recoverFromBytes(bytes32,bytes)', [0x1111, 64, 65, 0x2222, (1 << 255) + 1, 27 << 248]),
            ('recoverFromBytes(bytes32,bytes)', [0x1111, 64, 65, 0x2222, 0x3333, 26 << 248]),
            ('recoverFromCompact(bytes32,bytes32,bytes32)', [0x1111, 0x2222, 0x3333]),
            ('recoverFromCompact(bytes32,bytes32,bytes32)', [0x1111, 0x2222, 0x3333 | (1 << 255)]),
            ('recoverFromCompact(bytes32,bytes32,bytes32)', [0x1111, 0, 0x3333]),
            ('verifyMerkle(bytes32[],bytes32,bytes32)', [96, 0x1234, 0x1234, 0]),
            ('verifyMerkle(bytes32[],bytes32,bytes32)', [96, 0x1234, 0x5678, 0]),
            ('verifyMerkle(bytes32[],bytes32,bytes32)', [96, 0x9999, 0x1234, 1, 0x5678]),
            ('rawSlotLabel()', []),
            ('rawSlotPayload()', []),
            ('checkpointUpperRecent(uint32)', [10]),
            ('change(uint256)', [0]),
            ('rawSlotLabel()', []),
            ('rawSlotPayload()', []),
            ('checkpointUpperRecent(uint32)', [5]),
            ('change(uint256)', [2]),
            ('rawSlotLabel()', []),
            ('rawSlotPayload()', []),
            ('checkpointUpperRecent(uint32)', [65]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(ecdsa_merkle_prefix[:remaining_budget])
    if 'computeCreate2(bytes32,bytes32,address)' in names:
        create2_clones_prefix = [
            ('computeCreate2(bytes32,bytes32,address)', [0x1111, 0x2222, int(senders[0], 16)]),
            ('computeCreate2(bytes32,bytes32,address)', [0xdeadbeef, 0xcafebabe, 0x3333]),
            ('computeCreate2(bytes32,bytes32,address)', [0x1111, 0x2222, 1 << 160]),
            ('predictClone(address,bytes32,address)', [0x4444, 0x5555, int(senders[0], 16)]),
            ('predictClone(address,bytes32,address)', [1 << 160, 0x5555, int(senders[0], 16)]),
            ('predictClone(address,bytes32,address)', [0x4444, 0x5555, 1 << 160]),
            ('currentMsgDataHash(uint256)', [0]),
            ('currentMsgDataHash(uint256)', [0x12345678]),
            ('queueLength()', []),
            ('executeGovernanceAction(uint256)', [42]),
            ('change(uint256)', [0]),
            ('queueLength()', []),
            ('executeGovernanceAction(uint256)', [42]),
            ('queueLength()', []),
            ('executeGovernanceAction(uint256)', [99]),
            ('change(uint256)', [1]),
            ('executeGovernanceAction(uint256)', [42]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(create2_clones_prefix[:remaining_budget])
    if 'checkProposerDescription(address,string)' in names:
        tagged_w0 = 0x2370726f706f7365723d30783131313132323232333333333434343435353535
        tagged_w1 = 0x3636363637373737383838383939393961416161 << 96
        badhex_w1 = 0x363636363737373738383838393939396141617a << 96
        proposer_addr = 0x111122223333444455556666777788889999aaaa
        governor_slice_prefix = [
            ('checkProposerDescription(address,string)', [proposer_addr, 64, 4, 0x74657374 << 224]),
            ('checkProposerDescription(address,string)', [proposer_addr, 64, 52, tagged_w0, tagged_w1]),
            ('checkProposerDescription(address,string)', [0x2222, 64, 52, tagged_w0, tagged_w1]),
            ('checkProposerDescription(address,string)', [0x2222, 64, 52, tagged_w0, badhex_w1]),
            ('decodeSelectorAndTarget(bytes)', [32, 4, 0x12345678 << 224]),
            ('decodeSelectorAndTarget(bytes)', [32, 36, 0xaabbccdd << 224, 0x00000042 << 224]),
            ('decodeSelectorAndTarget(bytes)', [32, 36, (0xaabbccdd << 224) | 0x1111, 0x00000042 << 224]),
            ('setRoleGrantDelay(uint64,uint32,uint32)', [1, 15, 7]),
            ('setRoleGrantDelay(uint64,uint32,uint32)', [1, 5, 10]),
            ('setRoleGrantDelay(uint64,uint32,uint32)', [1 << 64, 5, 10]),
            ('computeMulDivPair(uint256,uint256,uint256)', [100, 200, 3]),
            ('computeMulDivPair(uint256,uint256,uint256)', [(1 << 192) + 7, (1 << 128) + 9, (1 << 128) + 3]),
            ('computeMulDivPair(uint256,uint256,uint256)', [1 << 255, 1 << 255, 1]),
            ('inspectUnsafeMemoryAndTail(address[],uint256[],uint256)', [96, 192, 0, 2, 0x1111, 0x2222, 2, 100, 200]),
            ('inspectUnsafeMemoryAndTail(address[],uint256[],uint256)', [96, 192, 1, 2, 0x1111, 0x2222, 2, 100, 200]),
            ('change(uint256)', [0]),
            ('change(uint256)', [1]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(governor_slice_prefix[:remaining_budget])
    if 'getTargetFunctionRole(address,bytes4)' in names:
        sel0 = 0x11223340 << 224
        sel1 = 0x11223341 << 224
        set_role_sel = int(source['methodIdentifiers']['setTargetFunctionRole(address,bytes4[],uint64)'], 16) << 224
        check_perm_sel = int(source['methodIdentifiers']['checkCallPermission(address,address,bytes)'], 16) << 224
        access_manager_prefix = [
            ('configureMemberAndTarget(address,address,uint64,uint32,uint32,bool)', [0xdead0000, 0xbeef0000, 1, 0, 5, 0]),
            ('setSingleTargetFunctionRole(address,bytes4,uint64)', [0xdead0000, sel0, 1]),
            ('setSingleTargetFunctionRole(address,bytes4,uint64)', [0xdead0000, sel0 | 1, 1]),
            ('setTargetFunctionRole(address,bytes4[],uint64)', [0xdead0000, 96, 1, 2, sel0, sel1]),
            ('setTargetFunctionRole(address,bytes4[],uint64)', [0xdead0000, 96, 1, 1, sel0 | 1]),
            ('getTargetFunctionRole(address,bytes4)', [0xdead0000, sel0]),
            ('getTargetFunctionRole(address,bytes4)', [0xdead0000, sel0 | 1]),
            ('canCall(address,address,bytes4)', [0xbeef0000, 0xdead0000, sel0]),
            ('checkCallPermission(address,address,bytes)', [0xbeef0000, 0xdead0000, 96, 4, sel0]),
            ('checkCallPermission(address,address,bytes)', [0xbeef0000, int(account, 16), 96, 36, set_role_sel, 0xdead0000 << 224]),
            ('checkCallPermission(address,address,bytes)', [0xbeef0000, int(account, 16), 96, 68, check_perm_sel, 0xdead0000 << 224, 1 << 224]),
            ('decodeSelectorsAndRole(bytes)', [32, 96, 32, 1, sel0]),
            ('decodeSelectorsAndRole(bytes)', [32, 96, 32, 1, sel0 | 1]),
            ('parseHexByte(bytes1,bytes)', [0x61 << 248, 64, 32, 0x66 << 248]),
            ('parseHexByte(bytes1,bytes)', [(0x61 << 248) | 1, 64, 32, 0x66 << 248]),
            ('parseHexByte(bytes1,bytes)', [0x61 << 248, 64, 32, (0x66 << 248) | 1]),
            ('change(uint256)', [0]),
            ('change(uint256)', [1]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(access_manager_prefix[:remaining_budget])
    if 'sliceArgumentDigest(bytes,uint256,uint256)' in source['methodIdentifiers']:
        byte_buffer_prefix = _byte_buffer_calls() + [('read()', [])]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(byte_buffer_prefix[:remaining_budget])
    if 'inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)' in source['methodIdentifiers']:
        def _pack_bytes_words(raw_bytes):
            words = [len(raw_bytes)]
            for off in range(0, len(raw_bytes), 32):
                chunk = raw_bytes[off:off + 32].ljust(32, b'\x00')
                words.append(int.from_bytes(chunk, 'big'))
            return words

        def _clause_tuple_words(parent, kind, mode, raw_bytes, invert):
            return [parent, kind, mode, 160, invert, *_pack_bytes_words(raw_bytes)]

        sample_payloads = [
            b'',
            bytes((i * 7 + 3) & 0xff for i in range(31)),
            bytes((i * 11 + 5) & 0xff for i in range(32)),
            bytes((i * 13 + 9) & 0xff for i in range(33)),
            bytes((i * 17 + 1) & 0xff for i in range(70)),
        ]
        bytes_member_calls = []
        for idx_i, pbytes in enumerate(sample_payloads):
            ctup = _clause_tuple_words(5 + idx_i, idx_i % 4, idx_i % 3, pbytes, idx_i % 2)
            bytes_member_calls.append(('inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)', [64, idx_i, *ctup]))
            bytes_member_calls.append(('inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)', [64, 999, *ctup]))
            extra = sample_payloads[(idx_i + 1) % len(sample_payloads)]
            extra_off = 64 + 32 * len(ctup)
            bytes_member_calls.append(('inspectMemory((uint8,uint8,uint8,bytes,bool),bytes)', [64, extra_off, *ctup, *_pack_bytes_words(extra)]))
            inner = [32, *ctup]
            bytes_member_calls.append(('decodeCalldata(bytes)', [32, 32 * len(inner), *inner]))
        # Malformed ABI / enum / scalar / Panic(0x41) / truncated cases on root calldata & abi.decode(bytes calldata):
        bytes_member_calls.extend([
            ('inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)', [64, 0, *_clause_tuple_words(1, 4, 0, b'\x01', 0)]),
            ('inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)', [64, 0, *_clause_tuple_words(256, 1, 0, b'\x01', 0)]),
            ('inspectMemory((uint8,uint8,uint8,bytes,bool),bytes)', [64, 64 + 6 * 32, *_clause_tuple_words(1, 1, 3, b'', 0), 0]),
            ('decodeCalldata(bytes)', [32, 7 * 32, 32, 1, 4, 0, 160, 0, 0]),
            ('decodeCalldata(bytes)', [32, 7 * 32, 32, 1, 1, 3, 160, 0, 0]),
            ('decodeCalldata(bytes)', [32, 7 * 32, 32, 256, 1, 1, 160, 0, 0]),
            ('decodeCalldata(bytes)', [32, 7 * 32, 32, 1, 1, 1, 160, 2, 0]),
            ('decodeCalldata(bytes)', [32, 7 * 32, 32, 1, 1, 1, 160, 1, 1 << 64]),
            ('decodeCalldata(bytes)', [32, 8 * 32, 32, 1, 1, 1, 160, 1, 33, 0xaa << 248]),
            ('read()', []),
        ])
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(bytes_member_calls[:remaining_budget])
    if 'echoCalldata(bytes,uint256)' in source['methodIdentifiers']:
        stateless_prefix = _stateless_byte_calls() + [('read()', [])]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(stateless_prefix[:remaining_budget])
    for generator in ROOT_PARAM_CALLS:
        root_calls = generator()
        if all(sig in source['methodIdentifiers'] for sig, _ in root_calls):
            remaining_budget = max(0, args.transactions - len(calls))
            calls.extend((root_calls + [('read()', [])])[:remaining_budget])
    if 'rotateFixed(uint256[4],uint64[2])' in source['methodIdentifiers']:
        # Static T[N] memory ABI heads: canonical, aliasing (caps[0] % 4 == 3),
        # checked overflow, dirty uint64 elements, and a truncated head.
        fixed_prefix = [('rotateFixed(uint256[4],uint64[2])', words) for words in FIXED_ARRAY_ARGUMENTS]
        fixed_prefix.append(('read()', []))
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(fixed_prefix[:remaining_budget])
    if 'execSubstituted(uint256)' in source['methodIdentifiers']:
        # Forwarded `(bool, bytes)` with modifiers (#2803): `--change-prefix` runs `change`
        # across empty/short/long payloads and root/helper pre/post reverts; this prefix adds
        # the assembly `tload`/`tstore` guard, fallthrough vs forwarded branch, and substituted
        # `_;` copies (including a skipped second copy where legacy and via-IR return variables
        # differ).
        forwarded_mod_prefix = [
            ('read()', []),
            ('execAsmGuard(uint256)', [0]),
            ('execAsmGuard(uint256)', [0x420 + 1]),
            ('execAsmGuard(uint256)', [0x770 + 2]),
            ('execAsmGuard(uint256)', [0x990 + 3]),
            ('execAsmGuard(uint256)', [13]),
            ('execAsmGuard(uint256)', [14]),
            ('execAsmGuard(uint256)', [15]),
            ('execBranch(uint256)', [2]),
            ('execBranch(uint256)', [3]),
            ('execBranch(uint256)', [4]),
            ('execSubstituted(uint256)', [0]),
            ('execSubstituted(uint256)', [1]),
            ('execSubstituted(uint256)', [2]),
            ('execSubstituted(uint256)', [0x330 + 1]),
            ('execSubstituted(uint256)', [0x440 + 2]),
            ('execSubstituted(uint256)', [0x550 + 3]),
            ('read()', []),
        ]
        remaining_budget = max(0, args.transactions - len(calls))
        calls.extend(forwarded_mod_prefix[:remaining_budget])
    while len(calls) < args.transactions:
        name = rng.choice(names)
        if name == names[0]:
            call_args = [rng.choice([0, 1, (1 << args.argument_bits) - 1, rng.getrandbits(args.argument_bits)])]
        elif name in ('membersOf(uint256)', 'nodeCount(uint256)'):
            call_args = [rng.choice([1, 2, 1 << 255, 0])]
        elif name == 'votersOf(uint256,bytes32)':
            call_args = [rng.choice([1, 2, 1 << 255]), rng.choice([0, 1, 2])]
        elif name == 'marksOf(address)':
            call_args = [0x1000 + rng.randrange(4)]
        elif name == 'redeemRewards(bytes)':
            call_args = rng.choice([[32, 0], [32, 5, 0x1122334455 << 216], [32, 32, (1 << 256) - 1], [32, 33, 1], [64, 0]])
        elif name == 'inspectBytes(bytes,uint256)':
            tag = rng.choice([0, 1, 2, 3, 7, 19])
            call_args = rng.choice([[64, tag, 0], [64, tag, 5, 0xdeadbeef01 << 216], [64, tag, 32, (1 << 256) - 1], [64, tag, 33, 1], [64, tag, 1 << 64, 0], [1 << 64, tag, 0]])
        elif name == 'applyRounding(uint8,uint256)':
            call_args = [rng.choice([0, 1, 2, 3, 4, 255, 256]), rng.choice([0, 1, 7, 19, 999])]
        elif name == 'inspectStatic((uint128,uint64,bool),uint256)':
            call_args = rng.choice([[3, 5, 1, 10], [3, 5, 0, 10], [1 << 128, 5, 1, 10], [3, 5, 2, 10]])
        elif name == 'applyBundle((uint256,(uint256,uint64,bool)[],uint256[]),uint256)':
            call_args = rng.choice([
                [64, 0, 10, 96, 128, 0, 0],
                [64, 0, 10, 96, 224, 1, 7, 3, 1, 1, 11],
                [64, 1, 10, 96, 320, 2, 7, 3, 1, 13, 5, 1, 2, 11, 17],
                [64, 0, 10, 96, 224, 1, 7, 1 << 64, 1, 1, 11],
            ])
        elif name == 'inspectArraysAndStrings(uint256[],address[],string,uint256)':
            call_args = rng.choice([
                [128, 160, 192, 7, 0, 0, 0],
                [128, 192, 256, 11, 1, 100, 1, 0x1234, 5, 0x68656c6c6f << 216],
                [128, 224, 320, 19, 2, 100, 200, 2, 0x1111, 0x2222, 32, 0x41424344 << 224],
                [128, 192, 288, 23, 1, 100, 2, 0x1111, 0x2222, 0],
                [128, 192, 256, 29, 1, 100, 1, 1 << 160, 0],
                [128, 192, 256, 31, 1, 100, 1, 0x1234, 33, 1],
            ])
        elif name == 'forwardBytes(uint256)':
            call_args = [rng.choice((0, 1, 2, 255, (1 << 256) - 1))]
        elif name == 'markBit(uint256)':
            call_args = [rng.choice((310, 600, 3307, 3310, 299 + 3 * 600))]
        elif name in ('run(uint256)', 'runShadow(uint256)', 'runBranch(uint256)'):
            call_args = [rng.choice((0, 1, 3, 4, 255, (1 << 256) - 2, (1 << 256) - 1))]
        elif name in ('execAsmGuard(uint256)', 'execSubstituted(uint256)', 'execBranch(uint256)'):
            call_args = [rng.choice((0, 1, 2, 3, 4, 5, 13, 14, 15, 0x1234, 0xabcd3))]
        elif name in NAMESPACED_MAPPING_CALLS:
            call_args = list(rng.choice(NAMESPACED_MAPPING_CALLS[name]))
        elif name in NARROW_COPY_CALLS:
            call_args = rng.choice(NARROW_COPY_CALLS[name])
        elif name == 'echoNarrow(uint8[])':
            call_args = rng.choice([
                [32, 0],
                [32, 3, 7, 0, 255],
                [32, 1, 256],
                [32, 2, 1, (1 << 256) - 1],
            ])
        elif name == 'inspectNarrowArray(uint64[],uint256)':
            call_args = rng.choice([
                [64, 3, 0],
                [64, 5, 2, 10, 25],
                [64, 7, 1, (1 << 64) - 1],
                [64, 9, 1, 1 << 64],
            ])
        elif name == 'inspectBytesMemory(bytes,bytes,string,uint256)':
            call_args = rng.choice([
                [128, 160, 192, 7, 0, 0, 0],
                [128, 192, 256, 11, 4, 0x11223344 << 224, 5, 0xdeadbeef01 << 216, 3, 0x616263 << 232],
                [128, 192, 288, 19, 32, (1 << 256) - 1, 33, 0x123456789abcdef0, 0xff << 248, 5, 0x68656c6c6f << 216],
                [128, 160, 192, 23, 65, 0, 0],
                [96, 160, 192, 29, 0, 0, 0],
                [128, 160, 192, 31, 0, 1 << 64, 0],
            ])
        elif name == 'concatStrings(string,string,uint256)':
            call_args = rng.choice([
                [96, 128, 0, 0, 0],
                [96, 160, 4, 5, 0x68656c6c6f << 216, 5, 0x776f726c64 << 216],
                [96, 160, 1, 5, 0x616c706861 << 216, 4, 0x62657461 << 224],
                [96, 160, 2, 6, 0x70617265746f << 208, 3, 0x63646f << 232],
                [96, 160, 3, 4, 0x69646c65 << 224, 0],
                [96, 160, 7, 4, 0x69646c65 << 224, 7, 0x7472616e636865 << 200],
            ])
        elif name == 'buildPayload(bytes,bytes,uint256)':
            call_args = rng.choice([
                [96, 160, 0, 4, 0x11223344 << 224, 2, 0xaabb << 240],
                [96, 128, 1, 0, 0],
                [96, 128, 2, 0, 0],
                [96, 160, 3, 5, 0xdeadbeef01 << 216, 3, 0x010203 << 232],
                [96, 128, 4, 0, 0],
                [96, 128, 9, 0, 6, 0xfeedfacecafe << 208],
            ])
        elif name == 'syncStorage(string,bytes,uint256)':
            call_args = rng.choice([
                [96, 128, 0, 0, 0],
                [96, 160, 0, 5, 0x616c706861 << 216, 4, 0x11223344 << 224],
                [96, 192, 1, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232, 33, 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20, 0xff << 248],
                [96, 160, 2, 4, 0x62657461 << 224, 3, 0xaabbcc << 232],
                [96, 128, 3, 0, 0],
                [96, 160, 4, 6, 0x70617265746f << 208, 0],
            ])
        elif name == 'hashItemBundle((uint256,(uint256,uint64,bool)[]),uint256)':
            call_args = rng.choice([
                [64, 100, 10, 64, 0],
                [64, 100, 10, 64, 1, 7, 3, 1],
                [64, 250, 15, 64, 2, 7, 3, 1, 13, 5, 0],
                [64, 100, 10, 64, 1, 7, 1 << 64, 1],
            ])
        elif name == 'lockSelector(bytes4)':
            call_args = [rng.choice([0, 0xdeadbeef << 224, 1 << 224, (0x12345678 << 224) | 1])]
        elif name == 'label(uint64,string)':
            call_args = rng.choice([
                [rng.choice([0, 1, (1 << 64) - 1]), 64, 0],
                [rng.choice([0, 1, (1 << 64) - 1]), 64, 3, 0x616263 << 232],
                [rng.choice([0, 1, (1 << 64) - 1]), 64, 40, (1 << 256) - 1, 0xff << 248],
                [1 << 64, 64, 0],
            ])
        elif name == 'checkInterface(bytes4,uint256)':
            call_args = rng.choice([
                [0x01ffc9a7 << 224, 7],
                [0x7965db0b << 224, 11],
                [0x12345678 << 224, 19],
                [0xffffffff << 224, 29],
                [(0x01ffc9a7 << 224) | 1, 23],
            ])
        elif name == 'royaltyAndHolderCheck(uint256,uint256)':
            call_args = rng.choice([
                [0, 10000],
                [1, 25000],
                [2, 50000],
                [3, 75000],
            ])
        elif name == 'dequeAndBitmapStep(string,uint256)':
            call_args = rng.choice([
                [64, 5, 5, 0x616c706861 << 216],
                [64, 14, 0],
                [64, 9, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232],
                [64, 3, 4, 0x62657461 << 224],
                [64, 22, 6, 0x70617265746f << 208],
            ])
        elif name == 'slotAndShortStringStep(string,uint32,uint32,uint256)':
            call_args = rng.choice([
                [128, 12, 3, 0, 5, 0x616c706861 << 216],
                [128, 6, 4, 1, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232],
                [128, 15, 2, 0, 4, 0x62657461 << 224],
                [128, 18, 2, 0, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232],
                [128, 8, 2, 99, 0],
                [128, 10, 5, 3, 0],
            ])
        elif name == 'trancheHistorySnapshot(uint256)':
            call_args = rng.choice([[0], [1], [2], [3], [4], [5], [97], [98], [99]])
        elif name == 'lookupWindow(uint48,uint256)':
            call_args = rng.choice([[0, 0], [1, 0], [3, 0], [5, 1], [8, 0], [2, 97], [2, 98], [2, 99], [1 << 48, 0]])
        elif name == 'quoteLevelRoundtrip(uint256,uint256)':
            call_args = rng.choice([[0, 8], [1600, 8], [3368, 8], [3376, 8], [5000, 24], [6744, 8], [6745, 8], [2400, 0]])
        elif name == ENVELOPE_MEM_SIG:
            call_args = rng.choice([
                _encode_envelope_call([500]),
                _encode_envelope_call([750], items=((0xA1, 8500, 1500, 0xB1),), payload_len=5, payload_words=(0x1122334455 << 216,)),
                _encode_envelope_call([900], flag=0, limited=1, items=((0xA1, 8000, 1200, 0xB1), (0xA2, 9000, 1800, 0xB2)), payload_len=35, payload_words=(0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232)),
                _encode_envelope_call([500], max_units=1 << 128),
            ])
        elif name == ENVELOPE_CD_SIG:
            call_args = rng.choice([
                _encode_envelope_call([600, 0x9999]),
                _encode_envelope_call([850, 0xAAAA], flag=0, limited=1, items=((0xA1, 8200, 1400, 0xB1), (0xA2, 8800, 1600, 0xB2)), payload_len=4, payload_words=(0xDEADBEEF << 224,)),
                _encode_envelope_call([600, 0x9999], items=((0xA1, 8200, 1400, 1 << 160),)),
            ])
        elif name == 'decodeMixedPayload(bytes,uint256)':
            call_args = rng.choice([
                _encode_mixed_payload_call(1000),
                _encode_mixed_payload_call(900, min_rate=950, active=0, weights=(5, 15, 25)),
                _encode_mixed_payload_call(1500, min_rate=1200),
                _encode_mixed_payload_call(1000, active=2),
            ])
        elif name == VERIFY_ENVELOPE_CD_SIG:
            call_args = rng.choice([
                _encode_verify_envelope_call(0, 600, min_rate=500, allowed_caller=0, leaf_index=0, proof=()),
                _encode_verify_envelope_call(0, 850, min_rate=700, allowed_caller=0, leaf_index=1, proof=(0x1111, 0x2222)),
                _encode_verify_envelope_call(0, 400, min_rate=500),
                _encode_verify_envelope_call(0xDEAD, 600, min_rate=500),
            ])
        elif name == 'checkpoints(address,uint32)':
            call_args = rng.choice([[0x4000, 0], [0x4001, 0], [0x4002, 0], [0x4000, 1], [0x4000, 99]])
        elif name == 'voteWindow(uint256,uint256)':
            call_args = rng.choice([[0, 0], [50, 0], [150, 1], [300, 0], [10, 97], [10, 98], [10, 99]])
        elif name == 'history(uint256)':
            call_args = [rng.choice([0, 1, 2, 99])]
        elif name == 'tiers(uint256)':
            call_args = [rng.choice([0, 1, 2, 3, 99])]
        elif name == 'positions(address)':
            call_args = [rng.choice([0x3000, 0x3001, 0x3002, 1 << 160])]
        elif name == 'isWhitelister(bool,address)':
            call_args = rng.choice([[1, 0x4000], [0, 0x4001], [2, 0x4000], [1, 1 << 160]])
        elif name == 'nonces(bool,address,address)':
            call_args = rng.choice([[1, 0x3000, 0x4000], [0, 0x3001, 0x4000], [2, 0x3000, 0x4000]])
        elif name == 'limits(address,uint256)':
            call_args = rng.choice([[0x3000, 0], [0x3000, 1], [0x3000, 2], [0x4000, 0], [1 << 160, 0]])
        elif name == 'probeBuiltins(uint256,uint256)':
            call_args = rng.choice([[0, 10], [1, 20], [96, 10], [97, 10], [98, 10], [99, 10], [0, 77]])
        elif name in ('hashAuthorization((address,address,bool,uint256,uint256))', 'hashTypedData((address,address,bool,uint256,uint256))'):
            call_args = rng.choice([
                [0x3000, 0x4000, 1, 0, 2000000000],
                [0x3001, 0x4001, 0, 2, 2000000500],
                [1 << 160, 0x4000, 1, 0, 2000000000],
                [0x3000, 0x4000, 2, 0, 2000000000],
            ])
        elif name == 'isAuthorized(address,address)':
            call_args = rng.choice([[0x3000, 0x4000], [0x3001, 0x4001], [0x3002, 0x4002], [1 << 160, 0x4000]])
        elif name in ('nonces(address)', 'lastAuthorizationOf(address)'):
            call_args = [rng.choice([0x3000, 0x3001, 0x3002, 1 << 160])]
        elif name == 'authorizationHistory(uint256)':
            call_args = [rng.choice([0, 1, 2, 99])]
        elif name == 'verifyAndRecord((address,address,bool,uint256,uint256),(uint8,bytes32,bytes32))':
            call_args = rng.choice([
                [0x3002, 0x4002, 1, 0, 2000000000, 27, 0x1111, 0x2222],
                [0x3002, 0x4002, 0, 1, 2000000000, 28, 0x3333, 0x4444],
                [0x3002, 0x4002, 1, 0, 100, 27, 0x1111, 0x2222],
                [0x3002, 0x4002, 1, 99, 2000000000, 27, 0x1111, 0x2222],
                [0x3002, 0x4002, 1, 0, 2000000000, 256, 0x1111, 0x2222],
            ])
        elif name == 'batchCheckAndSum(address[],uint256[])':
            call_args = rng.choice([
                [64, 96, 0, 0],
                [64, 160, 2, 0x3000, 0x3002, 2, 15, 50],
                [64, 128, 1, 0x3000, 2, 15, 50],
                [64, 128, 1, 1 << 160, 1, 15],
            ])
        elif name == 'computeId((address,address,address,address,uint256))':
            call_args = rng.choice([
                [0x1001, 0x2001, 0x3001, 0x4001, 800000000000000000],
                [0x1002, 0x2002, 0x3002, 0x4002, 860000000000000000],
                [1 << 160, 0x2001, 0x3001, 0x4001, 800000000000000000],
            ])
        elif name in ('expectedReserveBalances((address,address,address,address,uint256),uint256)',
                      'expectedTotalSupplyAssets((address,address,address,address,uint256),uint256)'):
            mp = rng.choice([
                [0x1001, 0x2001, 0x3001, 0x4001, 800000000000000000],
                [0x1002, 0x2002, 0x3002, 0x4002, 860000000000000000],
            ])
            call_args = mp + [rng.choice([0, 31709791983, 63419583966])]
        elif name in ('expectedSupplyAssets((address,address,address,address,uint256),address,uint256)',
                      'expectedBorrowAssets((address,address,address,address,uint256),address,uint256)'):
            mp = rng.choice([
                [0x1001, 0x2001, 0x3001, 0x4001, 800000000000000000],
                [0x1002, 0x2002, 0x3002, 0x4002, 860000000000000000],
            ])
            user = rng.choice([int(senders[0], 16), 0x3002, 1 << 160])
            call_args = mp + [user, rng.choice([0, 31709791983, 63419583966])]
        elif name in ('holdings(bytes32,address)', 'entries(bytes32,address)'):
            call_args = [rng.choice([0, 1, 2]), rng.choice([int(senders[0], 16), 0x3002, 0x6000, 1 << 160])]
        elif name in ('reserves(bytes32)', 'bucketView(bytes32)'):
            call_args = [rng.choice([0, 1])]
        elif name == 'slotOf(bytes32,address,uint256)':
            call_args = [rng.choice([0, 1]), rng.choice([int(senders[0], 16), 0x6000, 1 << 160]), rng.choice([0, 1, 2])]
        elif name == 'interpolatedRate(bytes32,uint256)':
            call_args = [rng.choice([0, 1, 99]), rng.choice([0, 12 * 3600, 15 * 86400, 45 * 86400, 120 * 86400])]
        elif name == 'previewEntry(bytes32,address,uint256)':
            call_args = [rng.choice([0, 1]), rng.choice([int(senders[0], 16), 0x6000, 1 << 160]), rng.choice([0, 1000000090, 1000000200, 1000864100])]
        elif name == 'supportsInterface(bytes4)':
            call_args = [rng.choice([0x49064906 << 224, 0x01ffc9a7 << 224, 0, 0xffffffff << 224, (0x49064906 << 224) | 1])]
        elif name == 'hashOperation(address,uint256,bytes,bytes32,bytes32)':
            call_args = rng.choice([
                [0x3001, 100, 160, 0, 1, 0],
                [0x3001, 100, 160, 0, 1, 4, 0x49064906 << 224],
                [0x3002, 250, 160, 7, 9, 35, 0x4142434445464748494a4b4c4d4e4f505152535455565758595a303132333435, 0x363738 << 232],
                [1 << 160, 100, 160, 0, 1, 0],
                [0x3001, 100, 128, 0, 1, 0],
            ])
        elif name in ('getTimestamp(bytes32)', 'getOperationState(bytes32)', 'isOperation(bytes32)',
                      'isOperationPending(bytes32)', 'isOperationReady(bytes32)', 'isOperationDone(bytes32)'):
            call_args = [rng.choice([0, 1, 2])]
        elif name in ('tokenURI(uint256)', 'publicTokenURIs(uint256)'):
            call_args = [rng.choice([1, 2, 3, 4, 8, 99])]
        elif name == 'scopedPayloads(address,uint256)':
            call_args = [rng.choice([int(senders[0], 16), int(senders[-1], 16), 0x3002, 1 << 160]), rng.choice([1, 2, 3, 4, 8])]
        elif name == 'formatDecimal(uint256)':
            call_args = [rng.choice([0, 7, 42, 99999, 10**18, (1 << 256) - 1])]
        elif name == 'formatHex(uint256)':
            call_args = [rng.choice([0, 15, 255, 0x1234abcd, (1 << 128) - 1, (1 << 256) - 1])]
        elif name in ('formatAddress(address)', 'formatAddressHex(address)'):
            call_args = [rng.choice([int(senders[0], 16), 0, 0xdeadbeef, 1 << 160])]
        elif name == 'formatHexFixed(uint256,uint256)':
            call_args = rng.choice([[0, 1], [0xab, 1], [0x1234, 2], [0x12345, 2], [0xdeadbeef, 4]])
        elif name == 'formatSignedDecimal(int256)':
            call_args = [rng.choice([0, 1, 42, (1 << 256) - 1, (1 << 256) - 9999, 1 << 255])]
        elif name == 'checkStringEqual(string,string)':
            call_args = rng.choice([
                [64, 128, 0, 0],
                [64, 128, 3, 0x616263 << 232, 3, 0x616263 << 232],
                [64, 128, 3, 0x616263 << 232, 3, 0x616264 << 232],
                [64, 128, 2, 0x6162 << 240, 3, 0x616263 << 232],
            ])
        elif name in ('upperBound(uint256)', 'bitmapBit(uint256)'):
            call_args = [rng.choice([0, 1, 5, 10, 20, 50, 255, 256])]
        elif name == 'recoverFromBytes(bytes32,bytes)':
            call_args = rng.choice([
                [0x1111, 64, 65, 0x2222, 0x3333, 27 << 248],
                [0x1111, 64, 65, 0x2222, 0x3333, 28 << 248],
                [0x1111, 64, 64, 0x2222, 0x3333],
                [0x1111, 64, 65, 0x2222, (1 << 255) + 1, 27 << 248],
                [0x1111, 64, 65, 0x2222, 0x3333, 26 << 248],
            ])
        elif name == 'recoverFromCompact(bytes32,bytes32,bytes32)':
            call_args = rng.choice([
                [0x1111, 0x2222, 0x3333],
                [0x1111, 0x2222, 0x3333 | (1 << 255)],
                [0x1111, 0, 0x3333],
            ])
        elif name == 'verifyMerkle(bytes32[],bytes32,bytes32)':
            call_args = rng.choice([
                [96, 0x1234, 0x1234, 0],
                [96, 0x1234, 0x5678, 0],
                [96, 0x9999, 0x1234, 1, 0x5678],
            ])
        elif name == 'checkpointUpperRecent(uint32)':
            call_args = [rng.choice([0, 1, 5, 15, 35, 65, 100, 1 << 32])]
        elif name == 'computeCreate2(bytes32,bytes32,address)':
            call_args = [
                rng.choice([0, 0x1111, 0xdeadbeef, (1 << 256) - 1]),
                rng.choice([0, 0x2222, 0xcafebabe, (1 << 256) - 1]),
                rng.choice([int(senders[0], 16), 0x3333, 1 << 160]),
            ]
        elif name == 'predictClone(address,bytes32,address)':
            call_args = [
                rng.choice([0x4444, int(senders[0], 16), 1 << 160]),
                rng.choice([0, 0x5555, 0xabcdef, (1 << 256) - 1]),
                rng.choice([int(senders[0], 16), 0x6666, 1 << 160]),
            ]
        elif name == 'currentMsgDataHash(uint256)':
            call_args = [rng.choice([0, 1, 42, 0x12345678, (1 << 256) - 1])]
        elif name == 'executeGovernanceAction(uint256)':
            call_args = [rng.choice([42, 99, 100])]
        elif name == 'checkProposerDescription(address,string)':
            tagged_w0 = 0x2370726f706f7365723d30783131313132323232333333333434343435353535
            tagged_w1 = 0x3636363637373737383838383939393961416161 << 96
            proposer_addr = 0x111122223333444455556666777788889999aaaa
            call_args = rng.choice([
                [proposer_addr, 64, 4, 0x74657374 << 224],
                [proposer_addr, 64, 52, tagged_w0, tagged_w1],
                [0x2222, 64, 52, tagged_w0, tagged_w1],
                [1 << 160, 64, 4, 0x74657374 << 224],
            ])
        elif name == 'decodeSelectorAndTarget(bytes)':
            call_args = rng.choice([
                [32, 4, 0x12345678 << 224],
                [32, 36, 0xaabbccdd << 224, 0x00000042 << 224],
                [32, 36, (0xaabbccdd << 224) | 0x1111, 0x00000042 << 224],
            ])
        elif name == 'setRoleGrantDelay(uint64,uint32,uint32)':
            call_args = rng.choice([
                [1, 15, 7],
                [2, 25, 3],
                [1 << 64, 5, 10],
            ])
        elif name == 'computeMulDivPair(uint256,uint256,uint256)':
            call_args = rng.choice([
                [100, 200, 3],
                [(1 << 192) + 7, (1 << 128) + 9, (1 << 128) + 3],
                [1 << 255, 1 << 255, 1],
            ])
        elif name == 'inspectUnsafeMemoryAndTail(address[],uint256[],uint256)':
            call_args = rng.choice([
                [96, 192, 0, 2, 0x1111, 0x2222, 2, 100, 200],
                [96, 192, 1, 2, 0x1111, 0x2222, 2, 100, 200],
            ])
        elif name == 'getTargetFunctionRole(address,bytes4)':
            call_args = rng.choice([
                [0xdead0000, 0x11223340 << 224],
                [0xdead0000, (0x11223340 << 224) | 1],
                [1 << 160, 0x11223340 << 224],
            ])
        elif name == 'setSingleTargetFunctionRole(address,bytes4,uint64)':
            call_args = rng.choice([
                [0xdead0000, 0x11223340 << 224, 1],
                [0xdead0000, (0x11223340 << 224) | 1, 1],
                [0xdead0000, 0x11223340 << 224, 1 << 64],
            ])
        elif name == 'setTargetFunctionRole(address,bytes4[],uint64)':
            call_args = rng.choice([
                [0xdead0000, 96, 1, 2, 0x11223340 << 224, 0x11223341 << 224],
                [0xdead0000, 96, 1, 1, (0x11223340 << 224) | 1],
                [0xdead0000, 96, 1 << 64, 1, 0x11223340 << 224],
            ])
        elif name == 'decodeSelectorsAndRole(bytes)':
            call_args = rng.choice([
                [32, 96, 32, 1, 0x11223340 << 224],
                [32, 96, 32, 1, (0x11223340 << 224) | 1],
            ])
        elif name == 'canCall(address,address,bytes4)':
            call_args = rng.choice([
                [0xbeef0000, 0xdead0000, 0x11223340 << 224],
                [0xbeef0000, 0xdead0000, (0x11223340 << 224) | 1],
            ])
        elif name == 'checkCallPermission(address,address,bytes)':
            call_args = rng.choice([
                [0xbeef0000, 0xdead0000, 96, 4, 0x11223340 << 224],
                [0xbeef0000, int(account, 16), 96, 4, 0x11223340 << 224],
            ])
        elif name == 'configureMemberAndTarget(address,address,uint64,uint32,uint32,bool)':
            call_args = rng.choice([
                [0xdead0000, 0xbeef0000, 1, 0, 5, 0],
                [0xdead0001, 0xbeef0001, 2, 10, 15, 1],
                [0xdead0000, 0xbeef0000, 1, 0, 5, 2],
            ])
        elif name in ('namedReturnCopy(bytes)', 'namedReturnEarly(bytes,uint256)',
                      'sliceArgumentDigest(bytes,uint256,uint256)', 'bytesStructDigest(bytes)',
                      'parameterReassign(bytes)', 'localReassign(bytes,uint256)',
                      'namedResultAlias(bytes,uint256)', 'structMembers(bytes,uint256)'):
            call_args = rng.choice([c for c in _byte_buffer_calls() if c[0] == name])[1]
        elif name in ('echo(bytes)', 'echoCalldata(bytes,uint256)', 'check(bytes,bytes,bytes)',
                      'first(bytes)', 'digestSlice(bytes)', 'conditionalSlice(bytes,bytes,uint256)'):
            call_args = rng.choice([c for c in _stateless_byte_calls() if c[0] == name])[1]
        elif name == 'rotateFixed(uint256[4],uint64[2])':
            call_args = rng.choice(FIXED_ARRAY_ARGUMENTS)
        elif name in ROOT_PARAM_SIGNATURES:
            call_args = rng.choice([c for c in ROOT_PARAM_SIGNATURES[name]() if c[0] == name])[1]
        elif name == 'parseHexByte(bytes1,bytes)':
            call_args = rng.choice([
                [0x61 << 248, 64, 32, 0x66 << 248],
                [(0x61 << 248) | 1, 64, 32, 0x66 << 248],
                [0x61 << 248, 64, 32, (0x66 << 248) | 1],
            ])
        elif name == 'packAndSlice(bytes,bytes,uint256)':
            w31 = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f00
            w32 = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20
            call_args = rng.choice([
                [96, 128, 0x123400, 0, 0],
                [96, 160, 0xabcd00, 31, w31, 33, w32, 0xa5 << 248],
                [96, 160, 1, 32, w32, 31, w31],
                [96, 192, 2, 33, w32, 0xa5 << 248, 32, w32],
                [96, 160, 3, 31, w31, 33, w32, 0xa5 << 248],
                [96, 128, 3, 2, 0xaabb << 240, 1, 0xcc << 248],
            ])
        elif name == 'inspectCalldata((uint8,uint8,uint8,bytes,bool),uint256)':
            call_args = rng.choice([
                [64, 0, 3, 1, 2, 160, 1, 0],
                [64, 999, 7, 2, 1, 160, 0, 33, 0x11223344556677889900aabbccddeeff0011223344556677889900aabbccddee, 0xff << 248],
                [64, 1, 256, 1, 0, 160, 0, 0],
            ])
        elif name == 'inspectMemory((uint8,uint8,uint8,bytes,bool),bytes)':
            call_args = rng.choice([
                [64, 256, 4, 2, 1, 160, 1, 0, 0],
                [64, 288, 9, 3, 2, 160, 0, 4, 0xdeadbeef << 224, 2, 0xcafe << 240],
            ])
        elif name == 'decodeCalldata(bytes)':
            call_args = rng.choice([
                [32, 7 * 32, 32, 5, 2, 1, 160, 1, 0],
                [32, 8 * 32, 32, 6, 3, 2, 160, 0, 31, (0xab << 248) | (0xcd << 8)],
                [32, 7 * 32, 32, 1, 4, 0, 160, 0, 0],
            ])
        else:
            call_args = []
        calls.append((name, call_args))
    if args.dirty_mappings:
        calls = [('read()', []), ('read()', []), ('change(uint256)', [7]),
                 ('fail()', []), ('read()', [])] + calls[5:]
    sender_rng = random.Random(args.seed)
    transaction_senders = [senders[index] if index < len(senders) else sender_rng.choice(senders)
                           for index in range(len(calls))]
    if args.dirty_mappings:
        transaction_senders[:5] = [senders[0], senders[0], senders[-1], senders[-1], senders[-1]]
    transactions = [{'id': str(index), 'function': name.split('(')[0], 'args': args,
        'sender': transaction_senders[index], 'target': account, 'value': '0x0',
        'timestamp': 1000000100 + index, 'blockNumber': 2 + index,
        'data': '0x' + source['methodIdentifiers'][name] + ''.join(format(arg, '064x') for arg in args)}
        for index, (name, args) in enumerate(calls)]
    adapters = {'source': EVMAdapter(output / 'A', [source_code], initial_storage=initial_storage),
        'model': DenoteAdapter(output / 'B', driver, account, initial_storage=initial_storage, identity=identity,
                               immutables=immutables),
        'compiled': EVMAdapter(output / 'C', [compiled_code], initial_storage=initial_storage)}
    write_json(output / 'provenance.json', {
        'solcSha256': hashlib.sha256(solc_bin.read_bytes()).hexdigest(),
        'anvilVersion': command(['anvil', '--version']).strip(),
        'leanVersion': command(['lake', 'env', 'lean', '--version']).strip(),
        'sourceSha256': hashlib.sha256(source_text.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
        'variant': args.variant, 'seed': args.seed, 'transactionCount': args.transactions,
        'changePrefix': args.change_prefix, 'argumentBits': args.argument_bits, 'senderCount': args.senders, 'dirtyMappings': args.dirty_mappings,
        'evmVersion': evm_version, 'optimizerRuns': optimizer_runs})
    result = replay_three_routes(transactions, adapters)
    identity.verify()
    write_json(output / 'campaign.json', {'seed': args.seed, 'transactions': transactions, **result})
    if args.dirty_mappings and not result['divergences']:
        # Guarantee both bool normalization cases actually executed before accepting coverage.
        rows = result['observations']['source']
        for index, expected in ((0, 1), (1, 0)):
            row = rows[index]
            if row['status'] != 'ok' or len(row['data']) != 258 or int(row['data'][66:130], 16) != expected:
                raise HarnessError('dirty mapping prefix did not observe the required bool values')
    if result['divergences']:
        reduced = shrink_sequence(transactions,
            lambda candidate: replay_three_routes(candidate, adapters)['divergences'],
            max_attempts=args.shrink_attempts)
        write_json(output / 'reduced.json', reduced)
        raise HarnessError(f"stateful A/B/C divergence: {output / 'campaign.json'}")
    print(f'{args.transactions} real A/B/C transactions agree; discovery and replay: {output}')


if __name__ == '__main__':
    main()
