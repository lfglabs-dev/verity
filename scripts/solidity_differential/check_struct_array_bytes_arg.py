"""Arrays of structs with `bytes` members, as members of a struct, ABI-encoded whole (an `abi.encode`
argument, a typed external call argument) and decoded with `abi.decode` from memory, through source
EVM, Denote and compiled model, on the four solc pipelines.

The fixture (`StructArrayBytesArgSequence.sol`) holds a struct `Batch` (a `uint256`, an array of
`Entry` structs with `address`, `enum`, `uint96` and `bytes` members, an `address` and a `bytes`)
and a struct `Envelope` holding one. Calldata `Batch` and `Envelope` parameters have their entries
encoded with `abi.encode` (alone, between static and dynamic members, beside a second such array,
through the nested struct, hashed) and passed to a typed external call (a statement, `try {}
catch {}`, an internal helper, named arguments, through the nested struct). A `Batch` is also
decoded with `abi.decode` from a `bytes memory` buffer, then counted, encoded again or passed on.

The callees are real contracts: the recording reply responders (`RecordingReplyResponder.sol` on the
EVM side, `recording-reply-responder-v1` in Denote) that accept every call or revert with a
configured reply, and record the call count, the calldata size and its first four words; plus an
account without code (a typed call to it reverts before the call, outside `try`).

Calldata covers empty, single and multi-element arrays, `bytes` members of 0 to 100 bytes, every
sink, and the encodings a canonical encoder never writes: elements aliased, reversed and rotated,
offsets that point into the offset words themselves, negative and sign-bit offsets, offsets at and
past the end of the calldata, an element count that lies, element and member lengths at and past
`2^64 - 1`, dirty `address`, `enum` and `uint96` words, dirty padding, a struct whose array offset
or `bytes` offset points back at its own head, and (decoded from memory) offsets and lengths that
make solc panic with `0x41` instead of reverting. Every transaction carries what solc must answer for
it (status, return data), from an independent model of solc's calldata and memory decoders, of the
fixture and of the callees, and the final state of every touched slot is compared with the model's,
so agreement is never vacuous; the plan must meet every outcome of every root and every encoding
above.

The campaign runs A/B/C on word-aligned calldata and A/C on raw calldata. `--negative-control`
replaces the compiled route with solc's bytecode for the fixture with the arguments of `encodePair`
reordered, which must diverge.
"""
import copy
import random
import sys
from pathlib import Path

from eth_abi import encode
from eth_utils import keccak

from . import two_route_campaign as t
from .check_bool_bytes_call import ERROR_PAYLOAD, FAIL, RESPONDER, helper, reply_words
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/StructArrayBytesArgSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructArrayBytesArgSequenceModel.lean')
CONTRACT = 'StructArrayBytesArgFixture'
MINIMUM_TRANSACTIONS = 480
MUTANT = ('abi.encode(first.entries, second.nonce, second.entries)',
          'abi.encode(second.entries, second.nonce, first.entries)')
MOD = 2 ** 256
MAX64 = 2 ** 64 - 1
# solc panics (`0x41`) instead of reverting when an allocation would pass `2^64 - 1`: an array of
# `32 * length + 32` bytes, a `bytes` of `length` rounded up plus a word, from a free pointer of
# at least 128. The thresholds below are where the allocation fails whatever the free pointer is;
# a plan keeps its lengths out of the few words under them, where the free pointer decides.
ARRAY_PANIC_LENGTH = 2 ** 59
BYTES_PANIC_LENGTH = MAX64 - 63
PANIC_41 = bytes.fromhex('4e487b71') + (0x41).to_bytes(32, 'big')
ENTRY = '(address,uint8,uint96,bytes)'
BATCH = f'(uint256,{ENTRY}[],address,bytes)'
ENVELOPE = f'(uint256,{BATCH})'
TAKE = f'take({ENTRY}[])'
TAKE_AROUND = f'takeAround(uint256,{ENTRY}[],address,bytes)'
# (name, reply, flags) of every sink, in deployment order.
TARGETS = [
    ('accept-a', b'', 0),
    ('accept-data', bytes(range(40)), 0),
    ('refuse-reason', ERROR_PAYLOAD, FAIL),
    ('refuse-empty', b'', FAIL),
]
SIGNATURES = {
    'setSink': ('setSink(address)', ['address']),
    'encodeEntries': (f'encodeEntries({BATCH})', ['batch']),
    'encodeAround': (f'encodeAround({BATCH})', ['batch']),
    'encodePair': (f'encodePair({BATCH},{BATCH})', ['batch', 'batch']),
    'encodeNested': (f'encodeNested({ENVELOPE})', ['envelope']),
    'digestEntries': (f'digestEntries({BATCH})', ['batch']),
    'countEntries': (f'countEntries({BATCH})', ['batch']),
    'countNested': (f'countNested({ENVELOPE})', ['envelope']),
    'submit': (f'submit({BATCH})', ['batch']),
    'submitAround': (f'submitAround({BATCH})', ['batch']),
    'trySubmit': (f'trySubmit({BATCH})', ['batch']),
    'submitNested': (f'submitNested({ENVELOPE})', ['envelope']),
    'submitVia': (f'submitVia({BATCH})', ['batch']),
    'decodeEncode': ('decodeEncode(bytes)', ['bytes']),
    'decodeAround': ('decodeAround(bytes)', ['bytes']),
    'decodeCount': ('decodeCount(bytes)', ['bytes']),
    'decodeSubmit': ('decodeSubmit(bytes)', ['bytes']),
    'read': ('read()', []),
}
# The roots as the model driver lists them (a struct by its source name), for `driver_functions`.
SOURCE_NAMES = {'batch': 'Batch', 'envelope': 'Envelope', 'address': 'address', 'bytes': 'bytes'}
SOURCE_SIGNATURES = {f'{name}({", ".join(SOURCE_NAMES[kind] for kind in kinds)})': signature
                     for name, (signature, kinds) in SIGNATURES.items()}
# What every root must meet in a plan (outcome kinds of the model).
CALLDATA_OUTCOMES = {'ok', 'decode', 'tail', 'dirty-address'}
CALL_OUTCOMES = CALLDATA_OUTCOMES | {'refused', 'no-code'}
REQUIRED = {
    'setSink': {'ok', 'decode'},
    'encodeEntries': CALLDATA_OUTCOMES | {'bad-enum', 'narrow'},
    'encodeAround': CALLDATA_OUTCOMES,
    'encodePair': CALLDATA_OUTCOMES,
    'encodeNested': CALLDATA_OUTCOMES,
    'digestEntries': CALLDATA_OUTCOMES,
    'countEntries': {'ok', 'decode', 'tail'},
    'countNested': {'ok', 'decode', 'tail'},
    'submit': CALL_OUTCOMES | {'bad-enum', 'narrow'},
    'submitAround': CALL_OUTCOMES,
    'trySubmit': CALLDATA_OUTCOMES | {'caught', 'no-code'},
    'submitNested': CALL_OUTCOMES,
    'submitVia': CALL_OUTCOMES,
    'decodeEncode': {'ok', 'decode', 'dirty-address', 'bad-enum', 'narrow', 'panic-41'},
    'decodeAround': {'ok', 'decode', 'dirty-address', 'panic-41'},
    'decodeCount': {'ok', 'decode', 'panic-41'},
    'decodeSubmit': {'ok', 'decode', 'refused', 'panic-41'},
    'read': {'ok'},
}
# Encodings a plan writes and a call that succeeds must carry (see `exotic`).
VALID_SHAPES = {'canonical', 'alias', 'reversed', 'rotated', 'self-offset', 'negative-offset',
                'sign-bit-offset', 'length-exact', 'dirty-padding', 'empty', 'bounds'}
REJECTED_SHAPES = {'offset-at-end', 'offset-past-end', 'count-huge', 'length-max', 'length-past-end',
                   'dirty-account', 'bad-mode', 'bad-amount', 'count-lies', 'array-offset-back',
                   'memo-offset-back', 'struct-offset-huge', 'struct-short', 'allocation'}
RAW_SHAPES = {'truncated-padding', 'trailing', 'truncated'}


def selector(signature):
    return keccak(text=signature)[:4]


def w256(value):
    return (value % MOD).to_bytes(32, 'big')


def u(value):
    return value % MOD


def signed(value):
    value = u(value)
    return value - MOD if value >= 2 ** 255 else value


def slt(a, b):
    return signed(a) < signed(b)


def sgt(a, b):
    return signed(a) > signed(b)


def hex_address(value):
    return '0x' + format(value, '040x')


class Revert(Exception):
    def __init__(self, data=b'', kind='empty'):
        super().__init__(kind)
        self.data, self.kind = data, kind


class Result:
    """What solc must answer for one call: status, return data and the kind of outcome."""

    def __init__(self, status='ok', data=b'', kind='ok'):
        self.status, self.data, self.kind = status, data, kind

    def pinned(self):
        return {'status': self.status, 'data': '0x' + self.data.hex(), 'kind': self.kind, 'events': []}


# --- solc's calldata decoder, as the generated code reads calldata ---------------------------

def load(calldata, position):
    """`calldataload(position)`: zero past the end."""
    position = u(position)
    if position >= len(calldata):
        return 0
    return int.from_bytes(calldata[position:position + 32].ljust(32, b'\0'), 'big')


def bytes_at(calldata, position, length):
    position = u(position)
    if position >= len(calldata):
        return bytes(length)
    return calldata[position:position + length].ljust(length, b'\0')


def root_struct(calldata, head, words):
    """`abi_decode_t_struct_calldata_ptr` of a dynamic struct root parameter: the offset is bounded
    by `2^64 - 1` and the head must fit."""
    if head > MAX64:
        raise Revert(kind='decode')
    start = 4 + head
    if slt(len(calldata) - start, 32 * words):
        raise Revert(kind='decode')
    return start


def root_bytes_memory(calldata, head):
    """A `bytes memory` root parameter: offset, length word, then the eager allocation (a length
    past `2^64 - 1`, or one that cannot be allocated, panics before the payload is checked)."""
    if head > MAX64:
        raise Revert(kind='decode')
    offset = 4 + head
    if not offset + 31 < len(calldata):
        raise Revert(kind='decode')
    length = load(calldata, offset)
    if length >= BYTES_PANIC_LENGTH:
        raise Revert(PANIC_41, 'panic-41')
    if offset + 32 + length > len(calldata):
        raise Revert(kind='decode')
    return calldata[offset + 32:offset + 32 + length]


def decode(calldata, types):
    """The root parameters as solc's ABI decoder reads them: an address, the position of a calldata
    struct, the buffer of a `bytes memory`; `Revert` where it rejects the calldata."""
    if slt(len(calldata) - 4, 32 * len(types)):
        raise Revert(kind='decode')
    params = []
    for index, kind in enumerate(types):
        head = load(calldata, 4 + 32 * index)
        if kind == 'address':
            if head >> 160:
                raise Revert(kind='decode')
            params.append(head)
        elif kind == 'batch':
            params.append(root_struct(calldata, head, 4))
        elif kind == 'envelope':
            params.append(root_struct(calldata, head, 2))
        else:
            params.append(root_bytes_memory(calldata, head))
    return params


def tail_head(calldata, base, word):
    """`access_calldata_tail`'s offset check of the head word `word` of the struct at `base`: the
    absolute position it points at (the offset is signed, so it may point backwards)."""
    relative = load(calldata, base + 32 * word)
    if not slt(relative, len(calldata) - base - 31):
        raise Revert(kind='tail')
    return u(base + relative)


def array_head(calldata, base, word):
    """The array member `word` of the struct at `base`: `(data, length)` of its elements (one head
    word each), after the checks of `staticArrayHead`."""
    address = tail_head(calldata, base, word)
    length = load(calldata, address)
    if length > MAX64:
        raise Revert(kind='tail')
    data = u(address + 32)
    if sgt(data, len(calldata) - 32 * length):
        raise Revert(kind='tail')
    return data, length


def bytes_member(calldata, base, word):
    """The `bytes` member `word` of the struct at `base`."""
    address = tail_head(calldata, base, word)
    length = load(calldata, address)
    if length > MAX64:
        raise Revert(kind='tail')
    data = u(address + 32)
    if sgt(data, len(calldata) - length):
        raise Revert(kind='tail')
    return bytes_at(calldata, data, length)


def entry_at(calldata, data, index):
    """Element `index` of an array whose elements start at `data`: `calldata_access_t_struct`'s
    signed offset check, then every member read and validated in order."""
    relative = load(calldata, data + 32 * index)
    if not slt(relative, len(calldata) - data - (32 * 4 - 1)):
        raise Revert(kind='tail')
    base = u(data + relative)
    account = load(calldata, base)
    if account >> 160:
        raise Revert(kind='dirty-address')
    mode = load(calldata, base + 32)
    if mode >= 3:
        raise Revert(kind='bad-enum')
    amount = load(calldata, base + 64)
    if amount >> 96:
        raise Revert(kind='narrow')
    return (hex_address(account), mode, amount, bytes_member(calldata, base, 3))


def entries_of(calldata, batch):
    data, length = array_head(calldata, batch, 1)
    return [entry_at(calldata, data, i) for i in range(length)]


def owner_of(calldata, batch):
    value = load(calldata, batch + 64)
    if value >> 160:
        raise Revert(kind='dirty-address')
    return hex_address(value)


def nested_batch(calldata, envelope):
    """`envelope.batch`: `nestedStructCalldataHead`'s signed offset check."""
    relative = load(calldata, envelope + 32)
    if not slt(relative, len(calldata) - envelope - (32 * 4 - 1)):
        raise Revert(kind='tail')
    return u(envelope + relative)


# --- solc's memory decoder: `abi.decode(payload, (Batch))` -----------------------------------

def decode_batch_memory(payload):
    """`abi_decode_t_struct_Batch_memory_ptr_fromMemory` over the buffer `payload`: 64-bit offsets
    (never backwards), signed remaining-size checks, eager allocations that panic (`0x41`) before
    the truncation of their payload is considered, and a zero-byte revert for everything else."""
    end = len(payload)

    def mload(position):
        return int.from_bytes(payload[position:position + 32].ljust(32, b'\0'), 'big')

    def bytes_at_offset(base, word):
        offset = mload(base + 32 * word)
        if offset > MAX64:
            raise Revert(kind='decode')
        header = base + offset
        if not header + 31 < end:
            raise Revert(kind='decode')
        length = mload(header)
        if length >= BYTES_PANIC_LENGTH:
            raise Revert(PANIC_41, 'panic-41')
        if header + 32 + length > end:
            raise Revert(kind='decode')
        return payload[header + 32:header + 32 + length]

    if end < 32:
        raise Revert(kind='decode')
    offset = mload(0)
    if offset > MAX64:
        raise Revert(kind='decode')
    head = offset
    if end - head < 32 * 4:
        raise Revert(kind='decode')
    nonce = mload(head)
    array_offset = mload(head + 32)
    if array_offset > MAX64:
        raise Revert(kind='decode')
    header = head + array_offset
    if not header + 31 < end:
        raise Revert(kind='decode')
    length = mload(header)
    if length >= ARRAY_PANIC_LENGTH:
        raise Revert(PANIC_41, 'panic-41')
    data = header + 32
    if data + 32 * length > end:
        raise Revert(kind='decode')
    entries = []
    for i in range(length):
        inner = mload(data + 32 * i)
        if inner > MAX64:
            raise Revert(kind='decode')
        source = data + inner
        if end - source < 32 * 4:
            raise Revert(kind='decode')
        account = mload(source)
        if account >> 160:
            raise Revert(kind='dirty-address')
        mode = mload(source + 32)
        if mode >= 3:
            raise Revert(kind='bad-enum')
        amount = mload(source + 64)
        if amount >> 96:
            raise Revert(kind='narrow')
        entries.append((hex_address(account), mode, amount, bytes_at_offset(source, 3)))
    owner = mload(head + 64)
    if owner >> 160:
        raise Revert(kind='dirty-address')
    memo = bytes_at_offset(head, 3)
    return nonce, entries, hex_address(owner), memo


class Model:
    """An independent model of the fixture and its callees. `run` returns the `Result` of one call
    and applies its effects when it succeeds."""

    def __init__(self, fixture, accounts):
        self.fixture = int(fixture, 16)
        self.behaviour = {int(account, 16): (flags, reply)
                          for account, (_, reply, flags) in zip(accounts, TARGETS, strict=True)}
        self.sink, self.taken, self.refused = 0, 0, 0
        self.recorded = {account: [0] * 7 for account in self.behaviour}
        self.seen = {'refused': False, 'long': False, 'caught': False}

    def state(self):
        return copy.deepcopy((self.sink, self.taken, self.refused, self.recorded))

    def run(self, name, calldata):
        saved = self.state()
        try:
            data, kind = getattr(self, f'do_{name}')(calldata, decode(calldata, SIGNATURES[name][1]))
        except Revert as revert:
            self.sink, self.taken, self.refused, self.recorded = saved
            return Result('revert', revert.data, revert.kind)
        return Result('ok', data, kind)

    def call_sink(self, outgoing, caught=False):
        """`sink.f(..)` with the calldata `outgoing`: the code-existence check (before the call, so
        never caught), then the callee. Returns whether the call succeeded; a failure that is not
        caught is bubbled."""
        behaviour = self.behaviour.get(self.sink)
        if behaviour is None:
            raise Revert(b'', 'no-code')
        flags, reply = behaviour
        if flags & FAIL:
            self.seen['refused'] = True
            if caught:
                return False
            raise Revert(reply, 'refused')
        padded_out = outgoing.ljust(128, b'\0')
        self.recorded[self.sink] = [self.recorded[self.sink][0] + 1, len(outgoing), *(
            int.from_bytes(padded_out[32 * k:32 * k + 32], 'big') for k in range(4)), 0]
        self.seen['long'] = self.seen['long'] or len(outgoing) >= 4 + 32 * 8
        return True

    def do_setSink(self, calldata, params):
        self.sink = params[0]
        return b'', 'ok'

    @staticmethod
    def entries_value(entries):
        return [list(entry) for entry in entries]

    def do_encodeEntries(self, calldata, params):
        entries = entries_of(calldata, params[0])
        return encode(['bytes'], [encode([ENTRY + '[]'], [entries])]), 'ok'

    def around(self, calldata, batch):
        nonce = load(calldata, batch)
        entries = entries_of(calldata, batch)
        owner = owner_of(calldata, batch)
        memo = bytes_member(calldata, batch, 3)
        return nonce, entries, owner, memo

    def do_encodeAround(self, calldata, params):
        nonce, entries, owner, memo = self.around(calldata, params[0])
        inner = encode(['uint256', ENTRY + '[]', 'address', 'bytes'], [nonce, entries, owner, memo])
        return encode(['bytes'], [inner]), 'ok'

    def do_encodePair(self, calldata, params):
        first, second = params
        first_entries = entries_of(calldata, first)
        nonce = load(calldata, second)
        second_entries = entries_of(calldata, second)
        inner = encode([ENTRY + '[]', 'uint256', ENTRY + '[]'], [first_entries, nonce, second_entries])
        return encode(['bytes'], [inner]), 'ok'

    def do_encodeNested(self, calldata, params):
        envelope = params[0]
        tag = load(calldata, envelope)
        entries = entries_of(calldata, nested_batch(calldata, envelope))
        inner = encode(['uint256', ENTRY + '[]'], [tag, entries])
        return encode(['bytes'], [inner]), 'ok'

    def do_digestEntries(self, calldata, params):
        entries = entries_of(calldata, params[0])
        return keccak(encode([ENTRY + '[]'], [entries])), 'ok'

    def do_countEntries(self, calldata, params):
        return w256(array_head(calldata, params[0], 1)[1]), 'ok'

    def do_countNested(self, calldata, params):
        batch = nested_batch(calldata, params[0])
        return w256(array_head(calldata, batch, 1)[1]), 'ok'

    def take(self, entries):
        return selector(TAKE) + encode([ENTRY + '[]'], [entries])

    def take_around(self, nonce, entries, owner, memo):
        return selector(TAKE_AROUND) + encode(['uint256', ENTRY + '[]', 'address', 'bytes'],
                                              [nonce, entries, owner, memo])

    def do_submit(self, calldata, params):
        entries = entries_of(calldata, params[0])
        self.call_sink(self.take(entries))
        self.taken += 1
        return b'', 'ok'

    def do_submitAround(self, calldata, params):
        nonce, entries, owner, memo = self.around(calldata, params[0])
        self.call_sink(self.take_around(nonce, entries, owner, memo))
        self.taken += len(entries)
        return b'', 'ok'

    def do_trySubmit(self, calldata, params):
        entries = entries_of(calldata, params[0])
        if self.call_sink(self.take(entries), caught=True):
            self.taken += 1
            return w256(1), 'ok'
        self.refused += 1
        self.seen['caught'] = True
        return w256(0), 'caught'

    def do_submitNested(self, calldata, params):
        envelope = params[0]
        tag = load(calldata, envelope)
        batch = nested_batch(calldata, envelope)
        entries = entries_of(calldata, batch)
        owner = owner_of(calldata, batch)
        memo = bytes_member(calldata, batch, 3)
        self.call_sink(self.take_around(tag, entries, owner, memo))
        return b'', 'ok'

    def do_submitVia(self, calldata, params):
        entries = entries_of(calldata, params[0])
        self.call_sink(self.take(entries))
        self.taken += 2
        return b'', 'ok'

    def do_decodeEncode(self, calldata, params):
        _, entries, _, _ = decode_batch_memory(params[0])
        return encode(['bytes'], [encode([ENTRY + '[]'], [entries])]), 'ok'

    def do_decodeAround(self, calldata, params):
        nonce, entries, owner, memo = decode_batch_memory(params[0])
        inner = encode(['uint256', ENTRY + '[]', 'address', 'bytes'], [nonce, entries, owner, memo])
        return encode(['bytes'], [inner]), 'ok'

    def do_decodeCount(self, calldata, params):
        _, entries, _, memo = decode_batch_memory(params[0])
        return w256(len(entries) * 1000 + len(memo)), 'ok'

    def do_decodeSubmit(self, calldata, params):
        _, entries, _, _ = decode_batch_memory(params[0])
        self.call_sink(self.take(entries))
        self.taken += len(entries)
        return b'', 'ok'

    def do_read(self, calldata, params):
        return encode(['address', 'uint256', 'uint256'],
                      [hex_address(self.sink), self.taken, self.refused]), 'ok'

    def final_storage(self, fixture, accounts):
        """`[account, slot, value]` of every slot the model knows, as hex."""
        rows = {(fixture.lower(), w256(0).hex()): self.sink,
                (fixture.lower(), w256(1).hex()): self.taken,
                (fixture.lower(), w256(2).hex()): self.refused}
        for account, (_, reply, flags) in zip(accounts, TARGETS, strict=True):
            config = (flags, len(reply), *reply_words(reply))
            record = self.recorded[int(account, 16)]
            for slot, value in enumerate((*config, *record)):
                rows[(account.lower(), w256(slot).hex())] = value
        return [[account, '0x' + slot, '0x' + w256(value).hex()]
                for (account, slot), value in rows.items()]


# --- calldata as a campaign writes it ------------------------------------------------------

class Tail:
    """A dynamic argument's encoding, as written, and the shapes it carries."""

    def __init__(self, data, tags=()):
        self.data, self.tags = data, tuple(tags)


class End:
    """An element offset relative to the end of the array tail."""

    def __init__(self, delta):
        self.delta = delta


def blob(data, length=None, padding=None, tags=()):
    """A `bytes` tail: the length word, the data and its padding (zero by default)."""
    pad = bytes(-len(data) % 32) if padding is None else padding
    return Tail(w256(len(data) if length is None else length) + data + pad, tags)


def entry(account, mode, amount, data, *, data_offset=None, length=None, padding=None):
    """One element: four head words (the `bytes` offset is relative to the element), the `bytes`
    tail after them."""
    tail = blob(data, length, padding).data
    return (w256(account) + w256(mode) + w256(amount)
            + w256(128 if data_offset is None else data_offset) + tail)


def entries(blobs, offsets=None, count=None, tags=('canonical',)):
    """An array tail: the count word, one offset word per element slot (relative to the first
    offset word), then the elements. `End(d)` is `d` past the end of the array tail."""
    sizes = [len(b) for b in blobs]
    if offsets is None:
        offsets = [32 * len(blobs) + sum(sizes[:k]) for k in range(len(blobs))]
    total = 32 * len(offsets) + sum(sizes)
    resolved = [total + o.delta if isinstance(o, End) else o for o in offsets]
    return Tail(w256(len(offsets) if count is None else count)
                + b''.join(w256(o) for o in resolved) + b''.join(blobs), tags)


def batch(nonce, array, owner, memo, *, array_offset=None, memo_offset=None, tags=()):
    """A `Batch`: four head words, then the entries tail and the memo tail."""
    array_offset = 128 if array_offset is None else array_offset
    memo_offset = 128 + len(array.data) if memo_offset is None else memo_offset
    return Tail(w256(nonce) + w256(array_offset) + w256(owner) + w256(memo_offset)
                + array.data + memo.data, (*tags, *array.tags, *memo.tags))


def envelope(tag, inner, *, offset=None, tags=()):
    return Tail(w256(tag) + w256(64 if offset is None else offset) + inner.data,
                (*tags, *inner.tags))


def payload(inner, offset=32):
    """The `bytes` that `abi.decode(_, (Batch))` reads: the struct's offset, then the struct."""
    return Tail(w256(offset) + inner.data, inner.tags)


def build(signature, arguments, trailing=b''):
    head, tail = [], b''
    for argument in arguments:
        if isinstance(argument, Tail):
            head.append(w256(32 * len(arguments) + len(tail)))
            tail += argument.data
        elif isinstance(argument, bytes):
            assert len(argument) == 32
            head.append(argument)
        else:
            head.append(w256(argument))
    return selector(signature) + b''.join(head) + tail + trailing


def exotic_entries(a, b, c):
    """The `Entry[]` tails no canonical encoder writes, over the elements `a`, `b`, `c` (each a
    `(account, data)`), with the tags of the shapes they carry."""
    ea = entry(a[0], 1, 5, a[1])
    eb = entry(b[0], 2, 2 ** 96 - 1, b[1])
    ec = entry(c[0], 0, 0, c[1])
    sizes = [len(ea), len(eb), len(ec)]

    def at(slots, k):
        return 32 * slots + sum(sizes[:k])

    def shaped(tag, blobs, offsets, count=None):
        return entries(blobs, offsets, count, tags=(tag,))

    return [
        shaped('alias', [ea], [at(2, 0), at(2, 0)]),
        shaped('alias', [ea, eb], [at(3, 0), at(3, 1), at(3, 0)]),
        shaped('reversed', [ea, eb], [at(2, 1), at(2, 0)]),
        shaped('rotated', [ea, eb, ec], [at(3, 1), at(3, 2), at(3, 0)]),
        shaped('self-offset', [ea], [0]),
        shaped('self-offset', [ea, eb], [at(2, 0), 0]),
        # Two elements whose heads are the array's own first four words: the account is the offset
        # `0`, the enum the second offset `0`, the amount `5` and the `bytes` offset `128`.
        shaped('self-offset', [w256(3) + b'abc'.ljust(32, b'\0')], [0, 0, 5, 128], count=2),
        shaped('negative-offset', [ea], [-32]),
        shaped('negative-offset', [ea, eb], [at(2, 0), -64]),
        shaped('sign-bit-offset', [ea], [2 ** 255]),
        shaped('sign-bit-offset', [ea], [2 ** 255 + 32]),
        shaped('offset-past-end', [ea], [2 ** 64]),
        shaped('offset-past-end', [ea], [MAX64]),
        shaped('offset-past-end', [ea], [End(32)]),
        shaped('offset-at-end', [ea], [End(-96)]),
        shaped('offset-at-end', [ea], [End(-127)]),
        shaped('offset-at-end', [ea, eb], [at(2, 0), End(0)]),
        shaped('count-lies', [ea], [at(1, 0)], count=2),
        shaped('count-lies', [ea, eb], [at(2, 0), at(2, 1)], count=3),
        shaped('count-lies', [ea, eb], [at(2, 0), at(2, 1)], count=1),
        shaped('count-huge', [ea], [at(1, 0)], count=2 ** 64),
        shaped('count-huge', [ea], [at(1, 0)], count=MAX64),
        shaped('count-huge', [ea], [at(1, 0)], count=ARRAY_PANIC_LENGTH),
        shaped('count-huge', [ea], [at(1, 0)], count=ARRAY_PANIC_LENGTH // 2),
        shaped('dirty-account', [entry(2 ** 160, 0, 0, a[1])], None),
        shaped('dirty-account', [ea, entry(2 ** 255 + a[0], 0, 0, b[1])], None),
        shaped('bad-mode', [entry(a[0], 3, 0, a[1])], None),
        shaped('bad-mode', [ea, entry(b[0], 2 ** 255, 0, b[1])], None),
        shaped('bad-amount', [entry(a[0], 0, 2 ** 96, a[1])], None),
        shaped('bad-amount', [eb, entry(c[0], 1, 2 ** 255, c[1])], None),
        shaped('bounds', [entry(a[0], 2, 2 ** 96 - 1, a[1]), entry(2 ** 160 - 1, 0, 0, b[1])], None),
        shaped('offset-past-end', [entry(a[0], 1, 1, a[1], data_offset=2 ** 64)], None),
        shaped('offset-past-end', [entry(a[0], 1, 1, a[1], data_offset=MAX64)], None),
        shaped('offset-at-end', [entry(a[0], 1, 1, a[1], data_offset=len(ea) - 31)], None),
        shaped('negative-offset', [ea, entry(b[0], 1, 1, b[1], data_offset=-128)], None),
        shaped('sign-bit-offset', [entry(a[0], 1, 1, a[1], data_offset=2 ** 255)], None),
        shaped('self-offset', [entry(a[0], 1, 1, a[1], data_offset=0)], None),
        shaped('length-max', [entry(a[0], 0, 0, b'', length=MAX64)], None),
        shaped('length-max', [entry(a[0], 0, 0, b'', length=2 ** 64)], None),
        shaped('length-max', [ea, entry(b[0], 0, 0, b'', length=2 ** 255)], None),
        shaped('length-past-end', [eb, entry(c[0], 0, 0, b'abc', length=33)], None),
        shaped('length-exact', [eb, entry(c[0], 0, 0, b'abc', length=32)], None),
        shaped('length-exact', [entry(a[0], 0, 0, b'abc', length=64), ec], None),
        shaped('dirty-padding', [entry(a[0], 1, 1, b'abc', padding=b'\xff' * 29)], None),
        shaped('dirty-padding', [ea, entry(b[0], 1, 1, b'x' * 33, padding=b'\x99' * 31), ec], None),
        shaped('empty', [entry(a[0], 0, 0, b''), entry(b[0], 0, 0, b'')], None),
    ]


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = t.Plan(target, len(accounts), aligned)
    model = Model(target, accounts)
    pool = [int(a, 16) for a in accounts] + [int(t.EMPTY, 16)]

    def call(name, *arguments, trailing=b'', tags=()):
        data = build(SIGNATURES[name][0], arguments, trailing)
        result = model.run(name, data)
        entry_ = built.raw(name, data)
        entry_['expect'] = result.pinned()
        entry_['tags'] = sorted({*tags, *(tag for a in arguments if isinstance(a, Tail) for tag in a.tags)})
        return result

    def elements(items):
        return [entry(account, mode, amount, data) for account, mode, amount, data in items]

    def array_of(items):
        return entries(elements(items))

    def whole(nonce, items, owner, memo):
        return batch(nonce, array_of(items), owner, blob(memo))

    a, b, c = (pool[0], b'first-element'), (pool[1], b'second' * 7), (pool[2], bytes(range(40)))
    ITEM_SETS = [
        [],
        [(pool[0], 0, 0, b'')],
        [(pool[0], 2, 2 ** 96 - 1, b'\xab' * 31), (pool[2], 1, 1, b'\xcd' * 32)],
        [(pool[3], 0, 5, b'\x12' * 33), (pool[1], 1, 6, bytes(range(64))), (pool[0], 2, 9, b'\x00\x01\x02\x03')],
        [(2 ** 160 - 1, 1, 0, b'\xff\x00\x01\x02'), (pool[2], 0, 3, b'\x05' * 5)],
        [(pool[0], 1, 1, bytes(range(100))), (pool[1], 2, 2, b''), (pool[2], 0, 3, b'\x7f' * 4), (pool[3], 1, 4, b'z')],
    ]
    MEMOS = [b'', b'memo', bytes(range(32)), bytes(range(33))]
    OWNER = pool[2]

    def memory(inner, offset=32):
        """A `bytes memory` argument holding `inner` as `abi.decode(_, (Batch))` reads it."""
        wrapped = payload(inner, offset)
        return blob(wrapped.data, tags=wrapped.tags)

    def raw_call(name, data, tags):
        entry_ = built.raw(name, data)
        entry_['expect'] = model.run(name, data).pinned()
        entry_['tags'] = sorted(tags)

    exotics = exotic_entries(a, b, c)
    call('setSink', pool[0])
    # Canonical encodings through every root; the callee alternates between the two that accept.
    for index, items in enumerate(ITEM_SETS):
        nonce, memo = 100 + index, MEMOS[index % len(MEMOS)]
        whole_batch = whole(nonce, items, OWNER, memo)
        other = whole(7 + index, ITEM_SETS[(index + 1) % len(ITEM_SETS)][::-1], pool[1], b'other')
        call('setSink', pool[index % 2])
        for name in ('submit', 'submitAround', 'trySubmit', 'submitVia'):
            call(name, whole_batch)
        call('submitNested', envelope(nonce, whole_batch))
        call('decodeSubmit', memory(whole_batch))
        call('encodeEntries', whole_batch)
        call('encodeAround', whole_batch)
        call('encodePair', whole_batch, other)
        call('encodeNested', envelope(nonce, whole_batch))
        call('digestEntries', whole_batch)
        call('countEntries', whole_batch)
        call('countNested', envelope(nonce, whole_batch))
        for name in ('decodeEncode', 'decodeAround', 'decodeCount'):
            call(name, memory(whole_batch))
    # Every callee: accepting, refusing with and without a reason, and the call that cannot be made.
    sample = whole(3, ITEM_SETS[3], OWNER, b'm')
    for sink in pool:
        call('setSink', sink)
        call('submit', sample)
        call('trySubmit', sample)
        call('decodeSubmit', memory(sample))
        if sink in pool[2:]:
            call('submitAround', sample)
            call('submitNested', envelope(3, sample))
            call('submitVia', sample)
    call('read')
    # The encodings no canonical encoder writes, through the roots that read the array.
    typed = ('submit', 'trySubmit', 'submitAround', 'submitVia')
    decoders = ('decodeEncode', 'decodeAround', 'decodeCount', 'decodeSubmit')
    for number, tail in enumerate(exotics):
        malformed = batch(5, tail, OWNER, blob(b'memo'))
        call('encodeEntries', malformed)
        call(decoders[number % 4], memory(malformed))
        if number % 3 == 0:
            call('setSink', pool[number // 3 % 2])
            call(typed[number // 3 % 4], malformed)
    # The struct's own offsets: the array and the memo, then the nested struct.
    good = array_of(ITEM_SETS[3])
    memo = blob(b'memo-bytes')
    after = 128 + len(good.data) + len(memo.data)
    for tag, options, roots in (
            [('array-offset-back', dict(array_offset=o), ('encodeEntries', 'countEntries', 'submit'))
             for o in (0, 2 ** 255, 2 ** 64, after)]
            + [('memo-offset-back', dict(memo_offset=o), ('encodeAround', 'submitAround', 'decodeAround'))
               for o in (0, 2 ** 255, 2 ** 64, after)]):
        malformed = batch(1, good, OWNER, memo, tags=(tag,), **options)
        for name in roots:
            call(name, memory(malformed) if name.startswith('decode') else malformed)
        call('encodeNested', envelope(1, malformed))
        call('decodeEncode', memory(malformed))
    # A dirty owner, and a dirty root address.
    call('encodeAround', batch(1, good, OWNER | 1 << 160, memo, tags=('dirty-account',)))
    call('submitAround', batch(1, good, OWNER | 1 << 255, memo, tags=('dirty-account',)))
    call('decodeAround', memory(batch(1, good, OWNER | 1 << 160, memo, tags=('dirty-account',))))
    call('setSink', 2 ** 160, tags=('dirty-account',))
    # Nested struct offsets, struct heads that do not fit.
    for inner_offset in (0, 2 ** 255, 2 ** 64, 2 ** 255 - 1):
        malformed = envelope(4, batch(1, good, OWNER, memo), offset=inner_offset, tags=('struct-offset-huge',))
        for name in ('encodeNested', 'countNested', 'submitNested'):
            call(name, malformed)
    ok_batch = whole(1, ITEM_SETS[3], OWNER, b'memo')
    for head in (2 ** 64, MAX64, 2 ** 255, 32 * 3):
        raw_call('encodeEntries', selector(SIGNATURES['encodeEntries'][0]) + w256(head) + ok_batch.data,
                 ['struct-offset-huge'])
    # Every root that reads a calldata batch meets each way a batch is refused: an element offset
    # past the end, a dirty element address, an enum or an integer out of range, and a struct whose
    # head does not fit (the offsets point at one word).
    refusals = {
        'tail': batch(1, entries([entry(a[0], 1, 1, b'x')], [2 ** 64], tags=('offset-past-end',)),
                      OWNER, blob(b'm')),
        'dirty-address': batch(1, entries([entry(2 ** 160, 1, 1, b'x')], tags=('dirty-account',)),
                               OWNER, blob(b'm')),
        'bad-enum': batch(1, entries([entry(a[0], 3, 1, b'x')], tags=('bad-mode',)), OWNER, blob(b'm')),
        'narrow': batch(1, entries([entry(a[0], 1, 2 ** 96, b'x')], tags=('bad-amount',)), OWNER, blob(b'm')),
    }
    for kind in ('tail', 'dirty-address'):
        for name in ('encodeEntries', 'encodeAround', 'digestEntries', 'submit', 'submitAround', 'trySubmit',
                     'submitVia'):
            call(name, refusals[kind])
        call('encodeNested', envelope(1, refusals[kind]))
        call('submitNested', envelope(1, refusals[kind]))
        call('encodePair', refusals[kind], ok_batch)
        call('encodePair', ok_batch, refusals[kind])
    for kind in ('bad-enum', 'narrow'):
        for name in ('encodeEntries', 'submit'):
            call(name, refusals[kind])
    call('countEntries', refusals['tail'])
    call('countNested', envelope(1, refusals['tail']))
    for name, (signature, kinds) in SIGNATURES.items():
        if kinds and kinds[0] in ('batch', 'envelope'):
            raw_call(name, selector(signature) + b''.join(w256(32 * len(kinds)) for _ in kinds) + w256(0),
                     ['struct-short'])
    raw_call('decodeEncode', selector(SIGNATURES['decodeEncode'][0]), ['struct-short'])
    # An element before the array it belongs to: its offset is negative. The calldata reader takes
    # offsets as signed and accepts it; the memory decoder bounds them by `2^64 - 1` and rejects it.
    before = entry(a[0], 1, 5, b'before')
    backward = batch(2, Tail(before + entries([], [-(len(before) + 32)], count=1).data), OWNER,
                     blob(b'memo'), array_offset=128 + len(before), tags=('negative-offset',))
    for name in ('encodeEntries', 'countEntries', 'submit', 'trySubmit'):
        call(name, backward)
    for name in ('decodeEncode', 'decodeCount', 'decodeSubmit'):
        call(name, memory(backward))
    # An element whose head runs into the end of the buffer: its offset points at the memo's length
    # word, the last word, so fewer than four words remain (zero words past the end of the buffer
    # would otherwise decode as a valid element).
    overlapping = batch(1, entries([], [32], count=1), OWNER, blob(b''), tags=('struct-short',))
    for name in ('decodeEncode', 'decodeCount', 'decodeSubmit'):
        call(name, memory(overlapping))
    call('encodeEntries', overlapping)
    # Memory decoding: lengths that make an allocation panic (`0x41`) or the buffer too short, and
    # offsets that leave the buffer.
    for length in (ARRAY_PANIC_LENGTH, MAX64, 2 ** 64, ARRAY_PANIC_LENGTH // 2, 2 ** 40):
        for name in ('decodeEncode', 'decodeSubmit'):
            call(name, memory(batch(1, entries([entry(a[0], 1, 1, b'x')], count=length), OWNER,
                                    blob(b'memo'), tags=('allocation',))))
    for length in (BYTES_PANIC_LENGTH, MAX64, 2 ** 64, 2 ** 63, 2 ** 40):
        item = entry(a[0], 1, 1, b'x', length=length)
        call('decodeEncode', memory(batch(1, entries([item]), OWNER, blob(b'memo'), tags=('allocation',))))
        call('decodeAround', memory(batch(1, entries([entry(a[0], 1, 1, b'x')]), OWNER,
                                          blob(b'memo', length=length), tags=('allocation',))))
    for length in (ARRAY_PANIC_LENGTH, MAX64, 2 ** 64, 2 ** 63):
        # The buffer itself: a root `bytes memory` whose length word lies.
        raw_call('decodeCount', selector('decodeCount(bytes)') + w256(32) + w256(length)
                 + payload(ok_batch).data, ['allocation'])
    for offset in (0, 31, 64, 2 ** 64, 2 ** 255):
        call('decodeEncode', memory(ok_batch, offset=offset))
    for short_buffer in (b'', b'\x01' * 31, w256(32), w256(32) + bytes(96)):
        call('decodeEncode', blob(short_buffer))
    if not aligned:
        # Raw calldata: bytes after the arguments, a last element without its padding, and
        # calldata cut short at a byte.
        for index, items in enumerate(ITEM_SETS[1:], 1):
            whole_batch = whole(index, items, OWNER, b'raw')
            call('setSink', pool[index % 2])
            call('encodeEntries', whole_batch, trailing=rng.randbytes(rng.randrange(1, 70)),
                 tags=('trailing',))
            call('submit', whole_batch, trailing=rng.randbytes(rng.randrange(1, 40)), tags=('trailing',))
            short_tail = entries(elements(items[:-1]) + [entry(*items[-1], padding=b'')],
                                 tags=('truncated-padding',))
            truncated = batch(index, short_tail, OWNER, blob(b'raw', padding=b''), tags=('truncated-padding',))
            for name in ('encodeEntries', 'encodeAround', 'submitAround'):
                call(name, truncated, tags=('truncated-padding',))
            for cut in (1, 31, 33):
                for name, argument in (('encodeAround', whole_batch),
                                       ('decodeEncode', blob(payload(whole_batch).data))):
                    data = build(SIGNATURES[name][0], [argument])
                    raw_call(name, data[:len(data) - cut], ['truncated'])
        for tail in exotics[::8]:
            call('encodeEntries', batch(1, tail, OWNER, blob(b'')), trailing=rng.randbytes(rng.randrange(1, 40)),
                 tags=('trailing',))
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    # Random batches through every root.
    while len(built.calls) < count:
        n = rng.randrange(5)
        items = [(rng.choice(pool), rng.randrange(3), rng.choice([0, 1, 2 ** 96 - 1]),
                  rng.randbytes(rng.choice([0, 1, 4, 31, 32, 33, 64]))) for _ in range(n)]
        nonce, memo, owner = rng.getrandbits(8), rng.randbytes(rng.choice([0, 3, 33])), rng.choice(pool)
        array = array_of(items)
        if rng.random() < 0.25:
            array = rng.choice(exotics)
        whole_batch = batch(nonce, array, owner, blob(memo))
        choice = rng.randrange(16)
        if choice == 0:
            call('setSink', rng.choice(pool))
        elif choice == 1:
            call('encodeEntries', whole_batch)
        elif choice == 2:
            call('encodeAround', whole_batch)
        elif choice == 3:
            call('encodePair', whole_batch, batch(nonce + 1, rng.choice(exotics), owner, blob(memo)))
        elif choice == 4:
            call('encodeNested', envelope(nonce, whole_batch))
        elif choice == 5:
            call(rng.choice(['digestEntries', 'countEntries']), whole_batch)
        elif choice == 6:
            call('countNested', envelope(nonce, whole_batch))
        elif choice in (7, 8):
            call(rng.choice(['submit', 'submitAround', 'trySubmit', 'submitVia']), whole_batch)
        elif choice == 9:
            call('submitNested', envelope(nonce, whole_batch))
        elif choice in (10, 11):
            call(rng.choice(['decodeEncode', 'decodeAround', 'decodeCount', 'decodeSubmit']),
                 memory(whole_batch))
        elif choice == 12:
            mutated = bytearray(payload(whole_batch).data)
            if mutated:
                mutated[rng.randrange(len(mutated))] ^= 1 << rng.randrange(8)
            call(rng.choice(['decodeEncode', 'decodeAround', 'decodeCount']), blob(bytes(mutated)))
        elif choice == 13:
            data = bytearray(build(SIGNATURES['encodeAround'][0], [whole_batch]))
            position = 4 + rng.randrange(len(data) - 4) // 32 * 32 + rng.randrange(32)
            data[position] ^= 1 << rng.randrange(8)
            raw_call('encodeAround', bytes(data), [])
        elif choice == 14:
            call('read')
        else:
            call('setSink', rng.choice(pool))
    built.calls[-1]['expect']['final'] = model.final_storage(target, accounts)
    built.calls[-1]['expect']['seen'] = model.seen
    return built.calls


def setup(accounts):
    """The callees' storage, and the Denote environment that answers for them. The zero address,
    the sink before `setSink`, is an account without code like `t.EMPTY`: a shrunk sequence that
    lost its `setSink` calls it, and the divergence it replays must stay a divergence."""
    storage = tuple((account, '0x' + w256(slot).hex(), '0x' + w256(value).hex())
                    for account, (_, reply, flags) in zip(accounts, TARGETS, strict=True)
                    for slot, value in enumerate((flags, len(reply), *reply_words(reply))))
    environment = {'program': 'recording-reply-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16)), '0'], 'gas': '1000000'}
    return t.Setup(storage=storage, environment=environment)


def check(rows, calls):
    """solc's own answers match the model on every call and in the final state, and the plan met
    every outcome of every root and every encoding."""
    t.require_statuses(rows)
    kinds, ok_shapes, shapes = {}, set(), set()
    for tx, row in zip(calls, rows, strict=True):
        want = tx['expect']
        events = [{'topics': e['topics'], 'data': e['data'].lower()} for e in row['events']]
        got = (row['status'], row['data'].lower(), events)
        if got != (want['status'], want['data'], want['events']):
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tx["tags"]}): solc answered '
                               f'{got}, the model predicts {want}')
        kinds.setdefault(tx['function'], set()).add(want['kind'])
        shapes.update(tx['tags'])
        if want['status'] == 'ok':
            ok_shapes.update(tx['tags'])
    missing = {name: sorted(need - kinds.get(name, set())) for name, need in REQUIRED.items()
               if need - kinds.get(name, set())}
    if missing:
        raise HarnessError(f'the plan misses outcomes: {missing}')
    raw = RAW_SHAPES & shapes
    if raw and raw != RAW_SHAPES:
        raise HarnessError(f'the raw plan misses encodings: {sorted(RAW_SHAPES - raw)}')
    if VALID_SHAPES - ok_shapes or REJECTED_SHAPES - shapes:
        raise HarnessError(f'the plan misses encodings: '
                           f'{sorted((VALID_SHAPES - ok_shapes) | (REJECTED_SHAPES - shapes))}')
    last = calls[-1]['expect']
    known = {(account, slot): value for account, slot, value in last['final']}
    for account, slot, value in rows[-1]['storage']:
        key = (account.lower(), slot.lower())
        if key not in known:
            raise HarnessError(f'storage slot {key} is not modelled')
        if value.lower() != known[key]:
            raise HarnessError(f'final storage {key}: solc holds {value}, the model {known[key]}')
    if not all(last['seen'].values()):
        raise HarnessError(f'no sink saw {sorted(k for k, v in last["seen"].items() if not v)}')


CAMPAIGN = t.Campaign(
    'struct-array-bytes-arg',
    'arrays of structs with `bytes` members as struct members, ABI-encoded whole (`abi.encode`, typed '
    'calls) and decoded with `abi.decode` from memory: source EVM / Denote / compiled model on '
    'word-aligned calldata, source EVM / compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 7019,
    helpers=tuple(helper(reply, flags) for _, reply, flags in TARGETS),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, raw=True, check=check,
    signatures=SOURCE_SIGNATURES)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
