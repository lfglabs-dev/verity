"""Root `bytes[] calldata` arrays used as values (a batch dispatcher) through source EVM, Denote and
compiled model, on the four solc pipelines.

The fixture (`BatchCalldataArraySequence.sol`) passes root `address[]`, `uint256[]` and
`bytes[]` calldata arrays on to internal and `super` helpers with named arguments, hashes them
with `abi.encode` (the `bytes[]` alone, and between `uint256`, `bytes`, `uint256[]` and `bytes32`
arguments), loops with the condition `i < a.length && i < b.length` (either order), emits
`payloads[i]` as an event data argument beside `targets[i]` (in both orders: the arguments of an
event fail in source order), and forwards each element with `target.call{value: v}(data)`.

The callees are real contracts: the recording reply responders (`RecordingReplyResponder.sol` on
the EVM side, `recording-reply-responder-v1` in Denote) that accept every call, revert with an
`Error(string)` payload or revert with nothing, and record the call count, the calldata size, its
first four words and `callvalue()`, so a payload forwarded with a wrong byte, length, target or
value is compared; plus an account without code.

Calldata covers empty, single and multi-element batches, payloads of 0 to 100 bytes, mismatched
lengths (the conjunction stops at the shorter array), a dirty address word, and the encodings a
canonical encoder never writes: elements aliased, reversed and rotated, offsets that point into
the offset words themselves, negative and sign-bit offsets, offsets at and past the end of the
calldata, an array count that lies, element lengths at and past `2^64 - 1`, a payload one byte
past the end, and dirty padding after an element (solc re-encodes every element canonically, with
zero padding). The raw pass (A/C) adds trailing calldata and a last element without its padding.
Every transaction carries what solc must answer for it (status, return data and logs), from an
independent model of solc's calldata decoder, of the fixture, of the callees and of the clock
(a transaction's timestamp is its position), and the final state of every touched slot is
compared with the model's, so agreement is never vacuous; the plan must meet every outcome of
every root and every encoding above.

The campaign runs A/B/C on word-aligned calldata and A/C on raw calldata. `--negative-control`
replaces the compiled route with solc's bytecode for the fixture with the predecessor and the
salt swapped in the hashed encoding, which must diverge.
"""
import copy
import random
import sys
from pathlib import Path

from eth_abi import encode
from eth_utils import keccak

from . import two_route_campaign as t
from .check_bool_bytes_call import ERROR_PAYLOAD, FAIL, RESPONDER, helper, reply_words
from .check_interface_string_return import padded
from .check_selector_responder import address
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/BatchCalldataArraySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/BatchCalldataArraySequenceModel.lean')
CONTRACT = 'BatchCalldataArrayFixture'
MINIMUM_TRANSACTIONS = 395
MUTANT = ('abi.encode(targets, values, payloads, predecessor, salt)',
          'abi.encode(targets, values, payloads, salt, predecessor)')
INITIAL_BALANCE = 10_000
UNDERFUNDED = 10 ** 6
FIRST_TIMESTAMP = 1000000100
MOD = 2 ** 256
MAX64 = 2 ** 64 - 1
ZERO32 = bytes(32)
SALT = keccak(text='salt')
MARK = keccak(text='mark')
PANIC_32 = bytes.fromhex('4e487b71') + (0x32).to_bytes(32, 'big')
PANIC_11 = bytes.fromhex('4e487b71') + (0x11).to_bytes(32, 'big')
# (name, reply, flags) of every callee, in deployment order.
TARGETS = [
    ('accept-a', b'', 0),
    ('accept-b', b'', 0),
    ('accept-data', bytes(range(40)), 0),
    ('refuse-reason', ERROR_PAYLOAD, FAIL),
    ('refuse-empty', b'', FAIL),
]
PAYLOAD_SETS = [[], [b''], [b'\x01'], [b'\xab' * 31, b'\xcd' * 32],
                [b'\x12' * 33, bytes(range(64)), b'\x00\x01\x02\x03'], [b'\xff\x00\x01\x02', b'\x05' * 5],
                [bytes(range(100)), b'', b'\x7f' * 4]]
SIGNATURES = {
    'setBaseDelay': ('setBaseDelay(uint256)', ['uint']),
    'digestBatch': ('digestBatch(address[],uint256[],bytes[],bytes32,bytes32)',
                    ['words', 'words', 'bytes[]', 'bytes32', 'bytes32']),
    'digestPayloads': ('digestPayloads(bytes[])', ['bytes[]']),
    'digestMixed': ('digestMixed(uint256,bytes,bytes[],uint256[])',
                    ['uint', 'bytes', 'bytes[]', 'words']),
    'digestPair': ('digestPair(bytes[],bytes32,bytes[])', ['bytes[]', 'bytes32', 'bytes[]']),
    'delayOf': ('delayOf(address,bytes)', ['address', 'bytes']),
    'weigh': ('weigh(uint256[],uint256[])', ['words', 'words']),
    'queueBatch': ('queueBatch(address[],uint256[],bytes[],bytes32,bytes32,uint256)',
                   ['words', 'words', 'bytes[]', 'bytes32', 'bytes32', 'uint']),
    'runBatch': ('runBatch(address[],uint256[],bytes[],bytes32,bytes32)',
                 ['words', 'words', 'bytes[]', 'bytes32', 'bytes32']),
    'announce': ('announce(address[],bytes[],uint256)', ['words', 'bytes[]', 'uint']),
    'announceReversed': ('announceReversed(address[],bytes[],uint256)', ['words', 'bytes[]', 'uint']),
    'stateOf': ('stateOf(bytes32)', ['bytes32']),
}
# What every root must meet in a plan (outcome kinds of the model).
REQUIRED = {
    'setBaseDelay': {'ok'},
    'digestBatch': {'ok', 'decode', 'tail', 'dirty-address'},
    'digestPayloads': {'ok', 'decode', 'tail'},
    'digestMixed': {'ok', 'tail'},
    'digestPair': {'ok', 'tail'},
    'delayOf': {'ok', 'panic-11'},
    'weigh': {'ok', 'panic-11'},
    'queueBatch': {'ok', 'tail', 'dirty-address', 'length-mismatch', 'delay-too-short',
                   'already-queued', 'panic-11'},
    'runBatch': {'ok', 'tail', 'length-mismatch', 'not-ready', 'failed-call', 'bubbled'},
    'announce': {'ok', 'panic-32', 'tail'},
    'announceReversed': {'ok', 'panic-32', 'tail'},
    'stateOf': {'ok'},
}
# Encodings a plan writes and a call that succeeds must carry (see `exotic`).
VALID_SHAPES = {'canonical', 'alias', 'reversed', 'rotated', 'self-offset', 'negative-offset',
                'sign-bit-offset', 'length-exact', 'dirty-padding'}
REJECTED_SHAPES = {'offset-at-end', 'offset-past-end', 'count-huge', 'length-max', 'length-past-end',
                   'dirty-address'}
RAW_SHAPES = {'truncated-padding', 'trailing'}


def selector(signature):
    return keccak(text=signature)[:4]


def w256(value):
    return (value % MOD).to_bytes(32, 'big')


def signed(value):
    return value - MOD if value >= 2 ** 255 else value


def hex_address(value):
    return '0x' + format(value, '040x')


class Revert(Exception):
    def __init__(self, data=b'', kind='empty'):
        super().__init__(kind)
        self.data, self.kind = data, kind


class Result:
    """What solc must answer for one call: status, return data, logs and the kind of outcome."""

    def __init__(self, status='ok', data=b'', kind='ok', events=()):
        self.status, self.data, self.kind, self.events = status, data, kind, list(events)

    def pinned(self):
        return {'status': self.status, 'data': '0x' + self.data.hex(), 'kind': self.kind,
                'events': [{'topics': ['0x' + topic.hex() for topic in topics],
                            'data': '0x' + data.hex()} for topics, data in self.events]}


# --- solc's calldata decoder, as the generated code reads calldata ---------------------------

def load(calldata, position):
    """`calldataload(position)`: zero past the end."""
    if position < 0 or position >= len(calldata):
        return 0
    return int.from_bytes(calldata[position:position + 32].ljust(32, b'\0'), 'big')


def bytes_at(calldata, position, length):
    if position < 0 or position >= len(calldata):
        return bytes(length)
    return calldata[position:position + length].ljust(length, b'\0')


def decode(calldata, types):
    """The root parameters as solc's ABI decoder reads them: values, or `(position, length)` of
    `bytes` and of arrays (one word per element); `Revert` where it rejects the calldata."""
    end = len(calldata)
    if end - 4 < 32 * len(types):
        raise Revert(kind='decode')
    params = []
    for index, kind in enumerate(types):
        head = load(calldata, 4 + 32 * index)
        if kind in ('uint', 'bytes32'):
            params.append(head)
        elif kind == 'address':
            if head >> 160:
                raise Revert(kind='decode')
            params.append(head)
        else:
            if head > MAX64:
                raise Revert(kind='decode')
            offset = 4 + head
            if not offset + 31 < end:
                raise Revert(kind='decode')
            length = load(calldata, offset)
            if length > MAX64:
                raise Revert(kind='decode')
            position = offset + 32
            if kind == 'bytes':
                if position > end - length:
                    raise Revert(kind='decode')
            elif position + 32 * length > end:
                raise Revert(kind='decode')
            params.append((position, length))
    return params


def element_at(calldata, array, index):
    """`payloads[i]` of a `bytes[] calldata`: Panic(0x32) past the end, else
    `access_calldata_tail`'s checks (signed offset and end, length at most `2^64 - 1`)."""
    base, length = array
    if index >= length:
        raise Revert(PANIC_32, 'panic-32')
    relative = load(calldata, base + 32 * index)
    if not signed(relative) < len(calldata) - base - 31:
        raise Revert(kind='tail')
    position = (base + relative) % MOD
    size = load(calldata, position)
    if size > MAX64:
        raise Revert(kind='tail')
    position = (position + 32) % MOD
    if signed(position) > len(calldata) - size:
        raise Revert(kind='tail')
    return bytes_at(calldata, position, size)


def address_at(calldata, array, index):
    position, length = array
    if index >= length:
        raise Revert(PANIC_32, 'panic-32')
    value = load(calldata, position + 32 * index)
    if value >> 160:
        raise Revert(kind='dirty-address')
    return value


def word_at(calldata, array, index):
    position, length = array
    if index >= length:
        raise Revert(PANIC_32, 'panic-32')
    return load(calldata, position + 32 * index)


def event(signature, indexed, data_types, data_values):
    return [keccak(text=signature), *indexed], encode(data_types, data_values)


class Model:
    """An independent model of the fixture, its callees and the clock. `run` returns the `Result`
    of one call and applies its effects when it succeeds."""

    def __init__(self, fixture, accounts):
        self.fixture = int(fixture, 16)
        self.behaviour = {int(account, 16): (flags, reply)
                          for account, (_, reply, flags) in zip(accounts, TARGETS, strict=True)}
        self.ready, self.base_delay, self.balance = {}, 0, INITIAL_BALANCE
        self.recorded = {account: [0] * 7 for account in self.behaviour}
        self.slots, self.logs = {}, []
        self.seen = {'value': False, 'long': False}

    def state(self):
        return copy.deepcopy((self.ready, self.base_delay, self.balance, self.recorded))

    def run(self, index, name, calldata):
        saved = self.state()
        self.logs = []
        try:
            data = getattr(self, f'do_{name}')(calldata, FIRST_TIMESTAMP + index,
                                               decode(calldata, SIGNATURES[name][1]))
        except Revert as revert:
            self.ready, self.base_delay, self.balance, self.recorded = saved
            return Result('revert', revert.data, revert.kind)
        return Result('ok', data, 'ok', self.logs)

    def slot_of(self, identifier):
        self.slots[int.from_bytes(keccak(identifier + w256(0)), 'big')] = identifier

    def digest(self, calldata, targets, values, payloads, predecessor, salt):
        addresses = [hex_address(address_at(calldata, targets, i)) for i in range(targets[1])]
        amounts = [word_at(calldata, values, i) for i in range(values[1])]
        elements = [element_at(calldata, payloads, i) for i in range(payloads[1])]
        identifier = keccak(encode(['address[]', 'uint256[]', 'bytes[]', 'bytes32', 'bytes32'],
                                   [addresses, amounts, elements, w256(predecessor), w256(salt)]))
        self.slot_of(identifier)
        return identifier

    def delay_of(self, target, size):
        if target == self.fixture or size < 4:
            return self.base_delay
        total = self.base_delay + size // 16
        if total >= MOD:
            raise Revert(PANIC_11, 'panic-11')
        return total

    def do_setBaseDelay(self, calldata, now, params):
        self.base_delay = params[0]
        return b''

    def do_digestBatch(self, calldata, now, params):
        return self.digest(calldata, *params)

    def do_digestPayloads(self, calldata, now, params):
        elements = [element_at(calldata, params[0], i) for i in range(params[0][1])]
        return keccak(encode(['bytes[]'], [elements]))

    def do_digestMixed(self, calldata, now, params):
        tag, extra, payloads, amounts = params
        elements = [element_at(calldata, payloads, i) for i in range(payloads[1])]
        values = [word_at(calldata, amounts, i) for i in range(amounts[1])]
        return keccak(encode(['uint256', 'bytes', 'bytes[]', 'uint256[]'],
                             [tag, bytes_at(calldata, *extra), elements, values]))

    def do_digestPair(self, calldata, now, params):
        first, mark, second = params
        lists = [[element_at(calldata, array, i) for i in range(array[1])] for array in (first, second)]
        return keccak(encode(['bytes[]', 'bytes32', 'bytes[]'], [lists[0], w256(mark), lists[1]]))

    def do_delayOf(self, calldata, now, params):
        return w256(self.delay_of(params[0], params[1][1]))

    def do_weigh(self, calldata, now, params):
        a, b = params
        total = 0
        for i in range(min(a[1], b[1])):
            step = word_at(calldata, a, i) * 3
            if step >= MOD:
                raise Revert(PANIC_11, 'panic-11')
            step += word_at(calldata, b, i)
            total += step
            if step >= MOD or total >= MOD:
                raise Revert(PANIC_11, 'panic-11')
        return w256(total)

    def check_lengths(self, targets, values, payloads):
        if targets[1] != values[1] or targets[1] != payloads[1]:
            raise Revert(selector('LengthMismatch(uint256,uint256,uint256)') + w256(targets[1])
                         + w256(payloads[1]) + w256(values[1]), 'length-mismatch')

    def do_queueBatch(self, calldata, now, params):
        targets, values, payloads, predecessor, salt, delay = params
        required = 0
        for i in range(min(targets[1], payloads[1])):
            target = address_at(calldata, targets, i)
            size = len(element_at(calldata, payloads, i))
            required = max(required, self.delay_of(target, size))
        if delay < required:
            raise Revert(selector('DelayTooShort(uint256,uint256)') + w256(required) + w256(delay),
                         'delay-too-short')
        self.check_lengths(targets, values, payloads)
        identifier = self.digest(calldata, targets, values, payloads, predecessor, salt)
        if self.ready.get(identifier, 0) != 0:
            raise Revert(selector('AlreadyQueued(bytes32)') + identifier, 'already-queued')
        if now + delay >= MOD:
            raise Revert(PANIC_11, 'panic-11')
        self.ready[identifier] = now + delay
        for i in range(targets[1]):
            self.logs.append(event(
                'Queued(bytes32,uint256,address,uint256,bytes,bytes32,uint256)',
                [identifier, w256(i)], ['address', 'uint256', 'bytes', 'bytes32', 'uint256'],
                [hex_address(address_at(calldata, targets, i)), word_at(calldata, values, i),
                 element_at(calldata, payloads, i), w256(predecessor), delay]))
        return b''

    def do_runBatch(self, calldata, now, params):
        targets, values, payloads, predecessor, salt = params
        self.check_lengths(targets, values, payloads)
        identifier = self.digest(calldata, targets, values, payloads, predecessor, salt)
        when = self.ready.get(identifier, 0)
        if when <= 1 or when > now:
            raise Revert(selector('NotReady(bytes32)') + identifier, 'not-ready')
        for i in range(targets[1]):
            target = address_at(calldata, targets, i)
            value = word_at(calldata, values, i)
            data = element_at(calldata, payloads, i)
            self.dispatch(target, value, data)
            self.logs.append(event('Ran(bytes32,uint256,address,uint256,bytes)',
                                   [identifier, w256(i)], ['address', 'uint256', 'bytes'],
                                   [hex_address(target), value, data]))
        self.ready[identifier] = 1
        return b''

    def dispatch(self, target, value, data):
        """`target.call{value: value}(data)` and the fixture's handling of its result."""
        if target == self.fixture:
            raise HarnessError('a batch that calls the fixture itself cannot run on Denote')
        if value > self.balance:  # the CALL fails without calling: no return data
            raise Revert(selector('FailedCall()'), 'failed-call')
        behaviour = self.behaviour.get(target)
        if behaviour is None:  # an account without code: the call succeeds, the value is sent
            self.balance -= value
            return
        flags, reply = behaviour
        if flags & FAIL:
            if reply:
                raise Revert(reply, 'bubbled')
            raise Revert(selector('FailedCall()'), 'failed-call')
        self.balance -= value
        padded_data = data.ljust(128, b'\0')
        self.recorded[target] = [self.recorded[target][0] + 1, len(data), *(
            int.from_bytes(padded_data[32 * k:32 * k + 32], 'big') for k in range(4)), value]
        self.seen['value'] = self.seen['value'] or value > 0
        self.seen['long'] = self.seen['long'] or len(data) >= 33

    def announce(self, calldata, params, reverse):
        targets, payloads, count = params
        for i in range(count):
            if reverse:
                data = element_at(calldata, payloads, i)
                target = address_at(calldata, targets, i)
                self.logs.append(event('AnnouncedReversed(uint256,bytes,address,uint256)', [w256(i)],
                                       ['bytes', 'address', 'uint256'],
                                       [data, hex_address(target), count]))
            else:
                target = address_at(calldata, targets, i)
                data = element_at(calldata, payloads, i)
                self.logs.append(event('Announced(uint256,address,bytes,uint256)', [w256(i)],
                                       ['address', 'bytes', 'uint256'],
                                       [hex_address(target), data, count]))
        return b''

    def do_announce(self, calldata, now, params):
        return self.announce(calldata, params, False)

    def do_announceReversed(self, calldata, now, params):
        return self.announce(calldata, params, True)

    def do_stateOf(self, calldata, now, params):
        identifier = w256(params[0])
        self.slot_of(identifier)
        return w256(self.ready.get(identifier, 0))

    def final_storage(self, fixture, accounts):
        """`[account, slot, value]` of every slot the model knows, as hex."""
        rows = {(fixture.lower(), w256(1).hex()): self.base_delay}
        for slot, identifier in self.slots.items():
            rows[(fixture.lower(), w256(slot).hex())] = self.ready.get(identifier, 0)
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


def words(items, length=None):
    return Tail(w256(len(items) if length is None else length) + b''.join(w256(i) for i in items))


def blob(data):
    return Tail(w256(len(data)) + padded(data))


def element(data, length=None, padding=None):
    """One element tail: the length word, the data and its padding (zero by default)."""
    pad = bytes(-len(data) % 32) if padding is None else padding
    return w256(len(data) if length is None else length) + data + pad


def payloads(elements, offsets=None, count=None, tags=('canonical',)):
    """A `bytes[]` tail: the count word, one offset word per slot, then the element tails. The
    default offsets are the canonical ones; `End(d)` is `d` past the end of the array tail."""
    sizes = [len(e) for e in elements]
    if offsets is None:
        offsets = [32 * len(elements) + sum(sizes[:k]) for k in range(len(elements))]
    total = 32 * len(offsets) + sum(sizes)
    resolved = [total + o.delta if isinstance(o, End) else o for o in offsets]
    return Tail(w256(len(offsets) if count is None else count)
                + b''.join(w256(o) for o in resolved) + b''.join(elements), tags)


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


def exotic(a, b, c):
    """The `bytes[]` tails no canonical encoder writes, over the payloads `a`, `b`, `c`."""
    ea, eb, ec = element(a), element(b), element(c)
    sizes = [len(ea), len(eb), len(ec)]

    def at(slots, k):
        return 32 * slots + sum(sizes[:k])

    def shaped(tag, elements, offsets, count=None):
        return payloads(elements, offsets, count, tags=(tag,))

    return [
        shaped('alias', [ea], [at(2, 0), at(2, 0)]),
        shaped('alias', [ea, eb], [at(3, 0), at(3, 1), at(3, 0)]),
        shaped('reversed', [ea, eb], [at(2, 1), at(2, 0)]),
        shaped('rotated', [ea, eb, ec], [at(3, 1), at(3, 2), at(3, 0)]),
        shaped('self-offset', [ea], [0]),
        shaped('self-offset', [ea, eb], [at(2, 0), 0]),
        shaped('self-offset', [ea, eb], [0, 32]),
        shaped('negative-offset', [ea], [-32]),
        shaped('negative-offset', [ea, eb], [at(2, 0), -64]),
        shaped('sign-bit-offset', [ea], [2 ** 255]),
        shaped('sign-bit-offset', [ea], [2 ** 255 + 32]),
        shaped('offset-past-end', [ea], [2 ** 64]),
        shaped('offset-past-end', [ea], [MAX64]),
        shaped('offset-past-end', [ea], [End(32)]),
        shaped('offset-at-end', [ea], [End(-32)]),
        shaped('offset-at-end', [ea], [End(-31)]),
        shaped('offset-at-end', [ea, eb], [at(2, 0), End(0)]),
        shaped('count-lies', [ea], [at(1, 0)], count=2),
        shaped('count-lies', [ea, eb], [at(2, 0), at(2, 1)], count=3),
        shaped('count-lies', [ea, eb], [at(2, 0), at(2, 1)], count=1),
        shaped('count-huge', [ea], [at(1, 0)], count=2 ** 64),
        shaped('count-huge', [ea], [at(1, 0)], count=MAX64),
        shaped('length-max', [element(b'', length=MAX64)], None),
        shaped('length-max', [element(b'', length=2 ** 64)], None),
        shaped('length-max', [ea, element(b'', length=2 ** 255)], None),
        shaped('length-past-end', [eb, element(b'abc', length=33)], None),
        shaped('length-exact', [eb, element(b'abc', length=32)], None),
        shaped('length-exact', [element(b'abc', length=64), ec], None),
        shaped('dirty-padding', [element(b'abc', padding=b'\xff' * 29)], None),
        shaped('dirty-padding', [ea, element(b'x' * 33, padding=b'\x99' * 31), ec], None),
    ]


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = t.Plan(target, len(accounts), aligned)
    model = Model(target, accounts)
    pool = [int(a, 16) for a in accounts] + [int(t.EMPTY, 16)]
    me = int(target, 16)

    def call(name, *arguments, trailing=b'', tags=()):
        data = build(SIGNATURES[name][0], arguments, trailing)
        result = model.run(len(built.calls), name, data)
        entry = built.raw(name, data)
        entry['expect'] = result.pinned()
        entry['tags'] = sorted({*tags, *(tag for a in arguments if isinstance(a, Tail) for tag in a.tags)})
        return result

    def tail_of(ps):
        return payloads([element(p) for p in ps])

    def batch(ts, vs, ps, predecessor=ZERO32, salt=SALT, tail=None):
        return [words(ts), words(vs), tail if tail is not None else tail_of(ps), predecessor, salt]

    def required(ts, ps):
        return max([0] + [model.base_delay + len(p) // 16 if t_ != me and len(p) >= 4 else model.base_delay
                          for t_, p in zip(ts, ps)])

    def batch_id(ts, vs, ps, predecessor, salt):
        return keccak(encode(['address[]', 'uint256[]', 'bytes[]', 'bytes32', 'bytes32'],
                             [[hex_address(x) for x in ts], vs, ps, predecessor, salt]))

    call('setBaseDelay', 2)
    # Canonical encodings, alone and beside other arguments.
    for index, ps in enumerate(PAYLOAD_SETS):
        ts, vs = [pool[(k + index) % len(pool)] for k in range(len(ps))], [3 * k for k in range(len(ps))]
        for predecessor in (ZERO32, keccak(text='predecessor')):
            call('digestBatch', *batch(ts, vs, ps, predecessor))
        call('digestPayloads', tail_of(ps))
        extra = [b'', b'\x01\x02\x03', bytes(range(32)), bytes(range(33))][index % 4]
        call('digestMixed', index, blob(extra), tail_of(ps), words(vs))
        call('digestPair', tail_of(ps), MARK, tail_of(PAYLOAD_SETS[(index + 1) % len(PAYLOAD_SETS)][::-1]))
    # The encodings no canonical encoder writes, through every encoding root.
    a, b, c = b'first-element', b'second' * 7, bytes(range(40))
    for number, tail in enumerate(exotic(a, b, c)):
        call('digestPayloads', tail)
        call('digestBatch', words([pool[0], pool[1]]), words([0, 1]), tail, ZERO32, SALT)
        if number % 3 == 0:
            call('digestMixed', 5, blob(b'extra'), tail, words([1, 2]))
            call('digestPair', tail, MARK, tail_of([b]))
            call('queueBatch', words([pool[0], pool[1]]), words([0, 0]), tail, ZERO32,
                 keccak(text=f'exotic-{number}'), 100)
        if number % 3 == 1:
            call('runBatch', words([pool[0], pool[1]]), words([0, 0]), tail, ZERO32, SALT)
    # A dirty address word, and arrays whose count does not fit the calldata.
    for call_name, extra in (('digestBatch', ()), ('queueBatch', (100,)), ('runBatch', ())):
        call(call_name, words([pool[0], pool[1] | (1 << 160)]), words([0, 0]), tail_of([a, b]), ZERO32, SALT,
             *extra, tags=('dirty-address',))
    call('digestBatch', words([pool[0]], length=2 ** 64), words([0]), tail_of([a]), ZERO32, SALT)
    call('digestBatch', words([pool[0]]), words([0], length=3), tail_of([a]), ZERO32, SALT)
    call('digestBatch', words([pool[0]]), words([0]), payloads([element(a)], count=5), ZERO32, SALT)
    call('digestPayloads', words([]))
    # Mismatched lengths: hashing does not check them; queueing and running report them.
    for ts, vs, ps in (([pool[0], pool[0]], [1], [b'\x01\x02\x03\x04\x05']), ([pool[0]], [1, 2], [b'abcd', b'efgh']),
                       ([], [1], [b'abcdefgh']), ([pool[0]], [], [b'xyz']),
                       ([pool[0], pool[1], pool[2]], [0, 0, 0], [b'abcd', b'efgh'])):
        call('digestBatch', *batch(ts, vs, ps))
        call('queueBatch', *batch(ts, vs, ps), 100)
        call('runBatch', *batch(ts, vs, ps))
    # A base delay that overflows a delay's arithmetic, and a delay that overflows the clock.
    call('setBaseDelay', MOD - 1)
    call('delayOf', pool[0], blob(bytes(range(32))))
    call('delayOf', pool[0], blob(b'abc'))
    call('queueBatch', *batch([pool[0]], [0], [bytes(range(32))], salt=keccak(text='huge-base')), 100)
    call('queueBatch', *batch([pool[0]], [0], [b'ab'], salt=keccak(text='huge-base-short')), MOD - 1)
    call('setBaseDelay', 2)
    call('queueBatch', *batch([pool[0]], [0], [b'abcd'], salt=keccak(text='clock')), MOD - 1)
    for size in (0, 3, 4, 31, 32, 100):
        call('delayOf', pool[0], blob(bytes(range(size))))
    call('delayOf', me, blob(bytes(range(100))))
    # The two length tests commute, and the loop stops at the shorter array.
    for xs, ys in (([], []), ([1], []), ([1, 2, 3], [4, 5]), ([1, 2, 3], [4, 5, 6]), ([2 ** 255], [1]),
                   ([1], [MOD - 1]), ([2 ** 255, 0], [1, 1]), ([2 ** 255, 2 ** 255, 1], [0, 0])):
        call('weigh', words(xs), words(ys))
        call('weigh', words(ys), words(xs))
    # Event data arguments that can each fail evaluate in source order.
    bad = payloads([element(a), element(b, length=2 ** 64)], tags=('length-max',))
    good = tail_of([a, b])
    for name in ('announce', 'announceReversed'):
        for ts, tail, n in (([pool[0], pool[1]], good, 2), ([pool[0], pool[1]], good, 0),
                            ([pool[0]], good, 2), ([pool[0], pool[1]], tail_of([a]), 2),
                            ([pool[0]], bad, 2), ([pool[0], pool[1]], bad, 2), ([pool[0]], tail_of([a]), 2),
                            ([pool[0], pool[1]], good, 7), ([pool[0] | (1 << 161)], good, 1)):
            call(name, words(ts), tail, n)
        for tail in exotic(a, b, c)[:12]:
            call(name, words([pool[0], pool[1], pool[2]]), tail, 2)
    # Queue, wait, run: every outcome of a batch's life, forwarded to every kind of callee.
    flows = [
        ([pool[0]], [0], [b'\x01\x02\x03\x04']),
        ([pool[0], pool[5], pool[1]], [1, 2, 0], [b'abcd', b'', b'\x10' * 40]),
        ([pool[3], pool[0]], [0, 0], [b'\x00\x00\x00\x00', b'\xff\xee\xdd\xcc']),
        ([pool[0], pool[3]], [1, 0], [b'good-first', b'refused-second']),
        ([pool[1], pool[4]], [2, 0], [b'good-first', b'refused-silently']),
        ([pool[0], pool[1]], [5, 7], [b'paid', b'paid-too']),
        ([pool[2], pool[2], pool[0]], [1, 1, 1], [bytes(range(33)), bytes(range(100)), b'']),
        ([pool[4]], [0], [b'refuse-without-reason']),
        ([pool[0], pool[1]], [UNDERFUNDED, 0], [b'abcd', b'efgh']),
        ([pool[1], pool[0], pool[1]], [2, 3, 4], [b'\x00' * 31, b'\x01' * 32, b'\x02' * 33]),
        ([], [], []),
    ]
    for number, (ts, vs, ps) in enumerate(flows):
        salt = keccak(text=f'batch-{number}')
        wait = required(ts, ps) + 2
        call('queueBatch', *batch(ts, vs, ps, ZERO32, salt), 0)
        call('queueBatch', *batch(ts, vs, ps, ZERO32, salt), wait)
        call('queueBatch', *batch(ts, vs, ps, ZERO32, salt), wait)
        call('runBatch', *batch(ts, vs, ps, ZERO32, salt))
        identifier = batch_id(ts, vs, ps, ZERO32, salt)
        for _ in range(wait):
            call('stateOf', identifier)
        call('runBatch', *batch(ts, vs, ps, ZERO32, salt))
        call('runBatch', *batch(ts, vs, ps, ZERO32, salt))
        call('queueBatch', *batch(ts, vs, ps, ZERO32, salt), wait)
    # A batch that calls the fixture itself is queued (its delay is the base delay) and never run.
    call('queueBatch', *batch([me], [0], [bytes(range(40))], salt=keccak(text='self')), 0)
    call('queueBatch', *batch([me], [0], [bytes(range(40))], salt=keccak(text='self')), 2)
    if not aligned:
        # Raw calldata: bytes after the arguments, and a last element without its padding.
        for index, ps in enumerate(PAYLOAD_SETS[1:], 1):
            ts, vs = [pool[k % len(pool)] for k in range(len(ps))], [k for k in range(len(ps))]
            call('digestBatch', *batch(ts, vs, ps), trailing=rng.randbytes(rng.randrange(1, 70)),
                 tags=('trailing',))
            short = payloads([element(p) for p in ps[:-1]] + [element(ps[-1], padding=b'')])
            call('digestPayloads', short, tags=('truncated-padding',))
            call('digestBatch', *batch(ts, vs, ps, tail=short), tags=('truncated-padding',))
            call('queueBatch', *batch(ts, vs, ps, tail=short, salt=keccak(text=f'short-{index}')), 40,
                 tags=('truncated-padding',))
        for tail in exotic(a, b, c)[::4]:
            call('digestPayloads', tail, trailing=rng.randbytes(rng.randrange(1, 40)), tags=('trailing',))
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    # Random batches through every root.
    queued = []
    while len(built.calls) < count:
        n = rng.randrange(4)
        ps = [rng.randbytes(rng.choice([0, 1, 4, 31, 32, 33, 64])) for _ in range(n)]
        ts = [rng.choice(pool) for _ in range(n)]
        vs = [rng.choice([0, 0, 1, 2]) for _ in range(n)]
        salt = w256(rng.getrandbits(8))
        tail = tail_of(ps)
        if rng.random() < 0.2:
            tail = rng.choice(exotic(*(rng.randbytes(k) for k in (3, 33, 40))))
        if rng.random() < 0.1:
            ts = ts[:-1] if ts else [rng.choice(pool)]
        choice = rng.randrange(10)
        if choice == 0:
            call('digestBatch', words(ts), words(vs), tail, ZERO32, salt)
        elif choice == 1:
            call('queueBatch', words(ts), words(vs), tail, ZERO32, salt, rng.choice([0, 1, 2, 3, 5, 8]))
            queued.append((ts, vs, ps, salt))
        elif choice in (2, 3):
            if queued and rng.random() < 0.8:
                ts, vs, ps, salt = rng.choice(queued)
                tail = tail_of(ps)
            call('runBatch', words(ts), words(vs), tail, ZERO32, salt)
        elif choice == 4:
            call('stateOf', rng.choice(queued)[3] if queued and rng.random() < 0.8 else salt)
        elif choice == 5:
            call('setBaseDelay', rng.choice([0, 1, 2, 3]))
        elif choice == 6:
            xs = [rng.choice([0, 1, 2, 2 ** 255]) for _ in range(rng.randrange(4))]
            ys = [rng.choice([0, 1, 5, MOD - 1]) for _ in range(rng.randrange(4))]
            call('weigh', words(xs), words(ys))
        elif choice == 7:
            call(rng.choice(['announce', 'announceReversed']), words(ts), tail, rng.randrange(4))
        elif choice == 8:
            which = rng.choice(['digestPayloads', 'digestMixed', 'digestPair'])
            if which == 'digestPayloads':
                call(which, tail)
            elif which == 'digestMixed':
                call(which, rng.randrange(3), blob(rng.randbytes(rng.choice([0, 3, 33]))), tail, words(vs))
            else:
                call(which, tail, MARK, tail_of(ps[::-1]))
        else:
            call('delayOf', rng.choice(pool), blob(rng.randbytes(rng.choice([0, 3, 4, 16, 40]))))
    built.calls[-1]['expect']['final'] = model.final_storage(target, accounts)
    built.calls[-1]['expect']['seen'] = model.seen
    return built.calls


def setup(accounts):
    storage = tuple((account, '0x' + w256(slot).hex(), '0x' + w256(value).hex())
                    for account, (_, reply, flags) in zip(accounts, TARGETS, strict=True)
                    for slot, value in enumerate((flags, len(reply), *reply_words(reply))))
    environment = {'program': 'recording-reply-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16))], 'gas': '1000000'}
    return t.Setup(storage=storage, balances=((address(0), INITIAL_BALANCE),),
                   environment=environment, self_balance=INITIAL_BALANCE)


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
        raise HarnessError(f'the plan misses encodings: {sorted((VALID_SHAPES - ok_shapes) | (REJECTED_SHAPES - shapes))}')
    last = calls[-1]['expect']
    known = {(account, slot): value for account, slot, value in last['final']}
    for account, slot, value in rows[-1]['storage']:
        key = (account.lower(), slot.lower())
        if key not in known:
            raise HarnessError(f'storage slot {key} is not modelled')
        if value.lower() != known[key]:
            raise HarnessError(f'final storage {key}: solc holds {value}, the model {known[key]}')
    if not all(last['seen'].values()):
        raise HarnessError(f'no callee received {sorted(k for k, v in last["seen"].items() if not v)}')


CAMPAIGN = t.Campaign(
    'batch-calldata-array',
    'root `bytes[] calldata` arrays as values (helpers, `abi.encode`, `&&` loop bounds, event data, '
    '`call{value}`): source EVM / Denote / compiled model on word-aligned calldata, source EVM / '
    'compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 5233,
    helpers=tuple(helper(reply, flags) for _, reply, flags in TARGETS),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, raw=True, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
