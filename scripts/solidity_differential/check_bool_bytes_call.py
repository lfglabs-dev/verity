"""Typed external calls returning `(bool, bytes memory)`, destructured into locals, through source
EVM, Denote and compiled model, on the four solc pipelines.

The fixture (`BoolBytesCallSequence.sol`) calls a payable relay with `{value: v}`, positionally
and with the named arguments out of order, elides either component, calls a `view` relay (a
`staticcall`), feeds the first call's `bytes` result to a second call, and dispatches a relayed
call between typed void calls in two loops over a `uint64[] calldata`, verifying the outcome
with `verifyCallResult` (bubbling the relayed revert data, `FailedCall()` when there is none).

The callees are real contracts: the recording reply responders (`RecordingReplyResponder.sol` on
the EVM side, `recording-reply-responder-v1` in Denote), payable fallbacks answering every call
with one configured raw reply of at most 256 bytes, or reverting with it, and recording the call
count, the calldata size, its first four words and `callvalue()` in their storage, so a wrong
value, selector or argument order is compared. The replies are well-formed `(bool, bytes)` data
(empty, short, one word, multi-word, trailing data, a non-minimal and an unaligned head offset,
the last word as the length) and malformed data: a dirty bool, return data shorter than the
two-word head, head offsets and lengths at and past `2^64 - 1`, a length one byte past the end
and one that exactly fits, a revert with an `Error(string)` payload, a `Panic(uint256)` payload
and with none. Some answer without recording, so a `staticcall` gets them. Plus an account
without code.

Every call of the plan carries what solc must answer for it (status and return data, from an
independent model of `abi_decode_tuple_t_boolt_bytes_memory_ptr_fromMemory` and of the fixture),
so agreement is never vacuous, and the check refuses a plan that misses a callee, a root or an
outcome (decoded, empty revert, `Panic(0x41)`, forwarded revert data, bubbled revert data,
`FailedCall()`, the guards of `dispatch`).

The campaign runs A/B/C on word-aligned calldata (every `bytes` is padded to words). Imported
roots compile as nonpayable at this revision, so no transaction sends a value; call values come
from the fixture's balance. `--negative-control` replaces the compiled route with solc's
bytecode for the fixture with one more wei sent by `relayPositional`, which must diverge.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .check_interface_string_return import PANIC_41, WORD_MAX, Outcome, failed, head, padded, word
from .check_selector_responder import address
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/BoolBytesCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/BoolBytesCallSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/RecordingReplyResponder.sol')
CONTRACT = 'BoolBytesCallFixture'
MINIMUM_TRANSACTIONS = 271
MUTANT = ('(bool ok, bytes memory data) = IRelay(relay).relay{value: value}(target, callData);',
          '(bool ok, bytes memory data) = IRelay(relay).relay{value: value + 1}(target, callData);')
INITIAL_BALANCE = 10_000
UNDERFUNDED = 10 ** 6
FAIL, VIEW = 1, 2
NO_CODE = 'no code'
ERROR_PAYLOAD = bytes.fromhex('08c379a0') + head(b'refused')
PANIC_11 = bytes.fromhex('4e487b71') + word(0x11)
PAYLOADS = [b'', b'\x01', b'\x01\x02\x03', bytes(range(4)), bytes(range(5)), bytes(range(31)),
            bytes(range(32)), bytes(range(33)), bytes(range(40)), bytes(range(100))]
SIGNATURES = {
    'setup': ('setup(address,address)', ['address', 'address']),
    'dispatch': ('dispatch(address,uint256,bytes,uint64[])',
                 ['address', 'uint256', 'bytes', 'uint64[]']),
    'relayPositional': ('relayPositional(address,address,uint256,bytes)',
                        ['address', 'address', 'uint256', 'bytes']),
    'relayReordered': ('relayReordered(address,address,uint256,bytes)',
                       ['address', 'address', 'uint256', 'bytes']),
    'relayDataOnly': ('relayDataOnly(address,address,bytes)', ['address', 'address', 'bytes']),
    'relayFlagOnly': ('relayFlagOnly(address,address,uint256,bytes)',
                      ['address', 'address', 'uint256', 'bytes']),
    'relayTwice': ('relayTwice(address,address,bytes)', ['address', 'address', 'bytes']),
    'relayView': ('relayView(address,address,bytes)', ['address', 'address', 'bytes']),
}
# The roots that decode a reply: each must meet every outcome kind of its list.
DECODING = ('relayPositional', 'relayReordered', 'relayDataOnly', 'relayFlagOnly', 'relayTwice',
            'relayView', 'dispatch')
OUTCOMES = {'decoded', 'empty', 'panic', 'forwarded'}
DISPATCH_OUTCOMES = OUTCOMES | {'bubbled', 'failed-call', 'guard', 'underfunded'}
UNDERFUNDED_ROOTS = ('relayPositional', 'relayReordered', 'relayFlagOnly', 'dispatch')


def pair(flag, data, offset=64, trailing=b''):
    """`abi.encode(flag, data)`, with the bytes at `offset` and `trailing` bytes after."""
    return word(flag) + word(offset) + bytes(offset - 64) + word(len(data)) + padded(data) + trailing


# (name, reply, flags) of every callee, in deployment order.
CASES = [
    ('ok-empty', pair(1, b''), 0),
    ('ok-short', pair(1, b'abc'), 0),
    ('false-data', pair(0, b'xy'), 0),
    ('ok-word', pair(1, b'A' * 32), 0),
    ('ok-long', pair(1, bytes(range(100))), 0),
    ('false-empty', pair(0, b''), 0),
    ('trailing', pair(1, b'tok', trailing=b'\x99' * 7), 0),
    ('offset-96', pair(1, b'ab', offset=96), 0),
    ('unaligned', word(1) + word(65) + b'\x00' + word(2) + padded(b'xy'), 0),
    ('offset-last-word', word(1) + word(65) + bytes(33), 0),
    ('dirty-bool', word(2) + word(64) + word(0), 0),
    ('dirty-bool-high', word(2 ** 255) + word(64) + word(0), 0),
    ('short-63', pair(1, b'')[:63], 0),
    ('short-32', word(1), 0),
    ('no-data', b'', 0),
    ('offset-2^64', word(1) + word(2 ** 64) + word(0), 0),
    ('offset-2^64-1', word(1) + word(2 ** 64 - 1) + word(0), 0),
    ('offset-past-end', word(1) + word(66) + bytes(33), 0),
    ('length-2^64', word(1) + word(64) + word(2 ** 64), 0),
    ('length-2^64-1', word(1) + word(64) + word(2 ** 64 - 1), 0),
    ('length-far', word(1) + word(64) + word(2 ** 64 - 2 ** 32), 0),
    ('length-past-end', word(1) + word(64) + word(4) + b'abc', 0),
    ('length-at-end', word(1) + word(64) + word(4) + b'abcd', 0),
    ('revert-error', ERROR_PAYLOAD, FAIL),
    ('revert-panic', PANIC_11, FAIL),
    ('revert-empty', b'', FAIL),
    ('view-ok', pair(1, b'abc'), VIEW),
    ('view-false', pair(0, b'xy'), VIEW),
    ('view-dirty-bool', word(2) + word(64) + word(0), VIEW),
    ('view-short', word(1), VIEW),
    ('view-length-2^64', word(1) + word(64) + word(2 ** 64), VIEW),
    ('view-revert', ERROR_PAYLOAD, VIEW | FAIL),
]
assert all(len(reply) <= 256 for _, reply, _ in CASES)
INDEX = {name: position for position, (name, _, _) in enumerate(CASES)}


def reply_words(reply):
    padded_reply = reply.ljust(256, b'\0')
    return tuple(int.from_bytes(padded_reply[i:i + 32], 'big') for i in range(0, 256, 32))


def helper(reply, flags):
    return t.Helper(RESPONDER.name, 'RecordingReplyResponder', ('uint256', 'uint256', 'uint256[8]'),
                    (flags, len(reply), reply_words(reply)))


def decode(reply):
    """What `(bool ok, bytes data) = I(a).f(..)` binds for a successful call's return data, or how
    the call reverts: the solc code's `abi_decode_tuple_t_boolt_bytes_memory_ptr_fromMemory`."""
    size = len(reply)
    if size < 64:
        return ('revert', b'', 'empty')
    flag = int.from_bytes(reply[:32], 'big')
    if flag > 1:
        return ('revert', b'', 'empty')
    offset = int.from_bytes(reply[32:64], 'big')
    if offset > WORD_MAX or offset + 31 >= size:
        return ('revert', b'', 'empty')
    length = int.from_bytes(reply[offset:offset + 32], 'big')
    if length >= WORD_MAX:  # above 2^64 - 1, or an allocation of 2^64 + 32 bytes: Panic(0x41)
        return ('revert', PANIC_41, 'panic')
    if length > WORD_MAX - 0x1000:
        raise HarnessError(f'a length near 2^64 depends on the free pointer: {length}')
    if offset + 32 + length > size:
        return ('revert', b'', 'empty')
    return ('ok', bool(flag), reply[offset + 32:offset + 32 + length])


class State:
    """The fixture's `hop` and `ledger`, and the callees' replies."""

    def __init__(self, accounts):
        self.replies = {account: (reply, flags)
                        for account, (_, reply, flags) in zip(accounts, CASES, strict=True)}
        self.hop = self.ledger = '0x' + '00' * 20

    def answer(self, account, *, static=False):
        """The callee's reply as a typed call sees it: ('ok', reply) or ('revert', data, kind)."""
        known = self.replies.get(account)
        if known is None:  # no code: a `call` succeeds with no data, as does a `staticcall`
            return ('ok', b'')
        reply, flags = known
        if static and not flags & VIEW:
            return ('revert', b'', 'empty')  # a recording answer halts under `staticcall`
        if flags & FAIL:
            return ('revert', reply, 'forwarded')
        return ('ok', reply)

    def pair(self, account, *, static=False):
        """The `(bool, bytes)` a typed call to `account` binds, or its revert."""
        got = self.answer(account, static=static)
        return got if got[0] == 'revert' else decode(got[1])

    def void(self, account):
        """A typed void call to `account` (no return values: the code check, then success)."""
        if account not in self.replies:
            return ('revert', b'', 'empty')
        got = self.answer(account)
        return got if got[0] == 'revert' else ('ok',)


def decoded(data):
    return Outcome(data=head(data), kind='decoded')


def relay_outcome(state, account, value, build):
    if value >= UNDERFUNDED:
        return Outcome('revert', b'', 'underfunded')
    got = state.pair(account)
    return failed(got) if got[0] == 'revert' else build(got[1], got[2])


def positional(state, relay, value):
    return relay_outcome(state, relay, value, lambda flag, data: decoded(data))


def flag_only(state, relay, value):
    return relay_outcome(state, relay, value,
                         lambda flag, data: Outcome(data=word(int(flag)), kind='decoded'))


def data_only(state, relay):
    return relay_outcome(state, relay, 0, lambda flag, data: decoded(data))


def view(state, relay):
    got = state.pair(relay, static=True)
    if got[0] == 'revert':
        return failed(got)
    if not got[1]:
        return Outcome('revert', keccak(text='PairFailed()')[:4], 'guard')
    return decoded(got[2])


def twice(state, first, second):
    one = state.pair(first)
    if one[0] == 'revert':
        return failed(one)
    two = state.pair(second)
    return failed(two) if two[0] == 'revert' else decoded(one[2] + two[2])


def dispatch(state, fixture, target, value, call_data, ids):
    guard = None
    if int(target, 16) == 0:
        guard = keccak(text='ZeroTarget()')[:4]
    elif target == fixture:
        guard = keccak(text='TargetIsSelf()')[:4]
    elif len(call_data) < 4:
        guard = keccak(text='ShortCallData(uint256)')[:4] + word(len(call_data))
    if guard is not None:
        return Outcome('revert', guard, 'guard')
    for _ in ids:
        got = state.void(state.ledger)
        if got[0] == 'revert':
            return failed(got)
    got = relay_outcome(state, state.hop, value, lambda flag, data: (flag, data))
    if isinstance(got, Outcome):
        return got
    flag, data = got
    for _ in ids:
        revoked = state.void(state.ledger)
        if revoked[0] == 'revert':
            return failed(revoked)
    if flag:
        return decoded(data)
    if data:
        return Outcome('revert', data, 'bubbled')
    return Outcome('revert', keccak(text='FailedCall()')[:4], 'failed-call')


def call(plan, state, root, args, fixture):
    signature, types = SIGNATURES[root]
    entry = plan.add(signature, types, args)
    if root == 'setup':
        state.hop, state.ledger = args
        outcome = Outcome()
    elif root == 'dispatch':
        outcome = dispatch(state, fixture, *args)
    elif root == 'relayPositional' or root == 'relayReordered':
        outcome = positional(state, args[0], args[2])
    elif root == 'relayDataOnly':
        outcome = data_only(state, args[0])
    elif root == 'relayFlagOnly':
        outcome = flag_only(state, args[0], args[2])
    elif root == 'relayTwice':
        outcome = twice(state, args[0], args[1])
    else:
        outcome = view(state, args[0])
    entry['expect'] = outcome.pinned()
    return entry


def deterministic(plan, state, hops, fixture):
    """Every callee through every root; the guards, the ledger failures and the underfunded call
    of `dispatch`; the pairs of `relayTwice`."""
    ledger_ok = hops[INDEX['ok-short']]

    def named(name):
        return hops[-1] if name == NO_CODE else hops[INDEX[name]]

    for index, hop in enumerate(hops):
        target = hops[(index + 3) % len(hops)]
        shape = PAYLOADS[index % len(PAYLOADS)]
        value = index % 4
        call(plan, state, 'relayPositional', [hop, target, value, shape], fixture)
        call(plan, state, 'relayReordered', [hop, target, value, shape], fixture)
        call(plan, state, 'relayDataOnly', [hop, target, shape], fixture)
        call(plan, state, 'relayFlagOnly', [hop, target, value, shape], fixture)
        call(plan, state, 'relayView', [hop, target, shape], fixture)
        call(plan, state, 'setup', [hop, ledger_ok], fixture)
        call(plan, state, 'dispatch', [target, value, shape if len(shape) >= 4 else PAYLOADS[3],
                                       [index, index + 1][:index % 3]], fixture)
    for root in ('relayPositional', 'relayReordered', 'relayFlagOnly'):
        args = [hops[0], hops[1], UNDERFUNDED, PAYLOADS[3]]
        call(plan, state, root, args, fixture)
    ids = [1, 2]
    good, false, bad, silent = (hops[INDEX[name]] for name in
                                ('ok-short', 'false-data', 'revert-error', 'false-empty'))
    for hop in (good, false, silent, bad, hops[INDEX['dirty-bool']]):
        call(plan, state, 'setup', [hop, ledger_ok], fixture)
        call(plan, state, 'dispatch', [good, 1, PAYLOADS[3], ids], fixture)
    # The ledger: a failing callee, one without code, none needed for an empty list of roles.
    for ledger in (bad, t.EMPTY, hops[INDEX['revert-empty']]):
        call(plan, state, 'setup', [good, ledger], fixture)
        call(plan, state, 'dispatch', [good, 0, PAYLOADS[3], ids], fixture)
        call(plan, state, 'dispatch', [good, 0, PAYLOADS[3], []], fixture)
    call(plan, state, 'setup', [good, ledger_ok], fixture)
    call(plan, state, 'dispatch', [good, UNDERFUNDED, PAYLOADS[3], ids], fixture)
    # The guards of `dispatch`.
    call(plan, state, 'dispatch', ['0x' + '00' * 20, 1, PAYLOADS[3], ids], fixture)
    call(plan, state, 'dispatch', [fixture, 1, PAYLOADS[3], ids], fixture)
    for shape in PAYLOADS[:4]:
        call(plan, state, 'dispatch', [good, 1, shape[:3], ids], fixture)
    for first, second in (('ok-short', 'false-data'), ('false-data', 'ok-short'),
                          ('ok-long', 'ok-empty'), ('dirty-bool', 'ok-short'),
                          ('ok-short', 'dirty-bool'), ('revert-error', 'ok-short'),
                          ('ok-short', 'length-2^64'), (NO_CODE, 'ok-short'),
                          ('ok-short', NO_CODE), ('trailing', 'offset-96')):
        call(plan, state, 'relayTwice', [named(first), named(second), PAYLOADS[3]], fixture)


def plan(count, seed, target, accounts, aligned):
    if not aligned:
        raise HarnessError('this campaign runs word-aligned calldata only')
    rng = random.Random(seed)
    hops = [*accounts, t.EMPTY]
    built, state = t.Plan(target, len(accounts), aligned), State(accounts)
    deterministic(built, state, hops, target)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    names = list(SIGNATURES)
    while len(built.calls) < count:
        root = rng.choice(names)
        pick = lambda: rng.choice(hops)
        value = rng.choice([0, 1, 2, 3, UNDERFUNDED])
        shape = rng.choice(PAYLOADS)
        args = {
            'setup': lambda: [pick(), pick()],
            'dispatch': lambda: [pick(), value, shape,
                                 [rng.randrange(4) for _ in range(rng.randrange(3))]],
            'relayPositional': lambda: [pick(), pick(), value, shape],
            'relayReordered': lambda: [pick(), pick(), value, shape],
            'relayDataOnly': lambda: [pick(), pick(), shape],
            'relayFlagOnly': lambda: [pick(), pick(), value, shape],
            'relayTwice': lambda: [pick(), pick(), shape],
            'relayView': lambda: [pick(), pick(), shape],
        }[root]()
        call(built, state, root, args, target)
    return built.calls


def setup(accounts):
    """The callees' storage, and the Denote environment that answers for them. The zero address
    is the relay and the ledger before `setup`: a call to it returns no data (the typed call has
    return values, so no code check precedes it), and a shrunk sequence that lost its `setup`
    reaches it, so it is an account without code like `t.EMPTY` for the model's byte calls too."""
    storage = tuple((account, '0x' + slot.to_bytes(32, 'big').hex(),
                     '0x' + value.to_bytes(32, 'big').hex())
                    for account, (_, reply, flags) in zip(accounts, CASES, strict=True)
                    for slot, value in enumerate((flags, len(reply), *reply_words(reply))))
    environment = {'program': 'recording-reply-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16)), '0'], 'gas': '1000000'}
    return t.Setup(storage=storage, balances=((address(0), INITIAL_BALANCE),),
                   environment=environment, self_balance=INITIAL_BALANCE)


def check(rows, calls):
    """solc's own answers match the model on every call, and every callee, root and outcome was
    exercised."""
    t.require_statuses(rows)
    seen = {root: set() for root in DECODING}
    valued = False
    for tx, row in zip(calls, rows, strict=True):
        want = tx['expect']
        if (row['status'], row['data'].lower()) != (want['status'], want['data']):
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}): solc answered '
                               f'{row["status"]} {row["data"]}, the model predicts {want}')
        if tx['function'] in seen and want['kind']:
            seen[tx['function']].add(want['kind'])
        # Slot 16 of a responder records the last `callvalue()`.
        valued = valued or any(int(slot, 16) == 16 and int(value, 16) != 0
                               for _, slot, value in row['storage'])
    required = {root: DISPATCH_OUTCOMES if root == 'dispatch' else OUTCOMES for root in DECODING}
    required['relayView'] = OUTCOMES | {'guard'}
    for root in UNDERFUNDED_ROOTS:
        required[root] = required[root] | {'underfunded'}
    missing = {root: sorted(required[root] - kinds) for root, kinds in seen.items()
               if required[root] - kinds}
    if missing:
        raise HarnessError(f'the plan misses outcomes: {missing}')
    if not valued:
        raise HarnessError('no callee recorded a non-zero value: the value option is unexercised')


CAMPAIGN = t.Campaign(
    'bool-bytes-call',
    'typed calls returning `(bool, bytes memory)` destructured into locals, with `{value: v}` and '
    'named arguments: source EVM / Denote / compiled model on word-aligned calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3571,
    helpers=tuple(helper(reply, flags) for _, reply, flags in CASES),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
