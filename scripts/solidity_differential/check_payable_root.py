"""Payable roots and `receive()` of an imported contract, through source EVM, Denote and compiled
model, on the four solc pipelines.

The fixture (`PayableRootSequence.sol`) has payable roots that read `msg.value` (`deposit`: a
zero-value check, storage, an event, a return value; `paid`: the payment and the balance as the
root itself sees them), an empty payable root (`tip`), a payable relay that forwards `msg.value`
with a low-level call (`relay`), nonpayable and view roots (`setGate`, `poke`, `creditOf`,
`totalReceived`, `held`) and a `receive()` that admits only the configured gate (any sender while
the gate is zero) and records the value. The model driver imports every one of them, `receive()`
included.

solc: a nonpayable or `view` root reverts with empty data on a nonzero `msg.value` before it
decodes its arguments; a payable root accepts any value and holds it in its balance before its
code runs, so `address(this).balance` includes the payment; empty calldata runs `receive()`
whatever the value; calldata of one to three bytes, or with a selector the contract does not
have, reverts with empty data (there is no `fallback`). The relay forwards its payment to any
account: real recording responders that accept (with data, with none) or refuse (reverting with a
payload), and accounts without code (an empty one, the zero address, an externally owned
account); a failed call keeps the payment in the relay's balance. The transactions send 0, 1,
small, large (`10**30`, `2**127 - 1`: anvil refuses values from `2**128` on) values from three
funded senders, with valid calldata, empty calldata, an unknown selector, and (on raw calldata)
short calldata, truncated arguments and bytes after the arguments.

Every call is checked against an independent model of the fixture (status, return data, logs and
the three storage words) and the balance the contract holds is read back by `paid` and `held`, so
agreement is never vacuous; the check refuses a plan that never met a value accepted by each
payable root, a value refused by each nonpayable root, `receive` accepted and refused, a relay
that forwards and one that fails, and a call that selects no function.

The campaign runs A/B/C (solc, the Denote sequence runner, the Verity-compiled model) on empty or
word-aligned calldata: Denote credits the call's value at frame entry, reverts a value sent to a
nonpayable root before the body, and reaches `receive` by empty calldata (`check_payable_dispatch`
covers the dispatcher itself on hand-written models); and A/C on raw calldata of any length.
`--negative-control` replaces the compiled route with solc's bytecode for the fixture with `tip`
made nonpayable, which must diverge.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .check_bool_bytes_call import FAIL, RESPONDER, helper, reply_words
from .check_selector_responder import address
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/PayableRootSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/PayableRootSequenceModel.lean')
CONTRACT = 'PayableRootFixture'
MINIMUM_TRANSACTIONS = 260
MUTANT = ('function tip() external payable {}', 'function tip() external {}')
# anvil's first three unlocked accounts; the first deploys.
SENDERS = ['0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266',
           '0x70997970c51812dc3a010c7d01b50e0d17dc79c8',
           '0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc']
ZERO = '0x' + '00' * 20
FUNDING = 2 ** 200
# anvil refuses to send a value of 2**128 wei or more (`Insufficient funds`), whatever the
# balance, so the largest value sent is just below that.
LARGE = 2 ** 127 - 1
VALUES = (0, 1, 13, 10 ** 30, LARGE)
SIGNATURES = {
    'deposit': ('deposit(address)', ['address']),
    'tip': ('tip()', []),
    'paid': ('paid()', []),
    'relay': ('relay(address,bytes)', ['address', 'bytes']),
    'setGate': ('setGate(address)', ['address']),
    'poke': ('poke()', []),
    'creditOf': ('creditOf(address)', ['address']),
    'totalReceived': ('totalReceived()', []),
    'held': ('held()', []),
}
NONPAYABLE = ('setGate', 'poke', 'creditOf', 'totalReceived', 'held')
BY_SELECTOR = {t.selector(signature): name for name, (signature, _) in SIGNATURES.items()}
# The calldata a root needs after its selector: one word per static argument, two head words for
# `relay` (the address and the offset of its bytes).
ARGUMENT_BYTES = {'deposit': 32, 'tip': 0, 'paid': 0, 'relay': 64, 'setGate': 32, 'poke': 0,
                  'creditOf': 32, 'totalReceived': 0, 'held': 0}
UNKNOWN = bytes.fromhex('deadbeef')
ZERO_AMOUNT = keccak(text='ZeroAmount()')[:4]
ONLY_GATE = keccak(text='OnlyGate(address)')[:4]
DEPOSITED = keccak(text='Deposited(address,address,uint256,uint256)')
RECEIVED = keccak(text='Received(address,uint256,uint256)')
POKED = keccak(text='Poked(address,uint256)')
# (name, reply, flags) of the responders the relay can reach, in deployment order.
REFUSED = keccak(text='Refused(uint256)')[:4] + (7).to_bytes(32, 'big')
CASES = [('accept-data', b'accepted' * 3, 0), ('accept-empty', b'', 0), ('refuse', REFUSED, FAIL)]
PAYLOAD = bytes(range(5))


def word(value):
    return value.to_bytes(32, 'big')


def padded(data):
    return data + bytes(-len(data) % 32)


def person(account):
    """An address as an event topic or an ABI word."""
    return bytes(12) + bytes.fromhex(account[2:])


def targets_of(accounts):
    """The accounts a relay can reach: the responders, then three accounts without code."""
    return [*accounts, t.EMPTY, ZERO, SENDERS[2]]


def call(plan, name, args=(), *, value=0, sender=SENDERS[0], extra=b''):
    signature, types = SIGNATURES[name]
    return plan.add(signature, types, list(args), extra=extra, value=value, sender=sender)


def default(plan, name, data, value=0, sender=SENDERS[0]):
    return plan.raw(name, data, value=value, sender=sender, default=True)


def deterministic(plan, aligned, targets):
    # Every root and the receive path with each value, the gate unset; the balance is read back.
    for value in VALUES:
        call(plan, 'deposit', [SENDERS[1]], value=value)
        call(plan, 'tip', value=value)
        call(plan, 'paid', value=value)
        for target in targets:
            call(plan, 'relay', [target, PAYLOAD], value=value)
        call(plan, 'held')
        call(plan, 'setGate', [ZERO], value=value)
        call(plan, 'poke', value=value)
        call(plan, 'creditOf', [SENDERS[1]], value=value)
        call(plan, 'totalReceived', value=value)
        call(plan, 'held', value=value)
        default(plan, 'receive', b'', value, SENDERS[2])
        default(plan, 'unknown', UNKNOWN, value)
        default(plan, 'unknownWords', UNKNOWN + word(1) + word(2), value)
        call(plan, 'held')
    # A call whose arguments are not what the root decodes reverts before anything else.
    plan.raw('deposit', t.selector(SIGNATURES['deposit'][0]))
    plan.raw('deposit', t.selector(SIGNATURES['deposit'][0]), value=5)
    plan.raw('deposit', t.selector(SIGNATURES['deposit'][0]) + word(2 ** 160), value=5)
    plan.raw('relay', t.selector(SIGNATURES['relay'][0]) + word(0), value=3)
    # The gate set: receive from the gate and from refused senders.
    call(plan, 'setGate', [SENDERS[1]])
    for value in VALUES:
        for sender in SENDERS:
            default(plan, 'receive', b'', value, sender)
    call(plan, 'setGate', [SENDERS[0]])
    for value in (0, 7):
        for sender in SENDERS:
            default(plan, 'receive', b'', value, sender)
    call(plan, 'creditOf', [SENDERS[1]])
    call(plan, 'totalReceived')
    call(plan, 'held')
    if aligned:
        return
    # Raw calldata: shorter than a selector, unaligned, and extra bytes after the arguments (the
    # decoders ignore them).
    for data in (b'\x01', b'\x00\x00', b'\xde\xad\xbe', UNKNOWN + b'\x01', UNKNOWN + bytes(31),
                 UNKNOWN + bytes(33), t.selector(SIGNATURES['deposit'][0])[:3]):
        for value in (0, 3):
            default(plan, 'short', data, value)
    call(plan, 'deposit', [SENDERS[1]], value=4, extra=b'\xff')
    call(plan, 'tip', value=2, extra=bytes(33))
    call(plan, 'paid', value=9, extra=b'\x01\x02')
    call(plan, 'relay', [targets[0], PAYLOAD], value=6, extra=b'\xaa' * 7)
    call(plan, 'poke', extra=b'\x01')
    call(plan, 'held', extra=bytes(40))
    call(plan, 'held')


def random_call(plan, rng, aligned, targets):
    value = rng.choice([0, 0, 1, rng.getrandbits(16), 10 ** 30, rng.getrandbits(127)])
    sender = rng.choice(SENDERS)
    kinds = ['deposit', 'tip', 'paid', 'relay', 'relay', 'setGate', 'poke', 'creditOf',
             'totalReceived', 'held', 'receive', 'receive', 'unknown', 'unknownWords']
    if not aligned:
        kinds += ['short']
    kind = rng.choice(kinds)
    if kind == 'deposit':
        call(plan, kind, [rng.choice(SENDERS)], value=value, sender=sender)
    elif kind == 'relay':
        payload = rng.choice([b'', bytes(range(4)), rng.randbytes(rng.randrange(0, 70))])
        call(plan, kind, [rng.choice(targets), payload], value=value, sender=sender)
    elif kind == 'setGate':
        call(plan, kind, [rng.choice([ZERO, *SENDERS])], value=rng.choice([0, 0, 0, value]),
             sender=sender)
    elif kind in ('creditOf',):
        call(plan, kind, [rng.choice(SENDERS)], value=rng.choice([0, 0, value]), sender=sender)
    elif kind in ('poke', 'totalReceived', 'held'):
        call(plan, kind, value=rng.choice([0, 0, value]), sender=sender)
    elif kind in ('tip', 'paid'):
        call(plan, kind, value=value, sender=sender)
    elif kind == 'receive':
        default(plan, kind, b'', value, sender)
    elif kind == 'unknown':
        default(plan, kind, rng.choice([UNKNOWN, bytes(4)]), value, sender)
    elif kind == 'unknownWords':
        words = b''.join(word(rng.choice([0, 1, 2 ** 255])) for _ in range(rng.randrange(1, 4)))
        default(plan, kind, UNKNOWN + words, value, sender)
    else:
        default(plan, kind, rng.randbytes(rng.choice([1, 2, 3, 5, 36, 37])), value, sender)


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    targets = targets_of(accounts)
    built = t.Plan(target, len(accounts), aligned)
    deterministic(built, aligned, targets)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        random_call(built, rng, aligned, targets)
    return built.calls


def encoded_pair(success, data):
    """`abi.encode(success, data)`, what the relay returns."""
    return word(int(success)) + word(64) + word(len(data)) + padded(data)


def expected(state, data, value, sender, responders):
    """What the fixture must do with this call: `(tag, status, return data, logs, new state)`;
    the state is `(gate, total, pokes, credits, balance)`. A revert of any kind leaves it
    unchanged, the value included. An independent statement of the fixture and of solc's
    dispatcher; `logs` are `(topics, data)` pairs of the fixture's own account."""
    gate, total, pokes, credits, balance = state
    nothing = ('revert', b'', [], state)
    sender_word, sender_int = person(sender), int(sender, 16)
    if len(data) >= 4 and data[:4] in BY_SELECTOR:
        name, args = BY_SELECTOR[data[:4]], data[4:]
        if value and name in NONPAYABLE:
            return (f'{name}-value', *nothing)
        if len(args) < ARGUMENT_BYTES[name]:
            return ('truncated-revert', *nothing)
        if name in ('deposit', 'relay', 'setGate', 'creditOf') and args[:12] != bytes(12):
            return ('dirty-revert', *nothing)
        who = int.from_bytes(args[:32], 'big')
        suffix = '-value' if value else ''
        if name == 'deposit':
            if value == 0:
                return ('deposit-zero', 'revert', ZERO_AMOUNT, [], state)
            now = total + value
            return ('deposit-value', 'ok', word(now),
                    [([DEPOSITED, sender_word, word(who)], word(value) + word(now))],
                    (gate, now, pokes, {**credits, who: credits.get(who, 0) + value},
                     balance + value))
        if name == 'tip':
            return ('tip' + suffix, 'ok', b'', [], (gate, total, pokes, credits, balance + value))
        if name == 'paid':
            return ('paid' + suffix, 'ok', word(value) + word(balance + value), [],
                    (gate, total, pokes, credits, balance + value))
        if name == 'relay':
            kind, reply, flags = responders.get(who, ('empty', b'', 0))
            failed = kind == 'responder' and flags & FAIL
            held = balance + value if failed else balance
            return (f'relay-{kind}{"-refused" if failed else ""}{suffix}', 'ok',
                    encoded_pair(not failed, reply if kind == 'responder' else b''), [],
                    (gate, total, pokes, credits, held))
        if name == 'setGate':
            return ('setGate', 'ok', b'', [], (who, total, pokes, credits, balance))
        if name == 'poke':
            return ('poke', 'ok', word(pokes + 1), [([POKED, sender_word], word(pokes + 1))],
                    (gate, total, pokes + 1, credits, balance))
        if name == 'creditOf':
            return ('creditOf', 'ok', word(credits.get(who, 0)), [], state)
        if name == 'totalReceived':
            return ('totalReceived', 'ok', word(total), [], state)
        return ('held', 'ok', word(balance), [], state)
    if data:
        return ('no-fallback' + ('-value' if value else ''), *nothing)
    if gate not in (0, sender_int):
        return ('receive-refused', 'revert', ONLY_GATE + sender_word, [], state)
    now = total + value
    return ('receive' + ('-value' if value else ''), 'ok', b'',
            [([RECEIVED, sender_word], word(value) + word(now))],
            (gate, now, pokes, credits, balance + value))


REQUIRED = {
    'deposit-value', 'deposit-zero', 'truncated-revert', 'dirty-revert', 'tip', 'tip-value',
    'paid', 'paid-value', 'relay-responder', 'relay-responder-value', 'relay-responder-refused',
    'relay-responder-refused-value', 'relay-empty', 'relay-empty-value', 'setGate',
    'setGate-value', 'poke', 'poke-value', 'creditOf', 'creditOf-value', 'totalReceived',
    'totalReceived-value', 'held', 'held-value', 'receive', 'receive-value', 'receive-refused',
    'no-fallback', 'no-fallback-value'}


def observed_logs(row):
    return [(int(log['address'], 16), [int(topic, 16) for topic in log['topics']],
             bytes.fromhex(log['data'][2:])) for log in row['events']]


def check(rows, calls, accounts=None):
    """solc's own answers match the model on every call, and the plan met every outcome."""
    accounts = accounts or [address(i + 1) for i in range(len(CASES))]
    responders = {int(account, 16): ('responder', reply, flags)
                  for account, (_, reply, flags) in zip(accounts, CASES, strict=True)}
    t.require_statuses(rows)
    state, tags, valued = (0, 0, 0, {}, 0), set(), False
    for tx, row in zip(calls, rows, strict=True):
        data, value = bytes.fromhex(tx['data'][2:]), int(tx['value'], 16)
        tag, status, returned, logs, after = expected(state, data, value, tx['sender'], responders)
        tags.add(tag)
        if row['status'] != status or bytes.fromhex(row['data'][2:]) != returned:
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): solc answered '
                               f'{row["status"]} {row["data"]}, the model expects {status} '
                               f'0x{returned.hex()}')
        own = int(tx['target'], 16)
        wanted = [(own, [int.from_bytes(topic, 'big') for topic in topics], payload)
                  for topics, payload in logs]
        if observed_logs(row) != wanted:
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): solc logged '
                               f'{row["events"]}, the model expects {wanted}')
        slots = {int(slot, 16): int(content, 16) for owner, slot, content in row['storage']
                 if int(owner, 16) == own}
        for index, content in enumerate(after[:3]):
            if slots.get(index, content) != content:
                raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): storage '
                                   f'slot {index} is {slots[index]}, the model expects {content}')
        # Slot 16 of a responder records the last `callvalue()`.
        valued = valued or any(int(owner, 16) != own and int(slot, 16) == 16 and
                               int(content, 16) != 0 for owner, slot, content in row['storage'])
        state = after
    missing = REQUIRED - tags
    if missing:
        raise HarnessError(f'the plan never met {sorted(missing)}')
    if not valued:
        raise HarnessError('no responder recorded a non-zero value: the forwarded payment is '
                           'unexercised')


def setup(accounts):
    """Funded senders, the responders' storage and the Denote environment that answers for them;
    the accounts without code are the ones a relay can reach (the zero address and the senders
    included), so the model's byte calls know them too."""
    storage = tuple((account, '0x' + slot.to_bytes(32, 'big').hex(),
                     '0x' + value.to_bytes(32, 'big').hex())
                    for account, (_, reply, flags) in zip(accounts, CASES, strict=True)
                    for slot, value in enumerate((flags, len(reply), *reply_words(reply))))
    empty = [t.EMPTY, ZERO, *SENDERS]
    environment = {'program': 'recording-reply-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(account, 16)) for account in empty],
                   'gas': '1000000'}
    return t.Setup(storage=storage, balances=tuple((sender, FUNDING) for sender in SENDERS),
                   environment=environment, self_balance=0)


CAMPAIGN = t.Campaign(
    'payable-root',
    'payable roots and `receive()` of an imported contract: source EVM / Denote / compiled model '
    'on empty or word-aligned calldata, source EVM / compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 2449,
    helpers=tuple(helper(reply, flags) for _, reply, flags in CASES),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, raw=True,
    check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
