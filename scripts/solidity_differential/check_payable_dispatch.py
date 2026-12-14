"""Value-bearing calls and the default entry points, through source EVM, Denote and compiled model,
on the four solc pipelines.

The fixture (`PayableDispatchSequence.sol`) comes in four contracts that share five functions and
differ in their default entry points: neither `receive` nor `fallback`, `fallback` only (payable),
`receive` only, and both (the `fallback` not payable). The functions are payable (`deposit`,
`depositUpTo`, `peek`) or not (`increment`, and the `view` function `read`).

solc: the callee holds the call's value before its code runs, so `address(this).balance` inside a
payable function includes `msg.value`; a revert, whenever it happens, gives the value back. A
function that is not payable reverts with empty data on a nonzero value before anything else. A
call whose calldata selects none of the contract's functions (empty, shorter than a selector, or
with a selector it does not have) runs `receive` if the calldata is empty and there is one, else
`fallback` if there is one, else reverts with empty data; a `fallback` that is not payable reverts
on a nonzero value like any other function.

The Solidity contracts are compared with hand-written models of the same functions
(`PayableDispatchModels.lean`: no importer root selects a `fallback`): route B runs the model on
the Denote sequence runner (the value credited at frame entry, the nonpayable `callvalue` revert,
`receive` and `fallback` dispatch), route C compiles it with the Verity compiler. The campaign
runs A/B/C on calldata that is empty or a selector and whole words, and A/C on raw calldata (any
length: the Lean sequence runner takes empty or word-aligned calldata only). `--negative-control`
replaces the compiled route with solc's bytecode for the fixture with `increment` adding one more,
which must diverge.

Every call is checked against an independent model of the fixture and of the dispatcher (status,
return data, the events and the two storage words), so agreement is never vacuous, and the check
refuses a plan that does not meet, for the variant, every outcome that matters: value credited and
read back, a revert after the credit, the `callvalue` revert, truncated arguments, and each kind
of default dispatch the variant has.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/PayableDispatchSequence.sol')
NAMES = {'none': 'None', 'fallback': 'Fallback', 'receive': 'Receive', 'both': 'Both'}
MINIMUM_TRANSACTIONS = 200
# `increment` adds one more: every plan that increments must show the difference.
MUTANT = ('count += by;', 'count += by + 1;')
# The external functions of the models, in model order.
FUNCTIONS = ('deposit()', 'depositUpTo(uint256)', 'peek()', 'increment(uint256)', 'read()')
SIGNATURES = {signature[:signature.index('(')]: signature for signature in FUNCTIONS}
TYPES = {'deposit': [], 'depositUpTo': ['uint256'], 'peek': [], 'increment': ['uint256'],
         'read': []}
NONPAYABLE = ('increment', 'read')
BY_SELECTOR = {t.selector(signature): name for name, signature in SIGNATURES.items()}
# Selectors the contracts do not have.
UNKNOWN = bytes.fromhex('deadbeef')
ZERO_SELECTOR = bytes(4)
ACCEPTED = keccak(text='Accepted(address,uint256)')
VALUES = [0, 0, 0, 1, 2, 7, 100, 1000, 10 ** 6, 10 ** 15, 10 ** 18]
LIMITS = [0, 1, 7, 100, 10 ** 6, 10 ** 18]
BYS = [0, 1, 2, 10, 1000, 2 ** 20]
# The counters the entry points add: a function counts one, `receive` a hundred and `fallback`
# ten thousand, so the state tells which one ran.
COUNT_RECEIVE = 100
COUNT_FALLBACK = 10000
MASK = 2 ** 256


def word(value):
    return value.to_bytes(32, 'big')


def call(plan, name, args=(), *, value=0, extra=b''):
    return plan.add(SIGNATURES[name], TYPES[name], list(args), extra=extra, value=value)


def default(plan, name, data, value=0):
    return plan.raw(name, data, value=value, default=True)


def deterministic(plan, aligned):
    # Value to the payable functions, read back through the function itself and `read`.
    call(plan, 'deposit', value=5)
    call(plan, 'read')
    call(plan, 'deposit')
    call(plan, 'deposit', value=10 ** 18)
    call(plan, 'peek', value=7)
    call(plan, 'peek')
    call(plan, 'read')
    # A revert after the credit gives the value back: `total` is written and then restored, and
    # the balance read afterwards does not include it.
    call(plan, 'depositUpTo', [100], value=60)
    call(plan, 'depositUpTo', [100], value=101)
    call(plan, 'depositUpTo', [0], value=1)
    call(plan, 'read')
    call(plan, 'depositUpTo', [0])
    call(plan, 'depositUpTo', [10 ** 18], value=10 ** 18)
    call(plan, 'read')
    # Not payable: a value reverts before the body, `view` functions included.
    call(plan, 'increment', [3])
    call(plan, 'increment', [3], value=1)
    call(plan, 'read', value=1)
    call(plan, 'read', value=10 ** 18)
    call(plan, 'read')
    # Truncated arguments revert with or without a value.
    plan.raw('increment', t.selector(SIGNATURES['increment']))
    plan.raw('increment', t.selector(SIGNATURES['increment']), value=1)
    plan.raw('depositUpTo', t.selector(SIGNATURES['depositUpTo']), value=3)
    # Calldata that selects no function.
    for value in (0, 1, 9):
        default(plan, 'empty', b'', value)
        default(plan, 'unknown', UNKNOWN, value)
        default(plan, 'unknownWords', UNKNOWN + word(1) + word(2), value)
        default(plan, 'zeroSelector', ZERO_SELECTOR + word(0), value)
    call(plan, 'read')
    if aligned:
        return
    # Raw calldata: shorter than a selector, unaligned, and extra bytes after a selector's
    # arguments (ignored by the decoders).
    for data in (b'\x01', b'\x00\x00', b'\xde\xad\xbe', UNKNOWN + b'\x01', UNKNOWN + bytes(31),
                 UNKNOWN + bytes(33), t.selector(SIGNATURES['deposit'])[:3]):
        for value in (0, 3):
            default(plan, 'short', data, value)
    call(plan, 'increment', [2], extra=b'\x01')
    call(plan, 'increment', [2], extra=bytes(32))
    call(plan, 'deposit', extra=b'\xff', value=4)
    call(plan, 'read', extra=b'\x01\x02')
    call(plan, 'read')


def random_call(plan, rng, aligned):
    value = rng.choice(VALUES)
    kinds = ['deposit', 'depositUpTo', 'peek', 'increment', 'read', 'empty', 'unknown',
             'unknownWords']
    if not aligned:
        kinds += ['short', 'extra']
    kind = rng.choice(kinds)
    if kind == 'deposit' or kind == 'peek':
        call(plan, kind, value=value)
    elif kind == 'depositUpTo':
        call(plan, kind, [rng.choice(LIMITS)], value=value)
    elif kind == 'increment':
        call(plan, kind, [rng.choice(BYS)], value=value)
    elif kind == 'read':
        call(plan, kind, value=value if rng.randrange(4) == 0 else 0)
    elif kind == 'empty':
        default(plan, kind, b'', value)
    elif kind == 'unknown':
        default(plan, kind, rng.choice([UNKNOWN, ZERO_SELECTOR]), value)
    elif kind == 'unknownWords':
        words = b''.join(word(rng.choice([0, 1, 2 ** 255, MASK - 1]))
                         for _ in range(rng.randrange(1, 4)))
        default(plan, kind, UNKNOWN + words, value)
    elif kind == 'short':
        default(plan, kind, rng.randbytes(rng.choice([1, 2, 3, 5, 36, 37])), value)
    elif rng.randrange(2):
        # Bytes after the arguments of a payable function are ignored by the decoder.
        call(plan, 'deposit', value=value, extra=rng.randbytes(rng.randrange(1, 40)))
    else:
        call(plan, 'increment', [rng.choice(BYS)], extra=rng.randbytes(rng.randrange(1, 40)))


def plan(variant, count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = t.Plan(target, len(accounts), aligned)
    deterministic(built, aligned)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        random_call(built, rng, aligned)
    return built.calls


def accepted(target, sender, amount):
    """The log `Accepted(sender, amount)` emitted by the contract at `target`."""
    return (int(target, 16), (int.from_bytes(ACCEPTED, 'big'), int(sender, 16)), word(amount))


def expected(variant, state, data, value, sender, target):
    """What the contract must do with this call: `(tag, status, return data, events, new state)`.
    The state is `(total, count, balance)`; a revert of any kind leaves it unchanged, the value
    included. An independent statement of the fixture and of solc's dispatcher."""
    total, count, balance = state
    nothing = ('revert', b'', [], state)

    def log(amount):
        return [accepted(target, sender, amount)]

    if len(data) >= 4 and data[:4] in BY_SELECTOR:
        name, arguments = BY_SELECTOR[data[:4]], data[4:]
        if value and name in NONPAYABLE:
            return ('callvalue-revert', *nothing)
        if name in ('depositUpTo', 'increment') and len(arguments) < 32:
            return ('truncated-revert', *nothing)
        if name == 'deposit':
            return ('deposit-value' if value else 'deposit', 'ok', b'', log(value),
                    ((total + value) % MASK, count + 1, balance + value))
        if name == 'depositUpTo':
            if value > int.from_bytes(arguments[:32], 'big'):
                return ('limit-revert', *nothing)
            return ('depositUpTo-value' if value else 'depositUpTo', 'ok', b'', [],
                    ((total + value) % MASK, count + 1, balance + value))
        if name == 'peek':
            return ('peek-value' if value else 'peek', 'ok', word(value) + word(balance + value),
                    [], (total, count, balance + value))
        if name == 'increment':
            return ('increment', 'ok', b'', [],
                    (total, (count + int.from_bytes(arguments[:32], 'big')) % MASK, balance))
        return ('read', 'ok', word(total) + word(count) + word(balance), [], state)
    has_receive = variant in ('receive', 'both')
    has_fallback = variant in ('fallback', 'both')
    suffix = '-value' if value else ''
    if has_receive and not data:
        return ('receive' + suffix, 'ok', b'', log(value),
                ((total + value) % MASK, count + COUNT_RECEIVE, balance + value))
    if has_fallback:
        if variant == 'both':
            # The fallback of this variant is not payable.
            if value:
                return ('fallback-callvalue-revert', *nothing)
            return ('fallback', 'ok', b'', [], (total, count + COUNT_FALLBACK, balance))
        return ('fallback' + suffix, 'ok', b'', log(value),
                ((total + value) % MASK, count + COUNT_FALLBACK, balance + value))
    return ('default-revert' + suffix, *nothing)


COMMON = {'deposit', 'deposit-value', 'depositUpTo', 'depositUpTo-value', 'limit-revert', 'peek',
          'peek-value', 'increment', 'callvalue-revert', 'truncated-revert', 'read'}
REQUIRED = {
    'none': COMMON | {'default-revert', 'default-revert-value'},
    'fallback': COMMON | {'fallback', 'fallback-value'},
    'receive': COMMON | {'receive', 'receive-value', 'default-revert', 'default-revert-value'},
    'both': COMMON | {'receive', 'receive-value', 'fallback', 'fallback-callvalue-revert'},
}


def observed_logs(row):
    return [(int(log['address'], 16), tuple(int(topic, 16) for topic in log['topics']),
             bytes.fromhex(log['data'][2:])) for log in row['events']]


def check_variant(variant, rows, calls):
    """solc's own answers match the model for every call, and the plan met every outcome the
    variant has."""
    t.require_statuses(rows)
    state, tags, credited = (0, 0, 0), set(), False
    for tx, row in zip(calls, rows, strict=True):
        data, value = bytes.fromhex(tx['data'][2:]), int(tx['value'], 16)
        tag, status, returned, logs, after = expected(variant, state, data, value, tx['sender'],
                                                      tx['target'])
        tags.add(tag)
        if row['status'] != status or bytes.fromhex(row['data'][2:]) != returned:
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): solc answered '
                               f'{row["status"]} {row["data"]}, the model expects {status} '
                               f'0x{returned.hex()}')
        if observed_logs(row) != [(a, tuple(topics), payload) for a, topics, payload in logs]:
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): solc logged '
                               f'{row["events"]}, the model expects {logs}')
        slots = {int(slot, 16): int(content, 16) for owner, slot, content in row['storage']
                 if int(owner, 16) == int(tx['target'], 16)}
        for index, content in enumerate(after[:2]):
            if slots.get(index, content) != content:
                raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}, {tag}): storage '
                                   f'slot {index} is {slots[index]}, the model expects {content}')
        credited = credited or after[2] != 0
        state = after
    if not credited:
        raise HarnessError('no value reached the contract: the credit is unexercised')
    missing = REQUIRED[variant] - tags
    if missing:
        raise HarnessError(f'the plan never met {sorted(missing)} for variant {variant}')


def setup(accounts):
    return t.Setup(self_balance=0)


def campaign(variant):
    name = NAMES[variant]

    def plan_variant(count, seed, target, accounts, aligned):
        return plan(variant, count, seed, target, accounts, aligned)

    def check(rows, calls):
        check_variant(variant, rows, calls)

    return t.Campaign(
        f'payable-dispatch-{variant}',
        'value-bearing calls and the default entry points (`receive`, `fallback`, neither): '
        'source EVM / Denote / compiled model on empty or word-aligned calldata, source EVM / '
        'compiled model on raw calldata',
        FIXTURE, Path(f'Contracts/SolidityImportSmoke/PayableDispatch{name}SequenceModel.lean'),
        f'PayableDispatch{name}', plan_variant, MINIMUM_TRANSACTIONS, 2449, setup=setup,
        mutant=MUTANT, raw=True, check=check, functions=FUNCTIONS)


CAMPAIGNS = {variant: campaign(variant) for variant in NAMES}


def main():
    return t.main_variants('payable-dispatch', CAMPAIGNS, __doc__)


if __name__ == '__main__':
    sys.exit(main())
