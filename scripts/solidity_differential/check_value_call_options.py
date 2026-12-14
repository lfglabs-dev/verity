"""Call options `{value: v}` and calldata-bytes event arguments, through source EVM, Denote and
compiled model, on the four solc pipelines.

The fixture (`ValueCallOptionsSequence.sol`) makes typed calls `I(a).f{value: v}(args)` to
`payable` interface functions without return values (the value `msg.value`, a parameter drawn
from the fixture's balance, and a checked sum `a + b` beside an argument that reverts, to pin the
evaluation order; the arguments positional, named in declared order and named out of order), and
low-level calls `a.call{value: v}(payload)` whose results are assigned to existing locals: the
function's named results (once, and twice in a row, the second call sending the first one's
return data), declared locals, and either component elided. It also emits events whose arguments
are `bytes4(d)` and `keccak256(d)` of a `bytes calldata` `d`, positional and named.

solc: a typed call evaluates the receiver, the value, then the arguments, and encodes the
arguments in parameter order whatever order they are written in; it reverts with empty data when
the target has no code (the value unsent) and forwards a failed call's return data (an
underfunded call fails with none); a low-level call succeeds on an account without code and
returns its return data or the zero-length array.

The callees are real contracts: the recording value responders
(`ExternalCodeAndLowLevelCallResponder.sol` on the EVM side, `recording-value-call-responder-v1`
in Denote), payable fallbacks answering every call with a configured word, success or revert,
that record the call count, the calldata size, its first four words and `callvalue()` in their
storage, so a wrong value, selector or argument order is compared; plus an account without code
and the sender EOA. The fixture holds a balance (`Setup.self_balance`), so call values come from
parameters. `wrap` is the one payable root among the imported ones (it is imported payable, as
solc compiles it), but no transaction sends it a value: `msg.value` is always zero here
(`check_payable_root.py` sends values to payable roots).

Every call is pinned where solc's answer can be stated independently of the routes (the order
probe, the account without code, an underfunded call, a failing callee), the check refuses a
plan in which no callee recorded a non-zero value, and the campaign runs A/B/C on word-aligned
calldata (every `bytes` is padded to words). `--negative-control` replaces the compiled route
with solc's bytecode for the fixture with the value of `relayFrom` halved, which must diverge.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .check_selector_responder import address
from .check_yul_memory_call import RESPONDERS
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/ValueCallOptionsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ValueCallOptionsSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/ExternalCodeAndLowLevelCallResponder.sol')
CONTRACT = 'ValueCallOptionsFixture'
MINIMUM_TRANSACTIONS = 192
MUTANT = ('(success, returnData) = target.call{value: amount}(data);',
          '(success, returnData) = target.call{value: amount / 2}(data);')
INITIAL_BALANCE = 10_000
UNDERFUNDED = 10 ** 6
# The responder that reverts with four bytes, and the one that answers with nothing.
FAILING = 6
SILENT = 2
PANIC_11 = bytes.fromhex('4e487b71') + (0x11).to_bytes(32, 'big')
PAYLOADS = [b'', b'\x01', b'\x01\x02\x03', bytes(range(4)), bytes(range(5)), bytes(range(31)),
            bytes(range(32)), bytes(range(33)), bytes(range(40)), bytes(range(100))]
SIGNATURES = {
    'wrap': ('wrap(address)', ['address']),
    'wrapFor': ('wrapFor(address,uint256)', ['address', 'uint256']),
    'wrapOrder': ('wrapOrder(address,uint256,uint256)', ['address', 'uint256', 'uint256']),
    'wrapNamed': ('wrapNamed(address,uint256,uint256)', ['address', 'uint256', 'uint256']),
    'wrapReordered': ('wrapReordered(address,uint256,uint256)', ['address', 'uint256', 'uint256']),
    'wrapPositional': ('wrapPositional(address,uint256,uint256)',
                       ['address', 'uint256', 'uint256']),
    'relay': ('relay(address,bytes)', ['address', 'bytes']),
    'relayFrom': ('relayFrom(address,uint256,bytes)', ['address', 'uint256', 'bytes']),
    'relayTwice': ('relayTwice(address,address,uint256,bytes)',
                   ['address', 'address', 'uint256', 'bytes']),
    'transfer': ('transfer(address,uint256)', ['address', 'uint256']),
    'transferStatus': ('transferStatus(address,uint256)', ['address', 'uint256']),
    'transferData': ('transferData(address,uint256,bytes)', ['address', 'uint256', 'bytes']),
    'forward': ('forward(address,uint256,bytes)', ['address', 'uint256', 'bytes']),
    'forwardNamed': ('forwardNamed(address,uint256,bytes)', ['address', 'uint256', 'bytes']),
    'hashed': ('hashed(address,uint256,bytes)', ['address', 'uint256', 'bytes']),
    'read': ('read()', []),
}


def word(value):
    return value.to_bytes(32, 'big')


def rejected(value):
    return keccak(text='Rejected(uint256)')[:4] + word(value)


def helper(shape):
    return t.Helper(RESPONDER.name, 'RecordingValueCallResponder',
                    ('uint256', 'bool', 'uint256'), shape)


def call(plan, root, args, *, status=None, data=None):
    """Add `root(args)`; `status` and `data` are what solc must answer, where it is known."""
    signature, types = SIGNATURES[root]
    entry = plan.add(signature, types, args)
    if status is not None:
        entry['expect'] = {'status': status, 'data': data}
    return entry


def typed_shapes(plan, index, target):
    """Every typed value-call root against one target, the value drawn from the balance."""
    call(plan, 'wrap', [target])
    call(plan, 'wrapFor', [target, 5 + index])
    call(plan, 'wrapNamed', [target, index + 1, 3 + index])
    call(plan, 'wrapReordered', [target, index + 1, 3 + index])
    call(plan, 'wrapPositional', [target, 2 + index, 4 + index])
    call(plan, 'wrapOrder', [target, 11 + index, 1])


def low_level_shapes(plan, index, target):
    """Every low-level assignment root against one target."""
    data = PAYLOADS[index % len(PAYLOADS)]
    call(plan, 'relay', [target, data])
    call(plan, 'relayFrom', [target, 2 + index, data])
    call(plan, 'transfer', [target, 1 + index])
    call(plan, 'transferStatus', [target, index])
    call(plan, 'transferData', [target, 3 + index, data])


def deterministic(plan, targets):
    for index, target in enumerate(targets):
        typed_shapes(plan, index, target)
        low_level_shapes(plan, index, target)
        call(plan, 'forward', [target, index, PAYLOADS[index % len(PAYLOADS)]])
    responders = targets[:len(RESPONDERS)]
    # The value is evaluated before the arguments: the sum overflows (Panic 0x11) although the
    # argument also reverts; without the overflow the argument's error is the answer.
    call(plan, 'wrapOrder', [responders[0], 7, 2 ** 256 - 7],
         status='revert', data='0x' + PANIC_11.hex())
    call(plan, 'wrapOrder', [responders[0], 7, 1], status='revert', data='0x' + rejected(7).hex())
    # An account without code (or an EOA) reverts with empty data, the value unsent; an
    # underfunded call fails without reaching the callee and forwards no data.
    call(plan, 'wrapFor', [t.EMPTY, 5], status='revert', data='0x')
    call(plan, 'wrapFor', [t.SENDER, 5], status='revert', data='0x')
    call(plan, 'wrapFor', [responders[0], UNDERFUNDED], status='revert', data='0x')
    call(plan, 'wrapReordered', [responders[0], 1, UNDERFUNDED], status='revert', data='0x')
    # Low-level calls report their failure instead of reverting.
    call(plan, 'transfer', [responders[0], UNDERFUNDED], status='ok', data='0x' + word(0).hex())
    call(plan, 'transfer', [t.EMPTY, 5], status='ok', data='0x' + word(1).hex())
    call(plan, 'transferStatus', [responders[FAILING], 1],
         status='revert', data='0x' + rejected(1).hex())
    call(plan, 'transferStatus', [t.EMPTY, 1], status='ok', data='0x' + word(1).hex())
    # Two calls into the same results.
    for first, second in ((0, 1), (FAILING, 0), (0, FAILING), (SILENT, 3), (4, 5)):
        call(plan, 'relayTwice',
             [targets[first], targets[second], 1 + first, PAYLOADS[3 + first % 4]])
    call(plan, 'relayTwice', [t.EMPTY, responders[0], 2, PAYLOADS[3]])
    call(plan, 'relayTwice', [responders[0], t.EMPTY, 2, PAYLOADS[3]])
    # Event arguments: `bytes4(d)` pads a short `d` with zeros, `keccak256(d)` hashes all of it.
    for shape in PAYLOADS:
        call(plan, 'forward', [responders[0], len(shape), shape])
        call(plan, 'forwardNamed', [responders[0], len(shape), shape])
        call(plan, 'hashed', [responders[1], len(shape), shape])
    call(plan, 'read', [])


def random_args(rng, root, targets):
    amounts = [0, 1, 7, 25, UNDERFUNDED]
    pick, amount, shape = rng.choice(targets), rng.choice(amounts), rng.choice(PAYLOADS)
    return {
        'wrap': [pick],
        'wrapFor': [pick, amount],
        'wrapOrder': [pick, rng.choice([0, 1, 6, 7, 8, 25]),
                      rng.choice([0, 1, 7, 2 ** 256 - 7, 2 ** 256 - 1])],
        'wrapNamed': [pick, rng.randrange(3), amount],
        'wrapReordered': [pick, rng.randrange(3), amount],
        'wrapPositional': [pick, amount, rng.randrange(3)],
        'relay': [pick, shape],
        'relayFrom': [pick, amount, shape],
        'relayTwice': [pick, rng.choice(targets), amount, shape],
        'transfer': [pick, amount],
        'transferStatus': [pick, amount],
        'transferData': [pick, amount, shape],
        'forward': [pick, amount, shape],
        'forwardNamed': [pick, amount, shape],
        'hashed': [pick, amount, shape],
        'read': [],
    }[root]


def plan(count, seed, target, accounts, aligned):
    if not aligned:
        raise HarnessError('this campaign runs word-aligned calldata only')
    rng = random.Random(seed)
    targets = [*accounts, t.EMPTY, t.SENDER]
    built = t.Plan(target, len(accounts), aligned)
    deterministic(built, targets)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    names = list(SIGNATURES)
    while len(built.calls) < count:
        root = rng.choice(names)
        call(built, root, random_args(rng, root, targets))
    return built.calls


def setup(accounts):
    storage = tuple((account, '0x' + slot.to_bytes(32, 'big').hex(),
                     '0x' + int(value).to_bytes(32, 'big').hex())
                    for account, words in zip(accounts, RESPONDERS, strict=True)
                    for slot, value in enumerate(words))
    environment = {'program': 'recording-value-call-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   # The sender is an EOA: a call that reaches it succeeds with no effect.
                   'emptyAccounts': [str(int(t.EMPTY, 16)), str(int(t.SENDER, 16))],
                   'gas': '1000000'}
    return t.Setup(storage=storage, balances=((address(0), INITIAL_BALANCE),),
                   environment=environment, self_balance=INITIAL_BALANCE)


def check(rows, calls):
    """solc's own answers match every pinned expectation, a callee recorded a non-zero value (so
    the value option reached it), and both statuses occurred."""
    t.require_statuses(rows)
    valued = False
    for tx, row in zip(calls, rows, strict=True):
        want = tx.get('expect')
        if want is not None and (row['status'], row['data'].lower()) != (want['status'],
                                                                         want['data']):
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}): solc answered '
                               f'{row["status"]} {row["data"]}, expected {want}')
        # Slot 9 of a responder records the last `callvalue()`.
        valued = valued or any(int(slot, 16) == 9 and int(value, 16) != 0
                               for _, slot, value in row['storage'])
    if not valued:
        raise HarnessError('no callee recorded a non-zero value: the value option is unexercised')


CAMPAIGN = t.Campaign(
    'value-call-options',
    'call options `{value: v}` on typed and low-level calls and calldata-bytes event arguments: '
    'source EVM / Denote / compiled model on word-aligned calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 2603,
    helpers=tuple(helper(shape) for shape in RESPONDERS),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
