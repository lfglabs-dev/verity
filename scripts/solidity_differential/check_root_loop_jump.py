"""`break` and `continue` in root `for` loops through source EVM, Denote and compiled model, on the
four solc pipelines.

The fixture (`RootLoopJumpSequence.sol`) jumps in the first, a middle and the last iteration of a
counter loop, or never; from `if` / `else` branches and nested blocks; with both jumps in one loop
over a calldata array; from an inner loop that must not leave the outer one; beside a `return`;
over counters that start above zero, step by two, count down, or run to a storage array's length;
and in a batch over a calldata `address[]` whose body makes typed external calls on a vault, a
`view` quote and a state-changing claim, skipping empty positions and stopping once the vault has
no room left.

The vaults are real contracts (`SelectorCallResponder.sol` on the EVM side,
`selector-call-responder-v1` in Denote): one with room, one with none, one whose quote reverts with
data, one whose claim reverts with data, one whose quote is a byte short, plus an account without
code and a fixture with no vault set. Every call of the plan carries what solc must answer for it
(`expectation`: status, return data and the events, from an independent model of the fixture), so
agreement is never vacuous, and the model records which jump was taken at which iteration: the
check refuses a plan that misses a shape.

The campaign runs A/B/C on word-aligned calldata (every argument is a word or an array of words).
`--negative-control` replaces the compiled route with solc's bytecode for the fixture with one
`break` turned into `continue`, which must diverge.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .check_selector_responder import FAIL, VIEW, entry, selector as selector_word, table_storage
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/RootLoopJumpSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/RootLoopJumpSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/SelectorCallResponder.sol')
CONTRACT = 'RootLoopJumpFixture'
MINIMUM_TRANSACTIONS = 190
MUTANT = ('if (i == stop) break;\n            hits += 1;\n            emit Visited(i, hits);',
          'if (i == stop) continue;\n            hits += 1;\n            emit Visited(i, hits);')
QUOTA, CLAIM = selector_word('quota(address)'), selector_word('claim(address,uint256)')
# One vault per table: (quota, claim) entries of `SelectorCallResponder`.
OPEN, FULL, QUOTA_REVERT, CLAIM_REVERT, SHORT_QUOTA = range(5)
TABLES = [
    entry(QUOTA, VIEW, 32, 6) + entry(CLAIM, 0, 32, 9),
    entry(QUOTA, VIEW, 32, 0) + entry(CLAIM, 0, 32, 9),
    entry(QUOTA, VIEW | FAIL, 4, 0xdeadbeef << 224) + entry(CLAIM, 0, 32, 9),
    entry(QUOTA, VIEW, 32, 6) + entry(CLAIM, FAIL, 32, 7),
    entry(QUOTA, VIEW, 31, 5) + entry(CLAIM, 0, 32, 9),
]
NO_CODE, UNSET = 'no code', 'unset'
ROOM, PAID = 6, 9
USERS = ['0x' + '00' * 19 + f'a{k}' for k in range(1, 5)]
VISITED = '0x' + keccak(text='Visited(uint256,uint256)').hex()
MOVED = '0x' + keccak(text='Moved(address,uint256,uint256)').hex()
EMPTY_BATCH = keccak(text='EmptyBatch()')[:4]
SIGNATURES = {
    'setVault': ('setVault(address)', ['address']),
    'setCap': ('setCap(uint256)', ['uint256']),
    'credit': ('credit(address,uint256)', ['address', 'uint256']),
    'push': ('push(uint256)', ['uint256']),
    'breakAt': ('breakAt(uint256,uint256)', ['uint256'] * 2),
    'continueAt': ('continueAt(uint256,uint256)', ['uint256'] * 2),
    'sumUntil': ('sumUntil(uint256[])', ['uint256[]']),
    'nested': ('nested(uint256,uint256,uint256)', ['uint256'] * 3),
    'findAfter': ('findAfter(uint256,uint256,uint256)', ['uint256'] * 3),
    'firstSquareAbove': ('firstSquareAbove(uint256,uint256,uint256)', ['uint256'] * 3),
    'bodyStepBreak': ('bodyStepBreak(uint256,uint256)', ['uint256'] * 2),
    'fromStart': ('fromStart(uint256,uint256,uint256)', ['uint256'] * 3),
    'strideAt': ('strideAt(uint256,uint256,uint256)', ['uint256'] * 3),
    'countdown': ('countdown(uint256,uint256,uint256)', ['uint256'] * 3),
    'scanItems': ('scanItems(uint256)', ['uint256']),
    'migrate': ('migrate(address[])', ['address[]']),
    'read': ('read(address)', ['address']),
}
# Every loop root, with the jumps its plan must take: (kind, place); a `none` kind is a full run.
FIRST, MIDDLE, LAST = 'first', 'middle', 'last'
REQUIRED = {
    'breakAt': {('break', FIRST), ('break', MIDDLE), ('break', LAST), ('none', None)},
    'continueAt': {('continue', FIRST), ('continue', MIDDLE), ('continue', LAST), ('none', None)},
    'sumUntil': {('continue', FIRST), ('continue', MIDDLE), ('break', FIRST), ('break', MIDDLE),
                 ('none', None)},
    'nested': {('continue', MIDDLE), ('break', FIRST), ('outer-break', MIDDLE),
               ('outer-break', LAST), ('none', None)},
    'findAfter': {('continue', FIRST), ('continue', MIDDLE), ('none', None)},
    'firstSquareAbove': {('break', FIRST), ('break', MIDDLE), ('break', LAST), ('none', None)},
    'bodyStepBreak': {('break', FIRST), ('break', MIDDLE), ('break', LAST), ('none', None)},
    'fromStart': {('break', FIRST), ('break', MIDDLE), ('none', None)},
    'strideAt': {('continue', FIRST), ('continue', MIDDLE), ('break', MIDDLE), ('none', None)},
    'countdown': {('continue', FIRST), ('continue', MIDDLE), ('break', MIDDLE), ('none', None)},
    'scanItems': {('continue', FIRST), ('continue', MIDDLE), ('break', MIDDLE)},
    'migrate': {('continue', FIRST), ('continue', MIDDLE), ('break', FIRST), ('break', MIDDLE),
                ('none', None)},
}


def word(value):
    return value.to_bytes(32, 'big')


def address_word(account):
    return bytes(12) + bytes.fromhex(account[2:])


def place(position, count):
    """Where in a loop of `count` iterations the `position`-th iteration (from 0) is."""
    return FIRST if position == 0 else LAST if position == count - 1 else MIDDLE


class State:
    """The fixture's storage, as the transactions so far leave it."""

    def __init__(self, accounts):
        self.accounts = accounts
        self.hits = self.total = self.last = self.cap = 0
        self.items, self.balances, self.vault = [], {}, UNSET

    def vault_account(self):
        return t.EMPTY if self.vault == NO_CODE else self.accounts[self.vault]

    def install(self, vault):
        self.vault = vault
        return t.EMPTY if vault == NO_CODE else self.accounts[vault]


class Outcome:
    """What solc must answer for one call: status, return data, events and the jumps taken."""

    def __init__(self, status='ok', data=b'', events=(), jumps=()):
        self.status, self.data, self.events, self.jumps = status, data, list(events), set(jumps)

    def pinned(self):
        return {'status': self.status, 'data': '0x' + self.data.hex(),
                'events': [[topics, '0x' + payload.hex()] for topics, payload in self.events],
                'jumps': sorted([kind, where] for kind, where in self.jumps)}


def visited(index, value):
    return [VISITED], word(index) + word(value)


def break_at(s, n, stop):
    events, jumps = [], set()
    for i in range(n):
        if i == stop:
            jumps.add(('break', place(i, n)))
            break
        s.hits += 1
        events.append(visited(i, s.hits))
    if not jumps:
        jumps.add(('none', None))
    s.last = n * 1000 + stop
    return Outcome(events=events, jumps=jumps)


def continue_at(s, n, skip):
    events, jumps = [], set()
    for i in range(n):
        if i == skip:
            jumps.add(('continue', place(i, n)))
            continue
        s.total += i + 1
        events.append(visited(i, s.total))
    return Outcome(events=events, jumps=jumps or {('none', None)})


def sum_until(s, xs):
    total, seen, events, jumps = 0, 0, [], set()
    for i, x in enumerate(xs):
        if x == 0:
            jumps.add(('continue', place(i, len(xs))))
            continue
        seen += 1
        total += x
        if total > s.cap:
            s.last = i
            jumps.add(('break', place(i, len(xs))))
            break
        events.append(visited(i, total))
        s.hits += 1
    s.total = total
    return Outcome(data=word(seen * 1000 + total), events=events, jumps=jumps or {('none', None)})


def nested(s, n, m, stop):
    count, jumps = 0, set()
    for i in range(n):
        if i == 1:
            jumps.add(('continue', place(i, n)))
            continue
        for j in range(m):
            if j == stop:
                jumps.add(('break', place(j, m)))
                break
            count += 1
        count += 100
        if count > 250:
            jumps.add(('outer-break', place(i, n)))
            break
    s.hits = count
    return Outcome(data=word(count), jumps=jumps or {('none', None)})


def find_after(s, n, skip, target):
    jumps = set()
    for i in range(n):
        if i == skip:
            jumps.add(('continue', place(i, n)))
            continue
        s.hits += 1
        if i == target:
            return Outcome(data=word(i * 10 + 1), jumps=jumps or {('none', None)})
    return Outcome(data=word(7), jumps=jumps or {('none', None)})


def first_square_above(s, n, threshold, budget):
    for i in range(n):
        s.hits += 1
        if i * i > threshold:
            return Outcome(data=word(i), jumps={('none', None)})
        if i + 1 > budget:
            return Outcome(data=word(777), jumps={('break', place(i, n))})
    return Outcome(data=word(777), jumps={('none', None)})


def body_step_break(s, n, stop):
    events, jumps = [], set()
    for i in range(n):
        if i == stop:
            jumps.add(('break', place(i, n)))
            break
        s.hits += 2
        events.append(visited(i, s.hits))
    return Outcome(events=events, jumps=jumps or {('none', None)})


def from_start(s, start, n, stop):
    events, jumps, count = [], set(), max(n - start, 0)
    for i in range(start, n):
        if i == stop:
            jumps.add(('break', place(i - start, count)))
            break
        s.hits += i
        events.append(visited(i, s.hits))
    return Outcome(events=events, jumps=jumps or {('none', None)})


def stride_at(s, n, skip, stop):
    order, events, jumps = list(range(0, n, 2)), [], set()
    for position, i in enumerate(order):
        if i == skip:
            jumps.add(('continue', place(position, len(order))))
            continue
        if i == stop:
            jumps.add(('break', place(position, len(order))))
            break
        s.total += i
        events.append(visited(i, s.total))
    return Outcome(events=events, jumps=jumps or {('none', None)})


def countdown(s, n, skip, stop):
    order, events, jumps = list(range(n, 0, -1)), [], set()
    for position, i in enumerate(order):
        if i == skip:
            jumps.add(('continue', place(position, len(order))))
            continue
        if i == stop:
            jumps.add(('break', place(position, len(order))))
            break
        s.total += i
        events.append(visited(i, s.total))
    return Outcome(events=events, jumps=jumps or {('none', None)})


def scan_items(s, limit):
    total, jumps = 0, set()
    for position, item in enumerate(s.items):
        if item == 0:
            jumps.add(('continue', place(position, len(s.items))))
            continue
        total += item
        if total > limit:
            jumps.add(('break', place(position, len(s.items))))
            break
    s.last = total
    return Outcome(data=word(total), jumps=jumps or {('none', None)})


def migrate(s, users):
    """The batch over `users` against the installed vault; a revert undoes every write."""
    if s.vault == UNSET:
        return Outcome('revert', EMPTY_BATCH)
    events, jumps, balances, total = [], set(), dict(s.balances), s.total
    for position, user in enumerate(users):
        shares = balances.get(user, 0)
        if shares == 0:
            jumps.add(('continue', place(position, len(users))))
            continue
        if s.vault == NO_CODE or s.vault == SHORT_QUOTA:
            return Outcome('revert')
        if s.vault == QUOTA_REVERT:
            return Outcome('revert', bytes.fromhex('deadbeef'))
        room = 0 if s.vault == FULL else ROOM
        if room == 0:
            jumps.add(('break', place(position, len(users))))
            break
        shares = min(shares, room)
        balances[user] -= shares
        if s.vault == CLAIM_REVERT:
            return Outcome('revert', word(7))
        total += PAID
        events.append(([MOVED, '0x' + address_word(user).hex()], word(shares) + word(PAID)))
    s.balances, s.total = balances, total
    return Outcome(events=events, jumps=jumps or {('none', None)})


def expectation(s, root, args):
    """The outcome solc must produce for `root(args)` on state `s`, which it then advances."""
    if root == 'setCap':
        s.cap = args[0]
        return Outcome()
    if root == 'credit':
        s.balances[args[0]] = s.balances.get(args[0], 0) + args[1]
        return Outcome()
    if root == 'push':
        s.items.append(args[0])
        return Outcome()
    if root == 'read':
        return Outcome(data=word(s.balances.get(args[0], 0)) + word(s.hits) + word(s.total)
                       + word(s.last))
    return {'breakAt': break_at, 'continueAt': continue_at, 'sumUntil': sum_until,
            'nested': nested, 'findAfter': find_after, 'firstSquareAbove': first_square_above,
            'bodyStepBreak': body_step_break, 'fromStart': from_start, 'strideAt': stride_at, 'countdown': countdown,
            'scanItems': scan_items, 'migrate': migrate}[root](s, *args)


def call(plan, state, root, args):
    signature, types = SIGNATURES[root]
    entry_ = plan.add(signature, types, args)
    entry_['expect'] = expectation(state, root, args).pinned()
    return entry_


def vault_call(plan, state, vault):
    """`setVault` of vault `vault` (an index, `NO_CODE`)."""
    account = t.EMPTY if vault == NO_CODE else state.accounts[vault]
    signature, types = SIGNATURES['setVault']
    entry_ = plan.add(signature, types, [account])
    state.vault = vault
    entry_['expect'] = Outcome().pinned()
    return entry_


def deterministic(plan, state):
    call(plan, state, 'migrate', [[USERS[0]]])  # no vault yet: `EmptyBatch`
    call(plan, state, 'setCap', [10])
    for item in (0, 3, 0, 5, 2, 9):
        call(plan, state, 'push', [item])
    for n, stop in ((0, 0), (4, 0), (4, 2), (4, 3), (4, 4), (4, 9), (1, 0), (1, 1)):
        call(plan, state, 'breakAt', [n, stop])
    for n, skip in ((4, 0), (4, 2), (4, 3), (4, 9), (0, 0), (1, 0), (3, 1)):
        call(plan, state, 'continueAt', [n, skip])
    for cap, xs in ((10, [3, 0, 4, 5, 6]), (10, [0, 3, 4, 5, 6]), (10, [1, 2, 3]), (10, [0, 0]),
                    (10, []), (0, [5]), (0, [0, 5, 6]), (100, [7, 0, 0, 9, 0])):
        call(plan, state, 'setCap', [cap])
        call(plan, state, 'sumUntil', [xs])
    for n, m, stop in ((3, 3, 1), (3, 3, 5), (4, 2, 0), (0, 3, 1), (1, 3, 0), (2, 2, 1), (3, 0, 0),
                       (5, 3, 9), (4, 3, 9), (3, 3, 9)):
        call(plan, state, 'nested', [n, m, stop])
    for n, skip, target in ((5, 1, 3), (5, 3, 3), (5, 9, 9), (5, 0, 0), (0, 0, 0), (5, 2, 4)):
        call(plan, state, 'findAfter', [n, skip, target])
    for n, threshold, budget in ((6, 4, 999), (6, 100, 2), (3, 100, 2), (3, 100, 0), (6, 100, 999),
                                 (0, 4, 1), (4, 0, 999)):
        call(plan, state, 'firstSquareAbove', [n, threshold, budget])
    for n, stop in ((4, 0), (4, 2), (4, 3), (4, 4), (4, 9), (0, 0), (1, 0)):
        call(plan, state, 'bodyStepBreak', [n, stop])
    for start, n, stop in ((2, 6, 4), (2, 6, 2), (2, 6, 9), (5, 3, 9), (0, 4, 0), (3, 4, 3)):
        call(plan, state, 'fromStart', [start, n, stop])
    for n, skip, stop in ((9, 2, 6), (9, 9, 9), (9, 0, 4), (9, 0, 0), (9, 8, 9), (2, 0, 9), (0, 0, 0)):
        call(plan, state, 'strideAt', [n, skip, stop])
    for n, skip, stop in ((6, 4, 2), (6, 9, 9), (6, 6, 3), (6, 1, 1), (6, 5, 9), (1, 1, 1), (0, 0, 0)):
        call(plan, state, 'countdown', [n, skip, stop])
    for limit in (4, 8, 100, 0):
        call(plan, state, 'scanItems', [limit])
    call(plan, state, 'read', [USERS[0]])
    for vault in (OPEN, FULL, QUOTA_REVERT, CLAIM_REVERT, SHORT_QUOTA, NO_CODE):
        vault_call(plan, state, vault)
        for user, amount in zip(USERS, (3, 0, 8, 5)):
            call(plan, state, 'credit', [user, amount])
        for users in ([], [USERS[1], USERS[1], USERS[0], USERS[2]], [USERS[1], USERS[3], USERS[2]],
                      [USERS[0], USERS[1], USERS[2], USERS[3]], [USERS[1]], [USERS[1], USERS[1]],
                      [USERS[2], USERS[0]]):
            call(plan, state, 'migrate', [users])
        for user in USERS:
            call(plan, state, 'read', [user])


def plan(count, seed, target, accounts, aligned):
    if not aligned:
        raise HarnessError('this campaign runs word-aligned calldata only')
    rng = random.Random(seed)
    built, state = t.Plan(target, len(accounts), aligned), State(accounts)
    deterministic(built, state)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    names = ['breakAt', 'continueAt', 'sumUntil', 'nested', 'findAfter', 'firstSquareAbove',
             'bodyStepBreak', 'fromStart', 'strideAt', 'countdown', 'scanItems', 'migrate', 'credit', 'setCap',
             'push', 'setVault', 'read']
    while len(built.calls) < count:
        root = rng.choice(names)
        small = lambda: rng.randrange(0, 7)
        if root in ('breakAt', 'continueAt', 'bodyStepBreak'):
            args = [small(), small()]
        elif root == 'sumUntil':
            args = [[rng.choice([0, 0, 1, 2, 3, 5]) for _ in range(small())]]
        elif root in ('nested', 'findAfter', 'strideAt', 'countdown'):
            args = [small(), small(), small()]
        elif root == 'firstSquareAbove':
            args = [small(), rng.randrange(0, 20), rng.randrange(0, 30)]
        elif root == 'fromStart':
            args = [small(), small(), small()]
        elif root == 'scanItems':
            args = [rng.randrange(0, 20)]
        elif root == 'migrate':
            args = [[rng.choice(USERS) for _ in range(rng.randrange(0, 5))]]
        elif root == 'credit':
            args = [rng.choice(USERS), rng.randrange(0, 9)]
        elif root == 'setCap':
            args = [rng.randrange(0, 12)]
        elif root == 'push':
            args = [rng.choice([0, 0, 1, 2, 4])]
        elif root == 'setVault':
            vault = rng.choice([*range(len(TABLES)), NO_CODE])
            vault_call(built, state, vault)
            continue
        else:
            args = [rng.choice(USERS)]
        call(built, state, root, args)
    return built.calls


def setup(accounts):
    storage = tuple(row for account, table in zip(accounts, TABLES, strict=True)
                    for row in table_storage(account, table))
    environment = {'program': 'selector-call-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16))], 'gas': '1000000'}
    return t.Setup(storage=storage, environment=environment)


def check(rows, calls):
    """solc's own answers match the model on every call, and every loop shape was exercised."""
    t.require_statuses(rows)
    seen = {}
    for tx, row in zip(calls, rows, strict=True):
        want = tx['expect']
        events = [[[topic.lower() for topic in event['topics']], event['data'].lower()]
                  for event in row['events']]
        if (row['status'], row['data'].lower()) != (want['status'], want['data']) \
                or events != want['events']:
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}): solc answered '
                               f'{row["status"]} {row["data"]} {events}, the loop model predicts '
                               f'{want}')
        seen.setdefault(tx['function'], set()).update(map(tuple, want['jumps']))
    missing = {root: sorted(required - seen.get(root, set()), key=str)
               for root, required in REQUIRED.items() if required - seen.get(root, set())}
    if missing:
        raise HarnessError(f'the plan misses loop shapes: {missing}')


CAMPAIGN = t.Campaign(
    'root-loop-jump',
    '`break` and `continue` in root `for` loops: source EVM / Denote / compiled model on '
    'word-aligned calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3517,
    helpers=tuple(t.Helper(RESPONDER.name, 'SelectorCallResponder', ('uint256[]',), (table,))
                  for table in TABLES),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
