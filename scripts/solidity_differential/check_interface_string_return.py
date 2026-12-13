"""A typed external `view` call returning `string` / `bytes` inside `string.concat`,
`bytes.concat` and `abi.encodePacked`, through source EVM, Denote and compiled model, on the four
solc pipelines.

The fixture (`InterfaceStringReturnSequence.sol`) prefixes a callee's `name()` and writes the
result to storage, joins two calls in one concat (the first failure wins), runs the
two-named-results helper shape of a wrapper's `initialize`, returns a concat from a `view` root,
and hashes / joins a `bytes` result. The callees are real contracts (`SelectorCallResponder.sol`
on the EVM side, `selector-call-responder-v1` in Denote) answering `name()`, `symbol()` and
`blob()` with one fixed reply of at most 128 bytes, or reverting with it: well-formed strings
(empty, short, one word, multi-word), trailing data, a non-minimal and an unaligned head offset,
dirty padding, return data shorter than a word, head offsets and lengths at and past `2^64 - 1`,
a length one byte past the end and a length that exactly fits, a revert with an `Error(string)`
payload, a `Panic(uint256)` payload and with none; plus an account without code.

Every call of the plan carries what solc must answer for it (status and return data, from an
independent model of `abi_decode_tuple_t_string_memory_ptr_fromMemory` and of the fixture), so
agreement is never vacuous, and the check refuses a plan that misses a callee, a root or an
outcome (stored, empty revert, `Panic(0x41)`, forwarded revert data).

The campaign runs A/B/C on word-aligned calldata (every argument is a word). `--negative-control`
replaces the compiled route with solc's bytecode for the fixture with the prefix of `relabel`
changed, which must diverge.
"""
import random
import sys
from pathlib import Path

from eth_utils import keccak

from . import two_route_campaign as t
from .check_selector_responder import FAIL, VIEW, entry, selector as selector_word, table_storage
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/InterfaceStringReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/InterfaceStringReturnSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/SelectorCallResponder.sol')
CONTRACT = 'InterfaceStringReturnFixture'
MINIMUM_TRANSACTIONS = 316
MUTANT = ('label = string.concat("Prefix ", IStringSource(source).name());',
          'label = string.concat("Prefix!", IStringSource(source).name());')
SELECTORS = [selector_word(signature) for signature in ('name()', 'symbol()', 'blob()')]
WORD_MAX = 2 ** 64 - 1
PANIC_41 = bytes.fromhex('4e487b71') + (0x41).to_bytes(32, 'big')
NO_CODE = 'no code'
SIGNATURES = {
    'setSources': ('setSources(address,address)', ['address', 'address']),
    'relabel': ('relabel()', []),
    'pair': ('pair()', []),
    'retag': ('retag()', []),
    'hashBlob': ('hashBlob(uint256)', ['uint256']),
    'joinBlob': ('joinBlob()', []),
    'prefixedView': ('prefixedView()', []),
    'joinedView': ('joinedView()', []),
    'packedView': ('packedView(uint256)', ['uint256']),
    'readLabel': ('readLabel()', []),
    'readTag': ('readTag()', []),
    'readState': ('readState()', []),
}
# The roots that call a callee: each must meet every outcome kind.
CALLING = ('relabel', 'pair', 'retag', 'hashBlob', 'joinBlob', 'prefixedView', 'joinedView',
           'packedView')
OUTCOMES = {'stored', 'empty', 'panic', 'forwarded'}


def word(value):
    return value.to_bytes(32, 'big')


def padded(data):
    return data + bytes(-len(data) % 32)


def head(data):
    """`abi.encode(<string or bytes>)`."""
    return word(32) + word(len(data)) + padded(data)


# (name, reply, the callee reverts with it) of every callee, in deployment order.
CASES = [
    ('short', head(b'Token'), False),
    ('long', head(bytes(range(0x41, 0x41 + 40))), False),
    ('empty', head(b''), False),
    ('word', head(b'A' * 32), False),
    ('trailing', head(b'Tok') + b'\x99' * 7, False),
    ('offset64', word(64) + word(0xdead) + word(3) + padded(b'abc'), False),
    ('unaligned', word(33) + b'\x00' + word(2) + padded(b'xy'), False),
    ('dirty', word(32) + word(3) + b'abc' + b'\xee' * 29, False),
    ('short-data', word(32)[:31], False),
    ('no-data', b'', False),
    ('offset-2^64', word(2 ** 64) + word(3) + padded(b'abc'), False),
    ('offset-2^64-1', word(2 ** 64 - 1) + word(3) + padded(b'abc'), False),
    ('offset-at-end', word(34) + word(1) + b'\x01', False),
    ('length-2^64', word(32) + word(2 ** 64), False),
    ('length-2^64-1', word(32) + word(2 ** 64 - 1), False),
    ('length-far', word(32) + word(2 ** 64 - 2 ** 32), False),
    ('length-past-end', word(32) + word(4) + b'abc', False),
    ('length-at-end', word(32) + word(4) + b'abcd', False),
    ('revert-error', bytes.fromhex('08c379a0') + head(b'refused'), True),
    ('revert-panic', bytes.fromhex('4e487b71') + word(0x11), True),
    ('revert-empty', b'', True),
]
GOOD = 0  # the callee that answers well: the other source of the two-call roots


def table(reply, fails):
    """The responder table of one callee: the same view entry for each of the three selectors."""
    words = [int.from_bytes(reply.ljust(128, b'\0')[i:i + 32], 'big') for i in range(0, 128, 32)]
    flags = VIEW | (FAIL if fails else 0)
    return [row for sel in SELECTORS for row in entry(sel, flags, len(reply), *words)]


TABLES = [table(reply, fails) for _, reply, fails in CASES]
assert all(len(reply) <= 128 for _, reply, _ in CASES)


def fetch(reply, fails):
    """What `I(a).name()` hands to a concat: ('ok', bytes), or ('revert', payload, kind): the
    solc via-IR code's call and `abi_decode_tuple_t_string_memory_ptr_fromMemory`."""
    if fails:
        return ('revert', reply, 'forwarded')
    size = len(reply)
    if size < 32:
        return ('revert', b'', 'empty')
    offset = int.from_bytes(reply[:32], 'big')
    if offset > WORD_MAX or offset + 31 >= size:
        return ('revert', b'', 'empty')
    length = int.from_bytes(reply[offset:offset + 32], 'big')
    if length >= WORD_MAX:  # above 2^64 - 1, or an allocation of 2^64 + 32 bytes: Panic(0x41)
        return ('revert', PANIC_41, 'panic')
    if length > WORD_MAX - 0x1000:
        raise HarnessError(f'a length near 2^64 depends on the free pointer: {length}')
    if offset + 32 + length > size:
        return ('revert', b'', 'empty')
    return ('ok', reply[offset + 32:offset + 32 + length], 'stored')


class State:
    """The fixture's storage, as the transactions so far leave it, and its callees."""

    def __init__(self, accounts):
        self.accounts = accounts
        self.replies = {account: (reply, fails)
                        for account, (_, reply, fails) in zip(accounts, CASES, strict=True)}
        self.source = self.second = '0x' + '00' * 20
        self.counter, self.label, self.tag, self.digest = 0, b'', b'', bytes(32)

    def result(self, account):
        reply, fails = self.replies.get(account, (b'', False))
        return fetch(reply, fails)


class Outcome:
    """What solc must answer for one call: status, return data and the kind of its outcome."""

    def __init__(self, status='ok', data=b'', kind=None):
        self.status, self.data, self.kind = status, data, kind

    def pinned(self):
        return {'status': self.status, 'data': '0x' + self.data.hex(), 'kind': self.kind}


def failed(result):
    return Outcome('revert', result[1], result[2])


def relabel(s):
    got = s.result(s.source)
    if got[0] == 'revert':
        return failed(got)
    s.counter += 1
    s.label = b'Prefix ' + got[1]
    return Outcome(kind='stored')


def pair(s):
    for account in (s.source, s.second):
        got = s.result(account)
        if got[0] == 'revert':
            return failed(got)
    s.label = s.result(s.source)[1] + b'-' + s.result(s.second)[1]
    return Outcome(kind='stored')


def retag(s):
    got = s.result(s.source)
    if got[0] == 'revert':
        return failed(got)
    s.label, s.tag = b'Wrapped ' + got[1], b'w' + got[1]
    return Outcome(kind='stored')


def hash_blob(s, salt):
    got = s.result(s.source)
    if got[0] == 'revert':
        return failed(got)
    s.digest = keccak(word(salt) + got[1])
    return Outcome(data=s.digest, kind='stored')


def join_blob(s):
    got = s.result(s.source)
    if got[0] == 'revert':
        return failed(got)
    joined = got[1] + b'\xff'
    s.digest = keccak(joined)
    return Outcome(data=word(len(joined)), kind='stored')


def view_of(s, build):
    got = s.result(s.source)
    return failed(got) if got[0] == 'revert' else Outcome(data=head(build(got[1])), kind='stored')


def expectation(s, root, args):
    """The outcome solc must produce for `root(args)` on state `s`, which it then advances."""
    if root == 'setSources':
        s.source, s.second = args
        return Outcome()
    return {
        'relabel': lambda: relabel(s),
        'pair': lambda: pair(s),
        'retag': lambda: retag(s),
        'hashBlob': lambda: hash_blob(s, *args),
        'joinBlob': lambda: join_blob(s),
        'prefixedView': lambda: view_of(s, lambda data: b'Prefix ' + data),
        'joinedView': lambda: view_of(s, lambda data: data + b'\xff'),
        'packedView': lambda: view_of(s, lambda data: word(args[0]) + data),
        'readLabel': lambda: Outcome(data=head(s.label)),
        'readTag': lambda: Outcome(data=head(s.tag)),
        'readState': lambda: Outcome(data=word(s.counter) + s.digest),
    }[root]()


def call(plan, state, root, args=()):
    signature, types = SIGNATURES[root]
    args = list(args)
    entry_ = plan.add(signature, types, args)
    entry_['expect'] = expectation(state, root, args).pinned()
    return entry_


def deterministic(plan, state, sources):
    """Every callee through every root, then both failing callees of the two-call root in both
    orders."""
    good = sources[GOOD]
    for index, source in enumerate(sources):
        call(plan, state, 'setSources', [source, good])
        for root in ('relabel', 'readLabel', 'retag', 'readTag'):
            call(plan, state, root)
        call(plan, state, 'hashBlob', [index + 1])
        for root in ('joinBlob', 'prefixedView', 'joinedView'):
            call(plan, state, root)
        call(plan, state, 'packedView', [index + 2])
        call(plan, state, 'readState')
        call(plan, state, 'setSources', [good, source])
        call(plan, state, 'pair')
        call(plan, state, 'readLabel')
    named = {name: sources[position] for position, (name, _, _) in enumerate(CASES)}
    named[NO_CODE] = sources[-1]
    for first, second in (('revert-error', 'length-2^64'), ('length-2^64', 'revert-error'),
                          (NO_CODE, 'revert-error'), ('revert-error', NO_CODE)):
        call(plan, state, 'setSources', [named[first], named[second]])
        call(plan, state, 'pair')


def plan(count, seed, target, accounts, aligned):
    if not aligned:
        raise HarnessError('this campaign runs word-aligned calldata only')
    rng = random.Random(seed)
    sources = [*accounts, t.EMPTY]
    built, state = t.Plan(target, len(accounts), aligned), State(accounts)
    deterministic(built, state, sources)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    names = list(SIGNATURES)
    while len(built.calls) < count:
        root = rng.choice(names)
        if root == 'setSources':
            args = [rng.choice(sources), rng.choice(sources)]
        elif root in ('hashBlob', 'packedView'):
            args = [rng.getrandbits(rng.choice((8, 64, 256)))]
        else:
            args = []
        call(built, state, root, args)
    return built.calls


def setup(accounts):
    storage = tuple(row for account, rows in zip(accounts, TABLES, strict=True)
                    for row in table_storage(account, rows))
    environment = {'program': 'selector-call-responder-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16))], 'gas': '1000000'}
    return t.Setup(storage=storage, environment=environment)


def check(rows, calls):
    """solc's own answers match the model on every call, and every callee, root and outcome was
    exercised."""
    t.require_statuses(rows)
    seen = {root: set() for root in CALLING}
    for tx, row in zip(calls, rows, strict=True):
        want = tx['expect']
        if (row['status'], row['data'].lower()) != (want['status'], want['data']):
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}): solc answered '
                               f'{row["status"]} {row["data"]}, the string model predicts {want}')
        root = tx['function']
        if root in seen and want['kind']:
            seen[root].add(want['kind'])
    missing = {root: sorted(OUTCOMES - kinds) for root, kinds in seen.items() if OUTCOMES - kinds}
    if missing:
        raise HarnessError(f'the plan misses outcomes: {missing}')


CAMPAIGN = t.Campaign(
    'interface-string-return',
    'typed `view` calls returning `string` / `bytes` inside concat and `abi.encodePacked`: '
    'source EVM / Denote / compiled model on word-aligned calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 4107,
    helpers=tuple(t.Helper(RESPONDER.name, 'SelectorCallResponder', ('uint256[]',), (rows,))
                  for rows in TABLES),
    helper_sources={RESPONDER.name: RESPONDER}, setup=setup, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
