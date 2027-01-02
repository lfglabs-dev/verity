"""A/B/C campaign of what a memory copy of a storage struct with `string`/`bytes` members is used for
(#3265, B40): a local read, returned, aliased, changed, passed to a helper, encoded or emitted, a
helper's result, an arm of a conditional, and an element of a memory array. Also the elements of a
storage array of such structs as storage structs: written, assigned and deleted.

`PRESTATE` holds the values of `check_storage_text_struct_return`: strings of 0 to 100 bytes, dirty
tail bytes and padding, and invalid headers (`Panic(0x22)`) in the first, the second or both dynamic
members. The calls that divide by zero beside a copy tell whether the copy came first.
"""
from pathlib import Path
import sys

from . import two_route_campaign as t
from .check_selector_responder import address
from .check_storage_text_struct_return import (
    GOOD, METAS, PANIC, RECORDS, element, keeper_words, meta_words, text, text_words, value_of)
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/StorageTextStructLocalSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StorageTextStructLocalSequenceModel.lean')
CONTRACT = 'StorageTextStructLocalFixture'
MUTANT = ('        delete metas[k].website;\n        return m;',
          '        delete metas[k].website;\n        return metas[k];')
RECORDS_SLOT, METAS_SLOT, KEEPERS_SLOT, CUSTODY, LAYOUT = 0, 1, 2, 3, 0x1000


def record_words(slot, row, index):
    label, data, kind, dirty = row
    first = (0xffffffffffffff00 + index) | (index % 2) << 64
    second = (1 << 40) - 1 - index
    if dirty:
        # `live` is any nonzero byte; the bytes behind the last member hold anything.
        first |= 0xdeadbeef << 100 | 0x40 << 64
        second |= 0xdeadbeef << 100
    return ([(slot, first), (slot + 2, second), (slot + 4, 1000 + kind)]
            + text_words(slot + 1, label, dirty) + text_words(slot + 3, data, dirty))


def prestate():
    words = [(KEEPERS_SLOT, len(RECORDS))]
    for i, row in enumerate(RECORDS):
        words += record_words(value_of(i, RECORDS_SLOT), row, i)
        words += keeper_words(element(KEEPERS_SLOT, i, 3), row, i)
        words += keeper_words(value_of(i, CUSTODY), row, i)
    for i, row in enumerate(METAS):
        words += meta_words(value_of(i, METAS_SLOT), row)
        words += meta_words(value_of(i, LAYOUT + 1), row)
    return words


def setup(accounts):
    """The packed layout written above, as `(account, slot, word)` rows."""
    target = address(0)
    return t.Setup(storage=tuple(
        (target, f'0x{slot:064x}', f'0x{word:064x}') for slot, word in prestate()))


U, B, BOOL = 'uint256', 'bytes', 'bool'


def calls():
    out = []

    def add(name, types=(), values=()):
        out.append((f'{name}({",".join(types)})', types, values))

    for i in range(len(RECORDS) + 1):
        other = (i * 7 + 3) % len(RECORDS)
        for name in ('encoded', 'paired', 'emitKeeper'):
            add(name, (U,), (i,))
        # One valid and one invalid row of each at least (the rows from `GOOD` on are invalid).
        for j, name in enumerate(('members', 'dynamicMember', 'changedScalar', 'named', 'found')):
            if (i + j) % 3 == 0:
                add(name, (U,), (i,))
        add('changedBytes', (U, B), (i, text(i * 9, 40)))
        add('reassigned', (U, U), (i, other))
        add('either', (BOOL, U, U), (i % 2 == 0, i, other))
        add('eitherMemory', (BOOL, U, B), (i % 3 != 0, i, text(i * 5, 50)))
        # Without an invalid header the division panics; with one, the copy does.
        add('measured', (U, U), (i, 0))
        add('measuredEither', (BOOL, U, U), (True, i, 0))
        if i % 3 == 0:
            add('measured', (U, U), (i, 7))
            add('measuredEither', (BOOL, U, U), (i % 2 == 0, i, 3))
    for i in range(len(METAS) + 1):
        add('emitMeta', (U,), (i,))
        add('lengths' if i % 2 else 'aliased', (U,), (i,))
        if i % 3 == 1:
            add('firstLong', (U, U), (i, len(METAS)))
        add('list', (U, U), (i, 1))
        add('listNamespaced', (U, U), (i, 1))
    for name in ('list', 'listNamespaced'):
        for start, count in ((0, 0), (0, GOOD), (4, 3), (6, 6), (30, 2)):
            add(name, (U, U), (start, count))
    for length in (0, 1, 31, 32, 33, 100):
        sample = bytes(0x41 + i % 26 for i in range(length)).decode()
        add('echo', ('(string,string)',), ((sample, sample[::-1]),))
        add('echo', ('(string,string)',), ((sample[:5], sample * 2),))
    # Last, as they write: what a local kept, and the struct read back.
    for i in range(len(METAS)):
        add('afterWrite', (U, B), (i, text(i * 11, 60)))
        add('kept', (U,), (i,))
        add('aliased', (U,), (i,))
    # Elements of the storage array: written, copied and deleted over short, long and invalid values.
    for i in range(0, len(RECORDS) - 1, 2):
        add('moved', (U, U, B), (i, (i * 3 + 1) % GOOD, text(i * 13, 70)))
        add('changedScalar', (U,), (i + 1,))
    for i in range(len(RECORDS) + 1):
        add('dropped', (U,), (i,))
        add('either', (BOOL, U, U), (True, i, 0))
    add('change', (U,), ((1 << 256) - 1,))
    add('read')
    add('fail')
    return out


CALLS = calls()
MINIMUM_TRANSACTIONS = len(CALLS)


def plan(count, seed, target, accounts, aligned):
    built = t.Plan(target, len(accounts), aligned)
    for signature, types, values in CALLS:
        built.add(signature, types, values)
    return built.calls


COPIES = {'members', 'dynamicMember', 'encoded', 'changedScalar', 'named', 'found', 'paired',
          'emitKeeper', 'changedBytes', 'reassigned', 'either', 'eitherMemory', 'measured',
          'measuredEither', 'aliased', 'emitMeta', 'lengths', 'firstLong', 'list', 'listNamespaced',
          'afterWrite', 'kept', 'moved', 'dropped'}


def check(rows, transactions):
    t.require_statuses(rows)
    panics, good = {}, set()
    for tx, row in zip(transactions, rows, strict=True):
        if row['status'] == 'ok':
            good.add(tx['function'])
        elif row['data'].startswith(PANIC):
            panics.setdefault(tx['function'], set()).add(int(row['data'][-2:], 16))
    for name in sorted(COPIES):
        if name not in good or 0x22 not in panics.get(name, set()):
            raise HarnessError(f'{name}: no success, or no invalid header')
    for name in ('measured', 'measuredEither', 'paired'):
        if 0x12 not in panics[name]:
            raise HarnessError(f'{name}: the division does not panic')


CAMPAIGN = t.Campaign(
    'storage-text-struct-local',
    'memory copies of storage structs with `string`/`bytes` members in locals, helpers, conditionals, '
    'events, encodings and memory arrays',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265, setup=setup, mutant=MUTANT,
    check=check, signatures={'echo(Meta)': 'echo((string,string))'})


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
