"""A/B/C campaign of storage structs with `string`/`bytes` members returned from an external
function (#3265, B40).

`PRESTATE` installs, before the first transaction, one struct per row of `RECORDS`, `METAS` and
`KEEPERS` behind every kind of reference (mapping values, array elements, members of a namespaced
struct): strings of 0, 1, 31, 32, 33 and 100 bytes, short values with dirty tail bytes, long values
with dirty bytes after the end of the last word, dirty padding beside packed members, enums out of
range (`Panic(0x21)`), headers whose form contradicts their length (`Panic(0x22)`) in the first, the
second or both dynamic members. State variables take the same words through `poke`. The observations
include the ABI-encoded results byte by byte. A valid length too large to copy is not covered: solc
copies word by word before it bounds the memory, so the call runs out of gas.
"""
from pathlib import Path
import sys

from eth_utils import keccak

from . import two_route_campaign as t
from .check_selector_responder import address
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/StorageTextStructReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StorageTextStructReturnSequenceModel.lean')
CONTRACT = 'StorageTextStructReturnFixture'
MUTANT = ('        Record storage p = _layout().records[i];\n        return p;',
          '        Record storage p = _layout().records[0];\n        return p;')
PANIC = '0x4e487b71'
M = 1 << 256
RECORD, META, BY_ID, BY_PAIR, KEEPERS_SLOT = 0, 5, 7, 8, 9
LOCATION = (int.from_bytes(keccak(
    (int.from_bytes(keccak(text='fixture.storage.TextStruct'), 'big') - 1).to_bytes(32, 'big')),
    'big') & ~0xff)
META_N, KEEPERS_N, RECORDS_N, PAIRS_N, DEEP_N = (LOCATION + i for i in (1, 3, 4, 5, 6))
WHO = int(t.SENDER, 16)
OTHER = 0x77


def keccak_words(*words):
    return int.from_bytes(keccak(b''.join((w % M).to_bytes(32, 'big') for w in words)), 'big')


def value_of(key, slot):
    return keccak_words(key, slot)


def element(slot, index, words):
    return (keccak_words(slot) + index * words) % M


def text(length, seed=0x61):
    return bytes((seed + i) % 256 for i in range(length))


class Header(int):
    """A raw header word, in place of a value."""


def text_words(slot, value, dirty=False):
    """The words of a `string`/`bytes` at `slot`. `dirty` fills the bytes past its end."""
    if isinstance(value, Header):
        return [(slot, int(value))]
    fill = b'\xee' if dirty else b'\0'
    if len(value) < 32:
        return [(slot, int.from_bytes(value.ljust(31, fill) + bytes([2 * len(value)]), 'big'))]
    padded = value.ljust((len(value) + 31) // 32 * 32, fill)
    data = keccak_words(slot)
    return [(slot, 2 * len(value) + 1)] + [
        ((data + i // 32) % M, int.from_bytes(padded[i:i + 32], 'big'))
        for i in range(0, len(padded), 32)]


SHORT_AS_LONG = Header(2 * 5 + 1)  # the long form of a length below 32
LONG_AS_SHORT = Header((0xabcd << 200) | 2 * 40)  # the short form of a length above 31

# label, data, kind, dirty padding.
RECORDS = [
    (b'', b'', 0, False), (b'', b'', 2, True), (text(1), text(31, 7), 1, False),
    (text(31), text(32, 9), 2, True), (text(32), text(33, 11), 1, True),
    (text(33), text(100, 13), 0, True), (text(100), text(1, 15), 2, True),
    (text(5), text(0), 1, True), (text(0), text(64, 17), 1, False),
    (SHORT_AS_LONG, text(3), 1, False), (LONG_AS_SHORT, text(33), 1, True),
    (text(33), SHORT_AS_LONG, 1, False), (text(2), LONG_AS_SHORT, 1, False),
    (SHORT_AS_LONG, LONG_AS_SHORT, 1, False),
    # An enum out of range: after an invalid label, before invalid data.
    (text(4), text(40), 7, True), (SHORT_AS_LONG, text(4), 255, False),
    (text(40), LONG_AS_SHORT, 3, False),
]
METAS = [(label, data, dirty) for label, data, _, dirty in RECORDS[:14]]
GOOD = 9


def record_words(slot, row, index):
    label, data, kind, dirty = row
    stamp, total = 0xffffffffffffff00 + index, M - 1 - index
    first = stamp | (OTHER + index) << 64 | (index % 2) << 224
    second = ((1 << 40) - 1 - index) | kind << 40 | 0xa1b2c300 + index << 48 | (index << 60) % (1 << 64) << 80
    if dirty:
        # `live` is any nonzero byte; the bytes behind the last member hold anything.
        first |= 0xdeadbe << 232 | 0x40 << 224
        second |= 0xdeadbeef << 200
    return ([(slot, first), (slot + 2, second), (slot + 4, total)]
            + text_words(slot + 1, label, dirty) + text_words(slot + 3, data, dirty))


def keeper_words(slot, row, index):
    _, data, _, dirty = row
    junk = 0xdead << 200 if dirty else 0
    return ([(slot, (OTHER + index) | junk), (slot + 1, (WHO - index) | junk)]
            + text_words(slot + 2, data, dirty))


def meta_words(slot, row):
    name, website, dirty = row
    return text_words(slot, name, dirty) + text_words(slot + 1, website, dirty)


def prestate():
    words = [(KEEPERS_SLOT, len(RECORDS)), (RECORDS_N, len(RECORDS))]
    for i, row in enumerate(RECORDS):
        words += record_words(value_of(i, BY_ID), row, i)
        words += record_words(element(RECORDS_N, i, 5), row, i)
        words += keeper_words(element(KEEPERS_SLOT, i, 3), row, i)
        words += keeper_words(value_of(OTHER + i, KEEPERS_N), row, i)
        words += keeper_words(value_of(i + 2, value_of(i + 1, value_of(i, DEEP_N))), row, i)
    for i, row in enumerate(METAS):
        words += meta_words(value_of(i, value_of(WHO, BY_PAIR)), row)
        words += meta_words(value_of(OTHER, value_of(i, PAIRS_N)), row)
    return words


def setup(accounts):
    """The packed layout written above, as `(account, slot, word)` rows."""
    target = address(0)
    return t.Setup(storage=tuple(
        (target, f'0x{slot:064x}', f'0x{word:064x}') for slot, word in prestate()))


U, A, S, B = 'uint256', 'address', 'string', 'bytes'


def calls():
    out = []

    def add(name, types=(), values=(), canonical=None):
        out.append((canonical or f'{name}({",".join(types)})', types, values))

    def poke(words):
        for slot, word in words:
            add('poke', (U, U), (slot, word))

    rows = range(len(RECORDS))
    for name in ('getById', 'getRecordN', 'getKeeperAt'):
        for i in rows:
            add(name, (U,), (i,))
        add(name, (U,), (len(RECORDS),))
        add(name, (U,), (M - 1,))
    for i in rows:
        add('getKeeperN', (A,), ('0x' + format(OTHER + i, '040x'),))
        add('getDeepN', (U, U, U), (i, i + 1, i + 2))
    add('getDeepN', (U, U, U), (1, 1, 1))
    for i in (1, 3, 5, 6, 9, 12):
        add('viaPointer', (U,), (i,))
    other = '0x' + format(OTHER, '040x')
    for i in range(len(METAS)):
        add('getByPair', (A, U), (t.SENDER, i))
        add('getPairN', (U, A), (i, other))
    add('dividedKey', (U, U), (12, 2))
    add('dividedKey', (U, U), (9, 1))
    add('dividedKey', (U, U), (9, 0))
    for i, length in ((1, 0), (4, 33), (5, 100), (9, 31), (18, 64), (len(RECORDS), 5)):
        add('afterEvent', (U, B), (i, text(length, 200)))
    # State variables: the same words, poked.
    for i in (1, 4, 6, 9, 12, 14, 16):
        poke(record_words(RECORD, RECORDS[i], i))
        add('getRecord')
    for row in (METAS[i] for i in (1, 3, 4, 6, 9, 10, 12)):
        poke(meta_words(META, row))
        add('getMeta')
        add('choose', (U,), (0,))
        poke(meta_words(META_N, row))
        add('getMetaN')
        add('choose', (U,), (1,))
    add('choose', (U,), (2,))
    # Written by the contract: shorter over longer, then longer again.
    poke(meta_words(META, METAS[6]))
    poke(meta_words(META_N, METAS[6]))
    for k, (label, data, _, _) in enumerate(RECORDS[:GOOD:2] + RECORDS[GOOD - 2:0:-4]):
        name, v = label.decode('latin-1').encode('ascii', 'replace').decode(), 997 * k + 5
        add('setRecord', (U, S, B, U), (100, name, data, v))
        add('getById', (U,), (100,))
        add('setMetas', (A, U, S, S), (other, 100, name, name[::-1]))
        add('getMeta')
        add('getMetaN')
        add('getByPair', (A, U), (other, 100))
        add('getPairN', (U, A), (100, other))
        add('setKeepers', (A, U, B), (other, 100, data))
        add('getKeeperN', (A,), (other,))
        add('getDeepN', (U, U, U), (100, 101, 102))
    add('change', (U,), (M - 1,))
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


STRUCT_ROOTS = {'getById', 'getRecordN', 'viaPointer', 'getKeeperAt', 'getKeeperN', 'getDeepN',
                'getByPair', 'getPairN', 'getRecord', 'getMeta', 'getMetaN', 'choose'}


def check(rows, transactions):
    t.require_statuses(rows)
    panics, good = {}, set()
    for tx, row in zip(transactions, rows, strict=True):
        if row['status'] == 'ok':
            good.add(tx['function'])
        elif row['data'].startswith(PANIC):
            panics.setdefault(tx['function'], set()).add(int(row['data'][-2:], 16))
    for name in sorted(STRUCT_ROOTS):
        if name not in good or 0x22 not in panics.get(name, set()):
            raise HarnessError(f'{name}: no success, or no invalid header')
    for name, code in (('getById', 0x21), ('getRecordN', 0x21), ('getRecord', 0x21),
                       ('getRecordN', 0x32), ('getKeeperAt', 0x32),
                       ('dividedKey', 0x12)):
        if code not in panics.get(name, set()):
            raise HarnessError(f'{name}: Panic({code:#x}) is not reached')


CAMPAIGN = t.Campaign(
    'storage-text-struct-return',
    'storage structs with `string`/`bytes` members returned from external functions, over '
    'valid, dirty and invalid storage',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265, setup=setup, mutant=MUTANT,
    check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
