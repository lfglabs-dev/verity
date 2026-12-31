"""A/B/C campaign of `S[] calldata` values bound to `S[] memory` parameters (#3265, #3188).

The conversion decodes the whole array: a pointer array, then one allocation per element, every
member validated and every `bytes` / `string` member copied. Two things differ between the
pipelines, and both are visible in the revert data. Legacy converts an argument at its position,
via-IR after every argument (a receiver first; legacy converts it last): the roots with a
division beside the array fail with `Panic(0x12)`, an empty revert or `Panic(0x41)`, whichever
solc reaches first. And legacy does not compare the end of a static struct's payload with
`calldatasize`: an empty array member of a calldata struct whose tail starts past the end is
copied there and rejected under via-IR.

The plan sends valid arrays, a dirty word for every narrow member, element and member offsets past
the end, at and above `2^64` and backwards, lengths around the allocation bound, shared element
tails, dirty `bytes` padding and truncated calldata. The `*Kept` roots allocate and fill an array
after the copy, then read the copy back. The raw plan (A/C) also cuts calldata between words.
"""
from pathlib import Path
import random
import sys

from .engine import HarnessError
from . import two_route_campaign as t

FIXTURE = Path('Contracts/SolidityImportSmoke/StructArrayMemoryCopySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructArrayMemoryCopySequenceModel.lean')
CONTRACT = 'StructArrayMemoryCopyFixture'
MUTANT = ('sum = sum * 31 + pairs[i].id + pairs[i].stake;',
          'sum = sum * 31 + pairs[i].id ^ pairs[i].stake;')
PANIC = '0x4e487b71'
PANIC_OVERFLOW, PANIC_DIVISION, PANIC_INDEX, PANIC_ALLOCATION = (
    PANIC + format(code, '064x') for code in (0x11, 0x12, 0x32, 0x41))

M, U64 = 1 << 256, 1 << 64
CELL = '(uint32,address,bool,int24,bytes4,uint8,uint256)[]'
PAIR = '(uint64,uint256)[]'
ENTRY = '(uint32,uint16,bytes)[]'
NODE = '(address,string,int32,bytes,string)[]'
NAMES = {'Cell[]': CELL, 'Pair[]': PAIR, 'Entry[]': ENTRY, 'Node[]': NODE,
         'Bundle': f'(uint8,{PAIR},{ENTRY})'}


def data_words(size, length=None, padding=0):
    """ABI tail of a `bytes` value of `size` bytes; the unused bytes of the last word are
    `padding`, which the copy must clear."""
    raw = bytes(range(1, 1 + size)) + bytes([padding]) * (-size % 32)
    return [size if length is None else length] + [
        int.from_bytes(raw[i:i + 32], 'big') for i in range(0, len(raw), 32)]


def cell(id_=7, owner=0x1111, live=1, delta=M - 60, tag=0xdeadbeef << 224, level=2, stake=M - 1):
    return [id_, owner, live, delta, tag, level, stake]


def static_array(*elements, length=None):
    return [len(elements) if length is None else length, *(w for e in elements for w in e)]


def entry(id_=30101, kind=3, size=5, offset=96, length=None, padding=0):
    return [id_, kind, offset] + data_words(size, length, padding)


def node(signer=0x2222, party=M - 2, sizes=(9, 33, 0), offsets=None, lengths=(None,) * 3):
    tails = [data_words(size, length, 0xee) for size, length in zip(sizes, lengths, strict=True)]
    at_ = [160, 160 + 32 * len(tails[0]), 160 + 32 * (len(tails[0]) + len(tails[1]))]
    at_ = [a if o is None else o for a, o in zip(at_, offsets or (None,) * 3, strict=True)]
    return [signer, at_[0], party, at_[1], at_[2]] + tails[0] + tails[1] + tails[2]


def dynamic_array(*elements, length=None, offsets=None):
    """`elements` behind one offset word each, relative to the word after the length."""
    placed, size = [], 32 * len(elements)
    for element in elements:
        placed.append(size)
        size += 32 * len(element)
    placed = placed if offsets is None else offsets
    return [len(elements) if length is None else length, *placed, *(w for e in elements for w in e)]


CELLS = [static_array(), static_array(cell()), static_array(cell(), cell(0, 0, 0, 0, 0, 0, 0)),
         static_array(cell((1 << 32) - 1, (1 << 160) - 1, 1, M - (1 << 23), 0, 1, 5), cell(), cell(9))]
BAD_CELLS = [static_array(cell(), bad) for bad in (
    cell(id_=1 << 32), cell(owner=1 << 160), cell(live=2), cell(delta=1 << 23),
    cell(delta=M - (1 << 23) - 1), cell(tag=(0xdeadbeef << 224) | 1), cell(level=3))]
BAD_CELLS += [static_array(cell(live=2)), static_array(cell(), length=2),
              static_array(cell(), length=U64), static_array(cell(), length=U64 - 1)]

PAIRS = [static_array((1, 100), (2, 200)), static_array(), static_array((3, M - 1)),
         static_array((1, 1), (2, 2), (3, 3))]
BAD_PAIRS = [static_array((1, 100), (U64, 1)), static_array((U64, 1), (1, 1)),
             static_array((1, 1), length=2), static_array((1, 1), length=U64)]

ENTRIES = [dynamic_array(entry(), entry(2, 9, 33)), dynamic_array(), dynamic_array(entry(size=0)),
           dynamic_array(entry(size=31, padding=0xff), entry(5, 0, 32), entry(6, 1, 1, padding=0xff)),
           dynamic_array(entry(size=33, padding=0xaa)),
           # Two elements on one tail, a reversed order, a gap before the tail.
           dynamic_array(entry(), offsets=[64, 64], length=2)[:3] + entry(),
           dynamic_array(entry(1), entry(2), offsets=[32 * 7, 64]),
           [1, 64, M - 1] + entry()]
# The first is an empty revert, the second `Panic(0x41)`.
BAD_ENTRIES = [dynamic_array(entry(), entry(id_=1 << 32)), dynamic_array(entry(), entry(length=U64)),
               dynamic_array(entry(kind=1 << 16)),
               *(dynamic_array(entry(), offsets=[o]) for o in (U64, U64 - 1, 4096, M - 32, M - 4096, 0)),
               *(dynamic_array(entry(offset=o)) for o in (U64, U64 - 1, 4096, M - 32, M - 4096, 97)),
               *(dynamic_array(entry(length=n)) for n in (U64 - 1, U64 - 64, 1 << 63, 1 << 20, 33, M - 1)),
               dynamic_array(entry(), length=2), dynamic_array(entry(), length=U64),
               dynamic_array(entry(), length=U64 - 1),
               # Two invalid members of one element, two invalid elements.
               dynamic_array(entry(id_=1 << 32, length=U64)), dynamic_array(entry(offset=U64, length=U64)),
               dynamic_array(entry(length=U64), entry(id_=1 << 32)),
               dynamic_array(entry(id_=1 << 32), entry(length=U64))]

NODES = [dynamic_array(node()), dynamic_array(), dynamic_array(node(sizes=(0, 0, 0)), node(5, 1, (31, 1, 32)))]
BAD_NODES = [dynamic_array(node(signer=1 << 160)), dynamic_array(node(party=1 << 31)),
             dynamic_array(node(party=M - (1 << 31) - 1)),
             *(dynamic_array(node(lengths=lengths)) for lengths in (
                 (U64, None, None), (None, U64, None), (None, None, U64), (4096, None, None))),
             *(dynamic_array(node(offsets=offsets)) for offsets in (
                 (U64, None, None), (None, U64, None), (None, None, 4096), (M - 32, None, None))),
             # Members are decoded in order: the first invalid one decides.
             dynamic_array(node(party=1 << 31, lengths=(U64, None, None))),
             dynamic_array(node(party=1 << 31, lengths=(None, U64, None)))]


def bundle(pairs=PAIRS[0], entries=ENTRIES[0], kind=3, pairs_offset=None, entries_offset=None):
    return [kind, 96 if pairs_offset is None else pairs_offset,
            96 + 32 * len(pairs) if entries_offset is None else entries_offset] + pairs + entries


# Backwards offsets reach the head words, or wrap to the end of the address space, where the array
# reads as empty: the static copy of legacy accepts it, via-IR's payload bound does not.
TAIL_OFFSETS = (0, 32, U64, U64 - 1, 4096, M - 32, M - 36, M - 4, M - 68, M - 100, M - 4096, 1 << 255)
BUNDLES = [bundle(), bundle(PAIRS[1], ENTRIES[1]), bundle(kind=256)]
BAD_BUNDLES = ([bundle(pairs=p) for p in BAD_PAIRS] + [bundle(entries=e) for e in BAD_ENTRIES[:12]]
               + [bundle(pairs_offset=o) for o in TAIL_OFFSETS]
               + [bundle(entries_offset=o) for o in TAIL_OFFSETS])


def head_tail(parameters):
    """Root argument words: an `int` sits in the head, a list in the tail behind its offset."""
    head, tail = [], []
    for parameter in parameters:
        if isinstance(parameter, int):
            head.append(parameter)
        else:
            head.append(32 * (len(parameters) + len(tail)))
            tail += parameter
    return head + tail


def sampled(signature, *parameters):
    """Every `(valid, invalid)` value of every parameter beside the others' first valid one, the
    truncated heads, and the root offsets around their bounds."""
    good = [valid[0] for valid, _ in parameters]
    full = head_tail(good)
    calls = [(signature, full)]
    for i, (valid, bad) in enumerate(parameters):
        calls += [(signature, head_tail(good[:i] + [v] + good[i + 1:])) for v in valid[1:] + bad]
    calls += [(signature, full[:n]) for n in range(len(parameters) + 1)]
    calls += [(signature, full[:-1]), (signature, full + [M - 1] * 2)]
    for i, value in enumerate(good):
        if not isinstance(value, int):
            calls += [(signature, full[:i] + [offset] + full[i + 1:])
                      for offset in (32 * len(full), U64 - 1, U64, M - 32)]
    return calls


def crossed(signature, *parameters):
    """The product of the parameters' values: which of several failures solc reaches first."""
    rows = [[]]
    for values in parameters:
        rows = [row + [value] for row in rows for value in values]
    return [(signature, head_tail(row)) for row in rows]


def word_calls():
    divisors = [3, 0]
    entries = [ENTRIES[0], ENTRIES[1], BAD_ENTRIES[0], BAD_ENTRIES[1]]
    calls = []
    for name in ('cellsDigest', 'cellsKept'):
        calls += sampled(f'{name}({CELL})', (CELLS, BAD_CELLS))
    for name in ('entriesDigest', 'entriesKept', 'store'):
        calls += sampled(f'{name}({ENTRY})', (ENTRIES, BAD_ENTRIES))
    calls += [('digest(uint32)', [id_]) for id_ in (30101, 2, 5, 6, 1, 0, 1 << 32)]
    calls += sampled(f'nodesKept({NODE})', (NODES, BAD_NODES))
    calls += sampled(f'copiesAreDistinct({PAIR},uint256)', (PAIRS, BAD_PAIRS), ([5, 0, M - 1], []))
    calls += sampled(f'rebind({PAIR})', (PAIRS, BAD_PAIRS))
    calls += crossed(f'entriesBetween(uint256,{ENTRY},uint256)', divisors, entries, divisors)
    calls += crossed(f'bothBetween({PAIR},uint256,{ENTRY},uint256)',
                     [PAIRS[0], BAD_PAIRS[0]], divisors, entries, divisors)
    calls += crossed(f'receiver({ENTRY},uint256)', entries, divisors)
    calls += sampled(f'memberPairs({NAMES["Bundle"]})', (BUNDLES, BAD_BUNDLES))
    calls += sampled(f'memberEntries({NAMES["Bundle"]})', (BUNDLES, BAD_BUNDLES))
    calls += crossed(f'memberBetween(uint256,{NAMES["Bundle"]},uint256)', divisors,
                     [bundle(), bundle(entries=BAD_ENTRIES[0]), bundle(entries=BAD_ENTRIES[1]),
                      # The tail check fails at the argument's position, the conversion does not.
                      bundle(entries_offset=4096), bundle(entries_offset=M - 4096)], divisors)
    return calls


def source_signatures(driver=DRIVER, names=NAMES):
    """The driver's spelling of every root (struct names) -> its ABI signature."""
    listed = [line.strip()[len('function '):] for line in (t.ROOT / driver).read_text().splitlines()
              if line.startswith('  function ')]
    out = {}
    for root in listed:
        name, _, arguments = root.replace('«', '').replace('»', '')[:-1].partition('(')
        out[root] = f"{name}({','.join(names.get(a, a) for a in arguments.split(',') if a)})"
    return out


def encoded(words):
    return b''.join(word.to_bytes(32, 'big') for word in words)


def plan_of(calls):
    """The `Campaign.plan` of a list of `(signature, argument words)` calls."""

    def plan(count, seed, target, accounts, aligned):
        rng = random.Random(seed)
        built = t.Plan(target, 0, aligned)

        def send(signature, data):
            built.raw(signature[:signature.index('(')], t.selector(signature) + data)

        built.add('read()')
        if aligned:
            for signature, words in calls:
                send(signature, encoded(words))
        else:
            # The first call of every root is a valid one: cut it between words and extend it.
            first = {}
            for signature, words in calls:
                first.setdefault(signature, encoded(words))
            for signature, data in first.items():
                send(signature, data)
                for size in range(1, len(data), 29):
                    send(signature, data[:size])
                for cut in (1, 26, 27, 28, 31, 32, 33):
                    send(signature, data[:-cut])
                send(signature, data + rng.randbytes(45))
        built.add('fail()')
        built.add('change(uint256)', ['uint256'], [7])
        built.add('read()')
        if count < len(built.calls):
            raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
        while len(built.calls) < count:
            # One word of a call replaced by a word near a bound.
            signature, words = rng.choice(calls)
            words = list(words)
            if words:
                words[rng.randrange(len(words))] = rng.choice(
                    [0, 1, 2, 32, 64, 96, 1 << 32, U64, U64 - 1, M - 1, rng.getrandbits(256)])
            send(signature, encoded(words))
        return built.calls

    return plan


def check_of(calls, allocation, reverts):
    """Every root of `calls` succeeds and reverts, exactly the roots of `allocation` reach the
    copy's `Panic(0x41)`, and every revert's data is empty or one of `reverts`."""

    def check(rows, transactions):
        t.require_statuses(rows)
        statuses, panics = {}, set()
        for tx, row in zip(transactions, rows, strict=True):
            statuses.setdefault(tx['function'], set()).add(row['status'])
            if row['status'] == 'revert':
                if row['data'] == PANIC_ALLOCATION:
                    panics.add(tx['function'])
                elif row['data'] not in ('0x', *reverts):
                    raise HarnessError(f'unexpected revert data {row["data"]} of {tx["function"]}')
        for name in {signature[:signature.index('(')] for signature, _ in calls}:
            if statuses.get(name) != {'ok', 'revert'}:
                raise HarnessError(f'{name}: expected successes and reverts, got {statuses.get(name)}')
        if any('args' not in tx for tx in transactions):
            return
        if panics != allocation:
            raise HarnessError(f'allocation panics in {sorted(panics)}, expected {sorted(allocation)}')

    return check


CALLS = word_calls()
MINIMUM_TRANSACTIONS = len(CALLS) + 4
CAMPAIGN = t.Campaign(
    'struct-array-memory-copy',
    '`S[] calldata` arguments of `S[] memory` parameters, for static structs and structs with `bytes` '
    'and `string` members, on valid and malformed calldata: source EVM / Denote / compiled model on '
    'word-aligned calldata, source EVM / compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan_of(CALLS), MINIMUM_TRANSACTIONS, 3265,
    mutant=MUTANT, raw=True,
    check=check_of(CALLS, {'entriesDigest', 'entriesKept', 'store', 'nodesKept', 'entriesBetween',
                           'bothBetween', 'receiver', 'memberEntries', 'memberBetween'},
                   (PANIC_DIVISION, PANIC_INDEX)),
    signatures=source_signatures())


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
