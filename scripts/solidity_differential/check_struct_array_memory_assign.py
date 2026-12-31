"""A/B/C campaign of `S[] calldata` values assigned to `S[] memory` variables (#3188).

`S[] memory x = y;`, `x = y;` for a local or a named result, and `return y;` run the conversion of
`check_struct_array_memory_copy`, whose encodings this campaign reuses, at their own statement.
Results are ABI-encoded copies; `twice` and `rebound` make two copies in one frame.
"""
from pathlib import Path
import sys

from . import two_route_campaign as t
from .check_struct_array_memory_copy import (
    BAD_BUNDLES, BAD_ENTRIES, BAD_PAIRS, BUNDLES, ENTRIES, ENTRY, M, PAIR, PAIRS,
    PANIC_DIVISION, PANIC_INDEX, PANIC_OVERFLOW, check_of, crossed, plan_of, sampled, source_signatures)

FIXTURE = Path('Contracts/SolidityImportSmoke/StructArrayMemoryAssignSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructArrayMemoryAssignSequenceModel.lean')
CONTRACT = 'StructArrayMemoryAssignFixture'
MUTANT = ('out[i].stake = out[i].stake + by;', 'out[i].stake = out[i].stake ^ by;')
BUNDLE = f'(uint8,{PAIR})'
NAMES = {'Pair[]': PAIR, 'Entry[]': ENTRY, 'Bundle': BUNDLE}


def without_entries(bundle):
    """A `(kind, pairs, entries)` bundle of the shared encodings as this fixture's `Bundle`: the
    entries' offset word dropped, the pairs' own offset and the data behind it one word earlier."""
    kind, offset, _, *rest = bundle
    return [kind, offset - 32 if offset == 96 else offset] + rest


def word_calls():
    calls = []
    calls += sampled(f'initialized({PAIR},uint256)', (PAIRS, BAD_PAIRS), ([5, 0, M - 1], []))
    calls += sampled(f'named({PAIR},uint256)', (PAIRS, BAD_PAIRS), ([5, 0, M - 1], []))
    calls += sampled(f'returned({PAIR})', (PAIRS, BAD_PAIRS))
    calls += sampled(f'member({BUNDLE})', ([without_entries(b) for b in BUNDLES],
                                           [without_entries(b) for b in BAD_BUNDLES]))
    for name in ('initializedEntries', 'returnedEntries', 'namedEntries'):
        calls += sampled(f'{name}({ENTRY})', (ENTRIES, BAD_ENTRIES))
    calls += sampled(f'twice({PAIR},uint256)', (PAIRS, BAD_PAIRS), ([5, 0, M - 1], []))
    calls += sampled(f'rebound({PAIR},{PAIR})', (PAIRS, BAD_PAIRS), (PAIRS[::-1], BAD_PAIRS))
    calls += crossed(f'ordered(uint256,{ENTRY},uint256)', [3, 0],
                     [ENTRIES[0], ENTRIES[1], BAD_ENTRIES[0], BAD_ENTRIES[1]], [3, 0])
    return calls


CALLS = word_calls()
MINIMUM_TRANSACTIONS = len(CALLS) + 4
CAMPAIGN = t.Campaign(
    'struct-array-memory-assign',
    '`S[] calldata` values initializing, assigned to or returned as `S[] memory`, on valid and '
    'malformed calldata: source EVM / Denote / compiled model on word-aligned calldata, source EVM / '
    'compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan_of(CALLS), MINIMUM_TRANSACTIONS, 3188,
    mutant=MUTANT, raw=True,
    check=check_of(CALLS, {'initializedEntries', 'returnedEntries', 'namedEntries', 'ordered'},
                   (PANIC_DIVISION, PANIC_INDEX, PANIC_OVERFLOW)),
    signatures=source_signatures(DRIVER, NAMES))


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
