"""A/B/C campaign of functions with several results of which some are static structs (#3265).

solc allocates and zeroes every struct result at entry, `return` assigns the result variables, the
code after `_;` runs, and the ABI tuple inlines each struct, nested ones included. The plan sends
every root argument classes that reach each branch, each early return and dirty high bits of every
narrow member, `abi.decode` lengths around the allocation bound (`Panic(0x41)` against an empty
revert depends on the free pointer, so on the struct results allocated before it), dirty and
truncated heads, and random words, with storage changes in between.
"""
from pathlib import Path
import random
import sys

from .engine import HarnessError
from . import two_route_campaign as t

FIXTURE = Path('Contracts/SolidityImportSmoke/StaticStructTupleReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StaticStructTupleReturnSequenceModel.lean')
CONTRACT = 'StaticStructTupleReturnFixture'
MUTANT = ('return (b, a);', 'return (a, b);')
PANIC_ALLOCATION = '0x4e487b71' + format(0x41, '064x')
PANIC_OVERFLOW = '0x4e487b71' + format(0x11, '064x')
ERROR_STRING = '0x08c379a0'

# Roots of one `uint256`.
UNARY = ('forwards', 'forwardsUnnamed', 'forwardsEither', 'assigns', 'partlyNamed',
         'readsBeforeWrites', 'besideScalars', 'unnamed', 'earlyBranch', 'earlyLoop', 'modified',
         'modifiedForward', 'tupleAssigned', 'tupleElided', 'tupleLiteral', 'tupleRebinds',
         'tupleLocals', 'throughHelper', 'returnedTwice', 'swapped', 'fromStorage', 'clears',
         'besideArray', 'besideBytes', 'besideArrayUnnamed')
DECODERS = ('decodes', 'decodesUnnamed', 'besideArrayDecodes')
FROM_PARAMETERS = 'fromParameters((uint256,uint256),uint256)'
# Every residue the bodies branch on (2, 3, 4, 8), then words with every bit class set.
WORDS = [*range(12), 97, 99999, (1 << 64) - 1, 1 << 128, (1 << 255) + 12345, (1 << 256) - 1,
         int.from_bytes(bytes(range(1, 33)), 'big')]


def decode_words(length, elements):
    """Calldata words of a `bytes` argument holding `abi.encode(uint256[])` whose length word is
    `length`, followed by `elements`."""
    payload = [32, length, *elements]
    return [32, 32 * len(payload), *payload]


def word_calls():
    """The deterministic `(signature, argument words)` calls."""
    calls = [(f'{name}(uint256)', [x]) for name in UNARY for x in WORDS]
    calls += [('untouched()', []), ('untouchedUnnamed()', [])]
    calls += [(FROM_PARAMETERS, [a, b, c]) for a, b, c in
              ((1, 2, 3), (0, 0, 0), ((1 << 256) - 1, 5, 1 << 255))]
    calls += [(FROM_PARAMETERS, [1, 2]), ('forwards(uint256)', [])]
    for name in DECODERS:
        signature = f'{name}(bytes)'
        calls += [(signature, decode_words(n, [7] * n)) for n in (0, 1, 3)]
        calls += [(signature, decode_words(2, [7])), (signature, decode_words(1 << 64, []))]
        # `free pointer + 32 * (length + 1)` crosses `2^64 - 1` at a length that moves by one for
        # every word allocated before the decoder runs.
        calls += [(signature, decode_words((1 << 59) - 1 - words, [])) for words in range(24)]
    return calls


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = t.Plan(target, 0, aligned)

    def send(signature, words):
        built.raw(signature[:signature.index('(')],
                  t.selector(signature) + b''.join(w.to_bytes(32, 'big') for w in words))

    built.add('read()')
    for index, (signature, words) in enumerate(word_calls()):
        send(signature, words)
        if index % 25 == 0:
            built.add('change(uint256)', ['uint256'], [index * 7919 + 3])
    built.add('fail()')
    built.add('read()')
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        send(f'{rng.choice(UNARY)}(uint256)', [rng.getrandbits(rng.choice((4, 64, 256)))])
    return built.calls


def check(rows, calls):
    """Every root returns, and each decoder reaches both the allocation panic and the empty
    revert at lengths one word apart."""
    t.require_statuses(rows)
    returned, reverts = set(), {}
    for tx, row in zip(calls, rows, strict=True):
        if row['status'] == 'ok':
            returned.add(tx['function'])
        else:
            if (row['data'] not in ('0x', PANIC_ALLOCATION, PANIC_OVERFLOW)
                    and not row['data'].startswith(ERROR_STRING)):
                raise HarnessError(f'unexpected revert data {row["data"]} of {tx["function"]}')
            reverts.setdefault(tx['function'], set()).add(row['data'])
    missing = {signature[:signature.index('(')] for signature, _ in word_calls()} - returned
    if missing:
        raise HarnessError(f'roots that never return: {sorted(missing)}')
    for name in DECODERS:
        if not {'0x', PANIC_ALLOCATION} <= reverts.get(name, set()):
            raise HarnessError(f'{name} must reach both sides of the allocation bound')


MINIMUM_TRANSACTIONS = len(word_calls()) + (len(word_calls()) + 24) // 25 + 3
CAMPAIGN = t.Campaign(
    'static-struct-tuple-return',
    'several results with static `memory` structs, named or not: entry zeroing, forwarded and '
    'tuple-assigned helper results, early returns, modifiers, aliases and the free pointer, on '
    'source EVM / Denote / compiled model',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265,
    mutant=MUTANT, check=check, signatures={'fromParameters(Limit,uint256)': FROM_PARAMETERS})


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
