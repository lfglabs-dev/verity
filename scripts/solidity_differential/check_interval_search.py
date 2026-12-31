"""Bounded interval-narrowing `while (true)` and `while (lo <= hi)` search loops (A/B/C)."""
import random, sys
from pathlib import Path
from . import two_route_campaign as t

FIXTURE, DRIVER = Path('Contracts/SolidityImportSmoke/IntervalSearchSequence.sol'), Path('Contracts/SolidityImportSmoke/IntervalSearchSequenceModel.lean')
CONTRACT = 'IntervalSearchFixture'
MINIMUM_TRANSACTIONS = 50
MUTANT = ('if (mid == 255 - skip) { hi = mid - 1; continue; }', 'if (mid == 255 - skip) { hi = mid - 1; break; }')


def plan(count, seed, target, accounts, aligned):
    rng, built = random.Random(seed), t.Plan(target, len(accounts), aligned)
    specs = (
        ('guardedMidSearch(uint8,uint8,uint8,uint8,uint8)', ['uint8'] * 5, (
            (0, 100, 50, 75, 255), (0, 100, 200, 50, 255), (0, 100, 255, 75, 50), (10, 10, 0, 10, 0),
            (20, 10, 0, 15, 0), (200, 200, 0, 100, 0), (0, 127, 63, 126, 255), (0, 127, 192, 1, 255))),
        ('rangeSearch8(uint8,uint8,uint8,uint8)', ['uint8'] * 4, (
            (0, 255, 255, 255), (0, 255, 0, 254), (0, 0, 1, 0), (0, 0, 0, 1), (255, 255, 254, 1), (10, 5, 7, 99), (5, 25, 19, 15))),
        ('uncheckedBitwiseSearch(uint8,uint8,uint8)', ['uint8'] * 3, (
            (0, 255, 255), (0, 255, 0), (0, 255, 127), (200, 250, 225), (10, 10, 10), (20, 10, 15), (0, 1, 0), (0, 2, 1))),
        ('helperAndWideSearch(uint256,uint256,uint256,uint256)', ['uint256'] * 4, (
            (0, 100, 50, 999), (0, 100, 75, 50), (0, 100, 101, 50), (0, 0, 0, 1), (0, 1, 0, 2),
            (50, 10, 20, 0), ((1 << 255), (1 << 255) + 10, (1 << 255) + 5, 0), (10, 500, 1, 255), (0, 1000, 0, 500))),
        ('mixedLowMidSearch(uint8,uint8,uint8)', ['uint8'] * 3, ((0, 255, 255), (0, 255, 0), (0, 1, 0), (10, 10, 5))),
        ('innerExitCondSearch(uint8,uint8,uint8)', ['uint8'] * 3, ((0, 255, 255), (0, 255, 0), (0, 2, 1), (10, 10, 5))),
        ('wrappingTargetWalk(uint256,uint256,uint256)', ['uint256'] * 3, (
            (0, (1 << 256) - 3, 10), (0, (1 << 256) - 3, 3), (0, (1 << 256) - 3, 2), (2, 9, 5), (9, 2, 7), (9, 2, 20), (9, 2, 0), (4, 4, 6))),
    )
    for sig, tys, rows in specs:
        for row in rows: built.add(sig, tys, list(row))
    built.add('readState()', [], [])
    while len(built.calls) < count:
        sig, tys, _ = specs[rng.randrange(len(specs))]
        hi = 128 if sig.startswith('guarded') else 256 if tys[0] == 'uint8' else 200
        built.add(sig, tys, [rng.randrange(hi if i < 2 else (256 if tys[0] == 'uint8' else 200)) for i in range(len(tys))])
    return built.calls

CAMPAIGN = t.Campaign('interval-search', 'Bounded interval-narrowing `while (true)` and `while (lo <= hi)` search loops',
                      FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3617, mutant=MUTANT, check=lambda rows, _: t.require_statuses(rows))
main = lambda: t.main(CAMPAIGN, __doc__)
if __name__ == '__main__': sys.exit(main())
