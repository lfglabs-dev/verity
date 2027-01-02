"""External `try` inside an internal helper that returns a value (#3265): source EVM, Denote and
compiled model.

`TryInHelperSequence.sol` puts `try` statements in internal helpers: every clause returns
(`condition`, `statement`, `twice`, `outer`), some clauses return and the others fall through with
a named result (`named`), none returns (`through`), a `catch (bytes memory)` that reverts with a
custom error or re-raises by assembly, called inside `require` (`accepted`), no fallback clause and
a success clause that reverts (`errorOnly`), `break`, `continue` and `return` in a helper loop
(`loop`), nested statements (`nested`), a modifier with code after `_;` (`guarded`), a `view`
helper (`peek`), and an argument with effects (`ordered`) or that itself fails (`argument`).

`TryInHelperPositions.sol` varies the call position and the helper: a tuple component, an operand
of `&&` and `||`, a conditional expression, an assignment, two results, no result, and a modifier
whose body has the `try`.

`UncheckedHelperBranches.sol` (#3300) checks the arithmetic mode of the branches of an `if` or a
`try` when one of them returns, in helpers with no result, two results, a memory struct and a
memory array: a branch after one that left the `unchecked` block still wraps, and a branch after
one that returned from its own `unchecked` block still panics. `HelperLoopReturnBranches.sol`
returns from a loop inside a branch, a clause or a block: the statements after it do not run.

The caller writes storage before the call, so a caught failure must keep that write and drop the
callee's own. Callees (`ReentrantCallbackHook` accounts, an account without code, the sender EOA)
return exact, short, long, dirty and empty data, revert with no data, and call the fixture back:
`poke(77)` commits and the hook then returns or reverts, and the reverting callbacks give the
payload the hook bubbles: `Error(string)`, `Panic(uint256)`, a custom error, a malformed
`Error(string)` and a short `Panic(uint256)`.

Cells: solc 0.8.24, 0.8.27 and 0.8.28 (EVM `cancun`) and 0.8.34 (`osaka`), each via-IR and legacy.
Campaign and negative control are those of `check_nonview_typed_call.py` (the negative control
replays the witness with every hook as an account without code on the model route only).
"""
import argparse
from pathlib import Path
import sys
import tempfile

from . import check_nonview_typed_call as nonview

POKED = nonview.POKED
CELLS = [
    # (label, solc binary, importer solc long version, viaIR, EVM version)
    ('0.8.24-via-ir', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', True, 'cancun'),
    ('0.8.24-legacy', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', False, 'cancun'),
    ('0.8.27-via-ir', 'solc-0.8.27', '0.8.27+commit.40a35a09', True, 'cancun'),
    ('0.8.27-legacy', 'solc-0.8.27', '0.8.27+commit.40a35a09', False, 'cancun'),
    ('0.8.28-via-ir', 'solc-0.8.28', '0.8.28+commit.7893614a', True, 'cancun'),
    ('0.8.28-legacy', 'solc-0.8.28', '0.8.28+commit.7893614a', False, 'cancun'),
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True, 'osaka'),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False, 'osaka'),
]
CALLBACKS = ['fail()', 'panics()', 'malformed()', 'shortPanic()']
HOOKS = nonview.WORD_HOOKS + [(signature, 0, 0, 0, 0, nonview.returning(32, 1))
                              for signature in CALLBACKS] + [
    (None, 0, 0, 0, 0, nonview.returning(32, 1, nonview.NO_CALLBACK)),   # 16 exact `true` / 1
    (None, 0, 0, 0, 0, nonview.returning(32, 0, nonview.NO_CALLBACK)),   # 17 exact `false` / 0
]


def entry(name, value):
    return (f'{name}(address,uint256)', lambda target: (['address', 'uint256'], [target, value]))


POSITION_HOOKS = nonview.WORD_HOOKS + HOOKS[-2:]
BRANCH_FUNCTIONS = ('voidTryLost', 'voidIfLost', 'nestedLost', 'pairIfLost', 'pairTryLost',
                    'pointIfLost', 'pointTryLost', 'wordsIfLost', 'voidIfLeak', 'voidTryLeak',
                    'nestedLeak', 'pairIfLeak', 'pairTryLeak', 'pointIfLeak', 'pointTryLeak')
LOOP_FUNCTIONS = ('tryLoop', 'ifLoop', 'blockLoop', 'whileLoop', 'pairLoop', 'modifiedLoop',
                  'revertingLoop')
CASES = {
    # Slots: total 0, seen 1, tail 2, spare 3. The witness `condition` against the re-entering
    # hook: `poke(77)` writes `total`, the helper returns true and the caller adds 1.
    'helper': {
        'fixture': 'Contracts/SolidityImportSmoke/TryInHelperSequence.sol',
        'contract': 'TryInHelperSequence',
        'entry_points': [
            entry('condition', 4), entry('statement', 5), entry('twice', 6), entry('named', 7),
            entry('through', POKED), entry('accepted', 3), entry('accepted', 0),
            entry('errorOnly', 2), entry('loop', 1), entry('nested', 8), entry('guarded', 9),
            entry('peek', 10), ('ordered(address)', lambda target: (['address'], [target])),
            entry('argument', 7), entry('argument', 0), entry('outer', 11),
        ],
        'callbacks': [nonview.POKE, nonview.REFUSE, *CALLBACKS], 'hooks': HOOKS, 'poke': True,
        'witness': nonview.slot_check((0, POKED + 1), (1, 1)),
    },
    # Slots: total 0, seen 1, tail 2. The witness `pair` against the re-entering hook.
    'positions': {
        'fixture': 'Contracts/SolidityImportSmoke/TryInHelperPositions.sol',
        'contract': 'TryInHelperPositions',
        'entry_points': [
            entry('pair', 4), entry('tuple', 5), entry('returned', 6), entry('first', 7),
            entry('second', 8), entry('either', 9), entry('chosen', 10), entry('assigned', 11),
            entry('nothing', 12), entry('modified', 13),
        ],
        'callbacks': [nonview.POKE, nonview.REFUSE], 'hooks': POSITION_HOOKS, 'poke': True,
        'witness': nonview.slot_check((0, POKED), (1, 1), (2, 1)),
    },
    # Slots: total 0, seen 1, tail 2. `x - 100` and the like wrap for 3 and not for 300. The
    # witness `voidTryLost` against the re-entering hook: the success clause and `seen += 5`.
    'unchecked': {
        'fixture': 'Contracts/SolidityImportSmoke/UncheckedHelperBranches.sol',
        'contract': 'UncheckedHelperBranches',
        'entry_points': [entry(name, value) for name in BRANCH_FUNCTIONS for value in (3, 300)],
        'callbacks': [nonview.POKE, nonview.REFUSE], 'hooks': nonview.WORD_HOOKS[:7], 'poke': True,
        'witness': nonview.slot_check((0, POKED), (1, 6)),
    },
    # Slots: total 0, seen 1, tail 2. The witness `tryLoop` against the re-entering hook: the loop
    # in the success clause returns at its second iteration, so `tail` is never written.
    'loop-return': {
        'fixture': 'Contracts/SolidityImportSmoke/HelperLoopReturnBranches.sol',
        'contract': 'HelperLoopReturnBranches',
        'entry_points': [entry(name, value) for name in LOOP_FUNCTIONS for value in (1, 9)],
        'callbacks': [nonview.POKE, nonview.REFUSE], 'hooks': nonview.WORD_HOOKS[:7], 'poke': True,
        'witness': nonview.slot_check((0, POKED), (1, 1), (2, None)),
    },
}

MINIMUM_TRANSACTIONS_BY_CASE = {name: nonview.case_minimum(spec) for name, spec in CASES.items()}
MINIMUM_TRANSACTIONS = max(MINIMUM_TRANSACTIONS_BY_CASE.values())


def main():
    from .engine import write_json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', action='append', choices=sorted(CASES))
    parser.add_argument('--transactions', type=int,
                        help='per case; default and minimum: MINIMUM_TRANSACTIONS_BY_CASE of the case')
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--keep-going', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    names = args.case or list(CASES)
    for name in names:
        if args.transactions is not None and args.transactions < MINIMUM_TRANSACTIONS_BY_CASE[name]:
            parser.error(f'{name}: at least {MINIMUM_TRANSACTIONS_BY_CASE[name]} transactions cover every '
                         'entry point and callee')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='try-in-helper-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    failed = False
    for name in names:
        for cell in selected:
            # A single selected case and cell writes its campaign at `--output` itself
            # (mutation runs).
            directory = output if len(names) == 1 and len(selected) == 1 else output / name / cell[0]
            transactions = args.transactions or MINIMUM_TRANSACTIONS_BY_CASE[name]
            code, report = nonview.campaign(directory, CASES[name], cell[:4], transactions, args.seed,
                                            args.shrink_attempts, evm=cell[4])
            verdict = 'AGREE' if code == 0 else 'DIVERGE'
            summary.append({'case': name, 'cell': cell[0], 'verdict': verdict,
                            'reduced': report.get('reduced')})
            write_json(output / 'summary.json', summary)
            print(f'{verdict} try-in-helper {name} [{cell[0]}]', flush=True)
            if code:
                failed = True
                if not args.keep_going:
                    raise SystemExit(f'try in helper divergence ({name}, {cell[0]}): {output}')
    if failed:
        raise SystemExit(f'try in helper divergence: {output}')
    print(f'try in helper A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
