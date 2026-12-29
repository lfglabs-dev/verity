"""Evaluation order beside state-changing typed interface calls (#3265): source EVM, Denote and
compiled model.

`EvalOrderTypedCallSequence.sol` puts a `nonpayable` typed interface call (directly, or inside an
inlined helper) next to sibling expressions whose order is observable: internal-call arguments
(`args*`) and multi-value `return` components (`tuple*`: through a helper, a helper loop and a
tuple declaration). A `total` sibling on the call's left must be read before the call and before
the callee's re-entrant `poke(77)`, one on its right after it; `_bump()` before or after the call
is observable in the final `total`; a reverting call (`Refused(9)` bubbled, an empty revert, a
short return) must stop `_guard`, whose `Halted` revert must not win, and `_guard` on the call's
left must stop the call. `takeMax` passes `type(uint256).max` to the call, and `encodedIndex`
reads `values[index]` (bounds-checked, `Panic(0x32)`), `extra + 1` (`Panic(0x11)`) and
`entries[total]` among `abi.encode` arguments, in that order.

Cells: solc 0.8.24 and 0.8.28 (EVM `cancun`, the compilers of the imported builds that motivated
#3265), 0.8.34 and 0.8.38 (`osaka`), each via-IR and legacy. Callees, campaign and negative
control are those of `check_nonview_typed_call.py` (`ReentrantCallbackHook` accounts, an account
without code, the sender EOA; the negative control replays the witness with every hook as an
account without code on the model route only).
"""
import argparse
from pathlib import Path
import sys
import tempfile

from . import check_nonview_typed_call as nonview

MAX_WORD = (1 << 256) - 1
POKED = nonview.POKED
CELLS = [
    # (label, solc binary, importer solc long version, viaIR, EVM version)
    ('0.8.24-via-ir', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', True, 'cancun'),
    ('0.8.24-legacy', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', False, 'cancun'),
    ('0.8.28-via-ir', 'solc-0.8.28', '0.8.28+commit.7893614a', True, 'cancun'),
    ('0.8.28-legacy', 'solc-0.8.28', '0.8.28+commit.7893614a', False, 'cancun'),
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True, 'osaka'),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False, 'osaka'),
    ('0.8.38-via-ir', 'solc-0.8.38', '0.8.38+commit.1835d247', True, 'osaka'),
    ('0.8.38-legacy', 'solc-0.8.38', '0.8.38+commit.1835d247', False, 'osaka'),
]


def target_entry(signature):
    return (signature, lambda target: (['address'], [target]))


def flag_entry(signature, flag):
    return (signature, lambda target: (['address', 'bool'], [target, flag]))


def index_entry(values, index, extra):
    return ('encodedIndex(uint256[],uint256,uint256)',
            lambda _target: (['uint256[]', 'uint256', 'uint256'], [values, index, extra]))


CASES = {
    # Slots: total 0, seen 1, trace 2, entries 3. The witness `argsCallThenRead` against the
    # re-entering hook (which answers 5 after `poke(77)`) leaves total = 77, seen = 5 * 1000 + 77.
    'order': {
        'fixture': 'Contracts/SolidityImportSmoke/EvalOrderTypedCallSequence.sol',
        'contract': 'EvalOrderTypedCallSequence',
        'entry_points': [
            target_entry('argsCallThenRead(address)'),
            target_entry('argsReadThenCall(address)'),
            target_entry('argsSenderThenHelper(address)'),
            target_entry('argsBumpThenCall(address)'),
            target_entry('argsCallThenBump(address)'),
            flag_entry('argsCallThenGuard(address,bool)', True),
            flag_entry('argsCallThenGuard(address,bool)', False),
            flag_entry('argsGuardThenCall(address,bool)', True),
            flag_entry('argsGuardThenCall(address,bool)', False),
            target_entry('tupleReadThenCall(address)'),
            target_entry('tupleCallThenRead(address)'),
            target_entry('tupleLoop(address)'),
            target_entry('tupleDeclaration(address)'),
            target_entry('takeMax(address)'),
            index_entry([3, 4], 1, 7),
            index_entry([3, 4], 2, MAX_WORD),
            index_entry([3, 4], 0, MAX_WORD),
            ('setEntry(uint256,uint256)', lambda _target: (['uint256', 'uint256'], [POKED, 9])),
        ],
        'callbacks': [nonview.POKE, nonview.REFUSE], 'hooks': nonview.WORD_HOOKS, 'poke': True,
        'witness': nonview.slot_check((0, POKED), (1, 5 * 1000 + POKED)),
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
              Path(tempfile.mkdtemp(prefix='eval-order-typed-call-', dir='.lake')).resolve())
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
            print(f'{verdict} eval-order-typed-call {name} [{cell[0]}]', flush=True)
            if code:
                failed = True
                if not args.keep_going:
                    raise SystemExit(f'eval-order typed call divergence ({name}, {cell[0]}): {output}')
    if failed:
        raise SystemExit(f'eval-order typed call divergence: {output}')
    print(f'eval-order typed call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
