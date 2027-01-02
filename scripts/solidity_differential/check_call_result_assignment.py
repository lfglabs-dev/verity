"""A typed interface call's result assigned straight to an element or a member (#3265): source
EVM, Denote and compiled model.

`CallResultAssignmentSequence.sol` assigns a typed call's result to a memory array element
(constant and storage-read index), a storage array element, a mapping value with a computed key,
a struct member reached through a storage slot helper (a whole word, a packed half and a compound
update), plain and packed storage struct members, compound element and mapping updates, a `view`
callee's word and a state-changing callee's narrow `uint8` word (dirty words revert), a mapping value
keyed by the state variable the callee moves, a compound packed member, a member of a storage
pointer bound before the call, and a compound mapping update and a fixed-array element inside a
struct. solc evaluates the whole right-hand side first, then the
target's base, index or key, the bounds check and the packed slot read, then writes. The
re-entering hook's `poke(77)` pops `values` and sets `index = 1` (an even `poke` resets it), so a
bounds check made after the call fails where one made before it passes; it also writes the packed
neighbours and the target words, so a slot read before the call or a dropped write leaves
different storage. Reverting hooks (`Refused(9)` bubbled, an empty revert, short data) must win
over an out-of-bounds index that a previous `poke` left; `reset` moves `index` back to 0 before
`memoryIndexed`.

Cells: solc 0.8.24 and 0.8.28 (EVM `cancun`) and 0.8.34 (`osaka`), each via-IR and legacy.
Callees, campaign and negative control are those of `check_nonview_typed_call.py`
(`ReentrantCallbackHook` accounts, an account without code, the sender EOA; the negative control
replays the witness with every hook as an account without code on the model route only).
"""
import argparse
from pathlib import Path
import sys
import tempfile

from . import check_nonview_typed_call as nonview

POKED = nonview.POKED
NAMESPACED_SLOT = 0x1000
CELLS = [
    # (label, solc binary, importer solc long version, viaIR, EVM version)
    ('0.8.24-via-ir', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', True, 'cancun'),
    ('0.8.24-legacy', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', False, 'cancun'),
    ('0.8.28-via-ir', 'solc-0.8.28', '0.8.28+commit.7893614a', True, 'cancun'),
    ('0.8.28-legacy', 'solc-0.8.28', '0.8.28+commit.7893614a', False, 'cancun'),
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True, 'osaka'),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False, 'osaka'),
]


def target_entry(signature):
    return (signature, lambda target: (['address'], [target]))


CASES = {
    # The witness `namespacedMember` against the re-entering hook: `poke(77)` writes
    # `_data().zero = 78` and `_data().one = 77`, then the assignment stores the answered 5.
    'assign': {
        'fixture': 'Contracts/SolidityImportSmoke/CallResultAssignmentSequence.sol',
        'contract': 'CallResultAssignmentSequence',
        'entry_points': [
            target_entry('namespacedMember(address)'),
            target_entry('memoryConstant(address)'),
            target_entry('reset(address)'),
            target_entry('memoryIndexed(address)'),
            target_entry('storageElement(address)'),
            target_entry('mappingKey(address)'),
            target_entry('packedNamespaced(address)'),
            target_entry('packedPlain(address)'),
            target_entry('plainMember(address)'),
            target_entry('compoundElement(address)'),
            target_entry('compoundMapping(address)'),
            target_entry('compoundNamespaced(address)'),
            target_entry('viewElement(address)'),
            target_entry('narrowElement(address)'),
            target_entry('stateKey(address)'),
            target_entry('packedCompound(address)'),
            target_entry('pointerMember(address)'),
            target_entry('nestedMappingCompound(address)'),
            target_entry('nestedFixedElement(address)'),
        ],
        'callbacks': [nonview.POKE, nonview.REFUSE], 'hooks': nonview.WORD_HOOKS, 'poke': True,
        'witness': nonview.slot_check((NAMESPACED_SLOT, 5), (NAMESPACED_SLOT + 1, POKED)),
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
              Path(tempfile.mkdtemp(prefix='call-result-assignment-', dir='.lake')).resolve())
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
            print(f'{verdict} call-result-assignment {name} [{cell[0]}]', flush=True)
            if code:
                failed = True
                if not args.keep_going:
                    raise SystemExit(f'call result assignment divergence ({name}, {cell[0]}): {output}')
    if failed:
        raise SystemExit(f'call result assignment divergence: {output}')
    print(f'call result assignment A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
