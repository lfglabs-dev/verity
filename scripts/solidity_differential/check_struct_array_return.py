"""`S[] memory` root results (#3030) through source EVM, Denote, and compiled model across solc
0.8.28 & 0.8.34 and via-IR & legacy (optionally with the optimizer off, the Hardhat 3 profile).

The fixture (`StructArrayReturnSequence.sol`) exercises:
- named results (the issue's shape: `result = new S[](n)`, filled element by element from a
  mapping of structs, returned by falling off the end), unnamed results through a local, an early
  `return result` (the zero-length array at `0x60`), and an empty body;
- structs with `string` and `bytes` members beside narrow scalars, copied whole from top-level,
  one- and two-key mapping structs and storage pointers: empty, short (1, 31 bytes) and long (32,
  33, 70 bytes) strings, and zeroed elements left in place (empty strings);
- the ABI encoding: per-element offsets, then each tuple with its byte tails; flat structs inline;
- `Panic(0x32)` for out-of-range writes, `Panic(0x41)` for `new S[](2**64)`, and `Panic(0x22)` on a
  corrupt source string header, which both pipelines raise before the index bounds check;
- aliasing (`b = a; b[0] = ...; a = new ...; return b`), `.length`, flat member writes and literals.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/StructArrayReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructArrayReturnSequenceModel.lean')
CONTRACT = 'StructArrayReturnFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StructArrayReturnSequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.27': '0.8.27+commit.40a35a09', '0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
# The model allocates one element too many in the issue's shape: the length word and every
# offset of the returned array must make the routes diverge.
NEGATIVE_SWAP = (
    '    function firstNotes(uint256 count) external view returns (Note[] memory result) {\n'
    '        result = new Note[](count);',
    '    function firstNotes(uint256 count) external view returns (Note[] memory result) {\n'
    '        result = new Note[](count + 1);',
)

ADDR_A = '0x' + '00' * 19 + '11'

STR_POOL = ['', 'x', 'hello', 'a' * 31, 'b' * 32, 'c' * 33, 'd' * 40, 'e' * 64, 'f' * 70]
BYTES_POOL = [b'', b'\x01', bytes(range(31)), bytes(range(32)), bytes(range(33)), bytes([0xab] * 70)]

MINIMUM_TRANSACTIONS = 96

ENTRIES_SLOT = 0
NOTES_SLOT = 1
FLATS_SLOT = 2


def _h(*words):
    return int.from_bytes(keccak(b''.join(w.to_bytes(32, 'big') for w in words)), 'big')


def transactions_for(count, seed, target):
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        signature = f'{function}({",".join(types)})'
        encoded = encode(types, values) if types else b''
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({
            'id': str(index),
            'function': function,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': '0x' + keccak(text=signature)[:4].hex() + encoded.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': 2 + index,
        })

    U = 'uint256'

    def note_text_slot(k):
        return _h(k, NOTES_SLOT) + 1

    # 1. The issue's shape over empty, short and long strings; unnamed result; zeroed tail.
    for k, text in enumerate(['', 'hi', 'c' * 33, 'd' * 70, 'a' * 31, 'b' * 32]):
        add('setNote', [U, 'string'], [k, text])
    for n in (0, 1, 3, 6, 8):
        add('firstNotes', [U], [n])
    for n in (0, 4, 7):
        add('firstNotesUnnamed', [U], [n])
    add('readWord', [U], [note_text_slot(3)])

    # 2. Several dynamic members beside narrow scalars; skipped elements stay zeroed.
    add('setEntry', [U, 'string', 'bytes', 'uint64'], [0, 'e' * 64, bytes([0xab] * 70), 2**64 - 1])
    add('setEntry', [U, 'string', 'bytes', 'uint64'], [1, '', b'', 0])
    add('setEntry', [U, 'string', 'bytes', 'uint64'], [2, 'x', bytes(range(33)), 7])
    add('setEntry', [U, 'string', 'bytes', 'uint64'], [4, 'b' * 32, bytes(range(31)), 9])
    for n, stride in ((5, 0), (6, 1), (0, 0), (3, 5), (5, 3)):
        add('sparseEntries', [U, U], [n, stride])

    # 3. Early `return result`, reverse fill, empty body, storage pointer and 2-key sources.
    for n, early in ((3, False), (3, True), (0, False), (6, False)):
        add('latest', [U, 'bool'], [n, early])
    add('empty', [], [])
    for n in (0, 3, 6):
        add('fromPointer', [U], [n])
    add('setInbox', [U, 'string'], [0, 'x' * 40])
    add('setInbox', [U, 'string'], [1, ''])
    add('setInbox', [U, 'string'], [2, 'short'])
    add('fromInbox', ['address', U], [SENDER, 3])
    add('fromInbox', ['address', U], [SENDER, 0])
    add('fromInbox', ['address', U], [ADDR_A, 2])
    add('pinnedTwice', [], [])
    add('setPinned', ['string'], ['p' * 35])
    add('pinnedTwice', [], [])
    add('setPinned', ['string'], ['q'])
    add('pinnedTwice', [], [])

    # 4. Panics: out-of-range write, oversized allocation, corrupt source string header.
    add('outOfBounds', [U, U], [2, 1])
    add('outOfBounds', [U, U], [1, 1])
    add('outOfBounds', [U, U], [0, 0])
    add('firstNotes', [U], [2**64])
    add('firstNotesUnnamed', [U], [2**64])
    add('lengthOf', [U], [2**64])
    add('seedWord', [U, U], [note_text_slot(3), 11])
    add('outOfBounds', [U, U], [1, 3])
    add('outOfBounds', [U, U], [4, 3])
    add('firstNotes', [U], [4])
    add('firstNotes', [U], [3])
    add('fromPointer', [U], [4])
    add('seedWord', [U, U], [note_text_slot(3), 2 * 70 + 1])
    add('firstNotes', [U], [4])
    add('seedWord', [U, U], [note_text_slot(2), 64])
    add('firstNotes', [U], [3])
    add('seedWord', [U, U], [note_text_slot(2), 2 * 33 + 1])
    add('firstNotes', [U], [3])

    # 5. Aliasing and `.length`.
    add('aliasWrite', [U, U], [0, 1])
    add('aliasWrite', [U, U], [2, 3])
    add('aliasWrite', [U, U], [1, 5])
    add('lengthOf', [U], [0])
    add('lengthOf', [U], [5])

    # 6. Flat structs: named and unnamed results, member writes, literals.
    add('setFlat', [U, U, 'bool'], [0, 5, True])
    add('setFlat', [U, U, 'bool'], [1, 2**256 - 1, False])
    add('setFlat', [U, U, 'bool'], [2, 0, True])
    for n in (0, 3, 5):
        add('firstFlats', [U], [n])
    add('firstFlatsUnnamed', [U], [4])
    add('firstFlatsUnnamed', [U], [0])
    add('flatLiterals', [U, U], [1, 2])
    add('flatLiterals', [U, U], [2**256 - 1, 0])
    add('firstFlats', [U], [2**64])

    # 7. Overwrites shrink and grow the copied strings.
    add('setNote', [U, 'string'], [1, 'f' * 70])
    add('setNote', [U, 'string'], [3, ''])
    add('firstNotes', [U], [5])
    add('setNote', [U, 'string'], [1, 'z'])
    add('firstNotesUnnamed', [U], [5])
    add('readWord', [U], [note_text_slot(1)])

    # 8. `while` early exit resetting the loop variable before `break` (#3030), including
    #    nested `if/else`, sentinel loops, and `GreetingsRegistry.getLastMessages`-shaped loops.
    add('whileResetBreakShift', [U, U, U], [0, 0, 77])
    add('whileResetBreakShift', [U, U, U], [10, 5, 99])
    add('whileResetBreakShift', [U, U, U], [10, 99, 77])
    add('whileResetBreakNested', [U, U, U, 'bool'], [5, 3, 42, True])
    add('whileResetBreakNested', [U, U, U, 'bool'], [5, 3, 42, False])
    add('whileResetBreakNested', [U, U, U, 'bool'], [0, 3, 42, True])
    add('whileResetBreakSentinel', [U, U, U, U], [10, 2, 6, 123])
    add('whileResetBreakSentinel', [U, U, U, U], [10, 2, 1, 123])
    add('setMessageLink', [U, 'address', U, 'string'], [1, SENDER, 0, 'first'])
    add('setMessageLink', [U, 'address', U, 'string'], [2, ADDR_A, 1, 'second-' + 'm' * 33])
    add('setMessageLink', [U, 'address', U, 'string'], [3, SENDER, 2, 'third'])
    add('setMessageLink', [U, 'address', U, 'string'], [4, '0x' + '00' * 20, 3, 'deleted'])
    add('setMessageLink', [U, 'address', U, 'string'], [5, ADDR_A, 4, 'after-gap'])
    add('getLastMessages', [U, U], [3, 2])
    add('getLastMessages', [U, U], [3, 5])
    add('getLastMessages', [U, U], [5, 4])
    add('getLastMessages', [U, U], [4, 3])
    add('getLastMessages', [U, U], [3, 0])
    add('getLastMessages', [U, U], [0, 3])
    add('walkLinks', [U, U], [3, 2])
    add('walkLinks', [U, U], [3, 5])
    add('walkLinks', [U, U], [5, 4])
    add('walkLinks', [U, U], [4, 3])
    add('walkLinks', [U, U], [3, 0])
    while len(calls) < MINIMUM_TRANSACTIONS:
        add('firstNotes', [U], [len(calls) % 7])

    while len(calls) < count:
        choice = rng.randrange(0, 12)
        k = rng.randrange(0, 8)
        if choice == 0:
            add('setNote', [U, 'string'], [k, rng.choice(STR_POOL)])
        elif choice == 1:
            add('firstNotes', [U], [rng.randrange(0, 10)])
        elif choice == 2:
            add('firstNotesUnnamed', [U], [rng.randrange(0, 10)])
        elif choice == 3:
            add('sparseEntries', [U, U], [rng.randrange(0, 7), rng.randrange(0, 3)])
        elif choice == 4:
            add('setEntry', [U, 'string', 'bytes', 'uint64'],
                [rng.randrange(0, 6), rng.choice(STR_POOL), rng.choice(BYTES_POOL), rng.randrange(0, 2**64)])
        elif choice == 5:
            add('latest', [U, 'bool'], [rng.randrange(0, 9), rng.random() < 0.2])
        elif choice == 6:
            add('fromPointer', [U], [rng.randrange(0, 9)])
        elif choice == 7:
            add('outOfBounds', [U, U], [rng.randrange(0, 4), rng.randrange(0, 4)])
        elif choice == 8:
            add('setInbox', [U, 'string'], [rng.randrange(0, 4), rng.choice(STR_POOL)])
            add('fromInbox', ['address', U], [SENDER, rng.randrange(0, 5)])
        elif choice == 9:
            add('aliasWrite', [U, U], [rng.randrange(0, 4), k])
        elif choice == 10:
            add('setFlat', [U, U, 'bool'], [k, rng.choice([0, 1, 2**255, 2**256 - 1]), rng.random() < 0.5])
        else:
            add('firstFlats', [U], [rng.randrange(0, 9)])
    return calls[:max(count, MINIMUM_TRANSACTIONS)]


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False, optimizer=True):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    before, after = NEGATIVE_SWAP
    if source.count(before) != 1:
        raise HarnessError('nonunique negative-control anchor')
    (directory / 'Sequence.sol').write_text(source)
    model_source = source.replace(before, after) if negative_control else source
    (directory / 'ModelSequence.sol').write_text(model_source)
    runs = 'some 200' if optimizer else 'none'
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "cancun", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := {runs}, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'cancun', 'viaIR': not legacy,
                'optimizer': {'enabled': optimizer, 'runs': 200}, 'metadata': {'bytecodeHash': 'none'}}
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = [s.replace('«', '').replace('»', '') for s in roots(template)]
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'cancun', 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    target = address(0)
    calls = transactions_for(transactions, seed, target)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code]),
        'model': Denote(directory / 'B', driver, target),
        'compiled': EVM(directory / 'C', [compiled_code]),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
        'seed': seed,
        'solc': solc_version,
        'legacy': legacy,
        'optimizer': optimizer,
        'negativeControl': negative_control,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (0 if result['divergences'] else 1), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=120)
    parser.add_argument('--seed', type=int, default=3030)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--no-optimizer', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every return shape and panic')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='struct-array-return-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control, not args.no_optimizer)
    pipeline = ('legacy' if args.legacy else 'via-IR') + (' no-optimizer' if args.no_optimizer else '')
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'struct-array-return negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'struct-array-return ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'struct-array-return ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
