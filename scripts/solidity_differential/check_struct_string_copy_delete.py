"""Whole-struct storage copy and `delete` for structs with `string`/`bytes` members (#3028)
through source EVM, Denote, and compiled model across solc 0.8.28 & 0.8.34 and via-IR & legacy.

The fixture (`StructStringCopyDeleteSequence.sol`) exercises:
- short (0, 1, 5, 31 bytes) and long (32, 33, 40, 64, 70, 100 bytes) `string` and `bytes` members
  alongside packed scalar members (`address`, `uint8`, `bool`, `uint64`);
- long -> short, long -> shorter-long, short -> long, empty -> non-empty, non-empty -> empty
  overwrites with explicit `sload` checks on raw `keccak256(slot) + 0..3` tail words;
- nonzero dirty storage padding words and dirty zero-length string headers on ordinary mapping,
  2-key nested mapping, top-level, and ERC-7201 raw-slot structs, observing full 256-bit words
  with `readWord` and full storage-state comparison across all three routes (no padding masking);
- runtime self-copy (`copyEntry(k, k)`, `copyEntryViaAlias(k, k)`, `selfCopyTop()`, `copyRaw(k, k)`,
  `copyDynamicOnly(k, k)`) on both short and >32-byte long strings, plus `moveEntry(k, k)` and
  `moveEntry(from, to)`;
- dynamic-only structs (`DynamicOnly`), cross-layout copies (`nested` <-> `raw`, `entries` <-> `top`),
  key evaluation order (`copyRhsPostInc`, `copyLhsPostInc`);
- `delete` on empty, short, and multi-word long strings/bytes, plus `Panic(0x22)` and `Panic(0x41)`
  reverts on corrupt headers;
- real neighbor preservation (`smallNeighbor`, `neighborSentinel`, and untouched mapping entries).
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

FIXTURE = Path('Contracts/SolidityImportSmoke/StructStringCopyDeleteSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructStringCopyDeleteSequenceModel.lean')
CONTRACT = 'StructStringCopyDeleteFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteSequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.27': '0.8.27+commit.40a35a09', '0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
RAW_SLOT = 0x79b4402849e9301de01c1662e83cb9dc5a09a5206b5ed4de7429ce4e16d79900
NEGATIVE_SWAP = (
    '    function moveEntry(uint256 from, uint256 to) external {\n'
    '        entries[to] = entries[from];\n'
    '        delete entries[from];\n'
    '    }',
    '    function moveEntry(uint256 from, uint256 to) external {\n'
    '        entries[to] = entries[from];\n'
    '    }',
)

ADDR_A = '0x' + '00' * 19 + '11'
ADDR_B = '0x' + '00' * 19 + '22'
ADDR_C = '0x' + '00' * 19 + '33'

STR_EMPTY = ''
STR_ONE = 'x'
STR_SHORT = 'hello'
STR_31 = 'a' * 31
STR_32 = 'b' * 32
STR_33 = 'c' * 33
STR_40 = 'd' * 40
STR_64 = 'e' * 64
STR_70 = 'f' * 70
STR_100 = 'g' * 100

BYTES_POOL = [
    b'',
    b'\x01',
    b'\x01\x02\x03\x04\x05',
    bytes(range(31)),
    bytes(range(32)),
    bytes(range(33)),
    bytes([0xab] * 64),
    bytes([0xcd] * 70),
    bytes([0xef] * 100),
]

STR_POOL = [
    STR_EMPTY, STR_ONE, STR_SHORT, STR_31, STR_32, STR_33, STR_40, STR_64, STR_70, STR_100,
]

MINIMUM_TRANSACTIONS = 72


def _h(*words):
    return int.from_bytes(keccak(b''.join(w.to_bytes(32, 'big') for w in words)), 'big')


def _entry_slot(k):
    return _h(k, 0)


def _nested_slot(a, b):
    return _h(b, _h(a, 1))


def _dyn_slot(k):
    return _h(k, 2)


def _raw_slot(k):
    return _h(k, RAW_SLOT)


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

    seed_types = ['uint256', 'address', 'uint8', 'bool', 'string', 'bytes', 'uint64', 'uint256']
    U = 'uint256'
    DIRTY_MAX = (1 << 256) - 1
    DIRTY_HIGH = (0xdead << 240) | 7
    DIRTY_EMPTY_STR = 0xdead << 240

    # 1. Seed neighbor sentinel entry (key 99) and real scalar neighbors (slots 11 & 12).
    add('seedEntry', seed_types, [99, ADDR_C, 0x77, True, STR_70, b'\xde\xad' * 20, 9999, 0x12345])

    # 2. Short (5B) and long (70B, 100B) entries + empty/31B/32B boundaries.
    add('seedEntry', seed_types, [1, ADDR_A, 0x11, True, STR_70, b'\xaa' * 70, 101, 0x12345])
    add('seedEntry', seed_types, [2, ADDR_B, 0x22, False, STR_SHORT, b'\xbb' * 5, 202, 0x12345])
    add('seedEntry', seed_types, [3, ADDR_C, 0x33, True, STR_100, b'\xcc' * 100, 303, 0x12345])
    add('seedEntry', seed_types, [4, ADDR_A, 0x44, False, STR_40, b'\xdd' * 40, 404, 0x12345])
    add('seedEntry', seed_types, [5, ADDR_B, 0x55, True, STR_EMPTY, b'', 505, 0x12345])

    # 3. Runtime self-copy on 70-byte long string AND short string AND via storage alias.
    add('copyEntry', [U, U], [1, 1])
    add('copyEntryViaAlias', [U, U], [1, 1])
    add('copyEntry', [U, U], [2, 2])
    add('inspectEntry', [U], [1])

    # 4. Long (100B, 4 words) -> shorter long (40B, 2 words): tail words 2..3 zeroed.
    add('copyEntry', [U, U], [4, 3])
    add('inspectEntry', [U], [3])
    add('inspectEntryTails', [U], [3])

    # 5. Long (70B, 3 words) -> short (5B): tail words 0..2 zeroed.
    add('copyEntry', [U, U], [2, 1])
    add('inspectEntry', [U], [1])
    add('inspectEntryTails', [U], [1])

    # 6. Short -> long and empty -> non-empty, plus moveEntry (distinct & self-move).
    add('copyEntry', [U, U], [4, 2])
    add('copyEntry', [U, U], [3, 5])
    add('moveEntry', [U, U], [5, 6])
    add('moveEntry', [U, U], [6, 6])
    add('inspectEntryTails', [U], [6])

    # 7. Dirty storage padding on ordinary 1-key & 2-key nested structs (copy + delete + full words).
    add('seedWord', [U, U], [_nested_slot(1, 1), DIRTY_MAX])
    add('seedStringAt', [U, 'string'], [_nested_slot(1, 1) + 1, STR_100])
    add('seedWord', [U, U], [_nested_slot(1, 1) + 3, DIRTY_MAX])
    add('seedWord', [U, U], [_nested_slot(2, 3), DIRTY_HIGH])
    add('seedWord', [U, U], [_nested_slot(2, 3) + 3, DIRTY_HIGH])
    add('copyNested', [U, U, U, U], [1, 1, 2, 3])
    add('readWord', [U], [_nested_slot(2, 3)])
    add('readWord', [U], [_nested_slot(2, 3) + 3])
    add('deleteNested', [U, U], [1, 1])
    add('readWord', [U], [_nested_slot(1, 1)])
    add('readWord', [U], [_nested_slot(1, 1) + 3])

    # 8. Dirty zero-length string header on ordinary struct delete (via-IR vs legacy parity).
    add('seedWord', [U, U], [_entry_slot(14) + 1, DIRTY_EMPTY_STR])
    add('deleteEntry', [U], [14])
    add('readWord', [U], [_entry_slot(14) + 1])

    # 9. Top-level struct copy, self-copy, dirty-padding delete, and real neighbor preservation.
    add('seedTopFromEntry', [U], [3])
    add('selfCopyTop', [], [])
    add('copyTop', [], [])
    add('seedWord', [U, U], [3, DIRTY_MAX])
    add('seedWord', [U, U], [6, DIRTY_MAX])
    add('deleteTop', [], [])
    add('readWord', [U], [3])
    add('readWord', [U], [6])
    add('readWord', [U], [11])  # smallNeighbor untouched
    add('readWord', [U], [12])  # neighborSentinel untouched
    add('copyTopBToEntry', [U], [12])

    # 10. Dynamic-only struct + eval-order (RHS/LHS post-increment) + corrupt headers (0x22 & 0x41).
    add('seedStringAt', [U, 'string'], [_dyn_slot(1), STR_100])
    add('seedBytesAt', [U, 'bytes'], [_dyn_slot(1) + 1, b'\xef' * 70])
    add('seedStringAt', [U, 'string'], [_dyn_slot(2), STR_SHORT])
    add('copyDynamicOnly', [U, U], [2, 1])
    add('copyDynamicOnly', [U, U], [1, 1])
    add('deleteDynamicOnly', [U], [1])
    add('setCursor', [U], [10])
    add('seedStringAt', [U, 'string'], [_dyn_slot(10), STR_70])
    add('copyLhsPostInc', [], [])

    # 11. ERC-7201 raw-slot struct: cross-layout copy, self-copy, dirty-padding delete, full words.
    add('seedRaw', seed_types, [1, ADDR_A, 0x12, True, STR_70, b'\xfe' * 70, 111, 0x9999])
    add('seedRaw', seed_types, [2, ADDR_B, 0x34, False, STR_SHORT, b'\x01\x02', 222, 0x9999])
    add('copyRaw', [U, U], [1, 1])
    add('copyRaw', [U, U], [2, 1])
    add('nestedToRaw', [U, U, U], [2, 3, 7])
    add('rawToNested', [U, U, U], [7, 5, 5])
    add('seedWord', [U, U], [_raw_slot(8), DIRTY_HIGH])
    add('seedStringAt', [U, 'string'], [_raw_slot(8) + 1, STR_70])
    add('seedWord', [U, U], [_raw_slot(8) + 3, (1 << 255) | 9])
    add('deleteRaw', [U], [8])
    add('readWord', [U], [_raw_slot(8)])
    add('readWord', [U], [_raw_slot(8) + 3])
    add('inspectRaw', [U], [1])

    # 12. Corrupt storage headers: Panic(0x22) on delete & Panic(0x41) on huge length copy.
    add('corruptAndDelete', [U], [13])
    add('seedWord', [U, U], [_dyn_slot(22), ((1 << 64) * 2) + 1])
    add('copyDynamicOnly', [U, U], [22, 23])

    # 13. Untouched neighbor entry 99 must remain intact.
    add('inspectEntry', [U], [99])

    while len(calls) < count:
        choice = rng.randrange(0, 7)
        if choice == 0:
            k = rng.randrange(1, 7)
            add('seedEntry', seed_types, [
                k,
                rng.choice([ADDR_A, ADDR_B, ADDR_C]),
                rng.randrange(0, 256),
                bool(rng.randrange(0, 2)),
                rng.choice(STR_POOL),
                rng.choice(BYTES_POOL),
                rng.randrange(0, 10000),
                0x12345,
            ])
        elif choice == 1:
            add('copyEntry', [U, U], [rng.randrange(1, 7), rng.randrange(1, 7)])
        elif choice == 2:
            add('copyEntryViaAlias', [U, U], [rng.randrange(1, 7), rng.randrange(1, 7)])
        elif choice == 3:
            add('moveEntry', [U, U], [rng.randrange(1, 7), rng.randrange(1, 7)])
        elif choice == 4:
            add('deleteEntry', [U], [rng.randrange(1, 7)])
        elif choice == 5:
            add('inspectEntry', [U], [rng.randrange(1, 7)])
        else:
            add('inspectEntry', [U], [99])
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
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
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "cancun", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 200, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'cancun', 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 200}, 'metadata': {'bytecodeHash': 'none'}}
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
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=80)
    parser.add_argument('--seed', type=int, default=3028)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every copy/delete boundary')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='struct-string-copy-delete-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'struct-string-copy-delete negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'struct-string-copy-delete ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'struct-string-copy-delete ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
