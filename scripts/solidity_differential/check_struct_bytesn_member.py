"""`bytesN` (N < 32) members of storage structs (#3105) through source EVM, Denote, and compiled
model across solc 0.8.28 & 0.8.34 and via-IR & legacy, with every touched slot's raw word compared.

The fixture (`StructBytesNMemberSequence.sol`) exercises:
- the ERC-7201 `Layout` of #3105 (`address`, two `bytes16` halves, `bool`) through an inline
  assembly `.slot :=` pointer: `bytes16(bytes32)` writes, `bytes32(bytes16)` reads, member
  `delete`, `|=` and `==`;
- a raw-slot struct with `bytes4` / `bytes1` / `bytes16` / `bytes31` members beside `bool` and
  `uint64` neighbours, with `^=`, `<<=`, `&=`, member `delete` and ABI-encoded `bytesN` returns;
- the same struct as a top-level, mapping and 2-key mapping storage variable: member writes and
  reads, member `delete` and whole-struct `delete`;
- dirty neighbour bits (all-ones words seeded before each write family) and raw `sload` checks of
  every lane, including a `bytes31` member alone in its slot and a `bytes16` sharing a slot with a
  `uint64` and a `bytes1`;
- whole-struct `delete` of top-level, mapping and 2-key mapping structs over all-ones words, for
  the `bytesN` struct and for a plain packed `uint64`/`bool` struct: via-IR zeroes every struct
  word, padding included, legacy clears member lanes only (`delete-words-output.txt` probe).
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

FIXTURE = Path('Contracts/SolidityImportSmoke/StructBytesNMemberSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructBytesNMemberSequenceModel.lean')
CONTRACT = 'StructBytesNMemberFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StructBytesNMemberSequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
# The model stores the high half in both lanes: the packed slot word must make the routes diverge.
NEGATIVE_SWAP = (
    '        l.keyLo = bytes16(lo);\n',
    '        l.keyLo = bytes16(hi);\n',
)

MINIMUM_TRANSACTIONS = 160

TOP_SLOT = 0
ENTRIES_SLOT = 3
NESTED_SLOT = 4
PLAIN_TOP_SLOT = 5
PLAIN_SLOT = 6
LAYOUT_SLOT = 0x6c2ab3d9d1c6f1a8e3a0d6e4a2f1c0b9a8e7d6c5b4a3f2e1d0c9b8a7f6e5d400
PACKED_SLOT = 0x1f << 248
ONES = 2 ** 256 - 1
WORDS = [
    int.from_bytes(bytes(range(0xa0, 0xc0)), 'big'),
    int.from_bytes(bytes(range(0x10, 0x30)), 'big'),
    ONES,
    0,
    1,
    1 << 255,
    0x80 << 248,
    int.from_bytes(b'\x00' * 15 + b'\xff' + b'\x00' * 15 + b'\x01', 'big'),
]


def _h(*words):
    return int.from_bytes(keccak(b''.join(w.to_bytes(32, 'big') for w in words)), 'big')


def _entry(k):
    return _h(k, ENTRIES_SLOT)


def _nested(k):
    return _h(k, _h(int(SENDER, 16), NESTED_SLOT))


def _plain(k):
    return _h(k, PLAIN_SLOT)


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
    B32 = 'bytes32'

    def b(word, n):
        return (word >> (256 - 8 * n)).to_bytes(n, 'big')

    def words(base, count=3):
        for i in range(count):
            add('readWord', [U], [base + i])

    def dirty(base, count=3):
        for i in range(count):
            add('seedWord', [U, U], [base + i, ONES])

    X, Y = WORDS[0], WORDS[1]

    # 1. The #3105 layout: fresh, then over all-ones words (neighbours kept), then delete / |= / ==.
    add('setKey', [B32, B32], [X.to_bytes(32, 'big'), Y.to_bytes(32, 'big')])
    words(LAYOUT_SLOT)
    add('key', [], [])
    dirty(LAYOUT_SLOT)
    add('setKey', [B32, B32], [Y.to_bytes(32, 'big'), X.to_bytes(32, 'big')])
    words(LAYOUT_SLOT)
    add('key', [], [])
    add('setOwnerFlag', ['address', 'bool'], ['0x' + '00' * 19 + '11', False])
    words(LAYOUT_SLOT)
    add('deleteKeyHi', [], [])
    words(LAYOUT_SLOT)
    add('orKeyLo', [B32], [WORDS[7].to_bytes(32, 'big')])
    add('key', [], [])
    add('keyHiEquals', ['bytes16'], [b(0, 16)])
    add('keyHiEquals', ['bytes16'], [b(X, 16)])
    add('requireKeyHi', ['bytes16'], [b(0, 16)])
    add('requireKeyHi', ['bytes16'], [b(X, 16)])

    # 2. Raw-slot struct with bytes1/bytes4/bytes16/bytes31 beside bool and uint64.
    add('setRaw', [B32, 'uint64'], [X.to_bytes(32, 'big'), 0x1122334455667788])
    words(PACKED_SLOT)
    add('raw', [], [])
    dirty(PACKED_SLOT)
    add('setRaw', [B32, 'uint64'], [Y.to_bytes(32, 'big'), 7])
    words(PACKED_SLOT)
    add('raw', [], [])
    add('xorRawTag', ['bytes4'], [b(ONES, 4)])
    add('shiftRawHalf', ['uint8'], [12])
    add('andRawMarker', ['bytes1'], [b(0x0f << 248, 1)])
    words(PACKED_SLOT)
    add('raw', [], [])
    add('setRawWide', ['bytes31'], [b(WORDS[6], 31)])
    add('deleteRawWide', [], [])
    words(PACKED_SLOT)
    add('shiftRawHalf', ['uint8'], [200])
    add('raw', [], [])

    # 3. Top-level struct: fresh, dirty, member delete, whole delete.
    add('setTop', [B32, 'address'], [X.to_bytes(32, 'big'), '0x' + '00' * 19 + '22'])
    words(TOP_SLOT)
    add('topView', [], [])
    dirty(TOP_SLOT)
    add('setTopHalf', ['bytes16'], [b(Y, 16)])
    add('setTop', [B32, 'address'], [Y.to_bytes(32, 'big'), '0x' + '00' * 19 + '33'])
    words(TOP_SLOT)
    add('topView', [], [])
    add('deleteTopHalf', [], [])
    words(TOP_SLOT)
    add('deleteTop', [], [])
    words(TOP_SLOT)
    add('topView', [], [])

    # 4. Mapping and 2-key mapping structs.
    add('setEntry', [U, B32, 'uint64'], [1, X.to_bytes(32, 'big'), 9])
    add('setEntryTag', [U, 'bytes4'], [1, b(Y, 4)])
    words(_entry(1))
    add('entryView', [U], [1])
    add('entryHalfEquals', [U, 'bytes16'], [1, b(X, 16)])
    dirty(_entry(2))
    add('setEntry', [U, B32, 'uint64'], [2, Y.to_bytes(32, 'big'), 0])
    words(_entry(2))
    add('deleteEntryWide', [U], [2])
    words(_entry(2))
    add('entryView', [U], [2])
    add('deleteEntry', [U], [2])
    words(_entry(2))
    add('setNested', [U, 'bytes16', 'bytes4'], [5, b(X, 16), b(Y, 4)])
    words(_nested(5), 2)
    add('nestedView', [U], [5])
    dirty(_nested(5))
    add('deleteNested', [U], [5])
    words(_nested(5))

    # 5. Plain packed uint64/bool struct: whole-struct delete over all-ones (padding) words.
    add('setPlain', ['uint64', 'bool'], [7, True])
    add('setPlainEntry', [U, 'uint64', 'bool'], [1, 2 ** 64 - 1, True])
    words(PLAIN_TOP_SLOT, 1)
    words(_plain(1), 1)
    add('plainView', [U], [1])
    dirty(PLAIN_TOP_SLOT, 1)
    add('deletePlain', [], [])
    words(PLAIN_TOP_SLOT, 1)
    dirty(_plain(1), 1)
    add('deletePlainEntry', [U], [1])
    words(_plain(1), 1)
    add('seedWord', [U, U], [_plain(2), ONES])
    add('setPlainEntry', [U, 'uint64', 'bool'], [2, 5, False])
    words(_plain(2), 1)
    add('plainView', [U], [2])

    while len(calls) < count:
        choice = rng.randrange(0, 14)
        w = rng.choice(WORDS).to_bytes(32, 'big')
        k = rng.randrange(1, 4)
        if choice == 0:
            add('setKey', [B32, B32], [w, rng.choice(WORDS).to_bytes(32, 'big')])
        elif choice == 1:
            add('setRaw', [B32, 'uint64'], [w, rng.randrange(0, 2 ** 64)])
        elif choice == 2:
            add('xorRawTag', ['bytes4'], [w[:4]])
        elif choice == 3:
            add('shiftRawHalf', ['uint8'], [rng.randrange(0, 256)])
        elif choice == 4:
            add('setTop', [B32, 'address'], [w, '0x' + rng.randbytes(20).hex()])
        elif choice == 5:
            add('setEntry', [U, B32, 'uint64'], [k, w, rng.randrange(0, 2 ** 64)])
        elif choice == 6:
            add('deleteEntryWide', [U], [k])
        elif choice == 7:
            add('orKeyLo', [B32], [w])
        elif choice == 8:
            add('seedWord', [U, U], [rng.choice([LAYOUT_SLOT + 1, PACKED_SLOT + 1, TOP_SLOT + 1,
                                                 _entry(k) + 1, _plain(k)]), rng.choice(WORDS)])
        elif choice == 9:
            add('key', [], [])
            add('raw', [], [])
        elif choice == 10:
            add('entryView', [U], [k])
            add('requireKeyHi', ['bytes16'], [w[:16]])
        elif choice == 11:
            add('seedWord', [U, U], [_entry(k) + rng.randrange(0, 3), rng.choice(WORDS)])
            add('deleteEntry', [U], [k])
            words(_entry(k))
        elif choice == 12:
            add('seedWord', [U, U], [_plain(k), rng.choice(WORDS)])
            add('deletePlainEntry', [U], [k])
            add('readWord', [U], [_plain(k)])
        else:
            words(rng.choice([LAYOUT_SLOT, PACKED_SLOT, TOP_SLOT, _entry(k), _plain(k)]))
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
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=220)
    parser.add_argument('--seed', type=int, default=3105)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every bytesN lane '
                     'and neighbour boundary')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='struct-bytesn-member-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'struct-bytesn-member negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'struct-bytesn-member ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'struct-bytesn-member ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
