"""`string`/`bytes` members of storage structs written per member and from struct literals, and read
back (#3102), through source EVM, Denote, and compiled model across solc 0.8.28 & 0.8.34 and via-IR &
legacy.

The fixture (`StructStringMemberWriteSequence.sol`) exercises:
- per-member writes from calldata, memory, short/long string literals, a storage member of another
  (or the same) entry and a top-level struct member, plus per-member `delete`;
- struct-literal assignment with named (reordered) and positional arguments, `string`/`bytes`
  arguments from calldata, memory, `bytes(...)` conversions and storage members of the target itself
  (`selfLiteral`, `crossLiteral`: the literal is built in memory before the copy);
- short (0, 1, 5, 31 bytes) <-> long (32, 33, 40, 64, 70, 100 bytes) <-> empty transitions with raw
  `sload` checks on the header slot and `keccak256(header) + 0..3` data words (stale-tail clearing);
- dirty zero-length headers and dirty short-string tail bytes before member writes, member self-copy
  (`setFromStorage(k, k)`, a no-op on solc) and literal self-copy (rebuilt from memory);
- evaluation order: named arguments in declaration order on legacy and in source order on via-IR
  (`panicOrder`: `Panic(0x11)` vs `Panic(0x12)`), positional stateful arguments in declaration order;
- 2-key mapping and top-level structs, interaction with whole-struct copy and `delete` (#3028), and
  ABI-encoded `string`/`bytes` reads, `bytes(...).length`, and `string memory` locals.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/StructStringMemberWriteSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructStringMemberWriteSequenceModel.lean')
CONTRACT = 'StructStringMemberWriteFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteSequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
# The model drops the member write's value: the header and data words must make the routes diverge.
NEGATIVE_SWAP = (
    '    function setMember(uint256 id, string calldata value) external {\n'
    '        entries[id].account = msg.sender;\n'
    '        entries[id].text = value;\n'
    '    }',
    '    function setMember(uint256 id, string calldata value) external {\n'
    '        entries[id].account = msg.sender;\n'
    '        entries[id].text = "x";\n'
    '    }',
)

ADDR_A = '0x' + '00' * 19 + '11'

STR_POOL = ['', 'x', 'hello', 'a' * 31, 'b' * 32, 'c' * 33, 'd' * 40, 'e' * 64, 'f' * 70, 'g' * 100]
BYTES_POOL = [b'', b'\x01', b'\x01\x02\x03\x04\x05', bytes(range(31)), bytes(range(32)),
              bytes(range(33)), bytes([0xab] * 64), bytes([0xcd] * 70), bytes([0xef] * 100)]

MINIMUM_TRANSACTIONS = 204

ENTRIES_SLOT = 0
NESTED_SLOT = 1
TOP_SLOT = 2


def _h(*words):
    return int.from_bytes(keccak(b''.join(w.to_bytes(32, 'big') for w in words)), 'big')


def _entry(k):
    return _h(k, ENTRIES_SLOT)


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

    def words(slot, tails=4):
        # Header slot, then the first `tails` long-form data words.
        add('readWord', [U], [slot])
        for i in range(tails):
            add('readWord', [U], [_h(slot) + i])

    def text_member(k):
        return _entry(k) + 2

    def data_member(k):
        return _entry(k) + 3

    # 1. Member writes: calldata long, long -> short, short -> long, long -> shorter long, -> empty.
    add('setMember', [U, 'string'], [1, 'f' * 70])
    words(text_member(1))
    add('text', [U], [1])
    add('textLength', [U], [1])
    add('memoryText', [U], [1])
    add('setMember', [U, 'string'], [1, 'hi'])
    words(text_member(1))
    add('setMemberMemory', [U, 'string'], [1, 'g' * 100])
    words(text_member(1))
    add('setMemberMemory', [U, 'string'], [1, 'd' * 40])
    words(text_member(1))
    add('setMember', [U, 'string'], [1, 'a' * 31])
    add('setEmpty', [U], [1])
    words(text_member(1))
    add('text', [U], [1])
    add('setShortLiteral', [U], [1])
    add('setLongLiteral', [U], [1])
    words(data_member(1))
    add('data', [U], [1])
    add('setData', [U, 'bytes'], [1, bytes(range(33))])
    words(data_member(1))
    add('setData', [U, 'bytes'], [1, b''])
    words(data_member(1))

    # 2. Dirty zero-length header and dirty short-string tail bytes before member writes.
    add('seedWord', [U, U], [text_member(2), 0xdead << 240])
    add('setEmpty', [U], [2])
    add('readWord', [U], [text_member(2)])
    add('seedWord', [U, U], [text_member(2), (int.from_bytes(b'abc', 'big') << 232) | (0xbeef << 16) | 6])
    add('text', [U], [2])
    add('setFromStorage', [U, U], [2, 2])
    add('readWord', [U], [text_member(2)])
    add('selfLiteral', [U], [2])
    add('readWord', [U], [text_member(2)])
    add('seedWord', [U, U], [_entry(2), (0xdead << 240) | 0x1234])
    add('setMember', [U, 'string'], [2, 'ok'])
    add('readWord', [U], [_entry(2)])

    # 3. Struct literals: named (reordered) and positional, short/long/empty, long tails cleared.
    add('setLiteral', [U, 'string', 'bytes'], [3, 'g' * 100, bytes([0xef] * 100)])
    words(text_member(3))
    words(data_member(3))
    add('inspect', [U], [3])
    add('setLiteral', [U, 'string', 'bytes'], [3, 'd' * 40, b'\x01'])
    words(text_member(3))
    words(data_member(3))
    add('setPositional', [U, 'string'], [3, ''])
    words(text_member(3))
    words(data_member(3))
    add('inspect', [U], [3])
    add('setPositional', [U, 'string'], [4, 'e' * 64])
    add('setPositionalMemory', [U, 'string'], [4, 'c' * 33])
    words(text_member(4))
    words(data_member(4))
    add('data', [U], [4])

    # 4. Storage sources: member self-copy, cross copy, top-level source, literal self/cross copy.
    add('setMember', [U, 'string'], [5, 'f' * 70])
    add('setFromStorage', [U, U], [5, 5])
    words(text_member(5))
    add('setFromStorage', [U, U], [4, 5])
    words(text_member(4))
    add('setFromStorage', [U, U], [5, 1])
    words(text_member(5))
    add('setLiteral', [U, 'string', 'bytes'], [6, 'g' * 100, bytes([0xcd] * 70)])
    add('selfLiteral', [U], [6])
    words(text_member(6))
    add('crossLiteral', [U, U], [6, 3])
    words(data_member(6))
    add('text', [U], [6])
    add('setTop', ['string', 'bytes'], ['b' * 32, bytes([0xab] * 64)])
    add('setFromTop', [U], [7])
    words(data_member(7))
    add('setTopMember', ['string'], ['x'])
    add('topText', [], [])
    words(TOP_SLOT + 1)

    # 5. Member delete and #3028 whole-struct copy / delete beside member writes.
    add('deleteText', [U], [6])
    words(text_member(6))
    add('copyEntry', [U, U], [3, 8])
    add('text', [U], [8])
    add('setMember', [U, 'string'], [8, 'e' * 64])
    add('copyEntry', [U, U], [8, 3])
    words(text_member(3))
    add('deleteEntry', [U], [8])
    words(text_member(8))
    add('readWord', [U], [6])

    # 6. Evaluation order: legacy named arguments in declaration order, via-IR in source order.
    add('panicOrder', [U, U], [0, 0])
    add('panicOrder', [U, U], [5, 0])
    add('panicOrder', [U, U], [0, 5])
    add('panicOrder', [U, U], [5, 5])
    add('inspect', [U], [1])
    add('statefulPositional', ['string'], ['c' * 33])
    add('statefulPositional', ['string'], ['z'])
    add('inspect', [U], [7])
    add('text', [U], [7])
    add('inspect', [U], [1])
    add('readWord', [U], [7])

    # 7. 2-key mapping struct.
    add('setNested', [U, 'string'], [1, 'f' * 70])
    add('nestedText', [U], [1])
    add('setNested', [U, 'string'], [1, 'q'])
    add('nestedText', [U], [1])
    words(_h(int(SENDER, 16), _h(1, NESTED_SLOT)) + 2)

    while len(calls) < count:
        choice = rng.randrange(0, 9)
        k = rng.randrange(1, 7)
        if choice == 0:
            add('setMember', [U, 'string'], [k, rng.choice(STR_POOL)])
        elif choice == 1:
            add('setLiteral', [U, 'string', 'bytes'], [k, rng.choice(STR_POOL), rng.choice(BYTES_POOL)])
        elif choice == 2:
            add('setPositional', [U, 'string'], [k, rng.choice(STR_POOL)])
        elif choice == 3:
            add('setFromStorage', [U, U], [k, rng.randrange(1, 7)])
        elif choice == 4:
            add('copyEntry', [U, U], [k, rng.randrange(1, 7)])
        elif choice == 5:
            add('deleteText', [U], [k])
        elif choice == 6:
            add('crossLiteral', [U, U], [k, rng.randrange(1, 7)])
        elif choice == 7:
            add('text', [U], [k])
        else:
            words(text_member(k))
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
    parser.add_argument('--seed', type=int, default=3102)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every member write and literal boundary')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='struct-string-member-write-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'struct-string-member-write negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'struct-string-member-write ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'struct-string-member-write ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
