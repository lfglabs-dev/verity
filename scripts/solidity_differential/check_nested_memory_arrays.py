"""`T[][] memory` internal helper returns and root parameters/returns (#2622 Slice B)
through source EVM, Denote, and compiled model across solc 0.8.28 & 0.8.34 and
via-IR & legacy.

The fixture (`NestedMemoryArraySequence.sol`) exercises:
- exact #2622 `PolyAdd.addVec(uint256[][], uint256[][]) returns (uint256[][])`;
- jagged rows, empty outer `[]`, `[[]]`, aliased memory rows on return, uninitialized default `0x60`;
- internal helpers returning `T[][] memory` (named, unnamed, conditional early returns,
  multi-return tuples, and by-reference mutation visibility);
- narrow scalar elements (`uint8[][]`, `bool[][]`, `int16[][]`, `bytes4[][]`);
- raw malformed-calldata transactions: truncated outer offset/length, oversized outer/inner
  lengths (`Panic(0x41)` vs empty revert order), out-of-bounds row offsets, relative offset `0`
  inside the offset table, truncated inner payload, aliased calldata row offsets materialized
  into distinct memory arrays, dirty narrow-element high/low bits, and `Panic(0x32)` OOB reads.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/NestedMemoryArraySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/NestedMemoryArraySequenceModel.lean')
CONTRACT = 'NestedMemoryArrayFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "NestedMemoryArraySequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
NEGATIVE_SWAP = (
    '    function _addPoly(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory c) {\n'
    '        c = new uint256[](a.length);\n'
    '        for (uint256 i = 0; i < a.length; i++) {\n'
    '            c[i] = addmod(a[i], b[i], Q);',
    '    function _addPoly(uint256[] memory a, uint256[] memory b) internal pure returns (uint256[] memory c) {\n'
    '        c = new uint256[](a.length);\n'
    '        for (uint256 i = 0; i < a.length; i++) {\n'
    '            c[i] = addmod(a[i], b[i], Q) + 1;',
)

MINIMUM_TRANSACTIONS = 64


def _w(n):
    return (n % (1 << 256)).to_bytes(32, 'big')


def _sel(sig):
    return keccak(text=sig)[:4]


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

    def add_raw(function, signature, payload):
        index = len(calls)
        padded = payload + b'\x00' * ((32 - len(payload) % 32) % 32)
        words = [int.from_bytes(padded[i:i + 32], 'big') for i in range(0, len(padded), 32)]
        calls.append({
            'id': str(index),
            'function': function,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': '0x' + _sel(signature).hex() + payload.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': 2 + index,
        })

    # 1. Exact PolyAdd.addVec cases (empty, jagged, modular wrap, mismatched row lengths -> Panic 0x32).
    add('addVec', ['uint256[][]', 'uint256[][]'], [[], []])
    add('addVec', ['uint256[][]', 'uint256[][]'], [[[]], [[]]])
    add('addVec', ['uint256[][]', 'uint256[][]'], [[[1, 8380416], [], [42]], [[2, 5], [], [8380417]]])
    add('addVec', ['uint256[][]', 'uint256[][]'], [[[1, 2]], [[3]]])  # Panic(0x32) on b[0][1]
    add('addVec', ['uint256[][]', 'uint256[][]'], [[[1], [2]], [[3]]])  # Panic(0x32) on b[1]

    # 2. Echo, jagged, empty, aliased memory rows, default named return.
    add('echoU256', ['uint256[][]'], [[]])
    add('echoU256', ['uint256[][]'], [[[]]])
    add('echoU256', ['uint256[][]'], [[[1, 2, 3], [], [4], [5, 6]]])
    add('aliasedRowsReturn', ['uint256', 'uint256'], [10, 20])
    add('defaultNamedReturn', [], [])

    # 3. Internal helpers returning T[][] memory: named, unnamed, conditional, aliasing, multi-return.
    for n in (0, 1, 3):
        add('helperNamedReturn', ['uint256'], [n])
    add('helperUnnamedBranch', ['uint256[][]', 'uint256[][]', 'bool'], [[[1, 2]], [[3, 4, 5]], True])
    add('helperUnnamedBranch', ['uint256[][]', 'uint256[][]', 'bool'], [[[1, 2]], [[3, 4, 5]], False])
    add('helperAliasCheck', ['uint256[][]'], [[[5, 6], [7]]])
    add('helperAliasCheck', ['uint256[][]'], [[]])
    add('helperMultiReturn', ['uint256', 'uint256'], [0, 10])
    add('helperMultiReturn', ['uint256', 'uint256'], [3, 5])

    # 4. Narrow scalar element types: valid values.
    add('echoU8', ['uint8[][]'], [[[0, 255], [], [42]]])
    add('echoBool', ['bool[][]'], [[[False, True], [True]]])
    add('echoInt16', ['int16[][]'], [[[-32768, -1, 0, 32767], []]])
    add('echoBytes4', ['bytes4[][]'], [[[b'\x12\x34\x56\x78', b'\x00\x00\x00\x00'], [b'\xff\x00\xaa\x55']]])

    # 5. Out-of-bounds Panic(0x32) on outer and inner indices.
    add('oobRead', ['uint256[][]', 'uint256', 'uint256'], [[[10, 20], [30]], 0, 1])
    add('oobRead', ['uint256[][]', 'uint256', 'uint256'], [[[10, 20], [30]], 2, 0])
    add('oobRead', ['uint256[][]', 'uint256', 'uint256'], [[[10, 20], [30]], 1, 1])

    # 6. Raw malformed calldata (word-aligned for Denote): truncated offsets/lengths, oversized lengths
    #    (Panic(0x41) vs empty revert), bad row offsets, aliased calldata row offsets, dirty narrow-element bits.
    add_raw('echoU256', 'echoU256(uint256[][])', b'')                            # truncated outer offset (0 bytes)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(1 << 64) + _w(0))            # outer offset >= 2^64
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x40))                       # outer offset OOB
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20))                       # truncated outer length word
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1 << 64))         # Panic(0x41)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w((1 << 64) - 1))   # Panic(0x41)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1 << 60))         # Panic(0x41)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(100))             # empty revert
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x100))   # row offset OOB
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(1 << 64)) # row offset >= 2^64
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0))       # row offset 0 inside head (OK -> [[]])
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x20))    # truncated row length word
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x20) + _w(1 << 64))   # inner Panic(0x41)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x20) + _w((1 << 64) - 1))  # inner Panic(0x41)
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x20) + _w(100))       # inner empty revert
    add_raw('echoU256', 'echoU256(uint256[][])', _w(0x20) + _w(1) + _w(0x20) + _w(2) + _w(7)) # trunc inner payload
    # Aliased inner row offsets in calldata -> materialized distinct inner memory arrays!
    add_raw('mutateFirst', 'mutateFirst(uint256[][])',
            _w(0x20) + _w(2) + _w(0x40) + _w(0x40) + _w(2) + _w(10) + _w(20))
    # Dirty narrow-element words -> empty revert.
    add_raw('echoU8', 'echoU8(uint8[][])', _w(0x20) + _w(1) + _w(0x20) + _w(1) + _w(0x100))
    add_raw('echoBool', 'echoBool(bool[][])', _w(0x20) + _w(1) + _w(0x20) + _w(1) + _w(2))
    add_raw('echoInt16', 'echoInt16(int16[][])', _w(0x20) + _w(1) + _w(0x20) + _w(1) + _w(0x8000))
    add_raw('echoInt16', 'echoInt16(int16[][])', _w(0x20) + _w(1) + _w(0x20) + _w(1) + _w(0xffff))
    add_raw('echoBytes4', 'echoBytes4(bytes4[][])',
            _w(0x20) + _w(1) + _w(0x20) + _w(1) + _w((0x12345678 << 224) | 1))

    # 7. Randomized valid cases to reach `count`.
    while len(calls) < max(count, MINIMUM_TRANSACTIONS):
        choice = rng.randrange(0, 7)
        if choice == 0:
            rows = rng.randrange(0, 4)
            a = [[rng.randrange(0, 10_000_000) for _ in range(rng.randrange(0, 4))] for _ in range(rows)]
            b = [[rng.randrange(0, 10_000_000) for _ in range(len(r))] for r in a]
            add('addVec', ['uint256[][]', 'uint256[][]'], [a, b])
        elif choice == 1:
            rows = rng.randrange(0, 4)
            a = [[rng.randrange(0, 256) for _ in range(rng.randrange(0, 4))] for _ in range(rows)]
            add('echoU8', ['uint8[][]'], [a])
        elif choice == 2:
            rows = rng.randrange(0, 4)
            a = [[rng.randrange(-32768, 32768) for _ in range(rng.randrange(0, 4))] for _ in range(rows)]
            add('echoInt16', ['int16[][]'], [a])
        elif choice == 3:
            add('helperNamedReturn', ['uint256'], [rng.randrange(0, 5)])
        elif choice == 4:
            add('helperMultiReturn', ['uint256', 'uint256'], [rng.randrange(0, 4), rng.randrange(0, 100)])
        elif choice == 5:
            rows = rng.randrange(1, 4)
            a = [[rng.randrange(0, 1000) for _ in range(rng.randrange(0, 3))] for _ in range(rows)]
            add('helperAliasCheck', ['uint256[][]'], [a])
        else:
            add('aliasedRowsReturn', ['uint256', 'uint256'], [rng.randrange(0, 1000), rng.randrange(0, 1000)])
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
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2622)
    parser.add_argument('--shrink-attempts', type=int, default=60)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--no-optimizer', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every shape and malformed calldata case')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='nested-memory-arrays-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control, not args.no_optimizer)
    pipeline = ('legacy' if args.legacy else 'via-IR') + (' no-optimizer' if args.no_optimizer else '')
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'nested-memory-arrays negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'nested-memory-arrays ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'nested-memory-arrays ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
