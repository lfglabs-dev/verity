"""Storage struct member writes through computed 1-key and 2-key mapping indices (#2839)
through source EVM, Denote, and compiled model across solc 0.8.28 & 0.8.34 and via-IR & legacy.

The fixture (`ComputedKeyMemberWriteSequence.sol`) exercises:
- Compound `Comp._writeCheckpoint` shape (`checkpoints[delegatee][nCheckpoints - 1].votes = newVotes`,
  `n == 0` underflow `Panic(0x11)` leaving storage untouched vs `n > 0` overwrite vs append);
- 1-key and 2-key computed arithmetic (`+`, `-`, narrow `uint32`/`uint128`, `delete`,
  compound `+=`/`-=`, `++`, `unchecked`);
- Dual-revert ordering (`n == 0` `Panic(0x11)` vs RHS `100 / z` `Panic(0x12)`, and
  outer key `Panic(0x12)` vs inner key `Panic(0x11)`);
- Aave v3 `ScaledBalanceTokenBase.sol:83` (`userStates[onBehalfOf].additionalData = index.toUint128()`).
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

FIXTURE = Path('Contracts/SolidityImportSmoke/ComputedKeyMemberWriteSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ComputedKeyMemberWriteSequenceModel.lean')
CONTRACT = 'ComputedKeyMemberWriteFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteSequence.sol"'
PROFILE = ('using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.27': '0.8.27+commit.40a35a09', '0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
NEGATIVE_SWAP = (
    '    function overwriteVotes(address delegatee, uint32 nCheckpoints, uint96 newVotes) external {\n'
    '        checkpoints[delegatee][nCheckpoints - 1].votes = newVotes;\n',
    '    function overwriteVotes(address delegatee, uint32 nCheckpoints, uint96 newVotes) external {\n'
    '        checkpoints[delegatee][nCheckpoints].votes = newVotes;\n',
)

MINIMUM_TRANSACTIONS = 120
CHECKPOINTS_SLOT = 0
BOXES_SLOT = 2
USER_STATES_SLOT = 3
DELEGATES = [
    '0x0000000000000000000000000000000000000001',
    '0x0000000000000000000000000000000000000002',
    '0x0000000000000000000000000000000000000064',
]


def _h(*words):
    return int.from_bytes(keccak(b''.join(w.to_bytes(32, 'big') for w in words)), 'big')


def _cp_slot(delegatee, idx):
    return _h(idx, _h(int(delegatee, 16), CHECKPOINTS_SLOT))


def _box_slot(k):
    return _h(k, BOXES_SLOT)


def _user_slot(user):
    return _h(int(user, 16), USER_STATES_SLOT)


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

    d0, d1, d100 = DELEGATES
    # 1. Compound _writeCheckpoint: append at n=0, overwrite same block at n=1, append new block.
    add('writeCheckpoint', ['address', 'uint32', 'uint32', 'uint96'], [d0, 0, 10, 500])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('writeCheckpoint', ['address', 'uint32', 'uint32', 'uint96'], [d0, 1, 10, 777])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('readWord', ['uint256'], [_cp_slot(d0, 0)])
    add('writeCheckpoint', ['address', 'uint32', 'uint32', 'uint96'], [d0, 1, 11, 900])
    add('readCheckpoint', ['address', 'uint32'], [d0, 1])

    # 2. n == 0 underflow Panic(0x11) must revert BEFORE any write and leave storage unchanged.
    add('overwriteVotes', ['address', 'uint32', 'uint96'], [d0, 0, 1234])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('readCheckpoint', ['address', 'uint32'], [d0, (1 << 32) - 1])
    add('overwriteVotes', ['address', 'uint32', 'uint96'], [d0, 1, 888])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])

    # 3. Dual-revert ordering: RHS Panic(0x12) wins over key n == 0 Panic(0x11) on =, +=, -=.
    add('assignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 0])
    add('assignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 2])
    add('assignDualOrder', ['address', 'uint32', 'uint256'], [d0, 1, 2])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('addAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 0])
    add('addAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 4])
    add('addAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 1, 4])
    add('subAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 0])
    add('subAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 0, 5])
    add('subAssignDualOrder', ['address', 'uint32', 'uint256'], [d0, 1, 5])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])

    # 4. Outer key vs inner key panic order: outer 100/0 Panic(0x12) wins over inner 0-1 Panic(0x11).
    add('twoKeysDualOrder', ['uint256', 'uint32', 'uint96'], [0, 0, 55])
    add('twoKeysDualOrder', ['uint256', 'uint32', 'uint96'], [1, 0, 55])
    add('twoKeysDualOrder', ['uint256', 'uint32', 'uint96'], [1, 1, 55])
    add('readCheckpoint', ['address', 'uint32'], [d100, 0])

    # 5. delete, ++, and unchecked wrap on 2-key computed index.
    add('deleteVotes', ['address', 'uint32'], [d0, 0])
    add('deleteVotes', ['address', 'uint32'], [d0, 1])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('postIncVotes', ['address', 'uint32'], [d0, 0])
    add('postIncVotes', ['address', 'uint32'], [d0, 1])
    add('readCheckpoint', ['address', 'uint32'], [d0, 0])
    add('uncheckedSubWrite', ['address', 'uint32', 'uint96'], [d0, 0, 321])
    add('readCheckpoint', ['address', 'uint32'], [d0, (1 << 32) - 1])

    # 6. 1-key computed arithmetic: +, -, +=, ++, delete, plus overflow/underflow reverts.
    add('setBoxAdd', ['uint256', 'uint8'], [0, 42])
    add('setBoxAdd', ['uint256', 'uint8'], [(1 << 256) - 1, 9])
    add('addBoxSub', ['uint256', 'uint128'], [0, 10])
    add('addBoxSub', ['uint256', 'uint128'], [2, 100])
    add('incBoxAdd', ['uint256'], [0])
    add('incBoxAdd', ['uint256'], [(1 << 256) - 1])
    add('readBox', ['uint256'], [1])
    add('readWord', ['uint256'], [_box_slot(1)])
    add('deleteBoxSub', ['uint256'], [0])
    add('deleteBoxSub', ['uint256'], [2])
    add('readBox', ['uint256'], [1])

    # 7. Aave v3 ScaledBalanceTokenBase.sol:83 shape.
    add('mintScaled', ['address', 'uint256'], [d1, 10 ** 27])
    add('readUserState', ['address'], [d1])
    add('readWord', ['uint256'], [_user_slot(d1)])
    add('mintScaled', ['address', 'uint256'], [d1, 1 << 128])  # SafeCast revert

    # Randomized fuzz tail covering boundaries and random values.
    while len(calls) < count:
        choice = rng.randrange(13)
        d = rng.choice(DELEGATES)
        n = rng.choice([0, 1, 2, 3, (1 << 32) - 1])
        z = rng.choice([0, 1, 2, 3, 7, 100])
        v = rng.choice([0, 1, 42, (1 << 96) - 1, rng.randrange(0, 1 << 96)])
        k = rng.choice([0, 1, 2, 5, (1 << 256) - 1])
        if choice == 0:
            add('writeCheckpoint', ['address', 'uint32', 'uint32', 'uint96'],
                [d, rng.choice([0, 1, 2]), rng.choice([10, 11, 12]), v])
        elif choice == 1:
            add('overwriteVotes', ['address', 'uint32', 'uint96'], [d, n, v])
        elif choice == 2:
            add('assignDualOrder', ['address', 'uint32', 'uint256'], [d, n, z])
        elif choice == 3:
            add('addAssignDualOrder', ['address', 'uint32', 'uint256'], [d, n, z])
        elif choice == 4:
            add('subAssignDualOrder', ['address', 'uint32', 'uint256'], [d, n, z])
        elif choice == 5:
            add('twoKeysDualOrder', ['uint256', 'uint32', 'uint96'], [z, n, v])
        elif choice == 6:
            add('deleteVotes', ['address', 'uint32'], [d, n])
        elif choice == 7:
            add('postIncVotes', ['address', 'uint32'], [d, n])
        elif choice == 8:
            add('uncheckedSubWrite', ['address', 'uint32', 'uint96'], [d, n, v])
        elif choice == 9:
            add('setBoxAdd', ['uint256', 'uint8'], [k, rng.randrange(0, 256)])
            add('addBoxSub', ['uint256', 'uint128'], [k, rng.choice([0, 1, 17, (1 << 128) - 1])])
        elif choice == 10:
            add('incBoxAdd', ['uint256'], [k])
            add('deleteBoxSub', ['uint256'], [k])
        elif choice == 11:
            add('mintScaled', ['address', 'uint256'],
                [d, rng.choice([0, 1, 10 ** 27, (1 << 128) - 1, 1 << 128])])
        else:
            add('readCheckpoint', ['address', 'uint32'], [d, rng.choice([0, 1, (1 << 32) - 1])])
            add('readBox', ['uint256'], [rng.choice([0, 1, 2, 4, 6])])
            add('readUserState', ['address'], [d])
    return calls[:count]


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
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=160)
    parser.add_argument('--seed', type=int, default=2839)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every computed-key '
                     'member write and dual-revert boundary')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='computed-key-member-write-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'computed-key-member-write negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'computed-key-member-write ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'computed-key-member-write ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
