"""Three-route Anvil differential check for #2913 raw-slot ERC-7201 storage struct shapes:
  - 2D struct-valued mappings (`mapping(uint256 => mapping(uint256 => Entry))` and
    `mapping(address => mapping(uint256 => Entry))`) with packed scalar/enum fields
  - Guarded storage-pointer helpers over 2D struct mappings (`EntryNotInitialized`)
  - Fixed-size array members (packed narrow `uint8[34]`, nested `Bitmap.data`, reserved `_gap`,
    non-enumerated `uint256[600000000]`) with `Panic(0x32)` bounds checks and exact slot arithmetic
  - Seeded dirty raw-slot enum word (`Panic(0x21)` on enum read vs sibling scalar read)

Compares across both solc 0.8.34 via-IR and legacy (`viaIR: false`):
  Route A: solc 0.8.34 (osaka, runs=466) bytecode on Anvil
  Route B: Verity Lean Denote model (`RawSlotTwoDimStructMappingModel.lean` / `...LegacyModel.lean`)
  Route C: Verity compiled Yul bytecode on Anvil

Run: PYTHONPATH=scripts python3 -m solidity_differential.check_raw_slot_2d_struct_mapping
"""
from __future__ import annotations

import argparse
from pathlib import Path
import tempfile

from eth_utils import keccak

from .anvil import Anvil, SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import HarnessError, SOLC, command, solc_compile, write_json
from .identity import ImplementationIdentity
from .stateful import replay_three_routes

STORE_SLOT = 0x4242424242424242424242424242424242424242424242424242424242424200
PANIC_OVERFLOW = '0x4e487b71' + (0x11).to_bytes(32, 'big').hex()
PANIC_ENUM = '0x4e487b71' + (0x21).to_bytes(32, 'big').hex()
PANIC_OOB = '0x4e487b71' + (0x32).to_bytes(32, 'big').hex()

FUNCTIONS = [
    'writeDirectGrid(uint256,uint256,uint128,uint64,uint8,bool,address,uint96)',
    'readDirectGrid(uint256,uint256)',
    'updateViaPointer(uint256,uint256,uint128,uint64,bool)',
    'writeAndReadAccount(address,uint256,uint128,uint8,address,uint96)',
    'readRowHelper(uint256,uint256)',
    'deleteGridEntry(uint256,uint256)',
    'rawGridWords(uint256,uint256)',
    'rawAccountWords(address,uint256)',
    'readGridAmountOnly(uint256,uint256)',
    'guardedBump(uint256,uint256,uint128,uint64)',
    'writeLane(uint256,uint8)',
    'readLane(uint256)',
    'setBitmapBit(uint256,uint8)',
    'writeWideAndTail(uint256,uint256,uint32)',
    'writeConfig(uint32,address,uint8,uint64)',
    'rawAfterWideSlot()',
]


def mapping_slot(key: int, base_slot: int) -> int:
    return int.from_bytes(
        keccak(key.to_bytes(32, 'big') + base_slot.to_bytes(32, 'big')),
        'big',
    )


def run_pipeline(root: Path, output: Path, via_ir: bool, driver: Path) -> int:
    output.mkdir(parents=True, exist_ok=True)
    label = 'via-ir' if via_ir else 'legacy'
    fixture = root / 'Contracts/SolidityImportSmoke/RawSlotTwoDimStructMapping.sol'

    source_text = fixture.read_text()
    request = {
        'language': 'Solidity',
        'sources': {'RawSlotTwoDimStructMapping.sol': {'content': source_text}},
        'settings': {
            'evmVersion': 'osaka',
            'viaIR': via_ir,
            'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'},
            'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
        },
    }
    compiled_sol = solc_compile(request, fixture.parent, output / 'solc', solc=SOLC)
    source = compiled_sol['contracts']['RawSlotTwoDimStructMapping.sol']['RawSlotTwoDimStructMapping']['evm']
    selectors = [int(source['methodIdentifiers'][sig], 16) for sig in FUNCTIONS]
    write_json(output / 'selectors.json', selectors)

    identity = ImplementationIdentity(driver, extra_inputs=[fixture])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', output / 'selectors.json', output / 'model.yul'],
            timeout=900, log=output / 'compile-model.log')
    identity.verify()

    compiled_yul = solc_compile(
        {
            'language': 'Yul',
            'sources': {'Model.yul': {'content': (output / 'model.yul').read_text()}},
            'settings': {
                'evmVersion': 'osaka',
                'optimizer': {'enabled': True, 'runs': 466},
                'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
            },
        },
        fixture.parent,
        output / 'compiled',
        solc=SOLC,
    )
    objects = list(compiled_yul['contracts']['Model.yul'].values())
    if len(objects) != 1:
        raise HarnessError(f'expected exactly one Verity-compiled Yul object ({label})')

    source_code = '0x' + source['bytecode']['object']
    compiled_code = '0x' + objects[0]['evm']['bytecode']['object']

    with Anvil(output / 'deploy-check') as node:
        sender = node.rpc('eth_accounts')[0]
        deployed = node.transact({'from': sender, 'data': source_code, 'gas': hex(5000000)})
        if deployed['receipt']['status'] != '0x1':
            raise HarnessError(f'failed to deploy source fixture ({label})')
        account = deployed['receipt']['contractAddress']

    calls = [
        # Direct write & read on 2D uint256=>uint256=>Entry mapping + raw double-Keccak sload
        ('writeDirectGrid(uint256,uint256,uint128,uint64,uint8,bool,address,uint96)',
         [11, 22, 1000, 500, 2, 1, 0xBEEF, 7777]),
        ('readDirectGrid(uint256,uint256)', [11, 22]),
        ('readRowHelper(uint256,uint256)', [11, 22]),
        ('rawGridWords(uint256,uint256)', [11, 22]),
        # Distinct key stays zeroed
        ('readDirectGrid(uint256,uint256)', [11, 23]),
        # Guarded storage-pointer helper over 2D mapping: uninitialized reverts EntryNotInitialized, initialized succeeds
        ('guardedBump(uint256,uint256,uint128,uint64)', [11, 23, 5, 6]),
        ('guardedBump(uint256,uint256,uint128,uint64)', [11, 22, 50, 600]),
        # Storage pointer binding freezes slot & updates packed fields without clobbering siblings
        ('updateViaPointer(uint256,uint256,uint128,uint64,bool)', [11, 22, 250, 999, 0]),
        ('readDirectGrid(uint256,uint256)', [11, 22]),
        ('rawGridWords(uint256,uint256)', [11, 22]),
        # Second key pair with high-bit values (testing bit-packing boundaries)
        ('writeDirectGrid(uint256,uint256,uint128,uint64,uint8,bool,address,uint96)',
         [0, (1 << 255) + 7, (1 << 128) - 1, (1 << 64) - 1, 1, 1, (1 << 160) - 1, (1 << 96) - 1]),
        ('readDirectGrid(uint256,uint256)', [0, (1 << 255) + 7]),
        ('rawGridWords(uint256,uint256)', [0, (1 << 255) + 7]),
        # Address-keyed 2D struct mapping: whole-struct assign + memory copy + raw double-Keccak sload
        ('writeAndReadAccount(address,uint256,uint128,uint8,address,uint96)',
         [0x1234567890ABCDEF1234567890ABCDEF12345678, 7, 900, 2, 0xCAFEBABE, 321]),
        ('rawAccountWords(address,uint256)',
         [0x1234567890ABCDEF1234567890ABCDEF12345678, 7]),
        # Delete clears both packed words at the exact double-Keccak slot
        ('deleteGridEntry(uint256,uint256)', [11, 22]),
        ('readDirectGrid(uint256,uint256)', [11, 22]),
        ('rawGridWords(uint256,uint256)', [11, 22]),
        # Out-of-range enum ordinal (3 >= 3) triggers Panic(0x21) across all 3 routes
        ('writeDirectGrid(uint256,uint256,uint128,uint64,uint8,bool,address,uint96)',
         [1, 2, 10, 20, 3, 0, 0x1, 1]),
        # Overflow on uint128 amount += delta in updateViaPointer triggers Panic(0x11)
        ('updateViaPointer(uint256,uint256,uint128,uint64,bool)', [0, (1 << 255) + 7, 1, 10, 0]),
        # Packed narrow fixed-size array (uint8[34] spanning 2 words) + Panic(0x32) out of range
        ('writeLane(uint256,uint8)', [0, 0xAB]),
        ('writeLane(uint256,uint8)', [31, 0xCD]),
        ('writeLane(uint256,uint8)', [32, 0xEF]),
        ('writeLane(uint256,uint8)', [33, 0x11]),
        ('readLane(uint256)', [0]),
        ('readLane(uint256)', [33]),
        ('writeLane(uint256,uint8)', [34, 0x22]),
        # Nested bitmap fixed-size array + Panic(0x32) out of range
        ('setBitmapBit(uint256,uint8)', [0, 7]),
        ('setBitmapBit(uint256,uint8)', [3, 255]),
        ('setBitmapBit(uint256,uint8)', [4, 0]),
        # Non-enumerated uint256[600000000] + exact raw slot past array + Panic(0x32)
        ('writeWideAndTail(uint256,uint256,uint32)', [0, 0xAAAA, 42]),
        ('writeWideAndTail(uint256,uint256,uint32)', [599999999, 0xBBBB, 99]),
        ('rawAfterWideSlot()', []),
        ('writeWideAndTail(uint256,uint256,uint32)', [600000000, 1, 2]),
        # Mapped struct with reserved uint256[16] _gap
        ('writeConfig(uint32,address,uint8,uint64)', [5, 0xDEAD, 12, 8888]),
    ]

    def build_txs(spec_list):
        return [
            {
                'id': str(idx),
                'function': sig.split('(')[0],
                'args': args,
                'sender': sender,
                'target': account,
                'value': '0x0',
                'timestamp': 1000000100 + idx,
                'blockNumber': 2 + idx,
                'data': '0x' + source['methodIdentifiers'][sig] + ''.join(format(a, '064x') for a in args),
            }
            for idx, (sig, args) in enumerate(spec_list)
        ]

    transactions = build_txs(calls)
    adapters = {
        'source': EVMAdapter(output / 'A', [source_code]),
        'model': DenoteAdapter(output / 'B', driver, account, identity=identity),
        'compiled': EVMAdapter(output / 'C', [compiled_code]),
    }

    result = replay_three_routes(transactions, adapters)
    identity.verify()
    write_json(output / 'campaign.json', {'transactions': transactions, **result})
    if result['divergences']:
        raise HarnessError(f"3-route A/B/C divergence in raw-slot 2D struct mapping ({label}): {output / 'campaign.json'}")

    src_obs = result['observations']['source']
    expected_reverts = {
        5: '0x' + keccak(text='EntryNotInitialized(uint256,uint256)')[:4].hex()
           + (11).to_bytes(32, 'big').hex() + (23).to_bytes(32, 'big').hex(),
        18: PANIC_ENUM,
        19: PANIC_OVERFLOW,
        26: PANIC_OOB,
        29: PANIC_OOB,
        33: PANIC_OOB,
    }
    for idx, expected_data in expected_reverts.items():
        if src_obs[idx]['status'] != 'revert' or src_obs[idx]['data'] != expected_data:
            raise HarnessError(
                f"unexpected revert at tx {idx} ({label}): got {src_obs[idx]!r}, expected {expected_data}"
            )

    # Seeded dirty raw-slot enum storage word (tier = 3 >= 3) in $.grid[99][100]:
    # readDirectGrid must revert Panic(0x21), while readGridAmountOnly reads sibling scalar cleanly.
    outer = mapping_slot(99, STORE_SLOT + 1)
    entry_slot = mapping_slot(100, outer)
    dirty_word0 = 0x1234 + (50 << 128) + (3 << 192) + (1 << 200)
    dirty_initial = [(
        account,
        '0x' + entry_slot.to_bytes(32, 'big').hex(),
        '0x' + dirty_word0.to_bytes(32, 'big').hex(),
    )]
    dirty_calls = [
        ('readDirectGrid(uint256,uint256)', [99, 100]),
        ('readGridAmountOnly(uint256,uint256)', [99, 100]),
    ]
    dirty_txs = build_txs(dirty_calls)
    dirty_adapters = {
        'source': EVMAdapter(output / 'dirty-A', [source_code], dirty_initial),
        'model': DenoteAdapter(output / 'dirty-B', driver, account, dirty_initial, identity=identity),
        'compiled': EVMAdapter(output / 'dirty-C', [compiled_code], dirty_initial),
    }
    dirty_result = replay_three_routes(dirty_txs, dirty_adapters)
    identity.verify()
    write_json(output / 'dirty-campaign.json', {'transactions': dirty_txs, **dirty_result})
    if dirty_result['divergences']:
        raise HarnessError(f"3-route A/B/C divergence in dirty raw-slot enum ({label}): {output / 'dirty-campaign.json'}")
    dirty_obs = dirty_result['observations']['source']
    if dirty_obs[0]['status'] != 'revert' or dirty_obs[0]['data'] != PANIC_ENUM:
        raise HarnessError(f"dirty raw-slot enum read did not revert Panic(0x21) ({label}): {dirty_obs[0]!r}")
    if dirty_obs[1]['status'] != 'ok' or int(dirty_obs[1]['data'], 16) != 0x1234:
        raise HarnessError(f"sibling scalar read failed on dirty raw-slot enum ({label}): {dirty_obs[1]!r}")

    return len(transactions) + len(dirty_txs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=True)
    else:
        output = Path(tempfile.mkdtemp(prefix='raw-slot-2d-struct-', dir=root / '.lake')).resolve()

    n_ir = run_pipeline(
        root, output / 'via-ir', True,
        root / 'Contracts/SolidityImportSmoke/RawSlotTwoDimStructMappingModel.lean',
    )
    n_legacy = run_pipeline(
        root, output / 'legacy', False,
        root / 'Contracts/SolidityImportSmoke/RawSlotTwoDimStructMappingLegacyModel.lean',
    )
    total = n_ir + n_legacy
    print(
        f"Anvil 3-route A/B/C PASS: {total}/{total} transactions agree bit-for-bit "
        f"across solc, Lean Denote, and Verity Yul (via-ir={n_ir}, legacy={n_legacy}) ({output})"
    )


if __name__ == '__main__':
    main()
