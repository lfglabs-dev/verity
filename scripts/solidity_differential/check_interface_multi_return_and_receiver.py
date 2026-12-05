"""Three-route Anvil differential check for multi-return typed-interface staticcalls
and general receiver expressions (`InterfaceMultiReturnAndReceiver.sol`).

Compares:
  Route A: solc 0.8.34 (viaIR, osaka, runs=466) bytecode on Anvil
  Route B: Verity Lean Denote model (`InterfaceMultiReturnAndReceiverModel.lean`)
  Route C: Verity compiled Yul bytecode on Anvil

Run: PYTHONPATH=scripts python3 -m solidity_differential.check_interface_multi_return_and_receiver
"""
from __future__ import annotations

import argparse
from pathlib import Path
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import HarnessError, SOLC, command, solc_compile, write_json
from .identity import ImplementationIdentity
from .stateful import replay_three_routes

SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
SETTINGS = {
    'evmVersion': 'osaka',
    'viaIR': True,
    'optimizer': {'enabled': True, 'runs': 466},
    'metadata': {'bytecodeHash': 'none'},
}
FUNCTIONS = [
    'configure(address,uint256,address,address)',
    'readStatusDecl(address)',
    'readStatusAssign(address)',
    'readStatusDirect(address)',
    'readStatusElided(address)',
    'readStatusDiscarded(address)',
    'readQuote(address,uint256)',
    'probeViaHelper(uint256,uint256)',
    'probeViaFactory(address,uint256,uint256)',
    'probeViaState(uint256)',
    'probeViaConditional(bool,uint256,uint256)',
    'statusViaHelper(uint256)',
    'readCheckedQuote(address,uint256,uint256)',
    'readCheckedQuoteViaHelper(uint256,uint256,uint256)',
    'readTierStatus(address,uint256)',
    'readTierStatusDestructured(address,uint256)',
    'readTierStatusViaHelper(uint256,uint256)',
    'readNamedQuote(address,uint256,uint256,address)',
    'probeNamedViaHelper(uint256,uint256,uint256,address)',
    'selectStatusDirect(bool,address)',
    'selectStatusAssign(bool,address,address)',
    'selectStatusStructAssign(bool,address,address)',
    'selectStatusElided(bool,address,address)',
    'selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
    'readSignedStatus(address)',
    'readSignedElided(address)',
    'readTaggedValue(address)',
    'readTaggedDiscarded(address)',
    'readTierValue(address)',
    'readTierElided(address)',
]


def address(nonce: int) -> str:
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--legacy', action='store_true',
                        help='compare against legacy solc codegen (viaIR=false)')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    fixture = root / 'Contracts/SolidityImportSmoke/InterfaceMultiReturnAndReceiver.sol'
    oracle = root / 'Contracts/SolidityImportSmoke/MultiWordStaticOracle.sol'
    driver_name = (
        'InterfaceMultiReturnAndReceiverLegacyModel.lean'
        if args.legacy else
        'InterfaceMultiReturnAndReceiverModel.lean'
    )
    driver = root / 'Contracts/SolidityImportSmoke' / driver_name
    settings = {**SETTINGS, 'viaIR': not args.legacy}
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=True)
    else:
        output = Path(tempfile.mkdtemp(prefix='interface-multi-return-', dir=root / '.lake')).resolve()

    compiled = solc_compile(
        {
            'language': 'Solidity',
            'sources': {
                fixture.name: {'content': fixture.read_text()},
                oracle.name: {'content': oracle.read_text()},
            },
            'settings': {
                **settings,
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
            },
        },
        fixture.parent,
        output / 'solc',
        solc=SOLC,
    )['contracts']
    caller_evm = compiled[fixture.name]['InterfaceMultiReturnAndReceiver']['evm']
    identifiers = caller_evm['methodIdentifiers']
    selectors = [int(identifiers[sig], 16) for sig in FUNCTIONS]
    write_json(output / 'selectors.json', selectors)

    identity = ImplementationIdentity(driver, extra_inputs=[fixture, oracle])
    command(
        ['lake', 'env', 'lean', '--run', driver, 'compile', output / 'selectors.json', output / 'model.yul'],
        timeout=900,
        log=output / 'compile-model.log',
    )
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
        raise HarnessError('expected exactly one Verity-compiled Yul object')

    caller_a = '0x' + caller_evm['bytecode']['object']
    caller_c = '0x' + objects[0]['evm']['bytecode']['object']
    mock_bin = compiled[oracle.name]['MultiWordStaticOracle']['evm']['bytecode']['object']

    caller = address(0)
    # Deterministic oracle addresses (deployed at nonces 1..12).
    target_a_addr = address(9)
    target_b_addr = address(10)
    target_a_int = int(target_a_addr, 16)
    target_b_int = int(target_b_addr, 16)

    # (w0, w1, w2, failed, length, mask)
    oracle_specs = [
        (42, 1, 0, False, 64, 0),                                   # 1: srcGood (uint256=42, bool=true)
        (42, 2, 0, False, 64, 0),                                   # 2: srcDirtyBool (bool=2 -> revert empty)
        (42, 1, 0, False, 63, 0),                                   # 3: srcShort63 (63 bytes -> revert empty)
        (99, 0, 777, False, 96, 0),                                 # 4: srcExtra96 (extra word ignored)
        (0xDEADBEEF << 224, 0, 0, True, 4, 0),                      # 5: srcReverts (forwards 0xdeadbeef)
        (100, 1, target_a_int, False, 96, 0xFF),                    # 6: srcQuoteGood (valid uint16, bool, addr; folds arg)
        (0x10000, 1, target_a_int, False, 96, 0),                   # 7: srcQuoteDirtyU16 (dirty uint16 -> revert empty)
        (5, 1, (1 << 160) + 3, False, 96, 0),                       # 8: srcQuoteDirtyAddr (dirty addr -> revert empty)
        (31, 0, 0, False, 32, 0xFFFF),                              # 9: targetA (probe returns calldata-dependent word)
        (52, 0, 0, False, 32, 0xFFFF),                              # 10: targetB (distinct calldata-dependent word)
        (target_a_int, 0, 0, False, 32, 0),                         # 11: factoryGood (returns targetA)
        ((1 << 160) + target_b_int, 0, 0, False, 32, 0),            # 12: factoryDirtyAddr (dirty addr -> revert empty)
        (42, 1, 0, False, 64, 0xFFFF),                              # 13: srcStatusFold (folds selector: getStatus != getAltStatus)
        # #2914 tuple elements, read as (int16, bool), (uint256, bytes2) and (uint256, Tier):
        ((1 << 256) - 0x8000, 1, 0, False, 64, 0),                  # 14: int16 min, true; bytes2 1 dirty; Tier High
        (0x8000, 1, 0, False, 64, 0),                               # 15: int16 not sign-extended
        ((1 << 256) - 1, 2, 0, False, 64, 0),                       # 16: int16 -1, bool 2 dirty; bytes2 2 dirty; Tier 2 out of range
        (0x8000, 2, 0, False, 64, 0),                               # 17: both (int16, bool) words dirty
        (7, 0xABCD << 240, 0, False, 64, 0),                        # 18: clean bytes2 0xabcd; bool dirty
        (7, (0xABCD << 240) | (1 << 239), 0, False, 64, 0),         # 19: bytes2 dirty in its first low byte
        (7, 0, 0, False, 64, 0),                                    # 20: Tier Low, bytes2 zero, (7, false)
        (1 << 255, 1, 0, False, 64, 0),                             # 21: int16 with only the top bit set
        (7, 0, 0, False, 32, 0),                                    # 22: one word only (short)
    ]
    accounts = [address(i + 1) for i in range(len(oracle_specs))]
    src_good, src_dirty_bool, src_short_63, src_extra_96, src_reverts = accounts[0:5]
    src_quote_good, src_quote_dirty_u16, src_quote_dirty_addr = accounts[5:8]
    factory_good, factory_dirty_addr = accounts[10:12]
    src_status_fold = accounts[12]
    narrow_tuple_sources = accounts[13:22]

    oracle_bytecodes = [
        '0x' + mock_bin + encode(['uint256', 'uint256', 'uint256', 'bool', 'uint256', 'uint256'], list(spec)).hex()
        for spec in oracle_specs
    ]
    initial = [
        (acct, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(val).to_bytes(32, 'big').hex())
        for acct, spec in zip(accounts, oracle_specs, strict=True)
        for slot, val in enumerate(spec)
    ]

    calls = []

    def add(sig: str, types: list[str], values: list):
        idx = len(calls)
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({
            'id': str(idx),
            'function': sig[:sig.index('(')],
            'args': words,
            'sender': SENDER,
            'target': caller,
            'data': '0x' + identifiers[sig] + encoded.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + idx,
            'blockNumber': len(oracle_specs) + 2 + idx,
        })

    # Seed state variables and mappings for helper/state/conditional receivers.
    add('configure(address,uint256,address,address)',
        ['address', 'uint256', 'address', 'address'],
        [target_a_addr, 7, target_b_addr, src_good])

    # Multi-return `(uint256, bool)` across decl, assign, direct return, elided, discarded.
    add('readStatusDecl(address)', ['address'], [src_good])
    add('readStatusAssign(address)', ['address'], [src_good])
    add('readStatusDirect(address)', ['address'], [src_good])
    add('readStatusElided(address)', ['address'], [src_good])
    add('readStatusDiscarded(address)', ['address'], [src_good])
    add('readStatusDirect(address)', ['address'], [src_extra_96])

    # Exact Solidity ABI decoding rejections & revert forwarding on multi-return staticcalls.
    add('readStatusDecl(address)', ['address'], [src_dirty_bool])
    add('readStatusElided(address)', ['address'], [src_dirty_bool])
    add('readStatusDiscarded(address)', ['address'], [src_dirty_bool])
    add('readStatusDecl(address)', ['address'], [src_short_63])
    add('readStatusDecl(address)', ['address'], [EMPTY])
    add('readStatusDecl(address)', ['address'], [src_reverts])

    # 3-tuple `(uint16, bool, address)` with arguments and per-word ABI bounds.
    add('readQuote(address,uint256)', ['address', 'uint256'], [src_quote_good, 5])
    add('readQuote(address,uint256)', ['address', 'uint256'], [src_quote_good, 19])
    add('readQuote(address,uint256)', ['address', 'uint256'], [src_quote_dirty_u16, 5])
    add('readQuote(address,uint256)', ['address', 'uint256'], [src_quote_dirty_addr, 5])

    # General receiver expressions: internal helper, chained factory staticcall, state var, conditional.
    add('probeViaHelper(uint256,uint256)', ['uint256', 'uint256'], [7, 10])
    add('probeViaFactory(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [factory_good, 1, 10])
    add('probeViaFactory(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [factory_dirty_addr, 1, 10])
    add('probeViaState(uint256)', ['uint256'], [10])
    add('probeViaConditional(bool,uint256,uint256)', ['bool', 'uint256', 'uint256'], [True, 7, 10])
    add('probeViaConditional(bool,uint256,uint256)', ['bool', 'uint256', 'uint256'], [False, 7, 10])
    add('statusViaHelper(uint256)', ['uint256'], [7])

    # Checked/reverting internal helper arguments and fallible enum casts in multi-return staticcalls:
    # receiver -> arg0 -> arg1 -> external call order, plus dirty/short/empty/reverting responses.
    u104_overflow = 1 << 104
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [src_quote_good, 5, 9])
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [src_quote_good, u104_overflow, 101])
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [EMPTY, 5, 101])
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [src_reverts, u104_overflow, 1])
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [src_quote_dirty_u16, 5, 9])
    add('readCheckedQuote(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [EMPTY, 5, 9])
    add('readCheckedQuoteViaHelper(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [99, u104_overflow, 101])
    add('readCheckedQuoteViaHelper(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [7, u104_overflow, 101])
    add('readCheckedQuoteViaHelper(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [7, 5, 101])
    add('configure(address,uint256,address,address)',
        ['address', 'uint256', 'address', 'address'],
        [target_a_addr, 8, target_b_addr, src_quote_good])
    add('readCheckedQuoteViaHelper(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [8, 5, 9])
    add('readTierStatus(address,uint256)', ['address', 'uint256'], [src_good, 0])
    add('readTierStatus(address,uint256)', ['address', 'uint256'], [src_good, 1])
    add('readTierStatus(address,uint256)', ['address', 'uint256'], [EMPTY, 2])
    add('readTierStatus(address,uint256)', ['address', 'uint256'], [src_dirty_bool, 1])
    add('readTierStatus(address,uint256)', ['address', 'uint256'], [src_short_63, 1])
    add('readTierStatusDestructured(address,uint256)', ['address', 'uint256'], [src_status_fold, 0])
    add('readTierStatusDestructured(address,uint256)', ['address', 'uint256'], [src_status_fold, 1])
    add('readTierStatusDestructured(address,uint256)', ['address', 'uint256'], [EMPTY, 2])
    add('readTierStatusDestructured(address,uint256)', ['address', 'uint256'], [src_reverts, 2])
    add('readTierStatusDestructured(address,uint256)', ['address', 'uint256'], [src_dirty_bool, 1])
    add('readTierStatusViaHelper(uint256,uint256)', ['uint256', 'uint256'], [99, 2])
    add('readTierStatusViaHelper(uint256,uint256)', ['uint256', 'uint256'], [7, 2])
    add('readTierStatusViaHelper(uint256,uint256)', ['uint256', 'uint256'], [7, 1])

    # Reordered side-effect-free named arguments on multi-return and single-return typed calls:
    # MultiWordStaticOracle folds calldata words in order, so swapping written vs declared order
    # changes word0 (and dirty/empty/revert paths exercise exact ABI validation).
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [src_quote_good, 5, 11, target_b_addr])
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [src_quote_good, 11, 5, target_a_addr])
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [src_quote_dirty_u16, 5, 11, target_b_addr])
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [src_quote_dirty_addr, 5, 11, target_b_addr])
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [EMPTY, 5, 11, target_b_addr])
    add('readNamedQuote(address,uint256,uint256,address)',
        ['address', 'uint256', 'uint256', 'address'],
        [src_reverts, 5, 11, target_b_addr])
    add('probeNamedViaHelper(uint256,uint256,uint256,address)',
        ['uint256', 'uint256', 'uint256', 'address'],
        [7, 4, 9, target_a_addr])
    add('probeNamedViaHelper(uint256,uint256,uint256,address)',
        ['uint256', 'uint256', 'uint256', 'address'],
        [7, 9, 4, target_b_addr])

    # Conditional `c ? x.f() : x.g()` returning a tuple:
    # selector-folding oracle distinguishes both branches on the same receiver,
    # untaken reverting/empty/dirty branches do not run, and condition -> receiver -> args -> call
    # order holds across direct return, storage assignment, memory-struct assignment, and elision.
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [True, src_status_fold])
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [False, src_status_fold])
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [True, src_dirty_bool])
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [False, src_short_63])
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [True, EMPTY])
    add('selectStatusDirect(bool,address)', ['bool', 'address'], [False, src_reverts])

    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_status_fold, src_reverts])
    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_reverts, src_status_fold])
    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_status_fold, EMPTY])
    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_dirty_bool, src_status_fold])
    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_dirty_bool, src_status_fold])
    add('selectStatusAssign(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_status_fold, src_reverts])

    add('selectStatusStructAssign(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_status_fold, src_reverts])
    add('selectStatusStructAssign(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_reverts, src_status_fold])
    add('selectStatusStructAssign(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_short_63, src_status_fold])
    add('selectStatusStructAssign(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_status_fold, EMPTY])

    add('selectStatusElided(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_status_fold, src_dirty_bool])
    add('selectStatusElided(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_dirty_bool, src_status_fold])
    add('selectStatusElided(bool,address,address)', ['bool', 'address', 'address'],
        [True, src_dirty_bool, src_status_fold])
    add('selectStatusElided(bool,address,address)', ['bool', 'address', 'address'],
        [False, src_status_fold, src_dirty_bool])

    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [2, 99, 99, u104_overflow, 101, u104_overflow, 101])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [1, 8, 99, 5, 9, u104_overflow, 101])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [0, 99, 8, u104_overflow, 101, 5, 9])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [1, 99, 8, u104_overflow, 101, 5, 9])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [1, 8, 99, u104_overflow, 101, 5, 9])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [1, 8, 99, 5, 101, 5, 9])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [0, 8, 99, 5, 9, u104_overflow, 101])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [0, 99, 8, 5, 9, u104_overflow, 101])
    add('selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)',
        ['uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256', 'uint256'],
        [0, 99, 8, 5, 9, 5, 101])

    # #2914: `(int16, bool)`, `(uint256, bytes2)` and `(uint256, Tier)` tuples, returned directly,
    # elided, destructured into storage and discarded: every word is checked as solc's
    # ABI coder v2 checks it on both pipelines (dirty words, short, empty, reverting).
    for sig in ('readSignedStatus(address)', 'readSignedElided(address)', 'readTaggedValue(address)',
                'readTaggedDiscarded(address)', 'readTierValue(address)', 'readTierElided(address)'):
        for src in [*narrow_tuple_sources, src_short_63, src_extra_96, EMPTY, src_reverts]:
            add(sig, ['address'], [src])

    environment = {
        'program': 'multi-word-static-oracle-v1',
        'accounts': [str(int(a, 16)) for a in accounts],
        'emptyAccounts': [str(int(EMPTY, 16))],
        'gas': '1000000',
    }
    adapters = {
        'source': EVMAdapter(output / 'A', [caller_a, *oracle_bytecodes], initial),
        'model': DenoteAdapter(output / 'B', driver, caller, initial, identity=identity,
                               byte_call_environment=environment),
        'compiled': EVMAdapter(output / 'C', [caller_c, *oracle_bytecodes], initial),
    }

    result = replay_three_routes(calls, adapters)
    identity.verify()
    write_json(output / 'campaign.json', {'transactions': calls, **result})
    if result['divergences']:
        raise HarnessError(f"3-route A/B/C divergence in interface multi-return & receiver: {output / 'campaign.json'}")
    statuses = {row['status'] for row in result['observations']['source']}
    if statuses != {'ok', 'revert'}:
        raise HarnessError('interface multi-return campaign must exercise both ok and revert paths')
    print(f"Anvil 3-route A/B/C PASS: {len(calls)}/{len(calls)} transactions agree bit-for-bit ({output})")


if __name__ == '__main__':
    main()
