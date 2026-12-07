"""Three-route Anvil differential check for issue #2838: typed interface calls on
a helper's returned interface (`token().getPastVotes(...)`, `token().getPastTotalSupply(...)`)
in OpenZeppelin `GovernorVotes` / `GovernorVotesQuorumFraction` shapes.

Compares:
  Route A: solc (0.8.34 osaka / 0.8.28 cancun, via-IR or legacy) bytecode on Anvil
  Route B: Verity Lean Denote model (`GovernorVotesHelperReceiverModel.lean`)
  Route C: Verity compiled Yul bytecode on Anvil

Run: PYTHONPATH=scripts python3 -m solidity_differential.check_governor_votes_helper_receiver
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import ROOT, SOLC, HarnessError, command, solc_compile, source_compiler, write_json
from .stateful import replay_three_routes

FIXTURE = ROOT / 'Contracts/SolidityImportSmoke/GovernorVotesHelperReceiver.sol'
ORACLE = ROOT / 'Contracts/SolidityImportSmoke/MultiWordStaticOracle.sol'
DRIVER = ROOT / 'Contracts/SolidityImportSmoke/GovernorVotesHelperReceiverModel.lean'
CONTRACT = 'GovernorVotesHelperReceiver'
ANCHOR = 'from "Contracts/SolidityImportSmoke"\n  entry "GovernorVotesHelperReceiver.sol"'
PROFILE = 'using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
ACCT_A = '0x0000000000000000000000000000000000001111'
ACCT_B = '0x0000000000000000000000000000000000002222'
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
FUNCTIONS = [
    'setStorageToken(address)',
    'setQuorumNumerator(uint256)',
    'token()',
    'storageToken()',
    'getVotes(address,uint256)',
    'getStorageVotes(address,uint256)',
    'quorum(uint256)',
    'storageQuorum(uint256)',
    'checkedVotesOrder(bool,address,uint256)',
    'checkedStorageVotesOrder(bool,address,uint256)',
    'checkedPairOrder(bool,uint256)',
]
NEGATIVE_SWAP = (
    'return token().getPastVotes(account, timepoint);',
    'return token().getPastVotes(account, timepoint + 1);',
)


def create_address(nonce: int) -> str:
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true',
                        help='compare against legacy solc codegen (viaIR=false)')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()

    output = (
        args.output.resolve()
        if args.output
        else Path(tempfile.mkdtemp(prefix='governor-votes-helper-', dir=ROOT / '.lake')).resolve()
    )
    output.mkdir(parents=True, exist_ok=True)

    _, solc = source_compiler({'solc': COMPILERS[args.solc]})
    evm_version = 'cancun' if args.solc == '0.8.28' else 'osaka'
    source = FIXTURE.read_text()
    model_source = source
    if args.negative_control:
        before, after = NEGATIVE_SWAP
        if model_source.count(before) != 1:
            raise HarnessError('nonunique negative control anchor')
        model_source = model_source.replace(before, after)
    (output / 'GovernorVotesHelperReceiver.sol').write_text(model_source)

    template = DRIVER.read_text()
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique governor-votes driver anchor or profile')
    solc_field = f'solc := "{COMPILERS[args.solc]}", ' if args.solc == '0.8.28' else ''
    via_ir_str = 'false' if args.legacy else 'true'
    new_profile = (
        f'using {{ {solc_field}evmVersion := "{evm_version}", viaIR := {via_ir_str}, '
        f'optimizerRuns := some 200, bytecodeHash := "none" }}'
    )
    driver = output / 'Driver.lean'
    driver_text = template.replace(ANCHOR, f'from "{output}"\n  entry "GovernorVotesHelperReceiver.sol"')
    driver_text = driver_text.replace(PROFILE, new_profile)
    driver_text = driver_text.replace('.osaka)', f'.{evm_version})')
    driver.write_text(driver_text)

    compiled_caller = solc_compile(
        {
            'language': 'Solidity',
            'sources': {FIXTURE.name: {'content': source}},
            'settings': {
                'evmVersion': evm_version,
                'viaIR': not args.legacy,
                'optimizer': {'enabled': True, 'runs': 200},
                'metadata': {'bytecodeHash': 'none'},
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
            },
        },
        output,
        output / 'solc',
        solc=solc,
    )['contracts'][FIXTURE.name][CONTRACT]['evm']
    identifiers = compiled_caller['methodIdentifiers']
    selectors = [int(identifiers[sig], 16) for sig in FUNCTIONS]
    write_json(output / 'selectors.json', selectors)

    command(
        ['lake', 'env', 'lean', '--run', driver, 'compile', output / 'selectors.json', output / 'model.yul'],
        timeout=900,
        log=output / 'compile-model.log',
    )

    compiled_yul = solc_compile(
        {
            'language': 'Yul',
            'sources': {'Model.yul': {'content': (output / 'model.yul').read_text()}},
            'settings': {
                'evmVersion': evm_version,
                'optimizer': {'enabled': True, 'runs': 200},
                'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
            },
        },
        output,
        output / 'compiled',
        solc=solc,
    )
    objects = list(compiled_yul['contracts']['Model.yul'].values())
    if len(objects) != 1:
        raise HarnessError('expected exactly one Verity-compiled Yul object')

    compiled_oracle = solc_compile(
        {
            'language': 'Solidity',
            'sources': {ORACLE.name: {'content': ORACLE.read_text()}},
            'settings': {
                'evmVersion': 'osaka',
                'viaIR': True,
                'optimizer': {'enabled': True, 'runs': 200},
                'metadata': {'bytecodeHash': 'none'},
                'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
            },
        },
        ORACLE.parent,
        output / 'oracle',
        solc=SOLC,
    )['contracts'][ORACLE.name]['MultiWordStaticOracle']['evm']['bytecode']['object']

    caller = create_address(0)
    # Deterministic oracle addresses deployed at nonces 1..3.
    oracle_specs = [
        (500, 1, 0, False, 64, 0xFFFF),                # 1: tokenGood
        (0xDEADBEEF << 224, 0, 0, True, 4, 0),         # 2: tokenReverts (forwards 0xdeadbeef)
        (900, 2, 0, False, 64, 0xFFFF),                # 3: tokenAlt
    ]
    accounts = [create_address(i + 1) for i in range(len(oracle_specs))]
    token_good, token_reverts, token_alt = accounts

    ctor_arg_hex = encode(['address'], [token_good]).hex()
    caller_a = '0x' + compiled_caller['bytecode']['object'] + ctor_arg_hex
    caller_c = '0x' + objects[0]['evm']['bytecode']['object'] + ctor_arg_hex
    oracle_bytecodes = [
        '0x' + compiled_oracle + encode(
            ['uint256', 'uint256', 'uint256', 'bool', 'uint256', 'uint256'], list(spec)
        ).hex()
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
        encoded = encode(types, values) if types else b''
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

    # Immutable `_token` getter + `getVotes` (unnamed `bytes memory`) + `quorum`.
    add('token()', [], [])
    add('setQuorumNumerator(uint256)', ['uint256'], [4])
    add('getVotes(address,uint256)', ['address', 'uint256'], [ACCT_A, 10])
    add('getVotes(address,uint256)', ['address', 'uint256'], [ACCT_B, 42])
    add('quorum(uint256)', ['uint256'], [10])
    add('quorum(uint256)', ['uint256'], [42])

    # Storage `_storageToken` getter across good, alt, reverting, and EOA targets.
    add('setStorageToken(address)', ['address'], [token_good])
    add('storageToken()', [], [])
    add('getStorageVotes(address,uint256)', ['address', 'uint256'], [ACCT_A, 10])
    add('storageQuorum(uint256)', ['uint256'], [10])
    add('setStorageToken(address)', ['address'], [token_alt])
    add('getStorageVotes(address,uint256)', ['address', 'uint256'], [ACCT_A, 10])
    add('storageQuorum(uint256)', ['uint256'], [10])
    add('setStorageToken(address)', ['address'], [token_reverts])
    add('getStorageVotes(address,uint256)', ['address', 'uint256'], [ACCT_A, 10])
    add('storageQuorum(uint256)', ['uint256'], [10])
    add('setStorageToken(address)', ['address'], [EMPTY])
    add('getStorageVotes(address,uint256)', ['address', 'uint256'], [ACCT_A, 10])
    add('storageQuorum(uint256)', ['uint256'], [10])

    # Receiver-before-argument revert ordering (`BadToken()` precedes `Panic(0x12)`).
    add('checkedVotesOrder(bool,address,uint256)', ['bool', 'address', 'uint256'], [True, ACCT_A, 0])
    add('checkedVotesOrder(bool,address,uint256)', ['bool', 'address', 'uint256'], [False, ACCT_A, 0])
    add('checkedVotesOrder(bool,address,uint256)', ['bool', 'address', 'uint256'], [False, ACCT_A, 5])
    add('checkedStorageVotesOrder(bool,address,uint256)', ['bool', 'address', 'uint256'], [True, ACCT_A, 0])
    add('checkedStorageVotesOrder(bool,address,uint256)', ['bool', 'address', 'uint256'], [False, ACCT_A, 5])
    add('checkedPairOrder(bool,uint256)', ['bool', 'uint256'], [True, 0])
    add('checkedPairOrder(bool,uint256)', ['bool', 'uint256'], [False, 0])
    add('checkedPairOrder(bool,uint256)', ['bool', 'uint256'], [False, 5])

    environment = {
        'program': 'multi-word-static-oracle-v1',
        'accounts': [str(int(a, 16)) for a in accounts],
        'emptyAccounts': [str(int(EMPTY, 16))],
        'gas': '1000000',
    }
    adapters = {
        'source': EVMAdapter(output / 'A', [caller_a, *oracle_bytecodes], initial),
        'model': DenoteAdapter(
            output / 'B', driver, caller, initial,
            byte_call_environment=environment,
            immutables=[('_token', int(token_good, 16))],
        ),
        'compiled': EVMAdapter(output / 'C', [caller_c, *oracle_bytecodes], initial),
    }

    result = replay_three_routes(calls, adapters)
    write_json(output / 'campaign.json', {'transactions': calls, **result})
    diverged = bool(result['divergences'])
    if args.negative_control:
        if not diverged:
            raise HarnessError('governor-votes-helper-receiver negative control did not diverge')
        print(f'governor-votes-helper-receiver negative control diverged as required: {output}')
        return 0
    if diverged:
        raise HarnessError(
            f"3-route A/B/C divergence in governor-votes-helper-receiver: {output / 'campaign.json'}"
        )
    statuses = {row['status'] for row in result['observations']['source']}
    if statuses != {'ok', 'revert'}:
        raise HarnessError('governor-votes-helper-receiver campaign must exercise both ok and revert paths')
    pipeline = 'legacy' if args.legacy else 'via-IR'
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': len(calls),
        'solc': args.solc,
        'legacy': args.legacy,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'scope': 'GovernorVotes helper-returned interface calls (#2838): source EVM / Denote / compiled model',
    })
    print(
        f'governor-votes-helper-receiver ({args.solc} {pipeline}) PASS: '
        f'{len(calls)}/{len(calls)} transactions agree bit-for-bit ({output})'
    )
    return 0


if __name__ == '__main__':
    sys.exit(main())
