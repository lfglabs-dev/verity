"""Imported proxy-factory CREATE2 deployment, `type(C).creationCode`, OpenZeppelin 5.5
`Create2.computeAddress`, and dynamic-struct `abi.encodeCall` / `abi.encodeWithSelector` /
`abi.encodeWithSignature` (#2917, #2919) across source EVM, Denote, and compiled model.

Covers across 4 cells (`0.8.34` & `0.8.38` x `via-IR` & `legacy`):
- Short and >31-byte `string` fields (`name`, `symbol`) in `TokenConfig calldata` and
  `TokenConfig memory` (`abi.encodeCall` head/tail offsets, zero-padded last words);
- Nested dynamic structs (`ComplexSchedule`: nested `NestedMeta { ScheduleMode, bytes }`,
  `uint256[]`, `StepLeg[]`, `string`, and sibling `bytes calldata`) across `abi.encodeCall`,
  `abi.encodeWithSelector`, and `abi.encodeWithSignature`;
- Exact match `predictProxy(config, salt) == createProxy(config, salt)` on successful
  deployments, plus post-`CREATE2` ERC-7201 storage updates (`isDeployed`, `deployedCount`)
  and `ProxyCreated` event emission;
- Constructor revert bubbling (`ZeroAuthority()` custom error, `Error("empty-symbol")`,
  and empty revert -> `FailedDeployment()`), plus duplicate `(config, salt)` CREATE2
  address collision reverting with `FailedDeployment()` and rolling back state;
- Free-memory-pointer `0x40` integrity across `Create2Helper.computeAddress` between two
  allocations (`predictBetweenEncodes`);
- `--negative-control` mutating `_creationCode` on the model route only, verifying divergence.
"""
import argparse
import hashlib
from pathlib import Path
import random
import re
import sys
import tempfile

FIXTURE = Path('Contracts/SolidityImportSmoke/ProxyFactorySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ProxyFactorySequenceModel.lean')
CONTRACT = 'ProxyFactorySequence'
PROXY_CONTRACT = 'MockProxy'
IMPL_CONTRACT = 'MockImplementation'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ProxyFactorySequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
AUTH_A = '0x00000000000000000000000000000000000a11ce'
AUTH_B = '0x000000000000000000000000000000000000b0b1'
ASSET_1 = '0x0000000000000000000000000000000000001111'
ASSET_2 = '0x0000000000000000000000000000000000002222'
ASSET_DEAD = '0x000000000000000000000000000000000000dead'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
GAS = 9_000_000
MINIMUM_TRANSACTIONS = 30

TOKEN_CONFIG_TYPE = '(address,string,string)'
COMPLEX_SCHEDULE_TYPE = '((uint8,bytes),uint256[],(address,uint96)[],string)'
CANONICAL_SINK = {
    'setAuthority(address)': 'setAuthority(address)',
    'authority()': 'authority()',
    'createProxy(«ITokenTarget.TokenConfig»,bytes32)': f'createProxy({TOKEN_CONFIG_TYPE},bytes32)',
    'predictProxy(«ITokenTarget.TokenConfig»,bytes32)': f'predictProxy({TOKEN_CONFIG_TYPE},bytes32)',
    'isDeployed(address)': 'isDeployed(address)',
    'deployedCount()': 'deployedCount()',
    'encodeInitCallMemory(address,«ITokenTarget.TokenConfig»)':
        f'encodeInitCallMemory(address,{TOKEN_CONFIG_TYPE})',
    'predictBetweenEncodes(address,«ITokenTarget.TokenConfig»,bytes32,uint256)':
        f'predictBetweenEncodes(address,{TOKEN_CONFIG_TYPE},bytes32,uint256)',
    'encodeComplexCall(uint8,address,«ITokenTarget.ComplexSchedule»,bytes)':
        f'encodeComplexCall(uint8,address,{COMPLEX_SCHEDULE_TYPE},bytes)',
}


def roots(template):
    found = re.findall(r'^  function ([^\n]+)$', template, re.M)
    if not found:
        raise RuntimeError('model driver lists no imported roots')
    return [CANONICAL_SINK[item.strip()] for item in found]


def transactions_for(count, seed, caller):
    from eth_abi import encode
    from eth_utils import keccak

    rng = random.Random(seed)
    calls = []

    def add(signature, types, values):
        index = len(calls)
        payload = encode(types, values)
        calls.append({
            'id': str(index),
            'function': signature[:signature.index('(')],
            'args': [int.from_bytes(payload[i:i + 32], 'big') for i in range(0, len(payload), 32)],
            'sender': SENDER,
            'target': caller,
            'data': '0x' + keccak(text=signature)[:4].hex() + payload.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': 3 + index,
        })

    set_auth = 'setAuthority(address)'
    get_auth = 'authority()'
    create_proxy = f'createProxy({TOKEN_CONFIG_TYPE},bytes32)'
    predict_proxy = f'predictProxy({TOKEN_CONFIG_TYPE},bytes32)'
    is_deployed = 'isDeployed(address)'
    deployed_count = 'deployedCount()'
    encode_mem = f'encodeInitCallMemory(address,{TOKEN_CONFIG_TYPE})'
    predict_between = f'predictBetweenEncodes(address,{TOKEN_CONFIG_TYPE},bytes32,uint256)'
    encode_complex = f'encodeComplexCall(uint8,address,{COMPLEX_SCHEDULE_TYPE},bytes)'

    long_name = 'Vault-Liquidity-Share-Token-Alpha'
    long_symbol = 'VLT-SHARE-ALPHA-EXTENDED-33-BYTES'
    cfg_short = (ASSET_1, 'Tkn', 'TK')
    cfg_long = (ASSET_2, long_name, long_symbol)
    cfg_empty_name = (ASSET_1, '', 'S')
    cfg_empty_sym = (ASSET_1, 'Bad', '')
    cfg_dead_asset = (ASSET_DEAD, 'Dead', 'D')

    salt_0 = (0).to_bytes(32, 'big')
    salt_1 = (1).to_bytes(32, 'big')
    salt_max = ((1 << 256) - 1).to_bytes(32, 'big')

    # 1. Authority starts at address(0): constructor reverts with custom error ZeroAuthority()
    add(get_auth, [], [])                                                                     # 0
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_short, salt_0])                    # 1
    add(deployed_count, [], [])                                                               # 2

    # 2. Configure nonzero authority and deploy short-string proxy; verify predict == create
    add(set_auth, ['address'], [AUTH_A])                                                      # 3
    add(get_auth, [], [])                                                                     # 4
    add(predict_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_short, salt_0])                   # 5
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_short, salt_0])                    # 6
    add(deployed_count, [], [])                                                               # 7

    # 3. Duplicate (cfg_short, salt_0) collides in CREATE2 -> FailedDeployment()
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_short, salt_0])                    # 8
    add(deployed_count, [], [])                                                               # 9

    # 4. >31-byte name and >31-byte symbol deployment; verify predict == create
    add(predict_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_long, salt_1])                    # 10
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_long, salt_1])                     # 11
    add(deployed_count, [], [])                                                               # 12

    # 5. Constructor revert bubbling: Error("empty-symbol") and empty revert -> FailedDeployment()
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_empty_sym, salt_1])                # 13
    add(create_proxy, [TOKEN_CONFIG_TYPE, 'bytes32'], [cfg_dead_asset, salt_1])               # 14
    add(deployed_count, [], [])                                                               # 15

    # 6. Memory TokenConfig + 0x40 preservation across Create2Helper.computeAddress
    add(encode_mem, ['address', TOKEN_CONFIG_TYPE], [AUTH_A, cfg_empty_name])                 # 16
    add(encode_mem, ['address', TOKEN_CONFIG_TYPE], [AUTH_B, cfg_long])                       # 17
    add(predict_between, ['address', TOKEN_CONFIG_TYPE, 'bytes32', 'uint256'],
        [AUTH_A, cfg_short, salt_0, 0xabcdef])                                                # 18
    add(predict_between, ['address', TOKEN_CONFIG_TYPE, 'bytes32', 'uint256'],
        [AUTH_B, cfg_long, salt_max, (1 << 255) + 7])                                         # 19

    # 7. Complex nested dynamic struct across encodeCall (0) / encodeWithSelector (1) / encodeWithSignature (2)
    sched_empty = ((0, b''), [], [], '')
    sched_mid = ((1, b'\x01\x02\x03'), [10, 20], [(AUTH_A, 500)], 'lbl')
    sched_multi = ((2, b'\xde\xad'), [0, (1 << 128) - 1], [(AUTH_A, 100), (AUTH_B, 200)], long_name)
    add(encode_complex, ['uint8', 'address', COMPLEX_SCHEDULE_TYPE, 'bytes'],
        [0, AUTH_A, sched_mid, b'\xaa\xbb'])                                                  # 20
    add(encode_complex, ['uint8', 'address', COMPLEX_SCHEDULE_TYPE, 'bytes'],
        [1, AUTH_A, sched_mid, b'\xaa\xbb'])                                                  # 21
    add(encode_complex, ['uint8', 'address', COMPLEX_SCHEDULE_TYPE, 'bytes'],
        [2, AUTH_A, sched_mid, b'\xaa\xbb'])                                                  # 22
    add(encode_complex, ['uint8', 'address', COMPLEX_SCHEDULE_TYPE, 'bytes'],
        [0, AUTH_B, sched_empty, b''])                                                        # 23
    add(encode_complex, ['uint8', 'address', COMPLEX_SCHEDULE_TYPE, 'bytes'],
        [1, AUTH_B, sched_multi, b'\xca\xfe'])                                                # 24

    # 8. Authority rotation and deployment-status queries
    add(set_auth, ['address'], [AUTH_B])                                                      # 25
    add(get_auth, [], [])                                                                     # 26
    add(is_deployed, ['address'], [ASSET_1])                                                  # 27
    add(deployed_count, [], [])                                                               # 28
    add(is_deployed, ['address'], [AUTH_A])                                                   # 29

    # Fast randomized suffix up to `count` (Denote physical memory is a closure chain, so keep
    # full proxy-bytecode copies in the deterministic prefix and exercise stateful storage/query
    # transitions in the randomized tail).
    probe_addrs = [ASSET_1, ASSET_2, AUTH_A, AUTH_B, '0x' + '00' * 20]
    while len(calls) < count:
        choice = rng.randrange(4)
        if choice == 0:
            add(set_auth, ['address'], [rng.choice([AUTH_A, AUTH_B, '0x' + '00' * 20])])
        elif choice == 1:
            add(get_auth, [], [])
        elif choice == 2:
            add(is_deployed, ['address'], [rng.choice(probe_addrs)])
        else:
            add(deployed_count, [], [])
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
    from eth_utils import keccak
    import rlp

    from .denote import SequenceAdapter as Denote
    from .deployment import DeploymentSequenceAdapter, replay_deployment_routes
    from .engine import ROOT, SOLC, HarnessError, command, solc_compile, source_compiler, write_json
    from .stateful import shrink_sequence

    class ModelDeployment:
        def __init__(self, adapter):
            self.adapter = adapter

        def __call__(self, txs, slot_plan, account_plan):
            if len(txs) != len(account_plan):
                raise HarnessError('model deployment plan does not cover the sequence')
            for tx, plan in zip(txs, account_plan):
                tx['observeAccounts'] = list(plan)
            return self.adapter(txs, slot_plan)

    def create_address(nonce):
        return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()

    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    _, solc_bin = source_compiler({'solc': COMPILERS[solc_version]})
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')

    model_source = source
    if negative_control:
        target_line = 'bytes memory initData = abi.encodeCall(ITokenTarget.initialize, (authority(), config));'
        replacement_line = 'bytes memory initData = abi.encodeCall(ITokenTarget.initialize, (address(0x1337), config));'
        if model_source.count(target_line) != 1:
            raise HarnessError('negative-control anchor missing in ProxyFactorySequence.sol')
        model_source = model_source.replace(target_line, replacement_line, 1)

    (directory / 'Sequence.sol').write_text(model_source)
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(
        template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                .replace(PROFILE, profile)
    )

    settings = {
        'evmVersion': 'osaka',
        'viaIR': not legacy,
        'optimizer': {'enabled': True, 'runs': 466},
        'metadata': {'bytecodeHash': 'none'},
    }
    compiled_contracts = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {
            **settings,
            'outputSelection': {'*': {'*': [
                'evm.bytecode.object',
                'evm.deployedBytecode.object',
                'evm.methodIdentifiers',
            ]}},
        },
    }, directory, directory / 'solc', solc=solc_bin)['contracts']['Sequence.sol']

    factory_compiled = compiled_contracts[CONTRACT]
    proxy_compiled = compiled_contracts[PROXY_CONTRACT]
    impl_compiled = compiled_contracts[IMPL_CONTRACT]

    identifiers = factory_compiled['evm']['methodIdentifiers']
    fn_sigs = roots(template)
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in fn_sigs])

    command(['lake', 'env', 'lean', '--run', str(driver), 'compile',
             str(directory / 'selectors.json'), str(directory / 'model.yul')],
            timeout=1200, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {
            'evmVersion': 'osaka',
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
        },
    }, directory, directory / 'compiled-solc', solc=SOLC)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')

    caller = create_address(0)
    impl_addr = create_address(1)
    ctor_hex = format(int(impl_addr, 16), '064x')

    factory_a = '0x' + factory_compiled['evm']['bytecode']['object'] + ctor_hex
    factory_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object'] + ctor_hex
    impl_deploy = '0x' + impl_compiled['evm']['bytecode']['object']
    impl_runtime = '0x' + impl_compiled['evm']['deployedBytecode']['object']
    proxy_creation = '0x' + proxy_compiled['evm']['bytecode']['object']
    proxy_runtime = '0x' + proxy_compiled['evm']['deployedBytecode']['object']

    environment = {
        'program': 'proxy-factory-responder-v1',
        'gas': str(GAS),
        'implementation': str(int(impl_addr, 16)),
        'proxyCreationCode': proxy_creation,
        'proxyRuntimeCode': proxy_runtime,
    }
    calls = transactions_for(transactions, seed, caller)
    write_json(directory / 'transactions.json', calls)

    adapters = {
        'source': DeploymentSequenceAdapter(directory / 'A', [factory_a, impl_deploy], caller),
        'model': ModelDeployment(Denote(
            directory / 'B', driver, caller,
            account_nonce=1,
            byte_call_environment=environment,
            account_code=[(impl_addr, impl_runtime)],
            immutables=[('IMPLEMENTATION', int(impl_addr, 16))],
            timeout=1200,
        )),
        'compiled': DeploymentSequenceAdapter(directory / 'C', [factory_c, impl_deploy], caller),
    }

    result = replay_deployment_routes(calls, adapters)
    report = {
        'transactions': calls,
        'observations': result['observations'],
        'accounts': result['accounts'],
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
        reduced = shrink_sequence(
            calls,
            lambda txs: replay_deployment_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts,
        )
        write_json(directory / 'reduced.json', reduced)
        return 1, report

    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    if not any(row['deployment']['accounts'] for row in rows):
        raise HarnessError('campaign created no proxy account')
    # Verify predictProxy == createProxy return word on deterministic pairs (5==6, 10==11)
    for pred_idx, create_idx in ((5, 6), (10, 11)):
        if (rows[pred_idx]['status'] != 'ok' or rows[create_idx]['status'] != 'ok'
                or rows[pred_idx]['data'] != rows[create_idx]['data']):
            raise HarnessError(
                f'predictProxy and createProxy disagreed ({pred_idx} vs {create_idx}): '
                f'{rows[pred_idx]} vs {rows[create_idx]}'
            )
    # Verify encodeComplexCall digests match across encodeCall (20), encodeWithSelector (21), encodeWithSignature (22)
    if not (rows[20]['status'] == rows[21]['status'] == rows[22]['status'] == 'ok'
            and rows[20]['data'] == rows[21]['data'] == rows[22]['data']):
        raise HarnessError(
            f'encodeComplexCall variants disagreed: {rows[20]} vs {rows[21]} vs {rows[22]}'
        )
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=60)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every proxy-factory shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='proxy-factory-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'proxy-factory negative control did not diverge: {output}')
        print(f'proxy-factory negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'proxy-factory divergence ({args.solc}, {pipeline}): {output}')
    from .engine import write_json
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'pipeline': pipeline,
        'scope': 'proxy-factory CREATE2, type(C).creationCode, OZ 5.5 Create2.computeAddress, '
                 'and dynamic-struct abi.encodeCall: source EVM / Denote / compiled model',
    })
    print(f'proxy-factory A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
