"""`address(this).code` (EIP-7702 delegation designator check, #3107) through source EVM, Denote,
and compiled model across solc 0.8.28 & 0.8.34 and via-IR & legacy.

Four execution contexts are replayed on all three routes (A = solc EVM, B = Denote, C = Verity Yul):

1. Direct call on the deployed implementation (`address(this) == self_`):
   `isDelegatedEoa() == false`, `delegateTarget() == address(0)`, `isEmptyCode() == false`,
   `consistentEmptiness() == true`, `isNonEip3541Bytecode() == true`, `initialize` reverts
   with `NotDelegatedEoa()`.
2. Real EIP-7702 delegated EOA on Anvil (`anvil_setCode(eoa, 0xef0100 || impl)` on `osaka`):
   `address(this) == eoa != self_`, `address(this).code == 0xef0100 || impl` (23 bytes,
   identical across A/B/C), `isDelegatedEoa() == true`, `delegateTarget() == impl`,
   `initialize` succeeds once and emits `Initialized(eoa, owner, impl)`, then reverts with
   `AlreadyInitialized()`.
3. Ordinary delegatecall proxy (`address(this) != self_`, non-7702 runtime code identical across
   A/B/C): `isDelegatedEoa() == false`, `delegateTarget() == address(0)`,
   `isNonEip3541Bytecode() == true`, `initialize` reverts with `NotDelegatedEoa()`.
4. Construction probe (empty `selfCode`): a probe whose constructor delegatecalls into the
   implementation while having no runtime code; `isDelegatedEoa() == false`,
   `isEmptyCode() == true`, `consistentEmptiness() == true`, `initialize` reverts with
   `NotDelegatedEoa()`.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import decode, encode
from eth_utils import keccak
import rlp

from .anvil import Anvil, SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, source_compiler, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/SelfCode7702Sequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/SelfCode7702SequenceModel.lean')
CONTRACT = 'SelfCode7702Fixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "SelfCode7702Sequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EOA_DELEGATED = '0x0000000000000000000000000000000000007702'
COMPILERS = {'0.8.27': '0.8.27+commit.40a35a09', '0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
SIGNATURES = {
    'isDelegatedEoa': 'isDelegatedEoa()',
    'delegateTarget': 'delegateTarget()',
    'isEmptyCode': 'isEmptyCode()',
    'consistentEmptiness': 'consistentEmptiness()',
    'isNonEip3541Bytecode': 'isNonEip3541Bytecode()',
    'initialize': 'initialize(address)',
    'state': 'state()',
}
SLOTS = ['0x' + '00' * 32, '0x' + '00' * 31 + '01']
OWNERS = [
    '0x0000000000000000000000000000000000001111',
    '0x0000000000000000000000000000000000002222',
    '0x000000000000000000000000000000000000abcd',
]
NEGATIVE_SWAP = (
    'return code.length == 23 && code[0] == 0xef && code[1] == 0x01 && code[2] == 0x00;',
    'return code.length == 23 && code[0] == 0xee && code[1] == 0x01 && code[2] == 0x00;',
)

PROBE = '''// SPDX-License-Identifier: MIT
pragma solidity >=0.8.27 <=0.8.34;

contract ConstructionProbe {
    constructor(address implementation, bytes[] memory calls) {
        bool[] memory oks = new bool[](calls.length);
        bytes[] memory results = new bytes[](calls.length);
        for (uint256 i = 0; i < calls.length; i++) {
            (oks[i], results[i]) = implementation.delegatecall(calls[i]);
        }
        bytes memory encoded = abi.encode(oks, results);
        assembly {
            return(add(encoded, 32), mload(encoded))
        }
    }
}

contract DelegateProxy {
    address private immutable impl_;

    constructor(address implementation) {
        impl_ = implementation;
    }

    fallback() external payable {
        address target = impl_;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}
'''

CONTEXT_PREFIX = [
    ('state', []),
    ('isDelegatedEoa', []),
    ('delegateTarget', []),
    ('isEmptyCode', []),
    ('consistentEmptiness', []),
    ('isNonEip3541Bytecode', []),
    ('initialize', [OWNERS[0]]),
    ('state', []),
    ('initialize', [OWNERS[1]]),
    ('state', []),
]


class Divergence(HarnessError):
    """The routes disagree: a finding, not a tool failure."""


def create_address(sender, nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(sender[2:]), nonce]))[-20:].hex()


def encode_call(function, args):
    signature = SIGNATURES[function]
    types = ['address'] if function == 'initialize' else []
    encoded = encode(types, args) if types else b''
    words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
    return '0x' + keccak(text=signature)[:4].hex() + encoded.hex(), words


def build_calls(spec_list, target, first_block):
    calls = []
    for index, (function, args) in enumerate(spec_list):
        data, words = encode_call(function, args)
        calls.append({
            'id': str(index),
            'function': function,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': data,
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': first_block + index,
        })
    return calls


def random_calls(count, seed, target, first_block):
    rng = random.Random(seed)
    specs = list(CONTEXT_PREFIX)
    fn_names = sorted(SIGNATURES)
    while len(specs) < count:
        fn = rng.choice(fn_names)
        args = [rng.choice(OWNERS)] if fn == 'initialize' else []
        specs.append((fn, args))
    return build_calls(specs, target, first_block)


def compile_routes(directory, source, template, solc_version, legacy, negative_control):
    _, solc = source_compiler({'solc': COMPILERS[solc_version]})
    evm_version = 'cancun' if solc_version in ('0.8.27', '0.8.28') else 'osaka'
    model_source = source
    if negative_control:
        before, after = NEGATIVE_SWAP
        if model_source.count(before) != 1:
            raise HarnessError('nonunique negative control anchor')
        model_source = model_source.replace(before, after)
    (directory / 'Sequence.sol').write_text(model_source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique self-code-7702 driver anchor or profile')
    solc_field = f'solc := "{COMPILERS[solc_version]}", ' if solc_version == '0.8.28' else ''
    via_ir_str = 'false' if legacy else 'true'
    opt_str = 'none' if (legacy and solc_version == '0.8.28') else 'some 200'
    new_profile = (f'using {{ {solc_field}evmVersion := "{evm_version}", viaIR := {via_ir_str}, '
                   f'optimizerRuns := {opt_str}, bytecodeHash := "none" }}')
    driver = directory / 'Driver.lean'
    driver_text = template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
    driver_text = driver_text.replace(PROFILE, new_profile)
    driver_text = driver_text.replace('.osaka)', f'.{evm_version})')
    driver.write_text(driver_text)

    settings = {
        'evmVersion': evm_version,
        'viaIR': not legacy,
        'optimizer': {'enabled': not (legacy and solc_version == '0.8.28'), 'runs': 200},
        'metadata': {'bytecodeHash': 'none'},
        'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}},
    }
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, 'Probe.sol': {'content': PROBE}},
        'settings': settings,
    }, directory, directory / 'solc', solc=solc)['contracts']
    fixture = compiled['Sequence.sol'][CONTRACT]
    identifiers = fixture['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in SIGNATURES.values()])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    return {
        'driver': driver,
        'source': '0x' + fixture['evm']['bytecode']['object'],
        'runtime': '0x' + fixture['evm']['deployedBytecode']['object'],
        'compiled': '0x' + next(iter(generated.values()))['evm']['bytecode']['object'],
        'probe': '0x' + compiled['Probe.sol']['ConstructionProbe']['evm']['bytecode']['object'],
        'proxy': '0x' + compiled['Probe.sol']['DelegateProxy']['evm']['bytecode']['object'],
    }


def direct_campaign(directory, routes, transactions, seed, shrink_attempts):
    impl = create_address(SENDER, 0)
    calls = random_calls(transactions, seed, impl, 2)
    write_json(directory / 'direct-transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'direct-A', [routes['source']]),
        'model': Denote(directory / 'direct-B', routes['driver'], impl,
                        immutables=[('self_', int(impl, 16))], self_code=routes['runtime']),
        'compiled': EVM(directory / 'direct-C', [routes['compiled']]),
    }
    result = replay_three_routes(calls, adapters)
    write_json(directory / 'direct.json', result)
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'direct-reduced.json', reduced)
        raise Divergence(f'direct impl divergence: {directory}')
    rows = result['observations']['source']
    for call, row in zip(calls, rows, strict=True):
        if call['function'] == 'isDelegatedEoa' and row['data'] != '0x' + '00' * 32:
            raise HarnessError(f'direct impl must not be delegated EOA: {row}')
        if call['function'] == 'isNonEip3541Bytecode' and row['data'] != '0x' + '00' * 31 + '01':
            raise HarnessError(f'direct impl bytecode must satisfy EIP-3541: {row}')
        if call['function'] == 'initialize' and row['status'] != 'revert':
            raise HarnessError(f'direct impl initialize must revert: {row}')
    return result


class Etched7702Adapter:
    """Deploys `impl`, etches EIP-7702 designator `0xef0100 || impl` at `eoa`, and replays calls."""

    def __init__(self, directory, impl_bytecode, eoa):
        self.directory = Path(directory)
        self.impl_bytecode = impl_bytecode
        self.eoa = eoa

    def __call__(self, calls, slots_per_call):
        with Anvil(self.directory, hardfork='osaka') as node:
            deployer = node.rpc('eth_accounts')[0]
            rec = node.transact({'from': deployer, 'data': self.impl_bytecode, 'gas': hex(10_000_000)})
            if rec['receipt']['status'] != '0x1':
                raise HarnessError('implementation deployment failed')
            impl = rec['receipt']['contractAddress']
            designator = '0xef0100' + impl[2:].lower()
            node.rpc('anvil_setCode', self.eoa, designator)
            rows = []
            for call, slots in zip(calls, slots_per_call, strict=True):
                node.rpc('evm_setNextBlockTimestamp', call['timestamp'])
                tx = {'from': call['sender'], 'to': self.eoa, 'data': call['data'],
                      'value': call['value'], 'gas': hex(5_000_000)}
                record = node.transact(tx)
                rows.append(node.observe(record, call['id'], slots))
            return rows


def delegated_7702_campaign(directory, routes, transactions, seed, shrink_attempts):
    impl = create_address(SENDER, 0)
    designator = '0xef0100' + impl[2:].lower()
    calls = random_calls(transactions, seed + 1, EOA_DELEGATED, 2)
    write_json(directory / 'delegated-transactions.json', calls)
    adapters = {
        'source': Etched7702Adapter(directory / 'delegated-A', routes['source'], EOA_DELEGATED),
        'model': Denote(directory / 'delegated-B', routes['driver'], EOA_DELEGATED,
                        immutables=[('self_', int(impl, 16))], self_code=designator),
        'compiled': Etched7702Adapter(directory / 'delegated-C', routes['compiled'], EOA_DELEGATED),
    }
    result = replay_three_routes(calls, adapters)
    write_json(directory / 'delegated.json', result)
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'delegated-reduced.json', reduced)
        raise Divergence(f'delegated 7702 divergence: {directory}')
    rows = result['observations']['source']
    inits = [row['status'] for call, row in zip(calls, rows, strict=True) if call['function'] == 'initialize']
    if inits[:2] != ['ok', 'revert'] or 'ok' in inits[1:]:
        raise HarnessError(f'delegated 7702 initialize must succeed once then revert: {inits}')
    expected_impl_word = '0x' + impl[2:].lower().rjust(64, '0')
    for call, row in zip(calls, rows, strict=True):
        if call['function'] == 'isDelegatedEoa' and row['data'] != '0x' + '00' * 31 + '01':
            raise HarnessError(f'delegated 7702 must report true: {row}')
        if call['function'] == 'delegateTarget' and row['data'].lower() != expected_impl_word:
            raise HarnessError(f'delegated 7702 delegateTarget mismatch: {row}')
    return result


class ProxyAdapter:
    """Deploys `impl`, then `DelegateProxy(impl)`, and replays calls to the proxy."""

    def __init__(self, directory, impl_bytecode, proxy_bytecode):
        self.directory = Path(directory)
        self.impl_bytecode = impl_bytecode
        self.proxy_bytecode = proxy_bytecode
        self.proxy_runtime = None

    def __call__(self, calls, slots_per_call):
        with Anvil(self.directory, hardfork='osaka') as node:
            deployer = node.rpc('eth_accounts')[0]
            rec = node.transact({'from': deployer, 'data': self.impl_bytecode, 'gas': hex(10_000_000)})
            if rec['receipt']['status'] != '0x1':
                raise HarnessError('implementation deployment failed')
            impl = rec['receipt']['contractAddress']
            proxy_init = self.proxy_bytecode + encode(['address'], [impl]).hex()
            prec = node.transact({'from': deployer, 'data': proxy_init, 'gas': hex(10_000_000)})
            if prec['receipt']['status'] != '0x1':
                raise HarnessError('proxy deployment failed')
            proxy = prec['receipt']['contractAddress']
            self.proxy_runtime = node.rpc('eth_getCode', proxy, 'latest')
            rows = []
            for call, slots in zip(calls, slots_per_call, strict=True):
                node.rpc('evm_setNextBlockTimestamp', call['timestamp'])
                tx = {'from': call['sender'], 'to': proxy, 'data': call['data'],
                      'value': call['value'], 'gas': hex(5_000_000)}
                record = node.transact(tx)
                rows.append(node.observe(record, call['id'], slots))
            return rows


def proxy_campaign(directory, routes):
    impl = create_address(SENDER, 0)
    proxy = create_address(SENDER, 1)
    calls = build_calls(CONTEXT_PREFIX, proxy, 3)
    write_json(directory / 'proxy-transactions.json', calls)
    adapter_a = ProxyAdapter(directory / 'proxy-A', routes['source'], routes['proxy'])
    adapter_c = ProxyAdapter(directory / 'proxy-C', routes['compiled'], routes['proxy'])
    slots = [[[proxy, s] for s in SLOTS] for _ in calls]
    obs_a = adapter_a(calls, slots)
    obs_c = adapter_c(calls, slots)
    if adapter_a.proxy_runtime != adapter_c.proxy_runtime:
        raise HarnessError('proxy runtime bytecode must match across EVM routes')
    obs_b = Denote(directory / 'proxy-B', routes['driver'], proxy,
                   immutables=[('self_', int(impl, 16))], self_code=adapter_a.proxy_runtime)(calls, slots)
    write_json(directory / 'proxy.json', {'transactions': calls, 'observations': {
        'source': obs_a, 'model': obs_b, 'compiled': obs_c}})
    if not (obs_a == obs_b == obs_c):
        raise Divergence(f'proxy divergence: {directory / "proxy.json"}')
    for call, row in zip(calls, obs_a, strict=True):
        if call['function'] == 'isDelegatedEoa' and row['data'] != '0x' + '00' * 32:
            raise HarnessError(f'ordinary proxy must not be delegated EOA: {row}')
        if call['function'] == 'initialize' and row['status'] != 'revert':
            raise HarnessError(f'ordinary proxy initialize must revert: {row}')


def construction_probe_route(directory, impl_bytecode, probe_bytecode, specs):
    with Anvil(directory, hardfork='osaka') as node:
        deployer = node.rpc('eth_accounts')[0]
        if node.transact({'from': deployer, 'data': impl_bytecode, 'gas': hex(10_000_000)}
                         )['receipt']['status'] != '0x1':
            raise HarnessError('implementation deployment failed')
        impl = create_address(SENDER, 0)
        encoded_calls = [bytes.fromhex(encode_call(f, a)[0][2:]) for f, a in specs]
        args = encode(['address', 'bytes[]'], [impl, encoded_calls])
        rec = node.transact({'from': deployer, 'data': probe_bytecode + args.hex(), 'gas': hex(10_000_000)})
        receipt = rec['receipt']
        if receipt['status'] != '0x1':
            raise HarnessError('construction probe deployment failed')
        probe = receipt['contractAddress']
        oks, results = decode(['bool[]', 'bytes[]'],
                              bytes.fromhex(node.rpc('eth_getCode', probe, 'latest')[2:]))
        storage = [[probe, slot, node.rpc('eth_getStorageAt', probe, slot, 'latest')] for slot in SLOTS]
        events = [{'address': log['address'], 'topics': log['topics'], 'data': log['data']}
                  for log in receipt['logs']]
    rows = [{'status': 'ok' if ok else 'revert', 'data': '0x' + res.hex()}
            for ok, res in zip(oks, results, strict=True)]
    return {'calls': rows, 'events': events, 'storage': storage}


def construction_campaign(directory, routes):
    impl = create_address(SENDER, 0)
    probe = create_address(SENDER, 1)
    calls = build_calls(CONTEXT_PREFIX, probe, 3)
    observed = {
        'source': construction_probe_route(directory / 'construction-A', routes['source'],
                                           routes['probe'], CONTEXT_PREFIX),
        'compiled': construction_probe_route(directory / 'construction-C', routes['compiled'],
                                             routes['probe'], CONTEXT_PREFIX),
    }
    rows = Denote(directory / 'construction-B', routes['driver'], probe,
                  immutables=[('self_', int(impl, 16))])(
        calls, [[[probe, slot] for slot in SLOTS] for _ in calls])
    observed['model'] = {
        'calls': [{'status': row['status'], 'data': row['data']} for row in rows],
        'events': [event for row in rows for event in row['events']],
        'storage': sorted(rows[-1]['storage']),
    }
    observed['source']['storage'] = sorted(observed['source']['storage'])
    observed['compiled']['storage'] = sorted(observed['compiled']['storage'])
    write_json(directory / 'construction.json', {'transactions': calls, 'observations': observed})
    canonical = {route: {'calls': value['calls'],
                         'events': [{k: (v.lower() if isinstance(v, str) else [t.lower() for t in v])
                                     for k, v in e.items()} for e in value['events']],
                         'storage': [[a.lower(), int(s, 16), int(v, 16)] for a, s, v in value['storage']]}
                 for route, value in observed.items()}
    if not (canonical['source'] == canonical['model'] == canonical['compiled']):
        raise Divergence(f'construction divergence: {directory / "construction.json"}')
    for (fn, _), row in zip(CONTEXT_PREFIX, canonical['source']['calls'], strict=True):
        if fn == 'isEmptyCode' and row['data'] != '0x' + '00' * 31 + '01':
            raise HarnessError(f'construction selfCode must be empty: {row}')
        if fn == 'isDelegatedEoa' and row['data'] != '0x' + '00' * 32:
            raise HarnessError(f'construction must not be delegated EOA: {row}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=24)
    parser.add_argument('--seed', type=int, default=3107)
    parser.add_argument('--shrink-attempts', type=int, default=60)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < len(CONTEXT_PREFIX):
        parser.error(f'at least {len(CONTEXT_PREFIX)} transactions cover the deterministic prefix')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='self-code-7702-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    source = FIXTURE.read_text()
    routes = compile_routes(output, source, DRIVER.read_text(), args.solc, args.legacy,
                            args.negative_control)
    diverged = False
    try:
        direct_campaign(output, routes, args.transactions, args.seed, args.shrink_attempts)
        delegated_7702_campaign(output, routes, args.transactions, args.seed, args.shrink_attempts)
        proxy_campaign(output, routes)
        construction_campaign(output, routes)
    except Divergence as exc:
        diverged = True
        write_json(output / 'divergence.json', {'divergence': str(exc)})
        if not args.negative_control:
            print(exc, file=sys.stderr)
            return 1
    if args.negative_control:
        if not diverged:
            raise HarnessError('self-code-7702 negative control did not diverge')
        print(f'self-code-7702 negative control diverged as required: {output}')
        return 0
    pipeline = 'legacy' if args.legacy else 'via-IR'
    write_json(output / 'summary.json', {
        'passed': True, 'transactions': args.transactions, 'seed': args.seed,
        'solc': args.solc, 'legacy': args.legacy,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'scope': 'address(this).code EIP-7702 delegation designator, direct/7702/proxy/construction: '
                 'source EVM / Denote / compiled model',
    })
    print(f'self-code-7702 ({args.solc} {pipeline}) routes agree across direct/7702/proxy/construction: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
