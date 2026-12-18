"""Direct and `DELEGATECALL` proxy A/B/C checks for self-address immutables.

Compares `ImmutableSelfAddressFixture` across source EVM (A), Lean Denote (B),
and Verity-compiled EVM (C) in two contexts:

1. Direct call at the deployed implementation address (`address(this) == impl`):
   every self-address check returns `true` and both guarded updates succeed.
2. Forwarding `DELEGATECALL` proxy (`address(this) == proxy != impl`):
   every immutable still returns `impl`, every self-address check returns `false`,
   and both guarded updates revert without modifying storage.

Reuses the existing `DelegateProxy`, `EVMAdapter`, `DenoteAdapter`,
`replay_three_routes`, and `shrink_sequence` helpers.
"""
import argparse
from pathlib import Path
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVMAdapter
from .check_self_code_7702 import PROBE, SENDER, create_address
from .denote import SequenceAdapter as DenoteAdapter
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/ImmutableSelfAddressSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ImmutableSelfAddressSequenceModel.lean')
CONTRACT = 'ImmutableSelfAddressFixture'
SIGNATURES = [
    'PUBLIC_SELF()', 'origins()', 'flags()', 'current()',
    'increment(uint256)', 'incrementOwn(uint256)', 'read()',
]
IMMUTABLES = ('BASE_SELF', 'OWN_SELF', 'PUBLIC_SELF', 'INLINE_SELF', 'INLINE_PAYABLE', 'CTOR_PAYABLE')
CALLS = [
    ('origins()', []), ('flags()', []), ('current()', []), ('PUBLIC_SELF()', []),
    ('increment(uint256)', [3]), ('incrementOwn(uint256)', [4]), ('read()', []),
]


def _word(value):
    return '0x' + format(value, '064x')


def _expected(label, impl, proxy):
    if label == 'direct':
        return {
            '0': ('ok', '0x' + encode(['address'] * 5, [impl] * 5).hex()),
            '1': ('ok', '0x' + encode(['bool'] * 3, [True, True, True]).hex()),
            '2': ('ok', _word(int(impl, 16))),
            '3': ('ok', _word(int(impl, 16))),
            '4': ('ok', _word(3)),
            '5': ('ok', _word(7)),
            '6': ('ok', _word(7)),
        }
    return {
        '0': ('ok', '0x' + encode(['address'] * 5, [impl] * 5).hex()),
        '1': ('ok', '0x' + encode(['bool'] * 3, [False, False, False]).hex()),
        '2': ('ok', _word(int(proxy, 16))),
        '3': ('ok', _word(int(impl, 16))),
        '4': ('revert', '0x' + keccak(text='DelegatedCall(address,address)')[:4].hex()
              + encode(['address', 'address'], [proxy, impl]).hex()),
        '5': ('revert', '0x' + keccak(text='Error(string)')[:4].hex()
              + encode(['string'], ['delegated']).hex()),
        '6': ('ok', _word(0)),
    }


def _compile(output, legacy):
    via_ir = not legacy
    source_text = FIXTURE.read_text()
    driver = DRIVER.resolve()
    if legacy:
        text = driver.read_text()
        if text.count('viaIR := true') != 1:
            raise HarnessError('nonunique viaIR setting in ImmutableSelfAddressSequenceModel.lean')
        driver = output / 'Driver.lean'
        driver.write_text(text.replace('viaIR := true', 'viaIR := false'))
    settings = {'evmVersion': 'osaka', 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'},
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}
    compiled = solc_compile({'language': 'Solidity', 'settings': settings,
                             'sources': {'Fixture.sol': {'content': source_text},
                                         'Proxy.sol': {'content': PROBE}}},
                            output, output / 'solc', solc=SOLC)['contracts']
    fixture = compiled['Fixture.sol'][CONTRACT]['evm']
    identifiers = fixture['methodIdentifiers']
    write_json(output / 'selectors.json', [int(identifiers[sig], 16) for sig in SIGNATURES])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', output / 'selectors.json',
             output / 'model.yul'], timeout=900, log=output / 'compile.log')
    generated = solc_compile(
        {'language': 'Yul', 'sources': {'Model.yul': {'content': (output / 'model.yul').read_text()}},
         'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                      'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}},
        output, output / 'compiled-solc', solc=SOLC)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    return {
        'driver': driver,
        'identifiers': identifiers,
        'source': '0x' + fixture['bytecode']['object'],
        'compiled': '0x' + next(iter(generated.values()))['evm']['bytecode']['object'],
        'proxy': '0x' + compiled['Proxy.sol']['DelegateProxy']['evm']['bytecode']['object'],
    }


def _transactions(identifiers, target, first_block):
    return [{
        'id': str(i), 'function': sig.split('(')[0], 'args': list(args), 'sender': SENDER,
        'target': target, 'value': '0x0', 'timestamp': 1000000100 + i, 'blockNumber': first_block + i,
        'data': '0x' + identifiers[sig] + ''.join(format(a, '064x') for a in args),
    } for i, (sig, args) in enumerate(CALLS)]


def run_campaign(output, legacy=False, shrink_attempts=30):
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    routes = _compile(output, legacy)
    impl = create_address(SENDER, 0)
    proxy = create_address(SENDER, 1)
    # `CTOR_PAYABLE` is assigned `payable(address(this))`, so the synthesized constructor takes it
    # as its sole argument; the other five immutables are installed without constructor arguments.
    compiled_init = routes['compiled'] + encode(['address'], [impl]).hex()
    proxy_init = routes['proxy'] + encode(['address'], [impl]).hex()
    immutables = [(name, int(impl, 16)) for name in IMMUTABLES]
    contexts = [
        ('direct', impl, 2, [routes['source']], [compiled_init]),
        ('proxy', proxy, 3, [routes['source'], proxy_init], [compiled_init, proxy_init]),
    ]
    summary = {'transactions': [], 'divergences': []}
    for label, target, first_block, src_codes, cmp_codes in contexts:
        txs = _transactions(routes['identifiers'], target, first_block)
        adapters = {
            'source': EVMAdapter(output / label / 'A', src_codes),
            'model': DenoteAdapter(output / label / 'B', routes['driver'], target, immutables=immutables),
            'compiled': EVMAdapter(output / label / 'C', cmp_codes),
        }
        result = replay_three_routes(txs, adapters)
        write_json(output / f'{label}.json', {'context': label, 'transactions': txs, **result})
        if result['divergences']:
            reduced = shrink_sequence(
                txs, lambda cand: replay_three_routes(cand, adapters)['divergences'],
                max_attempts=shrink_attempts)
            write_json(output / 'reduced.json', reduced)
            write_json(output / 'campaign.json', {'context': label, 'transactions': txs, **result})
            return 1
        want = _expected(label, impl, proxy)
        mismatches = [(r, row['id'], (row['status'], row['data']), want[row['id']])
                      for r, rows in result['observations'].items()
                      for row in rows if (row['status'], row['data']) != want[row['id']]]
        if mismatches:
            raise HarnessError(f'{label} expectation mismatch: {mismatches[0]}')
        summary[label] = result
        summary['transactions'].extend(txs)
    write_json(output / 'campaign.json', summary)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--shrink-attempts', type=int, default=30)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='immutable-self-address-proxy-', dir=Path.cwd() / '.lake')))
    code = run_campaign(output, legacy=args.legacy, shrink_attempts=args.shrink_attempts)
    if code:
        print(f'immutable-self-address-proxy divergence; artifacts in {output}', file=sys.stderr)
        sys.exit(code)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    print(f'immutable-self-address-proxy ({pipeline}) direct and proxy A/B/C agree: {output}')


if __name__ == '__main__':
    main()
