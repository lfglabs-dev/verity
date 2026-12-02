"""4-cell stateful A/B/C differential check for overloaded external/public entry points (#3052).

Exercises a single whole-contract `solidity_import` containing:
- `credit(address,uint256)` and `credit(address,uint256,uint256)` (3-arg forwarding to 2-arg);
- `safeTransferFrom(address,address,uint256)` and `safeTransferFrom(address,address,uint256,bytes)`;
- struct/tuple `applyRecord((uint256,address))`, `applyRecord((uint256,address),uint256)`, and
  scalar `applyRecord(uint256)`;
- C3-overridden `compute(uint256)` alongside inherited `compute(uint256,uint256)`;
- derived `public` mapping getter `balances(address)` overloaded with inherited `balances()`;
- batched `multicall(bytes[])` self-`delegatecall` dispatching overloaded selectors and bubbling
  custom-error reverts across routes A (source EVM), B (Denote), and C (compiled Yul).

`--legacy` imports and compiles under `viaIR := false`; `--solc` selects 0.8.34 or 0.8.38.
`--negative-control` drops `+ bonus` from the 3-arg `credit` overload on the model route only
and verifies a concrete semantic divergence.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/OverloadedRootsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/OverloadedRootsSequenceModel.lean')
CONTRACT = 'OverloadedRootsSequenceFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "OverloadedRootsSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
USER_A = '0x000000000000000000000000000000000000a101'
USER_B = '0x000000000000000000000000000000000000b202'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
MINIMUM_TRANSACTIONS = 36

SIGNATURES = (
    'balances(address)',
    'credit(address,uint256)',
    'credit(address,uint256,uint256)',
    'safeTransferFrom(address,address,uint256,bytes)',
    'safeTransferFrom(address,address,uint256)',
    'applyRecord((uint256,address))',
    'applyRecord((uint256,address),uint256)',
    'applyRecord(uint256)',
    'compute(uint256)',
    'multicall(bytes[])',
    'readSummary(address,address)',
    'compute(uint256,uint256)',
    'balances()',
)


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def call_payload(function, types, values):
    return keccak(text=function)[:4] + encode(types, values)


def transactions_for(count, seed, caller):
    rng = random.Random(seed)
    calls = []

    def add(function, types, values, use_full_sig=False):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        fn_field = function if use_full_sig else function[:function.index('(')]
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': fn_field, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': 2 + index})

    # 1. `credit` 2-arg and 3-arg overloads + overloaded `balances(address)` vs `balances()`.
    add('credit(address,uint256)', ['address', 'uint256'], [USER_A, 100])
    add('credit(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [USER_A, 40, 15])
    add('balances(address)', ['address'], [USER_A])
    add('balances()', [], [], use_full_sig=True)

    # 2. ERC-721-style `safeTransferFrom` 3-arg and 4-arg `bytes` overloads + custom-error revert.
    add('safeTransferFrom(address,address,uint256)', ['address', 'address', 'uint256'],
        [USER_A, USER_B, 50])
    add('safeTransferFrom(address,address,uint256,bytes)',
        ['address', 'address', 'uint256', 'bytes'], [USER_A, USER_B, 25, b'hello'])
    add('safeTransferFrom(address,address,uint256)', ['address', 'address', 'uint256'],
        [USER_A, USER_B, 9999])
    add('readSummary(address,address)', ['address', 'address'], [USER_A, USER_B])

    # 3. Canonical tuple/struct `(uint256,address)` overloads + scalar `applyRecord(uint256)`.
    add('applyRecord((uint256,address))', ['(uint256,address)'], [(12, USER_B)])
    add('applyRecord((uint256,address),uint256)', ['(uint256,address)', 'uint256'],
        [(7, USER_A), 3], use_full_sig=True)
    add('applyRecord(uint256)', ['uint256'], [19])
    add('readSummary(address,address)', ['address', 'address'], [USER_A, USER_B])

    # 4. Inherited vs overridden `compute` overloads + arithmetic overflow panic path.
    add('compute(uint256)', ['uint256'], [6])
    add('compute(uint256,uint256)', ['uint256', 'uint256'], [6, 5])
    add('compute(uint256)', ['uint256'], [(1 << 256) - 1])

    # 5. Self-delegatecall `multicall` across overloaded selectors (success + rollback on revert).
    c2 = call_payload('credit(address,uint256)', ['address', 'uint256'], [USER_B, 9])
    c3 = call_payload('credit(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                      [USER_A, 11, 4])
    r1 = call_payload('applyRecord((uint256,address))', ['(uint256,address)'], [(5, USER_A)])
    bad_tf = call_payload('safeTransferFrom(address,address,uint256)',
                          ['address', 'address', 'uint256'], [USER_B, USER_A, 999999])
    add('multicall(bytes[])', ['bytes[]'], [[c2, c3, r1]])
    add('readSummary(address,address)', ['address', 'address'], [USER_A, USER_B])
    add('multicall(bytes[])', ['bytes[]'], [[c2, bad_tf]])
    add('readSummary(address,address)', ['address', 'address'], [USER_A, USER_B])

    users = [USER_A, USER_B]
    while len(calls) < count:
        choice = rng.randrange(9)
        u0 = rng.choice(users)
        u1 = USER_B if u0 == USER_A else USER_A
        if choice == 0:
            add('credit(address,uint256)', ['address', 'uint256'],
                [u0, rng.choice([0, 1, 17, rng.getrandbits(16)])])
        elif choice == 1:
            add('credit(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                [u0, rng.choice([1, 8, rng.getrandbits(12)]),
                 rng.choice([0, 3, 19, rng.getrandbits(12)])])
        elif choice == 2:
            add('safeTransferFrom(address,address,uint256)', ['address', 'address', 'uint256'],
                [u0, u1, rng.choice([0, 5, 40, 500000])])
        elif choice == 3:
            payload = bytes([rng.randrange(256) for _ in range(rng.randrange(0, 40))])
            add('safeTransferFrom(address,address,uint256,bytes)',
                ['address', 'address', 'uint256', 'bytes'],
                [u0, u1, rng.choice([1, 10, 500000]), payload])
        elif choice == 4:
            add('applyRecord((uint256,address))', ['(uint256,address)'],
                [(rng.choice([0, 4, 23]), u0)])
        elif choice == 5:
            add('applyRecord((uint256,address),uint256)', ['(uint256,address)', 'uint256'],
                [(rng.choice([1, 6, 15]), u0), rng.choice([0, 2, 5])])
        elif choice == 6:
            if rng.randrange(2) == 0:
                add('compute(uint256)', ['uint256'],
                    [rng.choice([0, 1, 9, rng.getrandbits(32), (1 << 256) - 1])])
            else:
                add('compute(uint256,uint256)', ['uint256', 'uint256'],
                    [rng.choice([0, 4, 13]), rng.choice([0, 7, 29])])
        elif choice == 7:
            items = [
                call_payload('credit(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                             [u0, rng.randrange(1, 12), rng.randrange(1, 7)]),
                call_payload('applyRecord((uint256,address))', ['(uint256,address)'],
                             [(rng.randrange(1, 10), u1)]),
            ]
            if rng.randrange(4) == 0:
                items.append(bad_tf)
            add('multicall(bytes[])', ['bytes[]'], [items])
        else:
            if rng.randrange(3) == 0:
                add('balances()', [], [])
            elif rng.randrange(2) == 0:
                add('balances(address)', ['address'], [u0])
            else:
                add('readSummary(address,address)', ['address', 'address'], [USER_A, USER_B])
    return calls


def rewrite_pragma(source, solc_version):
    if solc_version == '0.8.34':
        return source
    old = 'pragma solidity 0.8.34;'
    if old not in source:
        raise HarnessError('expected pragma solidity 0.8.34 in fixture')
    return source.replace(old, f'pragma solidity {solc_version};', 1)


def rewrite_profile(template, solc_version, legacy):
    if template.count(PROFILE) != 1:
        raise HarnessError('nonunique profile in driver template')
    parts = []
    if solc_version != '0.8.34':
        parts.append(f'solc := "{COMPILERS[solc_version]}"')
    parts.append('evmVersion := "osaka"')
    parts.append(f'viaIR := {"false" if legacy else "true"}')
    parts.append('optimizerRuns := some 466')
    parts.append('bytecodeHash := "none"')
    return template.replace(PROFILE, 'using { ' + ', '.join(parts) + ' }', 1)


def campaign(directory, transactions, seed, shrink_attempts, solc_version='0.8.34',
             legacy=False, negative_control=False):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    source = rewrite_pragma(FIXTURE.read_text(), solc_version)
    model_source = source
    if negative_control:
        target = 'credit(to, amount + bonus);'
        if target not in model_source:
            raise HarnessError('negative control target missing')
        model_source = model_source.replace(target, 'credit(to, amount);', 1)
    (directory / 'Sequence.sol').write_text(source)
    (directory / 'ModelSequence.sol').write_text(model_source)
    template = rewrite_profile(DRIVER.read_text(), solc_version, legacy)
    if template.count(ANCHOR) != 1:
        raise HarnessError('nonunique imported source anchor')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"'))
    solc_bin = SOLC if solc_version == '0.8.34' else ROOT / f'.lake/solidity-import/solc-{solc_version}'
    settings = {'evmVersion': 'osaka', 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc_bin)['contracts']['Sequence.sol']
    caller_contract = compiled[CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    if set(identifiers) != set(SIGNATURES):
        raise HarnessError(f'unexpected methodIdentifiers: {sorted(identifiers)}')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in SIGNATURES])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc_bin)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = address(0)
    calls = transactions_for(transactions, seed, caller)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'imported-model-self-delegate-v1', 'gas': '1000000'}
    adapters = {
        'source': EVM(directory / 'A', [caller_a], ()),
        'model': Denote(directory / 'B', driver, caller, (), byte_call_environment=environment),
        'compiled': EVM(directory / 'C', [caller_c], ())}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed, 'solc': solc_version,
              'legacy': legacy, 'negativeControl': negative_control,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if negative_control:
        write_json(directory / 'campaign.json', report)
        return (0 if result['divergences'] else 1), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=120)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every overload shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='overloaded-roots-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts,
                       solc_version=args.solc, legacy=args.legacy,
                       negative_control=args.negative_control)
    if code:
        if args.negative_control:
            raise SystemExit(f'Negative control did not diverge: {output}')
        raise SystemExit(f'Overloaded roots divergence: {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'legacy': args.legacy,
        'negativeControl': args.negative_control,
        'scope': 'overloaded external/public roots in a single solidity_import (#3052)',
    })
    print(f'Overloaded roots check passed ({args.solc}, legacy={args.legacy}, '
          f'negative={args.negative_control}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
