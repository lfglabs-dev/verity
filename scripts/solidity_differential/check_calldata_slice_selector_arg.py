"""`bytesN(<calldata bytes slice>)` as a typed external call argument, source EVM vs compiled model.

The fixture (`CalldataSliceSelectorArgSequence.sol`) passes `bytes4(data[a:b])` to an
interface `view` call: through a modifier that hands `msg.data` (an inlined `_msgData()`
helper) to an internal check's `bytes calldata` parameter (named arguments, `[0:4]`), with
parameter bounds over `msg.data` and over a root `bytes calldata` parameter, and beside a
state-writing and a reverting sibling argument, before and after the slice. solc takes the
first four bytes of the slice, left-aligned and zero-padded when it is shorter, and reverts
with empty data when `start > end` or `end > length`, at the argument's position.

The policies are real contracts: one allows, one denies, one reverts with its whole
calldata (so the encoded arguments reach the observed revert data byte for byte), and two
allow exactly one selector word; plus an account without code. Every call runs on solc's
bytecode (A) and on the Verity-compiled model (C) from the same deployments, comparing
status, return / revert data, events and storage. Denote (B) is not run: its external call
environment has no program for these policies. A divergence is shrunk to a deletion-minimal
sequence. solc's answer is pinned for the echoing policy, so agreement is never vacuous.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture
with the modifier's slice moved by one byte (`bytes4(data[1:5])`), which must diverge.
"""
import argparse
import copy
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_selector_responder import address, roots
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import shrink_sequence, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/CalldataSliceSelectorArgSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/CalldataSliceSelectorArgSequenceModel.lean')
CONTRACT = 'CalldataSliceSelectorArgFixture'
POLICY = 'CalldataSliceSelectorPolicy'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
EMPTY = '0x' + '00' * 19 + '77'


def replay_two_routes(transactions, adapters):
    """`replay_three_routes` for source EVM and compiled model only (unaligned calldata)."""
    ids = [tx['id'] for tx in transactions]
    discovery = {route: adapters[route](copy.deepcopy(transactions), [[] for _ in ids])
                 for route in adapters}
    plans, cumulative = [], set()
    for index in range(len(ids)):
        for route in adapters:
            touched, storage = validate_observation(discovery[route][index])
            cumulative.update(touched)
            cumulative.update(storage)
        plans.append([list(key) for key in sorted(cumulative)])
    traces = {route: adapters[route](copy.deepcopy(transactions), copy.deepcopy(plans))
              for route in adapters}
    divergences = []
    for index, ident in enumerate(ids):
        rows = [traces[route][index] for route in adapters]
        if any(row['id'] != ident for row in rows):
            raise HarnessError('adapter transaction identity mismatch')
        parsed = [validate_observation(row) for row in rows]
        keys = sorted(set().union(*(storage.keys() for _, storage in parsed)))
        values = [tuple(storage.get(key) for key in keys) for _, storage in parsed]
        mismatch = [key for key in ('status', 'data', 'events') if rows[0][key] != rows[1][key]]
        if values[0] != values[1]:
            mismatch.append('storage')
        if mismatch:
            divergences.append({'id': ident, 'index': index, 'signature': tuple(mismatch),
                                **dict(zip(adapters, copy.deepcopy(rows)))})
    return {'observations': traces, 'divergences': divergences}


def selector(signature):
    return keccak(text=signature)[:4]


def policies():
    """(mode, expected word) of each deployed policy, in deployment order."""
    bump = int.from_bytes(selector('bump(uint256)') + bytes(28), 'big')
    return [(0, 0), (1, 0), (2, 0), (3, bump), (3, 0)]


def transactions_for(count, seed, target, accounts):
    rng = random.Random(seed)
    calls = []

    def add(signature, types=(), values=(), extra=b''):
        index = len(calls)
        data = selector(signature) + encode(list(types), list(values)) + extra
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': SENDER, 'target': target, 'data': '0x' + data.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(accounts) + 2 + index})

    three = ['uint256', 'uint256', 'uint256']
    # Bounds over `msg.data` (68 bytes for `window`): in range, short, empty, at and past
    # the end, reversed, and near 2^256.
    bounds = [(0, 4), (1, 5), (0, 2), (2, 4), (4, 4), (66, 68), (98, 100), (100, 100),
              (0, 100), (0, 101), (101, 101), (5, 4), (2**256 - 1, 2**256 - 1), (3, 2**255)]
    for policy in [*accounts, EMPTY]:
        add('setPolicy(address)', ['address'], [policy])
        add('bump(uint256)', ['uint256'], [len(calls)])
        add('bump(uint256)', ['uint256'], [3], extra=bytes(range(1, 8)))
        add('ping()')
        add('ping()', extra=b'\xff' * 3)
        add('window(uint256,uint256)', ['uint256', 'uint256'], [0, 4])
        add('window(uint256,uint256)', ['uint256', 'uint256'], [1, 3])
        add('window(uint256,uint256)', ['uint256', 'uint256'], [60, 68])
        add('window(uint256,uint256)', ['uint256', 'uint256'], [60, 69])
        add('direct(uint256)', ['uint256'], [0])
        add('direct(uint256)', ['uint256'], [34])
        add('direct(uint256)', ['uint256'], [36])
        add('direct(uint256)', ['uint256'], [37])
        for payload, start in ((bytes.fromhex('a1b2c3d4e5'), 0), (bytes.fromhex('a1b2c3d4e5'), 3),
                               (bytes.fromhex('a1b2c3d4e5'), 5), (bytes.fromhex('a1b2c3d4e5'), 6),
                               (b'', 0), (bytes(range(40)), 33)):
            add('param(bytes,uint256)', ['bytes', 'uint256'], [payload, start])
        for name in ('writeBefore', 'writeAfter', 'revertBefore', 'revertAfter'):
            for v in (0, 2):
                for start, end in ((0, 4), (99, 100), (0, 101), (5, 4)):
                    add(f'{name}(uint256,uint256,uint256)', three, [v, start, end])
        add('read()')
    for start, end in bounds:
        add('window(uint256,uint256)', ['uint256', 'uint256'], [start, end])
    while len(calls) < count:
        choice = rng.randrange(9)
        if choice == 0:
            add('setPolicy(address)', ['address'], [rng.choice([*accounts, EMPTY])])
        elif choice == 1:
            add('bump(uint256)', ['uint256'], [rng.getrandbits(8)],
                extra=rng.randbytes(rng.randrange(0, 40)))
        elif choice == 2:
            add('ping()', extra=rng.randbytes(rng.randrange(0, 6)))
        elif choice == 3:
            add('window(uint256,uint256)', ['uint256', 'uint256'], list(rng.choice(bounds)))
        elif choice == 4:
            add('direct(uint256)', ['uint256'], [rng.randrange(0, 40)])
        elif choice == 5:
            payload = rng.randbytes(rng.randrange(0, 40))
            add('param(bytes,uint256)', ['bytes', 'uint256'],
                [payload, rng.randrange(0, len(payload) + 2)])
        elif choice == 6:
            name = rng.choice(('writeBefore', 'writeAfter', 'revertBefore', 'revertAfter'))
            start = rng.randrange(0, 104)
            add(f'{name}(uint256,uint256,uint256)', three,
                [rng.choice([0, 1, 9]), start, (start + rng.randrange(-2, 8)) % 2**256])
        else:
            add('read()')
    return calls


MUTANT = ('selector: bytes4(data[0:4])', 'selector: bytes4(data[1:5])')


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=False):
    """Run one compiler; returns (exit code, report)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               'viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'osaka', 'viaIR': True,
                'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}
    contracts = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol']
    compiled = contracts[CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = roots(template)
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    if negative_control:
        if source.count(MUTANT[0]) != 1:
            raise HarnessError('nonunique negative-control mutation site')
        mutant = source.replace(*MUTANT)
        compiled_code = '0x' + solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': mutant}},
            'settings': {**settings, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT][
            'evm']['bytecode']['object']
    policy_code = contracts[POLICY]['evm']['bytecode']['object']
    deployed = ['0x' + policy_code + encode(['uint256', 'bytes32'], [mode, word.to_bytes(32, 'big')]).hex()
                for mode, word in policies()]
    target = address(0)
    accounts = [address(i + 1) for i in range(len(deployed))]
    calls = transactions_for(transactions, seed, target, accounts)
    write_json(directory / 'transactions.json', calls)
    adapters = {'source': EVM(directory / 'A', [source_code, *deployed]),
                'compiled': EVM(directory / 'C', [compiled_code, *deployed])}
    result = replay_two_routes(calls, adapters)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions, 'accounts': accounts,
              'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (1 if result['divergences'] else 0), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_two_routes(txs, adapters)['divergences'],
                                  max_attempts=max(2, shrink_attempts))
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    pin(calls, result['observations']['source'], target, accounts)
    return 0, report


def pin(calls, rows, target, accounts):
    """solc's answer for `bump` under the echoing policy: the staticcall's calldata, with the
    calling function's selector as the `bytes4` word; and both outcomes are exercised."""
    echo = accounts[[mode for mode, _ in policies()].index(2)]
    policy = None
    seen = set()
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        data = bytes.fromhex(tx['data'][2:])
        if tx['function'] == 'setPolicy':
            policy = '0x' + data[16:36].hex()
        elif tx['function'] == 'bump' and policy == echo:
            want = (selector('canCall(address,address,bytes4)') +
                    encode(['address', 'address', 'bytes4'], [SENDER, target, data[:4]]))
            if row['status'] != 'revert' or row['data'] != '0x' + want.hex():
                raise HarnessError(f'transaction {tx["id"]}: solc did not echo the policy calldata: {row}')
    if seen != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=320)
    parser.add_argument('--seed', type=int, default=4004)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='calldata-slice-selector-arg-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'calldata slice selector negative control did not diverge: {output}')
        print(f'calldata slice selector negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'calldata slice selector argument divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'bytesN(calldata slice) as a typed external call argument: source EVM / compiled model'})
    print(f'calldata slice selector argument A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
