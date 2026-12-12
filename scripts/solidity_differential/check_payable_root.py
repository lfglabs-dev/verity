"""Payable roots and `receive()`, source EVM vs compiled model.

The fixture (`PayableRootSequence.sol`) has payable roots that read `msg.value` (`deposit`:
a zero-value check, storage, an event, a return value), an empty payable root (`tip`), a
payable relay that forwards `msg.value` with a low-level call (`relay`), nonpayable and view
roots (`setGate`, `poke`, `creditOf`, `totalReceived`) and a `receive()` that admits only the
configured gate (any sender while the gate is zero) and records the value.

solc (0.8.34 and 0.8.35, via-IR): a nonpayable root reverts with empty data on a non-zero
`msg.value` before decoding its arguments; a payable root accepts any value; empty calldata
runs `receive()` whatever the value; calldata of one to three bytes, or an unknown selector,
reverts with empty data (there is no `fallback`). The transactions send 0, 1, small, large
(`10**30`, `2**127 - 1`: anvil refuses values from `2**128` on) values from three senders, with valid calldata, empty calldata, short
calldata and unknown selectors; the senders are funded with `anvil_setBalance`. The relay
target is a real contract that accepts and echoes, or refuses with `Refused(value)`. Each
successful transaction also records the native balances of the fixture and both targets (a
sentinel event appended to the observation, never emitted by either route), so the value
each route keeps or forwards is compared, not only its effects in storage.

Every transaction runs on solc's bytecode (A) and on the Verity-compiled model (C) from the
same deployments, comparing status, return / revert data, events, storage and balances. Denote
(B) is not run: its sequence runner rejects transactions with a value (`model adapter does not
yet account for value transfers`). A divergence is shrunk to a deletion-minimal sequence.
solc's answers are pinned (value to a nonpayable root, accepted value to each payable root,
receive from the gate and from a refused sender, short calldata), so agreement is never
vacuous.

`--negative-control payable` replaces the compiled route with solc's own bytecode for the
fixture with `tip` made nonpayable; `--negative-control receive` drops the gate check of
`receive()`. Both must diverge.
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
from .check_calldata_slice_selector_arg import replay_two_routes
from .check_selector_responder import address, roots
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import shrink_sequence, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/PayableRootSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/PayableRootSequenceModel.lean')
CONTRACT = 'PayableRootFixture'
TARGET = 'PayableRootTarget'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
# anvil's first three unlocked accounts; the first deploys.
SENDERS = ['0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266',
           '0x70997970c51812dc3a010c7d01b50e0d17dc79c8',
           '0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc']
SENTINEL = '0x' + '00' * 18 + 'ba1a'
ZERO = '0x' + '00' * 20
MODES = (0, 1)  # accept + echo, revert Refused(value)
MUTANTS = {
    'payable': ('function tip() external payable {}', 'function tip() external {}'),
    'receive': ('require(gate == address(0) || sender == gate, OnlyGate({sender: sender}));',
                'require(true, OnlyGate({sender: sender}));'),
}
FUNDING = 2 ** 200
# anvil refuses to send a value of 2**128 wei or more (`Insufficient funds`), whatever the
# balance, so the largest value sent is just below that.
LARGE = 2 ** 127 - 1
PAYABLE = {'deposit', 'tip', 'relay', 'receive'}
NONPAYABLE = {'setGate', 'poke', 'creditOf', 'totalReceived'}


def selector(signature):
    return keccak(text=signature)[:4]


def balance_observer(watched):
    def observe(node, result, ident, slots):
        row = node.observe(result, ident, slots)
        if row['status'] == 'ok':
            block = result['receipt']['blockNumber']
            words = b''.join(int(node.rpc('eth_getBalance', account, block), 16).to_bytes(32, 'big')
                             for account in watched)
            row['events'].append({'address': SENTINEL, 'topics': [], 'data': '0x' + words.hex()})
            validate_observation(row)
        return row
    return observe


def transactions_for(count, seed, fixture, targets):
    rng = random.Random(seed)
    calls = []

    def add(function, data, value=0, sender=SENDERS[0]):
        index = len(calls)
        calls.append({'id': str(index), 'function': function, 'sender': sender,
                      'target': fixture, 'data': '0x' + data.hex(), 'value': hex(value),
                      'timestamp': 1000000100 + index, 'blockNumber': len(targets) + 2 + index})

    def call(signature, types=(), values=(), value=0, sender=SENDERS[0]):
        add(signature[:signature.index('(')], selector(signature) + encode(list(types), list(values)),
            value, sender)

    def raw(data, value=0, sender=SENDERS[0]):
        add('receive' if not data else 'raw', data, value, sender)

    values = (0, 1, 13, 10 ** 30, LARGE)
    # Every root and the receive path with each value, the gate unset.
    for v in values:
        call('deposit(address)', ['address'], [SENDERS[1]], v)
        call('tip()', value=v)
        for t in [*targets, ZERO]:
            call('relay(address,bytes)', ['address', 'bytes'], [t, bytes(range(5))], v)
        call('setGate(address)', ['address'], [ZERO], v)
        call('poke()', value=v)
        call('creditOf(address)', ['address'], [SENDERS[1]], v)
        call('totalReceived()', value=v)
        raw(b'', v, SENDERS[2])
        raw(b'\x01', v)
        raw(bytes(range(3)), v)
        raw(selector('nothing()'), v)
        raw(selector('nothing()') + bytes(40), v)
    # The gate set: receive from the gate and from refused senders.
    call('setGate(address)', ['address'], [SENDERS[1]])
    for v in values:
        for s in SENDERS:
            raw(b'', v, s)
    call('setGate(address)', ['address'], [SENDERS[0]])
    for v in (0, 7):
        for s in SENDERS:
            raw(b'', v, s)
    call('creditOf(address)', ['address'], [SENDERS[1]])
    call('totalReceived()')
    while len(calls) < count:
        choice = rng.randrange(10)
        v = rng.choice([0, 0, 1, rng.getrandbits(16), 10 ** 30, rng.getrandbits(127)])
        s = rng.choice(SENDERS)
        if choice == 0:
            call('deposit(address)', ['address'], [rng.choice(SENDERS)], v, s)
        elif choice == 1:
            call('tip()', value=v, sender=s)
        elif choice == 2:
            payload = rng.choice([b'', bytes(range(4)), rng.randbytes(rng.randrange(0, 70))])
            call('relay(address,bytes)', ['address', 'bytes'],
                 [rng.choice([*targets, ZERO, SENDERS[2]]), payload], v, s)
        elif choice == 3:
            call('setGate(address)', ['address'], [rng.choice([ZERO, *SENDERS])],
                 rng.choice([0, 0, 0, v]), s)
        elif choice == 4:
            call('poke()', value=rng.choice([0, 0, v]), sender=s)
        elif choice == 5:
            if rng.random() < 0.5:
                call('creditOf(address)', ['address'], [rng.choice(SENDERS)], rng.choice([0, 0, v]), s)
            else:
                call('totalReceived()', value=rng.choice([0, 0, v]), sender=s)
        elif choice in (6, 7):
            raw(b'', v, s)
        elif choice == 8:
            raw(rng.randbytes(rng.randrange(1, 4)), v, s)
        else:
            raw(rng.randbytes(rng.randrange(4, 40)), v, s)
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=None):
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
    # `receive()` has no selector: the model dispatches it on empty calldata.
    listed = roots(template)
    if 'receive()' not in listed:
        raise HarnessError('the model driver must import receive()')
    functions = [f for f in listed if f != 'receive()']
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
        before, after = MUTANTS[negative_control]
        if source.count(before) != 1:
            raise HarnessError('nonunique negative-control mutation site')
        compiled_code = '0x' + solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source.replace(before, after)}},
            'settings': {**settings, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT][
            'evm']['bytecode']['object']
    target_code = contracts[TARGET]['evm']['bytecode']['object']
    deployed = ['0x' + target_code + encode(['uint256'], [mode]).hex() for mode in MODES]
    fixture = address(0)
    targets = [address(i + 1) for i in range(len(deployed))]
    calls = transactions_for(transactions, seed, fixture, targets)
    write_json(directory / 'transactions.json', calls)
    observer = balance_observer([fixture, *targets])
    funding = [(s, FUNDING) for s in SENDERS]
    adapters = {'source': EVM(directory / 'A', [source_code, *deployed], observer=observer,
                              initial_balances=funding),
                'compiled': EVM(directory / 'C', [compiled_code, *deployed], observer=observer,
                                initial_balances=funding)}
    result = replay_two_routes(calls, adapters)
    report = {'seed': seed, 'solc': solc_version, 'functions': listed, 'targets': targets,
              'negativeControl': negative_control,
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
    report['pinned'] = pin(calls, result['observations']['source'])
    write_json(directory / 'campaign.json', report)
    return 0, report


def pin(calls, rows):
    """solc's answers: a value sent to a nonpayable root reverts with empty data; each payable
    root accepts a non-zero value; empty calldata runs `receive()` (accepting from the gate,
    `OnlyGate(sender)` from another sender); short calldata and unknown selectors revert with
    empty data."""
    only_gate = selector('OnlyGate(address)')
    pinned = {'nonpayable-value': 0, 'payable-value': set(), 'receive-ok': 0,
              'receive-refused': 0, 'no-fallback': 0}
    for tx, row in zip(calls, rows):
        value = int(tx['value'], 16)
        f = tx['function']
        if f in NONPAYABLE and value:
            if row['status'] != 'revert' or row['data'] != '0x':
                raise HarnessError(f'transaction {tx["id"]}: solc accepted a value in {f}: {row}')
            pinned['nonpayable-value'] += 1
        elif f in PAYABLE and f != 'receive' and value and row['status'] == 'ok':
            pinned['payable-value'].add(f)
        elif f == 'receive':
            if row['status'] == 'ok':
                if not any(e['address'] != SENTINEL for e in row['events']):
                    raise HarnessError(f'transaction {tx["id"]}: receive emitted nothing: {row}')
                pinned['receive-ok'] += 1
            else:
                if not row['data'].startswith('0x' + only_gate.hex()):
                    raise HarnessError(f'transaction {tx["id"]}: receive refused without OnlyGate: {row}')
                pinned['receive-refused'] += 1
        elif f == 'raw':
            if row['status'] != 'revert' or row['data'] != '0x':
                raise HarnessError(f'transaction {tx["id"]}: unmatched calldata did not revert empty: {row}')
            pinned['no-fallback'] += 1
    if (pinned['payable-value'] != {'deposit', 'tip', 'relay'} or
            not all(pinned[k] for k in ('nonpayable-value', 'receive-ok', 'receive-refused', 'no-fallback'))):
        raise HarnessError(f'campaign must exercise every pinned case: {pinned}')
    pinned['payable-value'] = sorted(pinned['payable-value'])
    return pinned


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=400)
    parser.add_argument('--seed', type=int, default=5233)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', nargs='?', const='payable', choices=sorted(MUTANTS))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='payable-root-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, report = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                            args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'payable root negative control ({args.negative_control}) did not diverge: {output}')
        print(f'payable root negative control ({args.negative_control}) diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'payable root divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pinned': report['pinned'],
        'scope': 'payable roots and receive(): source EVM / compiled model'})
    print(f'payable root A/C agree ({args.solc}): {output} {report["pinned"]}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
