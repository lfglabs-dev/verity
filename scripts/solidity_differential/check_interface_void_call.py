"""Imported typed external calls without return values through source EVM, Denote and compiled model.

The fixture calls `nonpayable` and `payable` interface functions that return nothing,
as whole expression statements, with scalar, `enum`, `msg.data`, calldata-bytes and
empty argument lists, and one `nonpayable` function with a `bytes32` result and an
`enum` argument (return data expected: no code check, a no-data revert on short
return data). solc reverts with no data when the target has no code, forwards a
failed call's complete return data and ignores a successful call's return data,
whatever its length or contents. An inline `Kind(raw)` conversion as a whole argument
(void and with a result) converts at the argument's position, left to right beside
checked arithmetic and an increment, and panics with 0x21 out of range before the code
check; `address payable` parameters (a root parameter and a `payable(a)` conversion)
encode as `address` words. The responders record the first four calldata words,
selector included, so a wrong selector or enum word diverges. `try` of the same calls with a catch-all clause, as the
last interaction (nothing after it reads or writes storage), runs the success clause on
any successful call (no return data is decoded), the catch clause on a failed call (its
effects rolled back) and reverts uncaught with no data when the target has no code.
The A/B/C sequence reuses the Yul memory call campaign: the recording responders
(every response shape, success and failure, calldata size and first four words
recorded in storage), one account without code and the sender EOA. A divergence is
shrunk to a deletion-minimal sequence.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .check_yul_memory_call import (EMPTY, RESPONDERS, SETTINGS, SENDER, address, campaign,
                                    roots)
from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/InterfaceVoidCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/InterfaceVoidCallSequenceModel.lean')
CONTRACT = 'InterfaceVoidCallFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "InterfaceVoidCallSequence.sol"'


def transactions_for(count, seed, caller, responders):
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        encoded = encode(types, values)
        # The model's argument words are the calldata words after the selector, tails included.
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    def add_raw(function, words):
        # Hand-built calldata: argument words the ABI encoder would not produce.
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        data = b''.join(w.to_bytes(32, 'big') for w in words)
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + data.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    def payload():
        return rng.choice([b'', b'\x01', bytes(31), bytes(range(32)), bytes(range(33)),
                           rng.randbytes(rng.randrange(1, 100))])

    # Every target through every call shape, then random calls.
    for index, target in enumerate(targets):
        add('ping(address,uint256)', ['address', 'uint256'], [target, 7 + index])
        add('relay(address)', ['address'], [target])
        add('relayData(address,bytes)', ['address', 'bytes'], [target, bytes(range(index + 30))])
        add('poke(address)', ['address'], [target])
        add('fund(address,uint128)', ['address', 'uint128'], [target, 2 ** 128 - 1 - index])
        add('signal(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, index % 2])
        add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, (index + 1) % 2])
        add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, index % 2])
        add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, (index + 1) % 2])
        add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
            [target, index % 2, index])
        add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
            [target, (index + 1) % 2, 3 * index])
        add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'],
            [target, bytes(range(index + 5)), index % 2])
        add('notifyFlag(address,address)', ['address', 'address'], [target, targets[-1 - index]])
        add('payTo(address,address)', ['address', 'address'], [target, targets[-1 - index]])
        add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, targets[index - 1], index % 2])
        add('tryPing(address,uint256)', ['address', 'uint256'], [target, 11 + index])
        add('tryCast(address,uint8)', ['address', 'uint8'], [target, (index + 1) % 2])
        add('tryRelay(address,bytes)', ['address', 'bytes'], [target, bytes(range(index + 3))])
        add('tryPoke(address,bool)', ['address', 'bool'], [target, False])
        add('tryPoke(address,bool)', ['address', 'bool'], [target, True])
    # An out-of-range ordinal panics (0x21) before the call.
    add('signal(address,address,uint8)', ['address', 'address', 'uint8'], [targets[0], SENDER, 2])
    add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
        [targets[0], SENDER, 255])
    # Inline conversions out of range panic (0x21) before the call, also towards an
    # account without code, and roll back the write before the call.
    for target in (targets[0], EMPTY):
        add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'], [target, SENDER, 2])
        add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, 255])
        add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'], [target, SENDER, 2])
    # `lastAmount` is near 2^128 (set by `fund`): the first failing argument decides.
    huge = 2 ** 256 - 1
    add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 2, huge])
    add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 1, huge])
    add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 2, huge])
    add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[1], 2, 0])
    # A dirty `address payable` root parameter: the ABI decoder reverts with no data.
    add_raw('payTo(address,address)', [int(targets[0], 16), (1 << 160) | int(SENDER, 16)])
    add_raw('payToWord(address,address,uint8)', [int(targets[0], 16), 1 << 255, 0])
    add('tryCast(address,uint8)', ['address', 'uint8'], [targets[0], 2])
    add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'], [targets[0], bytes(40), 2])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(19)
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), rng.getrandbits(256)])
        if choice == 0:
            add('ping(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 1:
            add('relay(address)', ['address'], [target])
        elif choice == 2:
            add('relayData(address,bytes)', ['address', 'bytes'], [target, payload()])
        elif choice == 3:
            add('poke(address)', ['address'], [target])
        elif choice == 4:
            add('fund(address,uint128)', ['address', 'uint128'], [target, amount % 2 ** 128])
        elif choice == 6:
            add('signal(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 1, 2, 255])])
        elif choice == 7:
            add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 0, 1, 2, 255])])
        elif choice == 11:
            add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 1, 2, 255])])
        elif choice == 12:
            add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 0, 1, 2, 255])])
        elif choice == 13:
            add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
                [target, rng.choice([0, 1, 2]), rng.choice([0, amount, huge])])
        elif choice == 14:
            add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
                [target, rng.choice([0, 1, 2]), rng.choice([0, amount, huge])])
        elif choice == 15:
            add('payTo(address,address)', ['address', 'address'], [target, rng.choice(targets)])
        elif choice == 16:
            add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 2])])
        elif choice == 17:
            add('tryCast(address,uint8)', ['address', 'uint8'], [target, rng.choice([0, 1, 2, 255])])
        elif choice == 18:
            add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'],
                [target, payload(), rng.choice([0, 1, 2, 255])])
        elif choice == 8:
            add('tryPing(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 9:
            add('tryRelay(address,bytes)', ['address', 'bytes'], [target, payload()])
        elif choice == 10:
            add('tryPoke(address,bool)', ['address', 'bool'], [target, rng.random() < 0.5])
        else:
            add('read()', [], [])
    return calls


# `--part flag`: the read-only-oracle half of `notifyFlag`. The ordinary recording responder
# cannot play the oracle role — its fallback writes storage, which a `STATICCALL` forbids — and a
# codeless account returns no word, so every pair reverted. These oracles answer a `staticcall`
# with a configured word and touch nothing; the sinks are the ordinary recording responders, so a
# successful relay records the flag in the sink's slot 6 (calldata word 1).
FLAG_ORACLE = Path('Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol')
FLAG_SINK = Path('Contracts/SolidityImportSmoke/ExternalCodeAndLowLevelCallResponder.sol')
FLAG_EMPTY = '0x' + '00' * 19 + '77'
# (word, failed, length, mask): true, false, and a failed staticcall (the reverting oracle).
FLAG_ORACLES = [(1, False, 32, 0), (0, False, 32, 0), (0, True, 0, 0)]
ORACLE_TRUE, ORACLE_FALSE, ORACLE_REVERTING = 0, 1, 2
FLAG_SINKS = 2
FLAG_SINK_PARAMETERS = (0, False, 0)


def flag_transactions(count, seed, caller, oracles, sinks):
    """Transactions plus the assertion each one carries.

    At 40 transactions the plan is 12 successful relays, 20 expected reverts and 8 reads: every
    sink against every oracle, a codeless sink, and a shuffled tail with those exact counts, so a
    green run states the coverage instead of leaving it to the seed. A successful relay must leave
    the sink's recorded calldata in slots 3..8; a reverting oracle and a codeless sink must revert
    with no committed change.
    """
    if count != 40:
        raise HarnessError('the flag plan is defined for exactly 40 transactions')
    rng = random.Random(seed)
    calls, expectations = [], []

    def add(function, types, values, expect):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(oracles) + len(sinks) + 2 + index})
        expectations.append(expect)

    def relay(sink, oracle, expect):
        add('notifyFlag(address,address)', ['address', 'address'], [sink, oracle], expect)

    def success(sink, flag):
        return {'kind': 'flag', 'sink': sink, 'word': 1 if flag else 0}

    # Deterministic prefix: both sinks against true and false, each against the reverting oracle,
    # and a codeless sink after a valid oracle.
    for sink in sinks:
        for index, oracle in enumerate(oracles):
            if index == ORACLE_REVERTING:
                relay(sink, oracle, {'kind': 'revert', 'why': 'reverting-oracle'})
            else:
                relay(sink, oracle, success(sink, index == ORACLE_TRUE))
        relay(FLAG_EMPTY, oracles[ORACLE_TRUE], {'kind': 'revert', 'why': 'codeless-sink'})
        add('read()', [], [], None)
    # Tail: 8 successes, 16 reverts and 6 reads, order shuffled by the seed.
    tail = ([('success', i) for i in range(8)] + [('revert', i) for i in range(16)] +
            [('read', i) for i in range(6)])
    rng.shuffle(tail)
    for kind, index in tail:
        if kind == 'success':
            sink = sinks[index % len(sinks)]
            relay(sink, oracles[ORACLE_TRUE if index % 2 == 0 else ORACLE_FALSE],
                  success(sink, index % 2 == 0))
        elif kind == 'revert':
            if index % 2 == 0:
                relay(sinks[index % len(sinks)], oracles[ORACLE_REVERTING],
                      {'kind': 'revert', 'why': 'reverting-oracle'})
            else:
                relay(FLAG_EMPTY, oracles[ORACLE_TRUE], {'kind': 'revert', 'why': 'codeless-sink'})
        else:
            add('read()', [], [], None)
    if len(calls) != count:
        raise HarnessError('flag plan length mismatch')
    return calls, expectations


def flag_campaign(directory, source, template, transactions, seed, shrink_attempts, pipeline,
                  solc=SOLC):
    """One imported `notifyFlag` variant against a read-only oracle and a recording sink.

    Returns `(exit code, report)`. The report carries the per-transaction assertion each call was
    checked against, so a green run states what was observed rather than only that three routes
    agreed.
    """
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    (directory / 'Sequence.sol').write_text(source)
    if pipeline == 'legacy':
        template = template.replace('viaIR := true', 'viaIR := false')
        if 'viaIR := false' not in template:
            raise HarnessError('legacy pipeline needs a viaIR switch in the model driver')
    if template.count(ANCHOR) != 1:
        raise HarnessError('nonunique imported interface void call source anchor')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"'))
    settings = {**SETTINGS, 'viaIR': pipeline == 'via-ir'}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source},
                    FLAG_ORACLE.name: {'content': (root / FLAG_ORACLE).read_text()},
                    FLAG_SINK.name: {'content': (root / FLAG_SINK).read_text()}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    oracle_bytecode = compiled[FLAG_ORACLE.name]['WordStaticOracle']['evm']['bytecode']['object']
    sink_bytecode = compiled[FLAG_SINK.name]['RecordingCallResponder']['evm']['bytecode']['object']
    # The model needs the deployed runtime code: the responder answers calls, but `EXTCODESIZE`
    # at the void-call guard reads `accountCode`, so without it a deployed sink looks codeless and
    # the relay reverts in Denote while both EVM routes succeed.
    oracle_runtime = compiled[FLAG_ORACLE.name]['WordStaticOracle']['evm']['deployedBytecode']['object']
    sink_runtime = compiled[FLAG_SINK.name]['RecordingCallResponder']['evm']['deployedBytecode']['object']
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(FLAG_ORACLES) + FLAG_SINKS)]
    oracles = ['0x' + oracle_bytecode + encode(['uint256', 'bool', 'uint256', 'uint256'],
                                               list(p)).hex() for p in FLAG_ORACLES]
    sinks = ['0x' + sink_bytecode + encode(['uint256', 'bool', 'uint256'],
                                           list(FLAG_SINK_PARAMETERS)).hex()
             for _ in range(FLAG_SINKS)]
    oracle_accounts = accounts[:len(FLAG_ORACLES)]
    sink_accounts = accounts[len(FLAG_ORACLES):]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, parameters in zip(oracle_accounts, FLAG_ORACLES, strict=True)
               for slot, value in enumerate(parameters)]
    calls, expectations = flag_transactions(transactions, seed, caller, oracle_accounts, sink_accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'flag-sink-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': [str(int(FLAG_EMPTY, 16))],
                   # The reverting oracle is configured by its own list, not as a read-only
                   # oracle, so its `flag()` fails instead of answering a word.
                   'oracles': [{'address': str(int(a, 16)), 'word': str(p[0])}
                               for a, p in zip(oracle_accounts, FLAG_ORACLES, strict=True)
                               if a != oracle_accounts[ORACLE_REVERTING]],
                   'revertingOracles': [str(int(oracle_accounts[ORACLE_REVERTING], 16))],
                   'sinks': [str(int(a, 16)) for a in sink_accounts],
                   'gas': '1000000'}
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *oracles, *sinks], initial),
        'model': Denote(directory / 'B', driver, caller, initial, byte_call_environment=environment,
                        account_code=[(a, '0x' + oracle_runtime) for a in oracle_accounts] +
                                     [(a, '0x' + sink_runtime) for a in sink_accounts]),
        'compiled': EVM(directory / 'C', [caller_c, *oracles, *sinks], initial)}
    result = replay_three_routes(calls, adapters)
    report = {'pipeline': pipeline, 'transactions': calls,
              'expectations': expectations, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'oracles': [[str(v) for v in p] for p in FLAG_ORACLES],
              'sinks': [str(int(a, 16)) for a in sink_accounts], 'empty': FLAG_EMPTY,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    tallies = check_flag_observations(result['observations'], calls, expectations,
                                       sink_accounts)
    report['tallies'] = tallies
    write_json(directory / 'campaign.json', report)
    return 0, report


def _flag_chunks(sender, flag):
    """The four 32-byte chunks a recording sink stores: `selector || abi.encode(sender, flag)`."""
    data = keccak(text='setFlag(address,bool)')[:4] + encode(['address', 'bool'],
                                                              [sender, bool(flag)])
    return [data[index:index + 32].ljust(32, b'\x00').hex() for index in range(0, 128, 32)]


def _observed(storage):
    """`validate_observation` returns hex keys and values; compare as integers."""
    def number(value):
        return int(value, 16) if isinstance(value, str) else int(value)
    return {(number(owner), number(slot)): number(value) for (owner, slot), value in storage.items()}


def check_flag_observations(observations, calls, expectations, sinks):
    """Assert what each relay did on every route, not just that the routes agree.

    A successful relay must leave the recording sink's counter incremented and its recorded
    calldata in slots 4..8. A reverting oracle and a codeless sink must revert with no data, no
    logs and no committed caller or sink change. Returns the per-route tallies.
    """
    caller = int(calls[0]['target'], 16)
    sink_accounts = [int(sink, 16) for sink in sinks]
    tallies = {}
    for route, rows in observations.items():
        counts = {sink: 0 for sink in sink_accounts}
        committed = {}
        tally = {'success': 0, 'revert': 0, 'read': 0}
        for row, call, expect in zip(rows, calls, expectations):
            _, storage = validate_observation(row)
            values = _observed(storage)
            if expect is None:
                tally['read'] += 1
                if row['status'] != 'ok':
                    raise HarnessError(f'{route}: read {call["id"]} expected success')
                continue
            if expect['kind'] == 'revert':
                if row['status'] != 'revert':
                    raise HarnessError(f'{route}: {expect["why"]} {call["id"]} expected a revert')
                if row['data'] != '0x':
                    raise HarnessError(f'{route}: {expect["why"]} {call["id"]} returned data')
                if row['events']:
                    raise HarnessError(f'{route}: {expect["why"]} {call["id"]} logged an event')
                for key, value in committed.items():
                    if values.get(key, 0) != value:
                        raise HarnessError(f'{route}: {expect["why"]} {call["id"]} changed {key}')
                for key, value in values.items():
                    # Only the caller and the sinks must be unchanged: the oracle's own
                    # constructor-seeded slots are expected to be visible and nonzero.
                    if value and key[0] in (caller, *sink_accounts) and key not in committed:
                        raise HarnessError(
                            f'{route}: {expect["why"]} {call["id"]} committed {key} = {value}')
                tally['revert'] += 1
                continue
            sink = int(expect['sink'], 16)
            if row['status'] != 'ok':
                raise HarnessError(f'{route}: relay {call["id"]} expected success')
            counts[sink] += 1
            expected = {3: counts[sink], 4: 68}
            for offset, chunk in enumerate(_flag_chunks(SENDER, expect['word'])):
                expected[5 + offset] = int(chunk, 16)
            for slot, want in expected.items():
                got = values.get((sink, slot), 0)
                if got != want:
                    raise HarnessError(
                        f'{route}: sink {sink} slot {slot} = {got:#x}, expected {want:#x} '
                        f'at {call["id"]}')
            for key, value in values.items():
                if key[0] in (caller, *sink_accounts):
                    committed[key] = value
            tally['success'] += 1
        expected_tally = {'success': 12, 'revert': 20, 'read': 8}
        if tally != expected_tally:
            raise HarnessError(f'{route}: tally {tally}, expected {expected_tally}')
        tallies[route] = tally
    return tallies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=320)
    parser.add_argument('--seed', type=int, default=4219)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--part', choices=('calls', 'flag'), default='calls',
                        help='`calls` runs the void-call campaign; `flag` runs the read-only '
                             'oracle and recording sink relay on both pipelines')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-void-call-', dir='.lake')).resolve())
    if args.part == 'flag':
        # Validate the fixed plan before touching the filesystem, and never reuse or delete a
        # caller-supplied directory: both pipeline runs write fixed subpaths, so a stale tree
        # would be indistinguishable from this run's.
        try:
            flag_transactions(args.transactions, args.seed, '0x' + '00' * 20,
                              ['0x' + '11' * 20, '0x' + '22' * 20, '0x' + '33' * 20],
                              ['0x' + '44' * 20, '0x' + '55' * 20])
        except HarnessError as error:
            parser.error(str(error))
        if args.output is not None and output.exists():
            parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=args.output is None)
    if args.part == 'flag':
        minimum = (len(FLAG_ORACLES) + 2) * FLAG_SINKS + 4
        if args.transactions < minimum:
            parser.error(f'at least {minimum} transactions cover every sink and oracle')
        recorded = {}
        for pipeline in ('via-ir', 'legacy'):
            code, report = flag_campaign(output / pipeline, FIXTURE.read_text(), DRIVER.read_text(),
                                         args.transactions, args.seed, args.shrink_attempts, pipeline)
            if code:
                raise SystemExit(f'interface void call flag divergence ({pipeline}): '
                                 f'{output / pipeline}')
            recorded[pipeline] = report['tallies']
        write_json(output / 'summary.json', {'passed': True, 'part': 'flag',
            'transactions': args.transactions, 'seed': args.seed, 'recorded': recorded,
            'scope': 'read-only oracle and recording sink: the flag observed at the sink on '
                     'success, a reverting oracle and a codeless sink distinguished, '
                     'source EVM / Denote / compiled model, via-IR and legacy'})
        print(f'interface void call flag A/B/C agree: {output} (recorded {recorded})')
        return 0
    minimum = 20 * (len(RESPONDERS) + 2) + 17
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every target and call shape')
    code, _ = campaign(output, FIXTURE.read_text(), DRIVER.read_text(), args.transactions, args.seed,
                       args.shrink_attempts, contract=CONTRACT, anchor=ANCHOR, plan=transactions_for)
    if code:
        raise SystemExit(f'interface void call divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'scope': 'imported typed external calls without return values: '
                                    'source EVM / Denote / compiled model'})
    print(f'interface void call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
