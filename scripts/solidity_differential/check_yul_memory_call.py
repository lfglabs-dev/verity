"""Imported inline-assembly `call` / `staticcall` over memory through source EVM, Denote and compiled model.

The fixture writes calldata into the scratch space (overwriting and restoring the
free-memory pointer and the zero slot), calls with `gas()`, bubbles a failed call's
complete return data, checks empty return data against `extcodesize`, and reads two
`staticcall` return words. Its A/B/C sequence uses the recording call responders
(`ExternalCodeAndLowLevelCallResponder.sol` on the EVM side, `recording-call-responder-v1`
in Denote, which also receives their deployed runtime code), one account without code
and the sender EOA. The responders answer every `call` and fail every `staticcall`,
which writes their storage; both outcomes are compared. A divergence is shrunk to a
deletion-minimal sequence.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import re
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import Anvil, SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/YulMemoryCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulMemoryCallSequenceModel.lean')
VALUE_FIXTURE = Path('Contracts/SolidityImportSmoke/ValueCallSequence.sol')
VALUE_DRIVER = Path('Contracts/SolidityImportSmoke/ValueCallSequenceModel.lean')
VALUE_FREE_FIXTURE = Path('Contracts/SolidityImportSmoke/ValueFreeLowLevelCallSequence.sol')
VALUE_FREE_DRIVER = Path('Contracts/SolidityImportSmoke/ValueFreeLowLevelCallSequenceModel.lean')
ASSIGN_FIXTURE = Path('Contracts/SolidityImportSmoke/LowLevelCallAssignmentSequence.sol')
ASSIGN_DRIVER = Path('Contracts/SolidityImportSmoke/LowLevelCallAssignmentSequenceModel.lean')
RETURNDATA_FIXTURE = Path('Contracts/SolidityImportSmoke/YulReturndataCopySequence.sol')
GUARDED_STATIC_FIXTURE = Path('Contracts/SolidityImportSmoke/GuardedStaticcallScratchSequence.sol')
GUARDED_STATIC_DRIVER = Path('Contracts/SolidityImportSmoke/GuardedStaticcallScratchSequenceModel.lean')
GUARDED_STATIC_ORACLE = Path('test/ByteExternalCall/RawStaticOracle.sol')
GUARDED_STATIC_ORACLES = [(0, False, 0), (0, False, 1), (0, False, 31), (1, False, 31), (0, False, 32), (1, False, 32), (2, False, 32), (1, False, 64), (0, True, 0), (1, True, 32), (1, True, 64)]
# `ping(uint256)` of the assignment fixture: the selector its `delegatecall` roots dispatch to.
PING = keccak(text='ping(uint256)')[:4]
# `noop()` of the assignment fixture: a void self-callee, so the delegatecall returns no data.
NOOP = keccak(text='noop()')[:4]
RESPONDER = Path('Contracts/SolidityImportSmoke/ExternalCodeAndLowLevelCallResponder.sol')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
RECEIVER = '0x' + '00' * 19 + '99'
VALUE_INITIAL_BALANCE = 10_000
# (response word, failed, response length): true/false/empty/short/long success, reverts.
RESPONDERS = [
    (1, False, 32),
    (0, False, 32),
    (0, False, 0),
    (2, False, 32),
    (1, False, 31),
    (1, False, 64),
    (1, True, 4),
    (0, True, 0),
    (1, True, 100),
    (1, False, 1),
]
EMPTY = '0x' + '00' * 19 + '77'
# Offsets of zero-length ranges: in memory, at the 2^32 range limit, past it, and the last word.
EMPTY_RANGE_OFFSETS = [0, 0x80, 2**32, 2**32 + 1, 2**64, 2**256 - 1]
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "YulMemoryCallSequence.sol"'
VALUE_ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ValueCallSequence.sol"'
VALUE_FREE_ANCHOR = ('from "Contracts/SolidityImportSmoke" '
                     'entry "ValueFreeLowLevelCallSequence.sol"')
ASSIGN_ANCHOR = ('from "Contracts/SolidityImportSmoke" '
                'entry "LowLevelCallAssignmentSequence.sol"')


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def roots(template):
    found = re.findall(r'^  function (\w+\([^)]*\))$', template, re.M)
    if not found:
        raise HarnessError('model driver lists no imported roots')
    return found


def transactions_for(count, seed, caller, responders):
    tokens = [*responders, EMPTY]
    accounts = [*tokens, SENDER]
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

    selector = keccak(text='transfer(address,uint256)')[:4]
    # Every account through every call shape, then random calls.
    for account in accounts:
        add('codeSize(address)', ['address'], [account])
    for index, token in enumerate(tokens):
        add('push(address,address,uint256)', ['address', 'address', 'uint256'],
            [token, RECEIVER, 100 + index])
        add('pull(address,address,address,uint256)', ['address', 'address', 'address', 'uint256'],
            [token, SENDER, RECEIVER, 1 + index])
        add('query(address,address,address,bytes4)', ['address', 'address', 'address', 'bytes4'],
            [token, SENDER, RECEIVER, selector])
        # Zero-length ranges at offsets no memory expansion could reach.
        add('emptyRanges(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
            [token, EMPTY_RANGE_OFFSETS[index % len(EMPTY_RANGE_OFFSETS)],
             EMPTY_RANGE_OFFSETS[(index + 1) % len(EMPTY_RANGE_OFFSETS)]])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(6)
        token = rng.choice(tokens)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), rng.getrandbits(256)])
        if choice == 0:
            add('codeSize(address)', ['address'], [rng.choice(accounts)])
        elif choice == 1:
            add('push(address,address,uint256)', ['address', 'address', 'uint256'],
                [token, rng.choice([RECEIVER, SENDER]), amount])
        elif choice == 2:
            add('pull(address,address,address,uint256)', ['address', 'address', 'address', 'uint256'],
                [token, rng.choice([RECEIVER, SENDER]), RECEIVER, amount])
        elif choice == 4:
            add('emptyRanges(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                [token, rng.choice(EMPTY_RANGE_OFFSETS), rng.choice(EMPTY_RANGE_OFFSETS)])
        elif choice == 3:
            add('query(address,address,address,bytes4)', ['address', 'address', 'address', 'bytes4'],
                [token, SENDER, rng.choice([RECEIVER, SENDER]), rng.getrandbits(32).to_bytes(4, 'big')])
        else:
            add('read()', [], [])
    return calls


def value_transactions_for(count, seed, caller, responders):
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    # Cover every responder shape, empty account and sender EOA across funded transfers,
    # zero-value calls, reverts with refunds/bubbling, and underfunded failures.
    for index, target in enumerate(targets):
        add('execute(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
            [target, 10 + index, bytes(range(index + 1))])
        add('sendValue(address,uint256)', ['address', 'uint256'], [target, 5 + index])
        add('forward(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
            [target, index, bytes(range(min(index + 4, 36)))])
        add('probe(address,uint256)', ['address', 'uint256'], [target, 3 + index])
        add('returnDataOnly(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
            [target, index, bytes(range(index % 5))])
        add('sendViaHelper(address,uint256)', ['address', 'uint256'], [target, 7])
        add('sendValueAndLog(address,uint256)', ['address', 'uint256'], [target, 4 + index])
    # Underfunded calls: fail before reaching the target with empty returndata and no debit.
    add('execute(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
        [responders[0], VALUE_INITIAL_BALANCE + 100, b'\x01\x02'])
    add('probe(address,uint256)', ['address', 'uint256'], [responders[0], VALUE_INITIAL_BALANCE + 1])
    add('contractBalance()', [], [])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(8)
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, 25, VALUE_INITIAL_BALANCE + 1])
        payload = rng.choice([b'', b'\xaa', bytes(range(32)), bytes(range(40))])
        if choice == 0:
            add('execute(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
                [target, amount, payload])
        elif choice == 1:
            add('sendValue(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 2:
            add('forward(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
                [target, amount, payload])
        elif choice == 3:
            add('probe(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 4:
            add('returnDataOnly(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
                [target, amount, payload])
        elif choice == 5:
            add('sendViaHelper(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 6:
            add('contractBalance()', [], [])
        else:
            add('read()', [], [])
    return calls


def value_free_transactions_for(count, seed, caller, responders):
    """Every value-free declaration shape against every responder answer: an empty answer, a
    `true` word, a `false` word, a short answer, a non-canonical word, reverts with and without
    data, an account without code and the sender EOA."""
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    payloads = [b'', b'\x01', bytes(range(3)), bytes(range(31)), bytes(range(32)), bytes(range(40))]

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

    # Every target through every declaration shape, cycling the payload shapes, so the whole
    # answer matrix is covered by a deterministic prefix of ~80 transactions; the seeded random
    # calls then widen the calldata.
    for index, target in enumerate(targets):
        shape = payloads[index % len(payloads)]
        add('forward(address,bytes)', ['address', 'bytes'], [target, shape])
        add('delegated(address,bytes)', ['address', 'bytes'], [target, shape])
        add('probe(address,bytes)', ['address', 'bytes'], [target, shape])
        add('remember(address,bytes)', ['address', 'bytes'], [target, shape])
        add('fire(address,bytes)', ['address', 'bytes'],
            [target, payloads[(index + 1) % len(payloads)]])
        add('strictBool(address,address,uint256)', ['address', 'address', 'uint256'],
            [target, SENDER, 7 + index])
        if index % 2 == 0:
            add('pingViaSelector(address,address,uint256)', ['address', 'address', 'uint256'],
                [target, SENDER, 11 + index])
    add('stored()', [], [])
    while len(calls) < count:
        choice = rng.randrange(7)
        target = rng.choice(targets)
        shape = rng.choice(payloads)
        if choice == 0:
            add('forward(address,bytes)', ['address', 'bytes'], [target, shape])
        elif choice == 1:
            add('delegated(address,bytes)', ['address', 'bytes'], [target, shape])
        elif choice == 2:
            add('strictBool(address,address,uint256)', ['address', 'address', 'uint256'],
                [target, SENDER, rng.getrandbits(16)])
        elif choice == 3:
            add('fire(address,bytes)', ['address', 'bytes'], [target, shape])
        elif choice == 4:
            add('probe(address,bytes)', ['address', 'bytes'], [target, shape])
        elif choice == 5:
            add('remember(address,bytes)', ['address', 'bytes'], [target, shape])
        else:
            add('stored()', [], [])
    return calls


def assignment_transactions_for(count, seed, caller, responders):
    """Every pre-declared `(bool ok, bytes memory ret) = <low-level call>;` assignment shape
    against every responder answer: the value-free `call`, the success-only and
    returndata-only forms, the value-carrying `call{value: v}`, `staticcall`, a buffer
    rebound by two calls and the `address(this).delegatecall` form, plus an account without
    code and the sender EOA."""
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

    def ping_payload(a):
        return PING + a.to_bytes(32, 'big')

    def noop_payload():
        return NOOP

    # Every target through every assignment shape. The whole answer matrix is covered by a
    # deterministic prefix; the seeded random calls then widen the calldata and the values.
    for index, target in enumerate(targets):
        a = 10 + index
        add('forward(address,uint256)', ['address', 'uint256'], [target, a])
        add('forwarded(address,uint256)', ['address', 'uint256'], [target, a])
        add('successOnly(address,uint256)', ['address', 'uint256'], [target, a])
        add('dataOnly(address,uint256)', ['address', 'uint256'], [target, a])
        add('callValue(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
            [target, index % 2, a])
        add('probeStatic(address,uint256)', ['address', 'uint256'], [target, a])
        add('reuse(address,address,uint256)', ['address', 'address', 'uint256'],
            [target, targets[(index + 1) % len(targets)], a])
        add('payloadAfterAllocation(address,uint256)', ['address', 'uint256'], [target, a])
        add('delegated(bytes)', ['bytes'], [ping_payload(a)])
        # Header-consuming uses: nonempty returndata (a word) and empty returndata (a void callee).
        add('delegatedBox(bytes)', ['bytes'], [ping_payload(a)])
        add('delegatedBox(bytes)', ['bytes'], [noop_payload()])
    # An underfunded `call{value: v}`: the transfer fails before the target runs.
    add('callValue(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
        [targets[0], VALUE_INITIAL_BALANCE + 1, 7])
    add('calls()', [], [])
    add('lastWord()', [], [])
    add('lastLength()', [], [])
    while len(calls) < count:
        choice = rng.randrange(10)
        target = rng.choice(targets)
        a = rng.getrandbits(16)
        if choice == 0:
            add('forward(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 1:
            add('forwarded(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 2:
            add('successOnly(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 3:
            add('dataOnly(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 4:
            add('callValue(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                [target, rng.choice([0, 1, 25]), a])
        elif choice == 5:
            add('probeStatic(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 6:
            add('reuse(address,address,uint256)', ['address', 'address', 'uint256'],
                [target, rng.choice(targets), a])
        elif choice == 7:
            add('payloadAfterAllocation(address,uint256)', ['address', 'uint256'], [target, a])
        elif choice == 8:
            add('delegated(bytes)', ['bytes'], [ping_payload(a)])
            add('delegatedBox(bytes)', ['bytes'],
                [noop_payload() if a % 2 else ping_payload(a)])
        else:
            add('lastLength()', [], [])
    return calls


def campaign(directory, source, template, transactions, seed, shrink_attempts, solc=SOLC, *,
             contract='YulMemoryCallFixture', anchor=ANCHOR, plan=transactions_for,
             responder=RESPONDER, responder_contract='RecordingCallResponder',
             parameters=RESPONDERS, program='recording-call-responder-v1',
             self_balance=None, via_ir=True):
    """Run one imported variant of `contract` against the recording responders, one
    account without code and the sender; `plan(count, seed, caller, responders)` lists
    the transactions. Returns (exit code, report). `responder`, `responder_contract`,
    `parameters` (its constructor words) and the Denote `program` select another
    configurable responder with the same three constructor words."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(anchor) != 1:
        raise HarnessError('nonunique imported source anchor')
    driver = directory / 'Driver.lean'
    rendered_driver = template.replace(anchor, f'from "{directory}" entry "Sequence.sol"')
    if not via_ir:
        if rendered_driver.count('viaIR := true') != 1:
            raise HarnessError('nonunique viaIR flag in model driver')
        rendered_driver = rendered_driver.replace('viaIR := true', 'viaIR := false')
    driver.write_text(rendered_driver)
    responder_source = (root / responder).read_text()
    settings = {**SETTINGS, 'viaIR': via_ir}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, responder.name: {'content': responder_source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][contract]
    identifiers = caller_contract['evm']['methodIdentifiers']
    signatures = roots(template)
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in signatures])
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
    mock = compiled[responder.name][responder_contract]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(parameters))]
    responders = ['0x' + mock['bytecode']['object'] + encode(['uint256', 'bool', 'uint256'], list(p)).hex()
                  for p in parameters]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, words in zip(accounts, parameters, strict=True)
               for slot, value in enumerate(words)]
    calls = plan(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': program,
                   'accounts': [str(int(a, 16)) for a in accounts],
                   # The sender is an EOA: a call that reaches it succeeds with no effect.
                   'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000'}
    balances = [(caller, self_balance)] if self_balance is not None else ()
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *responders], initial, initial_balances=balances),
        'model': Denote(directory / 'B', driver, caller, initial, byte_call_environment=environment,
                        account_code=[(account, runtime) for account in accounts],
                        self_balance=self_balance),
        'compiled': EVM(directory / 'C', [caller_c, *responders], initial, initial_balances=balances)}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'responders': [[str(v) for v in p] for p in parameters], 'empty': EMPTY,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    if not any(row['status'] == 'revert' and len(row['data']) > 2 + 8 * 2 for row in rows):
        raise HarnessError('campaign must forward a multi-word child revert payload')
    write_json(directory / 'campaign.json', report)
    return 0, report


def returndata_copy_transactions_for(count, seed, caller, responders):
    """Prefixed `returndatacopy` reverts, EIP-211 OOB windows, and reordered `bytes` copies."""
    resp, rng, calls = responders[0], random.Random(seed), []
    fns2 = ('scratchPrefixedDelegateRevert(address,bytes)', 'copyBumpFirstDirect(address,bytes)',
            'freePtrPrefixedDelegateRevert(address,bytes)', 'copyBumpFirstTemp(address,bytes)',
            'copyTempAligned(address,bytes)')
    def add(fn, types, vals):
        idx, enc = len(calls), encode(types, vals)
        calls.append({'id': str(idx), 'function': fn[:fn.index('(')],
                      'args': [int.from_bytes(enc[i:i + 32], 'big') for i in range(0, len(enc), 32)],
                      'sender': SENDER, 'target': caller, 'value': '0x0',
                      'data': '0x' + keccak(text=fn)[:4].hex() + enc.hex(),
                      'timestamp': 1000000100 + idx, 'blockNumber': len(responders) + 2 + idx})
    for i, n in enumerate((0, 1, 31, 32, 33, 64, 65)):
        for fail in (0, 1):
            p = encode(['uint256'] * 3, [17 + 7 * i + fail, fail, n])
            for fn in fns2:
                add(fn, ['address', 'bytes'], [resp, p])
            add('freePtrBumpedRevert(address,bytes,uint8)', ['address', 'bytes', 'uint8'], [resp, p, (i + fail) % 3])
            add('conditionalRevert(address,bytes,bool)', ['address', 'bytes', 'bool'], [resp, p, bool(fail)])
    for n, s, ln in ((0, 0, 0), (32, 0, 1), (32, 1, 31), (32, 31, 1), (65, 32, 33), (65, 64, 1), (65, 0, 65)):
        p = encode(['uint256'] * 3, [55 + n, n % 2, n])
        for sc in (False, True):
            add('windowRevert(address,bytes,uint256,uint256,bool)',
                ['address', 'bytes', 'uint256', 'uint256', 'bool'], [resp, p, s, ln, sc])
    for empty in (EMPTY, SENDER):
        add(fns2[2], ['address', 'bytes'], [empty, b'']); add(fns2[3], ['address', 'bytes'], [empty, b''])
    add('readState()', [], [])
    while len(calls) < count:
        p = encode(['uint256'] * 3, [rng.getrandbits(8), rng.randrange(2), rng.choice((0, 1, 31, 32, 33, 64, 65))])
        add(rng.choice(fns2), ['address', 'bytes'], [rng.choice((resp, EMPTY)), p])
    return calls


def guarded_staticcall_transactions_for(count, seed, caller, oracles):
    targets, rng, calls, keys = [*oracles, EMPTY, SENDER], random.Random(seed), [], [1, 0x0101, 2, 0xdeadbeef]
    payloads = [b'', b'\x00', b'\x00' * 31, *(v.to_bytes(32, 'big') for v in (0, 1, 2)), (1).to_bytes(32, 'big') + (9).to_bytes(32, 'big')]
    def add(fn, types, vals):
        idx, enc = len(calls), encode(types, vals)
        calls.append({'id': str(idx), 'function': fn[:fn.index('(')], 'args': [int.from_bytes(enc[i:i + 32], 'big') for i in range(0, len(enc), 32)],
                      'sender': SENDER, 'target': caller, 'value': '0x0', 'data': '0x' + keccak(text=fn)[:4].hex() + enc.hex(),
                      'timestamp': 1000000100 + idx, 'blockNumber': len(oracles) + 2 + idx})
    shapes = ('probeEqAnd(address,uint256,bytes)', 'probeGtIf(address,uint256,bytes)', 'probeIszeroLtAnd(address,uint256,bytes)', 'probeIfEqOverwrite(address,uint256,bytes)')
    for i, target in enumerate(targets):
        for s_idx, fn in enumerate(shapes): add(fn, ['address', 'uint256', 'bytes'], [target, keys[(i + s_idx) % len(keys)], payloads[i % len(payloads)]])
        add('probeViewScratchIn(address,uint256)', ['address', 'uint256'], [target, keys[i % len(keys)]])
    for i, p in enumerate(payloads): add('probeIdentity(uint256,bytes)', ['uint256', 'bytes'], [keys[i % 2], p])
    add('read(uint256)', ['uint256'], [1]); add('read(uint256)', ['uint256'], [0x0101])
    while len(calls) < count: add(rng.choice(shapes), ['address', 'uint256', 'bytes'], [rng.choice(targets), rng.choice(keys), rng.choice(payloads)])
    return calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--variant', choices=('memory', 'value', 'value-free', 'assignment', 'returndata-copy', 'guarded-staticcall'), default='memory')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--transactions', type=int, default=None)
    parser.add_argument('--seed', type=int, default=2531)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.variant == 'guarded-staticcall':
        txs = args.transactions if args.transactions is not None else 96
        out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-guarded-staticcall-', dir='.lake')).resolve())
        out.mkdir(parents=True, exist_ok=args.output is None)
        code, report = campaign(out, GUARDED_STATIC_FIXTURE.read_text(), GUARDED_STATIC_DRIVER.read_text(), txs, args.seed, args.shrink_attempts,
                                contract='GuardedStaticcallScratchFixture', anchor='from "Contracts/SolidityImportSmoke" entry "GuardedStaticcallScratchSequence.sol"',
                                plan=guarded_staticcall_transactions_for, responder=GUARDED_STATIC_ORACLE, responder_contract='RawStaticOracle',
                                parameters=GUARDED_STATIC_ORACLES, program='raw-static-oracle-v1', via_ir=not args.legacy)
        if code: raise SystemExit(f'Yul guarded staticcall scratch divergence: {out}')
        calls, caller, accounts = report['transactions'], address(0), [address(i + 1) for i in range(len(GUARDED_STATIC_ORACLES))]
        initial = [(a, '0x' + s.to_bytes(32, 'big').hex(), '0x' + int(v).to_bytes(32, 'big').hex()) for a, ws in zip(accounts, GUARDED_STATIC_ORACLES, strict=True) for s, v in enumerate(ws)]
        sc = json.loads((out / 'solc.output.json').read_text())['contracts']
        rt = '0x' + sc[GUARDED_STATIC_ORACLE.name]['RawStaticOracle']['evm']['deployedBytecode']['object']
        for tag, word in (('one', '1'), ('junk', str(0xaabb * 2**240 + 0xccdd))):
            env = {'program': 'raw-static-oracle-v1', 'accounts': [str(int(a, 16)) for a in accounts], 'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000', 'leftoverConstant': word}
            obs = Denote(out / f'B-{tag}', out / 'Driver.lean', caller, initial, byte_call_environment=env, account_code=[(a, rt) for a in accounts])(calls, [[] for _ in calls])
            if [(r['status'], r['data']) for r in obs] != [(r['status'], r['data']) for r in report['observations']['source']]:
                raise SystemExit(f'guarded staticcall outcome depended on leftover word {tag}: {out}')
        with Anvil(out / 'trace-A') as node:
            s = node.rpc('eth_accounts')[0]
            t = node.transact({'from': s, 'data': '0x' + sc['Sequence.sol']['GuardedStaticcallScratchFixture']['evm']['bytecode']['object'], 'gas': hex(5000000)})['receipt']['contractAddress']
            o31 = node.transact({'from': s, 'data': '0x' + sc[GUARDED_STATIC_ORACLE.name]['RawStaticOracle']['evm']['bytecode']['object'] + encode(['uint256', 'bool', 'uint256'], [0, False, 31]).hex(), 'gas': hex(5000000)})['receipt']['contractAddress']
            rec = node.transact({'from': s, 'to': t, 'gas': hex(5000000), 'data': '0x' + keccak(text='probeEqAnd(address,uint256,bytes)')[:4].hex() + encode(['address', 'uint256', 'bytes'], [o31, 1, b'']).hex()})
            tr = node.rpc('debug_traceTransaction', rec['receipt']['transactionHash'], {'enableMemory': True, 'disableStorage': True})
            words0 = [int(step['memory'][0], 16) for step in tr['structLogs'] if step['op'] == 'STATICCALL' and step.get('memory')]
            if not any(w != 0 for w in words0) or rec['call'].get('output') != '0x' + '00' * 32:
                raise SystemExit(f'expected nonzero leftover scratch at STATICCALL with false result: {words0} {rec["call"]}')
        print(f'Yul guarded staticcall scratch A/B/C agree: {out}'); return 0
    if args.variant == 'returndata-copy':
        txs = args.transactions if args.transactions is not None else 145
        out = (args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='yul-returndata-copy-', dir='.lake')).resolve())
        out.mkdir(parents=True, exist_ok=args.output is None)
        drv = Path('Contracts/SolidityImportSmoke/YulReturndataCopySequenceModel.lean')
        code, _ = campaign(out, RETURNDATA_FIXTURE.read_text(), drv.read_text(), txs, args.seed,
                           args.shrink_attempts, contract='YulReturndataCopyFixture',
                           anchor='from "Contracts/SolidityImportSmoke" entry "YulReturndataCopySequence.sol"',
                           plan=returndata_copy_transactions_for, responder=RETURNDATA_FIXTURE,
                           responder_contract='EchoSliceResponder', parameters=[(0, False, 0)],
                           program='echo-slice-responder-v1', via_ir=not args.legacy)
        if code: raise SystemExit(f'Yul returndatacopy divergence: {out}')
        sc = json.loads((out / 'solc.output.json').read_text())['contracts']
        gc = next(iter(json.loads((out / 'compiled-solc.output.json').read_text())['contracts']['Model.yul'].values()))['evm']['bytecode']['object']
        mb = '0x' + sc[RETURNDATA_FIXTURE.name]['EchoSliceResponder']['evm']['bytecode']['object'] + '00' * 96
        sel, m = '0x' + keccak(text='windowRevert(address,bytes,uint256,uint256,bool)')[:4].hex(), 2**256 - 1
        for tag, bc in (('A', '0x' + sc['Sequence.sol']['YulReturndataCopyFixture']['evm']['bytecode']['object']), ('C', '0x' + gc)):
            with Anvil(out / f'oob-{tag}') as node:
                s = node.rpc('eth_accounts')[0]
                t = node.transact({'from': s, 'data': bc, 'gas': hex(5000000)})['receipt']['contractAddress']
                r = node.transact({'from': s, 'data': mb, 'gas': hex(5000000)})['receipt']['contractAddress']
                for n, src, ln in ((0, 0, 1), (0, 1, 0), (65, 32, 34), (16, 0, m), (16, m, 1), (16, m, 0)):
                    p = encode(['uint256'] * 3, [55 + n, n % 2, n])
                    for fl in (False, True):
                        rec = node.transact({'from': s, 'to': t, 'gas': hex(5000000), 'data': sel + encode(['address', 'bytes', 'uint256', 'uint256', 'bool'], [r, p, src, ln, fl]).hex()})
                        if rec['receipt']['status'] != '0x0' or rec['call'].get('output', '0x') != '0x' or rec['call'].get('error') not in ('OutOfOffset', 'out of gas: invalid operand'):
                            raise SystemExit(f'OOB mismatch on {tag} ({n},{src},{ln},{fl}): {rec["call"].get("error")}')
        print(f'Yul returndatacopy A/B/C agree: {out}'); return 0
    if args.variant == 'value-free':
        minimum = 6 * (len(RESPONDERS) + 2) + (len(RESPONDERS) + 2) // 2 + 1
        transactions = args.transactions if args.transactions is not None else 96
        if transactions < minimum:
            parser.error(f'at least {minimum} transactions cover every account and call shape')
        output = (args.output.resolve() if args.output else
                  Path(tempfile.mkdtemp(prefix='yul-memory-value-free-call-', dir='.lake')).resolve())
        output.mkdir(parents=True, exist_ok=args.output is None)
        code, _ = campaign(output, VALUE_FREE_FIXTURE.read_text(), VALUE_FREE_DRIVER.read_text(),
                           transactions, args.seed, args.shrink_attempts,
                           contract='ValueFreeLowLevelCallFixture', anchor=VALUE_FREE_ANCHOR,
                           plan=value_free_transactions_for)
        if code:
            raise SystemExit(f'Yul memory value-free call divergence: {output}')
        write_json(output / 'summary.json', {'passed': True, 'variant': 'value-free',
            'transactions': transactions, 'seed': args.seed,
            'scope': 'imported value-free low-level call(payload) declarations: '
                     'source EVM / Denote / compiled model'})
        print(f'Yul memory value-free call A/B/C agree: {output}')
        return 0
    if args.variant == 'assignment':
        minimum = 9 * (len(RESPONDERS) + 2) + 4
        transactions = args.transactions if args.transactions is not None else 128
        if transactions < minimum:
            parser.error(f'at least {minimum} transactions cover every account and assignment shape')
        output = (args.output.resolve() if args.output else
                  Path(tempfile.mkdtemp(prefix='low-level-call-assignment-', dir='.lake')).resolve())
        output.mkdir(parents=True, exist_ok=args.output is None)
        code, _ = campaign(output, ASSIGN_FIXTURE.read_text(), ASSIGN_DRIVER.read_text(),
                           transactions, args.seed, args.shrink_attempts,
                           contract='LowLevelCallAssignmentFixture', anchor=ASSIGN_ANCHOR,
                           plan=assignment_transactions_for,
                           responder_contract='RecordingValueCallResponder',
                           program='recording-value-call-responder-v1',
                           self_balance=VALUE_INITIAL_BALANCE)
        if code:
            raise SystemExit(f'low-level call assignment divergence: {output}')
        write_json(output / 'summary.json', {'passed': True, 'variant': 'assignment',
            'transactions': transactions, 'seed': args.seed,
            'scope': 'imported pre-declared low-level call assignment statements: '
                     'source EVM / Denote / compiled model'})
        print(f'low-level call assignment A/B/C agree: {output}')
        return 0
    if args.variant == 'value':
        minimum = 7 * (len(RESPONDERS) + 2) + 4
        transactions = args.transactions if args.transactions is not None else 96
        if transactions < minimum:
            parser.error(f'at least {minimum} transactions cover every account and value-call shape')
        output = (args.output.resolve() if args.output else
                  Path(tempfile.mkdtemp(prefix='yul-memory-value-call-', dir='.lake')).resolve())
        output.mkdir(parents=True, exist_ok=args.output is None)
        code, _ = campaign(output, VALUE_FIXTURE.read_text(), VALUE_DRIVER.read_text(),
                           transactions, args.seed, args.shrink_attempts,
                           contract='EthSender', anchor=VALUE_ANCHOR,
                           plan=value_transactions_for,
                           responder_contract='RecordingValueCallResponder',
                           program='recording-value-call-responder-v1',
                           self_balance=VALUE_INITIAL_BALANCE)
        if code:
            raise SystemExit(f'Yul memory value call divergence: {output}')
        write_json(output / 'summary.json', {'passed': True, 'variant': 'value',
            'transactions': transactions, 'seed': args.seed,
            'scope': 'imported low-level call{value: v} over memory: '
                     'source EVM / Denote / compiled model'})
        print(f'Yul memory value call A/B/C agree: {output}')
        return 0
    minimum = (len(RESPONDERS) + 2) + 4 * (len(RESPONDERS) + 1) + 1
    transactions = args.transactions if args.transactions is not None else 64
    if transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every account and call shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='yul-memory-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, FIXTURE.read_text(), DRIVER.read_text(), transactions, args.seed,
                       args.shrink_attempts)
    if code:
        raise SystemExit(f'Yul memory call divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'variant': 'memory',
        'transactions': transactions, 'seed': args.seed,
        'scope': 'imported inline-assembly call/staticcall over memory: '
                 'source EVM / Denote / compiled model'})
    print(f'Yul memory call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
