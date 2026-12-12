"""Typed calls returning `(bool, bytes memory)`, source EVM vs compiled model.

The fixture (`BoolBytesCallSequence.sol`) destructures the `(bool, bytes memory)` result of
typed external calls into locals: a payable relay (`CallRelay.relay`, which forwards its value
and calldata with a low-level call and returns the outcome) called with `{value: v}` and named
arguments in declared order (`executeAction`) and reordered (`relayReordered`), positionally
(`relayPositional`), without a value and with either component elided (`relayDataOnly`,
`relayFlagOnly`), twice in a row with the first result sent on (`relayTwice`, which also
checks that the first buffer survives the second call); and an interface whose
implementation returns arbitrary bytes verbatim, through a state-changing (`rawPair`) and a
`view` (`rawPairView`, `staticcall`) function. `executeAction` lends roles to the target
around the relayed call (typed calls in loops over a `uint64[] calldata`, the role book
refusing a role with data), verifies the outcome with `verifyCallResult` (the
`Address.verifyCallResult` / `LowLevelCall.bubbleRevert` pair of OpenZeppelin Contracts v5:
the relayed revert data bubbled verbatim, `FailedCall()` when there is none), emits it with
the calldata and the roles, and returns it. `payReordered` pins the encoding order of
out-of-order named arguments of a typed value call without return values.

solc (0.8.34 and 0.8.35, via-IR) evaluates the receiver, the value and then the arguments;
makes no code-existence check (return data is expected); forwards a failed call's return
data; and decodes `(bool, bytes)`: fewer than 64 bytes, a first word above 1, an offset above
`2^64 - 1`, an offset with fewer than 32 bytes after it and a length running past the end
revert with empty data, a length above `2^64 - 1` panics with `0x41`. The relay is real, so
its result is canonical; the raw responder returns short data, non-boolean first words,
huge, misaligned, overlapping and out-of-range offsets, huge and overlong lengths, dirty
padding and trailing bytes, and reverts with data of every length. The action target echoes,
reverts with `Refused(value, calldata)`, with empty data, with or returns raw data of every
length, or returns nothing; plus an account without code, the sender EOA, the zero address and
the fixture itself. Values are 0, small, and more than the fixture holds (the relay call then
fails with no return data); the payable roots are also sent values. Each successful
transaction also records the native balances of the fixture, the relay and the target (a
sentinel event appended to the observation, never emitted by either route).

Every call runs on solc's bytecode (A) and on the Verity-compiled model (C) from the same
deployments, comparing status, return / revert data, events, storage and balances. Denote (B)
is not run: its sequence runner rejects transactions with a value, and its external call
environment has no program for these receivers. A divergence is shrunk to a deletion-minimal
sequence. solc's answers are pinned for the echoed action, `FailedCall()`, bubbled revert data
of every length, the malformed return data cases and the reordered arguments, so agreement is
never vacuous.

`--negative-control value` replaces the compiled route with solc's own bytecode for the
fixture with the relayed value of `executeAction` halved; `--negative-control bubble`
replaces the bubbling of revert data with `FailedCall()`. Both must diverge.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/BoolBytesCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/BoolBytesCallSequenceModel.lean')
CONTRACT = 'BoolBytesCallFixture'
HELPERS = ('RoleBook', 'CallRelay', 'ActionTarget', 'RawPairResponder')
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
# anvil's first three unlocked accounts; the first deploys.
SENDERS = ['0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266',
           '0x70997970c51812dc3a010c7d01b50e0d17dc79c8',
           '0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc']
EMPTY = '0x' + '00' * 19 + '77'
ZERO = '0x' + '00' * 20
SENTINEL = '0x' + '00' * 18 + 'ba1a'
FUNDING = 10 ** 6
SENDER_FUNDING = 2 ** 200
MUTANTS = {
    'value': ('CallRelay(relayHop).relay{value: value_}({target_: target_, callData_: callData_});',
              'CallRelay(relayHop).relay{value: value_ / 2}({target_: target_, callData_: callData_});'),
    'bubble': ('            bubbleRevert(returndata);\n',
               '            revert FailedCall();\n'),
}
U64 = 2 ** 64 - 1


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


def word(n):
    return (n % 2 ** 256).to_bytes(32, 'big')


def raw_blobs(rng):
    """`(name, blob)`: return data handed back verbatim by the raw responder."""
    payloads = [b'', b'\x01', bytes(range(31)), bytes(range(32)), bytes(range(33)), bytes(range(70))]
    out = []
    for flag in (True, False):
        for p in payloads:
            out.append(('canonical', encode(['bool', 'bytes'], [flag, p])))
    good = encode(['bool', 'bytes'], [True, bytes(range(40))])
    out += [
        ('empty', b''),
        ('short', bytes(31)),
        ('short', word(1) + bytes(31)),
        ('head-only', word(1) + word(64)),
        ('bool-two', word(2) + good[32:]),
        ('bool-high', word(2 ** 255) + good[32:]),
        ('bool-dirty', word(1 + 2 ** 8) + good[32:]),
        ('offset-huge', word(1) + word(2 ** 64) + good[64:]),
        ('offset-max', word(1) + word(U64) + good[64:]),
        ('offset-neg', word(1) + word(2 ** 256 - 32) + good[64:]),
        ('offset-past', word(1) + word(len(good)) + good[64:]),
        ('offset-tight', word(1) + word(len(good) - 31) + good[64:]),
        ('offset-last-word', word(1) + word(len(good) - 32) + good[64:]),
        ('offset-zero', word(1) + word(0) + good[64:]),
        ('offset-overlap', word(0) + word(32) + word(0) + bytes(32)),
        ('offset-misaligned', word(1) + word(65) + b'\x00' + word(3) + b'abc' + bytes(29)),
        ('length-huge', word(1) + word(64) + word(2 ** 64)),
        ('length-max', word(1) + word(64) + word(U64)),
        ('length-2^63', word(1) + word(64) + word(2 ** 63)),
        ('length-over', word(1) + word(64) + word(9) + bytes(8)),
        ('length-exact', word(1) + word(64) + word(9) + b'ninebytes'),
        ('dirty-padding', word(0) + word(64) + word(3) + b'abc' + b'\xee' * 29),
        ('trailing', good + b'\x99' * 45),
        ('no-padding', word(1) + word(64) + word(5) + b'abcde'),
        ('revert-empty', b'\xff'),
        ('revert-4', b'\xff' + selector('Boom()')),
        ('revert-37', b'\xff' + bytes(range(37))),
        ('random', rng.randbytes(rng.randrange(64, 200))),
    ]
    return out


def transactions_for(count, seed, fixture, relay, target, responder):
    rng = random.Random(seed)
    calls = []
    targets = [target, EMPTY, SENDERS[1]]

    def add(signature, types=(), values=(), value=0, sender=SENDERS[0], tag=None):
        index = len(calls)
        data = selector(signature) + encode(list(types), list(values))
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': sender, 'target': fixture, 'data': '0x' + data.hex(),
                      'value': hex(value), 'timestamp': 1000000100 + index,
                      'blockNumber': len(HELPERS) + 3 + index, **({'tag': tag} if tag else {})})

    def action(mode, rest=b''):
        return selector('act()') + bytes([mode]) + rest

    def action_data():
        mode = rng.choice([0, 1, 2, 3, 4, 5, 6])
        return action(mode, rng.randbytes(rng.choice([0, 3, 4, 31, 32, 33, 64, 100])))

    def roles():
        return rng.choice([[], [1], [3, 1, 2], [U64, 0], [7, 1000], [1001]])

    execute = ['address', 'uint256', 'bytes', 'uint64[]']
    three = ['address', 'uint256', 'bytes']
    add('setup(address,address)', ['address', 'address'], [relay, address(1)])
    add('fund()', value=500)
    # The action outcomes, each with no roles and with roles, values 0 and 7.
    raw_lengths = [0, 1, 4, 31, 32, 33, 100]
    outcomes = [('echo', action(0, b'xyz')), ('refused', action(1, b'r')), ('empty', action(2)),
                ('none', action(3)), ('selector-only', selector('act()'))]
    outcomes += [(f'return-{n}', action(4, bytes(range(n)))) for n in raw_lengths]
    outcomes += [(f'revert-{n}', action(5, bytes(range(n)))) for n in raw_lengths]
    for tag, data in outcomes:
        for value in (0, 7):
            for rs in ([], [3, 1, 2]):
                add('executeAction(address,uint256,bytes,uint64[])', execute,
                    [target, value, data, rs], tag=tag)
    # Targets without code, the zero address, the fixture itself, short calldata, an
    # underfunded value, a refused role, value sent to the root.
    for t in (EMPTY, SENDERS[1]):
        add('executeAction(address,uint256,bytes,uint64[])', execute, [t, 3, action(0), [1]], tag='nocode')
    add('executeAction(address,uint256,bytes,uint64[])', execute, [ZERO, 0, action(0), []], tag='zero')
    add('executeAction(address,uint256,bytes,uint64[])', execute, [fixture, 0, action(0), []], tag='self')
    for n in (0, 1, 3):
        add('executeAction(address,uint256,bytes,uint64[])', execute, [target, 0, bytes(n), []], tag='short')
    add('executeAction(address,uint256,bytes,uint64[])', execute, [target, 10 ** 30, action(0), [1]],
        tag='underfunded')
    add('executeAction(address,uint256,bytes,uint64[])', execute, [target, 0, action(0), [5, 1000]],
        tag='role-refused')
    add('executeAction(address,uint256,bytes,uint64[])', execute, [target, 4, action(0), [9]], value=11,
        sender=SENDERS[2], tag='sent')
    for t in targets:
        for value in (0, 2, 10 ** 30):
            add('relayPositional(address,uint256,bytes)', three, [t, value, action(0, b'p')], value=value % 5)
            add('relayReordered(address,uint256,bytes)', three, [t, value, action(5, b'qq')])
            add('relayFlagOnly(address,uint256,bytes)', three, [t, value, action(1)])
        add('relayDataOnly(address,bytes)', ['address', 'bytes'], [t, action(4, bytes(range(33)))])
        add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
            [t, target, action(0, b'twice')])
        add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
            [target, t, action(4, action(5, b'inner'))])
        add('payReordered(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [t, 11, 22],
            tag='reordered')
    for tag, blob in raw_blobs(rng):
        add('rawPair(address,bytes)', ['address', 'bytes'], [responder, blob], tag=tag)
        add('rawPairView(address,bytes)', ['address', 'bytes'], [responder, blob], tag=tag)
    for t in (EMPTY, SENDERS[1]):
        add('rawPair(address,bytes)', ['address', 'bytes'], [t, b''], tag='nocode')
        add('rawPairView(address,bytes)', ['address', 'bytes'], [t, b''], tag='nocode')
    while len(calls) < count:
        choice = rng.randrange(9)
        t = rng.choice([target, target, *targets])
        value = rng.choice([0, 0, 1, 7, rng.getrandbits(10), 10 ** 30])
        sent = rng.choice([0, 0, 1, rng.getrandbits(12)])
        sender = rng.choice(SENDERS)
        if choice in (0, 1, 2):
            add('executeAction(address,uint256,bytes,uint64[])', execute,
                [t, value, action_data() if rng.random() < 0.95 else rng.randbytes(3), roles()],
                value=sent, sender=sender)
        elif choice == 3:
            add('relayPositional(address,uint256,bytes)', three, [t, value, action_data()],
                value=sent, sender=sender)
        elif choice == 4:
            add('relayReordered(address,uint256,bytes)', three, [t, value, action_data()], sender=sender)
        elif choice == 5:
            if rng.random() < 0.5:
                add('relayDataOnly(address,bytes)', ['address', 'bytes'], [t, action_data()])
            else:
                add('relayFlagOnly(address,uint256,bytes)', three, [t, value, action_data()])
        elif choice == 6:
            add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
                [t, rng.choice(targets), action_data()])
        elif choice == 7:
            _, blob = rng.choice(raw_blobs(rng))
            add(rng.choice(['rawPair(address,bytes)', 'rawPairView(address,bytes)']),
                ['address', 'bytes'], [responder, blob])
        else:
            add('payReordered(address,uint256,uint256)', ['address', 'uint256', 'uint256'],
                [t, rng.getrandbits(8), rng.getrandbits(256)])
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
    functions = [f.replace('«', '').replace('»', '') for f in roots(template)]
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
        mutant = source.replace(before, after)
        compiled_code = '0x' + solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': mutant}},
            'settings': {**settings, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT][
            'evm']['bytecode']['object']
    helpers = ['0x' + contracts[name]['evm']['bytecode']['object'] for name in HELPERS]
    fixture = address(0)
    role_book, relay, target, responder = (address(i + 1) for i in range(len(HELPERS)))
    calls = transactions_for(transactions, seed, fixture, relay, target, responder)
    write_json(directory / 'transactions.json', calls)
    observer = balance_observer([fixture, relay, target, EMPTY])
    funding = [(fixture, FUNDING), *((s, SENDER_FUNDING) for s in SENDERS)]
    adapters = {'source': EVM(directory / 'A', [source_code, *helpers], observer=observer,
                              initial_balances=funding),
                'compiled': EVM(directory / 'C', [compiled_code, *helpers], observer=observer,
                                initial_balances=funding)}
    result = replay_two_routes(calls, adapters)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions,
              'helpers': dict(zip(HELPERS, (role_book, relay, target, responder))),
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
    pin(calls, result['observations']['source'], fixture, target)
    return 0, report


def pin(calls, rows, fixture, target):
    """solc's answers, so agreement is never vacuous."""
    panic41 = '0x' + (selector('Panic(uint256)') + word(0x41)).hex()
    failed = '0x' + selector('FailedCall()').hex()
    pinned = {key: False for key in ('echo', 'failed-call', 'bubble', 'bool', 'panic', 'canonical',
                                     'reordered', 'nocode', 'underfunded')}
    seen = set()
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        data = bytes.fromhex(tx['data'][2:])
        tag = tx.get('tag')
        args = data[4:]
        if tx['function'] == 'executeAction' and tag:
            offset = int.from_bytes(args[64:96], 'big')
            length = int.from_bytes(args[offset:offset + 32], 'big')
            payload = args[offset + 32:offset + 32 + length]
            if tag == 'echo':
                want = '0x' + encode(['bytes'], [payload]).hex()
                if row['status'] != 'ok' or row['data'] != want:
                    raise HarnessError(f'transaction {tx["id"]}: solc did not return the echo: {row}')
                pinned['echo'] = True
            elif tag == 'empty':
                if row['status'] != 'revert' or row['data'] != failed:
                    raise HarnessError(f'transaction {tx["id"]}: solc did not revert FailedCall(): {row}')
                pinned['failed-call'] = True
            elif tag.startswith('revert-'):
                raw = payload[5:]
                want = '0x' + raw.hex() if raw else failed
                if row['status'] != 'revert' or row['data'] != want:
                    raise HarnessError(f'transaction {tx["id"]}: solc did not bubble {len(raw)} bytes: {row}')
                pinned['bubble'] = pinned['bubble'] or len(raw) % 32 != 0
            elif tag == 'nocode':
                want = '0x' + encode(['bytes'], [b'']).hex()
                if row['status'] != 'ok' or row['data'] != want:
                    raise HarnessError(f'transaction {tx["id"]}: relay to no code: {row}')
                pinned['nocode'] = True
            elif tag == 'underfunded':
                if row['status'] != 'revert' or row['data'] != '0x':
                    raise HarnessError(f'transaction {tx["id"]}: underfunded relay: {row}')
                pinned['underfunded'] = True
        elif tx['function'] in ('rawPair', 'rawPairView') and tag:
            if tag in ('bool-two', 'bool-high', 'bool-dirty', 'short', 'empty', 'offset-huge', 'offset-past'):
                if row['status'] != 'revert' or row['data'] != '0x':
                    raise HarnessError(f'transaction {tx["id"]}: solc accepted {tag}: {row}')
                pinned['bool'] = pinned['bool'] or tag.startswith('bool')
            elif tag == 'length-huge':
                if row['status'] != 'revert' or row['data'] != panic41:
                    raise HarnessError(f'transaction {tx["id"]}: solc did not panic on {tag}: {row}')
                pinned['panic'] = True
            elif tag == 'canonical' and tx['function'] == 'rawPair':
                offset = int.from_bytes(args[32:64], 'big')
                length = int.from_bytes(args[offset:offset + 32], 'big')
                blob = args[offset + 32:offset + 32 + length]
                inner_offset = int.from_bytes(blob[32:64], 'big')
                inner_length = int.from_bytes(blob[inner_offset:inner_offset + 32], 'big')
                inner = blob[inner_offset + 32:inner_offset + 32 + inner_length]
                if row['status'] != 'ok' or row['data'] != '0x' + encode(['bytes'], [inner]).hex():
                    raise HarnessError(f'transaction {tx["id"]}: solc did not decode {tag}: {row}')
                pinned['canonical'] = True
        elif tx['function'] == 'payReordered' and tag == 'reordered' and '0x' + args[12:32].hex() == target:
            want = (selector('pay(uint256,uint256)') + word(22) + word(11)).hex()
            got = [e for e in row['events'] if e['address'] == target]
            if row['status'] != 'ok' or len(got) != 1 or want not in got[0]['data']:
                raise HarnessError(f'transaction {tx["id"]}: solc did not encode in declared order: {row}')
            pinned['reordered'] = True
    if seen != {'ok', 'revert'} or not all(pinned.values()):
        raise HarnessError(f'campaign must exercise both outcomes and every pinned case: {pinned}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=400)
    parser.add_argument('--seed', type=int, default=4111)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', choices=sorted(MUTANTS))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='bool-bytes-call-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'bool/bytes call negative control {args.negative_control} did not diverge: {output}')
        print(f'bool/bytes call negative control {args.negative_control} diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'bool/bytes call divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'typed calls returning (bool, bytes memory): source EVM / compiled model'})
    print(f'bool/bytes call A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
