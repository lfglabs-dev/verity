"""Call options `{value: v}` and calldata-bytes event arguments, source EVM vs compiled model.

The fixture (`ValueCallOptionsSequence.sol`) makes typed calls `I(a).f{value: v}(args)` to
`payable` interface functions without return values (the value `msg.value`, a parameter
drawn from the fixture's balance, and `a + b` beside an argument that reverts, to pin the
evaluation order), and low-level calls `a.call{value: v}(payload)` whose results are assigned
to existing locals: the function's named results (once, and twice in a row, the second call
sending the first one's return data), declared locals, and either component elided. It also
emits events whose arguments are `bytes4(d)` and `keccak256(d)` of a `bytes calldata` `d`,
with positional and named arguments.

solc (0.8.34 and 0.8.35, via-IR): a typed call evaluates the receiver, the value, then the
arguments; reverts with empty data when the target has no code (the value unsent); forwards a
failed call's return data (an underfunded call fails with none); a low-level call succeeds
on an account without code and returns its return data or the zero-length array. The
receivers are real contracts: one records the value, the caller and a hash of the calldata
and echoes the calldata as return data; one reverts with `Refused(value, calldata)`; one
reverts with empty data on a non-zero value; one returns nothing; plus an account without
code and the sender EOA. Each successful transaction also records the native balances of
the fixture, the receivers and the account without code (a sentinel event appended to the
observation, never emitted by either route), so the value each call sends is compared,
not only its effects in the receivers' storage.

Every call runs on solc's bytecode (A) and on the Verity-compiled model (C) from the same
deployments, comparing status, return / revert data, events, storage and balances. Denote (B)
is not run: its external call environment has no program for these receivers. A divergence
is shrunk to a deletion-minimal sequence. solc's answers are pinned for the echoing receiver,
the order probe and the account without code, so agreement is never vacuous.

Imported roots compile as nonpayable at this revision, so no transaction sends a value: the
fixture is funded with `anvil_setBalance` on both routes, `msg.value` is always zero, and the
non-zero call values come from parameters.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture
with the relayed value halved (`target.call{value: amount / 2}(data)` in `relayFrom`), which
must diverge.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/ValueCallOptionsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ValueCallOptionsSequenceModel.lean')
CONTRACT = 'ValueCallOptionsFixture'
RECEIVER = 'ValueCallReceiver'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
EMPTY = '0x' + '00' * 19 + '77'
SENTINEL = '0x' + '00' * 18 + 'ba1a'
MODES = (0, 1, 2, 3)  # accept + echo, revert Refused, revert empty on value, accept + no data
MUTANT = ('(success, returnData) = target.call{value: amount}(data);',
          '(success, returnData) = target.call{value: amount / 2}(data);')
# Imported roots compile as nonpayable at this revision (`isPayable` is never set; a model root
# reverts on a non-zero `msg.value`), so every transaction sends no value: the fixture is
# funded with `anvil_setBalance` on both routes instead, and the non-zero call values come
# from parameters (`wrapFor`, `wrapOrder`, `relayFrom`, `transfer*`).
FUNDING = 10 ** 6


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


def replay_two_routes(transactions, adapters):
    """`replay_three_routes` for source EVM and compiled model only."""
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


def transactions_for(count, seed, target, receivers):
    rng = random.Random(seed)
    calls = []
    targets = [*receivers, EMPTY, SENDER]

    def add(signature, types=(), values=(), value=0):
        del value  # roots receive no value: see `FUNDING`
        value = 0
        index = len(calls)
        data = selector(signature) + encode(list(types), list(values))
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': SENDER, 'target': target, 'data': '0x' + data.hex(),
                      'value': hex(value), 'timestamp': 1000000100 + index,
                      'blockNumber': len(receivers) + 2 + index})

    def payload():
        return rng.choice([b'', b'\x01\x02', bytes(range(4)), bytes(range(31)), bytes(range(32)),
                           bytes(range(33)), selector('deposit()'), selector('depositFor(address)') +
                           encode(['address'], [SENDER]), rng.randbytes(rng.randrange(0, 90))])

    add('fund()', value=10 ** 6)
    payloads = [b'', b'\xab', bytes(range(3)), bytes(range(4)), bytes(range(5)), bytes(range(32)),
                bytes(range(33)), bytes(range(70))]
    for t in targets:
        add('wrap(address)', ['address'], [t], value=0)
        add('wrap(address)', ['address'], [t], value=13)
        add('wrapFor(address,uint256)', ['address', 'uint256'], [t, 0])
        add('wrapFor(address,uint256)', ['address', 'uint256'], [t, 21])
        add('wrapFor(address,uint256)', ['address', 'uint256'], [t, 10 ** 30])
        add('wrapOrder(address,uint256,uint256)', three(), [t, 1, 2], value=0)
        add('wrapOrder(address,uint256,uint256)', three(), [t, 7, 2 ** 256 - 1])
        add('wrapOrder(address,uint256,uint256)', three(), [t, 7, 1])
        add('wrapOrder(address,uint256,uint256)', three(), [t, 3, 2 ** 256 - 1])
        for p in (b'', selector('deposit()'), bytes(range(37))):
            add('relay(address,bytes)', ['address', 'bytes'], [t, p], value=0)
            add('relay(address,bytes)', ['address', 'bytes'], [t, p], value=5)
            add('relayFrom(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [t, 3, p])
            add('relayFrom(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [t, 10 ** 30, p])
            add('transferData(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [t, 2, p])
        add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
            [t, receivers[0], bytes(range(9))], value=4)
        add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
            [receivers[0], t, bytes(range(40))], value=0)
        add('transfer(address,uint256)', ['address', 'uint256'], [t, 6])
        add('transfer(address,uint256)', ['address', 'uint256'], [t, 10 ** 30])
        add('transferStatus(address,uint256)', ['address', 'uint256'], [t, 1])
        add('transferStatus(address,uint256)', ['address', 'uint256'], [t, 10 ** 30])
    for p in payloads:
        add('forward(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [EMPTY, len(p), p])
        add('forwardNamed(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [SENDER, 9, p])
        add('hashed(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [EMPTY, len(p), p])
    add('hashed(address,uint256,bytes)', ['address', 'uint256', 'bytes'], [EMPTY, 2 ** 256 - 1, b'\x01'])
    add('read()')
    while len(calls) < count:
        choice = rng.randrange(12)
        t = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), 10 ** 30, rng.getrandbits(256)])
        sent = rng.choice([0, 0, 1, rng.getrandbits(10)])
        if choice == 0:
            add('wrap(address)', ['address'], [t], value=sent)
        elif choice == 1:
            add('wrapFor(address,uint256)', ['address', 'uint256'], [t, amount % 2 ** 12])
        elif choice == 2:
            add('wrapOrder(address,uint256,uint256)', three(),
                [t, rng.choice([1, 3, 7]), rng.choice([0, 2, 2 ** 256 - 1, 2 ** 256 - 3])], value=sent)
        elif choice == 3:
            add('relay(address,bytes)', ['address', 'bytes'], [t, payload()], value=sent)
        elif choice == 4:
            add('relayFrom(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
                [t, amount % 2 ** 12 if rng.random() < 0.8 else amount, payload()])
        elif choice == 5:
            add('relayTwice(address,address,bytes)', ['address', 'address', 'bytes'],
                [t, rng.choice(targets), payload()], value=sent)
        elif choice == 6:
            add('transfer(address,uint256)', ['address', 'uint256'], [t, amount % 2 ** 12])
        elif choice == 7:
            add('transferStatus(address,uint256)', ['address', 'uint256'], [t, amount % 2 ** 12])
        elif choice == 8:
            add('transferData(address,uint256,bytes)', ['address', 'uint256', 'bytes'],
                [t, amount % 2 ** 12, payload()])
        elif choice == 9:
            p = payload()
            add(rng.choice(['forward(address,uint256,bytes)', 'forwardNamed(address,uint256,bytes)',
                            'hashed(address,uint256,bytes)']),
                ['address', 'uint256', 'bytes'], [t, rng.choice([0, len(p), 2 ** 256 - 1]), p])
        elif choice == 10:
            add('fund()', value=rng.getrandbits(12))
        else:
            add('read()')
    return calls


def three():
    return ['address', 'uint256', 'uint256']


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
    receiver_code = contracts[RECEIVER]['evm']['bytecode']['object']
    deployed = ['0x' + receiver_code + encode(['uint256'], [mode]).hex() for mode in MODES]
    target = address(0)
    receivers = [address(i + 1) for i in range(len(deployed))]
    calls = transactions_for(transactions, seed, target, receivers)
    write_json(directory / 'transactions.json', calls)
    observer = balance_observer([target, *receivers, EMPTY])
    funding = [(target, FUNDING)]
    adapters = {'source': EVM(directory / 'A', [source_code, *deployed], observer=observer,
                              initial_balances=funding),
                'compiled': EVM(directory / 'C', [compiled_code, *deployed], observer=observer,
                                initial_balances=funding)}
    result = replay_two_routes(calls, adapters)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions, 'receivers': receivers,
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
    pin(calls, result['observations']['source'], receivers)
    return 0, report


def pin(calls, rows, receivers):
    """solc's answers: the echoing receiver's return data reaches the named result; the order
    probe reverts with Panic(0x11) (the value is evaluated before the arguments); a typed call
    to an account without code reverts with empty data; both outcomes are exercised."""
    echo = receivers[MODES.index(0)]
    seen = set()
    panic = bytes.fromhex('4e487b71') + (0x11).to_bytes(32, 'big')
    pinned = {'echo': False, 'order': False, 'empty': False}
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        data = bytes.fromhex(tx['data'][2:])
        if tx['function'] == 'relay':
            target_word, payload = data[4:36], data[4 + 32 * 3:]
            length = int.from_bytes(data[4 + 64:4 + 96], 'big')
            # `deposit()` / `depositFor(address)` payloads reach the receiver's functions,
            # which return nothing; every other payload reaches its echoing fallback.
            named = payload[:length][:4] in (selector('deposit()'), selector('depositFor(address)'))
            if '0x' + target_word[12:].hex() == echo and not named:
                want = encode(['bool', 'bytes'], [True, payload[:length]])
                if row['status'] != 'ok' or row['data'] != '0x' + want.hex():
                    raise HarnessError(f'transaction {tx["id"]}: solc did not echo the relayed calldata: {row}')
                pinned['echo'] = True
        elif tx['function'] == 'wrapOrder':
            a = int.from_bytes(data[36:68], 'big')
            b = int.from_bytes(data[68:100], 'big')
            if a == 7 and a + b >= 2 ** 256:
                if row['status'] != 'revert' or row['data'] != '0x' + panic.hex():
                    raise HarnessError(f'transaction {tx["id"]}: solc did not evaluate the value first: {row}')
                pinned['order'] = True
        elif tx['function'] == 'wrap' and '0x' + data[16:36].hex() == EMPTY:
            if row['status'] != 'revert' or row['data'] != '0x':
                raise HarnessError(f'transaction {tx["id"]}: typed value call to no code: {row}')
            pinned['empty'] = True
    if seen != {'ok', 'revert'} or not all(pinned.values()):
        raise HarnessError(f'campaign must exercise both outcomes and every pinned case: {pinned}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=400)
    parser.add_argument('--seed', type=int, default=4111)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='value-call-options-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'value call options negative control did not diverge: {output}')
        print(f'value call options negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'value call options divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'call options {value: v} and calldata-bytes event arguments: source EVM / compiled model'})
    print(f'value call options A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
