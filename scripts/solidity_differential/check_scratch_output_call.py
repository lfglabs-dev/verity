"""Inline-assembly `call` with output in an unwritten scratch word, through all three routes.

`ScratchOutputCallSequence.sol` calls with output range `0x00..0x20` without writing that word
first. A callee returning fewer than 32 bytes leaves the end of the word as the code generator
left it, so source and compiled contract may legitimately differ there. The model binds an
arbitrary word (`ByteExternalCall.Adversary.leftoverWord`); this campaign never picks one for it.
It reads word `0x00` at every such `CALL` from the execution trace of each EVM route, for every
frame of the contract, and gives it to the model by what the frame was entered with (block,
calldata, storage at entry) and the read's index in the frame. It checks:

* source EVM = model run with the source's leftover words, exactly (status, data, storage, logs);
* compiled contract = model run with the compiled contract's leftover words, exactly;
* the transactions whose status or data change when the model's words change are listed as
  `decidedByLeftover`. No agreement between source and compiled contract is claimed for them.
  Each must contain a return of 1..31 bytes, or expose the word itself (`rawCall`). On every
  other transaction source and compiled contract must agree directly.

The callees are `ReentrantCallbackHook.sol` instances: 0, 1, 31, 32, 33 and 64 returned bytes,
`true`, `false`, other words, reverts with and without data and re-entry, plus an account
without code and an EOA.

`--batch` runs `ScratchOutputBatchSequence.sol` instead: frames that one transaction enters several
times by `delegatecall` to itself. The witness batch `[probe, setPending(1), probe]` reaches both
reads with equal worlds, and `[expectKey(1), expectKey(2)]` enters both frames with equal storage;
the EVM holds different words in both. Each EVM route must equal the model given that route's own
words.
"""
import argparse
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode

from .anvil import SequenceAdapter as EVM
from .check_reentrant_callback import (EMPTY, HOOK, HOOK_CONTRACT, NO_CALLBACK, PROGRAM, REVERT_AFTER,
                                       SENDER, SETTINGS, address, hook_storage, make_call, return_words,
                                       roots, selector)
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes

FIXTURE = Path('Contracts/SolidityImportSmoke/ScratchOutputCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ScratchOutputCallSequenceModel.lean')
CONTRACT = 'ScratchOutputCallFixture'
BATCH_FIXTURE = Path('Contracts/SolidityImportSmoke/ScratchOutputBatchSequence.sol')
BATCH_DRIVER = Path('Contracts/SolidityImportSmoke/ScratchOutputBatchSequenceModel.lean')
BATCH_CONTRACT = 'ScratchOutputBatchFixture'
MARK, REFUSE = selector('mark(uint256,uint256)'), selector('refuse(uint256,uint256)')
# (returned bytes on success, or None for a failing callee; hook configuration).
INERT = [(0, 0), (1, 0), (31, 0), (31, 1), (31, 0x100), (32, 1), (32, 0), (32, 2), (33, 1), (33, 0), (64, 1)]
CALLEES = ([(length, (0, 0, 0, 0, 0, NO_CALLBACK | return_words(length, word))) for length, word in INERT] +
           [(None, (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER)),
            (None, (REFUSE, 2, 5, 6, 0, 0)),
            (0, (MARK, 2, 1, 9, 0, 0)),
            (31, (MARK, 2, 1, 9, 0, return_words(31, 0))),
            (32, (MARK, 2, 1, 9, 0, return_words(32, 1)))])
# Leftover words that decide a short return: a last byte of 1 alone, below other bytes, or absent.
KEYS = [1, 0x0101, 2, 1 << 248, (1 << 248) | 1]
SHAPES = ['strictCall', 'lenientCall', 'resetThenCall', 'rawCall']


def transactions_for(count, seed, caller, hooks):
    rng = random.Random(seed)
    calls, lengths = [], []
    targets = [(length, hook) for (length, _), hook in zip(CALLEES, hooks, strict=True)]
    targets += [(0, EMPTY), (0, SENDER)]

    def add(name, target, key, amount):
        length, account = target
        make_call(calls, caller, len(hooks) + 2, f'{name}(address,uint256,uint256)',
                  ['address', 'uint256', 'uint256'], [account, key, amount])
        lengths.append(length)

    for index, target in enumerate(targets):
        for shape, name in enumerate(SHAPES):
            add(name, target, KEYS[(index + shape) % len(KEYS)], 10 + index)
    for target in targets:
        if target[0] in (1, 31):
            for key in KEYS:
                add('strictCall', target, key, 3)
            add('repeatedCall', target, 1, 3)
    add('repeatedCall', targets[5], 1, 3)
    while len(calls) < count:
        add(rng.choice(SHAPES), rng.choice(targets), rng.choice([*KEYS, rng.getrandbits(256)]),
            rng.getrandbits(64))
    return calls, lengths


def batch_transactions(caller, hooks):
    """The witness batches: the callee is an account without code, so no storage but the
    fixture's tells two frames apart."""
    calls = []

    def add(function, types, values):
        make_call(calls, caller, len(hooks) + 2, function, types, values)

    def item(function, types, values):
        return selector(function).to_bytes(4, 'big') + encode(types, values)

    probe = item('probe(address)', ['address'], [EMPTY])
    add('multicall(bytes[])', ['bytes[]'],
        [[probe, item('setPending(uint256)', ['uint256'], [1]), probe]])
    add('read()', [], [])
    add('multicall(bytes[])', ['bytes[]'],
        [[item('expectKey(address,uint256)', ['address', 'uint256'], [EMPTY, key]) for key in (1, 2)]])
    return calls


def random_batch_transactions(count, seed, caller, hooks):
    """`probe; setPending(1); probe` as three transactions, then random batches and calls over
    every callee."""
    rng = random.Random(seed)
    calls = []
    targets = [*hooks, EMPTY, SENDER]
    signatures = {'setPending': ('setPending(uint256)', ['uint256']), 'clearHits': ('clearHits()', []),
                  'probe': ('probe(address)', ['address']),
                  'expectKey': ('expectKey(address,uint256)', ['address', 'uint256']), 'read': ('read()', [])}

    def add(function, types, values):
        make_call(calls, caller, len(hooks) + 2, function, types, values)

    def shape():
        name = rng.choice(['setPending', 'clearHits', 'probe', 'probe', 'expectKey', 'expectKey'])
        values = {'setPending': [rng.choice([0, 1, 1, *KEYS])], 'clearHits': [],
                  'probe': [rng.choice(targets)],
                  'expectKey': [rng.choice([EMPTY, SENDER, rng.choice(hooks)]), rng.choice([1, 2, *KEYS])]}
        return (*signatures[name], values[name])

    for target in targets:
        for name, values in (('clearHits', []), ('probe', [target]), ('setPending', [1]),
                             ('probe', [target]), ('read', [])):
            add(*signatures[name], values)
    while len(calls) < count:
        if rng.randrange(4) == 0:
            add(*shape())
        else:
            batch = [shape() for _ in range(rng.randrange(2, 6))]
            add('multicall(bytes[])', ['bytes[]'],
                [[selector(f).to_bytes(4, 'big') + encode(types, values) for f, types, values in batch]])
        add('read()', [], [])
    return calls


def memory_bytes(step, offset, size):
    data = bytes.fromhex(''.join(word.removeprefix('0x') for word in step['memory']))
    return data[offset:offset + size].ljust(size, b'\0')


def traced_frames(steps, contract, calldata, base):
    """Every frame of `contract` in a trace: its calldata, the storage (all accounts) it was
    entered with, and scratch word `0x00` at each of its calls with output range `0x00..0x20`.
    `base(account, slot)` is a storage word before the transaction."""
    storage, written, frames = {}, set(), []

    def enter(account, data):
        frame = {'account': account, 'calldata': data, 'entry': dict(storage), 'words': []}
        frames.append(frame)
        return frame

    stack = [enter(contract, calldata)]
    previous = None
    for step in steps:
        if step['depth'] > len(stack):
            operands = [int(word, 16) for word in reversed(previous['stack'])]
            if previous['op'] in ('CALL', 'CALLCODE'):
                offset, size = operands[3], operands[4]
            elif previous['op'] in ('DELEGATECALL', 'STATICCALL'):
                offset, size = operands[2], operands[3]
            else:
                raise HarnessError(f'unexpected frame opened by {previous["op"]}')
            account = (stack[-1]['account'] if previous['op'] in ('DELEGATECALL', 'CALLCODE')
                       else '0x' + operands[1].to_bytes(32, 'big')[12:].hex())
            stack.append(enter(account, memory_bytes(previous, offset, size)))
        while step['depth'] < len(stack):
            closed = stack.pop()
            if step['depth'] == len(stack) and int(step['stack'][-1], 16) == 0:
                # The child failed: its writes, and those of the frames it opened, are undone.
                storage = dict(closed['entry'])
        words = [int(word, 16) for word in reversed(step['stack'])]
        if step['op'] == 'SSTORE':
            storage[stack[-1]['account'], words[0]] = words[1]
            written.add((stack[-1]['account'], words[0]))
        elif step['op'] == 'CALL' and words[5:7] == [0, 32]:
            stack[-1]['words'].append(int.from_bytes(memory_bytes(step, 0, 32), 'big'))
        previous = step
    before = {key: base(*key) for key in sorted(written)}
    return [{'calldata': frame['calldata'], 'words': frame['words'],
             'storage': [[account, slot, frame['entry'].get((account, slot), value)]
                         for (account, slot), value in before.items()]}
            for frame in frames if frame['account'] == contract]


def leftover_rows(frames, timestamp):
    """The frames as `ScratchLeftoverWords` reads them. Two frames that were entered alike must
    hold equal words: that is the premise of `Adversary.leftoverWord`."""
    rows = {}
    for frame in frames:
        data = frame['calldata']
        args = [int.from_bytes(data[i:i + 32].ljust(32, b'\0'), 'big') for i in range(4, len(data), 32)]
        row = {'timestamp': str(timestamp), 'selector': str(int.from_bytes(data[:4], 'big')),
               'calldataSize': str(len(data)), 'args': [str(word) for word in args],
               'storage': [[str(int(account, 16)), str(slot), str(value)]
                           for account, slot, value in frame['storage']]}
        words = [str(word) for word in frame['words']]
        if rows.setdefault(repr(row), {**row, 'words': words})['words'] != words:
            raise HarnessError(f'frames with equal entries hold different scratch words: {row}')
    return [row for row in rows.values() if row['words']]


def leftover_observer(frames, contract):
    """Record in `frames`, per transaction, the scratch words of every frame of `contract`."""
    def observe(node, record, ident, slots):
        receipt = record['receipt']
        trace = node.rpc('debug_traceTransaction', receipt['transactionHash'],
                         {'enableMemory': True, 'disableStorage': True})
        parent = hex(int(receipt['blockNumber'], 16) - 1)
        timestamp = int(node.rpc('eth_getBlockByNumber', receipt['blockNumber'], False)['timestamp'], 16)

        def base(account, slot):
            return int(node.rpc('eth_getStorageAt', account, hex(slot), parent), 16)

        found = leftover_rows(traced_frames(trace['structLogs'], contract,
                                            bytes.fromhex(record['transaction']['data'][2:]), base), timestamp)
        if frames.setdefault(ident, found) != found:
            raise HarnessError('leftover scratch words changed between replays')
        return node.observe(record, ident, slots)
    return observe


def prepare(directory, via_ir, fixture, driver_path, name):
    """Compile the fixture and the model; returns the routes' bytecodes and a model factory."""
    root = Path.cwd()
    source, template = fixture.read_text(), driver_path.read_text()
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{fixture.name}"'
    (directory / 'Sequence.sol').write_text(source)
    if template.count(anchor) != 1 or template.count('viaIR := true') != 1:
        raise HarnessError('nonunique import anchor in model driver')
    driver = directory / 'Driver.lean'
    rendered = template.replace(anchor, f'from "{directory}" entry "Sequence.sol"')
    driver.write_text(rendered if via_ir else rendered.replace('viaIR := true', 'viaIR := false'))
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, HOOK.name: {'content': (root / HOOK).read_text()}},
        'settings': {**SETTINGS, 'viaIR': via_ir, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=SOLC)['contracts']
    contract = compiled['Sequence.sol'][name]['evm']
    write_json(directory / 'selectors.json',
               [int(contract['methodIdentifiers'][s], 16)
                for s in roots(template.replace('«', '').replace('»', ''))])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=SOLC)['contracts']['Model.yul']
    hook = compiled[HOOK.name][HOOK_CONTRACT]['evm']
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(CALLEES))]
    hooks = ['0x' + hook['bytecode']['object'] + b''.join(v.to_bytes(32, 'big') for v in config).hex()
             for _, config in CALLEES]
    initial = [row for account, (_, config) in zip(accounts, CALLEES, strict=True)
               for row in hook_storage(account, config)]
    code = [(account, '0x' + hook['deployedBytecode']['object']) for account in accounts]

    def model(label, **leftover):
        environment = {'program': PROGRAM, 'accounts': [str(int(a, 16)) for a in accounts],
                       'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000',
                       **leftover}
        return Denote(directory / label, driver, caller, initial, byte_call_environment=environment,
                      account_code=code)

    def evm(label, bytecode, words):
        return EVM(directory / label, ['0x' + bytecode, *hooks], initial,
                   observer=leftover_observer(words, caller))

    routes = {'source': contract['bytecode']['object'],
              'compiled': next(iter(generated.values()))['evm']['bytecode']['object']}
    return caller, accounts, routes, evm, model


def replay_routes(calls, routes, evm, model, prefix=''):
    """Replay each EVM route and the model given that route's own leftover words."""
    plan = [[] for _ in calls]
    leftovers, rows, divergences = {}, {}, {}
    for route, bytecode in routes.items():
        words = leftovers[route] = {}
        node = evm(prefix + route, bytecode, words)
        node(calls, plan)
        frames = [frame for tx in calls for frame in words[tx['id']]]
        # The harness compares three routes; the EVM route stands on both sides of the model.
        result = replay_three_routes(calls, {'source': node, 'compiled': node,
                                             'model': model(f'{prefix}model-{route}', leftoverFrames=frames)})
        rows[route], divergences[route] = result['observations']['source'], result['divergences']
    return leftovers, rows, divergences


def require_own_words(divergences, directory):
    if any(divergences.values()):
        raise HarnessError(f'model differs from an EVM route given its own leftover words: {directory}')


def campaign(directory, count, seed, via_ir):
    caller, accounts, routes, evm, model = prepare(directory, via_ir, FIXTURE, DRIVER, CONTRACT)
    calls, lengths = transactions_for(count, seed, caller, accounts)
    plan = [[] for _ in calls]
    leftovers, rows, divergences = replay_routes(calls, routes, evm, model)
    # The word matters to a transaction exactly when changing it changes the outcome.
    fixed = [model(f'model-word-{word}', leftoverConstant=str(word))(calls, plan)
             for word in (0, 1, 0x0101)]
    outcome = lambda row: (row['status'], row['data'])
    decided = [tx['id'] for index, tx in enumerate(calls)
               if len({outcome(run[index]) for run in fixed}) > 1]
    report = {'transactions': calls, 'returnedBytes': lengths, 'leftoverWords': leftovers,
              'divergences': divergences, 'decidedByLeftover': decided, 'observations': rows,
              'seed': seed, 'viaIR': via_ir}
    write_json(directory / 'campaign.json', report)
    require_own_words(divergences, directory)
    disagreements = []
    for index, tx in enumerate(calls):
        exposes = tx['function'] == 'rawCall' and lengths[index] in (None, 0)
        if tx['id'] in decided:
            if lengths[index] not in (1, 31) and not exposes:
                raise HarnessError(f'{tx["id"]}: the leftover word decided a complete or empty return')
        elif not exposes and outcome(rows['source'][index]) != outcome(rows['compiled'][index]):
            raise HarnessError(f'{tx["id"]}: source and compiled contract disagree without a short return')
        if outcome(rows['source'][index]) != outcome(rows['compiled'][index]):
            disagreements.append(tx['id'])
    short = [i for i, tx in enumerate(calls) if tx['id'] in decided and tx['function'] == 'strictCall']
    if {rows['source'][i]['status'] for i in short} != {'ok', 'revert'}:
        raise HarnessError('short returns must be both accepted and rejected by the source contract')
    return {'transactions': len(calls), 'decidedByLeftover': len(decided),
            'sourceAndCompiledDiffer': len(disagreements)}


def repeated_reads(leftovers):
    """Transactions with two frames whose first words differ."""
    return sum(len({row['words'][0] for row in frames}) > 1 for frames in leftovers.values())


def batch_campaign(directory, count, seed, via_ir):
    caller, accounts, routes, evm, model = prepare(directory, via_ir, BATCH_FIXTURE, BATCH_DRIVER,
                                                   BATCH_CONTRACT)
    report = {'seed': seed, 'viaIR': via_ir, 'divergences': {}}
    differing = {}
    for part, calls in (('witness', batch_transactions(caller, accounts)),
                        ('random', random_batch_transactions(count, seed, caller, accounts))):
        leftovers, rows, divergences = replay_routes(calls, routes, evm, model, f'{part}-')
        report[part] = {'transactions': calls, 'leftoverWords': leftovers, 'observations': rows}
        report['divergences'][part] = divergences
        write_json(directory / 'campaign.json', report)
        require_own_words(divergences, directory)
        differing[part] = repeated_reads(leftovers['source'])
        if part == 'witness':
            source = rows['source']
            if ([row['status'] for row in source] != ['ok'] * 3 or
                    source[1]['data'] != '0x' + encode(['uint256', 'uint256'], [1, 0]).hex()):
                raise HarnessError('the source contract must complete both witness batches with hits == 1')
        elif {row['status'] for row in rows['source']} != {'ok', 'revert'}:
            raise HarnessError('random batches must both complete and revert')
    if differing['witness'] != 2 or not differing['random']:
        raise HarnessError('batches must hold different words at the first read of two frames')
    return {'transactions': len(calls) + 3, 'transactionsWithDifferentFirstWords': sum(differing.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--batch', action='store_true', help='frames entered by a self-delegated batch')
    parser.add_argument('--transactions', type=int, default=128)
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='scratch-output-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    summary = (batch_campaign if args.batch else campaign)(output, args.transactions, args.seed, not args.legacy)
    write_json(output / 'summary.json', {'passed': True, 'viaIR': not args.legacy, 'seed': args.seed,
        'batch': args.batch,
        **summary, 'scope': 'inline-assembly call output in an unwritten scratch word: each EVM route '
                            'against the model given that route\'s own leftover words'})
    print(f'scratch output call: model agrees with each EVM route on its own leftover words; {summary}; {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
