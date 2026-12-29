"""Inline-assembly `call` with output in an unwritten scratch word, through all three routes.

`ScratchOutputCallSequence.sol` calls with output range `0x00..0x20` without writing that word
first. A callee returning fewer than 32 bytes leaves the end of the word as the code generator
left it, so source and compiled contract may legitimately differ there. The model binds an
arbitrary word (`ByteExternalCall.Adversary.leftoverWord`); this campaign never picks one for it.
It reads word `0x00` at every such `CALL` from the execution trace of each EVM route and checks:

* source EVM = model run with the source's leftover words, exactly (status, data, storage, logs);
* compiled contract = model run with the compiled contract's leftover words, exactly;
* the transactions whose status or data change when the model's words change are listed as
  `decidedByLeftover`. No agreement between source and compiled contract is claimed for them.
  Each must contain a return of 1..31 bytes, or expose the word itself (`rawCall`). On every
  other transaction source and compiled contract must agree directly.

The callees are `ReentrantCallbackHook.sol` instances: 0, 1, 31, 32, 33 and 64 returned bytes,
`true`, `false`, other words, reverts with and without data and re-entry, plus an account
without code and an EOA.
"""
import argparse
from pathlib import Path
import random
import sys
import tempfile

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
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ScratchOutputCallSequence.sol"'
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


def leftover_observer(words):
    """Record the scratch word `0x00` the executing contract holds at each call into it."""
    def observe(node, record, ident, slots):
        trace = node.rpc('debug_traceTransaction', record['receipt']['transactionHash'],
                         {'enableMemory': True, 'disableStorage': True})
        found = []
        for step in trace['structLogs']:
            if step['op'] == 'CALL' and step['depth'] == 1:
                stack = [int(word, 16) for word in step['stack']]
                if (stack[-6], stack[-7]) == (0, 32):
                    found.append(str(int(step['memory'][0], 16)))
        if words.setdefault(ident, found) != found:
            raise HarnessError('leftover scratch words changed between replays')
        return node.observe(record, ident, slots)
    return observe


def campaign(directory, count, seed, via_ir):
    root = Path.cwd()
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count('viaIR := true') != 1:
        raise HarnessError('nonunique import anchor in model driver')
    driver = directory / 'Driver.lean'
    rendered = template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
    driver.write_text(rendered if via_ir else rendered.replace('viaIR := true', 'viaIR := false'))
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, HOOK.name: {'content': (root / HOOK).read_text()}},
        'settings': {**SETTINGS, 'viaIR': via_ir, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=SOLC)['contracts']
    contract = compiled['Sequence.sol'][CONTRACT]['evm']
    write_json(directory / 'selectors.json',
               [int(contract['methodIdentifiers'][s], 16) for s in roots(template)])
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
    calls, lengths = transactions_for(count, seed, caller, accounts)
    plan = [[] for _ in calls]

    def model(name, words):
        environment = {'program': PROGRAM, 'accounts': [str(int(a, 16)) for a in accounts],
                       'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000',
                       'leftoverWords': [[str(tx['timestamp']), words[tx['id']]] for tx in calls]}
        return Denote(directory / name, driver, caller, initial, byte_call_environment=environment,
                      account_code=code)

    leftovers, rows, divergences = {}, {}, {}
    for route, bytecode in (('source', contract['bytecode']['object']),
                            ('compiled', next(iter(generated.values()))['evm']['bytecode']['object'])):
        words = leftovers[route] = {}
        evm = EVM(directory / route, ['0x' + bytecode, *hooks], initial, observer=leftover_observer(words))
        evm(calls, plan)
        # The harness compares three routes; the EVM route stands on both sides of the model.
        result = replay_three_routes(calls, {'source': evm, 'compiled': evm,
                                             'model': model(f'model-{route}', words)})
        rows[route], divergences[route] = result['observations']['source'], result['divergences']
    # The word matters to a transaction exactly when changing it changes the outcome.
    counts = {tx['id']: max(3, len(leftovers['source'][tx['id']]), len(leftovers['compiled'][tx['id']]))
              for tx in calls}
    fixed = [model(f'model-word-{word}', {i: [str(word)] * n for i, n in counts.items()})(calls, plan)
             for word in (0, 1, 0x0101)]
    outcome = lambda row: (row['status'], row['data'])
    decided = [tx['id'] for index, tx in enumerate(calls)
               if len({outcome(run[index]) for run in fixed}) > 1]
    report = {'transactions': calls, 'returnedBytes': lengths, 'leftoverWords': leftovers,
              'divergences': divergences, 'decidedByLeftover': decided, 'observations': rows,
              'seed': seed, 'viaIR': via_ir}
    write_json(directory / 'campaign.json', report)
    if any(divergences.values()):
        raise HarnessError(f'model differs from an EVM route given its own leftover words: {directory}')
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--transactions', type=int, default=128)
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='scratch-output-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    summary = campaign(output, args.transactions, args.seed, not args.legacy)
    write_json(output / 'summary.json', {'passed': True, 'viaIR': not args.legacy, 'seed': args.seed,
        **summary, 'scope': 'inline-assembly call output in an unwritten scratch word: each EVM route '
                            'against the model given that route\'s own leftover words'})
    print(f'scratch output call: model agrees with each EVM route on its own leftover words; {summary}; {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
