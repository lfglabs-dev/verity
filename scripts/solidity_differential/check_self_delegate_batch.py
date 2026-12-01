"""In-place self-`delegatecall` batching (`executeBatch`) with transient flag, hashed transient
deferred-check queue, UDVT `nonReentrant` guard, nested external `CALL`/`STATICCALL`, and
post-loop solvency checks across source EVM, Denote, and compiled model.

Covers:
- Two-action batch `[borrow(struct, bytes), deposit(address, uint256)]` succeeding with
  queued transient solvency checks drained after `_inBatch = false`;
- Failing 2nd action reverting with custom error (`ZeroAmount`), `Error("batch-error")`,
  empty revert (`ExecutionFailed()`), and nested external `CALL` revert (`EngineRejected`),
  rolling back persistent, engine, and transient state while bubbling exact revert bytes;
- Post-loop solvency failure (`Insolvent(account)`) rolling back the whole batch;
- Disallowed selectors (`executeBatch` re-invoking `executeBatch`, unknown selector,
  `< 4`-byte payload) both through `_isBatchable` and through `dispatchRaw`;
- Direct non-batch `borrow` observing `_inBatch == false` after completed or reverted batches.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler
(0.8.34 by default). `--negative-control` omits `_drainChecks();` on the model route only,
which must diverge on the insolvent-batch transaction.
"""
import argparse
import hashlib
from pathlib import Path
import random
import re
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/SelfDelegateBatchSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/SelfDelegateBatchSequenceModel.lean')
CONTRACT = 'SelfDelegateBatchFixture'
ENGINE_CONTRACT = 'MockSolvencyEngine'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "SelfDelegateBatchSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
USER_A = '0x000000000000000000000000000000000000a001'
USER_B = '0x000000000000000000000000000000000000b002'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
MINIMUM_TRANSACTIONS = 32


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def roots(template):
    found = re.findall(r'^  function (\w+\([^)]*\))$', template, re.M)
    if not found:
        raise HarnessError('model driver lists no imported roots')
    out = []
    for sig in found:
        clean = sig.replace('«', '').replace('»', '')
        # Solidity ABI methodIdentifiers uses tuple type for struct parameters.
        clean = clean.replace('SelfDelegateBatchFixture.BorrowSpec', '(address,uint256,bytes)')
        out.append(clean)
    return out


def call_payload(function, types, values):
    return keccak(text=function)[:4] + encode(types, values)


def transactions_for(count, seed, caller, engine):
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
                      'blockNumber': 3 + index})

    def dep(user, amt):
        return call_payload('deposit(address,uint256)', ['address', 'uint256'], [user, amt])

    def bor(user, amt, note):
        return call_payload('borrow((address,uint256,bytes))',
                            ['(address,uint256,bytes)'], [(user, amt, note)])

    fail_empty = call_payload('failEmpty()', [], [])
    fail_string = call_payload('failString()', [], [])
    reinvoke_batch = call_payload('executeBatch(bytes[])', ['bytes[]'], [[]])
    unknown_sel = bytes.fromhex('deadbeef')
    short_payload = bytes.fromhex('1234')

    # 0. Wire mock engine.
    add('setEngine(address)', ['address'], [engine])
    # 1. Two-action batch: borrow first (temporarily insolvent!) then deposit -> succeeds after drain!
    add('executeBatch(bytes[])', ['bytes[]'], [[bor(USER_A, 50, b'hi'), dep(USER_A, 60)]])
    add('readAccount(address)', ['address'], [USER_A])
    # 2. Direct non-batch borrow observing `_inBatch == false`:
    #    - within solvency (bal 60 >= debt 50+10): succeeds
    add('borrow((address,uint256,bytes))', ['(address,uint256,bytes)'], [(USER_A, 10, b'dir')])
    add('readAccount(address)', ['address'], [USER_A])
    #    - insolvent direct borrow (bal 60 < debt 60+5): immediate revert
    add('borrow((address,uint256,bytes))', ['(address,uint256,bytes)'], [(USER_A, 5, b'bad')])
    add('readAccount(address)', ['address'], [USER_A])
    # 3. Post-loop solvency failure inside batch: both subcalls succeed, `_drainChecks` reverts -> rollback!
    add('executeBatch(bytes[])', ['bytes[]'], [[bor(USER_B, 80, b'notes'), dep(USER_B, 30)]])
    add('readAccount(address)', ['address'], [USER_B])
    # 4. Second action reverts with custom error `ZeroAmount()` -> bubbles & rolls back 1st action!
    add('executeBatch(bytes[])', ['bytes[]'], [[dep(USER_B, 40), dep(USER_B, 0)]])
    add('readAccount(address)', ['address'], [USER_B])
    # 5. Second action reverts with `Error("batch-error")` -> bubbles & rolls back!
    add('executeBatch(bytes[])', ['bytes[]'], [[dep(USER_B, 40), fail_string]])
    add('readAccount(address)', ['address'], [USER_B])
    # 6. Second action reverts empty -> turns into `ExecutionFailed()` & rolls back!
    add('executeBatch(bytes[])', ['bytes[]'], [[dep(USER_B, 40), fail_empty]])
    add('readAccount(address)', ['address'], [USER_B])
    # 7. Nested external `CALL` revert (`delta == 999` -> `EngineRejected(999)`) -> bubbles & rolls back!
    add('executeBatch(bytes[])', ['bytes[]'], [[dep(USER_B, 40), dep(USER_B, 999)]])
    add('readAccount(address)', ['address'], [USER_B])
    # 8. Disallowed selectors in `executeBatch`: self-reinvocation, unknown selector, <4-byte payload.
    add('executeBatch(bytes[])', ['bytes[]'], [[reinvoke_batch]])
    add('executeBatch(bytes[])', ['bytes[]'], [[unknown_sel]])
    add('executeBatch(bytes[])', ['bytes[]'], [[short_payload]])
    # 9. Direct `dispatchRaw` with unknown selector and <4-byte payload (empty revert) + valid call.
    add('dispatchRaw(bytes)', ['bytes'], [unknown_sel])
    add('dispatchRaw(bytes)', ['bytes'], [short_payload])
    add('dispatchRaw(bytes)', ['bytes'], [dep(USER_B, 25)])
    add('readAccount(address)', ['address'], [USER_B])
    # 10. Multi-account queued checks with duplicate account in same batch (dedup in `_queueCheck`).
    add('executeBatch(bytes[])', ['bytes[]'],
        [[bor(USER_B, 10, b'a'), bor(USER_B, 10, b'bb'), dep(USER_A, 15)]])
    add('readAccount(address)', ['address'], [USER_A])
    add('readAccount(address)', ['address'], [USER_B])
    # 11. Direct non-batch borrow after reverted/completed batches confirms `_inBatch == false`.
    add('borrow((address,uint256,bytes))', ['(address,uint256,bytes)'], [(USER_B, 10, b'post')])
    add('readAccount(address)', ['address'], [USER_B])

    users = [USER_A, USER_B]
    while len(calls) < count:
        choice = rng.randrange(5)
        user = rng.choice(users)
        if choice == 0:
            amt1 = rng.choice([0, 5, 10, 25, 999])
            amt2 = rng.choice([0, 10, 30, 50])
            note = bytes([rng.randrange(256) for _ in range(rng.randrange(0, 12))])
            items = [bor(user, amt1, note), dep(user, amt2)]
            if rng.randrange(4) == 0:
                items.append(rng.choice([fail_empty, fail_string]))
            add('executeBatch(bytes[])', ['bytes[]'], [items])
        elif choice == 1:
            add('deposit(address,uint256)', ['address', 'uint256'],
                [user, rng.choice([0, 1, 15, 40, 999])])
        elif choice == 2:
            note = bytes([rng.randrange(256) for _ in range(rng.randrange(0, 8))])
            add('borrow((address,uint256,bytes))', ['(address,uint256,bytes)'],
                [(user, rng.choice([0, 5, 20]), note)])
        elif choice == 3:
            add('dispatchRaw(bytes)', ['bytes'],
                [rng.choice([unknown_sel, short_payload, dep(user, 7), fail_empty])])
        else:
            add('readAccount(address)', ['address'], [user])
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
        if '_drainChecks();' not in model_source:
            raise HarnessError('negative control target missing')
        model_source = model_source.replace('_drainChecks();', '', 1)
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
    engine_contract = compiled[ENGINE_CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    signatures = roots(template)
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in signatures])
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
    engine_byte = '0x' + engine_contract['evm']['bytecode']['object']
    engine_runtime = '0x' + engine_contract['evm']['deployedBytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = address(0)
    engine = address(1)
    calls = transactions_for(transactions, seed, caller, engine)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'self-delegate-batch-engine-v1',
                   'gas': '1000000',
                   'engine': str(int(engine, 16))}
    adapters = {
        'source': EVM(directory / 'A', [caller_a, engine_byte], ()),
        'model': Denote(directory / 'B', driver, caller, (),
                        byte_call_environment=environment,
                        account_code=[(engine, engine_runtime)]),
        'compiled': EVM(directory / 'C', [caller_c, engine_byte], ())}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed, 'solc': solc_version,
              'legacy': legacy, 'negativeControl': negative_control,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (0 if result['divergences'] else 1), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    if not any(row['status'] == 'revert' and row['data'] == '0x' for row in rows):
        raise HarnessError('campaign must exercise empty revert')
    if not any(row['status'] == 'revert' and len(row['data']) > 2 + 8 * 2 for row in rows):
        raise HarnessError('campaign must exercise multi-word revert bubbling')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2915)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every batch shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='self-delegate-batch-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'self-delegate-batch negative control did not diverge: {output}')
        print(f'self-delegate-batch negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'self-delegate-batch divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pipeline': pipeline,
        'scope': 'in-place self-delegatecall batching with transient flag, deferred checks, '
                 'nested external calls: source EVM / Denote / compiled model'})
    print(f'self-delegate-batch A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
