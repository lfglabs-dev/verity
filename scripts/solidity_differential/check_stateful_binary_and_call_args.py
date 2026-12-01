"""Stateful internal helper calls in arithmetic binary operations and multi-argument
helper calls (#3050): 3-route A/B/C differential validation (source EVM, Denote, compiled
model) across solc 0.8.34 and 0.8.38 x via-IR and legacy pipelines.

Exercises:
* `CounterMathExample.scaleDown` (`(a * FACTOR) / stepCounter()`) and `scaleUp`
  (`_ceilDiv(b * stepCounter(), FACTOR)`);
* Overflow (`Panic(0x11)`) and division-by-zero (`Panic(0x12)`) vs stateful helper custom
  revert (`StepHalted`) across via-IR (left-to-right) and legacy (right-to-left);
* Mutable state read vs helper mutation (`index * stepCounter()` and `stepCounter() * index`),
  checked `+`, `-`, `%`, unchecked `+`, `-`, `*`, and signed `int256` arithmetic;
* Positional multi-argument internal helper calls (`_ceilDiv`, `_combinePair`, `_recordPair`,
  `_splitPair`) with competing reverts, two stateful helpers, pre/post state reads, and
  writable locals;
* Short-circuit `&&` and `||` with stateful/reverting right-hand operands.

`--negative-control` swaps `index * stepCounter()` to `stepCounter() * index` on the model
route only and asserts that A/B/C detects the resulting divergence.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import random
import re
import sys
import tempfile

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/StatefulBinaryAndCallArgs.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StatefulBinaryAndCallArgsSequenceModel.lean')
CONTRACT = 'CounterMathExample'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StatefulBinaryAndCallArgs.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
DEPLOYED_CALLER = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
MAX_WORD = (1 << 256) - 1
SLOT0 = '0x' + '00' * 32
FACTOR_HEX = '0x' + (10_000).to_bytes(32, 'big').hex()

NEGATIVE_SWAP = ('return index * stepCounter();', 'return stepCounter() * index;')

MINIMUM_TRANSACTIONS = 40


def solc_binary(version: str) -> Path:
    name = f'solc-{version}'
    for base in (WORKSPACE, ROOT):
        candidate = base / '.lake/solidity-import' / name
        if candidate.is_file():
            return candidate
    raise HarnessError(f'missing pinned compiler {name}')


def roots(template: str) -> list[str]:
    out = []
    for line in template.splitlines():
        m = re.match(r'^\s*function\s+([A-Za-z0-9_]+\([^)]*\))\s*$', line)
        if m:
            out.append(m.group(1).replace(' ', ''))
    if not out:
        raise HarnessError('no imported function signatures found in driver template')
    return out


def to_word(val: int) -> int:
    return val % (1 << 256)


def transactions_for(count: int, seed: int, target: str, identifiers: dict[str, str]) -> list[dict]:
    rng = random.Random(seed)
    calls: list[dict] = []

    def add(function: str, types: list[str], raw_values: list[int], ts_delta: int = 1) -> None:
        idx = len(calls)
        sig = f'{function}({",".join(types)})'
        if sig not in identifiers:
            raise HarnessError(f'missing method identifier for {sig}')
        words = [to_word(v) for v in raw_values]
        encoded = b''.join(w.to_bytes(32, 'big') for w in words)
        prev_ts = calls[-1]['timestamp'] if calls else 1000000100
        calls.append({
            'id': str(idx),
            'function': function,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': '0x' + identifiers[sig] + encoded.hex(),
            'value': '0x0',
            'timestamp': prev_ts + max(1, ts_delta),
            'blockNumber': 2 + idx,
        })

    # Deterministic prefix covering every #3050 acceptance case:
    # 1. `scaleDown` and `scaleUp` on initial `index = FACTOR` and advancing timestamps.
    add('scaleDown', ['uint256'], [3], ts_delta=5)
    add('scaleUp', ['uint256'], [7], ts_delta=5)
    add('readState', [], [])

    # 2. Overflow (`a * FACTOR` -> Panic 0x11) vs helper custom revert (`StepHalted`),
    #    plus division by zero (`Panic 0x12`) when `_guardedStep` returns 0.
    add('configure', ['uint256', 'uint256', 'int256'], [9, 1000000120, -15])
    add('guardedScaleDown', ['uint256', 'bool', 'uint256'], [MAX_WORD, 1, 5])
    add('guardedScaleDown', ['uint256', 'bool', 'uint256'], [MAX_WORD, 0, 5])
    add('guardedScaleDown', ['uint256', 'bool', 'uint256'], [4, 1, 5])
    add('configure', ['uint256', 'uint256', 'int256'], [0, 1000000130, 0])
    add('guardedScaleDown', ['uint256', 'bool', 'uint256'], [4, 0, 0])
    add('guardedScaleDown', ['uint256', 'bool', 'uint256'], [MAX_WORD, 0, 0])

    # 3. Mutable storage read vs helper mutation (`index * stepCounter()` and `stepCounter() * index`).
    add('configure', ['uint256', 'uint256', 'int256'], [3, 1000000130, 20])
    add('mulIndexBeforeStep', [], [], ts_delta=10)
    add('readState', [], [])
    add('configure', ['uint256', 'uint256', 'int256'], [3, 1000000150, -7])
    add('mulStepBeforeIndex', [], [], ts_delta=10)
    add('readState', [], [])

    # 4. Checked `+`, `-`, `%`, unchecked `+`, `-`, `*`, and signed arithmetic.
    add('arithMix', ['uint256'], [250])
    add('uncheckedDiffBoth', ['bool', 'bool'], [0, 0])
    add('uncheckedDiffBoth', ['bool', 'bool'], [1, 1])
    add('signedScaleAdd', ['int256'], [-12])
    add('signedScaleAdd', ['int256'], [(1 << 255) - 1])
    add('readState', [], [])

    # 5. Multi-argument helper calls (`guardedScaleUp` and `callOrderProbe` modes 0..5).
    add('configure', ['uint256', 'uint256', 'int256'], [4, 1000000200, 3])
    add('guardedScaleUp', ['uint256', 'bool', 'uint256', 'uint256'], [MAX_WORD, 0, 5, 0])
    add('guardedScaleUp', ['uint256', 'bool', 'uint256', 'uint256'], [MAX_WORD, 1, 5, 0])
    add('guardedScaleUp', ['uint256', 'bool', 'uint256', 'uint256'], [5, 0, 3, 0])
    add('guardedScaleUp', ['uint256', 'bool', 'uint256', 'uint256'], [5, 0, 3, 7])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [0, 0, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [0, 0, 1, 1])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [1, 0, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [2, 0, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [3, 11, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [4, 0, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [5, 9, 0, 0])
    add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'], [5, 0, 0, 0])

    # 6. Short-circuit `&&` and `||` + dirty bool ABI rejection.
    add('shortCircuitProbe', ['bool', 'bool', 'bool', 'bool'], [0, 0, 1, 1])
    add('shortCircuitProbe', ['bool', 'bool', 'bool', 'bool'], [1, 1, 1, 0])
    add('shortCircuitProbe', ['bool', 'bool', 'bool', 'bool'], [0, 1, 1, 1])
    add('shortCircuitProbe', ['bool', 'bool', 'bool', 'bool'], [1, 0, 0, 1])
    add('shortCircuitProbe', ['bool', 'bool', 'bool', 'bool'], [2, 0, 0, 0])

    if len(calls) != MINIMUM_TRANSACTIONS:
        raise HarnessError(
            f'deterministic prefix length {len(calls)} != MINIMUM_TRANSACTIONS {MINIMUM_TRANSACTIONS}'
        )

    word_pool = [0, 1, 2, 3, 7, 10, 999, 10_000, (1 << 128) - 1, MAX_WORD - 1, MAX_WORD]
    signed_pool = [-100, -1, 0, 1, 42, -(1 << 255), (1 << 255) - 1]
    while len(calls) < count:
        pick = rng.randrange(11)
        ts_step = rng.choice([1, 3, 12])
        if pick == 0:
            add('scaleDown', ['uint256'], [rng.choice(word_pool)], ts_delta=ts_step)
        elif pick == 1:
            add('scaleUp', ['uint256'], [rng.choice(word_pool)], ts_delta=ts_step)
        elif pick == 2:
            add('guardedScaleDown', ['uint256', 'bool', 'uint256'],
                [rng.choice(word_pool), rng.randrange(2), rng.choice([0, 1, 5, 25])],
                ts_delta=ts_step)
        elif pick == 3:
            add('guardedScaleUp', ['uint256', 'bool', 'uint256', 'uint256'],
                [rng.choice(word_pool), rng.randrange(2), rng.choice([1, 4, 9]), rng.choice([0, 1, 7, 100])],
                ts_delta=ts_step)
        elif pick == 4:
            add('mulIndexBeforeStep', [], [], ts_delta=ts_step)
        elif pick == 5:
            add('mulStepBeforeIndex', [], [], ts_delta=ts_step)
        elif pick == 6:
            add('arithMix', ['uint256'], [rng.choice([0, 50, 500, MAX_WORD])], ts_delta=ts_step)
        elif pick == 7:
            add('uncheckedDiffBoth', ['bool', 'bool'], [rng.randrange(2), rng.randrange(2)], ts_delta=ts_step)
        elif pick == 8:
            add('signedScaleAdd', ['int256'], [rng.choice(signed_pool)], ts_delta=ts_step)
        elif pick == 9:
            add('callOrderProbe', ['uint256', 'uint256', 'bool', 'bool'],
                [rng.randrange(6), rng.choice([0, 1, 5, 19]), rng.randrange(2), rng.randrange(2)],
                ts_delta=ts_step)
        else:
            add('readState', [], [], ts_delta=ts_step)
    return calls


def campaign(directory: Path, transactions: int, seed: int, shrink_attempts: int,
             solc_version: str, legacy: bool, negative_control: bool = False):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = solc_binary(solc_version)
    source = (WORKSPACE / FIXTURE).read_text()
    template = (WORKSPACE / DRIVER).read_text()
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    before, after = NEGATIVE_SWAP
    if source.count(before) != 1:
        raise HarnessError('nonunique negative-control anchor')
    (directory / 'Sequence.sol').write_text(source)
    model_source = source.replace(before, after, 1) if negative_control else source
    (directory / 'ModelSequence.sol').write_text(model_source)
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(
        template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
        .replace(PROFILE, profile)
    )
    settings = {
        'evmVersion': 'osaka',
        'viaIR': not legacy,
        'optimizer': {'enabled': True, 'runs': 466},
        'metadata': {'bytecodeHash': 'none'},
    }
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object',
                             'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']
    target_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = target_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    code_a = '0x' + target_contract['evm']['bytecode']['object']
    code_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    initial = [(DEPLOYED_CALLER, SLOT0, FACTOR_HEX)]
    calls = transactions_for(transactions, seed, DEPLOYED_CALLER, identifiers)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [code_a], initial),
        'model': Denote(directory / 'B', driver, DEPLOYED_CALLER, initial),
        'compiled': EVM(directory / 'C', [code_c], initial),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
        'seed': seed,
        'solc': solc_version,
        'legacy': legacy,
        'negativeControl': negative_control,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (0 if result['divergences'] else 1), report
    if result['divergences']:
        reduced = shrink_sequence(
            calls,
            lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts,
        )
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    return 0, report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions required')
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='stateful-binary-call-args-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'stateful binary/call-arg negative control did not diverge: {output}')
        print(f'stateful binary/call-arg negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'stateful binary/call-arg divergence: {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'pipeline': pipeline,
        'scope': 'stateful internal helper calls in arithmetic binary operations and multi-argument '
                 'helper calls: source EVM / Denote / compiled model',
    })
    print(f'stateful binary/call-arg A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
