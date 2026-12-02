"""General bounded `while` / `for` loops and helper `continue` (#2709, #3045) through source EVM,
Denote and compiled model across solc 0.8.34 & 0.8.38 and via-IR & legacy.

The fixture (`GeneralWhileHelperContinueSequence.sol`) exercises:
- `#2709` `while (v != sentinel)` / `while (sentinel != v)` (both decreasing with checked
  underflow `Panic(0x11)` when `start < sentinel` and guarded increasing when `start <= sentinel`),
  plus array-index-bounded sentinel linked-map walks (`walkChainBounded`, including `Panic(0x32)`
  on cyclic or over-capacity chains);
- `#3045 (2c)` relational `while (h > shorterHeight + 1)` with compound panicking bounds and
  non-final `--depth` / `depth--` updates inside helper call arguments (`_readWord(buf, --d1)`);
- `#3045 (2b)` `continue` inside both root and inlined-helper `while` and `for` loops, including
  `continue` + `break` + early `return` in the same helper loop above 256 iterations;
- `#3045 (2a, 2d)` two-phase `while (true)` state machines (`phase == 0`), bidirectional
  `coord = goDown ? coord - 1 : coord + 1` loops, negated `!_isZeroDepth(depth)` / `!_cursorDone(c)`
  predicates, and bounded cursor `for` loops.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler (0.8.34
or 0.8.38). `--negative-control` replaces `continue;` with `break;` in `_helperForTriple` and
`--d1` with `d1--` in `popWordsPreAndPost` on the model route only, which must diverge.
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
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/GeneralWhileHelperContinueSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/GeneralWhileHelperContinueSequenceModel.lean')
CONTRACT = 'GeneralWhileHelperContinueFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "GeneralWhileHelperContinueSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
MAX_U256 = (1 << 256) - 1
NEGATIVE_SWAPS = (
    ('uint256 w = _readWord(buf, --d1);', 'uint256 w = _readWord(buf, d1--);'),
    ('if (i == skipAt) {\n                continue;\n            }',
     'if (i == skipAt) {\n                break;\n            }'),
)

ADDR_A = '0x' + '00' * 19 + '11'
ADDR_B = '0x' + '00' * 19 + '22'
ADDR_C = '0x' + '00' * 19 + '33'
ADDR_D = '0x' + '00' * 19 + '44'
ADDR_ZERO = '0x' + '00' * 20

# Deterministic prefix covers every loop shape, revert/panic boundary, >256 early exit, and readState().
MINIMUM_TRANSACTIONS = 45


def transactions_for(count, seed, target):
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        signature = f'{function}({",".join(types)})'
        encoded = encode(types, values) if types else b''
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({
            'id': str(index),
            'function': function,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': '0x' + keccak(text=signature)[:4].hex() + encoded.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': 2 + index,
        })

    # 1. Seed linked chain & test bounded sentinel walk (#2709)
    add('walkChainBounded', ['uint256', 'address'], [4, ADDR_ZERO])  # empty chain
    add('seedChain', ['address[]'], [[ADDR_A, ADDR_B, ADDR_C, ADDR_D]])
    add('walkChainBounded', ['uint256', 'address'], [4, ADDR_B])     # exact capacity + continue skip
    add('walkChainBounded', ['uint256', 'address'], [6, ADDR_ZERO])  # spare capacity
    add('walkChainBounded', ['uint256', 'address'], [2, ADDR_ZERO])  # Panic(0x32): cap < chain len
    # Introduce a cycle and verify `walkChainBounded` panics 0x32 cleanly at `idx == cap`
    add('setRawLink', ['address', 'address'], [ADDR_C, ADDR_A])
    add('walkChainBounded', ['uint256', 'address'], [5, ADDR_ZERO])  # Panic(0x32) on cycle
    # Restore acyclic chain
    add('seedChain', ['address[]'], [[ADDR_A, ADDR_B, ADDR_C]])

    # 2. Arithmetic sentinel loops (#2709)
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [9, 4, False])   # decreasing ok
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [4, 4, False])   # 0 iterations
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [2, 5, False])   # Panic(0x11) underflow
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [3, 8, True])    # guarded increasing ok
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [9, 4, True])    # require revert

    # 3. Relational `while (h > shorterHeight + 1)` with compound panicking bound (#3045 2c)
    add('relationalHeightWalk', ['uint256', 'uint256', 'uint256'], [10, 3, 6])
    add('relationalHeightWalk', ['uint256', 'uint256', 'uint256'], [4, 3, 99])
    add('relationalHeightWalk', ['uint256', 'uint256', 'uint256'], [10, MAX_U256, 0])  # Panic(0x11)

    # 4. Non-final `--d1` vs `d2--` inside helper call args (#3045 2c)
    add('popWordsPreAndPost', ['uint256[]', 'uint256', 'uint256', 'uint256'],
        [[11, 22, 33, 44, 55], 5, 33, 22])
    add('popWordsPreAndPost', ['uint256[]', 'uint256', 'uint256', 'uint256'],
        [[7, 8, 9], 0, 99, 99])
    add('popWordsPreAndPost', ['uint256[]', 'uint256', 'uint256', 'uint256'],
        [[7, 8], 3, 99, 99])  # Panic(0x32) out-of-bounds

    # 5. Helper & root `continue` + `break` + `return` (including n > 256!) (#3045 2b)
    add('helperAndRootJumps', ['uint256', 'uint256', 'uint256', 'uint256'], [8, 5, 2, 99])
    add('helperAndRootJumps', ['uint256', 'uint256', 'uint256', 'uint256'], [8, 6, 1, 3])
    add('helperAndRootJumps', ['uint256', 'uint256', 'uint256', 'uint256'], [600, 598, 100, 595])
    add('helperAndRootJumps', ['uint256', 'uint256', 'uint256', 'uint256'], [0, 0, 0, 0])

    # 6. Two-phase `while (true)`, bidirectional `coord`, and bounded cursor `for` (#3045 2a, 2d)
    add('stateMachineBidirAndCursorFor', ['uint256'] * 6, [2, 3, 14, 7, 8, 99])     # down + full phase
    add('stateMachineBidirAndCursorFor', ['uint256'] * 6, [7, 2, 16, 2, 11, 13])    # up + early return
    add('stateMachineBidirAndCursorFor', ['uint256'] * 6, [10, 2, 5, 10, 99, 99])   # 0-step break
    add('stateMachineBidirAndCursorFor', ['uint256'] * 6, [2, 0, 10, 5, 99, 99])    # step == 0 revert
    add('stateMachineBidirAndCursorFor', ['uint256'] * 6, [MAX_U256 - 1, 5, MAX_U256, 2, 0, 0])  # Panic(0x11)

    # 7. Short-circuit `&&` panicking bounds, `stepBeforeGuard` equality exits, and `buf[idx++]`
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [0, False, 5, MAX_U256])
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [0, True, 5, MAX_U256])  # Panic(0x11)
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [1, False, 5, MAX_U256])
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [2, True, 5, 5])         # Panic(0x11)
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [2, True, 7, 5])         # hits 5
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [3, True, 5, 5])         # uint8 Panic(0x11)
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [3, True, 5, 9])         # uint8 hits 9
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [4, True, 12, 3])        # uint8 bidir down & up
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [5, True, 0x101, 10])    # dirty uint8 stride = 1
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [5, True, 0x100, 10])    # dirty uint8 stride = 0 revert
    add('shortCircuitAndEqStepEdges', ['uint256', 'bool', 'uint256', 'uint256'], [6, True, 0x100, 20])    # dirty uint8 phase = 0x100 -> 0

    # 8. Additional edge combinations + final state check
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [0, 0, False])
    add('sentinelStep', ['uint256', 'uint256', 'bool'], [0, 1, False])  # Panic(0x11) at 0
    add('relationalHeightWalk', ['uint256', 'uint256', 'uint256'], [2, 5, 0])
    add('popWordsPreAndPost', ['uint256[]', 'uint256', 'uint256', 'uint256'],
        [[100, 200, 300], 2, 200, 999])
    add('walkChainBounded', ['uint256', 'address'], [4, ADDR_A])
    add('readState', [], [])

    addr_pool = [ADDR_A, ADDR_B, ADDR_C, ADDR_D, ADDR_ZERO]
    while len(calls) < count:
        choice = rng.randrange(7)
        if choice == 0:
            ln = rng.randrange(0, 5)
            items = rng.sample([ADDR_A, ADDR_B, ADDR_C, ADDR_D], ln)
            add('seedChain', ['address[]'], [items])
        elif choice == 1:
            add('walkChainBounded', ['uint256', 'address'],
                [rng.randrange(0, 7), rng.choice(addr_pool)])
        elif choice == 2:
            s = rng.randrange(0, 12)
            v = rng.randrange(0, 12)
            add('sentinelStep', ['uint256', 'uint256', 'bool'], [v, s, bool(rng.randrange(2))])
        elif choice == 3:
            h = rng.randrange(0, 15)
            sh = rng.choice([rng.randrange(0, 15), MAX_U256])
            add('relationalHeightWalk', ['uint256', 'uint256', 'uint256'],
                [h, sh, rng.randrange(0, 15)])
        elif choice == 4:
            arr = [rng.randrange(1, 50) for _ in range(rng.randrange(0, 7))]
            take = rng.randrange(0, len(arr) + 2)
            skip_v = rng.choice(arr + [999])
            stop_v = rng.choice(arr + [999])
            add('popWordsPreAndPost', ['uint256[]', 'uint256', 'uint256', 'uint256'],
                [arr, take, skip_v, stop_v])
        elif choice == 5:
            n = rng.choice([rng.randrange(0, 14), 300 + rng.randrange(0, 20)])
            if n > 256:
                ret_at = n - rng.randrange(1, 6)
                add('helperAndRootJumps', ['uint256'] * 4,
                    [n, n - 1, 5, ret_at])
            else:
                add('helperAndRootJumps', ['uint256'] * 4,
                    [n, rng.randrange(0, 14), rng.randrange(0, 14), rng.randrange(0, 14)])
        else:
            start = rng.randrange(0, 10)
            step = rng.randrange(0, 5)
            target_v = rng.randrange(0, 18)
            init_c = rng.randrange(0, 12)
            add('stateMachineBidirAndCursorFor', ['uint256'] * 6,
                [start, step, target_v, init_c, rng.randrange(0, 18), rng.randrange(0, 18)])
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    if any(source.count(before) != 1 for before, _ in NEGATIVE_SWAPS):
        raise HarnessError('nonunique negative-control anchor')
    (directory / 'Sequence.sol').write_text(source)
    model_source = source
    if negative_control:
        for before, after in NEGATIVE_SWAPS:
            model_source = model_source.replace(before, after)
    (directory / 'ModelSequence.sol').write_text(model_source)
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'osaka', 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = [s.replace('«', '').replace('»', '') for s in roots(template)]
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
    target = address(0)
    calls = transactions_for(transactions, seed, target)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code]),
        'model': Denote(directory / 'B', driver, target),
        'compiled': EVM(directory / 'C', [compiled_code]),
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
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    return 0, report


def main():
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
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every loop shape and boundary')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='general-while-helper-continue-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'general-while-helper-continue negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'general-while-helper-continue ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'general-while-helper-continue ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
