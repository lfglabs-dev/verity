"""Inline-assembly scratch memory arena and `calldatacopy(ptr, calldatasize(), len)` zero-fill
(`Refs #3045`, `Refs #2620`): 3-route A/B/C differential validation (source EVM, Denote, compiled
model) across solc 0.8.34 and 0.8.38 x via-IR and legacy pipelines.

Exercises:
* Free-memory pointer (`0x40`, initialized to `0x80`) save (`scratchStart`), bump (`allocWords`,
  `allocNode`), even alignment (`add(ptr, and(ptr, 1))`), word alignment
  (`and(add(ptr, 0x1f), not(0x1f))`), 1-bit pointer tagging/untagging, and reset (`resetScratch`);
* Dirty-arena reuse (`dirtyArenaReuseProbe`): writes non-zero words into an arena block, resets
  `0x40`, verifies raw `allocWords` observes the stale bytes, then resets `0x40` and verifies
  `allocNode()` (`calldatacopy(node, calldatasize(), 0x180)`) zeroes every reused word;
* Byte-exact unaligned big-endian `mload` / `mstore` word overlap (`unalignedOverlapProbe`);
* Multi-node in-memory tree, explicit arena stack, linked relocation list, scalarized
  `ArenaFrame memory` struct, and storage commits (`executeArenaBatch`);
* Direct `calldatasize()` Yul builtin and dynamic-length zero-fill (`calldataSizeAndZeroBlockProbe`),
  including custom-error revert (`ZeroAllocation`) and dirty-`bool` ABI revert.

`--negative-control` omits the `0x180` zero-fill length on `allocNode()` on the model route only
and asserts that A/B/C detects the resulting dirty-arena divergence.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/YulMemoryArena.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulMemoryArenaCampaignModel.lean')
CONTRACT = 'ScratchArenaFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke"\n  entry "YulMemoryArena.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
DEPLOYED_CALLER = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
MAX_WORD = (1 << 256) - 1

NEGATIVE_SWAP = (
    '            calldatacopy(node, calldatasize(), 0x180)\n',
    '            calldatacopy(node, calldatasize(), 0)\n',
)

MINIMUM_TRANSACTIONS = 35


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

    # 1. Pointer invariants + custom-error revert (`words == 0`, `words > 16`).
    add('probePointerInvariants', ['uint256'], [1])
    add('probePointerInvariants', ['uint256'], [16])
    add('probePointerInvariants', ['uint256'], [0])
    add('probePointerInvariants', ['uint256'], [17])

    # 2. Dirty-arena reuse + `calldatacopy(node, calldatasize(), 0x180)` zero-fill.
    add('dirtyArenaReuseProbe', ['uint256', 'uint256'], [0, 0])
    add('dirtyArenaReuseProbe', ['uint256', 'uint256'], [0x1122334455667788, 0x99aabbccddeeff00])
    add('dirtyArenaReuseProbe', ['uint256', 'uint256'], [MAX_WORD, 1])

    # 3. Odd byte bump + `add(ptr, and(ptr, 1))` even align + 1-bit tag + word align + dirty bool ABI revert.
    add('evenAlignAndTagProbe', ['uint256', 'uint256', 'bool'],
        [0xa1b2c3d4e5f60718293a4b5c6d7e8f90112233445566778899aabbccddeeff00, 0xdeadbeefcafebabe, 0])
    add('evenAlignAndTagProbe', ['uint256', 'uint256', 'bool'],
        [MAX_WORD, 0x0102030405060708, 1])
    add('evenAlignAndTagProbe', ['uint256', 'uint256', 'bool'],
        [12345, 67890, 2])

    # 4. Byte-exact unaligned big-endian `mload` / `mstore` word overlap across byte shifts 1, 7, 16, 31.
    w0 = 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
    w1 = 0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f
    for s in (0, 6, 15, 30):
        add('unalignedOverlapProbe', ['uint256', 'uint256', 'uint256'], [w0, w1, s])

    # 5. Multi-node tree + linked relocation list + `ArenaFrame memory` + storage writes & getters.
    add('executeArenaBatch', ['uint256', 'uint256', 'uint256', 'uint256'], [10, 1000, 25, 40])
    add('storedRecords', ['uint256'], [10])
    add('committedDigest', [], [])
    add('committedCount', [], [])
    add('executeArenaBatch', ['uint256', 'uint256', 'uint256', 'uint256'], [42, MAX_WORD - 50, 99, 7])
    add('storedRecords', ['uint256'], [42])
    add('executeArenaBatch', ['uint256', 'uint256', 'uint256', 'uint256'], [10, 555, 0, MAX_WORD])
    add('storedRecords', ['uint256'], [10])
    add('committedDigest', [], [])
    add('committedCount', [], [])

    # 6. `calldatasize()` Yul builtin + dynamic zero-fill block sizes 1..4 words + checked overflow revert.
    for k in (0, 1, 2, 3):
        add('calldataSizeAndZeroBlockProbe', ['uint256'], [k])
    add('executeArenaBatch', ['uint256', 'uint256', 'uint256', 'uint256'], [MAX_WORD, 1, 2, 3])
    add('committedCount', [], [])
    add('probePointerInvariants', ['uint256'], [8])
    add('dirtyArenaReuseProbe', ['uint256', 'uint256'], [0xabcdef, 0x123456])

    # 7. Bounded Yul `for` loop with taken (`stopAt = 0`, `1`) and untaken (`stopAt = 9`) `break`
    #    over scratch-arena memory with `0x40` restoration after the loop.
    add('arenaLoopBreakProbe', ['uint256', 'uint256'], [0, 0x101])
    add('arenaLoopBreakProbe', ['uint256', 'uint256'], [1, 0x101])
    add('arenaLoopBreakProbe', ['uint256', 'uint256'], [9, 0x101])

    if len(calls) != MINIMUM_TRANSACTIONS:
        raise HarnessError(
            f'deterministic prefix length {len(calls)} != MINIMUM_TRANSACTIONS {MINIMUM_TRANSACTIONS}'
        )

    word_pool = [
        0, 1, 2, 7, 15, 31, 32, 0x80, 0x180, 0xdeadbeef,
        0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20,
        (1 << 128) - 1, MAX_WORD - 2, MAX_WORD - 1, MAX_WORD,
    ]
    while len(calls) < count:
        pick = rng.randrange(10)
        if pick == 0:
            add('probePointerInvariants', ['uint256'], [rng.choice([0, 1, 2, 4, 16, 17])])
        elif pick == 1:
            add('dirtyArenaReuseProbe', ['uint256', 'uint256'],
                [rng.choice(word_pool), rng.choice(word_pool)])
        elif pick == 2:
            add('evenAlignAndTagProbe', ['uint256', 'uint256', 'bool'],
                [rng.choice(word_pool), rng.choice(word_pool), rng.choice([0, 1, 1, 2])])
        elif pick == 3:
            add('unalignedOverlapProbe', ['uint256', 'uint256', 'uint256'],
                [rng.choice(word_pool), rng.choice(word_pool), rng.randrange(64)])
        elif pick in (4, 5):
            add('executeArenaBatch', ['uint256', 'uint256', 'uint256', 'uint256'],
                [rng.choice([1, 2, 10, 42, MAX_WORD]), rng.choice(word_pool),
                 rng.choice(word_pool), rng.choice(word_pool)])
        elif pick == 6:
            add('calldataSizeAndZeroBlockProbe', ['uint256'], [rng.randrange(16)])
        elif pick == 7:
            add('arenaLoopBreakProbe', ['uint256', 'uint256'],
                [rng.choice([0, 1, 2, 3, 4, 9]), rng.choice(word_pool)])
        elif pick == 8:
            add('storedRecords', ['uint256'], [rng.choice([0, 1, 2, 10, 42])])
        else:
            add(rng.choice(['committedDigest', 'committedCount']), [], [])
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
    calls = transactions_for(transactions, seed, DEPLOYED_CALLER, identifiers)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [code_a], []),
        'model': Denote(directory / 'B', driver, DEPLOYED_CALLER, []),
        'compiled': EVM(directory / 'C', [code_c], []),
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
              Path(tempfile.mkdtemp(prefix='yul-memory-arena-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'yul memory arena negative control did not diverge: {output}')
        print(f'yul memory arena negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'yul memory arena divergence: {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'pipeline': pipeline,
        'scope': 'inline-assembly scratch memory arena and calldatacopy(..., calldatasize(), ...) '
                 'zero-fill: source EVM / Denote / compiled model',
    })
    print(f'yul memory arena A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
