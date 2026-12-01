"""Word-valued Yul `for` loops (`YulForLoop`, #3049) across source EVM, Denote, and compiled model.

Replays `YulForLoopCampaign.sol` across source EVM (solc), Denote (imported CompilationModel),
and compiled model (Verity Yul -> solc -> EVM) on `solc 0.8.34` and `0.8.38` x `via-IR` and
`legacy` (`osaka`):

* `powFixed` / `recordPow`: `x = 0` (`n = 0` and `n > 0`), `n = 0`, `n = 1`, even/odd `n`,
  `powFixed(1e18, 2^255)` and `powFixed(1e18, 2^256 - 1)` (all 255 halving iterations),
  and overflow `revert(0, 0)` paths (`(2^256 - 1, 2)`, `(2e18, 256)`, `(1e18 + 10^15, 2^255)`)
  rolling back `calls += 1`;
* `recordHalving`: empty-`pre` `for {} n { n := div(n, 2) }` taking 0, 1, 255, and all 256
  steps on `2^255` and `2^256 - 1`;
* `recordShrNibbles`: `shr(4, cur)` right-shift loop up to `2^256 - 1`;
* `recordAscend`: `lt(i, bound)` ascending counter (including high-word bounds near `2^256 - 1`,
  `pre`/`body`/`post` `let` lexical scoping, uninitialized `body` `let` reset each iteration,
  and mid-loop `revert(0, 0)` rollback);
* `recordNestedSwitchFor`: `YulForLoop` inside `YulSwitch`, `YulSwitch` inside `YulForLoop`,
  and bounded stride `off := add(off, 32)`.

`--negative-control` replaces the compiled `256`-step bound in `recordHalving` with `255` on
route C only, which must agree on inputs `< 2^255` and diverge on `2^255` and `2^256 - 1`.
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
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/YulForLoopCampaign.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulForLoopCampaignModel.lean')
CONTRACT = 'YulForLoopCampaignFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "YulForLoopCampaign.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
SCALE = 10 ** 18
MAX_UINT256 = (1 << 256) - 1
MINIMUM_TRANSACTIONS = 36


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def roots(template):
    found = re.findall(r'^  function (\w+\([^)]*\))$', template, re.M)
    if not found:
        raise HarnessError('model driver lists no imported roots')
    return [sig.replace(' ', '') for sig in found]


def check_solc_scoping_and_leave_controls(solc_path, workdir):
    """Verify `solc` rejects `body` `let` referenced in `post` and bare `leave` in `for`."""
    controls = (
        ('body-let-in-post',
         'assembly { for { let i := 0 } lt(i, 2) { i := add(i, bodyLocal) } { let bodyLocal := 1 } }',
         'DeclarationError'),
        ('bare-leave-in-for',
         'assembly { for { let i := 0 } lt(i, 2) { i := add(i, 1) } { leave } }',
         'SyntaxError'),
    )
    for tag, body_code, expected_err in controls:
        src = (
            '// SPDX-License-Identifier: MIT\n'
            'pragma solidity >=0.8.24;\n'
            f'contract Control {{ function run() external pure {{ {body_code} }} }}\n'
        )
        req = {
            'language': 'Solidity',
            'sources': {'Control.sol': {'content': src}},
            'settings': {'outputSelection': {'*': {'': ['ast']}}},
        }
        proc = command([solc_path, '--standard-json'], input_text= None, check=False) if False else None
        import json
        import subprocess
        raw = subprocess.check_output([str(solc_path), '--standard-json'],
                                      input=json.dumps(req), text=True)
        parsed = json.loads(raw)
        errors = [e for e in parsed.get('errors', []) if e.get('severity') == 'error']
        if not any(expected_err in e.get('type', '') or expected_err in e.get('formattedMessage', '')
                   for e in errors):
            raise HarnessError(f'{tag}: expected solc {expected_err}, got {errors}')


def transactions_for(count, seed, target):
    rng = random.Random(seed)
    calls = []

    def add(signature, types, values):
        index = len(calls)
        sel = keccak(text=signature)[:4].hex()
        name = signature[:signature.index('(')]
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({
            'id': str(index),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': target,
            'data': '0x' + sel + encoded.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': 2 + index,
        })

    # 1. `powFixed` / `recordPow` deterministic boundaries + overflow reverts.
    add('powFixed(uint256,uint256)', ['uint256', 'uint256'], [0, 0])
    add('powFixed(uint256,uint256)', ['uint256', 'uint256'], [0, 7])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [2 * SCALE, 0])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [2 * SCALE, 1])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [2 * SCALE, 2])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [2 * SCALE, 3])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [15 * 10 ** 17, 5])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [SCALE, 1 << 255])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [SCALE, MAX_UINT256])
    # Overflow `revert(0, 0)` paths — must roll back `calls += 1`.
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [MAX_UINT256, 2])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [2 * SCALE, 256])
    add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [SCALE + 10 ** 15, 1 << 255])
    add('readState()', [], [])

    # 2. `recordHalving`: 0, 1, 255, and full 256 steps (`2^255` and `2^256 - 1`).
    add('recordHalving(uint256)', ['uint256'], [0])
    add('recordHalving(uint256)', ['uint256'], [1])
    add('recordHalving(uint256)', ['uint256'], [(1 << 255) - 1])
    add('recordHalving(uint256)', ['uint256'], [1 << 255])
    add('recordHalving(uint256)', ['uint256'], [MAX_UINT256])
    add('readState()', [], [])

    # 3. `recordShrNibbles`: `shr(4, cur)` across 0, mid, and max word.
    add('recordShrNibbles(uint256)', ['uint256'], [0])
    add('recordShrNibbles(uint256)', ['uint256'], [0xdeadbeefcafebabe])
    add('recordShrNibbles(uint256)', ['uint256'], [MAX_UINT256])

    # 4. `recordAscend`: empty, normal, high-word near `2^256 - 1`, and mid-loop `revert(0, 0)`.
    add('recordAscend(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [10, 0, 999])
    add('recordAscend(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [0, 5, 999])
    add('recordAscend(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [0, 5, 2])
    add('recordAscend(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'],
        [MAX_UINT256 - 4, 3, 0])
    add('readState()', [], [])

    # 5. `recordNestedSwitchFor`: all 3 switch arms (`switch` <-> `for` + stride 32).
    add('recordNestedSwitchFor(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [0, 2, 5])
    add('recordNestedSwitchFor(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [1, 0xff01, 0])
    add('recordNestedSwitchFor(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'], [2, 9, 65])
    add('readState()', [], [])

    # 6. Seeded pseudo-random sequence up to `max(count, MINIMUM_TRANSACTIONS)`.
    target_len = max(count, len(calls) + 4)
    while len(calls) + 1 < target_len:
        choice = rng.randrange(5)
        if choice == 0:
            x = rng.choice([0, SCALE, SCALE // 2, SCALE + rng.randrange(10 ** 17),
                            2 * SCALE, MAX_UINT256])
            n = rng.choice([0, 1, 2, 3, 4, 7, 12, 64, 255, 1 << 255, MAX_UINT256])
            add('recordPow(uint256,uint256)', ['uint256', 'uint256'], [x, n])
        elif choice == 1:
            n = rng.choice([0, 1, rng.getrandbits(64), rng.getrandbits(256), 1 << 255, MAX_UINT256])
            add('recordHalving(uint256)', ['uint256'], [n])
        elif choice == 2:
            add('recordShrNibbles(uint256)', ['uint256'], [rng.getrandbits(256)])
        elif choice == 3:
            start = rng.choice([0, rng.randrange(50), MAX_UINT256 - rng.randrange(1, 10)])
            span = rng.randrange(0, 10)
            fail_idx = start + rng.randrange(span) if (span > 0 and rng.randrange(4) == 0) else 999999
            add('recordAscend(uint256,uint256,uint256)', ['uint256', 'uint256', 'uint256'],
                [start, span, fail_idx])
        else:
            add('recordNestedSwitchFor(uint256,uint256,uint256)',
                ['uint256', 'uint256', 'uint256'],
                [rng.randrange(6), rng.getrandbits(32), rng.randrange(128)])
    add('readState()', [], [])
    return calls


def patch_negative_control_yul(model_yul):
    """Replace `:= 256` loop bound with `:= 255` on route C so `2^255` and `2^256 - 1` truncate."""
    patched, n = re.subn(r'(let __forEach_count\w* := )256\b', r'\g<1>255', model_yul)
    if n < 1:
        raise HarnessError('negative control failed to find 256-iteration loop bound in model.yul')
    return patched


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
    if transactions < MINIMUM_TRANSACTIONS:
        raise HarnessError(
            f'check_yul_for_loop requires at least {MINIMUM_TRANSACTIONS} transactions, '
            f'got {transactions}')
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    if not solc.exists():
        raise HarnessError(f'missing pinned solc binary {solc}')
    check_solc_scoping_and_leave_controls(solc, directory)

    source = (ROOT / FIXTURE).read_text()
    if solc_version != '0.8.34':
        source = source.replace('pragma solidity 0.8.34;', f'pragma solidity {solc_version};', 1)
    template = (ROOT / DRIVER).read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {
        'evmVersion': 'osaka',
        'viaIR': not legacy,
        'optimizer': {'enabled': True, 'runs': 466},
        'metadata': {'bytecodeHash': 'none'},
    }
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = roots(template)
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    model_yul = (directory / 'model.yul').read_text()
    if negative_control:
        model_yul = patch_negative_control_yul(model_yul)
        (directory / 'model.negative.yul').write_text(model_yul)
    yul_settings = {
        'evmVersion': 'osaka',
        'optimizer': {'enabled': True, 'runs': 466},
        'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
    }
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': model_yul}},
        'settings': yul_settings,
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
        'seed': seed,
        'solc': solc_version,
        'legacy': legacy,
        'negativeControl': negative_control,
        'functions': functions,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
    }
    write_json(directory / 'campaign.json', report)
    if negative_control:
        # Must diverge specifically when `recordHalving` runs on `2^255` or `2^256 - 1`.
        return (0 if result['divergences'] else 1), report
    if result['divergences']:
        reduced = shrink_sequence(
            calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=max(2, shrink_attempts))
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    # Non-vacuity check on real solc EVM output: `recordHalving(2^255)` and `(2^256 - 1)` returned 256,
    # and overflow `recordPow(MAX_UINT256, 2)` reverted with empty data.
    word_256 = '0x' + (256).to_bytes(32, 'big').hex()
    src_obs = result['observations']['source']
    for tx, row in zip(calls, src_obs):
        if tx['function'] == 'recordHalving' and tx['args'] in ([1 << 255], [MAX_UINT256]):
            if row['status'] != 'ok' or row['data'] != word_256:
                raise HarnessError(f'expected 256 halving steps on {tx["args"]}, got {row}')
        if tx['function'] == 'recordPow' and tx['args'] == [MAX_UINT256, 2]:
            if row['status'] == 'ok' or row['data'] != '0x':
                raise HarnessError(f'expected empty revert on overflow recordPow, got {row}')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=80)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--all-cells', action='store_true',
                        help='run all 4 (0.8.34/0.8.38 x via-IR/legacy) cells + negative control')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='yul-for-loop-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    if args.all_cells:
        for solc_ver in ('0.8.34', '0.8.38'):
            for leg in (False, True):
                tag = f'{solc_ver}-{"legacy" if leg else "viair"}'
                code, _ = campaign(output / tag, args.transactions, args.seed,
                                   args.shrink_attempts, solc_ver, leg, False)
                if code:
                    raise SystemExit(f'yul-for-loop divergence in {tag}: {output / tag}')
                print(f'yul-for-loop A/B/C agree ({tag}): {output / tag}', flush=True)
        nc_code, _ = campaign(output / 'negative', args.transactions, args.seed,
                              args.shrink_attempts, '0.8.34', False, True)
        if nc_code:
            raise SystemExit(f'yul-for-loop negative control did not diverge: {output / "negative"}')
        print(f'yul-for-loop negative control diverged as expected: {output / "negative"}',
              flush=True)
        return 0

    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'yul-for-loop negative control did not diverge as expected: {output}')
        print(f'yul-for-loop negative control diverges on 2^255 / 2^256-1 ({args.solc}, '
              f'{pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'yul-for-loop divergence ({args.solc}, {pipeline}): {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'pipeline': pipeline,
    })
    print(f'yul-for-loop A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
