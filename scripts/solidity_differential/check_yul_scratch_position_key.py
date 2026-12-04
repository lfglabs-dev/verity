"""Non-bumping packed scratch `keccak256` position-key differential (`Refs #2844`):
3-route A/B/C validation (source EVM via solc 0.8.26, Denote, compiled model) exercising
`UniswapV4TypesAndTransientSequence.sol`'s `recordPositionLiquidity(int24, int24, bytes32, uint256)`
and observable `positions(bytes32)` storage updates across positive, zero, negative, and extreme
`int24` ticks, multiple salts, and callers.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import random
import re
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/UniswapV4TypesAndTransientSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/UniswapV4TypesAndTransientSequenceModel.lean')
CONTRACT = 'SequenceFixture'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
DEPLOYED_CALLER = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
SOLC_VERSION = '0.8.26'
MINIMUM_TRANSACTIONS = 16


def solc_binary(version: str) -> Path:
    name = f'solc-{version}'
    for base in (WORKSPACE, ROOT):
        candidate = base / '.lake/solidity-import' / name
        if candidate.is_file():
            return candidate
    raise HarnessError(f'missing pinned compiler {name}')


def roots(template: str) -> list[str]:
    out = []
    in_imported = False
    for line in template.splitlines():
        if 'solidity_import imported ' in line:
            in_imported = True
            continue
        if in_imported:
            m = re.match(r'^\s*function\s+([A-Za-z0-9_]+\([^)]*\))\s*$', line)
            if m:
                sig = m.group(1).replace(' ', '').replace('PoolKey', '(address,address,uint24,int24,address)')
                out.append(sig)
            elif line.startswith('def model'):
                break
    if not out:
        raise HarnessError('no imported function signatures found in driver')
    return out


def packed_position_key(owner_hex: str, tick_lower: int, tick_upper: int, salt: bytes) -> bytes:
    owner_bytes = bytes.fromhex(owner_hex[2:])
    tl_bytes = (tick_lower & 0xffffff).to_bytes(3, 'big')
    tu_bytes = (tick_upper & 0xffffff).to_bytes(3, 'big')
    return keccak(owner_bytes + tl_bytes + tu_bytes + salt)


def to_word(val: int) -> int:
    return val % (1 << 256)


def transactions_for(count: int, seed: int, target: str, identifiers: dict[str, str]) -> list[dict]:
    rng = random.Random(seed)
    txs: list[dict] = []

    def push(function: str, types: list[str], args: list, raw_words: list[int]) -> None:
        idx = len(txs)
        sig = f'{function}({",".join(types)})'
        sel = bytes.fromhex(identifiers[sig])
        data = sel + (encode(types, args) if types else b'')
        prev_ts = txs[-1]['timestamp'] if txs else 1_700_000_000
        txs.append({
            'id': str(idx),
            'function': function,
            'args': [to_word(w) for w in raw_words],
            'sender': SENDER,
            'target': target,
            'data': '0x' + data.hex(),
            'value': '0x0',
            'timestamp': prev_ts + 13,
            'blockNumber': 2 + idx,
        })

    # Fixed boundary cases: zero, positive, negative, and extreme int24 ticks + observable reads.
    boundary_cases = [
        (-887220, 887220, (0x01).to_bytes(32, 'big'), 1_000_000),
        (-1, 0, (0x02).to_bytes(32, 'big'), 42),
        (-8388608, 8388607, (0xdeadbeef).to_bytes(32, 'big'), (1 << 128) - 1),
        (120, 240, b'\x00' * 32, 999),
        # Overwrite existing position key to verify observable storage update.
        (-887220, 887220, (0x01).to_bytes(32, 'big'), 2_500_000),
    ]
    for tl, tu, salt, liq in boundary_cases:
        salt_int = int.from_bytes(salt, 'big')
        push(
            'recordPositionLiquidity',
            ['int24', 'int24', 'bytes32', 'uint256'],
            [tl, tu, salt, liq],
            [tl, tu, salt_int, liq],
        )
        key = packed_position_key(SENDER, tl, tu, salt)
        push('positions', ['bytes32'], [key], [int.from_bytes(key, 'big')])

    # Reverting path check (`fail()` reverts while `value <= 1000`).
    push('fail', [], [], [])

    while len(txs) < count:
        tl = rng.randint(-8388608, 8388607)
        tu = rng.randint(-8388608, 8388607)
        salt_int = rng.getrandbits(256)
        salt = salt_int.to_bytes(32, 'big')
        liq = rng.getrandbits(128)
        push(
            'recordPositionLiquidity',
            ['int24', 'int24', 'bytes32', 'uint256'],
            [tl, tu, salt, liq],
            [tl, tu, salt_int, liq],
        )
        if len(txs) < count:
            key = packed_position_key(SENDER, tl, tu, salt)
            push('positions', ['bytes32'], [key], [int.from_bytes(key, 'big')])

    return txs[:count]


def run(directory: Path, transactions: int, seed: int, shrink_attempts: int) -> tuple[int, dict]:
    directory.mkdir(parents=True, exist_ok=True)
    solc = solc_binary(SOLC_VERSION)
    source = (WORKSPACE / FIXTURE).read_text()
    driver = WORKSPACE / DRIVER
    template = driver.read_text()
    settings = {
        'evmVersion': 'cancun',
        'viaIR': True,
        'optimizer': {'enabled': True, 'runs': 200},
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
        'settings': {'evmVersion': 'cancun', 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc_binary('0.8.34'))['contracts']['Model.yul']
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
        'solc': SOLC_VERSION,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    write_json(directory / 'campaign.json', report)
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
    # Verify non-zero liquidity reads were actually observed in positions(posKey).
    read_values = [int(row['data'], 16) for row in rows if row['status'] == 'ok' and row['data'] != '0x']
    if not any(v == 2_500_000 for v in read_values):
        raise HarnessError('expected updated liquidity value 2_500_000 in observable positions() reads')
    return 0, report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=24)
    parser.add_argument('--seed', type=int, default=2844)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions required')
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='yul-scratch-position-key-', dir=lake_tmp)).resolve())
    status, _ = run(output, args.transactions, args.seed, args.shrink_attempts)
    if status != 0:
        print(f'yul-scratch-position-key divergence; artifacts in {output}', file=sys.stderr)
        return status
    print(f'yul-scratch-position-key ok ({args.transactions} transactions, solc {SOLC_VERSION}); artifacts in {output}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
