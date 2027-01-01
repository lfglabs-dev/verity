"""3-route A/B/C differential validation (source EVM, Denote, compiled model) for
version-gated ordered positional scalar arguments containing plain typed external
interface calls (`OrderedExternalCallArgs.sol`) across solc 0.8.28 and 0.8.34 x
legacy and via-IR pipelines.

Exercises non-commuting callee effects (`trace = trace * 100 + tag`), first-argument
revert (`StepFailed(tagA, 0)`), second-argument revert (`StepFailed(tagB, tagA)` with
full transaction rollback), interleaved storage capture between external calls, and
UDVT scalar library helpers. `--negative-control` swaps argument order in
`twoExternalArgs` on the model route only and asserts A/B/C detects the divergence.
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

from .anvil import SequenceAdapter as EVM
from .check_yul_memory_call import SENDER, address
from .denote import SequenceAdapter as Denote
from .engine import ROOT, WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/OrderedExternalCallArgs.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/OrderedExternalCallArgsSequenceModel.lean')
CONTRACT = 'OrderedExternalCallArgs'
PEER_CONTRACT = 'OrderedPeer'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "OrderedExternalCallArgs.sol"'
PROFILE = ('using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false,\n'
           '          optimizerRuns := some 200, bytecodeHash := "none" }')
COMPILERS = {
    '0.8.28': ('0.8.28+commit.7893614a', 'cancun'),
    '0.8.34': ('0.8.34+commit.80d5c536', 'osaka'),
}
NEGATIVE_SWAP = (
    'return _combine2(peer.step(tagA), peer.step(tagB));',
    'return _combine2(peer.step(tagB), peer.step(tagA));',
)
MINIMUM_TRANSACTIONS = 20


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


def transactions_for(count: int, seed: int, caller: str, peers: list[str],
                     identifiers: dict[str, str]) -> list[dict]:
    peer_ok, peer_fail11, peer_fail22 = peers
    rng = random.Random(seed)
    calls: list[dict] = []

    def add(sig: str, types: list[str], values: list) -> None:
        idx = len(calls)
        name = sig[:sig.index('(')]
        encoded = encode(types, values) if types else b''
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({
            'id': str(idx),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': caller,
            'data': '0x' + identifiers[sig] + encoded.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + idx,
            'blockNumber': len(peers) + 2 + idx,
        })

    # Deterministic prefix covering every observable order and rollback case.
    add('twoExternalArgs(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [peer_ok, 11, 22])
    add('twoExternalArgs(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [peer_fail11, 11, 22])
    add('twoExternalArgs(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [peer_fail22, 11, 22])
    add('interleavedStorageAndExternal(address,uint256,uint256)',
        ['address', 'uint256', 'uint256'], [peer_ok, 1, 2])
    add('interleavedStorageAndExternal(address,uint256,uint256)',
        ['address', 'uint256', 'uint256'], [peer_fail22, 11, 22])
    add('udvtHelperWithExternalArg(address,bool,bytes32)',
        ['address', 'bool', 'bytes32'], [peer_ok, False, (0x55).to_bytes(32, 'big')])
    add('udvtHelperWithExternalArg(address,bool,bytes32)',
        ['address', 'bool', 'bytes32'], [peer_ok, True, (0x77).to_bytes(32, 'big')])
    add('counter()', [], [])

    while len(calls) < count:
        pick = rng.randrange(4)
        peer = rng.choice(peers)
        a = rng.choice([1, 7, 11, 22, 33])
        b = rng.choice([2, 8, 11, 22, 44])
        if pick == 0:
            add('twoExternalArgs(address,uint256,uint256)', ['address', 'uint256', 'uint256'], [peer, a, b])
        elif pick == 1:
            add('interleavedStorageAndExternal(address,uint256,uint256)',
                ['address', 'uint256', 'uint256'], [peer, a, b])
        elif pick == 2:
            add('udvtHelperWithExternalArg(address,bool,bytes32)',
                ['address', 'bool', 'bytes32'],
                [peer, bool(rng.randrange(2)), rng.randrange(1, 1000).to_bytes(32, 'big')])
        else:
            add('counter()', [], [])
    return calls


def campaign(directory: Path, transactions: int, seed: int, shrink_attempts: int,
             solc_version: str, legacy: bool, negative_control: bool = False):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    long_version, evm_version = COMPILERS[solc_version]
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
    profile = (f'using {{ solc := "{long_version}", evmVersion := "{evm_version}", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 200, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(
        template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
        .replace(PROFILE, profile)
        .replace('.cancun', f'.{evm_version}')
    )
    settings = {
        'evmVersion': evm_version,
        'viaIR': not legacy,
        'optimizer': {'enabled': True, 'runs': 200},
        'metadata': {'bytecodeHash': 'none'},
    }
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object',
                             'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol']
    caller_contract = compiled[CONTRACT]
    peer_contract = compiled[PEER_CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    peer_init = peer_contract['evm']['bytecode']['object']
    peer_runtime = peer_contract['evm']['deployedBytecode']['object']

    caller = address(0)
    peer_fail_tags = [0, 11, 22]
    peer_accounts = [address(i + 1) for i in range(len(peer_fail_tags))]
    peer_deploys = ['0x' + peer_init + encode(['uint256'], [ft]).hex() for ft in peer_fail_tags]
    initial = [
        (acct, '0x' + (1).to_bytes(32, 'big').hex(), '0x' + ft.to_bytes(32, 'big').hex())
        for acct, ft in zip(peer_accounts, peer_fail_tags, strict=True)
    ]
    calls = transactions_for(transactions, seed, caller, peer_accounts, identifiers)
    write_json(directory / 'transactions.json', calls)
    environment = {
        'program': 'ordered-peer-v1',
        'peers': [str(int(a, 16)) for a in peer_accounts],
        'gas': '1000000',
    }
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *peer_deploys], initial),
        'model': Denote(directory / 'B', driver, caller, initial,
                        byte_call_environment=environment,
                        account_code=[(a, '0x' + peer_runtime) for a in peer_accounts]),
        'compiled': EVM(directory / 'C', [caller_c, *peer_deploys], initial),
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
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=32)
    parser.add_argument('--seed', type=int, default=2026)
    parser.add_argument('--shrink-attempts', type=int, default=50)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.28')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions required')
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='ordered-ext-call-args-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'ordered external-call-args negative control did not diverge: {output}')
        print(f'ordered external-call-args negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'ordered external-call-args divergence: {output}')
    print(f'ordered external-call-args A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
