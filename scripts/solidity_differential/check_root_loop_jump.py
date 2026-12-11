"""`break` / `continue` in root `for` loops, source EVM vs compiled model.

The fixture (`RootLoopJumpSequence.sol`) jumps in the first, a middle or the last iteration
or never, from `if` and `else` branches and nested blocks, with `continue` and `break` in
one loop over calldata, an inner `break` that must leave only the inner loop, a `return`
beside `continue`, and a batch over a calldata `address[]` whose body calls a real vault
(`view` quote, state-changing claim; the quote reverts for some users, a vault without
capacity makes the loop `break` at the first non-empty position). Every transaction runs on
solc's bytecode (A) and on the Verity-compiled model (C) from the same deployments (see
`two_route_campaign`). solc's answer is pinned (the number of events of each `breakAt` and
`continueAt` call), so agreement is never vacuous.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture
with `breakAt`'s `break` turned into `continue`, which must diverge.
"""
import argparse
import random
import sys
import tempfile
from pathlib import Path

from eth_abi import encode
from eth_utils import keccak

from .engine import ROOT
from .two_route_campaign import COMPILERS, HarnessError, address, compile_routes, digest, replay, write_json

FIXTURE = Path('Contracts/SolidityImportSmoke/RootLoopJumpSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/RootLoopJumpSequenceModel.lean')
CONTRACT = 'RootLoopJumpFixture'
VAULT = 'RootLoopJumpVault'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
CAPACITIES = (0, 5, 1000, 40)
MUTANT = ('if (i == stop) break;', 'if (i == stop) continue;')
# Users: plain ones, and one whose quota reverts (`uint160(user) % 11 == 3`).
USERS = ['0x' + format(k, '040x') for k in (0x101, 0x102, 0x105, 0x10b)]
REFUSED = '0x' + format(next(k for k in range(0x200, 0x300) if k % 11 == 3), '040x')


def selector(signature):
    return keccak(text=signature)[:4]


def transactions_for(count, seed, target, vaults):
    rng = random.Random(seed)
    calls = []

    def add(signature, types=(), values=()):
        index = len(calls)
        data = selector(signature) + encode(list(types), list(values))
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': SENDER, 'target': target, 'data': '0x' + data.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(vaults) + 2 + index, 'args': list(values)})

    two = ['uint256', 'uint256']
    three = ['uint256', 'uint256', 'uint256']
    add('setCap(uint256)', ['uint256'], [50])
    for n in (0, 1, 3, 5):
        for stop in sorted({0, 1, 2, max(n - 1, 0), n, 9}):
            add('breakAt(uint256,uint256)', two, [n, stop])
            add('continueAt(uint256,uint256)', two, [n, stop])
    arrays = [[], [0], [5], [0, 0], [3, 0, 4], [60], [10, 0, 45], [1, 2, 3], [0, 51, 1],
              [2**255, 2**255], [7, 0, 0, 43, 9]]
    for xs in arrays:
        add('sumUntil(uint256[])', ['uint256[]'], [xs])
    add('setCap(uint256)', ['uint256'], [2**256 - 1])
    for xs in arrays[-3:]:
        add('sumUntil(uint256[])', ['uint256[]'], [xs])
    for n, m, stop in ((0, 3, 1), (1, 3, 1), (3, 3, 0), (3, 3, 2), (3, 3, 5), (4, 2, 1), (2, 0, 0)):
        add('nested(uint256,uint256,uint256)', three, [n, m, stop])
    for n, skip, find in ((0, 0, 0), (3, 0, 0), (3, 0, 1), (3, 1, 1), (5, 2, 4), (5, 9, 9), (4, 3, 3)):
        add('findAfter(uint256,uint256,uint256)', three, [n, skip, find])
    add('migrate(address[])', ['address[]'], [USERS])
    for user, amount in zip([*USERS, REFUSED], (3, 0, 20, 7, 4)):
        if amount:
            add('credit(address,uint256)', ['address', 'uint256'], [user, amount])
    for vault in [*vaults, '0x' + '00' * 19 + '77']:
        add('setVault(address)', ['address'], [vault])
        for batch in ([], [USERS[1]], USERS, [USERS[0], REFUSED, USERS[2]], [USERS[3], USERS[0]]):
            add('migrate(address[])', ['address[]'], [batch])
        for user in [*USERS, REFUSED]:
            add('credit(address,uint256)', ['address', 'uint256'], [user, 6])
    for user in [*USERS, REFUSED]:
        add('read(address)', ['address'], [user])
    while len(calls) < count:
        choice = rng.randrange(9)
        if choice == 0:
            add('breakAt(uint256,uint256)', two, [rng.randrange(7), rng.randrange(8)])
        elif choice == 1:
            add('continueAt(uint256,uint256)', two, [rng.randrange(7), rng.randrange(8)])
        elif choice == 2:
            add('sumUntil(uint256[])', ['uint256[]'],
                [[rng.choice([0, 0, 1, 9, 30, 2**255]) for _ in range(rng.randrange(6))]])
        elif choice == 3:
            add('setCap(uint256)', ['uint256'], [rng.choice([0, 10, 50, 2**256 - 1])])
        elif choice == 4:
            add('nested(uint256,uint256,uint256)', three, [rng.randrange(5), rng.randrange(4), rng.randrange(5)])
        elif choice == 5:
            add('findAfter(uint256,uint256,uint256)', three, [rng.randrange(6), rng.randrange(6), rng.randrange(7)])
        elif choice == 6:
            add('setVault(address)', ['address'], [rng.choice(vaults)])
        elif choice == 7:
            add('credit(address,uint256)', ['address', 'uint256'],
                [rng.choice([*USERS, REFUSED]), rng.randrange(1, 30)])
        else:
            add('migrate(address[])', ['address[]'],
                [[rng.choice([*USERS, REFUSED]) for _ in range(rng.randrange(5))]])
    return calls


def pin(calls, rows):
    """solc's answer: `breakAt(n, stop)` emits `min(n, stop)` events and `continueAt(n, skip)`
    emits `n` less one when `skip < n`; and both outcomes are exercised."""
    seen = set()
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        if tx['function'] in ('breakAt', 'continueAt') and row['status'] == 'ok':
            n, k = tx['args']
            want = min(n, k) if tx['function'] == 'breakAt' else n - (1 if k < n else 0)
            if len(row['events']) != want:
                raise HarnessError(f'transaction {tx["id"]}: solc emitted {len(row["events"])} events, '
                                   f'expected {want}: {row}')
    if seen != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=False):
    directory = Path(directory).resolve()
    contracts, source_code, compiled_code, functions, source, driver = compile_routes(
        directory, FIXTURE, DRIVER, CONTRACT, solc_version, MUTANT if negative_control else None)
    vault_code = contracts[VAULT]['evm']['bytecode']['object']
    helpers = ['0x' + vault_code + encode(['uint256'], [c]).hex() for c in CAPACITIES]
    vaults = [address(i + 1) for i in range(len(helpers))]
    calls = transactions_for(transactions, seed, address(0), vaults)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions, 'vaults': vaults,
              'sourceSha256': digest(source), 'driverSha256': digest(driver.read_text())}
    code, report = replay(directory, calls, source_code, compiled_code, helpers, shrink_attempts,
                          negative_control, report)
    if not negative_control and not code:
        pin(calls, report['observations']['source'])
    return code, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=320)
    parser.add_argument('--seed', type=int, default=4106)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='root-loop-jump-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'root loop jump negative control did not diverge: {output}')
        print(f'root loop jump negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'root loop jump divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'break / continue in root for loops: source EVM / compiled model'})
    print(f'root loop jump A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
