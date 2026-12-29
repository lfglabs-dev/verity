"""Terminal inline-assembly roots and their outlined Yul helpers, through source EVM, Denote and
compiled model, on the four solc pipelines.

The roots of `YulTerminalAssembly.sol` are one inline-assembly block that halts on every path and
owns the memory below `0x1000`. Their top-level Yul functions import as `isInternal := true`
helpers, called through `Stmt.internalCall` / `Stmt.internalCallAssign`:

* `nestedHalt`: a two-word `return` or `revert` two helper frames down ends the whole call (Denote's
  `haltedReturn` / `revertedWithData`), or the frames return and the root halts;
* `haltingValue`: the same through helpers whose results are assigned, with an empty revert and
  three-word returns, one of them the last words of the memory a terminal root may touch;
* `reassignedParameter`: a helper that writes its own parameter, called twice;
* `deepChain`: sixteen nested helper frames, all of `Denote.defaultInternalCallFuel`;
* `foldDigest` / `verifyLike`: computed bounded offsets, `mstore8`, `calldatacopy` and `keccak256`
  over overlapping, unaligned ranges (`foldDigest` returns the digests);
* `revertBounded`: empty and one-word reverts.

Every call is checked against an independent model of the fixture (status and exact return data),
so agreement is never vacuous, and the check refuses a plan that misses an outcome of a root.
`--negative-control` replaces the compiled route with solc's bytecode for a mutated `finish`,
which must diverge.
"""
from pathlib import Path
import random
import sys

from eth_utils import keccak

from . import two_route_campaign as t
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/YulTerminalAssembly.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulTerminalAssemblyModel.lean')
CONTRACT = 'YulTerminalAssemblyFixture'
MINIMUM_TRANSACTIONS = 64
MUTANT = ('mstore(0xa0, add(w, 1))', 'mstore(0xa0, add(w, 2))')
WORD = 1 << 256
TOP = WORD - 1
# `deepChain` adds 1 + 2 + ... + 15 on the way down and reverts when that makes 127.
CHAIN_SUM = 120
SCALARS = {
    'revertBounded': [0, 1, 2, TOP],
    'nestedHalt': [0, 1, 9, 10, 11, 12, 255, TOP - 1, TOP],
    'haltingValue': [0, 2, 3, 4, 5, 1 << 255, TOP],
    'reassignedParameter': [0, 1, 2, 1 << 128, TOP],
    'deepChain': [0, 7, 8, WORD - CHAIN_SUM, TOP],
}
BYTES_ROOTS = ('verifyLike', 'foldDigest')
LENGTHS = [0, 1, 63, 64, 65, 96]
# Every outcome each root must reach: (status, words of return data).
REQUIRED = {
    'verifyLike': {('ok', 1)},
    'foldDigest': {('ok', 2), ('revert', 1)},
    'revertBounded': {('revert', 0), ('revert', 1), ('ok', 1)},
    'nestedHalt': {('ok', 2), ('revert', 2)},
    'haltingValue': {('ok', 3), ('revert', 0)},
    'reassignedParameter': {('ok', 1)},
    'deepChain': {('ok', 1), ('revert', 0)},
}


def words(*values):
    return b''.join((value % WORD).to_bytes(32, 'big') for value in values)


def fold_digest(a, b, data):
    """The memory of `foldDigest`, byte by byte."""
    memory = bytearray(0x120)

    def store(offset, value):
        memory[offset:offset + len(value)] = value

    store(0x00, a)
    store(0x20, b)
    store(0x40, words(len(data)))
    k = b[0] & 3
    store(0x62 - k, data[4:22])
    store(0x80, b'\xaa')
    first, second = (0x3a, 0x28) if k & 1 else (0x28, 0x3a)
    store(first, a)
    store(second, b)
    store(0xa0, keccak(bytes(memory[:0x4c])))
    return keccak(bytes(memory[0x60:0xc0])) + keccak(bytes(memory[0x3b:0x82]))


def expected(name, args):
    """Status and exact return data of one call."""
    if name == 'verifyLike':
        return 'ok', words(len(args[2]) == 64)
    if name == 'foldDigest':
        if len(args[2]) != 64:
            return 'revert', words(len(args[2]))
        return 'ok', fold_digest(*args)
    x, = args
    if name == 'revertBounded':
        return ('revert', b'') if x == 0 else ('revert' if x == 1 else 'ok', words(x))
    if name == 'nestedHalt':
        if x <= 9:
            return 'ok', words(x, 7)
        return 'revert' if x & 1 else 'ok', words(x, x + 1)
    if name == 'haltingValue':
        if x < 3:
            return 'revert', b''
        return 'ok', words(101, 102, 103) if x == 3 else words(2 * x, 3 * x, x)
    if name == 'reassignedParameter':
        inner = (x + 1) ** 2
        return 'ok', words((inner + x + 1) ** 2)
    if name == 'deepChain':
        deepest = (x + CHAIN_SUM) % WORD
        return ('revert', b'') if deepest == 127 else ('ok', words(3 * deepest))
    raise HarnessError(f'no reference model for {name}')


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    calls = t.Plan(target, len(accounts), aligned)

    def scalar(name, x):
        tx = calls.add(f'{name}(uint256)', ['uint256'], [x])
        tx['expect'] = expected(name, (x,))

    def with_bytes(name, length, first_byte):
        a, data = rng.randbytes(32), rng.randbytes(length)
        b = bytes([first_byte]) + rng.randbytes(31)
        tx = calls.add(f'{name}(bytes32,bytes32,bytes)', ['bytes32', 'bytes32', 'bytes'],
                       [a, b, data])
        tx['expect'] = expected(name, (a, b, data))

    for name, values in SCALARS.items():
        for value in values:
            scalar(name, value)
    for name in BYTES_ROOTS:
        for length in LENGTHS:
            with_bytes(name, length, 0)
        # Each `byte(0, b) & 3` moves the copy and picks the order of the two halves.
        for first_byte in (1, 2, 3, 0xff):
            with_bytes(name, 64, first_byte)
    while len(calls.calls) < count:
        name = rng.choice([*SCALARS, *BYTES_ROOTS])
        if name in BYTES_ROOTS:
            with_bytes(name, rng.choice([64, 64, 64, *LENGTHS]), rng.randrange(256))
        else:
            scalar(name, rng.choice([rng.randrange(16), rng.getrandbits(256)]))
    for tx in calls.calls:
        status, data = tx['expect']
        tx['expect'] = {'status': status, 'data': '0x' + data.hex()}
    return calls.calls


def check(rows, calls):
    """solc's answers match the reference model on every call, and every outcome was reached."""
    t.require_statuses(rows)
    seen = {}
    for tx, row in zip(calls, rows, strict=True):
        want = tx['expect']
        if (row['status'], row['data'].lower()) != (want['status'], want['data']):
            raise HarnessError(f'transaction {tx["id"]} ({tx["function"]}): solc answered '
                               f'{row["status"]} {row["data"]}, the model predicts {want}')
        seen.setdefault(tx['function'], set()).add((want['status'], (len(want['data']) - 2) // 64))
    missing = {root: sorted(required - seen.get(root, set()))
               for root, required in REQUIRED.items() if required - seen.get(root, set())}
    if missing:
        raise HarnessError(f'the plan misses outcomes: {missing}')


CAMPAIGN = t.Campaign(
    'yul-terminal-assembly',
    'terminal inline-assembly roots with outlined Yul helpers that halt the call: source EVM / '
    'Denote / compiled model',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3149, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
