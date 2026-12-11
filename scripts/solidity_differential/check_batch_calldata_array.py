"""Root `bytes[] calldata` used as a value (batch scheduler shape), source EVM vs compiled model.

The fixture (`BatchCalldataArraySequence.sol`) passes root `address[]`, `uint256[]` and
`bytes[]` calldata arrays on to internal and `super` helpers with named arguments, hashes
`abi.encode(targets, values, payloads, predecessor, salt)`, loops with the condition
`i < targets.length && i < payloads.length`, emits each element, and executes each one with
`target.call{value: v}(data)` against real target contracts (one refuses payloads starting
with `0xff`). Calldata covers empty, single and multi-element batches, payloads of 0, 1, 31,
32, 33 and 64 bytes, mismatched lengths (the conjunction stops at the shorter array), a dirty
address word, non-canonical but valid element offsets (aliased and reversed elements: solc
re-encodes them canonically) and malformed ones (an element offset past the end, a length past
`2^64 - 1`, a payload past the end: empty reverts while encoding). Every transaction runs on
solc's bytecode (A) and on the Verity-compiled model (C) from the same deployments
(`two_route_campaign`). solc's answer is pinned (the canonical hash of every well-formed batch,
also for the non-canonical offsets, and the empty revert of the malformed ones), so agreement
is never vacuous.

`executeBatch` is `payable`, but an imported `payable` root compiles as nonpayable
(`isPayable := false` in the importer), so the campaign sends no value: a non-zero element value
then makes the target call fail (the fixture holds no ether) and exercises `FailedCall`.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture with
`predecessor` and `salt` swapped in the hashed encoding, which must diverge.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/BatchCalldataArraySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/BatchCalldataArraySequenceModel.lean')
CONTRACT = 'BatchCalldataArrayFixture'
TARGET = 'BatchCallTarget'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
MUTANT = ('abi.encode(targets, values, payloads, predecessor, salt)',
          'abi.encode(targets, values, payloads, salt, predecessor)')
BATCH = ['address[]', 'uint256[]', 'bytes[]', 'bytes32', 'bytes32']
HASH = 'hashBatch(address[],uint256[],bytes[],bytes32,bytes32)'
SCHEDULE = 'scheduleBatch(address[],uint256[],bytes[],bytes32,bytes32,uint256)'
EXECUTE = 'executeBatch(address[],uint256[],bytes[],bytes32,bytes32)'


def word(n):
    return (n % 2**256).to_bytes(32, 'big')


def padded(data):
    return data + bytes(-len(data) % 32)


def canonical_hash(targets, values, payloads, predecessor, salt):
    return '0x' + keccak(encode(BATCH, [targets, values, payloads, predecessor, salt])).hex()


def raw_batch(signature, targets, values, elements, offsets, predecessor, salt, extra=()):
    """Calldata for `signature` with the `bytes[]` tail written by hand: `elements` are the raw
    element tails (length word + data), `offsets` the element offset words (relative to the
    first offset word). Heads: targets, values, payloads offsets, predecessor, salt, extra."""
    head_words = 5 + len(extra)
    t = word(len(targets)) + b''.join(word(int(a, 16)) for a in targets)
    v = word(len(values)) + b''.join(word(x) for x in values)
    p = word(len(offsets)) + b''.join(word(o) for o in offsets) + b''.join(elements)
    start = 32 * head_words
    heads = (word(start) + word(start + len(t)) + word(start + len(t) + len(v)) +
             predecessor + salt + b''.join(word(x) for x in extra))
    return keccak(text=signature)[:4] + heads + t + v + p


def element(data, length=None):
    return word(len(data) if length is None else length) + padded(data)


def transactions_for(count, seed, fixture, targets):
    rng = random.Random(seed)
    calls = []
    clock = [0]

    def add(signature, data, value=0, expect=None):
        index = len(calls)
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': SENDER, 'target': fixture, 'data': '0x' + data.hex(),
                      'value': hex(value), 'timestamp': 1000000100 + index + clock[0],
                      'blockNumber': len(targets) + 2 + index, 'expect': expect})

    def call(signature, types, values, value=0, expect=None):
        add(signature, keccak(text=signature)[:4] + encode(types, values), value, expect)

    zero = bytes(32)
    salt = keccak(text='salt')
    good, refusing = targets
    payload_sets = [[], [b''], [b'\x01'], [b'\xab' * 31, b'\xcd' * 32], [b'\x12' * 33, bytes(range(64)), b'\x00\x01\x02\x03'],
                    [b'\xff\x00\x01\x02', b'\x05' * 5]]
    call('setBaseDelay(uint256)', ['uint256'], [2])
    for payloads in payload_sets:
        ts = [good if i % 2 == 0 else EMPTY for i in range(len(payloads))]
        vs = [i * 3 for i in range(len(payloads))]
        for pred in (zero, keccak(text='pred')):
            call(HASH, BATCH, [ts, vs, payloads, pred, salt], expect=canonical_hash(ts, vs, payloads, pred, salt))
    # Mismatched lengths: hashing does not check them; scheduling reports them after the loop.
    call(HASH, BATCH, [[good, good], [1], [b'\x01\x02\x03\x04\x05'], zero, salt],
         expect=canonical_hash([good, good], [1], [b'\x01\x02\x03\x04\x05'], zero, salt))
    for ts, vs, ps in (([good, good], [1, 2], [b'\x01\x02\x03\x04\x05']), ([good], [1, 2], [b'abcd', b'efgh']),
                       ([], [1], [b'abcdefgh']), ([good], [], [b'xyz'])):
        call(SCHEDULE, BATCH + ['uint256'], [ts, vs, ps, zero, salt, 100])
    # Non-canonical but valid offsets: aliased and reversed elements.
    a, b = element(b'first-element'), element(b'second' * 7)
    pred = keccak(text='alias')
    want_alias = canonical_hash([good, good], [0, 0], [b'first-element', b'first-element'], pred, salt)
    add(HASH, raw_batch(HASH, [good, good], [0, 0], [a], [64, 64], pred, salt), expect=want_alias)
    want_rev = canonical_hash([good, good], [0, 0], [b'second' * 7, b'first-element'], pred, salt)
    add(HASH, raw_batch(HASH, [good, good], [0, 0], [a, b], [64 + len(a), 64], pred, salt), expect=want_rev)
    # Malformed elements: offset past the end, length past 2^64 - 1, payload past the end.
    for elements, offsets in (([a], [64, 2**64]), ([element(b'', 2**64)], [32]), ([word(40) + b'short'], [32])):
        add(HASH, raw_batch(HASH, [good] * len(offsets), [0] * len(offsets), elements, offsets, pred, salt),
            expect='revert')
    # A dirty address word.
    dirty = keccak(text=HASH)[:4] + encode(BATCH, [[good], [0], [b'abcd'], zero, salt])
    dirty = bytearray(dirty)
    dirty[4 + 32 * 5 + 32 + 1] = 0x01
    add(HASH, bytes(dirty), expect='revert')
    # Schedule, then execute too early, in time, and twice.
    batches = [([good], [0], [b'\x01\x02\x03\x04']), ([good, EMPTY, good], [0, 0, 0], [b'abcd', b'', b'\x10' * 40]),
               ([refusing, good], [0, 0], [b'\x00\x00\x00\x00', b'\xff\xee\xdd\xcc']),
               ([good, good], [5, 7], [b'paid', b'paid-too'])]
    for i, (ts, vs, ps) in enumerate(batches):
        s = keccak(text=f'batch-{i}')
        call(SCHEDULE, BATCH + ['uint256'], [ts, vs, ps, zero, s, 1])
        call(SCHEDULE, BATCH + ['uint256'], [ts, vs, ps, zero, s, 60])
        call(EXECUTE, BATCH, [ts, vs, ps, zero, s])
        call(SCHEDULE, BATCH + ['uint256'], [ts, vs, ps, zero, keccak(text=f'late-{i}'), 60])
        for _ in range(3):
            call('stateOf(bytes32)', ['bytes32'], [s])
    # Let every `late-*` batch become ready, then execute each twice (the second is not ready).
    clock[0] += 120
    for i, (ts, vs, ps) in enumerate(batches):
        s = keccak(text=f'late-{i}')
        call(EXECUTE, BATCH, [ts, vs, ps, zero, s])
        call(EXECUTE, BATCH, [ts, vs, ps, zero, s])
    for (ts, vs, ps) in batches:
        call('delayOf(address,bytes)', ['address', 'bytes'], [ts[0], ps[0]])
    # Random tail: random batches through every root.
    while len(calls) < count:
        n = rng.randrange(4)
        ts = [rng.choice([good, refusing, EMPTY]) for _ in range(n)]
        vs = [rng.choice([0, 0, 1]) for _ in range(n)]
        ps = [rng.randbytes(rng.choice([0, 1, 4, 31, 32, 33])) for _ in range(n)]
        s = word(rng.getrandbits(16))
        choice = rng.randrange(5)
        if choice == 0:
            call(HASH, BATCH, [ts, vs, ps, zero, s], expect=canonical_hash(ts, vs, ps, zero, s))
        elif choice == 1:
            call(SCHEDULE, BATCH + ['uint256'], [ts, vs, ps, zero, s, rng.choice([0, 1, 40])])
        elif choice == 2:
            call(EXECUTE, BATCH, [ts, vs, ps, zero, s])
            clock[0] += 50
        elif choice == 3:
            call('setBaseDelay(uint256)', ['uint256'], [rng.randrange(4)])
        else:
            call('stateOf(bytes32)', ['bytes32'], [s])
    return calls


def pin(calls, rows):
    """solc's answer for every hashed batch with an expectation; both outcomes exercised."""
    seen = set()
    pinned = 0
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        want = tx.get('expect')
        if want is None:
            continue
        pinned += 1
        if want == 'revert':
            ok = row['status'] == 'revert' and row['data'] == '0x'
        else:
            ok = row['status'] == 'ok' and row['data'] == want
        if not ok:
            raise HarnessError(f'transaction {tx["id"]}: solc answered {row}, expected {want}')
    if seen != {'ok', 'revert'} or pinned < 10:
        raise HarnessError('campaign must exercise both outcomes and pin the hashed batches')
    executed = [row for tx, row in zip(calls, rows) if tx['function'] == 'executeBatch']
    if not any(row['status'] == 'ok' and row['events'] for row in executed):
        raise HarnessError('campaign must execute at least one scheduled batch')


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=False):
    directory = Path(directory).resolve()
    contracts, source_code, compiled_code, functions, source, driver = compile_routes(
        directory, FIXTURE, DRIVER, CONTRACT, solc_version, MUTANT if negative_control else None)
    target_code = '0x' + contracts[TARGET]['evm']['bytecode']['object']
    helpers = [target_code, target_code]
    targets = [address(i + 1) for i in range(len(helpers))]
    calls = transactions_for(transactions, seed, address(0), targets)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions, 'targets': targets,
              'sourceSha256': digest(source), 'driverSha256': digest(driver.read_text())}
    code, report = replay(directory, calls, source_code, compiled_code, helpers, shrink_attempts,
                          negative_control, report)
    if not negative_control and not code:
        pin(calls, report['observations']['source'])
    return code, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=200)
    parser.add_argument('--seed', type=int, default=4108)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='batch-calldata-array-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'batch calldata array negative control did not diverge: {output}')
        print(f'batch calldata array negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'batch calldata array divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'root bytes[] calldata as a value (helpers, abi.encode, && loop bound, call): source EVM / compiled model'})
    print(f'batch calldata array A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
