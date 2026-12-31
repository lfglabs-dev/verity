"""A/B/C campaign of `bytes.concat` with calldata slices (#3265).

solc checks the bounds of a slice where the argument stands (a revert without data), so the plan
sends pairs of failing arguments in both orders: a slice against a division by zero, an
allocation over 2^64 - 1 (`Panic(0x41)`), a checked bound (`Panic(0x11)`) and a storage `bytes`
with an invalid header, which solc reads only while encoding (`Panic(0x22)`). Calldata padding is
dirty throughout, so a copy that takes bytes past its slice shows. The raw pass truncates the
last argument.
"""
from pathlib import Path
import random
import sys

from eth_abi import encode

from .engine import HarnessError
from . import two_route_campaign as t

FIXTURE = Path('Contracts/SolidityImportSmoke/CalldataSliceConcatSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/CalldataSliceConcatSequenceModel.lean')
CONTRACT = 'CalldataSliceConcatFixture'
MUTANT = ('return bytes.concat(b[i:], abi.encodePacked(10 / d));',
          'bytes memory p = abi.encodePacked(10 / d); return bytes.concat(b[i:], p);')
MAX = (1 << 256) - 1
PANIC = {name: '0x4e487b71' + format(code, '064x')
         for name, code in (('overflow', 0x11), ('division', 0x12), ('storage', 0x22),
                            ('index', 0x32), ('allocation', 0x41))}
# The failures each root must reach.
REACHES = {'last': {'0x'}, 'first': {'0x'}, 'alone': {'0x'}, 'several': {'0x'},
           'computed': {'0x', PANIC['overflow']}, 'nested': {'0x'}, 'messageTail': {'0x'},
           'messageParts': {'0x'}, 'elements': {'0x', PANIC['index']}, 'throughHelper': {'0x'},
           'panicThenSlice': {'0x', PANIC['division']}, 'sliceThenPanic': {'0x', PANIC['division']},
           'storageThenSlice': {'0x', PANIC['storage']},
           'sliceThenStorage': {'0x', PANIC['division'], PANIC['storage']},
           'allocateThenSlice': {'0x', PANIC['allocation']},
           'sliceThenAllocate': {'0x', PANIC['allocation']}, 'effects': {'0x'}, 'padded': {'0x'},
           'keptApart': {'0x'}, 'named': {'0x'}, 'chosen': {'0x'}, 'appended': {'0x', PANIC['storage']},
           'encodedBeside': {'0x', PANIC['division']}, 'sameAsPacked': {'0x'}}


def payload(length, start=1):
    return bytes((start + i) % 251 + 1 for i in range(length))


def arguments(types, values):
    """ABI arguments whose `bytes` padding is all ones."""
    head, tail = [], b''
    for kind, value in zip(types, values, strict=True):
        if kind == 'bytes':
            head.append((32 * len(types) + len(tail)).to_bytes(32, 'big'))
            tail += len(value).to_bytes(32, 'big') + value + b'\xff' * (-len(value) % 32)
        elif kind == 'bytes[]':
            head.append((32 * len(types) + len(tail)).to_bytes(32, 'big'))
            offset, places, items = 32 * len(value), [], b''
            for item in value:
                places.append((offset + len(items)).to_bytes(32, 'big'))
                items += len(item).to_bytes(32, 'big') + item + b'\xff' * (-len(item) % 32)
            tail += len(value).to_bytes(32, 'big') + b''.join(places) + items
        else:
            head.append(encode([kind], [value]))
    return b''.join(head) + tail


def slice_calls():
    """The deterministic `(signature, types, values)` calls."""
    calls = []

    def add(name, types, *values):
        calls.append((f'{name}({",".join(types)})', types, values))

    two, bounded = ['bytes', 'bytes'], ['bytes', 'uint256']
    three = ['bytes', 'uint256', 'uint256']
    for name in ('last', 'first'):
        for a in (0, 1, 32, 33):
            for b in (0, 1, 2, 3, 34, 66):
                add(name, two, payload(a), payload(b, 90))
    for name in ('alone', 'throughHelper', 'storageThenSlice', 'named', 'chosen', 'appended'):
        for n, i in ((0, 0), (0, 1), (5, 0), (5, 4), (5, 5), (5, 6), (64, 1), (70, 32), (5, MAX)):
            add(name, bounded, payload(n), i)
    for i, j in ((0, 0), (1, 3), (3, 1), (3, 3), (5, 5), (5, 6), (6, 5), (2, 33), (32, 40)):
        for n in (5, 40):
            add('several', ['bytes', 'bytes', 'uint256', 'uint256'], payload(n), payload(36, 60), i, j)
            add('nested', three, payload(n), i, j)
            add('padded', three, payload(n), i, j)
    for i, n in ((0, 0), (1, 3), (3, 1), (2, 5), (4, 4), (1, MAX), (MAX, 1), (MAX, MAX), (0, 40), (2, 60), (30, 20)):
        add('computed', three, payload(40), i, n)
    for x in (0, 1, 7, 8):
        add('messageTail', ['uint256', 'bytes'], x, payload(7))
    for x in (0, 3, 4, 5, 68, 69):
        for y in (0, 4, 6, 68, 69):
            add('messageParts', ['uint256', 'uint256'], x, y)
    for items in ([], [payload(3)], [payload(3), payload(40, 9)], [payload(1), b'', payload(4, 70)]):
        for i in (0, 1, 2, 3, 4):
            add('elements', ['bytes[]', 'uint256'], items, i)
    for i in (0, 3, 4, MAX):
        for d in (0, 1, 3):
            for name in ('panicThenSlice', 'sliceThenPanic', 'sliceThenStorage',
                         'encodedBeside'):
                add(name, three, payload(3), i, d)
        for n in (0, 1, 33, 1 << 64, MAX):
            for name in ('allocateThenSlice', 'sliceThenAllocate'):
                add(name, three, payload(3), i, n)
    for a, n, i in ((0, 0, 0), (3, 40, 7), (33, 5, 5), (33, 5, 6), (32, 64, 32)):
        for name in ('keptApart', 'sameAsPacked'):
            add(name, ['bytes', 'bytes', 'uint256'], payload(a), payload(n, 44), i)
    for n in (0, 1, 2, 3, 9, 40):
        for k in (1, 2, 3):
            add('combine', ['uint32', 'uint16', 'bytes'], 7, k, payload(n, 20))
    return calls


def send(built, signature, types, values, cut=0):
    data = t.selector(signature) + arguments(types, values)
    built.raw(signature[:signature.index('(')], data[:len(data) - cut])


def required(target, aligned):
    """The transactions every run makes."""
    built = t.Plan(target, 0, aligned)

    def store(length):
        send(built, 'store(bytes)', ['bytes'], [payload(length, 200)])

    send(built, 'setOptions(uint32,uint16,bytes)', ['uint32', 'uint16', 'bytes'], [7, 1, payload(5, 130)])
    send(built, 'setOptions(uint32,uint16,bytes)', ['uint32', 'uint16', 'bytes'], [7, 2, payload(45, 130)])
    for index, (signature, types, values) in enumerate(slice_calls()):
        if index % 40 == 0:
            store((0, 5, 31, 32, 70)[index // 40 % 5])
        send(built, signature, types, values)
        if not aligned and types[-1] == 'bytes' and len(values[-1]) % 32:
            # Cut inside the padding (accepted), then inside the payload (rejected).
            padding = -len(values[-1]) % 32
            send(built, signature, types, values, padding)
            send(built, signature, types, values, padding + 1)
    # A storage argument with an invalid header, beside slices in and out of bounds.
    for header in (3, 1, 2 * 32):
        built.add('corrupt(uint256)', ['uint256'], [header])
        for i in (0, 3, 4):
            for name in ('storageThenSlice', 'appended'):
                send(built, f'{name}(bytes,uint256)', ['bytes', 'uint256'], [payload(3), i])
            for d in (0, 1):
                send(built, 'sliceThenStorage(bytes,uint256,uint256)', ['bytes', 'uint256', 'uint256'],
                     [payload(3), i, d])
    store(3)
    # Each success moves the bound; the fifth call of length 5 is out of range in its last slice.
    for length in (9, 5, 5, 5, 5, 5, 40):
        send(built, 'effects(bytes)', ['bytes'], [payload(length)])
        built.add('read()')
    return built


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = required(target, aligned)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        n = rng.randrange(80)
        send(built, 'several(bytes,bytes,uint256,uint256)', ['bytes', 'bytes', 'uint256', 'uint256'],
             [payload(n, rng.randrange(200)), payload(rng.randrange(80)), rng.randrange(n + 2),
              rng.randrange(n + 2)])
    return built.calls


def check(rows, calls):
    """Every root returns, and each reaches every failure listed for it."""
    t.require_statuses(rows)
    returned, reverts = set(), {}
    for tx, row in zip(calls, rows, strict=True):
        if row['status'] == 'ok':
            returned.add(tx['function'])
        else:
            reverts.setdefault(tx['function'], set()).add(row['data'])
    missing = {call[0][:call[0].index('(')] for call in slice_calls()} - returned
    if missing:
        raise HarnessError(f'roots that never return: {sorted(missing)}')
    for name, wanted in REACHES.items():
        if not wanted <= reverts.get(name, set()):
            raise HarnessError(f'{name} must reach {sorted(wanted)}: {reverts.get(name)}')


# The raw plan is the longer one.
MINIMUM_TRANSACTIONS = len(required('', False).calls)
CAMPAIGN = t.Campaign(
    'calldata-slice-concat',
    '`bytes.concat` with calldata slices in every position: bounds against other failures in '
    'argument order, `msg.data`, nested slices, `bytes[]` elements, clean padding, on source EVM '
    '/ Denote / compiled model',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265, mutant=MUTANT, raw=True,
    check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
