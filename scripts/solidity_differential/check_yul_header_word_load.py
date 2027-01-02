"""A/B/C campaign of Yul `mload(add(p, k))` over the length word and the payload (#3265).

The plan sends payloads around every offset the fixture reads (0 to 3 bytes for `k = 2`, 15 to 17,
30 to 34, 200) with dirty calldata padding, an empty last parameter included: nothing but zeros
follows it in solc's memory. The length word leaves nonzero bits above a `uint16`, so every
length but 0 makes the narrow local dirty; `KINDS` sets its value.
"""
from pathlib import Path
import random
import sys

from .check_calldata_slice_concat import payload, send
from .engine import HarnessError
from . import two_route_campaign as t

FIXTURE = Path('Contracts/SolidityImportSmoke/YulHeaderWordLoadSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulHeaderWordLoadSequenceModel.lean')
CONTRACT = 'YulHeaderWordLoadFixture'
MUTANT = ('''        assembly {
            dirty := kind
        }''', '''        dirty = kind;''')
KINDS = (b'\x00\x03', b'\x00\x02', b'\x01\x02', b'\xff\xff', b'\x80\x07')
LENGTHS = (0, 1, 2, 3, 15, 16, 17, 30, 31, 32, 33, 34, 65, 180, 220)
READERS = ('words', 'oneByte')
USERS = ('compared', 'returned', 'required', 'emitted', 'stored', 'secondBlock', 'negated',
         'shifted', 'shiftedRight', 'combined', 'narrowed', 'widened', 'wrapped', 'added',
         'encoded', 'flag', 'leftAligned', 'account', 'asserted', 'counted')
INVALID_KIND = '0x' + t.selector('InvalidKind(bytes)').hex()
OUT_OF_BOUNDS = '0x4e487b71' + format(0x32, '064x')
OVERFLOW = '0x4e487b71' + format(0x11, '064x')
ERROR_STRING = '0x08c379a0'
REACHES = {'required': ERROR_STRING, 'emitted': ERROR_STRING, 'stored': ERROR_STRING,
           'untouched': INVALID_KIND, 'guardedFirst': ERROR_STRING, 'fromCalldata': ERROR_STRING,
           'fromEncodings': ERROR_STRING, 'pastTheEnd': ERROR_STRING, 'added': OVERFLOW,
           'asserted': INVALID_KIND, 'counted': OUT_OF_BOUNDS, 'combine': INVALID_KIND}


def required(target, aligned):
    """The transactions every run makes."""
    built = t.Plan(target, 0, aligned)
    options = ['uint32', 'uint16', 'bytes']
    for key, value in ((1, payload(5, 130)), (2, payload(45, 130))):
        send(built, 'setOptions(uint32,uint16,bytes)', options, [7, key, value])
    for length in LENGTHS:
        for name in READERS:
            send(built, f'{name}(bytes)', ['bytes'], [payload(length, 150)])
        for first in (0, 20, 33):
            send(built, 'pastTheEnd(uint256,bytes,bytes)', ['uint256', 'bytes', 'bytes'],
                 [33, payload(first, 9), payload(length, 150)])
        for given, x in ((0, 1), (3, 0xffff), (4, 1 << 16), (40, 9)):
            send(built, 'untouched(bytes,uint256,bytes)', ['bytes', 'uint256', 'bytes'],
                 [payload(given, 60), x, payload(length, 150)])
        if length < 40:
            for i in (0, 1, 2, 3):
                send(built, 'fromCalldata(bytes,uint256)', ['bytes', 'uint256'],
                     [payload(length, 150), i])
            for second in (0, 2):
                send(built, 'guardedFirst(bytes,bytes)', ['bytes', 'bytes'],
                     [payload(length, 150), payload(second)])
            send(built, 'fromEncodings(uint8,uint256,bytes)', ['uint8', 'uint256', 'bytes'],
                 [0xa5, (1 << 255) + 0x1234, payload(length, 150)])
            send(built, 'store(bytes)', ['bytes'], [payload(length, 150)])
            built.add('fromStorage()')
    for x in (0, (0xa5 << 248) + (0x5a << 128) + 1, (1 << 256) - 1):
        built.add('encodedMiddle(uint256)', ['uint256'], [x])
    values = [b'', b'\x03', b'\x00', b'\xff']
    values += [kind + payload(rest, 7) for kind in KINDS for rest in (0, 1, 40)]
    for value in values:
        for name in USERS:
            send(built, f'{name}(bytes)', ['bytes'], [value])
        if len(value) > 1:
            built.add('read(uint16)', ['uint16'], [int.from_bytes(value[:2], 'big')])
        for key in (1, 2, 3):
            send(built, 'combine(uint32,uint16,bytes)', options, [7, key, value])
    return built


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = required(target, aligned)
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        name = rng.choice(READERS + USERS)
        send(built, f'{name}(bytes)', ['bytes'], [rng.randbytes(rng.randrange(70))])
    return built.calls


def check(rows, calls):
    """Every root returns, the listed failures are reached and the second block sees dirt."""
    t.require_statuses(rows)
    returned, reverts, dirty = set(), {}, False
    for tx, row in zip(calls, rows, strict=True):
        if row['status'] == 'ok':
            returned.add(tx['function'])
            if tx['function'] == 'secondBlock':
                dirty |= row['data'][2:66] != row['data'][66:130]
        else:
            reverts.setdefault(tx['function'], set()).add(row['data'][:10 + 64])
    missing = {tx['function'] for tx in calls} - returned
    if missing:
        raise HarnessError(f'roots that never return: {sorted(missing)}')
    for name, prefix in REACHES.items():
        if not any(data.startswith(prefix) for data in reverts.get(name, ())):
            raise HarnessError(f'{name} must reach {prefix}: {reverts.get(name)}')
    if not dirty:
        raise HarnessError('no call left dirty upper bits in the narrow local')


MINIMUM_TRANSACTIONS = len(required('', True).calls)
CAMPAIGN = t.Campaign(
    'yul-header-word-load',
    'Yul loads over the length word and payload of `bytes memory` values from every source, past '
    'the end of the last parameter, and every use of a dirty `uint16`, on source EVM / Denote / '
    'compiled model',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265, mutant=MUTANT, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
