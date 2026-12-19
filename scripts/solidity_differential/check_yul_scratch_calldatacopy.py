"""3-route A/B/C differential for non-bumping Yul scratch `calldatacopy` + `keccak256`."""
from pathlib import Path
import random, sys
from eth_abi import encode
from eth_utils import keccak
from . import two_route_campaign as t
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/YulScratchCalldatacopySequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/YulScratchCalldatacopySequenceModel.lean')
MINIMUM_TRANSACTIONS = 80
TAG = bytes.fromhex('0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20')
ADDR = '0x0000000000000000000000000000000000001234'
SIG_ENV = 'hashEnvelope(bytes,address,uint8,bytes32,uint8,bool,uint256)'
SIGS = {'hashEnvelope(bytes,address,Mode,bytes32,uint8,bool,uint256)': SIG_ENV}
SIZES = (0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100)
MUTANT = ('calldatacopy(p, data.offset, data.length)', 'calldatacopy(add(p, 1), data.offset, data.length)')
W = lambda n: n.to_bytes(32, 'big')
MK = lambda n, s=3: bytes((i * 17 + s) % 256 for i in range(n))
B3 = ['bytes32', 'bytes32', 'bytes32']


def ov_want(p, fill):
    b, d = bytearray(max(64, 31 + len(p))), bytearray(max(64, len(p)))
    b[32:64], b[31:31 + len(p)] = fill, p
    ph = keccak(bytes(b[31:31 + len(p)]))
    b[1:33] = ph
    d[:32], d[32:64], d[:len(p)] = b'\xff' * 32, fill, p
    return encode(B3, [ph, keccak(bytes(b[1:64])), keccak(bytes(d[:64]))])


def patch_want(p, patch):
    b = bytearray(max(36, len(p))); b[:len(p)] = p; b[2:34] = patch; b[1], b[35] = patch[0], patch[1]
    return keccak(bytes(b[:len(p)]))


def pair_want(take, a, b):
    buf = bytearray(max(len(a), 16 + len(b))); buf[:len(a)] = a; buf[16:16 + len(b)] = b
    return encode(B3, [keccak(bytes(buf[:len(a)])), keccak(bytes(buf[16:16 + len(b)])), keccak(b) if take else bytes(32)])


def plan(count, seed, target, _accounts, aligned):
    rng, p, ctr, last = random.Random(seed), t.Plan(target, 0, aligned), 0, bytes(32)
    pin = lambda sig, tys, vs, w: p.add(sig, tys, vs).__setitem__('expect', ('ok', '0x' + w.hex()))
    for i, n in enumerate(SIZES):
        bs, fill, m, sm, fl, cnt = MK(n, i + 1), MK(32, i + 9), i % 3, (i * 29) % 256, bool(i % 2), i * 11
        inner = keccak(encode(['bytes32', 'bytes32', 'address', 'uint8', 'uint8', 'bool', 'uint256', 'bytes32'],
                              [TAG, fill, ADDR, m, sm, fl, cnt, keccak(bs)]))
        pin(SIG_ENV, ('bytes', 'address', 'uint8', 'bytes32', 'uint8', 'bool', 'uint256'), (bs, ADDR, m, fill, sm, fl, cnt), keccak(b'\xab\xcd\xef' + inner))
        pin('hashForwarded(bytes)', ('bytes',), (bs,), encode(['uint256', 'bytes32'], [n, keccak(bs)]))
        pin('hashOverlap(bytes,bytes32)', ('bytes', 'bytes32'), (bs, fill), ov_want(bs, fill))
        pin('hashPatched(bytes,bytes32)', ('bytes', 'bytes32'), (bs, fill), patch_want(bs, fill))
    for a, b in ((b'', b''), (b'\x01', b'\x02'), (MK(50, 1), MK(10, 2)), (MK(10, 3), MK(50, 4))):
        for take in (False, True):
            pin('hashPairAndBranch(bool,bytes,bytes)', ('bool', 'bytes', 'bytes'), (take, a, b), pair_want(take, a, b))
    for i, (lbl, n) in enumerate((('', 0), ('a', 1), ('alpha-beta-gamma', 33), ('x' * 65, 100))):
        bs, tag, live = MK(n, i + 5), MK(32, i + 21), bytearray((n % 5) * 8 + 8)
        live[0], live[-1] = n % 256, 0x5a
        last = keccak(encode(['bytes32', 'bytes32', 'bytes32', 'bytes'], [tag, keccak(lbl.encode()), keccak(bs), bytes(live)]))
        ctr += 1
        pin('hashStringMemSafe(string,bytes,bytes32)', ('string', 'bytes', 'bytes32'), (lbl, bs, tag), last)
    pin('read()', (), (), encode(['uint256', 'bytes32'], [ctr, last]))
    sel = t.selector('hashForwarded(bytes)')
    p.raw('hashForwarded', sel + W(32) + W(5) + b'abcde' + b'\xa5' * 27)['expect'] = ('ok', '0x' + encode(['uint256', 'bytes32'], [5, keccak(b'abcde')]).hex())
    p.raw('hashForwarded', sel + W(64) + b'\x77' * 32 + W(3) + b'xyz'.ljust(32, b'\0'))['expect'] = ('ok', '0x' + encode(['uint256', 'bytes32'], [3, keccak(b'xyz')]).hex())
    for bad in (W(2**64), W(32) + W(200)):
        p.raw('hashForwarded', sel + bad)['expect'] = ('revert', '0x')
    if not aligned:
        p.raw('hashForwarded', sel + W(32) + W(5) + b'abcde')['expect'] = ('ok', '0x' + encode(['uint256', 'bytes32'], [5, keccak(b'abcde')]).hex())
    p.add('fail()')['expect'] = ('revert', '0x' + t.selector('SampleRevert()').hex())
    while len(p.calls) < count:
        a, b = rng.randbytes(rng.choice(SIZES)), rng.randbytes(rng.randrange(0, 40))
        pin('hashPairAndBranch(bool,bytes,bytes)', ('bool', 'bytes', 'bytes'), (True, a, b), pair_want(True, a, b))
    return p.calls


def check(rows, calls):
    t.require_statuses(rows)
    for tx, row in zip(calls, rows, strict=True):
        if (row['status'], row['data']) != tx['expect']:
            raise HarnessError(f'tx {tx["id"]} ({tx["function"]}): got {row}, want {tx["expect"]}')


CAMPAIGN = t.Campaign('yul-scratch-calldatacopy', 'non-bumping Yul scratch calldatacopy + keccak256: A/B/C aligned and A/C raw',
                      FIXTURE, DRIVER, 'YulScratchCalldatacopyFixture', plan, MINIMUM_TRANSACTIONS, 3401, mutant=MUTANT, raw=True, check=check, signatures=SIGS)
if __name__ == '__main__':
    sys.exit(t.main(CAMPAIGN, __doc__))
