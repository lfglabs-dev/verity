"""The exact `SliceTwo` contract of #3106 through source EVM, Denote and compiled model, under
solc 0.8.28 & 0.8.34 and legacy & via-IR.

`SliceTwoSequence.sol` is the issue's reproduction verbatim except the pragma, widened from
`0.8.28` to `>=0.8.28` so solc 0.8.34 compiles it (checked against the copy pinned by
`check_calldata_view_helper_results_rejections.py`). Its private `_slice2` splits a calldata
blob laid out as `abi.encode(bytes, bytes)` into two `bytes calldata` views without reverting,
reading Yul `calldataload` at computed offsets inside the blob. The blobs are well-formed
encodings (empty, short and multi-word members, non-canonical member offsets) and malformed
ones: shorter than two words, member offsets and lengths past the end, exactly at and one past
the bound, overlapping members, offsets and lengths near `2^256`, unaligned offsets; the root is
also passed with a non-canonical head offset, and with a root offset or length the ABI decoder
rejects.

`--legacy` imports and compiles with the legacy pipeline and the optimizer off (the reporter's
profile with `--solc 0.8.28`); via-IR runs the optimizer (200 runs). `--negative-control`
changes `lt(len, 0x40)` to `lt(len, 0x41)` on the model route only, which must diverge.
"""
import argparse
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode

from .check_calldata_view_helper_results import COMPILERS, MAX, SENDER, calldata, campaign, word
from .check_calldata_view_helper_results_rejections import ISSUE_SOURCE
from .engine import ROOT, HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/SliceTwoSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/SliceTwoSequenceModel.lean')
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "SliceTwoSequence.sol"'
NEGATIVE_SWAP = ('ok := iszero(lt(len, 0x40))', 'ok := iszero(lt(len, 0x41))')
SIGNATURES = {'lengths': 'lengths(bytes)'}

# Deterministic prefix: every blob shape below, the non-canonical roots and the decoder reverts.
MINIMUM_TRANSACTIONS = 96


def raw(o0, o1, tail=b''):
    """A blob whose two head words are `o0` and `o1`, followed by `tail`."""
    return word(o0) + word(o1) + tail


def blob_shapes():
    wide = [MAX, MAX - 0x1f, 1 << 255, (1 << 256) - 0x24, 1 << 64]
    shapes = [encode(['bytes', 'bytes'], [a, b]) for a, b in (
        (b'', b''), (b'abc', bytes(range(40))), (bytes(range(100)), b''), (b'\x01' * 32, b'\x02' * 33),
        (bytes(range(64)), bytes(range(64))))]
    shapes += [b'', b'\x01', bytes(range(31)), bytes(range(32)), bytes(range(63)), bytes(64)]
    # Non-canonical member offsets: the second member first, junk between head and tails.
    shapes.append(raw(0x80, 0x40, word(3) + b'xyz'.ljust(32, b'\0') + word(1) + b'q'.ljust(32, b'\0')))
    shapes.append(raw(0x60, 0x40, word(0) + word(0) + word(0)))
    # Overlapping members: the same tail, a member at the head, the head words read as lengths.
    shapes.append(raw(0x40, 0x40, word(5) + b'hello'.ljust(32, b'\0')))
    shapes.append(raw(0, 0x20))
    shapes.append(raw(0x20, 0))
    shapes.append(raw(0, 0))
    # Offsets and lengths exactly at, and one past, the bound `len - 0x20 - o`.
    body = word(0x20) + bytes(32)
    shapes.append(raw(0x40, 0x40, body))          # l = 0x20 = lim - o: in range
    shapes.append(raw(0x40, 0x40, word(0x21) + bytes(32)))
    shapes.append(raw(0x60, 0x60, word(0) + word(0)))  # o = lim
    shapes.append(raw(0x61, 0x40, word(0) + word(0) + word(0)))  # o = lim + 1
    shapes.append(raw(0x41, 0x40, word(0) + word(0)))  # unaligned member offset
    # Offsets and lengths past the end and near 2^256.
    for value in wide:
        shapes.append(raw(value, 0x40, word(1) + word(0)))
        shapes.append(raw(0x40, value, word(1) + word(0)))
        shapes.append(raw(0x40, 0x40, word(value) + word(0)))
    return shapes


def transactions_for(count, seed, target):
    rng = random.Random(seed)
    calls = []
    expected = []

    def add(data, expect=None):
        index = len(calls)
        if (len(data) - 4) % 32:
            raise HarnessError('calldata after the selector must be word-aligned')
        words = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
        calls.append({'id': str(index), 'function': 'lengths', 'args': words, 'sender': SENDER,
                      'target': target, 'data': '0x' + data.hex(), 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
        if expect is not None:
            expected.append((str(index), expect))

    def load(blob, **kw):
        return calldata('lengths', blob, signatures=SIGNATURES, **kw)

    ok = lambda a, b: ('ok', '0x' + (word(1) + word(a) + word(b)).hex())
    shapes = blob_shapes()
    for blob in shapes:
        add(load(blob))
    for blob in shapes[:4] + shapes[10:16]:
        add(load(blob, gap=bytes(range(1, 40))))
    # Pinned outcomes, so the campaign is not vacuous: two well-formed splits, the in-range
    # bound, a rejected short blob and decoder reverts.
    add(load(encode(['bytes', 'bytes'], [b'abc', bytes(range(40))])), ok(3, 40))
    add(load(raw(0x40, 0x40, word(0x20) + bytes(32))), ok(0x20, 0x20))
    add(load(raw(0, 0)), ok(0, 0))
    add(load(bytes(31)), ('ok', '0x' + (word(0) + word(0) + word(0)).hex()))
    add(load(raw(0x40, 0x40, word(0x21) + bytes(32))), ('ok', '0x' + word(0).hex()))
    for blob in (shapes[1], b''):
        add(load(blob, offset=1 << 16), ('revert', '0x'))
        add(load(blob, offset=1 << 64), ('revert', '0x'))
        add(load(blob[:32], length=200), ('revert', '0x'))
        add(load(blob, truncate=0), ('revert', '0x'))
    add(load(shapes[1], length=MAX), ('revert', '0x'))
    while len(calls) < MINIMUM_TRANSACTIONS:
        size = rng.choice([0, 1, 33, 64, 65, 100])
        add(load(encode(['bytes', 'bytes'], [bytes(rng.getrandbits(8) for _ in range(size)),
                                             bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 7, 32, 90])))])))
    if len(calls) != MINIMUM_TRANSACTIONS:
        raise HarnessError(f'deterministic prefix has {len(calls)} transactions, '
                           f'not MINIMUM_TRANSACTIONS = {MINIMUM_TRANSACTIONS}')
    words = [0, 0x20, 0x40, 0x41, 0x60, 0x80, 1 << 64, 1 << 255, MAX - 0x1f, MAX]
    while len(calls) < count:
        roll = rng.random()
        if roll < 0.35:
            blob = encode(['bytes', 'bytes'], [bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 31, 32, 33, 64, 97]))),
                                               bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 32, 65])))])
            if rng.random() < 0.5:
                # Corrupt one word of a well-formed encoding.
                at = rng.randrange(0, len(blob), 32)
                blob = blob[:at] + word(rng.choice(words + [len(blob), rng.getrandbits(256)])) + blob[at + 32:]
        elif roll < 0.7:
            pick = lambda: rng.choice(words + [rng.getrandbits(256), rng.randrange(0, 0xa0)])
            tail = b''.join(word(pick()) for _ in range(rng.choice([0, 1, 2, 3, 4])))
            blob = raw(pick(), pick(), tail)
        else:
            blob = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 31, 32, 63, 64, 65, 96, 128, 160])))
        gap = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 0, 0, 5, 32, 63])))
        add(load(blob, gap=gap))
    return calls, expected


SPEC = {'fixture': FIXTURE, 'driver': DRIVER, 'contract': 'SliceTwo', 'anchor': ANCHOR,
        'negative': NEGATIVE_SWAP, 'transactions': transactions_for}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=240)
    parser.add_argument('--seed', type=int, default=3106)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.28')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every blob shape')
    widened = ISSUE_SOURCE.replace('pragma solidity 0.8.28;', 'pragma solidity >=0.8.28;')
    if (ROOT / FIXTURE).read_text() != widened:
        raise HarnessError(f'{FIXTURE} must be the issue source with only the pragma widened')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='slice-two-calldata-views-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control, spec=SPEC)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'slice-two-calldata-views negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'slice-two-calldata-views ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'slice-two-calldata-views ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
