"""`bytesN(<calldata bytes slice>)` as an ordered ABI-encoding argument through source EVM, Denote
and compiled model, on the four solc pipelines.

The fixture (`CalldataSliceSelectorArgSequence.sol`) passes `bytes4(data[a:b])` to typed
interface `view` calls and to `abi.encode`: through a modifier that hands `msg.data` (an inlined
`_msgData()` helper) to an internal check's `bytes calldata` parameter (named arguments,
`[0:4]`), over `msg.data` and over a root `bytes calldata` parameter with parameter bounds, and
beside a state-writing and a reverting sibling argument, before and after the slice. solc takes
the first four bytes of the slice, left-aligned and zero-padded when it is shorter, and reverts
with empty data when `start > end` or `end > length`, at the argument's position.

The policies are real contracts (`InterfaceWordStaticCallOracle.sol` on the EVM side,
`word-static-oracle-v1` in Denote): one answers one, one zero, one answers with the fold of its
calldata (length, selector and every argument word in order), one reverts with that fold and
one with empty data; plus an account without code. The `weigh*` roots return the policy's word,
so the encoded selector argument reaches the observed result byte for byte. solc's answer is
pinned against an independent model of the slice, its range checks and the argument order
(`expectation`), so agreement is never vacuous.

A/B/C runs on word-aligned calldata; A/C also runs raw calldata of any length (trailing bytes
extend `msg.data`, which the slice bounds are checked against). `--negative-control` replaces
the compiled route with solc's bytecode for the fixture with one slice moved by one byte, which
must diverge.
"""
import random
import sys
from pathlib import Path

from . import two_route_campaign as t
from .engine import HarnessError

FIXTURE = Path('Contracts/SolidityImportSmoke/CalldataSliceSelectorArgSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/CalldataSliceSelectorArgSequenceModel.lean')
ORACLE = Path('Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol')
CONTRACT = 'CalldataSliceSelectorArgFixture'
WORD = (1 << 256) - 1
# (value, failed, response length, mask) of `word-static-oracle-v1`, by policy.
ALLOW, DENY, FOLD, FOLD_REVERT, FAIL = range(5)
ORACLES = [(1, False, 32, 0), (0, False, 32, 0), (0, False, 32, WORD), (0, True, 32, WORD),
           (13, True, 0, 0)]
NO_CODE = 'no code'
PAYLOAD = bytes(range(1, 9))
MINIMUM_TRANSACTIONS = 130
MUTANT = ('ICallPolicy(policy).weigh(msg.sender, address(this), bytes4(msg.data[start:end]))',
          'ICallPolicy(policy).weigh(msg.sender, address(this), bytes4(msg.data[start + 1:end]))')
THREE = ['uint256', 'uint256', 'uint256']
SIGNATURES = {
    'setPolicy': ('setPolicy(address)', ['address']),
    'bump': ('bump(uint256)', ['uint256']),
    'ping': ('ping()', []),
    'window': ('window(uint256,uint256)', ['uint256', 'uint256']),
    'direct': ('direct(uint256)', ['uint256']),
    'param': ('param(bytes,uint256)', ['bytes', 'uint256']),
    'writeBefore': ('writeBefore(uint256,uint256,uint256)', THREE),
    'writeAfter': ('writeAfter(uint256,uint256,uint256)', THREE),
    'revertBefore': ('revertBefore(uint256,uint256,uint256)', THREE),
    'revertAfter': ('revertAfter(uint256,uint256,uint256)', THREE),
    'weighWindow': ('weighWindow(uint256,uint256)', ['uint256', 'uint256']),
    'weighParam': ('weighParam(bytes,uint256,uint256)', ['bytes', 'uint256', 'uint256']),
    'weighWrite': ('weighWrite(uint256,uint256,uint256)', THREE),
    'weighWriteFirst': ('weighWriteFirst(uint256,uint256,uint256)', THREE),
    'weighReject': ('weighReject(uint256,uint256,uint256)', THREE),
    'weighRejectFirst': ('weighRejectFirst(uint256,uint256,uint256)', THREE),
    'encodedMark': ('encodedMark(uint256,uint256,uint256)', THREE),
    'encodedMarkAfter': ('encodedMarkAfter(uint256,uint256,uint256)', THREE),
    'encodedMarkParam': ('encodedMarkParam(bytes,uint256,uint256)', ['bytes', 'uint256', 'uint256']),
    'read': ('read()', []),
}
# Roots whose answer the independent model below predicts.
PINNED = {'weighWindow', 'weighParam', 'weighWrite', 'weighWriteFirst', 'weighReject',
          'weighRejectFirst', 'encodedMark', 'encodedMarkAfter', 'encodedMarkParam'}
VALUED = ['weighWrite', 'weighWriteFirst', 'weighReject', 'weighRejectFirst']
# Slice bounds over `msg.data` (68 bytes for a two-bound call, 100 for a three-bound one) and
# over `PAYLOAD` (8 bytes): in range, short of four bytes, empty, past the end, reversed.
WINDOW = [(0, 4), (2, 6), (66, 68), (68, 68), (5, 4), (0, 69)]
PARAM = [(1, 5), (6, 8), (8, 8), (9, 9), (5, 4)]
# Short slices followed by a non-zero byte of `msg.data` (the selector's last byte, the
# `start` argument's value byte): an unmasked word would carry that byte past the slice.
SHORT_WINDOW = [(1, 3), (34, 35)]
SHORT_OPS = [('bump', [1]), ('ping', []), ('window', [0, 4]), ('weighWindow', [0, 4]),
             ('weighWindow', [5, 4]), ('weighParam', [PAYLOAD, 1, 5]), ('weighWrite', [2, 0, 4]),
             ('weighRejectFirst', [0, 0, 4])]
FULL_OPS = SHORT_OPS + [
    ('window', [1, 3]),
    *[('weighWindow', list(bounds)) for bounds in (WINDOW[1], WINDOW[2], WINDOW[3], WINDOW[5],
                                                    *SHORT_WINDOW)],
    *[('weighParam', [PAYLOAD, *bounds]) for bounds in PARAM[1:]],
    ('weighWriteFirst', [2, 0, 4]), ('weighWriteFirst', [0, 98, 100]),
    ('weighReject', [0, 5, 4]), ('weighReject', [3, 5, 4]), ('weighReject', [3, 0, 4]),
    ('weighRejectFirst', [0, 5, 4]), ('weighRejectFirst', [3, 0, 4]),
    ('writeBefore', [2, 0, 4]), ('writeAfter', [2, 0, 4]),
    ('revertBefore', [0, 0, 4]), ('revertAfter', [0, 0, 4]),
    ('revertBefore', [3, 5, 4]), ('revertAfter', [3, 5, 4]),
]


def word(value):
    return value.to_bytes(32, 'big')


def fold(calldata):
    """`WordStaticOracle`'s fold: length, selector, then every calldata word in order."""
    acc = (len(calldata) * 31 + int.from_bytes(calldata[:4], 'big')) % 2 ** 256
    for offset in range(4, len(calldata), 32):
        chunk = int.from_bytes(calldata[offset:offset + 32].ljust(32, b'\0'), 'big')
        acc = (acc * 31 + chunk) % 2 ** 256
    return acc


def slice_word(base, start, end):
    """`bytes4(base[start:end])` as a left-aligned word, or `None` where solc reverts."""
    if start > end or end > len(base):
        return None
    return base[start:end][:4].ljust(4, b'\0') + bytes(28)


def address_word(account):
    return bytes(12) + bytes.fromhex(account[2:])


def policy_answer(policy, calldata):
    """(status, data) of the installed policy answering `calldata`."""
    if policy in (None, NO_CODE):
        # The decoder rejects the empty answer of an account without code: `revert(0, 0)`.
        return 'revert', b''
    value, failed, length, mask = ORACLES[policy]
    return ('revert' if failed else 'ok'), word(value ^ (fold(calldata) & mask))[:length]


def expectation(model, root, args, data):
    """(status, data) solc must produce for a pinned root, from this independent model."""
    # `abi.encode(address, bytes4)` and `(address, bytes4, uint256)` as `bytes memory`: the offset
    # word, the length and the static tuple; the address is the sender `_mark` returns.
    sender = address_word(t.SENDER)
    if root in ('encodedMark', 'encodedMarkAfter'):
        chunk = slice_word(data, *args[1:])
        if chunk is None:
            return 'revert', b''
        return 'ok', word(32) + word(64) + (sender + chunk if root == 'encodedMark'
                                            else chunk + sender)
    if root == 'encodedMarkParam':
        payload, _, start = args
        chunk = slice_word(payload, start, len(payload))
        return ('revert', b'') if chunk is None else (
            'ok', word(32) + word(96) + sender + chunk + word(len(payload)))
    # The `weigh*` shapes: the arguments are evaluated left to right, so `_nonzero` (a revert
    # with `Rejected(0)`) comes before the slice's range check when it is written before it.
    base, (start, end) = (args[0], args[1:]) if root == 'weighParam' else (data, args[-2:])
    value = args[0] if root in VALUED else None
    chunk = slice_word(base, start, end)
    if root == 'weighReject' and value == 0:
        return 'revert', t.selector('Rejected(uint256)') + word(0)
    if chunk is None:
        return 'revert', b''
    if root == 'weighRejectFirst' and value == 0:
        return 'revert', t.selector('Rejected(uint256)') + word(0)
    if root in ('weighWriteFirst', 'weighRejectFirst'):
        calldata = t.selector('weighFirst(bytes4,address)') + chunk + address_word(t.SENDER)
    else:
        calldata = (t.selector('weigh(address,address,bytes4)') + address_word(t.SENDER)
                    + address_word(model.target) + chunk)
    return policy_answer(model.policy, calldata)


class Model:
    """The policy installed so far, as the sequence's `setPolicy` calls set it."""

    def __init__(self, target, accounts):
        self.target, self.accounts, self.policy = target, accounts, None

    def install(self, policy):
        self.policy = policy
        return t.EMPTY if policy == NO_CODE else self.accounts[policy]


def call(plan, model, root, args, extra=b''):
    """Add one call; a pinned root also records what solc must answer."""
    signature, types = SIGNATURES[root]
    entry = plan.add(signature, types, args, extra=extra)
    if root in PINNED:
        status, answer = expectation(model, root, args, bytes.fromhex(entry['data'][2:]))
        entry['expect'] = {'status': status, 'data': '0x' + answer.hex()}
    return entry


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built, model = t.Plan(target, len(accounts), aligned), Model(target, accounts)

    def spare(raw):
        return bytes(32) if aligned else raw

    for policy in (ALLOW, DENY, FOLD, FOLD_REVERT, FAIL, NO_CODE):
        full = policy in (FOLD, FOLD_REVERT)
        call(built, model, 'setPolicy', [model.install(policy)])
        for root, args in FULL_OPS if full else SHORT_OPS:
            extra = b''
            if root == 'ping' or (root == 'bump' and full):
                extra = spare(bytes(range(1, 8)))
            call(built, model, root, args, extra)
        if full:
            # Trailing calldata extends `msg.data`: a slice may reach into it, or one past it.
            extra = spare(bytes(range(1, 8)))
            call(built, model, 'weighWindow', [66, 68 + len(extra)], extra)
            call(built, model, 'weighWindow', [68, 69 + len(extra)], extra)
    for start in (0, 34, 36, 37):
        call(built, model, 'direct', [start])
    for start in (0, 5, 9):
        call(built, model, 'param', [PAYLOAD, start])
    for bounds in WINDOW:
        call(built, model, 'encodedMark', [2, *bounds])
        call(built, model, 'encodedMarkAfter', [3, *bounds])
    for start in (0, 3, 8, 9):
        call(built, model, 'encodedMarkParam', [PAYLOAD, 2, start])
    call(built, model, 'read', [])
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        start = rng.randrange(0, 40)
        end = (start + rng.randrange(-2, 8)) % 2 ** 256
        extra = bytes(32 * rng.randrange(0, 3)) if aligned else rng.randbytes(rng.randrange(0, 40))
        choice = rng.randrange(7)
        if choice == 0:
            call(built, model, 'setPolicy',
                 [model.install(rng.choice([*range(len(ORACLES)), NO_CODE]))])
        elif choice == 1:
            call(built, model, 'weighWindow', [start, end], extra)
        elif choice == 2:
            call(built, model, 'weighParam',
                 [rng.randbytes(rng.randrange(0, 12)), start % 14, end % 14])
        elif choice == 3:
            call(built, model, rng.choice(VALUED), [rng.choice([0, 1, 5]), start, end], extra)
        elif choice == 4:
            call(built, model, rng.choice(['encodedMark', 'encodedMarkAfter']),
                 [rng.choice([0, 2]), start, end], extra)
        elif choice == 5:
            call(built, model, rng.choice(['writeBefore', 'writeAfter', 'revertBefore',
                                           'revertAfter']), [rng.choice([0, 2]), start, end])
        else:
            call(built, model, 'read', [])
    return built.calls


def setup(accounts):
    storage = tuple(
        (account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
        for account, parameters in zip(accounts, ORACLES, strict=True)
        for slot, value in enumerate(parameters))
    environment = {'program': 'word-static-oracle-v1',
                   'accounts': [str(int(account, 16)) for account in accounts],
                   'emptyAccounts': [str(int(t.EMPTY, 16))], 'gas': '1000000'}
    return t.Setup(storage=storage, environment=environment)


def check(rows, calls):
    """solc's own answers match the model on every pinned call, and enough calls are pinned."""
    t.require_statuses(rows)
    pinned = 0
    for tx, row in zip(calls, rows, strict=True):
        want = tx.get('expect')
        if want is None:
            continue
        pinned += 1
        if row['status'] != want['status'] or row['data'] != want['data']:
            raise HarnessError(f'transaction {tx["id"]}: solc answered {row["status"]} '
                               f'{row["data"]}, the slice model predicts {want}')
    if 2 * pinned < len(calls):
        raise HarnessError('too few pinned transactions')


CAMPAIGN = t.Campaign(
    'calldata-slice-selector-arg',
    'bytesN(calldata slice) as an ordered ABI-encoding argument: source EVM / Denote / compiled '
    'model on word-aligned calldata, source EVM / compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3307,
    helpers=tuple(t.Helper(ORACLE.name, 'WordStaticOracle', ('uint256', 'bool', 'uint256', 'uint256'),
                           parameters) for parameters in ORACLES),
    helper_sources={ORACLE.name: ORACLE}, setup=setup, mutant=MUTANT, raw=True, check=check)


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
