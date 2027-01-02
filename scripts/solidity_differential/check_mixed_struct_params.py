"""A/B/C campaign of static struct parameters beside dynamic ones (#3265).

A static struct is inline in the root head, one word per member; a dynamic struct, `bytes`,
`string` and dynamic arrays are one offset word. solc decodes the parameters in order: a
`memory` struct is allocated and validated there, a `calldata` struct's members are validated
where the body reads them. The plan sends valid tuples, a dirty word for every narrow member,
offsets past the end, at and above `2^64` and backwards, lengths around the allocation bound,
two invalid parameters at once, and every truncated head. Decoding failures are empty reverts,
except an allocation that is too large (`Panic(0x41)`), so the parameter solc rejects first is
visible in the revert data. The raw plan (A/C) also cuts calldata at every byte offset class.
"""
from pathlib import Path
import random
import sys

from .engine import HarnessError
from . import two_route_campaign as t

FIXTURE = Path('Contracts/SolidityImportSmoke/MixedStructParamsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/MixedStructParamsSequenceModel.lean')
CONTRACT = 'MixedStructParamsFixture'
MUTANT = ('return uint256(r.eid) + uint256(s.to);', 'return uint256(r.eid) ^ uint256(s.to);')
PANIC_ALLOCATION = '0x4e487b71' + format(0x41, '064x')
# The bodies add decoded words with checked arithmetic: a valid but large word overflows.
PANIC_OVERFLOW = '0x4e487b71' + format(0x11, '064x')

ROUTE = '(uint32,address,bool,int24)'
FEE = '(uint256,uint256)'
TAGGED = '(bytes4,uint8,uint40)'
SEND = '(uint32,bytes32,bytes)'
BATCH = '(address,uint16[],(address,uint96)[])'
OUTER = f'(uint8,{SEND})'
NAMES = {'Route': ROUTE, 'Fee': FEE, 'Tagged': TAGGED, 'Send': SEND, 'Batch': BATCH,
         'Outer': OUTER, 'Item[]': '(address,uint96)[]'}


def payload(size):
    return bytes(range(1, 1 + size))


def bytes_words(data):
    """ABI tail of one `bytes` value: its length and zero-padded words."""
    padded = data + bytes(-len(data) % 32)
    return [len(data)] + [int.from_bytes(padded[i:i + 32], 'big') for i in range(0, len(padded), 32)]


def head_tail(parameters):
    """Root argument words of `parameters`: ('inline', words) sits in the head and
    ('offset', words) in the tail behind one offset word relative to the head start."""
    size = 32 * sum(len(words) if kind == 'inline' else 1 for kind, words in parameters)
    head, tail = [], []
    for kind, words in parameters:
        if kind == 'inline':
            head += words
        else:
            head.append(size + 32 * len(tail))
            tail += words
    return head + tail


def word_calls():
    """The deterministic `(signature, argument words)` calls: valid tuples, a dirty word for every narrow member of every struct, offsets (root and
    inner) past the end, at `2^64` and above and backwards, array lengths around the
    allocation bound (`Panic(0x41)` against an empty revert, which depends on the free
    pointer after the preceding static structs), and two invalid parameters at once, whose
    revert data must be that of the parameter solc decodes first. Every call is also cut
    at each word of its head and extended with trailing words."""
    M, U64 = 1 << 256, 1 << 64
    tag_ok = 0xdeadbeef << 224
    neg = M - 60

    def route(eid=7, to=0x1111, live=1, delta=neg):
        return ('inline', [eid, to, live, delta])

    def fee(native=5, token=9):
        return ('inline', [native, token])

    def tagged(tag=tag_ok, mode=2, serial=(1 << 40) - 1):
        return ('inline', [tag, mode, serial])

    def send_words(eid=30101, to=0xabc, size=5, offset=96, length=None):
        tail = bytes_words(payload(size))
        return [eid, to, offset, tail[0] if length is None else length] + tail[1:]

    def send(**fields):
        return ('offset', send_words(**fields))

    def batch(owner=0x2222, ids=(1, 2, 65535), items=((0x3333, 4), (0x4444, 5)), ids_offset=96,
              items_offset=None, ids_length=None, items_length=None):
        first = [len(ids) if ids_length is None else ids_length, *ids]
        second = [len(items) if items_length is None else items_length, *(w for item in items for w in item)]
        at_ = 96 + 32 * len(first) if items_offset is None else items_offset
        return ('offset', [owner, ids_offset, at_] + first + second)

    def outer(kind=3, offset=64, **fields):
        return ('offset', [kind, offset] + send_words(**fields))

    def array(*words, length=None):
        return ('offset', [len(words) if length is None else length, *words])

    def items(*pairs, length=None):
        return ('offset', [len(pairs) if length is None else length, *(w for pair in pairs for w in pair)])

    def scalar(word):
        return ('inline', [word])

    def data(size, length=None):
        words = bytes_words(payload(size))
        return ('offset', [words[0] if length is None else length] + words[1:])

    routes = [route(), route(0, 0, 0, 0), route((1 << 32) - 1, (1 << 160) - 1, 1, M - (1 << 23)),
              route(delta=(1 << 23) - 1)]
    bad_routes = [route(eid=1 << 32), route(to=1 << 160), route(live=2), route(delta=1 << 23),
                  route(delta=M - (1 << 23) - 1)]
    tags = [tagged(), tagged(0, 0, 0)]
    bad_tags = [tagged(tag=tag_ok | 1), tagged(mode=3), tagged(serial=1 << 40)]
    fees = [fee(), fee(0, 0)]
    sends = [send(size=size) for size in (0, 5, 32, 33)] + [send(offset=128, size=5)]
    bad_sends = [send(eid=1 << 32), send(offset=U64), send(offset=U64 - 1), send(offset=4096),
                 send(offset=M - 32), send(length=U64), send(length=U64 - 1), send(length=1 << 20)]
    batches = [batch(), batch(ids=(), items=()), batch(ids=(7,))]
    bad_batches = [batch(owner=1 << 160), batch(ids=(1, 65536)), batch(items=((1 << 160, 1),)),
                   batch(items=((1, 1 << 96),)), batch(ids_offset=U64), batch(items_offset=U64),
                   batch(ids_offset=4096), batch(items_offset=M - 32), batch(ids_length=U64),
                   batch(items_length=U64), batch(ids_length=1 << 30), batch(items_length=1 << 30)]
    outers = [outer(), outer(size=33)]
    bad_outers = [outer(kind=256), outer(offset=U64), outer(offset=4096), outer(eid=1 << 32),
                  outer(length=U64)]

    shapes = {
        'dynamicFirst((uint32,bytes32,bytes),(uint256,uint256))': [(sends, bad_sends), (fees, [])],
        'staticFirst((uint32,address,bool,int24),(uint32,bytes32,bytes))': [
            (routes, bad_routes), (sends, bad_sends)],
        'readsOneMember((uint32,address,bool,int24),(uint32,bytes32,bytes))': [
            (routes, bad_routes), (sends, bad_sends)],
        'readsBackwards((bytes4,uint8,uint40),(address,uint16[],(address,uint96)[]))': [
            (tags, bad_tags), (batches, bad_batches)],
        'memoryDynamicFirst((address,uint16[],(address,uint96)[]),(uint32,address,bool,int24))': [
            (batches, bad_batches), (routes, bad_routes)],
        'memoryStaticFirst((uint32,address,bool,int24),(address,uint16[],(address,uint96)[]))': [
            (routes, bad_routes), (batches, bad_batches)],
        'staticCalldataDynamicMemory((uint32,address,bool,int24),(uint32,bytes32,bytes))': [
            (routes, bad_routes), (sends, bad_sends)],
        'staticMemoryDynamicCalldata((uint32,bytes32,bytes),(bytes4,uint8,uint40))': [
            (sends, bad_sends), (tags, bad_tags)],
        'between((uint32,address,bool,int24),(uint32,bytes32,bytes),(bytes4,uint8,uint40))': [
            (routes, bad_routes[:2]), (sends, bad_sends), (tags, bad_tags)],
        'several((bytes4,uint8,uint40),(uint32,bytes32,bytes),(uint32,address,bool,int24),'
        '(uint8,(uint32,bytes32,bytes)),uint8)': [
            (tags, bad_tags), (sends[:2], bad_sends), (routes[:2], bad_routes), (outers, bad_outers),
            ([scalar(9)], [scalar(256)])],
        'besideOthers(uint8,(uint256,uint256),bytes,(uint32,bytes32,bytes),uint16[],string)': [
            ([scalar(1)], [scalar(256)]), (fees, []), ([data(5), data(0)], [data(5, U64), data(5, 4096)]),
            (sends[:2], bad_sends[:4]), ([array(1, 2)], [array(1, 65536), array(1, length=U64)]),
            ([data(33)], [data(5, U64), data(5, 4096)])],
        'besideArrays((bytes4,uint8,uint40),(address,uint96)[],uint16[2],(uint32,address,bool,int24),'
        'uint64[])': [
            (tags, bad_tags), ([items((1, 2), (3, 4)), items()],
                               [items((1 << 160, 1)), items((1, 1 << 96)), items(length=U64),
                                items(length=1 << 30)]),
            ([('inline', [7, 8])], [('inline', [7, 65536])]), (routes[:2], bad_routes),
            ([array(5, 6)], [array(length=U64), array(length=9)])],
        'toHelper((uint32,bytes32,bytes),(uint32,address,bool,int24))': [
            (sends, bad_sends), (routes, bad_routes)],
        'inPlaceDynamicFirst((address,uint16[],(address,uint96)[]),(uint32,address,bool,int24))': [
            (batches, bad_batches), (routes, bad_routes)],
        'inPlaceStaticFirst((uint32,address,bool,int24),(address,uint16[],(address,uint96)[]))': [
            (routes, bad_routes), (batches, bad_batches)],
        'inPlaceBeforeArray((uint32,address,bool,int24),(uint256,uint256),uint16[],(uint32,bytes32,bytes))': [
            (routes, bad_routes), (fees, []), ([array(1, 2)], [array(1, 65536), array(length=U64)]),
            (sends[:2], bad_sends[:4])],
        'inPlaceBeforeBytes((uint32,address,bool,int24),bytes)': [
            (routes, bad_routes), ([data(5), data(0)], [data(5, U64), data(5, 4096)])],
    }
    calls = []
    for sig, parameters in shapes.items():
        good = [valid[0] for valid, _ in parameters]
        head_words = sum(len(words) if kind == 'inline' else 1 for kind, words in good)
        full = head_tail(good)
        # Valid: every sample of every parameter, the others at their first value.
        calls += [(sig, full)]
        for i, (valid, _) in enumerate(parameters):
            calls += [(sig, head_tail(good[:i] + [v] + good[i + 1:])) for v in valid[1:]]
        # Zero calldata, every truncated head, a missing last word, trailing words.
        calls += [(sig, full[:n]) for n in range(head_words + 1)]
        calls += [(sig, full[:-1]), (sig, full + [0]), (sig, full + [M - 1] * 3)]
        # One invalid parameter, then every pair of parameters with two invalid ones.
        for i, (_, bad) in enumerate(parameters):
            calls += [(sig, head_tail(good[:i] + [b] + good[i + 1:])) for b in bad]
        for i in range(len(parameters)):
            for j in range(i + 1, len(parameters)):
                for a in parameters[i][1][:1] + parameters[i][1][-3:]:
                    for b in parameters[j][1][:1] + parameters[j][1][-3:]:
                        pair = list(good)
                        pair[i], pair[j] = a, b
                        calls.append((sig, head_tail(pair)))
        # Root offsets: past the end, `2^64 - 1`, `2^64`, wrapping, into the head, unaligned.
        at_ = 0
        for kind, words in good:
            if kind == 'offset':
                for offset in (32 * len(full), 32 * len(full) - 32, U64 - 1, U64, M - 32, M - 4, 0, full[at_] + 1):
                    calls.append((sig, full[:at_] + [offset] + full[at_ + 1:]))
            at_ += len(words) if kind == 'inline' else 1
    # Array and byte lengths around the allocation bound `2^64 - 1`. One word less of free
    # memory turns the empty revert of the bounds check into `Panic(0x41)`.
    for sig in ('inPlaceBeforeArray((uint32,address,bool,int24),(uint256,uint256),uint16[],(uint32,bytes32,bytes))',
                'inPlaceStaticFirst((uint32,address,bool,int24),(address,uint16[],(address,uint96)[]))',
                'inPlaceDynamicFirst((address,uint16[],(address,uint96)[]),(uint32,address,bool,int24))',
                'memoryStaticFirst((uint32,address,bool,int24),(address,uint16[],(address,uint96)[]))'):
        for words in range(0, 24):
            length = (1 << 59) - 1 - words
            if sig.startswith('inPlaceBeforeArray'):
                parameters = [route(), fee(), array(1, length=length), send()]
            elif sig.startswith('inPlaceDynamicFirst'):
                parameters = [batch(ids_length=length), route()]
            else:
                parameters = [route(), batch(ids_length=length)]
            calls.append((sig, head_tail(parameters)))
    sig = 'inPlaceBeforeBytes((uint32,address,bool,int24),bytes)'
    calls += [(sig, head_tail([route(), data(5, U64 - 1 - 32 * words - delta)]))
              for words in range(0, 12) for delta in (0, 31)]
    return calls


def source_signatures():
    """The driver's spelling of every root (struct names) -> its ABI signature."""
    listed = [line.strip()[len('function '):] for line in (t.ROOT / DRIVER).read_text().splitlines()
              if line.startswith('  function ')]
    out = {}
    for root in listed:
        name, _, arguments = root.replace('«', '').replace('»', '')[:-1].partition('(')
        out[root] = f"{name}({','.join(NAMES.get(a.strip(), a.strip()) for a in arguments.split(',') if a)})"
    return out


def plan(count, seed, target, accounts, aligned):
    rng = random.Random(seed)
    built = t.Plan(target, 0, aligned)
    calls = word_calls()

    def send(signature, data):
        built.raw(signature[:signature.index('(')], t.selector(signature) + data)

    def encoded(words):
        return b''.join(word.to_bytes(32, 'big') for word in words)

    built.add('read()')
    if aligned:
        for signature, words in calls:
            send(signature, encoded(words))
        built.add('fail()')
        built.add('change(uint256)', ['uint256'], [7])
    else:
        # The first call of every root is a valid one: cut it at each class of byte offset
        # (inside a head word, inside a length, inside the last payload) and extend it.
        first = {}
        for signature, words in calls:
            first.setdefault(signature, encoded(words))
        for signature, data in first.items():
            send(signature, data)
            for size in range(1, len(data), 13):
                send(signature, data[:size])
            for cut in (1, 26, 27, 28, 31, 32, 33):
                send(signature, data[:-cut])
            send(signature, data + rng.randbytes(1))
            send(signature, data + rng.randbytes(45))
    built.add('read()')
    if count < len(built.calls):
        raise HarnessError(f'at least {len(built.calls)} transactions cover every shape')
    while len(built.calls) < count:
        # One word of a call replaced by a word near a bound.
        signature, words = rng.choice(calls)
        words = list(words)
        if words:
            words[rng.randrange(len(words))] = rng.choice(
                [0, 1, 2, 3, 32, 64, 1 << 24, 1 << 32, 1 << 64, (1 << 64) - 1, (1 << 256) - 1,
                 rng.getrandbits(256)])
        send(signature, encoded(words))
    return built.calls


def check(rows, calls):
    """Every root succeeds and reverts, and a decoder allocation panics in every shape with an
    eager dynamic parameter behind or before a static struct."""
    t.require_statuses(rows)
    statuses, panics = {}, set()
    for tx, row in zip(calls, rows, strict=True):
        statuses.setdefault(tx['function'], set()).add(row['status'])
        if row['status'] == 'revert':
            if row['data'] == PANIC_ALLOCATION:
                panics.add(tx['function'])
            elif row['data'] not in ('0x', PANIC_OVERFLOW):
                raise HarnessError(f'unexpected revert data {row["data"]} of {tx["function"]}')
    for name in {signature[:signature.index('(')] for signature, _ in word_calls()}:
        if statuses.get(name) != {'ok', 'revert'}:
            raise HarnessError(f'{name}: expected successes and reverts, got {statuses.get(name)}')
    if any('args' not in tx for tx in calls):
        return
    eager = {'memoryDynamicFirst', 'memoryStaticFirst', 'staticCalldataDynamicMemory', 'several',
             'besideOthers', 'besideArrays', 'toHelper', 'inPlaceDynamicFirst', 'inPlaceStaticFirst',
             'inPlaceBeforeArray', 'inPlaceBeforeBytes'}
    if panics != eager:
        raise HarnessError(f'allocation panics in {sorted(panics)}, expected {sorted(eager)}')


MINIMUM_TRANSACTIONS = len(word_calls()) + 4
CAMPAIGN = t.Campaign(
    'mixed-struct-params',
    'static and dynamic struct parameters of one function, in `calldata` and `memory`, on valid and '
    'malformed calldata: source EVM / Denote / compiled model on word-aligned calldata, source EVM / '
    'compiled model on raw calldata',
    FIXTURE, DRIVER, CONTRACT, plan, MINIMUM_TRANSACTIONS, 3265,
    mutant=MUTANT, raw=True, check=check, signatures=source_signatures())


def main():
    return t.main(CAMPAIGN, __doc__)


if __name__ == '__main__':
    sys.exit(main())
