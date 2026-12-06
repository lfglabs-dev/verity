"""`bytes calldata` views set by inline assembly in multi-return helpers (#3106) through source
EVM, Denote and compiled model, under solc 0.8.28 & 0.8.34 and legacy & via-IR.

The fixture (`CalldataViewHelperResultsSequence.sol`) has private helpers returning several
`bytes calldata` views mixed with `bool` / `uint256` results, whose assembly writes arbitrary
words to each view's `.offset` / `.length` from the root blob's own `.offset` / `.length` and
the arguments: in range, past the end of calldata, wrapping (`sub(blob.length, y)`), `not(x)`,
near `2^256`. An unassigned half of a view keeps solc's zero value (`calldatasize()`, 0). The
callers destructure the tuple and read the views through `.length` (returned, compared, in a
custom error, in checked `*` and `+` that panic on overflow) and Yul `.offset`; a helper
destructures another helper's views and builds its own from them. `rootWords` returns the root
blob's Yul `.offset` / `.length`. Calldata is built word by word: canonical and non-canonical
head offsets (junk between head and tail), empty, short, `abi.encode(bytes, bytes)` blobs with
empty and multi-word members, and malformed roots (offset or length past calldata, offset at
`2^64`, truncated head) whose ABI decoder reverts. `loads` reads Yul `calldataload` at arbitrary
words: below 4 (the selector bytes), past calldata, near `2^256` where `x + 32` wraps, and at a
view offset `blob.offset + k` that wraps to 0..3.

`--legacy` imports and compiles with the legacy pipeline and the optimizer off (the reporter's
profile with `--solc 0.8.28`); via-IR runs the optimizer (200 runs). `--negative-control`
changes `b.offset := x` to `b.offset := add(x, 1)` in `_mixed` on the model route only, which
must diverge.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/CalldataViewHelperResultsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/CalldataViewHelperResultsSequenceModel.lean')
CONTRACT = 'CalldataViewHelperResultsFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "CalldataViewHelperResultsSequence.sol"'
PROFILE = ('using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false, '
           'optimizerRuns := none, bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
NEGATIVE_SWAP = ('            b.offset := x\n', '            b.offset := add(x, 1)\n')
MAX = (1 << 256) - 1
PANIC_OVERFLOW = '0x4e487b71' + (0x11).to_bytes(32, 'big').hex()
OUT_OF_RANGE = '0x' + keccak(text='ViewOutOfRange(uint256,uint256)')[:4].hex()

SIGNATURES = {
    'lengths': 'lengths(bytes,uint256,uint256)',
    'mixed': 'mixed(bytes,uint256)',
    'scaled': 'scaled(bytes,uint256)',
    'shifted': 'shifted(bytes,uint256)',
    'bounded': 'bounded(bytes,uint256,uint256)',
    'rootWords': 'rootWords(bytes)',
    'loads': 'loads(bytes,uint256,uint256)',
}
EXTRA_WORDS = {'lengths': 2, 'mixed': 1, 'scaled': 1, 'shifted': 1, 'bounded': 2, 'rootWords': 0,
               'loads': 2}
# `blob.offset` of a canonical `loads` call: `4 + 3 * 32 + 32`.
LOADS_BASE = 0x84

# Deterministic prefix: every function over every blob shape and word class, `calldataload` at
# low, past-the-end and wrapping words, the malformed roots, and the overflow / custom-error
# reverts.
MINIMUM_TRANSACTIONS = 232


def word(value):
    return (value % (1 << 256)).to_bytes(32, 'big')


def calldata(function, payload, extra=(), offset=None, length=None, gap=b'', truncate=None,
             signatures=SIGNATURES):
    """`selector ++ offset word ++ extra words`, then the blob tail at `4 + offset`.

    `gap` sits between the head and the tail (a non-canonical offset); an `offset` past the
    built calldata leaves the tail at the canonical place; `length` overrides the length word;
    `truncate` cuts calldata after the selector. The result is zero-extended to whole words, as
    the Denote route reads calldata as words.
    """
    head = word(0) + b''.join(word(v) for v in extra)
    canonical = len(head) + len(gap)
    offset = canonical if offset is None else offset
    length = len(payload) if length is None else length
    body = bytearray(word(offset) + head[32:])
    start = offset if offset <= 1024 else canonical
    body += gap[:max(0, start - len(body))]
    body += b'\x00' * max(0, start - len(body))
    body = body[:start] + word(length) + payload
    body += b'\x00' * ((-len(body)) % 32)
    if truncate is not None:
        body = body[:truncate]
        body += b'\x00' * ((-len(body)) % 32)
    return keccak(text=signatures[function])[:4] + bytes(body)


def blobs(rng):
    two = [encode(['bytes', 'bytes'], [a, b]) for a, b in (
        (b'', b''), (b'abc', bytes(range(40))), (bytes(range(100)), b''), (b'\x01' * 32, b'\x02' * 33))]
    return [b'', b'\x01', bytes(range(31)), bytes(range(63)), bytes(range(64)), *two,
            bytes(rng.getrandbits(8) for _ in range(77))]


def words_for(blob):
    n = len(blob)
    return [0, 1, 0x20, 0x40, n, n + 1, 1 << 64, 1 << 255, MAX - 1, MAX]


def transactions_for(count, seed, target):
    rng = random.Random(seed)
    calls = []
    expected = []

    def add(function, data, expect=None):
        index = len(calls)
        if (len(data) - 4) % 32:
            raise HarnessError('calldata after the selector must be word-aligned')
        words = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
        calls.append({'id': str(index), 'function': function, 'args': words, 'sender': SENDER,
                      'target': target, 'data': '0x' + data.hex(), 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
        if expect is not None:
            expected.append((str(index), expect))

    shapes = blobs(rng)
    for blob in shapes:
        ws = words_for(blob)
        add('rootWords', calldata('rootWords', blob))
        for i, x in enumerate(ws):
            if i % 2 == 0:
                add('lengths', calldata('lengths', blob, (x, ws[(i * 3 + 1) % len(ws)])))
            else:
                add('mixed', calldata('mixed', blob, (x,)))
        add('scaled', calldata('scaled', blob, (len(blob),)))
        add('scaled', calldata('scaled', blob, (MAX // 3 + 1,)), ('revert', PANIC_OVERFLOW))
        add('shifted', calldata('shifted', blob, (len(blob) // 2,)))
        add('shifted', calldata('shifted', blob, (MAX,)))
        add('bounded', calldata('bounded', blob, (0, 0)))
        add('bounded', calldata('bounded', blob, (0, len(blob) + 1)))
    # `calldataload` below 4 (selector bytes), past calldata, near 2^256 where `x + 32` wraps,
    # and at a view offset `blob.offset + k` that wraps to 0..3.
    low_views = [(1 << 256) - LOADS_BASE + j for j in range(5)] + [0, 0x20, MAX]
    xs = [0, 1, 2, 3, 4, 5, 0x24, 0x44, LOADS_BASE, 0x200, 1 << 255, MAX - 0x1f, MAX]
    for blob in (b'', bytes(range(64)), shapes[6]):
        for i, x in enumerate(xs):
            add('loads', calldata('loads', blob, (x, low_views[i % len(low_views)])))
    # The custom error and the checked `+` overflow of `bounded`.
    blob64 = bytes(range(64))
    add('bounded', calldata('bounded', blob64, (0, 65)), ('revert', OUT_OF_RANGE))
    add('bounded', calldata('bounded', b'\x07' * 10, (3, 2)), ('revert', OUT_OF_RANGE))
    add('bounded', calldata('bounded', blob64, (0, 65 + (1 << 200))), ('revert', OUT_OF_RANGE))
    add('bounded', calldata('bounded', blob64, (5, 63)), ('ok', None))
    # Non-canonical head offsets: junk between the head and the tail.
    for function in SIGNATURES:
        extra = (5, 7)[:EXTRA_WORDS[function]]
        add(function, calldata(function, blob64, extra, gap=bytes(range(1, 70))))
    # Malformed roots: the ABI decoder reverts with empty data on every profile.
    for function in ('lengths', 'mixed', 'rootWords'):
        extra = (1, 2)[:EXTRA_WORDS[function]]
        add(function, calldata(function, blob64, extra, offset=1 << 16), ('revert', '0x'))
        add(function, calldata(function, blob64, extra, offset=1 << 64), ('revert', '0x'))
        add(function, calldata(function, blob64[:32], extra, length=200), ('revert', '0x'))
        add(function, calldata(function, blob64, extra, truncate=32), ('revert', '0x'))
    if len(calls) != MINIMUM_TRANSACTIONS:
        raise HarnessError(f'deterministic prefix has {len(calls)} transactions, '
                           f'not MINIMUM_TRANSACTIONS = {MINIMUM_TRANSACTIONS}')
    pool = [0, 1, 2, 3, 4, 0x1f, 0x20, 0x21, 0x40, 0x44, 1 << 64, 1 << 128, 1 << 255, MAX - 0x20,
            MAX, (1 << 256) - LOADS_BASE, (1 << 256) - LOADS_BASE + 2]
    while len(calls) < count:
        size = rng.choice([0, 1, 31, 32, 33, 64, 65, 96, 130, 200])
        blob = bytes(rng.getrandbits(8) for _ in range(size))
        if rng.random() < 0.3:
            blob = encode(['bytes', 'bytes'], [blob[:size // 2], blob[size // 2:]])
        function = rng.choice(list(SIGNATURES))
        pick = lambda: rng.choice(pool + [len(blob), len(blob) + 1, rng.getrandbits(256)])
        extra = tuple(pick() for _ in range(EXTRA_WORDS[function]))
        gap = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 0, 0, 5, 32, 63])))
        add(function, calldata(function, blob, extra, gap=gap))
    return calls, expected


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False, spec=None):
    """`spec` (default: this fixture) names the fixture, its model driver and anchor, the
    contract, the model-only negative-control swap and the transaction generator."""
    spec = spec or {'fixture': FIXTURE, 'driver': DRIVER, 'contract': CONTRACT, 'anchor': ANCHOR,
                    'negative': NEGATIVE_SWAP, 'transactions': transactions_for}
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / spec['fixture']).read_text()
    template = (ROOT / spec['driver']).read_text()
    anchor = spec['anchor']
    if template.count(anchor) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    before, after = spec['negative']
    if source.count(before) != 1:
        raise HarnessError('nonunique negative-control anchor')
    (directory / 'Sequence.sol').write_text(source)
    model_source = source.replace(before, after) if negative_control else source
    (directory / 'ModelSequence.sol').write_text(model_source)
    runs = 'none' if legacy else 'some 200'
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "cancun", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := {runs}, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(anchor, f'from "{directory}" entry "ModelSequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'cancun', 'viaIR': not legacy,
                'optimizer': {'enabled': not legacy, 'runs': 200},
                'metadata': {'bytecodeHash': 'none'}}
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol'][spec['contract']]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = [s.replace('«', '').replace('»', '') for s in roots(template)]
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'cancun', 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    target = address(0)
    calls, expected = spec['transactions'](transactions, seed, target)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code]),
        'model': Denote(directory / 'B', driver, target),
        'compiled': EVM(directory / 'C', [compiled_code]),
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
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    # Not vacuous: solc's bytecode shows each pinned outcome (decoder reverts, the custom
    # error, the checked overflow panic, a successful bounded call).
    rows = {row['id']: row for row in result['observations']['source']}
    for ident, (status, want) in expected:
        row = rows[ident]
        ok = row['status'] == status and (want is None or row['data'].startswith(want))
        if not ok:
            raise HarnessError(f'transaction {ident}: expected {status} {want} from solc, got {row}')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=288)
    parser.add_argument('--seed', type=int, default=3106)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.28')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every view shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='calldata-view-helper-results-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise HarnessError('negative control did not diverge')
        print(f'calldata-view-helper-results negative control diverged as required: {output}')
    elif code:
        raise HarnessError(f'calldata-view-helper-results ({args.solc} {pipeline}) diverged; see {output}')
    else:
        print(f'calldata-view-helper-results ({args.solc} {pipeline}) passed '
              f'({args.transactions} txs, seed={args.seed}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
