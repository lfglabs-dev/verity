"""A non-payable parameterless `fallback()`: raw-payload A/B/C at zero and nonzero value.

The fixtures are whole-contract imports, so route B runs the certified raw-dispatch path
(`planRaw`) and route C the Verity-compiled dispatcher. solc guards a non-payable fallback like
any non-payable entrypoint, on both pipelines: a nonzero `msg.value` reverts with empty data
before the body runs, on empty calldata (no `receive()`), on one to three bytes and on an unknown
selector. A known selector never reaches the fallback.

Every row is asserted on status and exact bytes on each route (agreement alone is not the gate),
and the cross-route comparison adds storage and logs. `NonpayableFallback` reads `msg.data` and
`msg.sig` on short calldata, reverts with a custom error on two bytes, writes two storage words,
emits and returns raw bytes; later `hits()` / `lastSig()` / `held()` reads pin that the rejected
value-carrying calls left no effect and no balance. `NonpayableFallbackInherited` and
`NonpayableFallbackOverride` pin the inherited and the overriding declarations.
"""
import argparse
from pathlib import Path
import sys

from eth_utils import keccak

from .check_fallback_root import SENDER, campaign, word
from .engine import HarnessError


def sel(signature):
    return keccak(text=signature)[:4].hex()


def left(hex_bytes):
    """`calldataload(0)` of a payload shorter than a word: its bytes, zero-padded on the right."""
    return hex_bytes[:64] + '0' * (64 - len(hex_bytes[:64]))


def fell(size, data):
    return '0x' + word(size) + left(data)


TOO_SHORT = '0x' + sel('TooShort(uint256)') + word(2)
NAMED, PAY, HELD = sel('named(uint256)'), sel('pay()'), sel('held()')
HITS, LAST = sel('hits()'), sel('lastSig()')

# (data, status, exact data, value)
EFFECT_ROWS = [
    # Rejected before the body: empty, short and unknown-selector payloads with a value.
    ('0x', 'revert', '0x', 1),
    ('0x80', 'revert', '0x', 7),
    ('0x8081', 'revert', '0x', 7),
    ('0xdeadbeef', 'revert', '0x', 10 ** 18),
    ('0x' + HITS, 'ok', '0x' + word(0), 0),
    ('0x' + HELD, 'ok', '0x' + word(0), 0),
    # The body: `msg.data.length`, the first word, storage, the event; two bytes revert.
    ('0x', 'ok', fell(0, ''), 0),
    ('0x80', 'ok', fell(1, '80'), 0),
    ('0x8081', 'revert', TOO_SHORT, 0),
    ('0x80812f', 'ok', fell(3, '80812f'), 0),
    ('0x' + LAST, 'ok', '0x' + word(0x80812f00), 0),
    ('0xdeadbeef01', 'ok', fell(5, 'deadbeef01'), 0),
    ('0x' + HITS, 'ok', '0x' + word(4), 0),
    ('0x' + LAST, 'ok', '0x' + word(0xdeadbeef), 0),
    # Known selectors own the call: an incomplete head, a value to a nonpayable root, the payable
    # root keeping its value, a value to a nonpayable getter.
    ('0x' + NAMED, 'revert', '0x', 0),
    ('0x' + NAMED + word(7), 'revert', '0x', 3),
    ('0x' + NAMED + word(7), 'ok', '0x' + word(7), 0),
    ('0x' + PAY, 'ok', '0x' + word(5), 5),
    ('0x' + HITS, 'revert', '0x', 2),
    ('0x' + HELD, 'ok', '0x' + word(5), 0),
    ('0x' + HITS, 'ok', '0x' + word(4), 0),
]

INHERITED_ROWS = [
    ('0x', 'ok', '0x' + word(0), 0),
    ('0x80', 'ok', '0x' + word(1), 0),
    ('0x80', 'revert', '0x', 1),
    ('0xaabbccdd', 'revert', '0x', 9),
    ('0xaabbccdd', 'ok', '0x' + word(4), 0),
    ('0x' + NAMED + word(7), 'ok', '0x' + word(7), 0),
]

OVERRIDE_ROWS = [
    ('0x', 'ok', '0x' + word(100), 0),
    ('0x80', 'ok', '0x' + word(101), 0),
    ('0x80', 'revert', '0x', 1),
    ('0x', 'revert', '0x', 1),
    ('0x' + NAMED, 'revert', '0x', 0),
]

SOURCE = Path('Contracts/SolidityImportSmoke')
FIXTURES = [
    ('NonpayableFallback', SOURCE / 'NonpayableFallback.sol',
     SOURCE / 'NonpayableFallbackModel.lean', 'NonpayableFallback',
     ['hits()', 'lastSig()', 'named(uint256)', 'pay()', 'held()'], EFFECT_ROWS),
    ('NonpayableFallbackInherited', SOURCE / 'NonpayableFallbackInherited.sol',
     SOURCE / 'NonpayableFallbackInheritedModel.lean', 'NonpayableFallbackInherited',
     ['named(uint256)'], INHERITED_ROWS),
    ('NonpayableFallbackOverride', SOURCE / 'NonpayableFallbackInherited.sol',
     SOURCE / 'NonpayableFallbackOverrideModel.lean', 'NonpayableFallbackOverride',
     ['named(uint256)'], OVERRIDE_ROWS),
]


def transactions_for(caller, rows):
    return [{'id': str(index), 'raw': True, 'data': data, 'sender': SENDER, 'target': caller,
             'value': hex(value), 'timestamp': 1000000100 + index, 'blockNumber': 2 + index}
            for index, (data, _, _, value) in enumerate(rows)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    parser.add_argument('--fixture', action='append', choices=[f[0] for f in FIXTURES])
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else Path('.lake/solidity-differential'))
    pipelines = args.pipeline or ['via-ir', 'legacy']
    if not all(any(row[3] for row in rows) and any(not row[3] for row in rows)
               for *_, rows in FIXTURES):
        raise SystemExit('every fixture must send both zero and nonzero values')
    failures = 0
    transactions, divergences = [], []
    for fixture, source, driver, contract, signatures, rows in FIXTURES:
        if args.fixture and fixture not in args.fixture:
            continue
        for pipeline in pipelines:
            directory = output / 'nonpayable-fallback' / f'{fixture}-{pipeline}'
            try:
                code, report = campaign(directory, fixture, source, driver, contract, signatures,
                                        rows, pipeline, calls_for=transactions_for)
            except HarnessError as error:
                print(f'FAIL {fixture} {pipeline}: {error}', file=sys.stderr)
                failures += 1
                continue
            transactions += report['transactions']
            divergences += report['divergences']
            if code:
                print(f'FAIL {fixture} {pipeline}: divergences', file=sys.stderr)
                failures += 1
            else:
                print(f'pass nonpayable-fallback {fixture} {pipeline} ({len(rows)} rows)')
    # The mutation harness reads one combined report.
    import json
    output.mkdir(parents=True, exist_ok=True)
    (output / 'campaign.json').write_text(json.dumps(
        {'transactions': transactions, 'divergences': divergences}, indent=2) + '\n')
    if failures:
        print(f'nonpayable fallback campaign failed ({failures})', file=sys.stderr)
        return 1
    print('nonpayable fallback campaign passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
