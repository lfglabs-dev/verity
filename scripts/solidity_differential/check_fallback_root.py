"""Raw three-route dispatch: the payload's own bytes select the entrypoint.

Every row is asserted on status **and exact hex** on all three routes (source EVM, imported Lean,
compiled model EVM), via-IR and legacy — agreement alone is not the gate. Rows are the A3c2b
reference cases: the payload length/first-four-bytes fallback, an ordinary selector with an
incomplete head (revert `0x`, never a fallback), an ordinary selector with a complete word and with a
trailing byte, and a fallback reading `calldataload(1)`.
"""
import argparse
import hashlib
from pathlib import Path
import sys

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, validate_observation

SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}


def word(value):
    return format(value, '064x')


def word_prefix(value, width):
    """`value`'s `width` leading bytes, left-aligned in a 32-byte word."""
    return (format(value, '0%dx' % (2 * width)) + '00' * (32 - width))


NAMED = keccak(text='named(uint256)')[:4].hex()
EDGE = keccak(text='edge1169()')[:4].hex()


def fallback_row(length, first_four):
    # `shr(224, calldataload(0))` right-aligns the four bytes in their word.
    return word(length) + word(first_four)


# (fixture, source, driver, contract, ordered signatures, rows of (data, status, exact data))
FIXTURES = [
    ('FallbackRoot', Path('Contracts/SolidityImportSmoke/FallbackRoot.sol'),
     Path('Contracts/SolidityImportSmoke/FallbackRootModel.lean'), 'FallbackRoot',
     ['named(uint256)'],
     [
         ('0x', 'ok', '0x' + fallback_row(0, 0)),
         ('0x80', 'ok', '0x' + fallback_row(1, 0x80000000)),
         ('0x8081', 'ok', '0x' + fallback_row(2, 0x80810000)),
         ('0x80812f', 'ok', '0x' + fallback_row(3, 0x80812f00)),
         ('0xaabbccdd', 'ok', '0x' + fallback_row(4, 0xaabbccdd)),
         ('0xaabbccddab', 'ok', '0x' + fallback_row(5, 0xaabbccdd)),
         # An ordinary selector owns the call on both success and decode failure.
         ('0x' + NAMED, 'revert', '0x'),
         ('0x' + NAMED + '00' * 31, 'revert', '0x'),
         ('0x' + NAMED + word(7), 'ok', '0x' + word(7)),
         ('0x' + NAMED + word(7) + 'ab', 'ok', '0x' + word(7)),
     ]),
    ('InheritedFallback', Path('Contracts/SolidityImportSmoke/InheritedFallback.sol'),
     Path('Contracts/SolidityImportSmoke/InheritedFallbackModel.lean'), 'InheritedFallback',
     ['named(uint256)'],
     [
         # The fallback is inherited from the base contract and still owns short payloads.
         ('0x80', 'ok', '0x' + word(1)),
         ('0x80812f', 'ok', '0x' + word(3)),
         ('0x' + NAMED + word(7), 'ok', '0x' + word(7)),
     ]),
    ('FallbackOnly', Path('Contracts/SolidityImportSmoke/FallbackOnly.sol'),
     Path('Contracts/SolidityImportSmoke/FallbackOnlyModel.lean'), 'FallbackOnly',
     [],
     [
         # Genuine fallback-only: no ordinary entrypoint at all, so every payload is the fallback's.
         ('0x', 'ok', '0x' + word(0)),
         ('0x80', 'ok', '0x' + word(1)),
         ('0xaabbccdd', 'ok', '0x' + word(4)),
     ]),
    ('NoFallback', Path('Contracts/SolidityImportSmoke/NoFallback.sol'),
     Path('Contracts/SolidityImportSmoke/NoFallbackModel.lean'), 'NoFallback',
     ['named(uint256)'],
     [
         # No fallback: short and unknown payloads are rejected with exactly `0x`.
         ('0x', 'revert', '0x'),
         ('0x80', 'revert', '0x'),
         ('0xdeadbeef', 'revert', '0x'),
         ('0x' + NAMED + word(7), 'ok', '0x' + word(7)),
     ]),
    ('RawDispatch', Path('Contracts/SolidityImportSmoke/RawDispatch.sol'),
     Path('Contracts/SolidityImportSmoke/RawDispatchModel.lean'), 'RawDispatch',
     ['named(uint256)', 'edge1169()'],
     [
         # The fallback reads `calldataload(1)`: one byte into the payload.
         ('0xaabbccddab', 'ok', '0x' + word_prefix(0xbbccddab, 4)),
         ('0xaabbccddcd', 'ok', '0x' + word_prefix(0xbbccddcd, 4)),
         # Three bytes cannot name a selector: the fallback sees `4a06` at offset one.
         ('0x614a06', 'ok', '0x' + word_prefix(0x4a06, 2)),
         # The full selector is `edge1169()`.
         ('0x' + EDGE, 'ok', '0x' + word(9)),
     ]),
]


def selectors(identifiers, signatures):
    resolved = []
    for signature in signatures:
        matches = [value for key, value in identifiers.items() if key == signature]
        if len(matches) != 1:
            raise HarnessError(f'fixture signature {signature} resolves to {len(matches)} ABI methods')
        resolved.append(int(matches[0], 16))
    return resolved


def transactions_for(caller, rows):
    return [{'id': str(index), 'raw': True, 'data': data, 'sender': SENDER, 'target': caller,
             'value': '0x0', 'timestamp': 1000000100 + index, 'blockNumber': 2 + index}
            for index, (data, _, _) in enumerate(rows)]


MIXED_ROWS = [
    # A nonempty raw payload, then a word-shaped call, then the empty raw payload: raw and legacy
    # modes share one sequence and each frame is isolated from the previous one.
    ('0x80812f', 'ok', '0x' + fallback_row(3, 0x80812f00), True),
    ('0x' + NAMED + word(7), 'ok', '0x' + word(7), False),
    ('0x', 'ok', '0x' + fallback_row(0, 0), True),
]


def mixed_transactions(caller):
    calls = []
    for index, (data, _, _, raw) in enumerate(MIXED_ROWS):
        call = {'id': str(index), 'sender': SENDER, 'target': caller, 'value': '0x0',
                'timestamp': 1000000100 + index, 'blockNumber': 2 + index}
        if raw:
            call['raw'] = True
            call['data'] = data
        else:
            call['function'] = 'named'
            call['args'] = [7]
            call['data'] = data
        calls.append(call)
    return calls


def check_observations(observations, rows):
    for route, observed in observations.items():
        for row, expected_row in zip(observed, rows):
            data, status, expected = expected_row[0], expected_row[1], expected_row[2]
            if row['status'] != status:
                raise HarnessError(f'{route}: {data} status {row["status"]!r}, expected {status!r}')
            if row['data'].lower() != expected.lower():
                raise HarnessError(f'{route}: {data} returned {row["data"]}, expected {expected}')
            validate_observation(row)


def campaign(directory, fixture, source_path, driver_path, contract, signatures, rows, pipeline,
             solc=SOLC, calls_for=None):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    source = source_path.read_text()
    (directory / 'Sequence.sol').write_text(source)
    template = driver_path.read_text()
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{source_path.name}"'
    if template.count(anchor) != 1:
        raise HarnessError('nonunique imported source anchor')
    if pipeline == 'legacy':
        template = template.replace('viaIR := true', 'viaIR := false')
        if 'viaIR := false' not in template:
            raise HarnessError('legacy pipeline needs a viaIR switch in the model driver')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(anchor, f'from "{directory}" entry "Sequence.sol"'))
    settings = {**SETTINGS, 'viaIR': pipeline == 'via-ir'}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][contract]
    write_json(directory / 'selectors.json', selectors(caller_contract['evm']['methodIdentifiers'],
                                                       signatures))
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    import rlp
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), 0]))[-20:].hex()
    calls = (calls_for or transactions_for)(caller, rows)
    adapters = {'source': EVM(directory / 'A', [caller_a], []),
                'model': Denote(directory / 'B', driver, caller, []),
                'compiled': EVM(directory / 'C', [caller_c], [])}
    result = replay_three_routes(calls, adapters)
    report = {'pipeline': pipeline, 'fixture': fixture, 'transactions': calls,
              'observations': result['observations'], 'divergences': result['divergences'],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if result['divergences']:
        return 1, report
    check_observations(result['observations'], rows)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    parser.add_argument('--fixture', action='append',
                        choices=[fixture[0] for fixture in FIXTURES] + ['Mixed'])
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else Path('.lake/solidity-differential'))
    pipelines = args.pipeline or ['via-ir', 'legacy']
    selected = [f for f in FIXTURES if not args.fixture or f[0] in args.fixture]
    failures = 0
    for fixture, source_path, driver_path, contract, signatures, rows in selected:
        for pipeline in pipelines:
            directory = output / 'fallback-root' / f'{fixture}-{pipeline}'
            try:
                code, _ = campaign(directory, fixture, source_path, driver_path, contract,
                                   signatures, rows, pipeline)
            except HarnessError as error:
                print(f'FAIL {fixture} {pipeline}: {error}', file=sys.stderr)
                failures += 1
                continue
            if code:
                print(f'FAIL {fixture} {pipeline}: divergences', file=sys.stderr)
                failures += 1
            else:
                print(f'pass fallback-root {fixture} {pipeline} ({len(rows)} rows)')
    run_mixed = not args.fixture or 'Mixed' in args.fixture
    for pipeline in (pipelines if run_mixed else []):
        directory = output / 'fallback-root' / f'Mixed-{pipeline}'
        fixture, source_path, driver_path, contract, signatures, _rows = FIXTURES[0]
        try:
            code, _ = campaign(directory, 'Mixed', source_path, driver_path, contract, signatures,
                               MIXED_ROWS, pipeline, calls_for=lambda caller, _rows:
                               mixed_transactions(caller))
        except HarnessError as error:
            print(f'FAIL Mixed {pipeline}: {error}', file=sys.stderr)
            failures += 1
            continue
        if code:
            print(f'FAIL Mixed {pipeline}: divergences', file=sys.stderr)
            failures += 1
        else:
            print(f'pass fallback-root Mixed {pipeline} ({len(MIXED_ROWS)} rows)')
    if failures:
        print(f'fallback root campaign failed ({failures})', file=sys.stderr)
        return 1
    print('fallback root campaign passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
