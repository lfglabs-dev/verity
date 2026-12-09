"""Byte-exact terminal `return(offset, size)`: the frame ends with exactly the sliced bytes.

Each root is asserted on status **and exact hex** on every route (source EVM, imported Denote,
compiled model EVM) — agreement alone is not the gate. Cases: an unaligned three-byte slice with
leading and trailing boundary zeros, the ordinary 32-byte word return, a zero-length return inside
the written word, a slice crossing two initialized words, and an ordinary custom-error revert.
"""
import argparse
import hashlib
from pathlib import Path
import tempfile
import sys

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/ByteExactReturn.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ByteExactReturnModel.lean')
CONTRACT = 'ByteExactReturn'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ByteExactReturn.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
ROOTS = [
    ('slice', 'slice()'),
    ('whole', 'whole()'),
    ('empty', 'empty()'),
    ('across', 'across()'),
    ('fail', 'fail()'),
]
WORD = 'ff00a500fe' + '00' * 27
# (function, expected status, expected exact data)
PLAN = [
    ('slice()', 'ok', '0x00a500'),
    ('whole()', 'ok', '0x' + WORD),
    ('empty()', 'ok', '0x'),
    ('across()', 'ok', '0x11112222'),
    # `Nope(uint256)` — the custom-error selector and its one argument word.
    ('fail()', 'revert', '0x' + keccak(text='Nope(uint256)')[:4].hex() + format(7, '064x')),
]


def selectors(identifiers):
    resolved = []
    for name, signature in ROOTS:
        matches = [value for key, value in identifiers.items() if key == signature]
        if len(matches) != 1:
            raise HarnessError(
                f'fixture signature {signature} ({name}) resolves to {len(matches)} ABI methods')
        resolved.append(int(matches[0], 16))
    return resolved


def transactions_for(caller):
    calls = []
    for index, (function, _, _) in enumerate(PLAN):
        selector = keccak(text=function)[:4].hex()
        calls.append({'id': str(index), 'function': function[:function.index('(')],
                      'args': [], 'sender': SENDER, 'target': caller,
                      'data': '0x' + selector, 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
    return calls


def check_observations(observations, calls):
    for route, rows in observations.items():
        for row, _call, (function, status, data) in zip(rows, calls, PLAN):
            if row['status'] != status:
                raise HarnessError(
                    f'{route}: {function} status {row["status"]!r}, expected {status!r}')
            got = row['data'].lower()
            if got != data.lower():
                raise HarnessError(f'{route}: {function} returned {got}, expected {data}')
            validate_observation(row)


def campaign(directory, source, template, pipeline, solc=SOLC):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'Sequence.sol').write_text(source)
    if pipeline == 'legacy':
        template = template.replace('viaIR := true', 'viaIR := false')
        if 'viaIR := false' not in template:
            raise HarnessError('legacy pipeline needs a viaIR switch in the model driver')
    if template.count(ANCHOR) != 1:
        raise HarnessError('nonunique imported source anchor')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"'))
    settings = {**SETTINGS, 'viaIR': pipeline == 'via-ir'}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    write_json(directory / 'selectors.json', selectors(caller_contract['evm']['methodIdentifiers']))
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = '0x' + keccak(rlp_encode_sender())[-20:].hex()
    calls = transactions_for(caller)
    adapters = {'source': EVM(directory / 'A', [caller_a], []),
                'model': Denote(directory / 'B', driver, caller, []),
                'compiled': EVM(directory / 'C', [caller_c], [])}
    result = replay_three_routes(calls, adapters)
    report = {'pipeline': pipeline, 'transactions': calls,
              'observations': result['observations'], 'divergences': result['divergences'],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if result['divergences']:
        return 1, report
    check_observations(result['observations'], calls)
    return 0, report


def rlp_encode_sender():
    import rlp
    return rlp.encode([bytes.fromhex(SENDER[2:]), 0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='byte-exact-return-', dir='.lake')).resolve())
    if args.output is not None and output.exists():
        parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=True)
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    results = {}
    for pipeline in args.pipeline or ('via-ir', 'legacy'):
        code, _ = campaign(output / pipeline, source, template, pipeline)
        if code:
            raise SystemExit(f'byte-exact return divergence ({pipeline}): {output / pipeline}')
        results[pipeline] = ('A/B/C agree; 0x00a500, the 32-byte word, 0x, 0x11112222 and the '
                             'Nope(7) revert asserted per route')
    write_json(output / 'summary.json', {'passed': True, 'pipelines': results,
        'scope': 'terminal return(offset, size) of a raw memory slice: unaligned three bytes, '
                 'zero length, a two-word slice, the word regression and a revert control'})
    print(f'byte-exact return: {results}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
