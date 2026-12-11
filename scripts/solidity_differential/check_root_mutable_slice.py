"""Root mutable flat `memory` struct slice: the helper writes a root parameter, the root reads it.

The importer names a struct parameter by its struct type (`function rootWrite(P)`), while solc's
canonical signature is `rootWrite((uint256,uint256))`. `ROOTS` maps the driver's order to those
signatures and every selector is resolved from `evm.methodIdentifiers`, so a missing or ambiguous
name fails instead of silently sending the wrong calldata. The same selector and ABI words go to
source EVM, Denote and the compiled-model EVM, and each route is asserted on status, exact return
bytes and slot 0 — agreement alone is not the gate.
"""
import argparse
import hashlib
from pathlib import Path
import shutil
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/RootMutableSlice.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/RootMutableSliceModel.lean')
CONTRACT = 'RootMutableSlice'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "RootMutableSlice.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
# Driver order -> solc's canonical signature. `P` is `(uint256,uint256)`.
ROOTS = [
    ('rootWrite', 'rootWrite((uint256,uint256))'),
    ('rootRead', 'rootRead((uint256,uint256))'),
    ('rootWriteB', 'rootWriteB((uint256,uint256))'),
    ('read', 'read()'),
]
# (function, ABI types, values, expected) — `returns`/`total` asserted on every route.
PLAN = [
    ('rootWrite((uint256,uint256))', ['(uint256,uint256)'], [(19, 4)],
     {'returns': 12, 'total': 12}),
    ('read()', [], [], {'returns': 12, 'total': 12}),
    ('rootRead((uint256,uint256))', ['(uint256,uint256)'], [(19, 4)], {'returns': 23}),
    # The mutable path reads the member it did not overwrite: 5 + 7 + 4 = 16, 5 + 7 + 9 = 21.
    ('rootWriteB((uint256,uint256))', ['(uint256,uint256)'], [(19, 4)],
     {'returns': 16, 'total': 16}),
    ('rootWriteB((uint256,uint256))', ['(uint256,uint256)'], [(19, 9)],
     {'returns': 21, 'total': 21}),
    ('read()', [], [], {'returns': 21, 'total': 21}),
]


def address(nonce):
    import rlp
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def selectors(identifiers):
    """Resolve every root signature, failing on a missing or ambiguous method identifier."""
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
    for index, (function, types, values, _) in enumerate(PLAN):
        selector = keccak(text=function)[:4].hex()
        encoded = encode(types, values) if types else b''
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': function[:function.index('(')],
                      'args': words, 'sender': SENDER, 'target': caller,
                      'data': '0x' + selector + encoded.hex(), 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
    return calls


def check_observations(observations, calls):
    """Assert status, exact return bytes and slot 0 on every route."""
    for route, rows in observations.items():
        for row, call, (function, _, _, expected) in zip(rows, calls, PLAN):
            if row['status'] != 'ok':
                raise HarnessError(f'{route}: {function} expected success')
            data = row['data']
            if len(data) != 2 + 64:
                raise HarnessError(f'{route}: {function} returned {len(data) // 2 - 1} bytes')
            if int(data, 16) != expected['returns']:
                raise HarnessError(
                    f'{route}: {function} returned {int(data, 16)}, expected {expected["returns"]}')
            _, storage = validate_observation(row)
            def number(value):
                return int(value, 16) if isinstance(value, str) else int(value)
            slots = {}
            for (owner, slot), value in storage.items():
                slots[(number(owner), number(slot))] = number(value)
            if 'total' in expected:
                caller = number(calls[0]['target'])
                got = slots.get((caller, 0), 0)
                if got != expected['total']:
                    raise HarnessError(
                        f'{route}: {function} left total={got}, expected {expected["total"]}')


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
    caller = address(0)
    calls = transactions_for(caller)
    adapters = {'source': EVM(directory / 'A', [caller_a], []),
                'model': Denote(directory / 'B', driver, caller, []),
                'compiled': EVM(directory / 'C', [caller_c], [])}
    result = replay_three_routes(calls, adapters)
    report = {'pipeline': pipeline, 'transactions': calls,
              'observations': result['observations'], 'divergences': result['divergences'],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        write_json(directory / 'campaign.json', report)
        return 1, report
    check_observations(result['observations'], calls)
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='root-mutable-slice-', dir='.lake')).resolve())
    if args.output is not None and output.exists():
        parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=True)
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    results = {}
    for pipeline in args.pipeline or ('via-ir', 'legacy'):
        code, _ = campaign(output / pipeline, source, template, pipeline)
        if code:
            raise SystemExit(f'root mutable slice divergence ({pipeline}): {output / pipeline}')
        results[pipeline] = 'A/B/C agree; 12, 23, 16, 21 with slot 0 asserted'
    write_json(output / 'summary.json', {'passed': True, 'pipelines': results,
        'scope': 'root flat memory struct parameter written by a helper, read by the root; '
                 'untouched member on the mutable path; read-only control'})
    print(f'root mutable slice: {results}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
