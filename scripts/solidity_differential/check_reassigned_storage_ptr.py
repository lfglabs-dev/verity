"""Reassigned storage pointer locals and elided flat memory struct tuple components.

The same selector and ABI words go to source EVM, Denote and the compiled-model EVM,
each on solc 0.8.34 via-IR and legacy, and each route is asserted on status, exact return
bytes and the `stamp` storage slot — agreement alone is not the gate.
"""
import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/ReassignedStoragePtrSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ReassignedStoragePtrSequenceModel.lean')
CONTRACT = 'SequenceFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ReassignedStoragePtrSequence.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
# Driver order -> solc's canonical signature.
ROOTS = [
    ('change', 'change(uint256)'),
    ('variants', 'variants(uint256)'),
    ('subAlias', 'subAlias(uint256)'),
    ('peek', 'peek(uint256)'),
    ('peekVault', 'peekVault(uint256)'),
]
# (function, argument, expected return, expected `stamp` slot) — `stamp` is slot 2.
PLAN = [
    ('change(uint256)', 0, 1, 1),
    ('change(uint256)', 712, 6, 6),
    ('change(uint256)', 1009, 56, 56),
    ('change(uint256)', 570, 11, 11),
    ('change(uint256)', 715, 23, 23),
    ('peekVault(uint256)', 1, 56, 23),
    ('peekVault(uint256)', 2, 133, 23),
    ('change(uint256)', 460, 35, 35),
    ('change(uint256)', 612, 40, 40),
    ('change(uint256)', 717, 15, 15),
    ('peek(uint256)', 0, 46, 15),
    ('peek(uint256)', 1, 80, 15),
    ('peek(uint256)', 2, 65, 15),
    ('peek(uint256)', 3, 70, 15),
    ('change(uint256)', 1262, 97, 97),
    ('peek(uint256)', 1, 90, 97),
    ('peek(uint256)', 3, 70, 97),
    ('change(uint256)', 1495, 132, 132),
    ('peek(uint256)', 2, 125, 132),
    ('change(uint256)', 1719, 144, 144),
    ('peek(uint256)', 1, 140, 144),
    ('peek(uint256)', 2, 135, 144),
    # variants(712): c=0, a=1, b=2, v=5 — pointer copy on one-key mapping.
    ('variants(uint256)', 712, 65, 65),
    # variants(969): c=1, a=1, b=2, v=7 — pointer copy on two-key mapping.
    ('variants(uint256)', 969, 87, 87),
    # variants(1226): c=2, a=1, b=2, v=9 — pointer copy on raw-slot Vault path.
    ('variants(uint256)', 1226, 109, 109),
    # variants(1483): c=3, a=1, b=2, v=11 — reassigned mapping storage pointer local.
    ('variants(uint256)', 1483, 21, 21),
    # variants(1740): c=4, a=1, b=2, v=13 — raw-slot reassignment across roots.
    ('variants(uint256)', 1740, 23, 23),
    # variants(1997): c=5, a=1, b=2, v=15 — elided flat struct in tuple literal decl.
    ('variants(uint256)', 1997, 21, 21),
    # variants(2254): c=6, a=1, b=2, v=17 — elided flat struct in tuple literal assign.
    ('variants(uint256)', 2254, 28, 28),
    # variants(2439): c=7, a=0, b=0, v=19 — mixed conditional literal branch (calls=4).
    ('variants(uint256)', 2439, 26, 26),
    # variants(2511): c=7, a=1, b=2, v=19 — mixed conditional helper branch (calls=5).
    ('variants(uint256)', 2511, 9, 9),
    # subAlias(89): a=1, b=2, v=5 — copied sub-struct at wordOffset 1 stays on a.sub.
    ('subAlias(uint256)', 89, 51, 51),
    # subAlias(153): a=1, b=2, v=9 — later copy/alias still writes a.sub.z only.
    ('subAlias(uint256)', 153, 91, 91),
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
    for index, (function, arg, _, _) in enumerate(PLAN):
        selector = keccak(text=function)[:4].hex()
        encoded = encode(['uint256'], [arg])
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': function[:function.index('(')],
                      'args': words, 'sender': SENDER, 'target': caller,
                      'data': '0x' + selector + encoded.hex(), 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
    return calls


def check_observations(observations, calls):
    """Assert status, exact return bytes and the `stamp` slot on every route."""
    for route, rows in observations.items():
        for row, call, (function, arg, expected, stamp) in zip(rows, calls, PLAN):
            if row['status'] != 'ok':
                raise HarnessError(f'{route}: {function}({arg}) expected success')
            data = row['data']
            if len(data) != 2 + 64:
                raise HarnessError(f'{route}: {function}({arg}) returned {len(data) // 2 - 1} bytes')
            if int(data, 16) != expected:
                raise HarnessError(
                    f'{route}: {function}({arg}) returned {int(data, 16)}, expected {expected}')
            _, storage = validate_observation(row)
            def number(value):
                return int(value, 16) if isinstance(value, str) else int(value)
            slots = {}
            for (owner, slot), value in storage.items():
                slots[(number(owner), number(slot))] = number(value)
            caller = number(calls[0]['target'])
            got = slots.get((caller, 2), 0)
            if got != stamp:
                raise HarnessError(
                    f'{route}: {function}({arg}) left stamp={got}, expected {stamp}')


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
    write_json(directory / 'campaign.json', report)
    if result['divergences']:
        return 1, report
    check_observations(result['observations'], calls)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--pipeline', action='append', choices=('via-ir', 'legacy'))
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='reassigned-storage-ptr-', dir='.lake')).resolve())
    if args.output is not None and output.exists():
        parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=True)
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    results = {}
    for pipeline in args.pipeline or ('via-ir', 'legacy'):
        code, _ = campaign(output / pipeline, source, template, pipeline)
        if code:
            raise SystemExit(f'reassigned storage pointer divergence ({pipeline}): {output / pipeline}')
        results[pipeline] = (
            f'A/B/C agree; {len(PLAN)} calls exact on return, status and stamp slot')
    write_json(output / 'summary.json', {'passed': True, 'pipelines': results,
        'scope': 'reassigned storage pointer locals (library helpers, if, loop, key mutation, '
                 'alias) and elided flat memory struct tuple declaration/assignment components'})
    print(f'reassigned storage pointer: {results}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
