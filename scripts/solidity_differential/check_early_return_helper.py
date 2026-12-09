"""Early `return` before a trailing `revert` in one block, through source EVM, Denote and the
compiled model.

`EarlyReturnHelperFixture.run` calls `pick`, whose body is `if (a == 0) return 7; revert Late(a);`,
and then writes storage and returns. A block whose definite-revert analysis asks "does any
statement here revert?" instead of walking the block in order classifies that call as always
reverting and rejects the caller's next statement; the campaign imports it and replays both the
returning and the reverting argument on all three routes, asserting status, exact return bytes
and the stored slot.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/EarlyReturnHelper.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/EarlyReturnHelperModel.lean')
CONTRACT = 'EarlyReturnHelperFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "EarlyReturnHelper.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
# (function, ABI types, values, status, expected return value, expected slot 0)
PLAN = [
    ('run(uint256)', ['uint256'], [0], 'ok', 7, 7),
    ('last()', [], [], 'ok', 7, 7),
    ('run(uint256)', ['uint256'], [5], 'revert', None, 7),
    ('tail(uint256)', ['uint256'], [0], 'ok', 1, 7),
    ('tail(uint256)', ['uint256'], [9], 'revert', None, 7),
    ('run(uint256)', ['uint256'], [0], 'ok', 7, 7),
    # A low-level call declaration inside a scalar helper: the target has no code, so the call
    # succeeds with empty return data, the helper returns 0 and the caller stores it.
    ('poke(address,uint256)', ['address', 'uint256'], ['0x' + '00' * 19 + '77', 3], 'ok', 0, 0),
    # A void helper called as a statement: it returns on one path and reverts on the other.
    ('pass(uint256)', ['uint256'], [0], 'ok', 9, 9),
    ('pass(uint256)', ['uint256'], [4], 'revert', None, 9),
]


def address(nonce):
    import rlp
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def selectors(identifiers):
    """Resolve every root signature, failing on a missing or ambiguous method identifier."""
    resolved = []
    for signature in ('run(uint256)', 'tail(uint256)', 'poke(address,uint256)',
                      'pass(uint256)', 'last()'):
        matches = [value for key, value in identifiers.items() if key == signature]
        if len(matches) != 1:
            raise HarnessError(
                f'fixture signature {signature} resolves to {len(matches)} ABI methods')
        resolved.append(int(matches[0], 16))
    return resolved


def transactions_for(caller):
    calls = []
    for index, (function, types, values, _, _, _) in enumerate(PLAN):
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
    def number(value):
        return int(value, 16) if isinstance(value, str) else int(value)

    for route, rows in observations.items():
        for row, call, (function, _, values, status, returned, stored) in zip(rows, calls, PLAN):
            if row['status'] != status:
                raise HarnessError(f'{route}: {function}{values} status {row["status"]}, '
                                   f'expected {status}')
            if status == 'ok':
                data = row['data']
                if len(data) != 2 + 64:
                    raise HarnessError(f'{route}: {function} returned {len(data) // 2 - 1} bytes')
                if int(data, 16) != returned:
                    raise HarnessError(f'{route}: {function} returned {int(data, 16)}, '
                                       f'expected {returned}')
            _, storage = validate_observation(row)
            slots = {}
            for (owner, slot), value in storage.items():
                slots[(number(owner), number(slot))] = number(value)
            caller = number(calls[0]['target'])
            got = slots.get((caller, 0), 0)
            if got != stored:
                raise HarnessError(
                    f'{route}: {function} left slot 0 = {got}, expected {stored}')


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
                'model': Denote(directory / 'B', driver, caller, [],
                                byte_call_environment={'program': 'recording-call-responder-v1',
                                                       'accounts': [],
                                                       # `poke` calls an account without code.
                                                       'emptyAccounts': [str(int('0x' + '00' * 19 + '77', 16))],
                                                       'gas': '1000000'}),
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
              Path(tempfile.mkdtemp(prefix='early-return-helper-', dir='.lake')).resolve())
    if args.output is not None and output.exists():
        parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=True)
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    results = {}
    for pipeline in args.pipeline or ('via-ir', 'legacy'):
        code, _ = campaign(output / pipeline, source, template, pipeline)
        if code:
            raise SystemExit(f'early-return helper divergence ({pipeline}): {output / pipeline}')
        results[pipeline] = ('A/B/C agree; 7 on the returning path, Late(5)/Late(9) reverts, '
                             'a low-level call declaration inside a scalar helper')
    write_json(output / 'summary.json', {'passed': True, 'pipelines': results,
        'scope': 'a helper that returns on one path and reverts on another, called from a root '
                 'that continues afterwards'})
    print(f'early-return helper: {results}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
