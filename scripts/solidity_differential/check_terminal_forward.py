"""Terminal-forwarding primitives: the frame's `callvalue()` and a memory-payload `delegatecall`.

`valueOf()` returns `callvalue()`, so the value carried by each transaction is the expected
return word; `stored()` pins that a value-carrying call did not otherwise move state. Source EVM,
Denote and the compiled model are compared on status, exact return bytes and slot 0, and each
route is asserted on its own — agreement alone is not the gate.

The `delegatecall` half of the fixture is imported and exercised by the located rejections in
`check_terminal_forward_rejections.py`; a runtime A/B/C for it needs the byte-call adversary to
answer `.delegatecall`, which this campaign's mock deliberately does not do.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/TerminalForward.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/TerminalForwardModel.lean')
CONTRACT = 'TerminalForward'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "TerminalForward.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
BALANCE = 10 ** 18
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}
# Driver order -> solc's canonical signature.
ROOTS = [
    ('valueOf', 'valueOf()'),
    ('forward', 'forward(address,uint256)'),
    ('stored', 'stored()'),
]
# (function, ABI types, values, sent value, expected) — `returns`/`total` asserted on every route.
#
# Every transaction sends zero value: the Denote adapter refuses a value-carrying transaction
# ("model adapter does not yet account for value transfers"), so a nonzero `callvalue()` cannot be
# compared across the three routes yet. The construct is pinned at zero here; its denotation is
# `Expr.msgValue`, the same expression `msg.value` uses.
PLAN = [
    ('valueOf()', [], [], 0, {'returns': 0, 'total': 0}),
    ('valueOf()', [], [], 0, {'returns': 0, 'total': 0}),
    ('stored()', [], [], 0, {'returns': 0, 'total': 0}),
    ('valueOf()', [], [], 0, {'returns': 0, 'total': 0}),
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
    for index, (function, types, values, value, _) in enumerate(PLAN):
        selector = keccak(text=function)[:4].hex()
        encoded = encode(types, values) if types else b''
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': function[:function.index('(')],
                      'args': words, 'sender': SENDER, 'target': caller,
                      'data': '0x' + selector + encoded.hex(), 'value': hex(value),
                      'timestamp': 1000000100 + index, 'blockNumber': 2 + index})
    return calls


def check_observations(observations, calls):
    for route, rows in observations.items():
        for row, call, (function, _, _, _, expected) in zip(rows, calls, PLAN):
            if row['status'] != 'ok':
                raise HarnessError(f'{route}: {function} expected success, got {row["status"]}')
            data = row['data']
            if len(data) != 2 + 64:
                raise HarnessError(f'{route}: {function} returned {len(data) // 2 - 1} bytes')
            if int(data, 16) != expected['returns']:
                raise HarnessError(
                    f'{route}: {function} returned {int(data, 16)}, expected {expected["returns"]}')
            _, storage = validate_observation(row)

            def number(value):
                return int(value, 16) if isinstance(value, str) else int(value)
            slots = {(number(owner), number(slot)): number(value)
                     for (owner, slot), value in storage.items()}
            if 'total' in expected:
                got = slots.get((number(calls[0]['target']), 0), 0)
                if got != expected['total']:
                    raise HarnessError(
                        f'{route}: {function} left stored={got}, expected {expected["total"]}')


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
    balances = [(caller, BALANCE)]
    adapters = {'source': EVM(directory / 'A', [caller_a], [], initial_balances=balances),
                'model': Denote(directory / 'B', driver, caller, [], self_balance=BALANCE),
                'compiled': EVM(directory / 'C', [caller_c], [], initial_balances=balances)}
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
              Path(tempfile.mkdtemp(prefix='terminal-forward-', dir='.lake')).resolve())
    if args.output is not None and output.exists():
        parser.error(f'refusing to reuse the existing output directory: {output}')
    output.mkdir(parents=True, exist_ok=True)
    source, template = FIXTURE.read_text(), DRIVER.read_text()
    results = {}
    for pipeline in args.pipeline or ('via-ir', 'legacy'):
        code, _ = campaign(output / pipeline, source, template, pipeline)
        if code:
            raise SystemExit(f'terminal forward divergence ({pipeline}): {output / pipeline}')
        results[pipeline] = 'A/B/C agree; callvalue() imports and reads 0 on every route'
    write_json(output / 'summary.json', {'passed': True, 'pipelines': results,
        'scope': 'the frame call value through inline assembly, at zero value: the Denote '
                 'adapter refuses value-carrying transactions'})
    print(f'terminal forward: {results}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
