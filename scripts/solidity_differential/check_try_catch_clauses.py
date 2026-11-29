"""External `try` with typed catch clauses through source EVM, Denote and compiled model.

The fixture (`TryCatchClauseSequence.sol`) issues `try` calls whose clauses are
`catch Error(string memory)`, `catch Panic(uint256)` and a fallback (`catch { }` or
`catch (bytes memory)`), or no fallback (the failure is re-raised). Each responder
(`SelectorCallResponder.sol` on the EVM side, `selector-call-responder-v1` in Denote)
answers both called selectors with one raw payload of at most 128 bytes, as a revert or a
success: well-formed `Error(string)` payloads (aligned, unaligned and zero offsets, trailing
bytes), malformed ones (fewer than 0x44 bytes, exactly 4 bytes, an out-of-bounds or
2^64 offset, a 2^64 or out-of-bounds length), `Panic(uint256)` payloads (exactly 36 bytes,
trailing bytes, 35 bytes), other selectors, empty and short data. One account has no code and
the sender is an EOA. Every responder records each non-view call in its storage, so the
callee's rolled-back effects are observable, and the fixture writes storage and logs before
and inside the clauses. A divergence is shrunk to a deletion-minimal sequence.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler
(0.8.34 by default). `--negative-control` runs the model route with every `Error(string)`
selector in the responder tables flipped on the model side only, which must diverge.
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
from .check_selector_responder import address, roots, table_storage
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/TryCatchClauseSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/TryCatchClauseSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/SelectorCallResponder.sol')
CONTRACT = 'TryCatchClauseFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "TryCatchClauseSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
FAIL = 1
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
FUNCTIONS = ['errorOrAll', 'errorOnly', 'panicOrBytes', 'three', 'unnamed', 'viaHelper']


def selector(signature):
    return int.from_bytes(keccak(text=signature)[:4], 'big')


HIT, VALUE = selector('hit(uint256)'), selector('value(uint256)')
ERROR, PANIC = bytes.fromhex('08c379a0'), bytes.fromhex('4e487b71')


def word(n):
    return n.to_bytes(32, 'big')


def error_payload(text, offset=0x20, length=None, trailing=b''):
    data = text.encode()
    body = word(offset) + bytes(max(0, offset - 0x20)) + word(len(data) if length is None else length)
    body += data + bytes(-len(data) % 32)
    return ERROR + body + trailing


# (label, failed, payload): one responder each; both selectors get the same answer.
PAYLOADS = [
    ('success', False, word(42)),
    ('error', True, error_payload('hi')),
    ('error-long', True, error_payload('a reason of thirty-one bytes!!!')),
    ('error-empty', True, error_payload('')),
    ('error-trailing', True, error_payload('hi', trailing=b'\x01\x02\x03\x04\x05')),
    ('error-unaligned', True, ERROR + word(0x21) + bytes(1) + word(3) + b'abc' + bytes(29)),
    ('error-offset-zero', True, ERROR + word(0) + word(5) + b'xyz12' + bytes(27)),
    ('error-offset-out', True, ERROR + word(0x60) + word(2) + b'hi' + bytes(30)),
    ('error-offset-2^64', True, ERROR + word(2 ** 64) + word(2) + b'hi' + bytes(30)),
    ('error-length-2^64', True, error_payload('hi', length=2 ** 64)),
    ('error-length-out', True, error_payload('hi', length=0x21)),
    ('error-length-edge', True, error_payload('hi', length=0x20)),
    ('error-0x43', True, (ERROR + word(0x20) + word(0))[:0x43]),
    ('error-0x43-offset-zero', True, (ERROR + word(0) + word(0))[:0x43]),
    ('error-0x44', True, ERROR + word(0x20) + word(0)),
    ('selector-only', True, ERROR),
    ('panic', True, PANIC + word(0x11)),
    ('panic-trailing', True, PANIC + word(0x32) + b'\xff'),
    ('panic-short', True, (PANIC + word(0x11))[:35]),
    ('panic-0x24-zero', True, PANIC + word(0)),
    ('panic-selector-only', True, PANIC),
    ('other-selector', True, bytes.fromhex('deadbeef') + word(1)),
    ('three-bytes', True, ERROR[:3]),
    ('empty', True, b''),
    ('error-success', False, error_payload('hi')),
]


# Every function reaches every responder, the account without code and the sender, then `read`.
MINIMUM_TRANSACTIONS = (len(FUNCTIONS) + 1) * (len(PAYLOADS) + 2)

def entry(sel, failed, payload):
    if len(payload) > 128:
        raise HarnessError('responder answers carry at most 128 bytes')
    padded = payload + bytes(128 - len(payload))
    return [sel, FAIL if failed else 0, len(payload),
            *(int.from_bytes(padded[i:i + 32], 'big') for i in range(0, 128, 32))]


def tables(flip_error=False):
    result = []
    for _, failed, payload in PAYLOADS:
        if flip_error and payload[:4] == ERROR:
            payload = PANIC + payload[4:]
        result.append(entry(HIT, failed, payload) + entry(VALUE, failed, payload))
    return result


def transactions_for(count, seed, caller, responders):
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, values):
        index = len(calls)
        signature = f'{function}(address,uint256)' if values else f'{function}()'
        types = ['address', 'uint256'] if values else []
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': function, 'args': words,
                      'sender': SENDER, 'target': caller,
                      'data': '0x' + keccak(text=signature)[:4].hex() + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    # Every target through every function, then random calls; `read` observes the state.
    for index, target in enumerate(targets):
        for function in FUNCTIONS:
            add(function, [target, index])
        add('read', [])
    while len(calls) < count:
        if rng.randrange(8) == 0:
            add('read', [])
        else:
            add(rng.choice(FUNCTIONS), [rng.choice(targets), rng.getrandbits(rng.choice([8, 256]))])
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
    """Run one pipeline / compiler; returns (exit code, report)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = FIXTURE.read_text()
    template = DRIVER.read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'osaka', 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object',
                             'evm.methodIdentifiers']}}
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': selection},
    }, directory, directory / 'solc', solc=solc)['contracts']
    # The responder is a solc-only mock pinned to 0.8.34, whatever compiles the fixture.
    responder_build = solc_compile({
        'language': 'Solidity',
        'sources': {RESPONDER.name: {'content': (root / RESPONDER).read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'metadata': {'bytecodeHash': 'none'}, 'outputSelection': selection},
    }, directory, directory / 'responder-solc', solc=SOLC)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    mock = responder_build[RESPONDER.name]['SelectorCallResponder']['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    evm_tables = tables()
    model_tables = tables(flip_error=negative_control)
    accounts = [address(i + 1) for i in range(len(evm_tables))]
    responders = ['0x' + mock['bytecode']['object'] + encode(['uint256[]'], [t]).hex()
                  for t in evm_tables]

    def storage(ts):
        return [row for account, t in zip(accounts, ts, strict=True)
                for row in table_storage(account, t)]

    calls = transactions_for(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'selector-call-responder-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000'}
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *responders], storage(evm_tables)),
        'model': Denote(directory / 'B', driver, caller, storage(model_tables),
                        byte_call_environment=environment,
                        account_code=[(account, runtime) for account in accounts]),
        'compiled': EVM(directory / 'C', [caller_c, *responders], storage(evm_tables))}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed, 'solc': solc_version,
              'legacy': legacy, 'negativeControl': negative_control,
              'payloads': [[label, failed, payload.hex()] for label, failed, payload in PAYLOADS],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        # The flipped tables also differ in the responders' storage; only a different status or
        # returned / reverted data shows that the model took another clause.
        behavioural = [d for d in result['divergences']
                       if any(key in ('status', 'data') and not all(flags)
                              for key, *flags in d['signature'])]
        report['behaviouralDivergences'] = len(behavioural)
        write_json(directory / 'campaign.json', report)
        return (0 if behavioural else 1), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=220)
    parser.add_argument('--seed', type=int, default=2700)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    minimum = MINIMUM_TRANSACTIONS
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every target and function')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='try-catch-clauses-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'try/catch clause negative control did not diverge: {output}')
        print(f'try/catch clause negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'try/catch clause divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pipeline': pipeline,
        'scope': 'external try with typed catch clauses against raw revert payloads: '
                 'source EVM / Denote / compiled model'})
    print(f'try/catch clause A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
