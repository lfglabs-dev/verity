"""External `try` with named arguments out of declaration order, through source EVM, Denote and
compiled model.

solc evaluates named call arguments in the written order under via-IR and in declaration order
under legacy (the receiver first in both; the same in 0.8.34 and 0.8.38). The importer admits a
named `try` call written out of order only when that order is unobservable (read-only arguments
of which at most one can fail, a calldata read that solc validates counting as one that can,
or one effectful call among literals) and encodes the arguments in declaration order; other shapes reject at the call (`check_interface_static_call_rejections.py`).
The fixture (`TryNamedArgsSequence.sol`) calls `SelectorCallResponder` accounts that record the
calldata words, so the encoded argument order is observable in their storage. They answer
success, a short return, `Error(string)`, `Panic(uint256)`, an empty revert, or nothing (no such
entry). A calldata `uint8` struct member is passed clean and dirty (solc reverts with no data
where it reads it). One account has no code and the sender is an EOA. A divergence is shrunk to a
deletion-minimal sequence.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler (0.8.34
by default). `--negative-control` imports, on the model route only, the fixture with the values
of named arguments swapped (`{b: y, a: x}` becomes `{b: x, a: y}`, `{c: x, a: z, b: y}`
becomes `{c: z, a: x, b: y}`), which must diverge.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/TryNamedArgsSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/TryNamedArgsSequenceModel.lean')
RESPONDER = Path('Contracts/SolidityImportSmoke/SelectorCallResponder.sol')
CONTRACT = 'TryNamedArgsFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "TryNamedArgsSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
FAIL = 1
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
SWAPPED = (('quote({b: y, a: x})', 'quote({b: x, a: y})'),
           ('hit({c: x, a: z, b: y})', 'hit({c: z, a: x, b: y})'))


def selector(signature):
    return int.from_bytes(keccak(text=signature)[:4], 'big')


QUOTE = selector('quote(uint256,uint256)')
NARROW = selector('narrow(uint256,uint8)')
HIT = selector('hit(uint256,uint256,uint256)')


def word(n):
    return n.to_bytes(32, 'big')


ERROR = bytes.fromhex('08c379a0') + word(0x20) + word(2) + b'no' + bytes(30)
PANIC = bytes.fromhex('4e487b71') + word(0x01)

# (failed, payload) answered to both selectors; `None` leaves the account without entries
# (every call reverts with no data).
ANSWERS = [(False, word(42)), (False, word(5)[:31]), (True, ERROR), (True, PANIC), (True, b''),
           None]


# Eight calls (seven functions and `read`) for every responder, the account without code and the
# sender.
MINIMUM_TRANSACTIONS = 8 * (len(ANSWERS) + 2)

def entry(sel, failed, payload):
    padded = payload + bytes(128 - len(payload))
    return [sel, FAIL if failed else 0, len(payload),
            *(int.from_bytes(padded[i:i + 32], 'big') for i in range(0, 128, 32))]


def tables():
    return [[] if answer is None else
            entry(QUOTE, *answer) + entry(HIT, *answer) + entry(NARROW, *answer)
            for answer in ANSWERS]


def transactions_for(count, seed, caller, responders):
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        signature = f'{function}({",".join(types)})'
        # A `(uint8)` struct argument is encoded as its raw word, so it can be dirty.
        encoded = encode([t.replace('(uint8)', 'uint256') for t in types], values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': function, 'args': words,
                      'sender': SENDER, 'target': caller,
                      'data': '0x' + keccak(text=signature)[:4].hex() + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    three = ['address', 'uint256', 'uint256']
    narrow = ['address', '(uint8)', 'uint256']
    for index, target in enumerate(targets):
        add('readOnly', three, [target, 10 + index, 20 + index])
        add('onePanic', three, [target, 30 + index, 1 + index])
        add('onePanic', three, [target, 40 + index, 0])
        add('oneCall', ['address'], [target])
        add('rotated', ['address', 'uint256', 'uint256', 'uint256'],
            [target, 50 + index, 60 + index, 70 + index])
        # A clean `uint8` member, then a dirty one (solc reverts with no data where it reads it).
        add('calldataMember', narrow, [target, 7 + index, 80 + index])
        add('calldataMember', narrow, [target, 0x100 + index, 90 + index])
        add('read', [], [])
    while len(calls) < count:
        choice = rng.randrange(6)
        target = rng.choice(targets)
        a, b, c = (rng.choice([0, 1, rng.getrandbits(8), rng.getrandbits(256)]) for _ in range(3))
        if choice == 0:
            add('readOnly', three, [target, a, b])
        elif choice == 1:
            add('onePanic', three, [target, a, rng.choice([0, 1, b])])
        elif choice == 2:
            add('oneCall', ['address'], [target])
        elif choice == 3:
            add('rotated', ['address', 'uint256', 'uint256', 'uint256'], [target, a, b, c])
        elif choice == 4:
            add('calldataMember', narrow, [target, rng.choice([1, 255, 256, a]), b])
        else:
            add('read', [], [])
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
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    if any(source.count(before) != 1 for before, _ in SWAPPED):
        raise HarnessError('nonunique negative-control anchor')
    (directory / 'Sequence.sol').write_text(source)
    # The model route imports the swapped fixture under the negative control only.
    model_source = source
    if negative_control:
        for before, after in SWAPPED:
            model_source = model_source.replace(before, after)
    (directory / 'ModelSequence.sol').write_text(model_source)
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "ModelSequence.sol"')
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
    # The driver names the struct parameter by its Solidity type; solc keys it by ABI tuple.
    abi_key = lambda root: root.replace('TryNamedArgsFixture.Narrow', '(uint8)')
    write_json(directory / 'selectors.json',
               [int(identifiers[abi_key(s)], 16) for s in roots(template)])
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
    answer_tables = tables()
    accounts = [address(i + 1) for i in range(len(answer_tables))]
    responders = ['0x' + mock['bytecode']['object'] + encode(['uint256[]'], [t]).hex()
                  for t in answer_tables]
    initial = [row for account, t in zip(accounts, answer_tables, strict=True)
               for row in table_storage(account, t)]
    calls = transactions_for(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'selector-call-responder-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'gas': '1000000'}
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *responders], initial),
        'model': Denote(directory / 'B', driver, caller, initial,
                        byte_call_environment=environment,
                        account_code=[(account, runtime) for account in accounts]),
        'compiled': EVM(directory / 'C', [caller_c, *responders], initial)}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed, 'solc': solc_version,
              'legacy': legacy, 'negativeControl': negative_control,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        # Only the model route's fixture differs, so any divergence is the swapped arguments.
        return (0 if result['divergences'] else 1), report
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
    parser.add_argument('--transactions', type=int, default=140)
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
              Path(tempfile.mkdtemp(prefix='try-named-args-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'try named-argument negative control did not diverge: {output}')
        print(f'try named-argument negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'try named-argument divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pipeline': pipeline,
        'scope': 'external try with named arguments out of declaration order: '
                 'source EVM / Denote / compiled model'})
    print(f'try named-argument A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
