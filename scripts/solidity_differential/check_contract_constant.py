"""Contract- and interface-typed `constant`s (#3265) through source EVM, Denote and compiled model.

The fixture reaches three `WordStaticOracle` mocks and one account without code only through
contract constants: a contract-level literal conversion, an alias of another constant through
a derived interface, a file-level constant built from an address constant, a library constant
through `payable`, an inherited constant through `uint160`, and a `public` constant getter.
The oracles are deployed at the sender's CREATE nonces 1-3, which the fixture hard-codes.
Every oracle configuration below is replayed on all three routes; a divergence is shrunk to a
deletion-minimal sequence. Both pipelines run (`--legacy`).
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/ContractConstantSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ContractConstantSequenceModel.lean')
ORACLE = Path('Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol')
CONTRACT = 'ContractConstantFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ContractConstantSequence.sol"'
PROFILE = 'using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
WORD = (1 << 256) - 1
NO_CODE = '0x' + '00' * 19 + '77'
# Per configuration, (value, failed, response length, mask) for the oracles at nonces 1, 2, 3
# (ALLOWING, FOLDING, REVERTING): a valid true/false bool, an invalid bool, short and long
# returns, calldata-folding words (selector, argument values and order are observable), and
# reverts with and without data.
CONFIGS = [
    [(1, False, 32, 0), (7, False, 32, WORD), (11, True, 65, 0)],
    [(0, False, 32, 0), (0, False, 64, 1), (13, True, 0, 0)],
    [(2, False, 32, 0), (WORD, False, 31, 0), (1, False, 32, 0)],
    [(1, False, 0, 0), (5, True, 33, WORD), (0, False, 96, WORD)],
]
# name: (signature, ABI types)
CALLS = {
    'allowedDirect': ('allowedDirect(address)', ['address']),
    'allowedLiteral': ('allowedLiteral(address)', ['address']),
    'allowedAlias': ('allowedAlias(address)', ['address']),
    'gate': ('gate(uint256)', ['uint256']),
    'quoteFolding': ('quoteFolding(uint256,bytes32)', ['uint256', 'bytes32']),
    'quoteReverting': ('quoteReverting(uint256)', ['uint256']),
    'quoteNoCode': ('quoteNoCode(uint256)', ['uint256']),
    'viaHelper': ('viaHelper(uint256,bytes32)', ['uint256', 'bytes32']),
    'pick': ('pick(bool)', ['bool']),
    'addresses': ('addresses()', []),
    'isKnown': ('isKnown(address)', ['address']),
    'noCodeLength': ('noCodeLength()', []),
    'stored': ('stored()', []),
    'PUBLISHED': ('PUBLISHED()', []),
}


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def transactions_for(count, seed, caller, oracles):
    rng = random.Random(seed)
    calls = []

    def add(name, values):
        signature, types = CALLS[name]
        index = len(calls)
        words = [int(v, 16) if isinstance(v, str) else int.from_bytes(v, 'big')
                 if isinstance(v, bytes) else int(v) for v in values]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller,
                      'data': '0x' + keccak(text=signature)[:4].hex() + encode(types, values).hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index, 'blockNumber': 5 + index})

    def account():
        return rng.choice([*oracles, NO_CODE, SENDER, caller,
                           '0x' + rng.getrandbits(160).to_bytes(20, 'big').hex()])

    def word():
        return rng.choice([0, 1, 7, WORD, rng.getrandbits(256)])

    # Deterministic prefix: every root once, the alias and literal twins on the same account,
    # and `isKnown` on each constant target and outsiders.
    for name in ('allowedDirect', 'allowedLiteral', 'allowedAlias'):
        add(name, [SENDER])
    add('gate', [41])
    add('stored', [])
    add('quoteFolding', [3, (5).to_bytes(32, 'big')])
    add('stored', [])
    add('quoteReverting', [9])
    add('quoteNoCode', [10])
    add('stored', [])
    add('viaHelper', [3, (5).to_bytes(32, 'big')])
    add('pick', [True])
    add('pick', [False])
    add('addresses', [])
    for target in [*oracles, NO_CODE, SENDER, '0x' + '00' * 20]:
        add('isKnown', [target])
    add('noCodeLength', [])
    add('PUBLISHED', [])
    names = sorted(CALLS)
    while len(calls) < count:
        name = rng.choice(names)
        types = CALLS[name][1]
        values = []
        for ty in types:
            if ty == 'address':
                values.append(account())
            elif ty == 'bytes32':
                values.append(word().to_bytes(32, 'big'))
            elif ty == 'bool':
                values.append(rng.randrange(2) == 1)
            else:
                values.append(word())
        add(name, values)
    return calls


def compile_routes(directory, source, template, legacy):
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique contract constant driver anchor or profile')
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    profile = PROFILE.replace('viaIR := true', 'viaIR := false') if legacy else PROFILE
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'osaka', 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 200}, 'metadata': {'bytecodeHash': 'none'},
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}
    compiled = solc_compile({'language': 'Solidity', 'settings': settings, 'sources': {
        'Sequence.sol': {'content': source},
        ORACLE.name: {'content': ORACLE.read_text()}}}, directory, directory / 'solc')['contracts']
    fixture = compiled['Sequence.sol'][CONTRACT]
    identifiers = fixture['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json',
               [int(identifiers[signature], 16) for signature, _ in CALLS.values()])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc')['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    return (driver, '0x' + fixture['evm']['bytecode']['object'],
            '0x' + next(iter(generated.values()))['evm']['bytecode']['object'],
            compiled[ORACLE.name]['WordStaticOracle']['evm']['bytecode']['object'])


def campaign(directory, routes, config, transactions, seed, shrink_attempts):
    driver, caller_a, caller_c, mock = routes
    directory.mkdir(parents=True, exist_ok=True)
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(config))]
    oracles = ['0x' + mock + encode(['uint256', 'bool', 'uint256', 'uint256'], list(p)).hex()
               for p in config]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, parameters in zip(accounts, config, strict=True)
               for slot, value in enumerate(parameters)]
    calls = transactions_for(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {'program': 'word-static-oracle-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
                   # The zero address is code-less on the EVM routes too, so a constant
                   # lowered to a wrong (zero) address is an observation, not an
                   # out-of-domain instrumentation error.
                   'emptyAccounts': [str(int(NO_CODE, 16)), '0'], 'gas': '1000000'}
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *oracles], initial),
        'model': Denote(directory / 'B', driver, caller, initial, byte_call_environment=environment),
        'compiled': EVM(directory / 'C', [caller_c, *oracles], initial)}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'oracles': [[str(v) for v in p] for p in config],
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=120)
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < 24:
        parser.error('at least 24 transactions cover the deterministic prefix')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='contract-constant-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    routes = compile_routes(output, FIXTURE.read_text(), DRIVER.read_text(), args.legacy)
    statuses = set()
    for index, config in enumerate(CONFIGS):
        code, report = campaign(output / f'config-{index}', routes, config, args.transactions,
                                args.seed + index, args.shrink_attempts)
        if code:
            write_json(output / 'divergence.json', {'config': index,
                'divergences': report['divergences'][:4],
                'reduced': str(output / f'config-{index}' / 'reduced.json')})
            print(f'contract constant divergence in config {index}: {output / f"config-{index}"}')
            return 1
        statuses |= {row['status'] for row in report['observations']['source']}
    if statuses != {'ok', 'revert'}:
        raise HarnessError('campaign must exercise both successful and reverting calls')
    pipeline = 'legacy' if args.legacy else 'via-IR'
    write_json(output / 'summary.json', {'passed': True, 'pipeline': pipeline,
        'configs': len(CONFIGS), 'transactions': args.transactions, 'seed': args.seed})
    print(f'contract constant ({pipeline}) routes agree on {len(CONFIGS)} oracle configurations: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
