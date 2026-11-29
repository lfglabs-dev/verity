"""`msg.data` as a value (#3017) through source EVM, Denote and compiled model, on raw calldata.

The fixture (`MsgDataReturnSequence.sol`) returns `msg.data` as `bytes` from root functions
directly, through an inlined `_msgData()` helper (`bytes calldata`), under a state-writing
modifier, as a named return and in a `(bytes, uint256)` tuple, and reads it as `msg.data.length`, `keccak256(msg.data)`, `abi.encode(msg.data)`,
`abi.encodePacked(msg.data)` and slices. Every root is called with raw calldata of exactly
4, 5, 32, 33, 35, 36, 37, 68, 100 and 1028 bytes, two 4 KiB payloads and random lengths: the selector
followed by pseudo-random bytes (solc's dispatcher accepts trailing calldata), so the
returned `bytes` must hold the whole calldata, zero padded to a word boundary.

Denote takes calldata as the selector plus whole words, so word-aligned lengths
(`4 + 32k`, up to 1 KiB of arguments) run source EVM / Denote / compiled model (A/B/C) and
every length, aligned or not, runs source EVM / compiled model (A/C). A divergence is shrunk to a deletion-minimal
sequence.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler
(0.8.34 by default). `--negative-control` replaces the compiled route with the former
fixed three-word response (`0x20 || calldatasize || calldataload(0)`), which must agree
with solc for calldata of at most 32 bytes and diverge on every longer call.
"""
import argparse
import copy
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence, validate_observation

FIXTURE = Path('Contracts/SolidityImportSmoke/MsgDataReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/MsgDataReturnSequenceModel.lean')
CONTRACT = 'MsgDataReturnFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "MsgDataReturnSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.38': '0.8.38+commit.1835d247'}
LENGTHS = [4, 5, 32, 33, 35, 36, 37, 68, 100, 4 + 32 * 32, 4 + 32 * 128, 4 + 32 * 128 + 7]
# Denote's memory is a chain of word-write closures: a copy of more than about a kilobyte
# exhausts the interpreter, so the A/B/C route stops at 1 KiB of arguments; the 4 KiB
# payloads run on source EVM / compiled model only.
DENOTE_MAX = 4 + 32 * 32
# Roots whose result is the ABI encoding of the whole calldata as `bytes`.
WHOLE_CALLDATA = ('direct', 'directCalldata', 'viaHelper', 'viaMemHelper', 'viaModifier',
                  'helperModifier', 'localCopy', 'namedAssign')
# The fixed three-word response the importer emitted before #3017, as a whole contract.
OLD_RESPONSE = '''object "OldMsgDataReturn" {
  code { datacopy(0, dataoffset("runtime"), datasize("runtime")) return(0, datasize("runtime")) }
  object "runtime" {
    code {
      mstore(0, 32) mstore(32, calldatasize()) mstore(64, calldataload(0)) return(0, 96)
    }
  }
}
'''


def selector(signature):
    return keccak(text=signature)[:4]


def transactions_for(count, seed, target, functions, aligned):
    """Every root at every fixed length, then `count` calls of random roots and lengths."""
    rng = random.Random(seed)
    calls = []

    def add(signature, length):
        index = len(calls)
        data = selector(signature) + rng.randbytes(length - 4)
        call = {'id': str(index), 'function': signature[:signature.index('(')],
                'sender': SENDER, 'target': target, 'data': '0x' + data.hex(), 'value': '0x0',
                'timestamp': 1000000100 + index, 'blockNumber': 2 + index}
        if aligned:
            call['args'] = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
        calls.append(call)

    lengths = [n for n in LENGTHS if not aligned or ((n - 4) % 32 == 0 and n <= DENOTE_MAX)]
    for signature in functions:
        for length in lengths:
            add(signature, length)
    fixed = len(calls)
    while len(calls) < fixed + count:
        length = 4 + rng.randrange(0, 320)
        if aligned:
            length = 4 + 32 * ((length - 4) // 32)
        add(rng.choice(functions), length)
    return calls


def replay_two_routes(transactions, adapters):
    """`replay_three_routes` for source EVM and compiled model only (unaligned calldata)."""
    ids = [tx['id'] for tx in transactions]
    discovery = {route: adapters[route](copy.deepcopy(transactions), [[] for _ in ids])
                 for route in adapters}
    plans, cumulative = [], set()
    for index in range(len(ids)):
        for route in adapters:
            touched, storage = validate_observation(discovery[route][index])
            cumulative.update(touched)
            cumulative.update(storage)
        plans.append([list(key) for key in sorted(cumulative)])
    traces = {route: adapters[route](copy.deepcopy(transactions), copy.deepcopy(plans))
              for route in adapters}
    divergences = []
    for index, ident in enumerate(ids):
        rows = [traces[route][index] for route in adapters]
        if any(row['id'] != ident for row in rows):
            raise HarnessError('adapter transaction identity mismatch')
        parsed = [validate_observation(row) for row in rows]
        keys = sorted(set().union(*(storage.keys() for _, storage in parsed)))
        values = [tuple(storage.get(key) for key in keys) for _, storage in parsed]
        mismatch = [key for key in ('status', 'data', 'events') if rows[0][key] != rows[1][key]]
        if values[0] != values[1]:
            mismatch.append('storage')
        if mismatch:
            divergences.append({'id': ident, 'index': index, 'signature': tuple(mismatch),
                                **dict(zip(adapters, copy.deepcopy(rows)))})
    return {'observations': traces, 'divergences': divergences}


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False):
    """Run one pipeline / compiler; returns (exit code, report)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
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
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    functions = roots(template)
    if sorted(functions) != sorted(identifiers):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions])
    yul_settings = {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                    'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}
    if negative_control:
        model_yul = OLD_RESPONSE
        functions = [s for s in functions if s.startswith('direct(')]
    else:
        command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
                 directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
        model_yul = (directory / 'model.yul').read_text()
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': model_yul}},
        'settings': yul_settings,
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    target = address(0)
    report = {'seed': seed, 'solc': solc_version, 'legacy': legacy,
              'negativeControl': negative_control, 'functions': functions,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}

    raw = transactions_for(transactions, seed + 1, target, functions, aligned=False)
    write_json(directory / 'raw-transactions.json', raw)
    two = {'source': EVM(directory / 'raw-A', [source_code]),
           'compiled': EVM(directory / 'raw-C', [compiled_code])}
    raw_result = replay_two_routes(raw, two)
    report['raw'] = {'transactions': raw, 'observations': raw_result['observations'],
                     'divergences': raw_result['divergences']}
    if negative_control:
        diverged = {d['id'] for d in raw_result['divergences']}
        long_calls = {tx['id'] for tx in raw if len(tx['data']) > 2 + 2 * 32}
        report['divergentIds'] = sorted(diverged, key=int)
        write_json(directory / 'campaign.json', report)
        # The old response is right exactly up to 32 bytes of calldata.
        return (0 if diverged == long_calls and long_calls else 1), report

    calls = transactions_for(transactions, seed, target, functions, aligned=True)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code]),
        # A multi-kilobyte calldata copy recurses deeper than the interpreter's default stack.
        'model': Denote(directory / 'B', driver, target,
                        lean_command=('lake', 'env', 'lean', '--tstack=1000000', '--run')),
        'compiled': EVM(directory / 'C', [compiled_code])}
    result = replay_three_routes(calls, adapters)
    report['aligned'] = {'transactions': calls, 'observations': result['observations'],
                         'divergences': result['divergences']}
    # Top-level keys for the mutation drivers: every transaction and every divergence;
    # `reduced.json` is the A/B/C witness when Denote diverges, else the A/C one.
    report['transactions'] = calls + raw
    report['divergences'] = result['divergences'] + raw_result['divergences']
    write_json(directory / 'campaign.json', report)
    if report['divergences']:
        if result['divergences']:
            reduced = shrink_sequence(
                calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                max_attempts=max(2, shrink_attempts))
        else:
            reduced = shrink_sequence(raw, lambda txs: replay_two_routes(txs, two)['divergences'],
                                      max_attempts=max(2, shrink_attempts))
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    # Pin solc's answer for the whole-calldata returns, so agreement is never vacuous.
    for rows, txs in ((raw_result['observations']['source'], raw), (result['observations']['source'], calls)):
        for tx, row in zip(txs, rows):
            if tx['function'] not in WHOLE_CALLDATA:
                continue
            data = bytes.fromhex(tx['data'][2:])
            padded = data + bytes(-len(data) % 32)
            want = '0x' + ((32).to_bytes(32, 'big') + len(data).to_bytes(32, 'big') + padded).hex()
            if row['status'] != 'ok' or row['data'] != want:
                raise HarnessError(f'transaction {tx["id"]}: solc did not return msg.data: {row}')
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=60)
    parser.add_argument('--seed', type=int, default=3017)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='msg-data-return-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'msg.data return negative control did not diverge as expected: {output}')
        print(f'msg.data return negative control diverges past 32 bytes ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'msg.data return divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pipeline': pipeline,
        'scope': 'msg.data as a value on raw calldata: source EVM / compiled model on every '
                 'length, source EVM / Denote / compiled model on word-aligned lengths'})
    print(f'msg.data return A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
