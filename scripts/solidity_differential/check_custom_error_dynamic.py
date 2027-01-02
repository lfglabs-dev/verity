"""Custom errors with `string` / `bytes` parameters through source EVM, Denote and compiled model.

The fixture (`CustomErrorDynamicSequence.sol`) reverts with `InvalidMessage(string)`,
`InvalidData(bytes)`, `Mixed(uint256,string,address)`, `Two(string,bytes)` and
`Narrow(uint8,bytes,bool)`, whose arguments come from calldata, memory, storage (including a
corrupt length word: `Panic(0x22)`), literals, `string.concat` and `abi.encodePacked`, through
`revert`, `require`, an internal helper and a modifier. Payload lengths are 0, 1, 31, 32, 33, 95-97
and 512 on all three routes, and 2100 / 4096 on the source and compiled routes (Denote's cost
is quadratic in a payload's length). Raw transactions carry malformed calldata: out-of-range, 2^64, wrapped and
unaligned offsets, oversized and wrapping lengths, truncated tails and dirty narrow words.

After the three routes agree, a solc-only catching caller (`CustomErrorDynamicCatcher.sol`,
same compiler and pipeline) calls the source and the compiled fixture with the same requests
(`catch (bytes memory)`, a call with only `Error` / `Panic` clauses that re-raises, and a raw
call returning the whole return data): what a caller sees must be identical.

`--legacy` imports and compiles with the legacy pipeline; `--solc` selects the compiler.
`--negative-control` runs the source route on a fixture whose `rejectCalldata` reverts with
the zero padding dropped and `rejectTwo` with a wrong first offset word, which must diverge.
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
from .check_selector_responder import address, roots
from .denote import SequenceAdapter as Denote
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/CustomErrorDynamicSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/CustomErrorDynamicSequenceModel.lean')
CATCHER = Path('Contracts/SolidityImportSmoke/CustomErrorDynamicCatcher.sol')
CONTRACT = 'CustomErrorDynamicFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.27': '0.8.27+commit.40a35a09', '0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536',
             '0.8.38': '0.8.38+commit.1835d247'}
# `corrupted` (slot 3): a short-form length word of 32, which no valid encoding has.
CORRUPTED_SLOT, CORRUPTED_WORD = 3, 64

TEXTS = ['', 'a', 'x' * 31, 'y' * 32, 'z' * 33, 'hello', 'w' * 95]
BLOBS = [b'', b'\x00', b'\xff' * 31, bytes(range(32)), bytes(range(33)), bytes(range(97))]
# Denote's memory makes a payload's cost quadratic in its length (about 45 s per 512-byte
# transaction), so the three routes share 512-byte payloads and the multi-kilobyte ones run
# on the two EVM routes (source and compiled fixture, `long_requests`).
MEDIUM_TEXT = ''.join(chr(48 + i % 75) for i in range(512))
MEDIUM_BLOB = bytes(range(256)) * 2
LONG_TEXT = ''.join(chr(48 + i % 75) for i in range(2100))
LONG_BLOB = bytes(range(256)) * 16


def word(n):
    return (n % 2 ** 256).to_bytes(32, 'big')


def sel(signature):
    return keccak(text=signature)[:4]


def call_data(signature, types, values):
    return sel(signature) + encode(types, values)


def malformed():
    """Raw calldata that ABI decoding at entry must reject, or accept at the edge."""
    rows = []
    for function in ('setMessage(string)', 'rejectCalldata(string)', 'rejectBytes(bytes)',
                     'rejectMemory(string)', 'viaHelper(string)'):
        s = sel(function)
        rows += [
            s + word(0x40) + word(1) + b'a' + bytes(31),           # offset past the head
            s + word(0x20) + word(2 ** 64) + bytes(32),            # length 2^64
            s + word(0x20) + word(2 ** 256 - 1) + bytes(32),       # wrapping length
            s + word(2 ** 64) + word(1) + b'a' + bytes(31),        # offset 2^64
            s + word(2 ** 256 - 32) + word(1) + b'a' + bytes(31),  # wrapped offset
            s + word(0x21) + bytes(32) + word(1) + b'a' + bytes(31),  # unaligned offset
            s + word(0x20) + word(40) + b'b' * 32,                 # tail shorter than length
            s + word(0x20) + word(33) + b'c' * 32,                 # tail one byte short
            s + word(0x20) + word(0),                              # empty, exact
            s + word(0x20),                                        # missing length word
            s,                                                     # selector only
        ]
    two = sel('rejectTwo(string,bytes)')
    rows += [two + word(0x40) + word(0x40) + word(1) + b'a' + bytes(31),  # shared tail
             two + word(0x40) + word(0x200) + word(1) + b'a' + bytes(31),  # second offset out
             two + word(0x60) + word(0x40) + word(0) + word(0)]          # first offset past
    narrow = sel('rejectNarrow(uint8,bytes,bool)')
    rows += [narrow + word(0x100) + word(0x60) + word(1) + word(0),       # dirty uint8
             narrow + word(7) + word(0x60) + word(2) + word(0),           # dirty bool
             narrow + word(7) + word(0x60) + word(1) + word(1) + b'\x01' + bytes(31)]
    mixed = sel('rejectMixed(uint256,string)')
    rows += [mixed + word(5) + word(0x40) + word(2) + b'ok' + bytes(30),
             mixed + word(5) + word(0x60) + word(2) + b'ok' + bytes(30)]
    return rows


def requests(rng):
    """(signature, types, values) requests covering every root, source and length."""
    out = []
    for t in TEXTS:
        out += [('setMessage(string)', ['string'], [t]),
                ('rejectCalldata(string)', ['string'], [t]),
                ('rejectMemory(string)', ['string'], [t]),
                ('rejectConcat(string)', ['string'], [t]),
                ('viaHelper(string)', ['string'], [t]),
                ('requireMessage(bool,string)', ['bool', 'string'], [False, t]),
                ('requireMessage(bool,string)', ['bool', 'string'], [True, t]),
                ('rejectMixed(uint256,string)', ['uint256', 'string'], [len(t), t])]
    for b in BLOBS:
        out += [('rejectBytes(bytes)', ['bytes'], [b]),
                ('rejectNarrow(uint8,bytes,bool)', ['uint8', 'bytes', 'bool'], [len(b) % 256, b, len(b) % 2 == 0])]
    for t, b in zip(TEXTS, BLOBS + [b'tail']):
        out += [('rejectTwo(string,bytes)', ['string', 'bytes'], [t, b])]
    for which in range(6):
        out.append(('rejectLiteral(uint256)', ['uint256'], [which]))
        out.append(('viaModifier(uint256)', ['uint256'], [which]))
    out += [('rejectPacked(uint256,address)', ['uint256', 'address'], [7, SENDER]),
            ('rejectCorrupt()', [], []),
            ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [0, 0]),
            ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [3, 0]),
            ('requireStorage(bool,uint256)', ['bool', 'uint256'], [True, 0]),
            ('requireStorage(bool,uint256)', ['bool', 'uint256'], [False, 0])]
    out += [('rejectCalldata(string)', ['string'], [MEDIUM_TEXT]),
            ('rejectTwo(string,bytes)', ['string', 'bytes'], ['ab', MEDIUM_BLOB]),
            ('store(string,bytes)', ['string', 'bytes'], [MEDIUM_TEXT, b'']),
            ('rejectStorage(uint256)', ['uint256'], [0])]
    # Storage strings and bytes of every length, each read back through the errors.
    for t, b in zip(TEXTS, BLOBS + [b'tail']):
        out += [('store(string,bytes)', ['string', 'bytes'], [t, b]),
                ('rejectStorage(uint256)', ['uint256'], [0]),
                ('rejectStorage(uint256)', ['uint256'], [1]),
                ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [0, 1]),
                ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [rng.randrange(1, 200), 1]),
                ('requireStorage(bool,uint256)', ['bool', 'uint256'], [False, 1]),
                ('requireStorage(bool,uint256)', ['bool', 'uint256'], [True, 1]),
                ('viaModifier(uint256)', ['uint256'], [0]),
                ('viaModifier(uint256)', ['uint256'], [1]),
                ('read()', [], [])]
    return out


MINIMUM_TRANSACTIONS = len(requests(random.Random(0))) + len(malformed())


def random_request(rng):
    t = rng.choice(TEXTS[:-1] + [''.join(rng.choice('abé') for _ in range(rng.randrange(80)))])
    b = bytes(rng.getrandbits(8) for _ in range(rng.randrange(70)))
    return rng.choice([
        ('rejectCalldata(string)', ['string'], [t]),
        ('rejectBytes(bytes)', ['bytes'], [b]),
        ('rejectTwo(string,bytes)', ['string', 'bytes'], [t, b]),
        ('rejectMixed(uint256,string)', ['uint256', 'string'], [rng.getrandbits(256), t]),
        ('rejectNarrow(uint8,bytes,bool)', ['uint8', 'bytes', 'bool'], [rng.getrandbits(8), b, rng.random() < 0.5]),
        ('requireMessage(bool,string)', ['bool', 'string'], [rng.random() < 0.5, t]),
        ('store(string,bytes)', ['string', 'bytes'], [t, b]),
        ('rejectStorage(uint256)', ['uint256'], [rng.getrandbits(2)]),
        ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [rng.choice([0, 1, 7]), rng.getrandbits(2)]),
        ('requireStorage(bool,uint256)', ['bool', 'uint256'], [rng.random() < 0.5, rng.getrandbits(2)]),
        ('setMessage(string)', ['string'], [t]),
        ('viaModifier(uint256)', ['uint256'], [rng.getrandbits(8)]),
        ('read()', [], []),
    ])


def transaction(index, data, target, names):
    """One transaction; the model reads the function by selector and the argument words."""
    if len(data) < 4 or (len(data) - 4) % 32:
        raise HarnessError('calldata must be a selector and whole words')
    words = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
    return {'id': str(index), 'function': names[data[:4]], 'args': words, 'sender': SENDER,
            'target': target, 'data': '0x' + data.hex(), 'value': '0x0',
            'timestamp': 1000000100 + index, 'blockNumber': 2 + index}


def transactions_for(count, seed, target, signatures):
    rng = random.Random(seed)
    names = {sel(s): s.split('(')[0] for s in signatures}
    datas = [call_data(*r) for r in requests(rng)] + malformed()
    while len(datas) < count:
        datas.append(call_data(*random_request(rng)))
    return [transaction(i, d, target, names) for i, d in enumerate(datas)]


def negative_source(source):
    """Revert data a byte short (`rejectCalldata`) and with a wrong offset word (`rejectTwo`)."""
    replacements = [
        ('        saved += 2;\n        revert InvalidMessage(message);',
         '        saved += 2;\n        bytes memory d = abi.encodeWithSelector(InvalidMessage.selector, message);\n'
         '        assembly { revert(add(d, 32), sub(mload(d), 1)) }'),
        ('        revert Two(a, b);',
         '        bytes memory d = abi.encodeWithSelector(Two.selector, a, b);\n'
         '        assembly { mstore(add(d, 36), 0x60) revert(add(d, 32), mload(d)) }'),
    ]
    for old, new in replacements:
        if source.count(old) != 1:
            raise HarnessError('negative-control anchor is not unique')
        source = source.replace(old, new)
    return source


def long_requests():
    """Multi-kilobyte payloads from calldata, memory, storage and `string.concat`."""
    return [('rejectCalldata(string)', ['string'], [LONG_TEXT]),
            ('rejectBytes(bytes)', ['bytes'], [LONG_BLOB]),
            ('rejectMemory(string)', ['string'], [LONG_TEXT]),
            ('rejectConcat(string)', ['string'], [LONG_TEXT]),
            ('rejectTwo(string,bytes)', ['string', 'bytes'], [LONG_TEXT, LONG_BLOB]),
            ('rejectMixed(uint256,string)', ['uint256', 'string'], [9, LONG_TEXT]),
            ('requireMessage(bool,string)', ['bool', 'string'], [False, LONG_TEXT]),
            ('viaHelper(string)', ['string'], [LONG_TEXT]),
            ('store(string,bytes)', ['string', 'bytes'], [LONG_TEXT, LONG_BLOB]),
            ('rejectStorage(uint256)', ['uint256'], [0]),
            ('rejectStorage(uint256)', ['uint256'], [1]),
            ('rejectOrder(uint256,uint256)', ['uint256', 'uint256'], [3, 1]),
            ('requireStorage(bool,uint256)', ['bool', 'uint256'], [False, 1]),
            ('read()', [], [])]


def catcher_calls(fixture, catcher, rng):
    """Requests through the catching caller; targets are the fixture at `fixture`."""
    rows = []
    for t in TEXTS:
        rows.append(('catchRaw(address,string)', ['address', 'string'], [fixture, t]))
    for t, b in zip(TEXTS, BLOBS + [b'tail']):
        rows.append(('catchTyped(address,string,bytes)', ['address', 'string', 'bytes'], [fixture, t, b]))
    rows.append(('catchRaw(address,string)', ['address', 'string'], [fixture, LONG_TEXT]))
    rows.append(('catchTyped(address,string,bytes)', ['address', 'string', 'bytes'],
                 [fixture, LONG_TEXT, LONG_BLOB]))
    for _ in range(12):
        name, types, values = random_request(rng)
        rows.append(('relay(address,bytes)', ['address', 'bytes'], [fixture, call_data(name, types, values)]))
    for raw in malformed()[:11]:
        rows.append(('relay(address,bytes)', ['address', 'bytes'], [fixture, raw]))
    return [{'id': str(i), 'sender': SENDER, 'target': catcher,
             'data': '0x' + call_data(*r).hex(), 'value': '0x0', 'timestamp': 1000000100 + i,
             'blockNumber': 3 + i} for i, r in enumerate(rows)]


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy,
             negative_control=False, evm_version='osaka'):
    """Run one pipeline / compiler; returns (exit code, report)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = FIXTURE.read_text()
    source_a = negative_source(source) if negative_control else source
    template = DRIVER.read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "{evm_version}", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 466, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': evm_version, 'viaIR': not legacy,
                'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}
    selection = {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}

    def build(name, text, out):
        return solc_compile({'language': 'Solidity', 'sources': {name: {'content': text}},
                             'settings': {**settings, 'outputSelection': selection}},
                            directory, directory / out, solc=solc)['contracts'][name]

    fixture = build('Sequence.sol', source_a, 'solc')[CONTRACT]
    catcher = build(CATCHER.name, (root / CATCHER).read_text(), 'catcher-solc')['CustomErrorDynamicCatcher']
    identifiers = fixture['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=3600, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    code_a = '0x' + fixture['evm']['bytecode']['object']
    code_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    target = address(0)
    storage = [(target, '0x' + word(CORRUPTED_SLOT).hex(), '0x' + word(CORRUPTED_WORD).hex())]
    calls = transactions_for(transactions, seed, target, roots(template))
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [code_a], storage),
        # A multi-kilobyte payload copy recurses deeper than the interpreter's default stack.
        'model': Denote(directory / 'B', driver, target, storage,
                        lean_command=('lake', 'env', 'lean', '--tstack=1000000', '--run'),
                        timeout=3000),
        'compiled': EVM(directory / 'C', [code_c], storage)}
    result = replay_three_routes(calls, adapters)
    report = {'transactions': len(calls), 'divergences': result['divergences'], 'seed': seed,
              'solc': solc_version, 'legacy': legacy, 'evmVersion': evm_version,
              'negativeControl': negative_control,
              'sourceSha256': hashlib.sha256(source_a.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', {**report, 'observations': result['observations']})
    if negative_control:
        behavioural = [d for d in result['divergences']
                       if any(key == 'data' and not all(flags) for key, *flags in d['signature'])]
        report['behaviouralDivergences'] = len(behavioural)
        write_json(directory / 'campaign.json', report)
        return (0 if behavioural else 1), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    rows = result['observations']['source']
    statuses = {row['status'] for row in rows}
    datas = {row['data'] for row in rows if row['status'] == 'revert'}
    panic22 = '0x4e487b71' + word(0x22).hex()
    if statuses != {'ok', 'revert'} or '0x' not in datas or panic22 not in datas:
        raise HarnessError('campaign must exercise successes, empty reverts and Panic(0x22)')
    if not any(d.startswith('0x' + sel('InvalidMessage(string)').hex()) and len(d) > 1000 for d in datas):
        raise HarnessError('campaign must exercise a 512-byte custom-error payload')
    # Multi-kilobyte payloads: source and compiled fixture on fresh nodes, exact observations.
    names = {sel(s): s.split('(')[0] for s in roots(template)}
    long_calls = [transaction(i, call_data(*r), target, names) for i, r in enumerate(long_requests())]
    plan = [[[target, '0x' + word(slot).hex()] for slot in range(4)] for _ in long_calls]
    long_a = EVM(directory / 'long-A', [code_a], storage)(long_calls, plan)
    long_c = EVM(directory / 'long-C', [code_c], storage)(long_calls, plan)
    if not any(row['status'] == 'revert' and len(row['data']) > 8000 for row in long_a):
        raise HarnessError('multi-kilobyte requests must revert with their payloads')
    # Compare exact observables (status, data, storage, events); `touched` is an access trace
    # that may differ across optimizers on reverted paths (e.g. legacy keeps a dead sstore before
    # revert that Yul optimizes away), just as `stateful.compare_sequences` ignores it.
    report['longMismatches'] = [
        a['id'] for a, c in zip(long_a, long_c, strict=True)
        if (a['status'], a['data'], a['storage'], a['events'])
        != (c['status'], c['data'], c['storage'], c['events'])
    ]
    if report['longMismatches']:
        write_json(directory / 'campaign.json', report)
        return 1, report
    # What a catching caller sees: the caller is deployed after the fixture (nonce 1).
    catcher_code = '0x' + catcher['evm']['bytecode']['object']
    caught = catcher_calls(target, address(1), random.Random(seed + 1))
    plan = [[] for _ in caught]
    seen_a = EVM(directory / 'catch-A', [code_a, catcher_code], storage)(caught, plan)
    seen_c = EVM(directory / 'catch-C', [code_c, catcher_code], storage)(caught, plan)
    mismatches = [a['id'] for a, c in zip(seen_a, seen_c, strict=True)
                  if (a['status'], a['data'], a['events']) != (c['status'], c['data'], c['events'])]
    report['catcherTransactions'] = len(caught)
    report['catcherMismatches'] = mismatches
    write_json(directory / 'campaign.json', report)
    if mismatches:
        return 1, report
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=MINIMUM_TRANSACTIONS + 64)
    parser.add_argument('--seed', type=int, default=3029)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--evm-version', choices=['cancun', 'osaka'], default='osaka')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every root, source and length')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='custom-error-dynamic-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.legacy, args.negative_control, args.evm_version)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if code:
            raise SystemExit(f'custom-error dynamic negative control did not diverge: {output}')
        print(f'custom-error dynamic negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'custom-error dynamic divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc, 'pipeline': pipeline, 'evmVersion': args.evm_version,
        'scope': 'custom errors with string/bytes parameters: source EVM / Denote / compiled '
                 'model, and a catching caller of the source and compiled fixtures'})
    print(f'custom-error dynamic A/B/C agree ({args.solc}, {pipeline}, {args.evm_version}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
