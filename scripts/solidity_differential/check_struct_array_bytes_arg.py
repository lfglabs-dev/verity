"""Calldata arrays of structs with a `bytes` member, re-encoded as typed call arguments.

The fixture (`StructArrayBytesArgSequence.sol`) passes `bundle.grants`, a calldata
`Grant[]` whose `Grant` has `uint256`, `address`, `enum` and `bytes` members, member of a
calldata struct `Bundle`, beside the struct's `uint256` and `bytes` members, to a typed
external call: through an internal helper inside `try ... {} catch {}`, as a statement, and
from a struct nested in another calldata struct. solc (0.8.34, 0.8.35, via-IR) checks the
member's offset and length when it reads it, then, while encoding, each element's offset,
each `address` (160 bits) and `enum` (below 4) member, and each `bytes` member's offset and
length, all reverting with empty data, and writes the canonical encoding: the registry
records the hash and size of the calldata it receives and emits it whole, so the
re-encoding is compared byte for byte.

Transactions include canonical encodings (empty arrays, empty and long `bytes`, several
elements) and malformed ones: dirty `address` words, `enum` values 4 and 255, element and
`bytes` offsets out of range, backwards (negative) and shared between elements, huge
lengths, truncated calldata and non-zero padding after a `bytes` payload; plus a registry
that reverts (caught by `try`, forwarded by the statement) and an account without code.

Every call runs on solc's bytecode (A) and on the Verity-compiled model (C) from the same
deployments, comparing status, return / revert data, events and storage. Denote (B) is not
run: its external call environment has no program for the registry. A divergence is
shrunk to a deletion-minimal sequence. solc's answers are pinned (the registry's event
carries the canonical re-encoding of a non-canonical input; a dirty address reverts with
empty data), so agreement is never vacuous.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture
with the statement call's deadline argument moved by one (`bundle.deadline + 1`), which must
diverge.
"""
import argparse
import copy
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .check_selector_responder import address
from .check_value_call_options import replay_two_routes
from .engine import ROOT, HarnessError, command, solc_compile, write_json
from .stateful import shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/StructArrayBytesArgSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/StructArrayBytesArgSequenceModel.lean')
CONTRACT = 'StructArrayBytesArgFixture'
REGISTRY = 'GrantRegistry'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, '
           'bytecodeHash := "none" }')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
COMPILERS = {'0.8.34': '0.8.34+commit.80d5c536', '0.8.35': '0.8.35+commit.47b9dedd'}
EMPTY = '0x' + '00' * 19 + '77'
BUNDLE = '((uint256,uint256,address,address,uint8,bytes)[],uint256,bytes)'
SIGNATURES = {
    'setRegistry': 'setRegistry(address)',
    'applyTry': f'applyTry(uint256,{BUNDLE})',
    'applyDirect': f'applyDirect({BUNDLE})',
    'applyNested': f'applyNested((uint256,{BUNDLE}))',
    'count': f'count({BUNDLE})',
    'onCallback': 'onCallback(address,bytes)',
    'decodeDirect': 'decodeDirect(bytes)',
    'read': 'read()',
}
MUTANT = ('registry.submit(bundle.grants, bundle.deadline, bundle.signature);\n        applied += 7;',
          'registry.submit(bundle.grants, bundle.deadline + 1, bundle.signature);\n        applied += 7;')


def word(value):
    return (value % 2 ** 256).to_bytes(32, 'big')


def padded(data):
    return data + bytes(-len(data) % 32)


class Grant:
    def __init__(self, set_id, reserve_id, owner, spender, kind, data):
        self.fields = [set_id, reserve_id, owner, spender, kind]
        self.data = data


def encode_bundle(grants, deadline, signature, patch=None):
    """The canonical encoding of a `Bundle` tuple (offsets relative to its start), with named
    word positions so a malformation can patch any of them: `patch(words, where)` edits the
    list of 32-byte words in place."""
    words, where = [], {}
    head = 3
    grants_words = [word(len(grants))]
    element_blobs = []
    for g in grants:
        blob = [word(v) for v in g.fields] + [word(6 * 32), word(len(g.data))]
        blob += [padded(g.data)[i:i + 32] for i in range(0, len(padded(g.data)), 32)]
        element_blobs.append(blob)
    offset = 32 * len(grants)
    for blob in element_blobs:
        grants_words.append(word(offset))
        offset += 32 * len(blob)
    for blob in element_blobs:
        grants_words += blob
    sig_words = [word(len(signature))] + [padded(signature)[i:i + 32]
                                          for i in range(0, len(padded(signature)), 32)]
    words = [word(32 * head), word(deadline), word(32 * (head + len(grants_words)))]
    where['grants_offset'] = 0
    where['deadline'] = 1
    where['signature_offset'] = 2
    where['grants_length'] = head
    position = head + 1 + len(grants)
    for index, blob in enumerate(element_blobs):
        where[f'element_offset_{index}'] = head + 1 + index
        where[f'element_{index}'] = position
        where[f'data_offset_{index}'] = position + 5
        where[f'data_length_{index}'] = position + 6
        position += len(blob)
    where['signature_length'] = head + len(grants_words)
    words += grants_words + sig_words
    if patch is not None:
        patch(words, where)
    return b''.join(words)


def transactions_for(count, seed, target, registry):
    rng = random.Random(seed)
    calls = []
    sender = int(SENDER, 16)

    def add(function, payload=b'', case=''):
        index = len(calls)
        data = keccak(text=SIGNATURES[function])[:4] + payload
        calls.append({'id': str(index), 'function': function, 'case': case, 'sender': SENDER,
                      'target': target,
                      'data': '0x' + data.hex(), 'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': 3 + index})

    def bundle_call(function, bundle, tag=None, truncate=0, case=''):
        if function in ('onCallback', 'decodeDirect'):
            # The bundle as the `bytes` payload `abi.encode(bundle)` (head word 0x20), decoded
            # in memory; truncation shortens the payload, whose length word stays consistent.
            inner = word(32) + bundle
            inner = inner[:len(inner) - truncate] if truncate else inner
            if function == 'decodeDirect':
                add(function, word(32) + word(len(inner)) + padded(inner), case)
            else:
                mode = 1 if tag is None else [1, 1, 1, 0, 2][tag % 5]
                outer = word(mode) + word(64) + word(len(inner)) + padded(inner)
                add(function, word(int(SENDER, 16)) + word(64) + word(len(outer)) + padded(outer), case)
            return
        if function == 'applyTry':
            payload = word(tag if tag is not None else 1) + word(64) + bundle
        elif function == 'applyNested':
            payload = word(32) + word(tag if tag is not None else 5) + word(64) + bundle
        else:
            payload = word(32) + bundle
        add(function, payload[:len(payload) - truncate] if truncate else payload, case)

    def grant(n=0):
        return Grant(rng.getrandbits(256) if rng.random() < 0.3 else n, n * 3 + 1,
                     rng.getrandbits(160), sender, rng.randrange(4),
                     rng.choice([b'', b'\x01', bytes(range(31)), bytes(range(32)), bytes(range(33)),
                                 rng.randbytes(rng.randrange(0, 80))]))

    def bundle(patch=None, n=None, deadline=None):
        n = rng.randrange(0, 4) if n is None else n
        sig = rng.choice([b'', bytes(range(65)), rng.randbytes(rng.randrange(0, 40))])
        return encode_bundle([grant(i) for i in range(n)],
                             deadline if deadline is not None else rng.choice([0, 1, 2 ** 255]),
                             sig, patch)

    def set_word(name, value):
        def patch(words, where):
            words[where[name]] = word(value)
        return patch

    def dirty(name, offset, value):
        def patch(words, where):
            words[where[name] + offset] = word(value)
        return patch

    malformed = [
        lambda: bundle(dirty('element_0', 2, 2 ** 160 + 5), n=1),
        lambda: bundle(dirty('element_0', 3, 2 ** 255), n=2),
        lambda: bundle(dirty('element_1', 4, 4), n=2),
        lambda: bundle(dirty('element_0', 4, 255), n=1),
        lambda: bundle(set_word('element_offset_0', 2 ** 64), n=1),
        lambda: bundle(set_word('element_offset_0', 2 ** 256 - 32), n=1),
        lambda: bundle(set_word('element_offset_1', 2 ** 256 - 64), n=2),
        lambda: bundle(set_word('data_offset_0', 2 ** 70), n=1),
        lambda: bundle(set_word('data_offset_0', 2 ** 256 - 32), n=1),
        lambda: bundle(set_word('data_length_0', 2 ** 64), n=1),
        lambda: bundle(set_word('data_length_0', 10 ** 6), n=1),
        lambda: bundle(set_word('grants_length', 2 ** 64), n=1),
        lambda: bundle(set_word('grants_length', 400), n=1),
        lambda: bundle(set_word('grants_offset', 2 ** 256 - 32), n=1),
        lambda: bundle(set_word('grants_offset', 2 ** 63), n=1),
        lambda: bundle(set_word('signature_offset', 2 ** 64 + 1), n=1),
        lambda: bundle(set_word('signature_length', 2 ** 40), n=0),
    ]

    def shared(words, where):
        # Both elements point at the first one: valid, and re-encoded as two copies.
        words[where['element_offset_1']] = words[where['element_offset_0']]

    def garbage(words, where):
        # Non-zero bytes after the first element's payload, inside its last word.
        position = where['data_length_0']
        length = int.from_bytes(words[position], 'big')
        if length % 32:
            last = position + 1 + length // 32
            words[last] = words[last][:length % 32] + b'\xee' * (32 - length % 32)

    add('setRegistry', word(int(registry, 16)))
    fixed = Grant(7, 8, 0x1234, sender, 3, bytes(range(33)))
    for function in ('applyTry', 'applyDirect', 'applyNested', 'count', 'onCallback', 'decodeDirect'):
        bundle_call(function, encode_bundle([], 1, b''))
        bundle_call(function, encode_bundle([fixed], 2, bytes(range(65))))
        bundle_call(function, encode_bundle([fixed, Grant(1, 2, 3, 4, 0, b'')], 3, b'\x09'))
        bundle_call(function, encode_bundle([fixed, fixed], 4, b'', shared))
        bundle_call(function, encode_bundle([fixed], 5, b'', garbage))
        bundle_call(function, encode_bundle([fixed], 13, b'z'))
        bundle_call(function, encode_bundle([fixed], 2, b'z'), truncate=1)
        bundle_call(function, encode_bundle([fixed], 2, b'z'), truncate=40)
        for number, make in enumerate(malformed):
            bundle_call(function, make(), case=f'malformed-{number}')
    for account in (EMPTY, registry):
        add('setRegistry', word(int(account, 16)))
        bundle_call('applyTry', encode_bundle([fixed], 2, b''))
        bundle_call('applyDirect', encode_bundle([fixed], 2, b''))
    # The callback's other branch (a static struct) and its mode checks: an out-of-range mode
    # reverts with empty data.
    plain = encode(['(address,uint256,uint8,bytes32)'], [(SENDER, 12345, 7, bytes(32))])
    for mode in (0, 2, 255):
        outer = word(mode) + word(64) + word(len(plain)) + padded(plain)
        add('onCallback', word(int(SENDER, 16)) + word(64) + word(len(outer)) + padded(outer),
            f'mode-{mode}')
    add('read')
    while len(calls) < count:
        choice = rng.randrange(8)
        function = rng.choice(['applyTry', 'applyDirect', 'applyNested', 'count', 'onCallback',
                               'decodeDirect'])
        if choice == 0:
            add('setRegistry', word(int(rng.choice([registry, registry, EMPTY]), 16)))
        elif choice in (1, 2, 3):
            bundle_call(function, bundle(deadline=rng.choice([0, 13, 2 ** 256 - 1])),
                        tag=rng.getrandbits(8))
        elif choice in (4, 5):
            bundle_call(function, rng.choice(malformed)())
        elif choice == 6:
            bundle_call(function, encode_bundle([grant(i) for i in range(2)], 9,
                                                b'', rng.choice([shared, garbage]))
                        if rng.random() < 0.5 else bundle(), truncate=rng.choice([0, 0, 1, 31, 64]))
        else:
            add('read')
    return calls


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=False):
    """Run one compiler; returns (exit code, report)."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc = ROOT / f'.lake/solidity-import/solc-{solc_version}'
    source = (ROOT / FIXTURE).read_text()
    template = (ROOT / DRIVER).read_text()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique imported source anchor or profile')
    profile = (f'using {{ solc := "{COMPILERS[solc_version]}", evmVersion := "osaka", '
               'viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile))
    settings = {'evmVersion': 'osaka', 'viaIR': True,
                'optimizer': {'enabled': True, 'runs': 466}, 'metadata': {'bytecodeHash': 'none'}}
    contracts = solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol']
    compiled = contracts[CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    if sorted(identifiers) != sorted(SIGNATURES.values()):
        raise HarnessError('the campaign must cover every external function of the fixture')
    names = [line.split('(')[0].split()[-1] for line in template.splitlines()
             if line.startswith('  function ')]
    if sorted(names) != sorted(SIGNATURES):
        raise HarnessError('the model driver must import every external function of the fixture')
    write_json(directory / 'selectors.json', [int(identifiers[SIGNATURES[n]], 16) for n in names])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    if negative_control:
        if source.count(MUTANT[0]) != 1:
            raise HarnessError('nonunique negative-control mutation site')
        mutant = source.replace(*MUTANT)
        compiled_code = '0x' + solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': mutant}},
            'settings': {**settings, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, directory, directory / 'mutant-solc', solc=solc)['contracts']['Sequence.sol'][CONTRACT][
            'evm']['bytecode']['object']
    registry_code = '0x' + contracts[REGISTRY]['evm']['bytecode']['object']
    target = address(0)
    registry = address(1)
    calls = transactions_for(transactions, seed, target, registry)
    write_json(directory / 'transactions.json', calls)
    adapters = {'source': EVM(directory / 'A', [source_code, registry_code]),
                'compiled': EVM(directory / 'C', [compiled_code, registry_code])}
    result = replay_two_routes(calls, adapters)
    report = {'seed': seed, 'solc': solc_version, 'functions': names, 'registry': registry,
              'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    write_json(directory / 'campaign.json', report)
    if negative_control:
        return (1 if result['divergences'] else 0), report
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_two_routes(txs, adapters)['divergences'],
                                  max_attempts=max(2, shrink_attempts))
        write_json(directory / 'reduced.json', reduced)
        return 1, report
    pin(calls, result['observations']['source'])
    return 0, report


def pin(calls, rows):
    """solc's answers: the shared-element input reaches the registry as two canonical
    copies; a dirty address reverts with empty data; both outcomes are exercised."""
    fixed = Grant(7, 8, 0x1234, int(SENDER, 16), 3, bytes(range(33)))
    canonical = (keccak(text='submit((uint256,uint256,address,address,uint8,bytes)[],uint256,bytes)')[:4] +
                 encode_bundle([fixed, fixed], 4, b''))
    seen, pinned = set(), {'canonical': False, 'dirty': False}
    for tx, row in zip(calls, rows):
        seen.add(row['status'])
        if tx['function'] == 'applyDirect' and row['status'] == 'ok':
            for event in row['events']:
                data = bytes.fromhex(event['data'][2:])
                # `Submitted(size, msg.data)`: the size, the offset 0x40, the length, the bytes.
                if len(data) > 96 and data[96:96 + int.from_bytes(data[64:96], 'big')] == canonical:
                    pinned['canonical'] = True
        if tx['function'] == 'applyDirect' and tx['case'] == 'malformed-0':
            if row['status'] != 'revert' or row['data'] != '0x':
                raise HarnessError(f'transaction {tx["id"]}: solc accepted a dirty address: {row}')
            pinned['dirty'] = True
    if seen != {'ok', 'revert'} or not all(pinned.values()):
        raise HarnessError(f'campaign must exercise both outcomes and every pinned case: {pinned}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=320)
    parser.add_argument('--seed', type=int, default=4513)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='struct-array-bytes-arg-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'struct array bytes argument negative control did not diverge: {output}')
        print(f'struct array bytes argument negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'struct array bytes argument divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'calldata struct-array-with-bytes typed call argument: source EVM / compiled model'})
    print(f'struct array bytes argument A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
