"""A typed external `view` call returning `string` / `bytes` inside `string.concat`,
`bytes.concat` and `abi.encodePacked`, source EVM vs compiled model.

The fixture (`InterfaceStringReturnSequence.sol`) prefixes a callee's `name()` and writes the
result to storage, joins two calls in one concat (the first failure wins), runs the
two-named-results helper shape of a wrapper's `initialize`, and hashes / joins a `bytes`
result. The callees are real contracts answering every selector with one fixed reply or
reverting with it: well-formed strings (empty, short, one word, multi-word), trailing data, a
non-minimal and an unaligned head offset, dirty padding, return data shorter than a word,
head offsets and lengths at and past `2^64 - 1`, a length one byte past the end, a revert
with an `Error(string)` payload and with none; plus an account without code. Every
transaction runs on solc's bytecode (A) and on the Verity-compiled model (C) from the same
deployments (`two_route_campaign`). solc's answer is pinned (the stored label of the
well-formed reply, the empty revert of malformed ones, `Panic(0x41)` for a length past
`2^64 - 1`, the forwarded revert payload), so agreement is never vacuous.

`--negative-control` replaces the compiled route with solc's own bytecode for the fixture with
the prefix of `relabel` changed, which must diverge.
"""
import argparse
import sys
import tempfile
import random
from pathlib import Path

from eth_abi import encode
from eth_utils import keccak

from .engine import ROOT
from .two_route_campaign import COMPILERS, HarnessError, address, compile_routes, digest, replay, write_json

FIXTURE = Path('Contracts/SolidityImportSmoke/InterfaceStringReturnSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/InterfaceStringReturnSequenceModel.lean')
CONTRACT = 'InterfaceStringReturnFixture'
RESPONDER = 'StringReturnResponder'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
MUTANT = ('string.concat("Prefix ", IStringSource(source).name())',
          'string.concat("Prefix!", IStringSource(source).name())')


def word(n):
    return n.to_bytes(32, 'big')


def padded(data):
    return data + bytes(-len(data) % 32)


def responders():
    """(name, reply, fails) of each deployed responder, in deployment order."""
    long = bytes(range(0x41, 0x41 + 40))
    rows = [
        ('short', encode(['string'], ['Token']), False),
        ('long', encode(['string'], [long.decode()]), False),
        ('empty', encode(['string'], ['']), False),
        ('word', encode(['string'], ['A' * 32]), False),
        ('trailing', encode(['string'], ['Tok']) + b'\x99' * 7, False),
        ('offset64', word(64) + word(0xdead) + word(3) + padded(b'abc'), False),
        ('unaligned', word(33) + b'\x00' + word(2) + padded(b'xy'), False),
        ('dirty', word(32) + word(3) + b'abc' + b'\xee' * 29, False),
        ('short-data', word(32)[:31], False),
        ('no-data', b'', False),
        ('offset-2^64', word(2**64) + word(3) + padded(b'abc'), False),
        ('offset-2^64-1', word(2**64 - 1) + word(3) + padded(b'abc'), False),
        ('offset-at-end', word(34) + word(1) + b'\x01', False),
        ('length-2^64', word(32) + word(2**64), False),
        ('length-2^64-1', word(32) + word(2**64 - 1), False),
        ('length-far', word(32) + word(2**64 - 2**32), False),
        ('length-past-end', word(32) + word(4) + b'abc', False),
        ('length-at-end', word(32) + word(4) + b'abcd', False),
        ('revert-error', bytes.fromhex('08c379a0') + encode(['string'], ['refused']), True),
        ('revert-empty', b'', True),
    ]
    return rows


def transactions_for(count, seed, target, sources):
    rng = random.Random(seed)
    calls = []
    pool = [*sources, EMPTY]

    def add(signature, types=(), values=()):
        index = len(calls)
        data = keccak(text=signature)[:4] + encode(list(types), list(values))
        calls.append({'id': str(index), 'function': signature[:signature.index('(')],
                      'sender': SENDER, 'target': target, 'data': '0x' + data.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(sources) + 2 + index, 'args': list(values)})

    good = sources[0]
    for source in pool:
        for second in (good, source):
            add('setSources(address,address)', ['address', 'address'], [source, second])
            add('relabel()')
            add('readLabel()')
            add('pair()')
            add('readLabel()')
        add('setSources(address,address)', ['address', 'address'], [good, source])
        add('pair()')
        add('setSources(address,address)', ['address', 'address'], [source, good])
        add('retag()')
        add('readLabel()')
        add('readTag()')
        add('hashBlob(uint256)', ['uint256'], [len(calls)])
        add('joinBlob()')
        add('readState()')
    while len(calls) < count:
        choice = rng.randrange(6)
        if choice == 0:
            add('setSources(address,address)', ['address', 'address'], [rng.choice(pool), rng.choice(pool)])
        elif choice == 1:
            add('relabel()')
        elif choice == 2:
            add('pair()')
        elif choice == 3:
            add('retag()')
        elif choice == 4:
            add(rng.choice(['hashBlob(uint256)', 'joinBlob()']),
                *((['uint256'], [rng.getrandbits(64)]) if rng.randrange(2) else ()))
        else:
            add(rng.choice(['readLabel()', 'readTag()', 'readState()']))
    return calls


def pin(calls, rows, sources):
    """solc's answer for `relabel()` after `setSources(s, _)`, per responder kind."""
    names = {source: name for source, (name, _, _) in zip(sources, responders())}
    panic41 = '0x4e487b71' + format(0x41, '064x')
    expect = {'short': 'ok', 'long': 'ok', 'empty': 'ok', 'word': 'ok', 'trailing': 'ok',
              'offset64': 'ok', 'unaligned': 'ok', 'dirty': 'ok', 'length-at-end': 'ok',
              'short-data': '0x', 'no-data': '0x', 'offset-2^64': '0x', 'offset-2^64-1': '0x',
              'offset-at-end': '0x', 'length-far': '0x', 'length-past-end': '0x',
              'length-2^64': panic41, 'length-2^64-1': panic41,
              'revert-error': '0x08c379a0' + encode(['string'], ['refused']).hex(), 'revert-empty': '0x'}
    current = None
    checked = set()
    for tx, row in zip(calls, rows):
        if tx['function'] == 'setSources':
            current = names.get(tx['args'][0], 'no-code')
        elif tx['function'] == 'relabel' and current in expect:
            want = expect[current]
            if want == 'ok':
                ok = row['status'] == 'ok'
            else:
                ok = row['status'] == 'revert' and row['data'] == want
            if not ok:
                raise HarnessError(f'transaction {tx["id"]}: solc answered {row} for {current}, expected {want}')
            checked.add(current)
    if checked != set(expect):
        raise HarnessError(f'responders without a pinned relabel: {sorted(set(expect) - checked)}')


def campaign(directory, transactions, seed, shrink_attempts, solc_version, negative_control=False):
    directory = Path(directory).resolve()
    contracts, source_code, compiled_code, functions, source, driver = compile_routes(
        directory, FIXTURE, DRIVER, CONTRACT, solc_version, MUTANT if negative_control else None)
    responder_code = contracts[RESPONDER]['evm']['bytecode']['object']
    helpers = ['0x' + responder_code + encode(['bytes', 'bool'], [reply, fails]).hex()
               for _, reply, fails in responders()]
    sources = [address(i + 1) for i in range(len(helpers))]
    calls = transactions_for(transactions, seed, address(0), sources)
    report = {'seed': seed, 'solc': solc_version, 'functions': functions, 'sources': sources,
              'sourceSha256': digest(source), 'driverSha256': digest(driver.read_text())}
    code, report = replay(directory, calls, source_code, compiled_code, helpers, shrink_attempts,
                          negative_control, report)
    if not negative_control and not code:
        pin(calls, report['observations']['source'], sources)
    return code, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=400)
    parser.add_argument('--seed', type=int, default=4107)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-string-return-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts, args.solc,
                       args.negative_control)
    if args.negative_control:
        if not code:
            raise SystemExit(f'interface string return negative control did not diverge: {output}')
        print(f'interface string return negative control diverges ({args.solc}): {output}')
        return 0
    if code:
        raise SystemExit(f'interface string return divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'solc': args.solc,
        'scope': 'typed view call returning string/bytes in concat / encodePacked: source EVM / compiled model'})
    print(f'interface string return A/C agree ({args.solc}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
