"""Stateful A/B/C differential check for dynamic memory structs with scalar-array
fields and external view interface staticcalls returning `T[] memory`.

Replays `ScalarArrayStructAndArrayStaticCallSequence.sol` across source EVM
(`solc`), Denote (imported `CompilationModel`), and compiled model (Verity Yul ->
`solc` -> EVM) under solc 0.8.34 via-IR and legacy (`--legacy`):

* dynamic memory structs with `address[]` / `uint256[]` members: constructor
  argument, field passed to an internal `T[] memory` helper, in-place scalar
  field mutation, whole-struct helper return, named/fallthrough roots, zero-init
  (`0x60`), `delete s.arr` (`0x60`), and `lowerEncodedMem` struct return;
* typed external `view` interface staticcalls returning `address[] memory` or
  `bytes4[] memory` (root return and local declaration) against
  `FourWordStaticOracle` responses: 0 / 1 / 2 elements, nonstandard head
  offsets, short and truncated returndata, `Panic(0x41)` length and
  free-pointer allocation limits, dirty upper-bit `address` elements, dirty low
  28-byte `bytes4` elements, trailing bytes, revert forwarding, calldata folding
  and a code-less account.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import re
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/ScalarArrayStructAndArrayStaticCallSequence.sol')
ORACLE = Path('Contracts/SolidityImportSmoke/FourWordStaticOracle.sol')
CONTRACT = 'ScalarArrayStructAndArrayStaticCallFixture'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
WORD = (1 << 256) - 1
EMPTY = '0x' + '00' * 19 + '77'
A1 = 0x00000000000000000000000000000000000000a1
A2 = 0x00000000000000000000000000000000000000b2
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}

# (word0, word1, word2, word3, failed, response length, mask). Response bytes
# are the four big-endian words sliced to `length`, with word3 XORed by
# calldataFold & mask.
ORACLES = [
    (32, 0, 0, 0, False, 64, 0),                        # empty address[]
    (32, 1, A1, 0, False, 96, 0),                       # one element
    (32, 2, A1, A2, False, 128, 0),                     # two elements
    (32, 2, A1, A2, False, 128, WORD),                  # calldata-folded word3
    (64, 123, 1, A1, False, 128, 0),                    # nonstandard head offset accepted
    (0, 999, A1, A2, False, 128, 0),                    # offset 0: length word 0 -> empty
    (32, 1, A1, 0, False, 0, 0),                        # empty success returndata
    (32, 1, A1, 0, False, 31, 0),                       # short head word
    (32, 1, A1, 0, False, 32, 0),                       # head only: length missing
    (32, 1, A1, 0, False, 64, 0),                       # length without payload
    (32, 1, A1, 0, False, 95, 0),                       # last payload byte missing
    (1 << 64, 1, A1, 0, False, 128, 0),                 # head offset > 2^64-1
    (32, 1 << 64, A1, 0, False, 128, 0),                # length > 2^64-1: Panic(0x41)
    (32, 1, (1 << 160) | A1, 0, False, 96, 0),          # dirty upper 96 address bits
    (32, 1, (1 << 255) | A1, 0, False, 96, 0),          # dirty top address bit
    (32, 2, A1, A2, False, 129, 0),                     # trailing bytes ignored
    (0xDEADBEEF << 224, 0, 0, 0, True, 4, 0),           # revert forwarding (4 bytes)
    (0, 0, 0, 0, True, 0, 0),                           # empty revert forwarding
    (32, 1, A1, 0, True, 96, 0),                        # 96-byte revert forwarding
    (32, 1 << 59, A1, 0, False, 128, 0),                # free-pointer overflow: Panic(0x41)
    (32, 1, 0x12345678 << 224, 0, False, 96, 0),        # bytes4[] one valid element
    (32, 1, (0x12345678 << 224) | 1, 0, False, 96, 0),  # bytes4[] dirty low 28 bytes
    (32, 2, 0x11223344 << 224, 0x55667788 << 224, False, 128, 0),  # bytes4[] two elements
]

FUNCTIONS = (
    ('constructAndPass', 'constructAndPass(uint256,uint256,address)',
     'constructAndPass(uint256,uint256,address)'),
    ('namedReturn', 'namedReturn(uint256,uint256,address)',
     'namedReturn(uint256,uint256,address)'),
    ('fallthroughReturn', 'fallthroughReturn(uint256,uint256,address)',
     'fallthroughReturn(uint256,uint256,address)'),
    ('boxesReturn', 'boxesReturn(uint256,uint256,address)',
     'boxesReturn(uint256,uint256,address)'),
    ('uintArrayStruct', 'uintArrayStruct(uint256,uint256)',
     'uintArrayStruct(uint256,uint256)'),
    ('uintNamedReturn', 'uintNamedReturn(uint256,uint256)',
     'uintNamedReturn(uint256,uint256)'),
    ('readDirect', 'readDirect(address,address)', 'readDirect(address,address)'),
    ('readBytes4', 'readBytes4(address,address)', 'readBytes4(address,address)'),
    ('readSummary', 'readSummary(address,address)', 'readSummary(address,address)'),
)
ABI_SIG_BY_NAME = {name: abi_sig for name, _, abi_sig in FUNCTIONS}
MINIMUM_TRANSACTIONS = 64


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def word_bytes(value):
    words = [int(v, 16) if isinstance(v, str) else int(v) for v in value]
    return [w & WORD for w in words]


def transactions_for(count, seed, caller, accounts):
    rng = random.Random(seed)
    targets = [*accounts, EMPTY]
    calls = []
    checks = []

    def add(name, values, kind=None, expected=None):
        words = word_bytes(values)
        sel_hex = identifiers[ABI_SIG_BY_NAME[name]]
        data_hex = '0x' + sel_hex + ''.join(f'{w:064x}' for w in words)
        idx = len(calls)
        calls.append({
            'id': str(idx),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': caller,
            'data': data_hex,
            'value': '0x0',
            'timestamp': 1000000100 + idx,
            'blockNumber': len(accounts) + 2 + idx,
        })
        if kind is not None:
            checks.append((str(idx), kind, expected))

    # Deterministic struct coverage: empty, one, multi-element; zero / nonzero needle.
    for n, tag, needle in [(0, 0, 0), (1, 5, A1), (2, 7, A1), (3, 9, A2), (4, 11, 0)]:
        add('constructAndPass', [n, tag, needle])
    for n, tag, first in [(0, 0, 0), (1, 3, A1), (2, 8, A2), (3, 13, A1)]:
        add('namedReturn', [n, tag, first])
        add('fallthroughReturn', [n, tag, first])
        add('boxesReturn', [n, tag, first])
    for n, x in [(0, 0), (1, 4), (3, 10), (5, WORD)]:
        add('uintArrayStruct', [n, x])
        add('uintNamedReturn', [n, x])
    # Every oracle response for direct array root returns, a local declaration
    # with two staticcalls, and a `bytes4[]` root return, plus a code-less account.
    for target in targets:
        add('readDirect', [target, A2])
        add('readBytes4', [target, A2])
        add('readSummary', [target, A2])
    # Pin every oracle response's observed outcome on the source route.
    def abi_array(values):
        return '0x' + f'{32:064x}{len(values):064x}' + ''.join(f'{v:064x}' for v in values)
    for index, target in enumerate(targets):
        if index == len(ORACLES):
            add('readDirect', [target, A1], 'revert_empty', '')
            continue
        if index in (0, 5):
            add('readDirect', [target, A1], 'ok_bytes', abi_array([]))
        elif index in (1, 4):
            add('readDirect', [target, A1], 'ok_bytes', abi_array([A1]))
        elif index in (2, 15):
            add('readDirect', [target, A1], 'ok_bytes', abi_array([A1, A2]))
        elif index == 3:
            add('readDirect', [target, A1], 'ok_prefix',
                '0x' + f'{32:064x}{2:064x}{A1:064x}')
        elif index in (12, 19):
            add('readDirect', [target, A1], 'revert_hex',
                '0x4e487b71' + f'{0x41:064x}')
        elif index == 16:
            add('readDirect', [target, A1], 'revert_hex', '0xdeadbeef')
        elif index == 18:
            add('readDirect', [target, A1], 'revert_hex',
                '0x' + f'{32:064x}{1:064x}{A1:064x}')
        else:
            add('readDirect', [target, A1], 'revert_empty', '')
    # Pin `bytes4[]` decoding: empty valid, one/two valid elements, dirty low
    # 28 bytes rejecting, and the allocation-limit Panic(0x41).
    for index, kind, expected in [
        (0, 'ok_bytes', abi_array([])),
        (19, 'revert_hex', '0x4e487b71' + f'{0x41:064x}'),
        (20, 'ok_bytes', abi_array([0x12345678 << 224])),
        (21, 'revert_empty', ''),
        (22, 'ok_bytes', abi_array([0x11223344 << 224, 0x55667788 << 224])),
    ]:
        add('readBytes4', [targets[index], A1], kind, expected)

    while len(calls) < count:
        choice = rng.randrange(10)
        if choice == 0:
            add('constructAndPass',
                [rng.randrange(0, 6), rng.getrandbits(64), rng.choice([0, A1, A2])])
        elif choice == 1:
            add('namedReturn',
                [rng.randrange(0, 6), rng.getrandbits(64), rng.choice([0, A1, A2])])
        elif choice == 2:
            add('fallthroughReturn',
                [rng.randrange(0, 6), rng.getrandbits(64), rng.choice([0, A1, A2])])
        elif choice == 3:
            add('boxesReturn',
                [rng.randrange(0, 6), rng.getrandbits(64), rng.choice([0, A1, A2])])
        elif choice == 4:
            add('uintArrayStruct', [rng.randrange(0, 6), rng.getrandbits(32)])
        elif choice == 5:
            add('uintNamedReturn', [rng.randrange(0, 6), rng.getrandbits(32)])
        elif choice in (6, 7):
            add('readDirect', [rng.choice(targets), rng.choice([0, A1, A2, SENDER])])
        elif choice == 8:
            add('readBytes4', [rng.choice(targets), rng.choice([0, A1, A2, SENDER])])
        else:
            add('readSummary', [rng.choice(targets), rng.choice([0, A1, A2, SENDER])])
    return calls, checks


def verify_non_vacuous(report, checks):
    rows = {row['id']: row for row in report['observations']['source']}
    statuses = {row['status'] for row in rows.values()}
    if statuses != {'ok', 'revert'}:
        raise HarnessError(f'campaign must exercise both ok and revert calls, got {statuses}')
    for ident, kind, expected in checks:
        row = rows[ident]
        if kind == 'ok_bytes':
            if row['status'] != 'ok' or row['data'].lower() != expected:
                raise HarnessError(f'tx {ident}: expected ok {expected}, got {row}')
        elif kind == 'ok_prefix':
            if row['status'] != 'ok' or not row['data'].lower().startswith(expected):
                raise HarnessError(f'tx {ident}: expected ok prefix {expected}, got {row}')
        elif kind == 'revert_empty':
            if row['status'] != 'revert' or row['data'].lower() not in ('0x', ''):
                raise HarnessError(f'tx {ident}: expected empty revert, got {row}')
        elif kind == 'revert_hex':
            if row['status'] != 'revert' or row['data'].lower() != expected:
                raise HarnessError(f'tx {ident}: expected revert {expected}, got {row}')


def render_driver(directory, via_ir):
    via_lit = 'true' if via_ir else 'false'
    fn_lines = '\n'.join(f'  function {lean_sig}' for _, lean_sig, _ in FUNCTIONS)
    driver = directory / 'Driver.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace CustomScalarArrayStructAndArrayStaticCallModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ evmVersion := "osaka", viaIR := {via_lit}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CONTRACT}
{fn_lines}
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end CustomScalarArrayStructAndArrayStaticCallModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        CustomScalarArrayStructAndArrayStaticCallModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        CustomScalarArrayStructAndArrayStaticCallModel.model
        CustomScalarArrayStructAndArrayStaticCallModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
''')
    return driver


def campaign(directory, transactions, seed, shrink_attempts, legacy):
    global identifiers
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    via_ir = not legacy

    source = FIXTURE.read_text()
    (directory / 'Sequence.sol').write_text(source)
    driver = render_driver(directory, via_ir)
    oracle_source = (WORKSPACE / ORACLE).read_text()

    settings = {**SETTINGS, 'viaIR': via_ir,
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, ORACLE.name: {'content': oracle_source}},
        'settings': settings,
    }, directory, directory / 'solc')['contracts']
    identifiers = compiled['Sequence.sol'][CONTRACT]['evm']['methodIdentifiers']
    signatures = [abi_sig for _, _, abi_sig in FUNCTIONS]
    write_json(directory / 'selectors.json', [int(identifiers[sig], 16) for sig in signatures])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], cwd=WORKSPACE, timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc')['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + compiled['Sequence.sol'][CONTRACT]['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    mock = compiled[ORACLE.name]['FourWordStaticOracle']['evm']['bytecode']['object']

    caller = address(0)
    accounts = [address(i + 1) for i in range(len(ORACLES))]
    oracles = ['0x' + mock + encode(
        ['uint256', 'uint256', 'uint256', 'uint256', 'bool', 'uint256', 'uint256'],
        list(p)).hex() for p in ORACLES]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(),
                '0x' + int(value).to_bytes(32, 'big').hex())
               for account, parameters in zip(accounts, ORACLES, strict=True)
               for slot, value in enumerate(parameters)]
    calls, checks = transactions_for(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    environment = {
        'program': 'four-word-static-oracle-v1',
        'accounts': [str(int(a, 16)) for a in accounts],
        'emptyAccounts': [str(int(EMPTY, 16))],
        'gas': '1000000',
    }
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *oracles], initial),
        'model': Denote(directory / 'B', driver, caller, initial, byte_call_environment=environment),
        'compiled': EVM(directory / 'C', [caller_c, *oracles], initial),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
        'seed': seed,
        'legacy': legacy,
        'oracles': [[str(v) for v in p] for p in ORACLES],
        'empty': EMPTY,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    if result['divergences']:
        reduced = shrink_sequence(
            calls,
            lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts,
        )
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    verify_non_vacuous(report, checks)
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=96)
    parser.add_argument('--seed', type=int, default=2680)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every shape and oracle')
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='scalar-array-struct-array-static-call-',
                                    dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts,
                       args.legacy)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if code:
        raise SystemExit(
            f'scalar-array struct / array staticcall divergence ({pipeline}): {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'pipeline': pipeline,
        'scope': 'dynamic memory struct scalar-array fields and view interface array '
                 'staticcalls: source EVM / Denote / compiled model',
    })
    print(f'scalar-array struct / array staticcall A/B/C agree ({pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
