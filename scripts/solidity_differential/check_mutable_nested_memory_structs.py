"""Stateful A/B/C differential check for mutable & nested memory structs and nested reverting guards.

Replays `MutableNestedMemoryStructs.sol` across source EVM (`solc`), Denote (imported
`CompilationModel`), and compiled model (Verity Yul -> `solc` -> EVM) across pinned `solc 0.8.34`
and `solc 0.8.38` on both `via-IR` and `legacy` pipelines (`Refs #3045`, `Refs #2736`):

* in-place member writes through `memory` struct parameters in inlined helpers (compound `|=`,
  `+=`, `-=`, destructuring tuple writes `(span.originA, span.originB) = ...`, self-swaps
  `(cfg.alpha, cfg.beta) = ...`, nested sub-struct writes `ctx.cfg.alpha += ...`,
  `calldata -> memory` copy isolation, and aliased duplicate parameters `_doubleAliasSpan(d, d)`);
* returning `memory` structs containing nested static struct members (`openFrame`,
  `_buildSignedOutcome`, `_openFrameWithTag`);
* uninitialized local declarations of nested `memory` structs (`StepOutcome memory zeroed;`
  zero-initializing `uint256`, `int256`, `int128`, `bool`, and `enum` fields recursively);
* nested reverting `if` guards inside `unchecked` / `if` / `{ ... }` blocks in value-returning
  helpers falling through on the non-reverting arm, wrapping inside `unchecked`, and rolling back
  on `Panic(0x11)` or `GuardHalted(code)` when triggered.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/MutableNestedMemoryStructs.sol')
CONTRACT = 'MutableNestedMemoryStructsExample'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
DEPLOYED_CONTRACT = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
MASK256 = (1 << 256) - 1
MAX_UINT256 = MASK256
MIN_INT256 = -(1 << 255)
PANIC_OVERFLOW = '0x4e487b71' + f'{0x11:064x}'
GUARD_HALTED_60 = '0xd4f1f4ad' + f'{60:064x}'
SPAN_DELTA_22_27 = '0x657a9105' + f'{22:064x}{27:064x}'

COMPILERS = {
    '0.8.34': ('solc-0.8.34', '0.8.34+commit.80d5c536'),
    '0.8.38': ('solc-0.8.38', '0.8.38+commit.1835d247'),
}

# (function_name, lean_signature, abi_signature)
FUNCTIONS = (
    ('applySpanAndFrame', 'applySpanAndFrame(uint256,uint256)',
     'applySpanAndFrame(uint256,uint256)'),
    ('applyZeroedOutcome', 'applyZeroedOutcome(uint256,int128,uint256)',
     'applyZeroedOutcome(uint256,int128,uint256)'),
    ('applyCalldataAndAlias', 'applyCalldataAndAlias(SpanBounds,uint256)',
     'applyCalldataAndAlias((uint256,int256),uint256)'),
    ('applyGuardedUpdate', 'applyGuardedUpdate(uint256,uint256,uint256)',
     'applyGuardedUpdate(uint256,uint256,uint256)'),
    ('applyTupleAndAliasCorners', 'applyTupleAndAliasCorners(uint256,uint256,uint256)',
     'applyTupleAndAliasCorners(uint256,uint256,uint256)'),
    ('readInlineSpanPair', 'readInlineSpanPair(uint256)', 'readInlineSpanPair(uint256)'),
    ('applyMappedArrayOuterKeyCorners', 'applyMappedArrayOuterKeyCorners(uint256)',
     'applyMappedArrayOuterKeyCorners(uint256)'),
    ('readSummary', 'readSummary()', 'readSummary()'),
)
ABI_SIG_BY_NAME = {name: abi_sig for name, _, abi_sig in FUNCTIONS}

MINIMUM_TRANSACTIONS = 41


def solc_binary(name):
    for root in (ROOT, WORKSPACE):
        candidate = root / '.lake/solidity-import' / name
        if candidate.exists():
            return candidate
    if name == 'solc-0.8.34' and SOLC.exists():
        return SOLC
    raise HarnessError(f'missing pinned solc binary {name}; run python3 scripts/setup_solc_import.py --all')


def to_word(val):
    if isinstance(val, bool):
        return 1 if val else 0
    return int(val) & MASK256


def transactions_for(count, seed, contract, identifiers):
    rng = random.Random(seed)
    calls = []
    checks = []

    def add(name, values, check=None):
        sel_hex = identifiers[ABI_SIG_BY_NAME[name]]
        words = [to_word(v) for v in values]
        data_hex = '0x' + sel_hex + ''.join(f'{w:064x}' for w in words)
        idx = len(calls)
        calls.append({
            'id': str(idx),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': contract,
            'data': data_hex,
            'value': '0x0',
            'timestamp': 1000000100 + idx,
            'blockNumber': 2 + idx,
        })
        if check is not None:
            checks.append((str(idx), check))

    # 1. Mutable struct params, tuple destructuring, self-swap, `openFrame`, `|=`, and L-to-R args.
    add('applySpanAndFrame', [0, 0], ('ok',))
    add('applySpanAndFrame', [17, 0x00ff], ('ok',))
    add('applySpanAndFrame', [42, 0x1234], ('ok',))
    add('applySpanAndFrame', [96, 0xdead], ('ok',))
    add('readSummary', [], ('ok',))

    # 2. Uninitialized nested `StepOutcome` (`int256`, `int128`, `bool`, `enum`) + helper returns.
    add('applyZeroedOutcome', [0, 0, 0], ('ok_word', 0))
    add('applyZeroedOutcome', [15, -7, 1], ('ok_word', (-9) & MASK256))
    add('applyZeroedOutcome', [2, 19, 3], ('ok',))
    add('applyZeroedOutcome', [33, -(1 << 40), 0x2a], ('ok',))
    add('applyZeroedOutcome', [44, (1 << 40) - 1, 0x55], ('ok',))
    # Dirty `int128` word (`+2^127` > `type(int128).max`): root ABI decode reverts with empty data.
    add('applyZeroedOutcome', [5, 1 << 127, 0], ('empty_revert',))
    add('readSummary', [], ('ok',))

    # 3. `calldata -> memory` copy isolation, `_doubleAliasSpan(d, d)`, and `freshCtx.cfg` writes.
    add('applyCalldataAndAlias', [10, -20, 7], ('ok_word', 81))
    add('applyCalldataAndAlias', [0, 0, 0], ('ok',))
    add('applyCalldataAndAlias', [999, 450, 123], ('ok',))
    add('applyCalldataAndAlias', [5000, -875, 19], ('ok',))
    # Overflow / underflow inside `_mutateSpanCopy` rolls back cleanly with `Panic(0x11)`.
    add('applyCalldataAndAlias', [MAX_UINT256, 5, 3], ('panic11',))
    add('applyCalldataAndAlias', [10, MIN_INT256, 3], ('panic11',))
    add('readSummary', [], ('ok',))

    # 4. Part 4 nested reverting guards (`unchecked` / `if` / `{ ... }`) in value-returning helpers.
    add('applyGuardedUpdate', [30, 40, 0], ('ok_word', 211))
    add('applyGuardedUpdate', [80, 90, 0], ('ok_word', 511))
    add('applyGuardedUpdate', [40, 60, 1], ('ok_word', 291))
    add('applyGuardedUpdate', [MAX_UINT256, 5, 1], ('ok_word', 561))
    add('applyGuardedUpdate', [41, 60, 1], ('panic11',))
    add('applyGuardedUpdate', [90, 30, 2], ('ok',))
    add('applyGuardedUpdate', [90, 30, 4], ('ok',))
    add('applyGuardedUpdate', [30, 90, 6], ('ok',))
    add('applyGuardedUpdate', [90, 30, 6], ('guard_halted_60',))
    add('applyGuardedUpdate', [120, 70, 8], ('ok',))
    add('applyGuardedUpdate', [120, 90, 8], ('panic11',))
    add('applyGuardedUpdate', [50, 50, 15], ('ok',))
    add('readSummary', [], ('ok',))

    # 5. Duplicate `.mem` tuple targets, multi-return + root tuple `(s.a, _bump(s))`, custom-error
    #    sibling snapshot `SpanDelta(s.a, _bump(s))`, struct-event indexed topic snapshot
    #    `SpanLogged(tag, s.a, _bump(s))`, root inline-array `[s.a, _bump(s)]`, 3-level outer
    #    sub-struct rebind, and unaliased `byRef` while bound.
    add('applyTupleAndAliasCorners', [1, 2, 7], ('ok_words', [26, 29]))
    add('applyTupleAndAliasCorners', [0, 0, 0], ('ok_words', [19, 22]))
    add('applyTupleAndAliasCorners', [1, 9999, 7], ('span_delta_22_27',))
    add('readInlineSpanPair', [10], ('ok_words', [22, 25]))
    add('applyMappedArrayOuterKeyCorners', [0], ('ok_words', [111, 222, 333]))
    add('applyMappedArrayOuterKeyCorners', [9999], ('guard_halted_60',))
    add('readSummary', [], ('ok',))

    while len(calls) < count:
        choice = rng.randrange(13)
        if choice in (0, 1):
            add('applySpanAndFrame', [rng.randrange(0, 1 << 32), rng.randrange(0, 1 << 20)])
        elif choice in (2, 3):
            tilt = rng.choice([
                rng.randint(-5000, 5000),
                -(1 << 127),
                (1 << 127) - 1,
                0,
            ])
            add('applyZeroedOutcome', [rng.randrange(0, 500), tilt, rng.randrange(0, 256)])
        elif choice in (4, 5):
            orig_a = rng.randrange(0, 50_000)
            orig_b = rng.randint(-50_000, 50_000)
            add('applyCalldataAndAlias', [orig_a, orig_b, rng.randrange(0, 1000)])
        elif choice in (6, 7):
            add('applyGuardedUpdate', [
                rng.choice([rng.randrange(0, 160), MAX_UINT256]),
                rng.randrange(0, 160),
                rng.randrange(0, 16),
            ])
        elif choice in (8, 9):
            add('applyTupleAndAliasCorners', [
                rng.randrange(0, 1 << 32),
                rng.choice([rng.randrange(0, 1 << 16), 9999]),
                rng.randrange(0, 10_000),
            ])
        elif choice == 10:
            add('readInlineSpanPair', [rng.randrange(0, 50_000)])
        elif choice == 11:
            add('applyMappedArrayOuterKeyCorners', [rng.choice([rng.randrange(0, 20), 9999])])
        else:
            add('readSummary', [])
    return calls, checks


def verify_non_vacuous(rows_by_id, checks):
    statuses = {row['status'] for row in rows_by_id.values()}
    if statuses != {'ok', 'revert'}:
        raise HarnessError(f'campaign must exercise both ok and revert calls, got {statuses}')
    for ident, spec in checks:
        row = rows_by_id[ident]
        kind = spec[0]
        if kind == 'ok':
            if row['status'] != 'ok':
                raise HarnessError(f'tx {ident}: expected ok, got {row}')
        elif kind == 'ok_word':
            want = f'0x{spec[1]:064x}'
            if row['status'] != 'ok' or row['data'].lower() != want:
                raise HarnessError(f'tx {ident}: expected ok {want}, got {row}')
        elif kind == 'ok_words':
            want = '0x' + ''.join(f'{w:064x}' for w in spec[1])
            if row['status'] != 'ok' or row['data'].lower() != want:
                raise HarnessError(f'tx {ident}: expected ok {want}, got {row}')
        elif kind == 'panic11':
            if row['status'] != 'revert' or row['data'].lower() != PANIC_OVERFLOW:
                raise HarnessError(f'tx {ident}: expected Panic(0x11), got {row}')
        elif kind == 'guard_halted_60':
            if row['status'] != 'revert' or row['data'].lower() != GUARD_HALTED_60:
                raise HarnessError(f'tx {ident}: expected GuardHalted(60), got {row}')
        elif kind == 'span_delta_22_27':
            if row['status'] != 'revert' or row['data'].lower() != SPAN_DELTA_22_27:
                raise HarnessError(f'tx {ident}: expected SpanDelta(22, 27), got {row}')
        elif kind == 'empty_revert':
            if row['status'] != 'revert' or row['data'].lower() not in ('0x', ''):
                raise HarnessError(f'tx {ident}: expected empty ABI revert, got {row}')


def render_driver(directory, solc_commit, via_ir):
    via_lit = 'true' if via_ir else 'false'
    fn_lines = '\n'.join(f'  function {lean_sig}' for _, lean_sig, _ in FUNCTIONS)
    driver = directory / 'Driver.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace CustomMutableNestedMemoryStructsModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_commit}", evmVersion := "osaka", viaIR := {via_lit}, optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CONTRACT}
{fn_lines}
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end CustomMutableNestedMemoryStructsModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        CustomMutableNestedMemoryStructsModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        CustomMutableNestedMemoryStructsModel.model
        CustomMutableNestedMemoryStructsModel.oracle args
''')
    return driver


def campaign(directory, transactions, seed, shrink_attempts, solc_version, legacy, negative_control):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc_name, solc_commit = COMPILERS[solc_version]
    solc_bin = solc_binary(solc_name)
    via_ir = not legacy

    source = FIXTURE.read_text()
    (directory / 'Sequence.sol').write_text(source)
    driver = render_driver(directory, solc_commit, via_ir)

    evm_source = source
    if negative_control:
        evm_source = source.replace('ctx.flags |= mask;', 'ctx.flags |= 0;', 1)
        if evm_source == source:
            raise HarnessError('negative control anchor missing')

    settings = {
        'evmVersion': 'osaka',
        'viaIR': via_ir,
        'optimizer': {'enabled': True, 'runs': 466},
        'metadata': {'bytecodeHash': 'none'},
        'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
    }
    compiled = solc_compile(
        {'language': 'Solidity', 'sources': {'Sequence.sol': {'content': evm_source}},
         'settings': settings},
        directory, directory / 'solc', solc=solc_bin,
    )['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json',
               [int(identifiers[abi_sig], 16) for _, _, abi_sig in FUNCTIONS])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], cwd=WORKSPACE, timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc_bin)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    calls, checks = transactions_for(transactions, seed, DEPLOYED_CONTRACT, identifiers)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code], []),
        'model': Denote(directory / 'B', driver, DEPLOYED_CONTRACT, []),
        'compiled': EVM(directory / 'C', [compiled_code], []),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
        'seed': seed,
        'solc': solc_version,
        'legacy': legacy,
        'negativeControl': negative_control,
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
    if not negative_control:
        verify_non_vacuous({r['id']: r for r in result['observations']['source']}, checks)
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', '--cases', dest='transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=100)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every shape and guard')
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='mutable-nested-memory-structs-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    code, _ = campaign(output, args.transactions, args.seed, args.shrink_attempts,
                       args.solc, args.legacy, args.negative_control)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.negative_control:
        if not code:
            raise SystemExit(
                f'mutable nested memory structs negative control did not diverge: {output}')
        print(f'mutable nested memory structs negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'mutable nested memory structs divergence ({args.solc}, {pipeline}): {output}')
    write_json(output / 'summary.json', {
        'passed': True,
        'transactions': args.transactions,
        'seed': args.seed,
        'solc': args.solc,
        'pipeline': pipeline,
        'scope': 'mutable & nested memory structs and nested reverting guards: '
                 'source EVM / Denote / compiled model',
    })
    print(f'mutable nested memory structs A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
