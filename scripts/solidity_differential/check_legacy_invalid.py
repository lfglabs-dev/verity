"""Three-route Anvil A/B/C differential check and mutants for Solidity 0.7.6 INVALID (`0xfe`)."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from .anvil import SequenceAdapter as EVM
from .cases import keccak
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, WORKSPACE, HarnessError, command, solc_compile, write_json
from .mutations import release, snapshot
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/LegacyAssertInvalid.sol')
CONTRACT = 'LegacyAssertInvalid'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
FLOOR_SLOT = '0x' + '00' * 32
FLOOR_VALUE = 10
SIGNATURES = {
    'assertGe': ('assertGe(uint256,uint256)', ['uint256', 'uint256']),
    'helperAssert': ('helperAssert(uint256,uint256)', ['uint256', 'uint256']),
    'helperWriteAssert': ('helperWriteAssert(uint256)', ['uint256']),
    'requireThenAssert': ('requireThenAssert(uint256,uint256)', ['uint256', 'uint256']),
    'assertThenRequire': ('assertThenRequire(uint256,uint256)', ['uint256', 'uint256']),
    'viewAssert': ('viewAssert(uint256)', ['uint256']),
    'modifierAssert': ('modifierAssert(uint256)', ['uint256']),
    'modifierHelperAssert': ('modifierHelperAssert(uint256)', ['uint256']),
    'sideEffectAssert': ('sideEffectAssert(uint256)', ['uint256']),
    'shortCircuitOrAssert': ('shortCircuitOrAssert(bool,uint256)', ['bool', 'uint256']),
    'shortCircuitAndAssert': ('shortCircuitAndAssert(bool,uint256)', ['bool', 'uint256']),
}
DRIVER_TEMPLATE = '''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace LegacyInvalidDriver
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "LegacyAssertInvalid.sol"
  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul",
          viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs" }
  contract LegacyAssertInvalid
  function assertGe(uint256, uint256)
  function helperAssert(uint256, uint256)
  function helperWriteAssert(uint256)
  function requireThenAssert(uint256, uint256)
  function assertThenRequire(uint256, uint256)
  function viewAssert(uint256)
  function modifierAssert(uint256)
  function modifierHelperAssert(uint256)
  function sideEffectAssert(uint256)
  function shortCircuitOrAssert(bool, uint256)
  function shortCircuitAndAssert(bool, uint256)
end LegacyInvalidDriver

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        LegacyInvalidDriver.imported.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        LegacyInvalidDriver.imported.model
        Compiler.CompilationModel.SolidityImport.Differential.oracle args
'''
MUTANTS = {
    'import-legacy-assert-as-revert': (
        'Compiler/SolidityImport/Import.lean',
        '    return condition.pre.push (.ite condition.expr [] [.ecm Compiler.ECM.SolidityInvalid.module []])',
        '    return condition.pre.push (.ite condition.expr [] [.revertEmpty])',
        'runtime'),
    'ecm-solidity-invalid-as-revert': (
        'Verity/Core/Model/ECM.lean',
        '  | [] => pure [.exprStmt (.call "invalid" [])]',
        '  | [] => pure [.exprStmt (.call "revert" [.lit 0, .lit 0])]',
        'runtime'),
    'import-legacy-builtin-guard': (
        'Compiler/SolidityImport/Legacy.lean',
        'if id < 0 && id != -3 && !#[some "require", some "revert"].contains (optStr callee "name") then',
        'if id < 0 && id != -3 && id != -7 && !#[some "require", some "revert"].contains (optStr callee "name") then',
        'admission'),
}


class Divergence(HarnessError):
    """The routes disagree: a finding, not a tool failure."""


def _address_nonce0(sender: str) -> str:
    return '0x' + keccak(b'\xd6\x94' + bytes.fromhex(sender[2:]) + b'\x80')[-20:].hex()


def _calldata(function: str, args: list[int]) -> str:
    sig, _ = SIGNATURES[function]
    return '0x' + keccak(sig.encode())[:4].hex() + ''.join(format(a, '064x') for a in args)


def _transactions(count: int, seed: int, target: str) -> list[dict]:
    rng = random.Random(seed)
    calls = []

    def add(fn: str, args: list[int]) -> None:
        i = len(calls)
        calls.append({'id': f'tx-{i}', 'function': fn, 'args': args, 'sender': SENDER,
                      'target': target, 'data': _calldata(fn, args), 'value': '0x0',
                      'timestamp': 1000000100 + i, 'blockNumber': 2 + i})

    # Deterministic matrix covering ok, INVALID (0xfe), Error(string) (0xfd), empty REVERT (0xfd),
    # helper/modifier storage rollback, side-effecting assert conditions, and short-circuit conditions.
    for fn, args in (('assertGe', [5, 3]), ('assertGe', [2, 3]), ('helperAssert', [(1 << 256) - 1, 5]),
                     ('helperAssert', [1, 2]), ('helperWriteAssert', [5]), ('helperWriteAssert', [14]),
                     ('requireThenAssert', [0, 0]), ('requireThenAssert', [2, 5]),
                     ('requireThenAssert', [7, 4]), ('assertThenRequire', [1, 2]),
                     ('assertThenRequire', [2, 0]), ('assertThenRequire', [2, 3]),
                     ('viewAssert', [9]), ('viewAssert', [15]),
                     ('modifierAssert', [0]), ('modifierAssert', [5]), ('modifierAssert', [12]),
                     ('modifierHelperAssert', [4]), ('modifierHelperAssert', [15]),
                     ('sideEffectAssert', [3]), ('sideEffectAssert', [16]),
                     ('shortCircuitOrAssert', [1, 3]), ('shortCircuitOrAssert', [0, 3]),
                     ('shortCircuitOrAssert', [0, 17]), ('shortCircuitAndAssert', [0, 18]),
                     ('shortCircuitAndAssert', [1, 3]), ('shortCircuitAndAssert', [1, 18])):
        add(fn, args)
    edge = [0, 1, 2, 9, 10, 11, (1 << 256) - 1]
    while len(calls) < count:
        fn = rng.choice(sorted(SIGNATURES))
        types = SIGNATURES[fn][1]
        args = [
            rng.randrange(0, 2) if ty == 'bool'
            else (rng.choice(edge) if rng.randrange(2) == 0 else rng.randrange(0, 32))
            for ty in types
        ]
        add(fn, args)
    return calls


def compile_routes(directory: Path) -> dict:
    driver = directory / 'Driver.lean'
    driver.write_text(DRIVER_TEMPLATE)
    solc076 = WORKSPACE / '.lake/solidity-import/solc-0.7.6'
    src = (ROOT / FIXTURE).read_text()
    compiled = solc_compile({
        'language': 'Solidity', 'sources': {FIXTURE.name: {'content': src}},
        'settings': {'evmVersion': 'istanbul',
                     'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc076', solc=solc076)['contracts'][FIXTURE.name][CONTRACT]
    ids = compiled['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(ids[sig], 16) for sig, _ in SIGNATURES.values()])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    yul = (directory / 'model.yul').read_text()
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': yul}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=SOLC)['contracts']['Model.yul']
    return {'driver': driver, 'source': '0x' + compiled['evm']['bytecode']['object'],
            'compiled': '0x' + next(iter(generated.values()))['evm']['bytecode']['object']}


def run_campaign(output: Path, count: int = 36, seed: int = 7601, shrink_attempts: int = 40) -> dict:
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    routes = compile_routes(output)
    target = _address_nonce0(SENDER)
    init_storage = [(target, FLOOR_SLOT, '0x' + format(FLOOR_VALUE, '064x'))]
    calls = _transactions(count, seed, target)
    write_json(output / 'transactions.json', calls)
    adapters = {
        'source': EVM(output / 'route-A', [routes['source']], initial_storage=init_storage, allow_invalid=True),
        'model': Denote(output / 'route-B', routes['driver'], target, initial_storage=init_storage),
        'compiled': EVM(output / 'route-C', [routes['compiled']], initial_storage=init_storage, allow_invalid=True),
    }
    result = replay_three_routes(calls, adapters)
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(output / 'divergence.json', {'reduced': reduced, 'result': result})
        raise Divergence(f'legacy INVALID divergence: {output / "divergence.json"}')
    statuses = {row['status'] for row in result['observations']['source']}
    if statuses != {'ok', 'revert', 'invalid'}:
        raise HarnessError(f'expected ok, revert, and invalid observations; got {sorted(statuses)}')
    summary = {'transactions': len(calls), 'statuses': sorted(statuses), 'divergences': []}
    write_json(output / 'summary.json', summary)
    return summary


def _check_gasleft_rejection(directory: Path, output: Path) -> tuple[int, str]:
    output.mkdir(parents=True, exist_ok=True)
    probe = output / 'reject-gasLeft.lean'
    probe.write_text(
        'import Compiler.SolidityImport.Import\n'
        'solidity_import rejected from "Contracts/SolidityImportSmoke" entry "LegacyArithmetic.sol"\n'
        '  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul", '
        'viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs" }\n'
        '  contract LegacyArithmetic\n  function gasLeft(uint256, uint256)\n')
    proc = subprocess.run(['lake', 'env', 'lean', str(probe)], cwd=directory, text=True,
                          capture_output=True, timeout=300)
    log = proc.stdout + proc.stderr
    probe.with_suffix('.log').write_text(log)
    return proc.returncode, log


def mutation_campaign(output: Path, selected: list[str] | None = None) -> dict:
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    env = dict(os.environ)
    for name in selected or list(MUTANTS):
        relative, before, after, kind = MUTANTS[name]
        directory = output / name
        snapshot(directory)
        try:
            modules = ['Compiler.SolidityImport.Import', 'Compiler.SolidityImport.Differential',
                       'Compiler.SolidityImport.SequenceRunner', 'Compiler.Codegen', 'Compiler.Yul.PrettyPrint']
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'baseline-build.log')
            env['PYTHONPATH'] = str(directory / 'scripts')
            if kind == 'runtime':
                base = subprocess.run([sys.executable, '-m', 'solidity_differential.check_legacy_invalid',
                                       '--transactions', '12', '--output', str(directory / '.lake/baseline')],
                                      cwd=directory, env=env, text=True, capture_output=True, timeout=1800)
                (directory / 'baseline.log').write_text(base.stdout + base.stderr)
                if base.returncode != 0 or not (directory / '.lake/baseline/summary.json').exists():
                    raise HarnessError(f'{name}: unmodified positive control failed')
            else:
                code, log = _check_gasleft_rejection(directory, directory / '.lake/baseline-reject')
                if code == 0 or 'Solidity 0.7.6 builtin call is outside the scalar slice' not in log:
                    raise HarnessError(f'{name}: unmodified rejection control failed: {log[-1000:]}')
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique anchor in {relative}')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'build.log')
            if kind == 'runtime':
                mut_out = directory / '.lake/mutated'
                mut = subprocess.run([sys.executable, '-m', 'solidity_differential.check_legacy_invalid',
                                      '--transactions', '12', '--output', str(mut_out)],
                                     cwd=directory, env=env, text=True, capture_output=True, timeout=1800)
                (directory / 'mutated.log').write_text(mut.stdout + mut.stderr)
                if mut.returncode != 1 or not (mut_out / 'divergence.json').exists():
                    raise HarnessError(f'{name}: mutation survived or errored (exit {mut.returncode})')
                entry = {'divergence': json.loads((mut_out / 'divergence.json').read_text())}
            else:
                code, log = _check_gasleft_rejection(directory, directory / '.lake/mutated-reject')
                bypassed = (code == 0) or (
                    'Solidity 0.7.6 builtin call is outside the scalar slice' not in log
                    and 'builtin call is outside this slice' in log
                )
                if not bypassed:
                    raise HarnessError(
                        f'{name}: guard removal did not reach downstream builtin rejection: {log[-1000:]}'
                    )
                entry = {'kind': 'unsupported-admission', 'case': 'gasLeft'}
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True,
                        'baselinePassed': True, 'path': relative, **entry})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected', flush=True)
    return {'mutants': reports, 'divergences': []}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--transactions', type=int, default=36)
    parser.add_argument('--seed', type=int, default=7601)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--mutate', action='store_true')
    parser.add_argument('--only')
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='legacy-invalid-', dir='.lake')).resolve())
    try:
        if args.mutate or args.only:
            selected = [args.only] if args.only else list(MUTANTS)
            res = mutation_campaign(output, selected)
            write_json(output / 'complete.json', {'exit': 0, 'selected': selected, 'results': res['mutants']})
            print(output)
            return 0
        summary = run_campaign(output, args.transactions, args.seed, args.shrink_attempts)
        print(f"legacy-invalid A/B/C PASS: {summary['transactions']} transactions "
              f"({', '.join(summary['statuses'])}) ({output})")
        return 0
    except Divergence as error:
        print(f'DIVERGENCE: {error}', file=sys.stderr)
        return 1
    except (HarnessError, subprocess.TimeoutExpired, ValueError, KeyError, OSError) as error:
        print(f'HARNESS ERROR: {error}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
