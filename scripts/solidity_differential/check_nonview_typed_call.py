"""State-changing typed interface calls with return values: source EVM, Denote and compiled model.

`NonviewTypedCallSequence.sol` (#2842) makes `nonpayable` typed interface calls in the shapes the
importer admits beyond the one-parameter callback: a parameterless call returning one word
(`zeroParam`), a discarded word and a discarded `bool` (`ignoredWord`, `ignoredBool`), one `address`
word (`ownerWord`), a compound assignment and a mapping write keyed by storage (`compound`,
`mappingKey`), a two-word static return `(uint256, address)` (`multiWord`) and a conditional whose
arms are that call and a `view` call (`conditional`). Every entry point reads or writes `total`
(also as a mapping key) after the call.
It runs in four cells, solc 0.8.34 and 0.8.38 (only the exact `pragma solidity 0.8.34;` line of
the fixture and of the hook is rewritten for 0.8.38), each via-IR and legacy, as a stateful A/B/C
campaign: solc's bytecode on Anvil (A), the imported model in Denote (B) and the model compiled to
Yul on Anvil (C).

Callees: an account without code, the sender EOA, and `ReentrantCallbackHook.sol` accounts
(`reentrant-callback-v1` in Denote) answering with empty success data, an empty revert, a 32-byte
view word (also to `STATICCALL`), exact (64), short (31), long (96) and dirty return data (an
`address` word at `2^160 + 1`, a `bool` word `2`, through flag bit 4), and re-entering callees that
call `poke(77)` back (which writes the `total` the post-call code reads) and then return data,
return nothing, or revert with no data, and one that calls `refuse()` back, whose `Refused(9)`
revert data is bubbled. Storage of every touched slot (the caller's and the callees'), logs,
return or revert data and success are compared per transaction.

Negative control: the witness is replayed with every hook configured as an account without code on
the model route only; the model must diverge from the source EVM and the compiled code, which
shows that the agreeing campaign really re-enters the model.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence
from .check_value_call_post_state import (CELLS, EMPTY, SENDER, address, cell_source, hook_count,
                                          make_call, reverts_with_data, selector, slot_word)

FIXTURE = Path('Contracts/SolidityImportSmoke/NonviewTypedCallSequence.sol')
CONTRACT = 'NonviewTypedCallSequence'
HOOK = Path('Contracts/SolidityImportSmoke/ReentrantCallbackHook.sol')
HOOK_CONTRACT = 'ReentrantCallbackHook'
REVERT_AFTER, NO_CALLBACK, PURE_WORD, RETURN_DATA = 1, 2, 4, 16
POKE, REFUSE = 'poke(uint256)', 'refuse()'
POKED = 77
TOTAL_SLOT, SEEN_SLOT = 0, 1
ENTRY_POINTS = [
    ('zeroParam(address)', lambda target: (['address'], [target])),
    ('ignoredWord(address)', lambda target: (['address'], [target])),
    ('ignoredBool(address)', lambda target: (['address'], [target])),
    ('ownerWord(address)', lambda target: (['address'], [target])),
    ('compound(address)', lambda target: (['address'], [target])),
    ('mappingKey(address)', lambda target: (['address'], [target])),
    ('multiWord(address)', lambda target: (['address'], [target])),
    ('conditional(address,bool)', lambda target: (['address', 'bool'], [target, True])),
    ('conditional(address,bool)', lambda target: (['address', 'bool'], [target, False])),
]
FUNCTIONS = [POKE, REFUSE] + sorted({signature for signature, _ in ENTRY_POINTS})
WITNESS_HOOK = 4
# The witness: `poke(77)` re-enters, then the callee returns the words (5, 6), so
# `seen = 77 + 5`.
WITNESS_SEEN = POKED + 5


def returning(size, base, flags=0):
    """Flag bit 4: return `size` bytes whose `i`-th word is `base + i`."""
    return flags | RETURN_DATA | (size << 8) | (base << 16)


def hooks():
    poke, refuse = selector(POKE), selector(REFUSE)
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),                               # 0 empty success data
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),                # 1 empty revert
        (0, 0, 42, 0, 0, PURE_WORD),                                # 2 32-byte view word
        (0, 0, 0, 0, 0, returning(64, 7, NO_CALLBACK)),             # 3 exact (7, 8)
        (poke, 1, POKED, 0, 0, returning(64, 5)),                   # 4 re-enters, then (5, 6)
        (refuse, 0, 0, 0, 0, returning(64, 5)),                     # 5 bubbles Refused(9)
        (poke, 1, POKED, 0, 0, returning(64, 5, REVERT_AFTER)),     # 6 re-enters, then reverts
        (0, 0, 0, 0, 0, returning(31, 7, NO_CALLBACK)),             # 7 short
        (0, 0, 0, 0, 0, returning(96, 1, NO_CALLBACK)),             # 8 long (1, 2, 3)
        (0, 0, 0, 0, 0, returning(64, 2**160, NO_CALLBACK)),        # 9 dirty address word
        (0, 0, 0, 0, 0, returning(32, 2, NO_CALLBACK)),             # 10 dirty bool word
        (poke, 1, POKED, 0, 0, 0),                                  # 11 re-enters, returns nothing
    ]


def plan(count, seed, caller, accounts):
    """The re-entering witness first, every entry point against every callee, then random calls."""
    targets = [*accounts, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(accounts) + 2

    def add(signature, types, values):
        make_call(calls, caller, first_block, signature, types, values)

    add('zeroParam(address)', ['address'], [accounts[WITNESS_HOOK]])
    for signature, arguments in ENTRY_POINTS:
        for target in targets:
            add(signature, *arguments(target))
        add(POKE, ['uint256'], [rng.getrandbits(8)])
    while len(calls) < count:
        if rng.random() < 0.2:
            add(POKE, ['uint256'], [rng.getrandbits(8)])
        else:
            signature, arguments = rng.choice(ENTRY_POINTS)
            add(signature, *arguments(rng.choice(targets)))
    return calls


def witness(caller, accounts, rows):
    first = rows[0]
    if first['status'] != 'ok':
        return f'witness {first["status"]}'
    if slot_word(first, caller, TOTAL_SLOT) != POKED or slot_word(first, caller, SEEN_SLOT) != WITNESS_SEEN:
        return (f'witness left total = {slot_word(first, caller, TOTAL_SLOT)}, '
                f'seen = {slot_word(first, caller, SEEN_SLOT)}, not {POKED}, {WITNESS_SEEN}')
    if hook_count(first, accounts[WITNESS_HOOK]) != 1:
        return 'witness hook did not answer exactly one call'
    return None


def driver_text(directory, solc_version, via_ir):
    name = 'NonviewTypedCallModel'
    listed = ''.join(f'  function {signature}\n' for signature in FUNCTIONS)
    return f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.ReentrantCallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace {name}
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_version}", evmVersion := "osaka", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CONTRACT}
{listed}def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end {name}

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile {name}.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run {name}.model {name}.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.ReentrantCallResponderMocks.configure
          {name}.model {name}.oracle)
'''


def campaign(directory, cell, transactions, seed, shrink_attempts):
    """Run one cell and its negative control; returns (exit code, report)."""
    label, solc_binary, solc_version, via_ir = cell
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    source = cell_source((root / FIXTURE).read_text(), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, solc_version, via_ir))
    settings = {'evmVersion': 'osaka', 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        # The hook pins `pragma solidity 0.8.34;` too; it is rewritten the same way.
        'sources': {'Sequence.sol': {'content': source},
                    HOOK.name: {'content': cell_source((root / HOOK).read_text(), solc_binary)}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in FUNCTIONS])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    mock = compiled[HOOK.name][HOOK_CONTRACT]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    configs = hooks()
    accounts = [address(i + 1) for i in range(len(configs))]
    deployed = ['0x' + mock['bytecode']['object'] + encode(['uint256'] * 6, list(hook)).hex()
                for hook in configs]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, hook in zip(accounts, configs, strict=True)
               for slot, value in enumerate(hook) if value]
    calls = plan(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    empty = [str(int(EMPTY, 16)), str(int(SENDER, 16))]

    def adapters(name, environment):
        return {
            'source': EVM(directory / name / 'A', [caller_a, *deployed], initial),
            'model': Denote(directory / name / 'B', driver, caller, initial,
                            byte_call_environment=environment,
                            account_code=[(account, runtime) for account in accounts]),
            'compiled': EVM(directory / name / 'C', [caller_c, *deployed], initial)}

    environment = {'program': 'reentrant-callback-v1', 'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': empty, 'gas': '1000000'}
    routes = adapters('campaign', environment)
    result = replay_three_routes(calls, routes)
    report = {'cell': label, 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'hooks': [[str(v) for v in hook] for hook in configs], 'empty': EMPTY,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, routes)['divergences'],
                                  max_attempts=shrink_attempts)
        report['reduced'] = reduced
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    problem = reverts_with_data(caller, result['observations']['source'])
    if problem:
        raise HarnessError(f'{label}: {problem}')
    for route, observed in result['observations'].items():
        problem = witness(caller, accounts, observed)
        if problem:
            raise HarnessError(f'{label} {route}: {problem}')
    # Negative control: the hooks are accounts without code on the model route only.
    skipped = {'program': 'reentrant-callback-v1', 'accounts': [],
               'emptyAccounts': [str(int(a, 16)) for a in accounts] + empty, 'gas': '1000000'}
    control = replay_three_routes(calls[:1], adapters('negative-control', skipped))
    if not control['divergences']:
        raise HarnessError(f'{label}: negative control without callbacks went undetected')
    if witness(caller, accounts, control['observations']['model']) is None:
        raise HarnessError(f'{label}: negative control model still shows the re-entry witness')
    report['negativeControl'] = {'transactions': 1, 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=144)
    parser.add_argument('--seed', type=int, default=2842)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--keep-going', action='store_true',
                        help='run every selected cell and report all divergences')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    minimum = 1 + len(ENTRY_POINTS) * (len(hooks()) + 3)
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every entry point and callee')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='nonview-typed-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    failed = False
    for cell in selected:
        # A single selected cell writes its campaign at `--output` itself (mutation runs).
        directory = output if len(selected) == 1 else output / cell[0]
        code, report = campaign(directory, cell, args.transactions, args.seed,
                                args.shrink_attempts)
        verdict = 'AGREE' if code == 0 else 'DIVERGE'
        summary.append({'cell': cell[0], 'verdict': verdict, 'reduced': report.get('reduced')})
        write_json(output / 'summary.json', summary)
        print(f'{verdict} nonview-typed-call [{cell[0]}]', flush=True)
        if code:
            failed = True
            if not args.keep_going:
                raise SystemExit(f'nonview typed call divergence ({cell[0]}): {output}')
    if failed:
        raise SystemExit(f'nonview typed call divergence: {output}')
    print(f'nonview typed call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
