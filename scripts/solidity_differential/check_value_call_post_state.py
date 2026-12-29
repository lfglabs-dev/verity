"""Value-bearing calls followed by state access: source EVM, Denote and compiled model.

Each case is the exact fixture of a located rejection case (`check_external_code_and_low_level_
call_rejections.py`, `check_reentrant_callback_rejections.py`,
`check_stateful_comparison_and_struct_map_rhs_rejections.py`): a Solidity `addr.call{value: v}(..)`
or a typed `I(addr).f{value: v}(..)` (a `payable` function without return values) followed by
storage reads, storage writes or further value calls. Every case runs in four cells,
solc 0.8.34 and 0.8.38 (only the exact `pragma solidity 0.8.34;` line is rewritten for 0.8.38),
each via-IR and legacy, as a stateful A/B/C campaign: solc's bytecode on Anvil (A), the imported
model in Denote (B) and the model compiled to Yul on Anvil (C).

Callees: an account without code, the sender EOA, and `ReentrantValueCallbackHook.sol` accounts
(`reentrant-value-callback-v1` in Denote) configured as: an inert accepting callee, an inert
callee that reverts with no data, a callee that consumes all its gas, a read-only responder that
returns a 32-byte word, and re-entering callees that call the fixture's entry point back (which
then writes the storage the post-call code reads or writes), once successfully, once failing so
that the bubbled revert carries data, and once reverting after a committed callback. In
`call-value-then-foreach-storage-read` no entry point writes the storage the loop reads and the
sum is dead, so the sibling `...-observed` keeps its statements, stores the sum, and lets the
re-entering callee write the read slot through an added entry point. The caller is
funded with `INITIAL_BALANCE` wei and the plans send values above the remaining balance, so a
balance divergence shows up as a different call outcome. Storage (every touched slot, both the
caller's and the callees'), logs, return or revert data and success are compared per transaction.

The typed cases (`second-call-value`, `typed-value-call-then-state`) fail with empty data only: a
failed call forwards the callee's return data, an account without code reverts at the code check
and an underfunded call fails without running the callee. They therefore require both statuses
(`both_statuses`) rather than a revert carrying data.

Negative control: the witness prefix is replayed with every hook configured as an account without
code on the model route only, and the model must diverge from the source EVM and the compiled
code. That shows the agreeing campaign really re-enters the model.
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
from . import check_external_code_and_low_level_call_rejections as low_level
from . import check_reentrant_callback_rejections as reentrant
from . import check_stateful_comparison_and_struct_map_rhs_rejections as struct_map

HOOK = Path('Contracts/SolidityImportSmoke/ReentrantValueCallbackHook.sol')
HOOK_CONTRACT = 'ReentrantValueCallbackHook'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
INITIAL_BALANCE = 10_000
REVERT_AFTER, NO_CALLBACK, PURE_WORD, EXHAUST = 1, 2, 4, 8
PRAGMA_0834 = 'pragma solidity 0.8.34;'
CELLS = [
    # (label, solc binary, importer solc long version, viaIR)
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False),
    ('0.8.38-via-ir', 'solc-0.8.38', '0.8.38+commit.1835d247', True),
    ('0.8.38-legacy', 'solc-0.8.38', '0.8.38+commit.1835d247', False),
]


def selector(signature):
    return int.from_bytes(keccak(text=signature)[:4], 'big')


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def case_body(cases, name, index):
    matches = [case for case in cases if case[0] == name]
    if len(matches) != 1:
        raise HarnessError(f'missing rejection case {name}')
    return matches[0][index]


def low_level_source(name):
    _, declarations, members, statements, _ = [c for c in low_level.CASES if c[0] == name][0]
    return low_level.source(declarations, members, statements)


CHECKED3 = 'checked(address,address,uint256)'
CHECKED2 = 'checked(address,uint256)'
STRUCT_WRITE = 'valueCallBeforeStructMappingWrite(address,bytes32,bytes32)'
KEY_A, KEY_B, KEY_C = 0xa1, 0xb2, 0xc3


def low_level_hooks(accounts):
    inert, failing = int(accounts[0], 16), int(accounts[1], 16)
    call = selector(CHECKED3)
    # 0 inert; 1 inert reverting with no data; 2 consumes all gas; 3 32-byte view responder;
    # 4 re-enters checked(0, inert, 7); 5 re-enters checked(0, failing, 1), whose failed call makes
    # it revert with TransferFailed() data; 6 re-enters checked(0, inert, 7), then reverts.
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (0, 0, 0, 0, 0, EXHAUST),
        (0, 0, 42, 0, 0, PURE_WORD),
        (call, 3, 0, inert, 7, 0),
        (call, 3, 0, failing, 1, 0),
        (call, 3, 0, inert, 7, REVERT_AFTER),
    ]


POKE = 'poke(uint256)'
POKED = 77
# The foreach fixture's post-call read is unobservable (no entry point writes `counter` and `acc`
# is dead). This sibling keeps its statements and adds what makes the read observable: an entry
# point the callback calls to write `counter`, and a store of `acc`.
OBSERVED_READ_MEMBERS = ('uint256 private seen;\n'
                         '    function poke(uint256 v) external {\n        counter = v;\n    }')


def observed_read_source():
    _, declarations, _, statements, _ = [
        c for c in low_level.CASES if c[0] == 'call-value-then-foreach-storage-read'][0]
    return low_level.source(declarations, OBSERVED_READ_MEMBERS, statements + '\n        seen = acc;')


def observed_read_hooks(accounts):
    hooks = low_level_hooks(accounts)
    # 4 re-enters poke(77): the post-call loop then reads counter = 77 twice.
    hooks[4] = (selector(POKE), 1, POKED, 0, 0, 0)
    return hooks


def reentrant_hooks(accounts):
    inert, failing = int(accounts[0], 16), int(accounts[1], 16)
    call = selector(CHECKED2)
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (0, 0, 0, 0, 0, EXHAUST),
        (0, 0, 42, 0, 0, PURE_WORD),
        (call, 2, inert, 7, 0, 0),
        (call, 2, failing, 9, 0, 0),
        (call, 2, inert, 7, 0, REVERT_AFTER),
    ]


def struct_hooks(accounts):
    inert, failing = int(accounts[0], 16), int(accounts[1], 16)
    call = selector(STRUCT_WRITE)
    # The callbacks write `buckets[KEY_B].entries[KEY_C]` (or, through a failing call, 0).
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (0, 0, 0, 0, 0, EXHAUST),
        (0, 0, 42, 0, 0, PURE_WORD),
        (call, 3, inert, KEY_B, KEY_C, 0),
        (call, 3, failing, KEY_B, KEY_C, 0),
        (call, 3, inert, KEY_B, KEY_C, REVERT_AFTER),
    ]


def make_call(calls, caller, first_block, function, types, values):
    index = len(calls)
    encoded = encode(types, values)
    words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
    calls.append({'id': str(index), 'function': function[:function.index('(')], 'args': words,
                  'sender': SENDER, 'target': caller,
                  'data': '0x' + keccak(text=function)[:4].hex() + encoded.hex(),
                  'value': '0x0', 'timestamp': 1000000100 + index,
                  'blockNumber': first_block + index})


AMOUNTS = [0, 1, 5, 300, INITIAL_BALANCE, INITIAL_BALANCE + 1, 2**255]


def plan_for(signature, arguments):
    """A plan: the re-entering witness first, every callee with every amount, then random calls.
    `arguments(target, amount, rng)` gives the ABI types and values of one call."""
    def plan(count, seed, caller, hooks):
        targets = [*hooks, EMPTY, SENDER]
        rng = random.Random(seed)
        calls = []
        first_block = len(hooks) + 2

        def add(target, amount):
            types, values = arguments(target, amount, rng)
            make_call(calls, caller, first_block, signature, types, values)

        add(hooks[4], 5)
        for target in targets:
            for amount in (1, 5):
                add(target, amount)
        for amount in AMOUNTS:
            add(hooks[4], amount)
            add(hooks[0], amount)
        while len(calls) < count:
            add(rng.choice(targets), rng.choice(AMOUNTS + [rng.getrandbits(12)]))
        return calls
    return plan


def low_level_arguments(target, amount, rng):
    return ['address', 'address', 'uint256'], [rng.choice([EMPTY, SENDER]), target, amount % 2**256]


def reentrant_arguments(target, amount, rng):
    del rng
    return ['address', 'uint256'], [target, amount % 2**256]


def struct_arguments(target, amount, rng):
    # The witness amount 5 writes an entry the callbacks do not.
    key = KEY_A if amount == 5 else rng.choice([KEY_A, KEY_B])
    entry = KEY_C if amount % 2 else rng.choice([KEY_A, KEY_C])
    return (['address', 'bytes32', 'bytes32'],
            [target, key.to_bytes(32, 'big'), entry.to_bytes(32, 'big')])


def slot_word(row, account, slot):
    for owner, key, value in row['storage']:
        if owner.lower() == account.lower() and int(key, 16) == slot:
            return int(value, 16)
    return None


def nonzero_slots(row, account):
    return sorted(int(key, 16) for owner, key, value in row['storage']
                  if owner.lower() == account.lower() and int(value, 16))


def hook_count(row, hook):
    return slot_word(row, hook, 6) or 0


def counter_witness(slot, expected):
    """The caller's `slot` after the witness: the callback's write plus the outer write."""
    def check(caller, hooks, rows):
        if rows[0]['status'] != 'ok' or slot_word(rows[0], caller, slot) != expected:
            return f'witness left slot {slot} = {slot_word(rows[0], caller, slot)}, not {expected}'
        return None
    return check


def callback_count_witness(expected):
    """The re-entering hook answered `expected` calls in the witness."""
    def check(caller, hooks, rows):
        del caller
        if rows[0]['status'] != 'ok' or hook_count(rows[0], hooks[4]) != expected:
            return f'witness hook answered {hook_count(rows[0], hooks[4])} calls, not {expected}'
        return None
    return check


def all_witnesses(*checks):
    def check(caller, hooks, rows):
        for one in checks:
            problem = one(caller, hooks, rows)
            if problem:
                return problem
        return None
    return check


def reverts_with_data(caller, rows):
    """The campaign saw successful calls and reverts carrying data."""
    del caller
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        return 'campaign must exercise both successful and reverting calls'
    if not any(row['status'] == 'revert' and len(row['data']) > 2 for row in rows):
        return 'campaign must revert with data'
    return None


def both_statuses(caller, rows):
    """The campaign saw successful calls and reverts (a typed call's failures carry no data)."""
    del caller
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        return 'campaign must exercise both successful and reverting calls'
    return None


def both_call_outcomes(caller, rows):
    """A function that never reverts: its stored `ok ? 1 : 0` took both values."""
    words = {int(value, 16) for row in rows for owner, _, value in row['storage']
             if owner.lower() == caller.lower()}
    if not {0, 1} <= words:
        return 'campaign must store both outcomes of the value call'
    return None


def struct_witness(caller, hooks, rows):
    del hooks
    written = nonzero_slots(rows[0], caller)
    if rows[0]['status'] != 'ok' or len(written) != 2:
        return f'witness wrote caller slots {written}, not the callback entry and the outer entry'
    return None


CASES = {
    'call-value-then-write': {
        'source': lambda: low_level_source('call-value-then-write'),
        'contract': 'C', 'functions': [CHECKED3], 'hooks': low_level_hooks,
        'plan': plan_for(CHECKED3, low_level_arguments),
        # Callback counter += 1, outer counter += 1.
        'witness': counter_witness(0, 2),
    },
    'call-value-then-foreach-storage-read': {
        'source': lambda: low_level_source('call-value-then-foreach-storage-read'),
        'contract': 'C', 'functions': [CHECKED3], 'hooks': low_level_hooks,
        'plan': plan_for(CHECKED3, low_level_arguments),
        # No entry point writes `counter`; the witness is that the callback really ran.
        'witness': callback_count_witness(1),
    },
    'call-value-then-foreach-storage-read-observed': {
        'source': observed_read_source,
        'contract': 'C', 'functions': [CHECKED3, POKE], 'hooks': observed_read_hooks,
        'plan': plan_for(CHECKED3, low_level_arguments),
        # `seen` (slot 1) = 2 * counter as the callback left it.
        'witness': all_witnesses(counter_witness(1, 2 * POKED), callback_count_witness(1)),
    },
    'call-value-then-value-loop': {
        'source': lambda: low_level_source('call-value-then-value-loop'),
        'contract': 'C', 'functions': [CHECKED3], 'hooks': low_level_hooks,
        'plan': plan_for(CHECKED3, low_level_arguments),
        # The first call and both loop calls reach the re-entering hook.
        'witness': callback_count_witness(3),
    },
    'value-call-then-write': {
        'source': lambda: reentrant.source(case_body(reentrant.CASES, 'value-call-then-write', 1)),
        'contract': 'C', 'functions': [CHECKED2], 'hooks': reentrant_hooks,
        'plan': plan_for(CHECKED2, reentrant_arguments),
        # The callback writes pending = 7 + 0, then the outer write leaves 5 + 0.
        'witness': all_witnesses(counter_witness(0, 5), callback_count_witness(1)),
    },
    'second-call-value': {
        'source': lambda: reentrant.source(case_body(reentrant.CASES, 'second-call-value', 1)),
        'contract': 'C', 'functions': [CHECKED2], 'hooks': reentrant_hooks,
        'plan': plan_for(CHECKED2, reentrant_arguments), 'coverage': both_statuses,
        # The witness's value-free call and its value call both reach the re-entering hook.
        'witness': callback_count_witness(2),
    },
    'typed-value-call-then-state': {
        'source': lambda: reentrant.source(
            case_body(reentrant.CASES, 'typed-value-call-then-state', 1)),
        'contract': 'C', 'functions': [CHECKED2], 'hooks': reentrant_hooks,
        'plan': plan_for(CHECKED2, reentrant_arguments), 'coverage': both_statuses,
        # The callback (value 7) writes pending = 7, reads it into seen, writes pending = 8; back
        # in the outer call `seen = pending` reads 8 and the outer write leaves pending = 5 + 1.
        'witness': all_witnesses(counter_witness(0, 6), counter_witness(1, 8),
                                 callback_count_witness(1)),
    },
    'value-call-before-struct-mapping-write': {
        'source': lambda: Path(struct_map.FIXTURE).read_text(),
        'contract': 'StatefulComparisonStructMapRhsRejections', 'functions': [STRUCT_WRITE],
        'hooks': struct_hooks, 'plan': plan_for(STRUCT_WRITE, struct_arguments),
        'witness': struct_witness, 'coverage': both_call_outcomes,
    },
}


def driver_text(directory, contract, functions, solc_version, via_ir):
    name = 'ValueCallPostStateModel'
    listed = ''.join(f'  function {signature}\n' for signature in functions)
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
  contract {contract}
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


def cell_source(text, solc_binary):
    if solc_binary == 'solc-0.8.34':
        return text
    if text.count(PRAGMA_0834) == 1:
        # `solc-0.8.38` -> `pragma solidity 0.8.38;` (also 0.8.24 and 0.8.28 cells, #3265).
        return text.replace(PRAGMA_0834, f'pragma solidity {solc_binary.removeprefix("solc-")};')
    if PRAGMA_0834 in text:
        raise HarnessError('ambiguous pragma')
    return text


def campaign(directory, spec, cell, transactions, seed, shrink_attempts):
    """Run one case in one cell and its negative control; returns (exit code, report)."""
    label, solc_binary, solc_version, via_ir = cell
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    source = cell_source(spec['source'](), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, spec['contract'], spec['functions'], solc_version, via_ir))
    settings = {'evmVersion': 'osaka', 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, HOOK.name: {'content': (root / HOOK).read_text()}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][spec['contract']]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in spec['functions']])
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
    accounts = [address(i + 1) for i in range(7)]
    configs = spec['hooks'](accounts)
    hooks = ['0x' + mock['bytecode']['object'] + encode(['uint256'] * 6, list(hook)).hex()
             for hook in configs]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, hook in zip(accounts, configs, strict=True)
               for slot, value in enumerate(hook) if value]
    calls = spec['plan'](transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    empty = [str(int(EMPTY, 16)), str(int(SENDER, 16))]
    balances = [(caller, INITIAL_BALANCE)]

    def adapters(name, environment):
        return {
            'source': EVM(directory / name / 'A', [caller_a, *hooks], initial, initial_balances=balances),
            'model': Denote(directory / name / 'B', driver, caller, initial,
                            byte_call_environment=environment,
                            account_code=[(account, runtime) for account in accounts],
                            self_balance=INITIAL_BALANCE),
            'compiled': EVM(directory / name / 'C', [caller_c, *hooks], initial, initial_balances=balances)}

    environment = {'program': 'reentrant-value-callback-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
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
    problem = spec.get('coverage', reverts_with_data)(caller, result['observations']['source'])
    if problem:
        raise HarnessError(f'{label}: {problem}')
    for route, observed in result['observations'].items():
        problem = spec['witness'](caller, accounts, observed)
        if problem:
            raise HarnessError(f'{label} {route}: {problem}')
    # Negative control: the hooks are accounts without code on the model route only.
    skipped = {'program': 'reentrant-value-callback-v1', 'accounts': [],
               'emptyAccounts': [str(int(a, 16)) for a in accounts] + empty, 'gas': '1000000'}
    control = replay_three_routes(calls[:1], adapters('negative-control', skipped))
    if not control['divergences']:
        raise HarnessError(f'{label}: negative control without callbacks went undetected')
    if spec['witness'](caller, accounts, control['observations']['model']) is None:
        raise HarnessError(f'{label}: negative control model still shows the re-entry witness')
    report['negativeControl'] = {'transactions': 1, 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=48)
    parser.add_argument('--seed', type=int, default=3011)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--case', action='append', choices=sorted(CASES))
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--keep-going', action='store_true',
                        help='run every selected cell and report all divergences')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    minimum = 1 + 2 * 9 + 2 * len(AMOUNTS)
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every callee and amount')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='value-call-post-state-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    summary = []
    failed = False
    for name in args.case or list(CASES):
        for cell in CELLS:
            if args.cell and cell[0] not in args.cell:
                continue
            code, report = campaign(output / name / cell[0], CASES[name], cell,
                                    args.transactions, args.seed, args.shrink_attempts)
            verdict = 'AGREE' if code == 0 else 'DIVERGE'
            summary.append({'case': name, 'cell': cell[0], 'verdict': verdict,
                            'reduced': report.get('reduced')})
            write_json(output / 'summary.json', summary)
            print(f'{verdict} value-call-post-state {name} [{cell[0]}]', flush=True)
            if code:
                failed = True
                if not args.keep_going:
                    raise SystemExit(f'value call post-state divergence ({name}, {cell[0]}): {output}')
    if failed:
        raise SystemExit(f'value call post-state divergence: {output}')
    print(f'value call post-state A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
