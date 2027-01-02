"""`address(this).balance` beside a call that pays the contract: source EVM, Denote and compiled
model.

`SelfBalanceOrderSequence.sol` (`SelfBalanceOrder`) reads `address(this).balance` beside a typed
external call in these positions (not every one the importer admits): a multi-value `return` (beside a typed call,
an internal helper making it, or behind a conditional), a struct constructor, custom error
arguments, an argument of an inlined helper that makes the call before reading its parameter, the
operands of `==` and `<` and a `require` condition, an assignment operand beside it, and controls
that read the balance into a local first or after the call. A storage word and a transient word
that a re-entrant callback (`markThenCall`) writes take the tuple and helper-argument positions
too. The callee is `ReentrantValueCallbackHook.sol` with flag bit 7
(`reentrant-value-callback-v1` in Denote): it pays the contract slot 7 wei through `receive`
before it answers, so a read placed after the call returns a larger balance than solc's.

Each cell (solc 0.8.34 and 0.8.38, each via-IR and legacy; only the exact `pragma solidity
0.8.34;` line is rewritten for 0.8.38) is a stateful A/B/C campaign: solc's bytecode on Anvil (A),
the imported model in Denote (B) and the model compiled to Yul on Anvil (C). The fixture's empty
payable `receive` is not an importer root: the driver adds the same empty payable `receive` to the
imported model, so the compiled model accepts the payment as solc's bytecode does; in Denote the
responder credits the balance directly. Returned words, revert data, storage, logs and status are
compared per transaction.

Hooks: callees paying 7 wei and answering a fixed word (10000, 10007, 10017, 10021), a callee that
pays nothing, one that pays and then reverts, one paying 300 wei, and one that pays and calls
back `markThenCall(inert)`; also an account without code and the sender. The
witness prefix runs at known balances: the tuple returns the balance before the payment, and the
comparisons and the `require` take the outcome of solc's pipeline (via-IR evaluates the left
operand first, legacy the right one).

Negative control: the witness prefix is replayed with every callee paying nothing on the model
route only (slot 7 cleared), and the model must diverge from source EVM and compiled code. That
shows the agreeing campaign really observes the payment.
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

FIXTURE = Path('Contracts/SolidityImportSmoke/SelfBalanceOrderSequence.sol')
CONTRACT = 'SelfBalanceOrder'
HOOK = Path('Contracts/SolidityImportSmoke/ReentrantValueCallbackHook.sol')
HOOK_CONTRACT = 'ReentrantValueCallbackHook'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
INITIAL_BALANCE = 10_000
# Every hook can pay for the whole campaign.
HOOK_FUNDS = 10 ** 24
REVERT_AFTER, NO_CALLBACK, RETURN_DATA, PAY = 1, 2, 16, 128
PAY_SLOT = 7
PRAGMA_0834 = 'pragma solidity 0.8.34;'
CELLS = [
    # (label, solc binary, importer solc long version, viaIR)
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False),
    ('0.8.38-via-ir', 'solc-0.8.38', '0.8.38+commit.1835d247', True),
    ('0.8.38-legacy', 'solc-0.8.38', '0.8.38+commit.1835d247', False),
]

TARGET_FUNCTIONS = [
    'tupleBalanceThenCall(address)',
    'tupleBalanceThenHelperCall(address)',
    'structBalanceThenCall(address)',
    'errorBalanceThenCall(address)',
    'helperParameterAfterCall(address)',
    'equalBalanceCall(address)',
    'lessBalanceHelperCall(address)',
    'requireBalanceNotCall(address)',
    'tupleCallThenBalanceControl(address)',
    'localBalanceThenCallControl(address)',
    'assignedLocalAfterCallControl(address)',
    'storedLocalAfterCallControl(address)',
    'storeBalanceThenCallControl(address)',
    'tupleLocalCallThenBalanceControl(address)',
    'tupleStorageThenCall(address)',
    'helperParameterStorageAfterCall(address)',
    'tupleTransientThenCall(address)',
    'markThenCall(address)',
]
CONDITIONAL = 'conditionalBalanceThenCall(address,bool)'
ASSIGNMENT = 'assignmentBesideBalance(uint256)'
CURRENT = 'currentBalance()'
FUNCTIONS = [*TARGET_FUNCTIONS, CONDITIONAL, ASSIGNMENT, CURRENT]
CALLBACK = 'markThenCall(address)'
MINIMUM_TRANSACTIONS = 4 + (len(TARGET_FUNCTIONS) + 1) * 10 + 3


def selector(signature):
    return int.from_bytes(keccak(text=signature)[:4], 'big')


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def answering(word):
    """Flags of an inert callee answering one 32-byte `word`."""
    return NO_CALLBACK | RETURN_DATA | (32 << 8) | (word << 16)


def hooks(accounts):
    """Hook configurations: (selector, argument count, arg0, arg1, arg2, flags) and the amount
    each pays (slot 7)."""
    inert = int(accounts[4], 16)
    return [
        ((0, 0, 0, 0, 0, PAY | answering(10000)), 7),   # 0: the witness tuple at 10000 wei
        ((0, 0, 0, 0, 0, PAY | answering(10007)), 7),   # 1: `==` at 10007 wei
        ((0, 0, 0, 0, 0, PAY | answering(10017)), 7),   # 2: `<` at 10014 wei
        ((0, 0, 0, 0, 0, PAY | answering(10021)), 7),   # 3: `require` at 10021 wei
        ((0, 0, 0, 0, 0, answering(5)), 0),             # 4: pays nothing
        ((0, 0, 0, 0, 0, PAY | answering(5) | REVERT_AFTER), 7),  # 5: pays, then reverts
        ((0, 0, 0, 0, 0, PAY | answering(1)), 300),     # 6: pays 300 wei
        # 7: pays, then calls back `markThenCall(inert)` and answers 9.
        ((selector(CALLBACK), 1, inert, 0, 0, PAY | RETURN_DATA | (32 << 8) | (9 << 16)), 7),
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


def plan(count, seed, caller, accounts):
    """The witness prefix at known balances, every function with every target, then random
    calls."""
    targets = [*accounts, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(accounts) + 2

    def add(function, target, flag=None):
        if function == CURRENT:
            make_call(calls, caller, first_block, function, [], [])
        elif function == ASSIGNMENT:
            make_call(calls, caller, first_block, function, ['uint256'],
                      [rng.choice([0, 3, 2 ** 256 - 1])])
        elif function == CONDITIONAL:
            make_call(calls, caller, first_block, function, ['address', 'bool'],
                      [target, rng.choice([True, False]) if flag is None else flag])
        else:
            make_call(calls, caller, first_block, function, ['address'], [target])

    add('tupleBalanceThenCall(address)', accounts[0])      # 10000 -> 10007
    add('equalBalanceCall(address)', accounts[1])          # 10007 -> 10014
    add('lessBalanceHelperCall(address)', accounts[2])     # 10014 -> 10021
    add('requireBalanceNotCall(address)', accounts[3])     # 10021, then 10028 on legacy
    for function in [*TARGET_FUNCTIONS, CONDITIONAL]:
        for target in targets:
            add(function, target, flag=True)
    add(CONDITIONAL, accounts[0], flag=False)
    add(ASSIGNMENT, accounts[0])
    add(CURRENT, accounts[0])
    while len(calls) < count:
        function = rng.choice(FUNCTIONS)
        add(function, rng.choice(targets))
    return calls


def word(data, index):
    raw = bytes.fromhex(data[2:])
    return int.from_bytes(raw[32 * index:32 * index + 32], 'big')


def witness(via_ir):
    """The prefix as solc runs it: the tuple returns the balance before the payment; via-IR reads
    a comparison's left operand first, legacy its right operand (the call) first."""
    def check(rows):
        if rows[0]['status'] != 'ok' or (word(rows[0]['data'], 0), word(rows[0]['data'], 1)) != (10000, 10000):
            return f'witness tuple returned {rows[0]["status"]} {rows[0]["data"]}, not (10000, 10000)'
        if rows[1]['status'] != 'ok' or word(rows[1]['data'], 0) != (1 if via_ir else 0):
            return f'witness `==` returned {rows[1]["status"]} {rows[1]["data"]}'
        if rows[2]['status'] != 'ok' or word(rows[2]['data'], 0) != (1 if via_ir else 0):
            return f'witness `<` returned {rows[2]["status"]} {rows[2]["data"]}'
        expected = 'revert' if via_ir else 'ok'
        if rows[3]['status'] != expected:
            return f'witness `require` ended {rows[3]["status"]}, not {expected}'
        return None
    return check


def coverage(rows):
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        return 'campaign must exercise both successful and reverting calls'
    if not any(row['status'] == 'revert' and len(row['data']) > 2 for row in rows):
        return 'campaign must revert with data'
    return None


def driver_text(directory, solc_version, via_ir):
    name = 'SelfBalanceOrderModel'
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
{listed}/-- The fixture's `receive() external payable {{}}`, which is not an importer root. -/
def receive : FunctionSpec :=
  {{ name := "receive", params := [], returnType := none, isPayable := true, body := [.stop] }}
def model : CompilationModel :=
  {{ imported.model with functions := imported.model.functions ++ [receive] }}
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
        return text.replace(PRAGMA_0834, 'pragma solidity 0.8.38;')
    if PRAGMA_0834 in text:
        raise HarnessError('ambiguous pragma')
    return text


def storage_rows(accounts, configs, paying=True):
    rows = []
    for account, (hook, amount) in zip(accounts, configs, strict=True):
        rows += [(account, slot, value) for slot, value in enumerate(hook) if value]
        if paying and amount:
            rows.append((account, PAY_SLOT, amount))
    return [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
            for account, slot, value in rows]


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
        'sources': {'Sequence.sol': {'content': source}, HOOK.name: {'content': (root / HOOK).read_text()}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in FUNCTIONS])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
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
    accounts = [address(i + 1) for i in range(8)]
    configs = hooks(accounts)
    deployed = ['0x' + mock['bytecode']['object'] + encode(['uint256'] * 6, list(hook)).hex()
                for hook, _ in configs]
    initial = storage_rows(accounts, configs)
    calls = plan(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    empty = [str(int(EMPTY, 16)), str(int(SENDER, 16))]
    balances = [(caller, INITIAL_BALANCE), *[(account, HOOK_FUNDS) for account in accounts]]
    environment = {'program': 'reentrant-value-callback-v1',
                   'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': empty, 'gas': '1000000'}

    def adapters(name, model_storage):
        return {
            'source': EVM(directory / name / 'A', [caller_a, *deployed], initial, initial_balances=balances),
            'model': Denote(directory / name / 'B', driver, caller, model_storage,
                            byte_call_environment=environment,
                            account_code=[(account, runtime) for account in accounts],
                            self_balance=INITIAL_BALANCE),
            'compiled': EVM(directory / name / 'C', [caller_c, *deployed], initial, initial_balances=balances)}

    routes = adapters('campaign', initial)
    result = replay_three_routes(calls, routes)
    report = {'cell': label, 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'hooks': [[str(v) for v in hook] + [str(amount)] for hook, amount in configs],
              'empty': EMPTY,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, routes)['divergences'],
                                  max_attempts=shrink_attempts)
        report['reduced'] = reduced
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    problem = coverage(result['observations']['source'])
    if problem:
        raise HarnessError(f'{label}: {problem}')
    check = witness(via_ir)
    for route, observed in result['observations'].items():
        problem = check(observed)
        if problem:
            raise HarnessError(f'{label} {route}: {problem}')
    # Negative control: no callee pays on the model route only.
    control = replay_three_routes(calls[:4], adapters('negative-control',
                                                       storage_rows(accounts, configs, paying=False)))
    if not control['divergences']:
        raise HarnessError(f'{label}: negative control without payments went undetected')
    if check(control['observations']['model']) is None:
        raise HarnessError(f'{label}: negative control model still shows the payment witness')
    report['negativeControl'] = {'transactions': 4, 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=MINIMUM_TRANSACTIONS)
    parser.add_argument('--seed', type=int, default=3281)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--keep-going', action='store_true',
                        help='run every selected cell and report all divergences')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every function and target')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='self-balance-order-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    failed = False
    for cell in selected:
        # A single selected cell writes its campaign at `--output` itself (mutation runs).
        directory = output if len(selected) == 1 else output / cell[0]
        code, report = campaign(directory, cell, args.transactions, args.seed, args.shrink_attempts)
        verdict = 'AGREE' if code == 0 else 'DIVERGE'
        summary.append({'cell': cell[0], 'verdict': verdict, 'reduced': report.get('reduced')})
        write_json(output / 'summary.json', summary)
        print(f'{verdict} self-balance-order [{cell[0]}]', flush=True)
        if code:
            failed = True
            if not args.keep_going:
                raise SystemExit(f'self balance order divergence ({cell[0]}): {output}')
    if failed:
        raise SystemExit(f'self balance order divergence: {output}')
    print(f'self balance order A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
