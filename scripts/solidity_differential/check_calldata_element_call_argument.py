"""Calldata elements and members as typed call arguments (#3265): source EVM, Denote and
compiled model.

`CalldataElementCallArgumentSequence.sol` passes array elements (`bytes32`, `address`, `uint256`,
and `uint64` / `bool`, whose calldata word can be dirty) and struct members read from calldata as
whole arguments of typed interface calls: alone, beside another argument that reverts, as a
statement, in `if (!...) revert`, in `return`, in loops, through internal helpers, at checked
and unchecked indices, beside an argument that changes the index, and from a memory array.

Case `view`: `STATICCALL`s to `WordStaticOracle.sol` accounts (`word-static-oracle-v1` in Denote),
whose reply folds the whole calldata, so a wrong, swapped or late argument is observable, and which
read four slots per call, so a call made although an argument reverted is observable in the access
trace. Case `call`: `CALL`s to `RecordingReplyResponder.sol` accounts
(`recording-reply-responder-v1`), which record their calldata. Both cases also call an account
without code and the sender.

`EXPECTED` pins which of two failures solc reports: an index out of range (`Panic(0x32)`), a dirty
word (empty revert), a division by zero (`Panic(0x12)`), a custom error, the callee's revert data,
or the empty revert of an account without code, which must always lose to a failing argument.

Cells: solc 0.8.24, 0.8.28 (EVM `cancun`) and 0.8.34 (`osaka`), each via-IR and legacy. Negative
control: the first callee is an account without code on the model route only.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

# Only the standard library at import time: `suite.py` reads `MINIMUM_TRANSACTIONS_BY_CASE`
# without the differential virtualenv.
from .check_encoded_call_argument import CELLS

FIXTURE = Path('Contracts/SolidityImportSmoke/CalldataElementCallArgumentSequence.sol')
CONTRACT = 'CalldataElementCallArgumentSequence'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
MAX_WORD = (1 << 256) - 1
DIRTY64, DIRTY_BOOL, DIRTY_ADDRESS = (1 << 64) + 3, 2, (1 << 160) + 5
REFUSAL = 0x5a1e0ffa << 224 | 0xbeef

T, X, XS = 'address', 'uint256', 'uint256[]'
ENTRY = '(bytes32,address,uint64,bool)'
VIEW_ENTRIES = {
    'word': (T, 'bytes32[]', X), 'account': (T, 'address[]', X),
    'narrowPair': (T, 'uint64[]', 'bool[]', X, X), 'widened': (T, 'uint64[]', 'bytes32[]', X, X),
    'indexThenDivision': (T, XS, X, X), 'divisionThenIndex': (T, XS, X, X),
    'indexThenGuard': (T, XS, X), 'guardThenIndex': (T, XS, X),
    'rootMember': (T, ENTRY, X),
    'member': (T, ENTRY + '[]', X), 'memberNarrow': (T, ENTRY + '[]', X, X),
    'target': ('address[]', XS, X, X), 'callThenIndex': (T, XS, X, X), 'storageThenIndex': (T, XS, X),
    'statement': (T, 'bytes32[]', X), 'refuse': (T, 'bytes32[]'), 'everyMember': (T, ENTRY + '[]'),
    'skipping': (T, XS, X), 'shortCircuit': (T, 'bytes32[]', X), 'helper': (T, 'bytes32[]', X),
    'checkedIndex': (T, XS, X), 'uncheckedIndex': (T, XS, X), 'elementThenIncrement': (T, XS, X),
    'incrementThenElement': (T, XS, X), 'memoryElement': (T, X, X, X),
    'memoryWritten': (T, X),
}
CALL_ENTRIES = {
    'put': (T, 'bytes32[]', 'uint64[]', X, X), 'note': (T, 'uint64[]', 'bool[]', X, X),
    'noteMember': (T, ENTRY + '[]', X, X), 'putIncrement': (T, 'bytes32[]', X),
}
# Every callee answers these the same way for both `bool` and word results, or fails.
ORACLES = [
    # (value, failed, reply length, mask), as `WordStaticOracle` takes them
    (1, False, 32, 0),              # 0 true
    (0, False, 32, 0),              # 1 false
    (0, False, 32, MAX_WORD),       # 2 the fold of the whole calldata
    (0, False, 32, 1),              # 3 one bit of it, valid for every result type
    (7, False, 31, 0),              # 4 short
    (11, True, 65, MAX_WORD),       # 5 reverts with data that folds the calldata
    (0, True, 0, 0),                # 6 reverts empty
]
RECORDERS = [
    # (flags, reply length, reply words), as `RecordingReplyResponder` takes them
    (0, 32, (9,)), (0, 0, ()), (1, 36, (REFUSAL, 3)), (1, 0, ()),
]
GOOD = [(1, 21, 7, 1), (2, 22, 8, 0), (3, 23, 9, 1)]
BAD = [(1, DIRTY_ADDRESS, 7, 1), (2, 22, DIRTY64, 0), (3, 23, 9, DIRTY_BOOL)]
PANIC, EMPTY_REVERT = (lambda code: ('Panic(uint256)', code)), None
OUT, DIVISION, OVERFLOW = PANIC(0x32), PANIC(0x12), PANIC(0x11)
# (entry, arguments after the callee, solc's failure on every pipeline, whichever callee is
# called): two failing arguments, or one and a callee without code.
EXPECTED = {
    'view': [
        ('word', ([4, 5], 2), OUT), ('word', ([], 0), OUT), ('word', ([4], MAX_WORD), OUT),
        ('account', ([3, DIRTY_ADDRESS], 1), EMPTY_REVERT), ('account', ([3, DIRTY_ADDRESS], 2), OUT),
        ('narrowPair', ([1, DIRTY64], [1, 0], 1, 2), EMPTY_REVERT),
        ('narrowPair', ([1, DIRTY64], [1, DIRTY_BOOL], 2, 1), OUT),
        ('narrowPair', ([1, DIRTY64], [1, DIRTY_BOOL], 0, 1), EMPTY_REVERT),
        ('narrowPair', ([1, DIRTY64], [1, 0], 0, 2), OUT),
        ('widened', ([1, DIRTY64], [4], 1, 1), EMPTY_REVERT), ('widened', ([1, DIRTY64], [4], 0, 1), OUT),
        ('indexThenDivision', ([5, 6], 2, 0), OUT), ('indexThenDivision', ([5, 6], 1, 0), DIVISION),
        ('divisionThenIndex', ([5, 6], 2, 0), DIVISION), ('divisionThenIndex', ([5, 6], 2, 1), OUT),
        ('indexThenGuard', ([5, 6], 2), OUT), ('indexThenGuard', ([5, 6, 7], 2), ('Refused(uint256)', 2)),
        ('guardThenIndex', ([5, 6], 2), ('Refused(uint256)', 2)), ('guardThenIndex', ([5], 1), OUT),
        ('rootMember', (GOOD[0], 0), DIVISION), ('rootMember', (BAD[1], 0), EMPTY_REVERT),
        ('member', (GOOD, 3), OUT), ('member', (BAD, 0), EMPTY_REVERT),
        ('memberNarrow', (BAD, 1, 3), EMPTY_REVERT), ('memberNarrow', (BAD, 0, 3), OUT),
        ('memberNarrow', (BAD, 0, 2), EMPTY_REVERT), ('memberNarrow', (BAD, 3, 2), OUT),
        ('statement', ([4, 5], 2), OUT),
        ('checkedIndex', ([5, 6], MAX_WORD), OVERFLOW), ('checkedIndex', ([5, 6], 1), OUT),
        ('uncheckedIndex', ([5, 6], 0), OUT), ('uncheckedIndex', ([5, 6], MAX_WORD), OUT),
        ('elementThenIncrement', ([5, 6], MAX_WORD), OUT), ('elementThenIncrement', ([5, 6], 2), OUT),
        ('incrementThenElement', ([5, 6], MAX_WORD), OVERFLOW), ('incrementThenElement', ([5, 6], 1), OUT),
        ('memoryElement', (2, 2, 0), OUT), ('memoryElement', (2, 1, 0), DIVISION),
    ],
    'call': [
        ('put', ([4, 5], [1, DIRTY64], 2, 1), OUT), ('put', ([4, 5], [1, DIRTY64], 1, 1), EMPTY_REVERT),
        ('put', ([4, 5], [1, DIRTY64], 1, 2), OUT),
        ('note', ([1, DIRTY64], [1, 0], 1, 2), EMPTY_REVERT), ('note', ([1, DIRTY64], [1, 0], 0, 2), OUT),
        ('note', ([1, DIRTY64], [1, DIRTY_BOOL], 2, 1), OUT),
        ('noteMember', (BAD, 1, 3), EMPTY_REVERT), ('noteMember', (BAD, 0, 3), OUT),
        ('noteMember', (BAD, 3, 2), OUT), ('putIncrement', ([4, 5], 2), OUT),
    ],
}
# Calls whose arguments are all valid (the outcome depends on the callee).
VALID = {
    'view': [
        ('word', ([4, 5], 1)), ('account', ([3, DIRTY_ADDRESS], 0)), ('narrowPair', ([1, DIRTY64], [1, 0], 0, 1)),
        ('widened', ([3, (1 << 64) - 1], [4, MAX_WORD], 1, 0)), ('indexThenDivision', ([5, 6], 1, 3)),
        ('divisionThenIndex', ([5, 6], 1, 3)), ('indexThenGuard', ([5, 6], 1)), ('guardThenIndex', ([5, 6], 1)),
        ('rootMember', (GOOD[1], 3)), ('member', (GOOD, 1)), ('member', (BAD, 1)),
        ('memberNarrow', (GOOD, 2, 0)), ('callThenIndex', ([5, 6], 1, 0)), ('callThenIndex', ([5, 6], 1, 2)),
        ('callThenIndex', ([5, 6], 2, 0)), ('storageThenIndex', ([5, 6], 1)), ('storageThenIndex', ([5, 6], 2)),
        ('statement', ([4, 5], 1)), ('refuse', ([4, 5, 6],)), ('refuse', ([],)), ('everyMember', (GOOD,)),
        ('everyMember', (BAD,)), ('everyMember', (BAD[1:],)), ('skipping', ([5, 6, 5, 8], 5)),
        ('skipping', ([5], 5)), ('shortCircuit', ([4], 0)), ('shortCircuit', ([4], 1)),
        ('helper', ([4, 5], 1)), ('helper', ([4, 5], 2)), ('helper', ([], 0)), ('checkedIndex', ([5, 6], 0)),
        ('uncheckedIndex', ([5, 6, 7], 1)), ('elementThenIncrement', ([5, 6], 1)),
        ('incrementThenElement', ([5, 6], 0)), ('memoryElement', (3, 2, 5)), ('memoryWritten', (41,)),
    ],
    'call': [
        ('put', ([4, 5], [1, DIRTY64], 1, 0)), ('note', ([1, DIRTY64], [1, 0], 0, 1)),
        ('noteMember', (BAD, 0, 1)), ('putIncrement', ([4, 5], 1)),
    ],
}
# `target(targets, xs, i, j)`: `targets` holds a callee, then a dirty word.
TARGET_EXPECTED = [((1, 2), EMPTY_REVERT), ((2, 2), OUT), ((0, 2), OUT), ((1, 0), EMPTY_REVERT)]
CASES = {
    'view': {'entries': VIEW_ENTRIES, 'callees': ORACLES, 'program': 'word-static-oracle-v1',
             'source': 'Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol',
             'contract': 'WordStaticOracle', 'types': ['uint256', 'bool', 'uint256', 'uint256']},
    'call': {'entries': CALL_ENTRIES, 'callees': RECORDERS, 'program': 'recording-reply-responder-v1',
             'source': 'Contracts/SolidityImportSmoke/RecordingReplyResponder.sol',
             'contract': 'RecordingReplyResponder', 'types': ['uint256', 'uint256', 'uint256[8]']},
}


def scripted(case):
    """`(entry, arguments, failure)` for every callee; `('callee', i)` names an account and
    `failure` is `...` where the outcome is left to the callee."""
    rows = []
    for callee in range(len(CASES[case]['callees']) + 2):
        named = ('callee', callee)
        rows += [(name, (named, *values), ...) for name, values in VALID[case]]
        rows += [(name, (named, *values), failure) for name, values, failure in EXPECTED[case]]
        if case == 'view':
            targets = [named, DIRTY_ADDRESS]
            rows.append(('target', (targets, [5, 6], 0, 1), ...))
            rows += [('target', (targets, [5, 6], *at), failure) for at, failure in TARGET_EXPECTED]
    return rows


MINIMUM_TRANSACTIONS_BY_CASE = {case: len(scripted(case)) for case in CASES}
MINIMUM_TRANSACTIONS = max(MINIMUM_TRANSACTIONS_BY_CASE.values())


def signature(case, name):
    return f'{name}({",".join(CASES[case]["entries"][name])})'


def functions(case):
    return [signature(case, name) for name in CASES[case]['entries']]


def driver_text(directory, case, solc_version, via_ir, evm):
    listed = ''.join(f'  function {name}\n' for name in functions(case))
    return f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace CalldataElementCallArgumentModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_version}", evmVersion := "{evm}", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CONTRACT}
{listed}def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end CalldataElementCallArgumentModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept
        (Compiler.CompilationModel.compile CalldataElementCallArgumentModel.model selectors .{evm})
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run CalldataElementCallArgumentModel.model
        CalldataElementCallArgumentModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
'''


def raw_type(ty):
    """`ty` with every scalar widened to a full word, so that a narrow one can be dirty."""
    if ty.startswith('('):
        close = ty.rindex(')')
        return '(' + ','.join(raw_type(t) for t in ty[1:close].split(',')) + ')' + ty[close + 1:]
    base, bracket, rest = ty.partition('[')
    return 'uint256' + bracket + rest


def plan(case, count, seed, caller, accounts, only=None):
    """The scripted rows, then random calls; returns `(transactions, failures by index)`."""
    from eth_abi import encode
    from eth_utils import keccak
    rows = [row for row in scripted(case) if not only or row[0] in only]
    rng = random.Random(seed)
    while len(rows) < count:
        name, values, _ = rng.choice(rows)
        # Move the last word (an index, a divisor or a skipped element) to a random boundary.
        if isinstance(values[-1], int):
            values = (*values[:-1], rng.choice([0, 1, 2, 3, MAX_WORD]))
        rows.append((name, values, ...))

    def resolve(value):
        if isinstance(value, tuple) and value[0] == 'callee':
            return int(accounts[value[1]], 16)
        return [resolve(v) for v in value] if isinstance(value, list) else value

    calls = []
    for index, (name, values, _) in enumerate(rows):
        text = signature(case, name)
        encoded = encode([raw_type(ty) for ty in CASES[case]['entries'][name]], [resolve(v) for v in values])
        calls.append({'id': str(index), 'function': name, 'sender': SENDER, 'target': caller,
                      'args': [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)],
                      'data': '0x' + keccak(text=text)[:4].hex() + encoded.hex(), 'value': '0x0',
                      'timestamp': 1000000100 + index, 'blockNumber': len(accounts) + index})
    return calls, [row[2] for row in rows]


def check_failures(case, calls, failures, observed, accounts, only=None):
    """solc reports the failure `EXPECTED` names and no callee was entered before it; every entry
    also succeeds and reverts."""
    from eth_utils import keccak
    from .engine import HarnessError
    outcomes = {}
    for call, failure, row in zip(calls, failures, observed, strict=True):
        outcomes.setdefault(call['function'], set()).add(row['status'])
        if failure is ...:
            continue
        want = '0x' if failure is None else (
            '0x' + keccak(text=failure[0])[:4].hex() + failure[1].to_bytes(32, 'big').hex())
        entered = [slot for slot in row['touched'] if slot[0].lower() in accounts]
        if (row['status'], row['data']) != ('revert', want) or entered:
            raise HarnessError(f'{call["id"]} {call["function"]}: expected {failure} and no call, '
                               f'got {row["status"]} {row["data"]}, callee slots {entered}')
    for name in only or CASES[case]['entries']:
        if outcomes.get(name) != {'ok', 'revert'}:
            raise HarnessError(f'{name} only showed {sorted(outcomes.get(name, set()))}')


def campaign(directory, case, cell, transactions, seed, shrink_attempts, only=None):
    """Run one case in one cell and its negative control; returns (exit code, report)."""
    from eth_abi import encode
    from .anvil import SequenceAdapter as EVM
    from .denote import SequenceAdapter as Denote
    from .engine import HarnessError, command, solc_compile, write_json
    from .stateful import replay_three_routes, shrink_sequence
    from .check_value_call_post_state import address, cell_source
    label, solc_binary, solc_version, via_ir, evm = cell
    spec = CASES[case]
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    source = cell_source((root / FIXTURE).read_text(), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, case, solc_version, via_ir, evm))
    settings = {'evmVersion': evm, 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, 'Callee.sol': {
            'content': cell_source((root / spec['source']).read_text(), solc_binary)}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    contract = compiled['Sequence.sol'][CONTRACT]['evm']
    write_json(directory / 'selectors.json',
               [int(contract['methodIdentifiers'][name], 16) for name in functions(case)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    mock = compiled['Callee.sol'][spec['contract']]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    callees = [address(i + 1) for i in range(len(spec['callees']))]
    configs = spec['callees'] if case == 'view' else [
        (flags, length, [*reply, *[0] * (8 - len(reply))]) for flags, length, reply in spec['callees']]
    deployed = ['0x' + mock['bytecode']['object'] + encode(spec['types'], list(config)).hex()
                for config in configs]
    initial = []
    for account, config in zip(callees, configs, strict=True):
        words = [w for part in config for w in (part if isinstance(part, list) else [int(part)])]
        initial += [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + value.to_bytes(32, 'big').hex())
                    for slot, value in enumerate(words) if value]
    calls, failures = plan(case, transactions, seed, caller, [*callees, EMPTY, SENDER], only)
    write_json(directory / 'transactions.json', calls)
    codeless = [str(int(EMPTY, 16)), str(int(SENDER, 16))]

    def adapters(name, configured, empty):
        return {
            'source': EVM(directory / name / 'A', ['0x' + contract['bytecode']['object'], *deployed], initial),
            'model': Denote(directory / name / 'B', driver, caller, initial,
                            byte_call_environment={
                                'program': spec['program'], 'gas': '1000000',
                                'accounts': [str(int(a, 16)) for a in configured], 'emptyAccounts': empty},
                            account_code=[(account, runtime) for account in callees]),
            'compiled': EVM(directory / name / 'C', [
                '0x' + next(iter(generated.values()))['evm']['bytecode']['object'], *deployed], initial)}

    routes = adapters('campaign', callees, codeless)
    result = replay_three_routes(calls, routes)
    report = {'case': case, 'cell': label, 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, routes)['divergences'],
                                  max_attempts=shrink_attempts)
        report['reduced'] = reduced
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    check_failures(case, calls, failures, result['observations']['source'],
                   {a.lower() for a in callees}, only)
    # Negative control: the first callee is an account without code on the model route only.
    control = replay_three_routes(calls[:1], adapters(
        'negative-control', callees[1:], [*codeless, str(int(callees[0], 16))]))
    if not control['divergences']:
        raise HarnessError(f'{label}: negative control went undetected')
    report['negativeControl'] = {'transactions': 1, 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    from .engine import write_json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', action='append', choices=list(CASES))
    parser.add_argument('--transactions', type=int,
                        help='per case; default and minimum: MINIMUM_TRANSACTIONS_BY_CASE of the case')
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--only', action='append', choices=[*VIEW_ENTRIES, *CALL_ENTRIES],
                        help='restrict the plan to these entry points (mutation runs)')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    cases = args.case or list(CASES)
    for case in cases:
        if not args.only and (args.transactions or MAX_WORD) < MINIMUM_TRANSACTIONS_BY_CASE[case]:
            parser.error(f'{case}: at least {MINIMUM_TRANSACTIONS_BY_CASE[case]} transactions cover every '
                         'entry point and callee')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='calldata-element-call-argument-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    for case in cases:
        for cell in selected:
            # A single selected case and cell writes its campaign at `--output` itself (mutation runs).
            directory = output if len(cases) == 1 and len(selected) == 1 else output / case / cell[0]
            code, report = campaign(directory, case, cell,
                                    args.transactions or MINIMUM_TRANSACTIONS_BY_CASE[case],
                                    args.seed, args.shrink_attempts, args.only)
            verdict = 'AGREE' if code == 0 else 'DIVERGE'
            summary.append({'case': case, 'cell': cell[0], 'verdict': verdict,
                            'reduced': report.get('reduced')})
            write_json(output / 'summary.json', summary)
            print(f'{verdict} calldata-element-call-argument {case} [{cell[0]}]', flush=True)
            if code:
                raise SystemExit(f'calldata element call argument divergence ({case}, {cell[0]}): {output}')
    print(f'calldata element call argument A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
