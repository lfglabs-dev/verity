"""Typed `view` calls inside encoded arguments (#3265): source EVM, Denote and compiled model.

`EncodedCallArgumentSequence.sol` puts a `view` interface call inside an argument of another
typed external call (void, value-returning, `payable`, `view`), of `abi.encode`, `abi.encodeCall`,
`abi.encodeWithSelector`, `abi.encodeWithSignature` and `abi.encodePacked`, of event data and of a
custom error, as the selector of `abi.encodeWithSelector`, and inside root `return` tuples: beside parameters, storage and mapping reads,
checked arithmetic, reverting helpers, `bytes` and array buffers, calldata arrays and storage
strings, and inside a product, a conditional, another call and an internal helper.

Callees are `RecordingReplyResponder.sol` accounts (`recording-reply-responder-v1` in Denote).
The view callee answers one word, more words than expected, 31 bytes, a revert with data, an
empty revert or a word no narrow type admits; it is also an account without code, and a recording
account, which halts under `STATICCALL`. The outer callee records its calldata size and first four
calldata words, so a wrong, dropped, late or overwritten argument is compared; its own reply is
exact, short, empty or a revert with data. Its parameterless `count()` answers how many calls it
has recorded, so a view call beside a state-changing sibling shows which of the two ran first.
`broken` holds an invalid storage string (`Panic(0x22)` while encoding) and `encodeCalldataArray`
receives elements above 255 (an empty revert while encoding): both must lose to the view call's
revert, which solc runs first.

The `receiver*` entries call `receiver.f(argument)` through `using for`, with a call, a hashed
encoding of a call, a division, a revert, an index, an enum conversion or a storage string on
either side. Legacy solc evaluates and converts the receiver after the arguments, via-IR before
them; `receiver_witness` pins which of the two failures solc reports on each pipeline.

Cells: solc 0.8.24, 0.8.28 (EVM `cancun`) and 0.8.34 (`osaka`), each via-IR and legacy. The witness
checks the recorded calldata on every route: `put(_ping(t), count())` sends `(8, 1)` and
`put(count(), _ping(t))` sends `(2, 9)`. Negative control: the view callee is an account without
code on the model route only, and the model must diverge.
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

# Only the standard library at import time: `suite.py` reads `MINIMUM_TRANSACTIONS` without the
# differential virtualenv.

FIXTURE = Path('Contracts/SolidityImportSmoke/EncodedCallArgumentSequence.sol')
CONTRACT = 'EncodedCallArgumentSequence'
RESPONDER = Path('Contracts/SolidityImportSmoke/RecordingReplyResponder.sol')
RESPONDER_CONTRACT = 'RecordingReplyResponder'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
MAX_WORD = (1 << 256) - 1
# A set low bit marks a long string, whose length must be at least 32; this word says 31.
BROKEN_SLOT, INVALID_LENGTH_WORD = 6, 0x3f
CELLS = [
    # (label, solc binary, importer solc long version, viaIR, EVM version)
    ('0.8.24-via-ir', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', True, 'cancun'),
    ('0.8.24-legacy', 'solc-0.8.24', '0.8.24+commit.e11b9ed9', False, 'cancun'),
    ('0.8.28-via-ir', 'solc-0.8.28', '0.8.28+commit.7893614a', True, 'cancun'),
    ('0.8.28-legacy', 'solc-0.8.28', '0.8.28+commit.7893614a', False, 'cancun'),
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True, 'osaka'),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False, 'osaka'),
]
REVERTS, VIEW, COUNTER = 1, 2, 4
REFUSAL = 0x5a1e0ffa << 224 | 0xbeef  # raw revert data: four selector bytes, then a word's tail
# (flags, reply length, reply words)
VIEWS = [
    (VIEW, 32, (7,)),                       # 0 one word
    (VIEW, 32, (1,)),                       # 1 one word valid for every type
    (VIEW, 96, (9, 0xdead, 0xbeef)),        # 2 long
    (VIEW, 31, (5,)),                       # 3 short
    (VIEW | REVERTS, 36, (REFUSAL, 3)),     # 4 reverts with data
    (VIEW | REVERTS, 0, ()),                # 5 reverts empty
    (VIEW, 32, ((1 << 160) + 257,)),        # 6 dirty for `uint8`, `bool` and `address`
    (VIEW, 32, (0x5a1e0ffa << 224,)),       # 7 one `bytes4`
]
TARGETS = [
    (COUNTER, 64, (11, 22)),                # 0 accepts, answers two words
    (COUNTER, 31, (5,)),                    # 1 short
    (COUNTER, 0, ()),                       # 2 empty success
    (COUNTER | REVERTS, 68, (REFUSAL, 4, 5)),  # 3 reverts with data
]
ACCOUNTS = VIEWS + TARGETS

T, X = 'address', 'uint256'
OUTER = [
    ('wrapProduct', (T, X)), ('wrapProductLeft', (T, X)), ('wrapOperandOrder', (T, X)),
    ('putCallThenGuard', (T, X)), ('putGuardThenCall', (T, X)), ('putCallThenPanic', (T, X)),
    ('putPanicThenCall', (T, X)), ('putTwoCalls', (T,)), ('putPingThenCount', (T,)),
    ('putCountThenPing', (T,)), ('putStorage', (T, X)), ('putNested', (T, X)), ('payCall', (T,)),
    ('noteBytes', (T, 'bytes')), ('noteMemory', (T, X)), ('sumStatic', (T, X)),
    ('pairStatic', (T, X)), ('lowLevel', (T, X)),
]
ENCODED = [
    ('encodeCallData', (X,)), ('encodeCallBytes', (X,)), ('encodeWords', (X,)),
    ('encodeWordsLeft', (X,)), ('encodeSelector', (X,)), ('encodeSelectorCall', (X,)),
    ('encodeSignature', (X,)),
    ('encodePacked', (X,)), ('encodeNested', (X,)), ('encodeMemory', (X,)),
    ('encodeCalldataArray', ('uint8[]',)), ('encodeLabel', (X,)), ('emitNoted', (X, 'bytes')),
    ('revertDescribed', (X,)), ('returnTuple', (X,)), ('returnCalls', (X,)),
]
# `receiver.f(argument)`: (types, word, revert data on legacy, on via-IR) with both sides failing.
CALL, DIVISION, OVERFLOW, REFUSED = 'call', 'panic 0x12', 'panic 0x11', 'Refused(0)'
RECEIVERS = {
    'receiverCall': ((X,), 0, DIVISION, CALL),
    'receiverArgumentCall': ((X,), 0, CALL, DIVISION),
    'receiverHashed': ((X,), 0, DIVISION, CALL),
    'receiverHashedArgument': ((X,), 0, CALL, DIVISION),
    'receiverHashedEncoded': ((X,), 0, DIVISION, CALL),
    'receiverHashedEncodedArgument': ((X,), 0, CALL, DIVISION),
    'receiverHashedAssigned': ((X,), 0, DIVISION, CALL),
    'receiverHashedPut': ((T, X), 0, DIVISION, CALL),
    'receiverPackedPut': ((T, X), 0, DIVISION, CALL),
    'receiverChained': ((X,), 0, REFUSED, CALL),
    'receiverNested': ((X,), 0, REFUSED, DIVISION),
    'receiverHelpers': ((X,), 0, DIVISION, REFUSED),
    'receiverEnum': ((X,), MAX_WORD, OVERFLOW, 'panic 0x21'),
    'receiverIndex': ((X,), MAX_WORD, OVERFLOW, 'panic 0x32'),
    'receiverStorageRead': ((X,), MAX_WORD, OVERFLOW, OVERFLOW),
    'receiverVoid': ((X,), 0, DIVISION, CALL),
    'receiverTuple': ((X,), 0, DIVISION, CALL),
    'receiverBytes': ((X,), 0, DIVISION, CALL),
    'receiverString': ((X,), 0, DIVISION, 'panic 0x22'),
    'receiverStringArgument': ((X,), 0, 'panic 0x22', DIVISION),
    'receiverLabel': ((X,), 0, DIVISION, DIVISION),
}
ENTRIES = OUTER + ENCODED + [(name, row[0]) for name, row in RECEIVERS.items()]
ALWAYS_REVERT = {'encodeLabel', 'receiverString', 'receiverStringArgument'}
CONFIGURE = 'configure(address,uint256,uint256,string)'
LABEL = 'a label longer than thirty-one bytes, in two slots'
DATA = bytes(range(1, 38))


def signature(name, types):
    return f'{name}({",".join(types)})'


def functions():
    return [CONFIGURE] + [signature(name, types) for name, types in ENTRIES]


def scripted():
    """The witness and one call of every entry for each relevant callee and boundary word:
    `(function, argument tuple)` with `('view', i)` / `('target', i)` naming an account."""
    rows = [(CONFIGURE, (('view', 0), 3, 7, LABEL)),
            ('putPingThenCount(address)', (('target', 0),)),
            ('putCountThenPing(address)', (('target', 0),))]

    def entry(name, types, target, x):
        values = []
        for ty in types:
            values.append({'address': target, 'uint256': x, 'bytes': DATA[:x % 38],
                           'uint8[]': [1, 255] if x == 3 else [1, 256]}[ty])
        rows.append((signature(name, types), tuple(values)))

    callees = [('view', i) for i in range(len(VIEWS))] + [('target', 0), ('empty', 0), ('sender', 0)]
    for index, view in enumerate(callees):
        rows.append((CONFIGURE, (view, 3, 7, LABEL if index % 2 else 'short')))
        for name, types in OUTER + ENCODED:
            entry(name, types, ('target', 0), 3)
            # A word that makes `x + 1`, `x * rate` or `_guard(x)` fail, and calldata or
            # storage that fails while encoding, against an answering and a reverting callee.
            if index in (0, 4, 6, 7) and (X in types or 'uint8[]' in types):
                for x in (0, 1, MAX_WORD):
                    entry(name, types, ('target', 0), x)
        # An answering and a reverting callee, with every word that makes the other side fail.
        if index in (0, 4):
            for name, (types, *_) in RECEIVERS.items():
                for x in (0, 1, MAX_WORD):
                    entry(name, types, ('target', 0), x)
        if index == 0:
            for name, types in OUTER:
                for target in (('target', 1), ('target', 2), ('target', 3), ('empty', 0), ('sender', 0)):
                    entry(name, types, target, 3)
            # A recording account halts under `STATICCALL`; these outer calls need `VIEW` replies.
            for name, types in OUTER:
                if name.endswith('Static'):
                    for i in range(len(VIEWS)):
                        entry(name, types, ('view', i), 3)
    return rows


MINIMUM_TRANSACTIONS = 974


def driver_text(directory, solc_version, via_ir, evm):
    listed = ''.join(f'  function {name}\n' for name in functions())
    return f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace EncodedCallArgumentModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_version}", evmVersion := "{evm}", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CONTRACT}
{listed}def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end EncodedCallArgumentModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept
        (Compiler.CompilationModel.compile EncodedCallArgumentModel.model selectors .{evm})
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run EncodedCallArgumentModel.model
        EncodedCallArgumentModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
'''


def plan(count, seed, caller, named, only=None):
    from .check_value_call_post_state import make_call
    calls = []

    def add(row):
        name, values = row
        # Array elements are encoded as full words, so that a narrow one can be out of range.
        types = [ty.replace('uint8[]', 'uint256[]') for ty in name[name.index('(') + 1:-1].split(',')]
        resolved = [named[v[0]][v[1]] if isinstance(v, tuple) else v for v in values]
        make_call(calls, caller, len(ACCOUNTS) + 2, name, types, resolved)

    rows = scripted()
    if only:
        rows = rows[:3] + [row for row in rows[3:] if row[0] == CONFIGURE or row[0].split('(')[0] in only]
    for row in rows:
        add(row)
    rng = random.Random(seed)
    while len(calls) < count:
        if rng.random() < 0.15:
            add((CONFIGURE, (('view', rng.randrange(len(VIEWS))), rng.randrange(4),
                             rng.choice([0, 7, MAX_WORD]), rng.choice(['', 'short', LABEL]))))
        else:
            add(rng.choice(rows[3:]))
    return calls


def recorded_put(row, account, a, b):
    """The outer callee's last recorded call is `put(a, b)`: 68 bytes, then its first words."""
    from eth_abi import encode
    from eth_utils import keccak
    from .check_value_call_post_state import slot_word
    data = keccak(text='put(uint256,uint256)')[:4] + encode(['uint256', 'uint256'], [a, b])
    padded = data + bytes(128 - len(data))
    want = [len(data)] + [int.from_bytes(padded[i:i + 32], 'big') for i in range(0, 96, 32)]
    return [slot_word(row, account, slot) for slot in range(11, 15)] == want


def witness(rows, target):
    if [row['status'] for row in rows[:3]] != ['ok'] * 3:
        return f'witness statuses {[row["status"] for row in rows[:3]]}'
    if not recorded_put(rows[1], target, 8, 1):
        return 'witness: `put(_ping(t), count())` did not send (8, 1)'
    if not recorded_put(rows[2], target, 2, 9):
        return 'witness: `put(count(), _ping(t))` did not send (2, 9)'
    return None


def receiver_witness(rows, via_ir):
    """With both sides failing, solc reports the side `RECEIVERS` names for this pipeline."""
    from .engine import HarnessError
    revert = ((REFUSAL << 256) | 3).to_bytes(64, 'big')[:36]
    data = {CALL: revert, REFUSED: selector_word('Refused(uint256)', 0)}
    observed, reverting = {}, False
    for (name, values), row in zip(scripted(), rows):
        if name == CONFIGURE:
            reverting = values[0] == ('view', 4)
        entry = name.split('(')[0]
        if reverting and entry in RECEIVERS and values[-1] == RECEIVERS[entry][1]:
            observed[entry] = (row['status'], row['data'])
    for entry, (_, _, legacy, via) in RECEIVERS.items():
        failure = via if via_ir else legacy
        want = data.get(failure) or selector_word('Panic(uint256)', int(failure.split()[1], 16))
        if observed.get(entry) != ('revert', '0x' + want.hex()):
            raise HarnessError(f'{entry}: expected {failure}, solc gave {observed.get(entry)}')


def selector_word(text, word):
    from eth_utils import keccak
    return keccak(text=text)[:4] + word.to_bytes(32, 'big')


def coverage(calls, rows, only=None):
    """Every entry succeeds and reverts, except those that always fail."""
    from .engine import HarnessError
    outcomes = {}
    for tx, row in zip(calls, rows, strict=True):
        outcomes.setdefault(tx['function'], set()).add(row['status'])
    for name in only or [name for name, _ in ENTRIES]:
        want = {'revert'} if name in ALWAYS_REVERT else {'ok', 'revert'}
        if not want <= outcomes.get(name, set()):
            raise HarnessError(f'{name} only showed {sorted(outcomes.get(name, set()))}')


def campaign(directory, cell, transactions, seed, shrink_attempts, only=None):
    """Run one cell and its negative control; returns (exit code, report)."""
    from eth_abi import encode
    from .anvil import SequenceAdapter as EVM
    from .denote import SequenceAdapter as Denote
    from .engine import HarnessError, command, solc_compile, write_json
    from .stateful import replay_three_routes, shrink_sequence
    from .check_value_call_post_state import address, cell_source
    label, solc_binary, solc_version, via_ir, evm = cell
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    source = cell_source((root / FIXTURE).read_text(), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, solc_version, via_ir, evm))
    settings = {'evmVersion': evm, 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, RESPONDER.name: {
            'content': cell_source((root / RESPONDER).read_text(), solc_binary)}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    contract = compiled['Sequence.sol'][CONTRACT]['evm']
    write_json(directory / 'selectors.json',
               [int(contract['methodIdentifiers'][name], 16) for name in functions()])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    mock = compiled[RESPONDER.name][RESPONDER_CONTRACT]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    accounts = [address(i + 1) for i in range(len(ACCOUNTS))]
    named = {'view': accounts[:len(VIEWS)], 'target': accounts[len(VIEWS):],
             'empty': [EMPTY], 'sender': [SENDER]}
    padded = [(flags, length, [*reply, *[0] * (8 - len(reply))]) for flags, length, reply in ACCOUNTS]
    deployed = ['0x' + mock['bytecode']['object'] +
                encode(['uint256', 'uint256', 'uint256[8]'], list(config)).hex() for config in padded]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + value.to_bytes(32, 'big').hex())
               for account, (flags, length, reply) in zip(accounts, padded, strict=True)
               for slot, value in enumerate((flags, length, *reply)) if value]
    initial.append((caller, '0x' + BROKEN_SLOT.to_bytes(32, 'big').hex(),
                    '0x' + INVALID_LENGTH_WORD.to_bytes(32, 'big').hex()))
    calls = plan(transactions, seed, caller, named, only)
    write_json(directory / 'transactions.json', calls)
    # Before `configure`, `source` is address 0, an account without code.
    empty = ['0', str(int(EMPTY, 16)), str(int(SENDER, 16))]

    def adapters(name, environment):
        return {
            'source': EVM(directory / name / 'A', ['0x' + contract['bytecode']['object'], *deployed],
                          initial),
            'model': Denote(directory / name / 'B', driver, caller, initial,
                            byte_call_environment=environment,
                            account_code=[(account, runtime) for account in accounts]),
            'compiled': EVM(directory / name / 'C', [
                '0x' + next(iter(generated.values()))['evm']['bytecode']['object'], *deployed], initial)}

    def environment(configured, codeless):
        return {'program': 'recording-reply-responder-v1',
                'accounts': [str(int(a, 16)) for a in configured],
                'emptyAccounts': [str(int(a, 16)) for a in codeless] + empty, 'gas': '1000000'}

    routes = adapters('campaign', environment(accounts, []))
    result = replay_three_routes(calls, routes)
    report = {'cell': label, 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'accounts': [[str(v) for v in config[:2]] for config in ACCOUNTS],
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, routes)['divergences'],
                                  max_attempts=shrink_attempts)
        report['reduced'] = reduced
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    for route, observed in result['observations'].items():
        problem = witness(observed, named['target'][0])
        if problem:
            raise HarnessError(f'{label} {route}: {problem}')
    coverage(calls, result['observations']['source'], only)
    if not only:
        receiver_witness(result['observations']['source'], via_ir)
    # Negative control: the recording callee is an account without code on the model route only.
    skipped = environment([a for a in accounts if a != named['target'][0]], [named['target'][0]])
    control = replay_three_routes(calls[:3], adapters('negative-control', skipped))
    if not control['divergences'] or witness(control['observations']['model'], named['target'][0]) is None:
        raise HarnessError(f'{label}: negative control went undetected')
    report['negativeControl'] = {'transactions': 3, 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    from .engine import write_json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=MINIMUM_TRANSACTIONS)
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--only', action='append',
                        choices=[name for name, _ in ENTRIES],
                        help='restrict the plan to these entry points (mutation runs)')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not args.only and args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every entry point and callee')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='encoded-call-argument-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    for cell in selected:
        # A single selected cell writes its campaign at `--output` itself (mutation runs).
        directory = output if len(selected) == 1 else output / cell[0]
        code, report = campaign(directory, cell, args.transactions, args.seed, args.shrink_attempts,
                                args.only)
        verdict = 'AGREE' if code == 0 else 'DIVERGE'
        summary.append({'cell': cell[0], 'verdict': verdict, 'reduced': report.get('reduced')})
        write_json(output / 'summary.json', summary)
        print(f'{verdict} encoded-call-argument [{cell[0]}]', flush=True)
        if code:
            raise SystemExit(f'encoded call argument divergence ({cell[0]}): {output}')
    print(f'encoded call argument A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
