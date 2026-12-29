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

# Only the standard library at import time: `suite.py` reads `MINIMUM_TRANSACTIONS` without the
# differential virtualenv. The campaign helpers (eth_abi, eth_utils, rlp) load in `_shared`.

HOOK = Path('Contracts/SolidityImportSmoke/ReentrantCallbackHook.sol')
HOOK_CONTRACT = 'ReentrantCallbackHook'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
REVERT_AFTER, NO_CALLBACK, PURE_WORD, RETURN_DATA, COMPLEMENT, SHIFTED = 1, 2, 4, 16, 32, 64
POKE, REFUSE, PING = 'poke(uint256)', 'refuse()', 'ping()'
POKED = 77
WITNESS_HOOK = 4
CELLS = [
    # (label, solc binary, importer solc long version, viaIR)
    ('0.8.34-via-ir', 'solc-0.8.34', '0.8.34+commit.80d5c536', True),
    ('0.8.34-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', False),
    ('0.8.38-via-ir', 'solc-0.8.38', '0.8.38+commit.1835d247', True),
    ('0.8.38-legacy', 'solc-0.8.38', '0.8.38+commit.1835d247', False),
]


def _shared():
    from . import check_value_call_post_state as shared
    return shared


def returning(size, base, flags=0):
    """Flag bit 4: return `size` bytes whose `i`-th word is `base + i` (shifted left by 128 bits
    with bit 6, then complemented with bit 5)."""
    return flags | RETURN_DATA | (size << 8) | (base << 16)


def address_entry(signature):
    return (signature, lambda target: (['address'], [target]))


# Hook configurations: (callback signature or None, argument count, arg0, arg1, arg2, flags).
# Index WITNESS_HOOK re-enters, then returns the words (5, 6).
WORD_HOOKS = [
    (None, 0, 0, 0, 0, NO_CALLBACK),                              # 0 empty success data
    (None, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),               # 1 empty revert
    (None, 0, 42, 0, 0, PURE_WORD),                               # 2 32-byte view word
    (None, 0, 0, 0, 0, returning(64, 7, NO_CALLBACK)),            # 3 exact (7, 8)
    (POKE, 1, POKED, 0, 0, returning(64, 5)),                     # 4 re-enters, then (5, 6)
    (REFUSE, 0, 0, 0, 0, returning(64, 5)),                       # 5 bubbles Refused(9)
    (POKE, 1, POKED, 0, 0, returning(64, 5, REVERT_AFTER)),       # 6 re-enters, then reverts
    (None, 0, 0, 0, 0, returning(31, 7, NO_CALLBACK)),            # 7 short
    (None, 0, 0, 0, 0, returning(96, 1, NO_CALLBACK)),            # 8 long (1, 2, 3)
    (None, 0, 0, 0, 0, returning(64, 2**160, NO_CALLBACK)),       # 9 dirty address word
    (None, 0, 0, 0, 0, returning(32, 2, NO_CALLBACK)),            # 10 dirty bool word
    (POKE, 1, POKED, 0, 0, 0),                                    # 11 re-enters, returns nothing
]
NARROW_HOOKS = WORD_HOOKS[:6] + [
    WORD_HOOKS[7],                                                # 6 short
    WORD_HOOKS[9],                                                # 7 2^160: dirty but for bytes16
    WORD_HOOKS[10],                                               # 8 2: dirty bool and bytes1
    (None, 0, 0, 0, 0, returning(32, 0, NO_CALLBACK | COMPLEMENT)),     # 9 -1
    (None, 0, 0, 0, 0, returning(32, 127, NO_CALLBACK | COMPLEMENT)),   # 10 -128
    (None, 0, 0, 0, 0, returning(32, 128, NO_CALLBACK | COMPLEMENT)),   # 11 -129
    (None, 0, 0, 0, 0, returning(32, 0xab << 120, NO_CALLBACK | SHIFTED)),  # 12 0xab << 248
    (None, 0, 0, 0, 0, returning(32, 1, NO_CALLBACK | SHIFTED)),        # 13 1 << 128
    (None, 0, 0, 0, 0, returning(32, 3, NO_CALLBACK)),            # 14 enum bound
    (None, 0, 0, 0, 0, returning(32, 255, NO_CALLBACK)),          # 15 uint8 max, dirty int8
    (None, 0, 0, 0, 0, returning(32, 256, NO_CALLBACK)),          # 16 dirty uint8
]
STATELESS_HOOKS = [
    (PING, 0, 0, 0, 0, returning(64, 5)) if index == WITNESS_HOOK else
    (PING, 0, 0, 0, 0, returning(64, 5, REVERT_AFTER)) if index == 6 else
    (PING, 0, 0, 0, 0, 0) if index == 11 else hook
    for index, hook in enumerate(WORD_HOOKS)]


def slot_check(*expected):
    """The witness left each `(slot, value)` of the caller and the hook answered one call."""
    def check(caller, accounts, rows):
        shared = _shared()
        first = rows[0]
        if first['status'] != 'ok':
            return f'witness {first["status"]}'
        for slot, value in expected:
            if shared.slot_word(first, caller, slot) != value:
                return f'witness left slot {slot} = {shared.slot_word(first, caller, slot)}, not {value}'
        if shared.hook_count(first, accounts[WITNESS_HOOK]) != 1:
            return 'witness hook did not answer exactly one call'
        return None
    return check


def log_check(caller, accounts, rows):
    """The callback's `Pinged()` log precedes the caller's `Seen(5)`."""
    from eth_utils import keccak
    first = rows[0]
    if first['status'] != 'ok':
        return f'witness {first["status"]}'
    pinged = '0x' + keccak(text='Pinged()').hex()
    seen = '0x' + keccak(text='Seen(uint256)').hex()
    topics = [event['topics'][:1] for event in first['events']]
    if topics != [[pinged], [seen]] or int(first['events'][1]['data'], 16) != 5:
        return f'witness logs {first["events"]} are not Pinged() then Seen(5)'
    if _shared().hook_count(first, accounts[WITNESS_HOOK]) != 1:
        return 'witness hook did not answer exactly one call'
    return None


CASES = {
    # `NonviewTypedCallSequence.sol`: total (slot 0) and seen (slot 1); the witness
    # `zeroParam` leaves total = 77 (re-entry) and seen = 77 + 5.
    'word': {
        'fixture': 'Contracts/SolidityImportSmoke/NonviewTypedCallSequence.sol',
        'contract': 'NonviewTypedCallSequence',
        'entry_points': [
            address_entry('zeroParam(address)'), address_entry('ignoredWord(address)'),
            address_entry('ignoredBool(address)'), address_entry('ownerWord(address)'),
            address_entry('compound(address)'), address_entry('mappingKey(address)'),
            address_entry('multiWord(address)'),
            ('conditional(address,bool)', lambda target: (['address', 'bool'], [target, True])),
            ('conditional(address,bool)', lambda target: (['address', 'bool'], [target, False])),
        ],
        'callbacks': [POKE, REFUSE], 'hooks': WORD_HOOKS, 'poke': True,
        'witness': slot_check((0, POKED), (1, POKED + 5)),
    },
    # `NonviewTypedCallNarrowSequence.sol`: total, seen, mark (slots 0-2); the witness
    # `smallWord` leaves total = mark = 77 and seen = 5.
    'narrow': {
        'fixture': 'Contracts/SolidityImportSmoke/NonviewTypedCallNarrowSequence.sol',
        'contract': 'NonviewTypedCallNarrowSequence',
        'entry_points': [address_entry(f'{name}(address)') for name in (
            'smallWord', 'signedSmallWord', 'signedHalfWord', 'signedWideWord', 'fixedSmallWord',
            'fixedSelectorWord', 'fixedHalfWord', 'modeWord', 'peerWord', 'discardedSigned',
            'discardedMode', 'paidWord', 'paidPairWords')],
        'callbacks': [POKE, REFUSE], 'hooks': NARROW_HOOKS, 'poke': True,
        'witness': slot_check((0, POKED), (1, 5), (2, POKED)),
    },
    # `NonviewTypedCallStatelessSequence.sol`: no storage; the witness `statelessWord` logs the
    # callback's `Pinged()` before its own `Seen(5)`.
    'stateless': {
        'fixture': 'Contracts/SolidityImportSmoke/NonviewTypedCallStatelessSequence.sol',
        'contract': 'NonviewTypedCallStatelessSequence',
        'entry_points': [address_entry(f'{name}(address)') for name in (
            'statelessWord', 'statelessReturn', 'statelessFlag', 'statelessPair')] + [
            ('statelessBytes(address,bytes)',
             lambda target: (['address', 'bytes'], [target, bytes(range(1, 38))]))],
        'callbacks': [PING, REFUSE], 'hooks': STATELESS_HOOKS, 'poke': False,
        'witness': log_check,
    },
}


def case_minimum(spec):
    """The witness, every entry point against every hook, the code-less account and the EOA,
    and (with `poke`) one `poke` after each entry point."""
    targets = len(spec['hooks']) + 2
    return 1 + len(spec['entry_points']) * (targets + (1 if spec['poke'] else 0))


# The fewest transactions each case accepts.
MINIMUM_TRANSACTIONS_BY_CASE = {name: case_minimum(spec) for name, spec in CASES.items()}
# The fewest the module accepts whatever the case; `suite.py` registers every case with at least
# that many (`campaign_minimum`, #3026).
MINIMUM_TRANSACTIONS = max(MINIMUM_TRANSACTIONS_BY_CASE.values())


def functions(spec):
    return spec['callbacks'] + sorted({signature for signature, _ in spec['entry_points']}) + (
        [POKE] if spec['poke'] and POKE not in spec['callbacks'] else [])


def hook_words(spec):
    shared = _shared()
    return [(shared.selector(signature) if signature else 0, *rest)
            for signature, *rest in spec['hooks']]


def plan(spec, count, seed, caller, accounts):
    """The re-entering witness first, every entry point against every callee, then random calls."""
    make_call = _shared().make_call
    targets = [*accounts, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(accounts) + 2
    entry_points = spec['entry_points']

    def add(signature, types, values):
        make_call(calls, caller, first_block, signature, types, values)

    add(entry_points[0][0], *entry_points[0][1](accounts[WITNESS_HOOK]))
    for signature, arguments in entry_points:
        for target in targets:
            add(signature, *arguments(target))
        if spec['poke']:
            add(POKE, ['uint256'], [rng.getrandbits(8)])
    while len(calls) < count:
        if spec['poke'] and rng.random() < 0.2:
            add(POKE, ['uint256'], [rng.getrandbits(8)])
        else:
            signature, arguments = rng.choice(entry_points)
            add(signature, *arguments(rng.choice(targets)))
    return calls


def driver_text(directory, spec, solc_version, via_ir, evm='osaka'):
    name = 'NonviewTypedCallModel'
    listed = ''.join(f'  function {signature}\n' for signature in functions(spec))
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
  using {{ solc := "{solc_version}", evmVersion := "{evm}", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {spec['contract']}
{listed}def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end {name}

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile {name}.model selectors .{evm})
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run {name}.model {name}.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.ReentrantCallResponderMocks.configure
          {name}.model {name}.oracle)
'''


def campaign(directory, spec, cell, transactions, seed, shrink_attempts, evm='osaka'):
    """Run one case in one cell and its negative control; returns (exit code, report). `evm` is
    the target EVM version (`cancun` for compilers older than 0.8.30)."""
    from eth_abi import encode
    from .anvil import SequenceAdapter as EVM
    from .denote import SequenceAdapter as Denote
    from .engine import HarnessError, command, solc_compile, write_json
    from .stateful import replay_three_routes, shrink_sequence
    shared = _shared()
    address, cell_source = shared.address, shared.cell_source
    label, solc_binary, solc_version, via_ir = cell
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    source = cell_source((root / spec['fixture']).read_text(), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, spec, solc_version, via_ir, evm))
    settings = {'evmVersion': evm, 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        # The hook pins `pragma solidity 0.8.34;` too; it is rewritten the same way.
        'sources': {'Sequence.sol': {'content': source},
                    HOOK.name: {'content': cell_source((root / HOOK).read_text(), solc_binary)}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][spec['contract']]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in functions(spec)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    mock = compiled[HOOK.name][HOOK_CONTRACT]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    configs = hook_words(spec)
    accounts = [address(i + 1) for i in range(len(configs))]
    deployed = ['0x' + mock['bytecode']['object'] + encode(['uint256'] * 6, list(hook)).hex()
                for hook in configs]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, hook in zip(accounts, configs, strict=True)
               for slot, value in enumerate(hook) if value]
    calls = plan(spec, transactions, seed, caller, accounts)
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
    problem = shared.reverts_with_data(caller, result['observations']['source'])
    if problem:
        raise HarnessError(f'{label}: {problem}')
    for route, observed in result['observations'].items():
        problem = spec['witness'](caller, accounts, observed)
        if problem:
            raise HarnessError(f'{label} {route}: {problem}')
    # Negative control: the hooks are accounts without code on the model route only.
    skipped = {'program': 'reentrant-callback-v1', 'accounts': [],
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
    from .engine import write_json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', action='append', choices=sorted(CASES))
    parser.add_argument('--transactions', type=int,
                        help='per case; default and minimum: MINIMUM_TRANSACTIONS_BY_CASE of the case')
    parser.add_argument('--seed', type=int, default=2842)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--keep-going', action='store_true',
                        help='run every selected cell and report all divergences')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    names = args.case or list(CASES)
    for name in names:
        if args.transactions is not None and args.transactions < MINIMUM_TRANSACTIONS_BY_CASE[name]:
            parser.error(f'{name}: at least {MINIMUM_TRANSACTIONS_BY_CASE[name]} transactions cover every '
                         'entry point and callee')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='nonview-typed-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    failed = False
    for name in names:
        for cell in selected:
            # A single selected case and cell writes its campaign at `--output` itself
            # (mutation runs).
            directory = output if len(names) == 1 and len(selected) == 1 else output / name / cell[0]
            transactions = args.transactions or MINIMUM_TRANSACTIONS_BY_CASE[name]
            code, report = campaign(directory, CASES[name], cell, transactions, args.seed,
                                    args.shrink_attempts)
            verdict = 'AGREE' if code == 0 else 'DIVERGE'
            summary.append({'case': name, 'cell': cell[0], 'verdict': verdict,
                            'reduced': report.get('reduced')})
            write_json(output / 'summary.json', summary)
            print(f'{verdict} nonview-typed-call {name} [{cell[0]}]', flush=True)
            if code:
                failed = True
                if not args.keep_going:
                    raise SystemExit(f'nonview typed call divergence ({name}, {cell[0]}): {output}')
    if failed:
        raise SystemExit(f'nonview typed call divergence: {output}')
    print(f'nonview typed call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
