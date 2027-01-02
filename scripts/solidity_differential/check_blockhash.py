"""`blockhash(n)` (#3265): source EVM, Denote and compiled model.

`BlockHashSequence.sol` reads block hashes alone, as a local, a condition, a stored word, an event
and a call argument, and beside other `abi.encode` / `abi.encodePacked` arguments, where the
argument of `blockhash` can fail or read what a sibling writes. `BlockHashShadowSequence.sol` has
a user function named `blockhash`, which is not the builtin.

A block hash depends on every earlier transaction, so two separate chains would not agree on it:
the source and the compiled contract stand on one owned node and every transaction of the sequence
is sent to both, in the same block (`TwinChain`). The hashes of that chain, read by RPC, are then
given to Denote, those outside the 256-block window and of the current block included: the model
has to answer `0` for them by itself. The sequence runs at low heights, around height 256 and far
above it; `block_zero` compares the first two heights, which no mined transaction can have.

`expected` pins solc's answer: the RPC hash inside the window, `0` outside, and which of two
failing arguments is reported. Controls: a hash changed on the model route must diverge, and a
hash missing there must stop the replay instead of reading as `0`.

Cells: solc 0.8.24, 0.8.28 (EVM `cancun`) and 0.8.34 (`osaka`), each via-IR and legacy.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import sys
import tempfile
import time

# Only the standard library at import time: `suite.py` reads `MINIMUM_TRANSACTIONS`
# without the differential virtualenv.
from .check_encoded_call_argument import CELLS

SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
MAX_WORD = (1 << 256) - 1
X, B, T = 'uint256', 'bool', 'address'
CASES = {
    'builtin': ('BlockHashSequence', {
        'hashOf': (X,), 'previous': (), 'back': (X,), 'wrappingBack': (X,), 'narrow': ('uint64',),
        'nested': (X,), 'bound': (X,), 'known': (X,), 'guarded': (B, X), 'chosen': (B, X),
        'refuse': (X,), 'store': (X,), 'around': (X,), 'emitted': (X,), 'listed': (X, 'bytes32[]'), 'helper': (X,),
        'callArgument': (T, X), 'callArgumentBack': (T, X, X), 'seed': ('bytes1', 'bytes32[]', X),
        'packed': (X, 'uint8'), 'encoded': (X, 'uint8'), 'hashThenDivision': (X, X),
        'divisionThenHash': (X, X), 'encodedHashThenBump': (X,), 'encodedBumpThenHash': (X,),
        'hashThenGuard': (X, X), 'guardThenHash': (X, X), 'memoryThenShift': (X, X),
        'shiftThenMemory': (X, X), 'folded': (X,), 'setTotal': (X,)}),
    'shadow': ('BlockHashShadowSequence', {'hashOf': (X,), 'packed': (X,)}),
}
# `WordStaticOracle` accounts: the reply folds the whole calldata, or the call reverts.
ORACLES = [(0, False, 32, MAX_WORD), (11, True, 65, MAX_WORD)]
ORACLE_SOURCE = 'Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol'
# Blocks 1 and 2 hold the twins, then one block per oracle.
FIRST_BLOCK = 3 + len(ORACLES)
PANIC = (lambda code: ('Panic(uint256)', code))
UNDERFLOW, DIVISION, REFUSED = PANIC(0x11), PANIC(0x12), ('Refused(uint256)', 0)


def height_rows(number):
    """`(function, arguments, expected failure)` at the heights from `number` on. An argument may
    be a function of the transaction's own block number; `...` leaves the outcome open and `None`
    says the call succeeds."""
    def ago(distance):
        return lambda now: (now - distance) & MAX_WORD

    beyond, whole = (lambda now: now + 1), (lambda now: now)
    numbers = [ago(1), ago(2), ago(255), ago(256), ago(257), whole, beyond, 0, 1,
               1 << 64, lambda now: (1 << 64) + now - 1, 1 << 255, MAX_WORD]
    rows = [('hashOf', (n,), None) for n in numbers] + [('previous', (), None)]
    distances = [(d, UNDERFLOW if d > number + 400 else ...) for d in (0, 1, 2, 255, 256, 257, MAX_WORD)]
    distances += [(whole, None), (beyond, UNDERFLOW)]
    rows += [('back', (d,), failure) for d, failure in distances]
    rows += [('wrappingBack', (d,), None) for d, _ in distances]
    rows += [('narrow', (n,), None) for n in (ago(1), whole, 0, (1 << 64) - 1)]
    rows += [('narrow', (lambda now: (1 << 64) + now - 1,), ('', None))]
    near = [ago(1), whole, 0, MAX_WORD - 1]
    for name in ('nested', 'bound', 'known', 'store', 'around', 'emitted', 'helper'):
        rows += [(name, (n,), None) for n in near]
    rows += [('refuse', (ago(1),), ...), ('refuse', (whole,), None)]
    rows += [('emitted', (MAX_WORD,), UNDERFLOW)]
    rows += [('listed', (n, [b'\x03' * 32]), None) for n in near]
    rows += [('listed', (MAX_WORD, []), UNDERFLOW)]
    for name in ('guarded', 'chosen'):
        rows += [(name, (True, 1), None), (name, (True, beyond), UNDERFLOW), (name, (False, beyond), None)]
    for name in ('packed', 'encoded'):
        rows += [(name, (n, 7), None) for n in near]
    for callee in range(len(ORACLES) + 1):
        named = ('callee', callee)
        rows += [('callArgument', (named, ago(1)), ...), ('callArgument', (named, whole), ...),
                 ('callArgumentBack', (named, 1, 2), ...), ('callArgumentBack', (named, beyond, 0), UNDERFLOW),
                 ('callArgumentBack', (named, 1, 0), DIVISION)]
    rows += [('seed', (b'\x07', handles, distance), failure) for handles in ([], [b'\x01' * 32, b'\x02' * 32])
             for distance, failure in ((1, None), (2, None), (0, None), (beyond, UNDERFLOW))]
    for name, first, second in (('hashThenDivision', UNDERFLOW, DIVISION),
                                ('divisionThenHash', DIVISION, UNDERFLOW),
                                ('hashThenGuard', UNDERFLOW, REFUSED), ('guardThenHash', REFUSED, UNDERFLOW)):
        rows += [(name, (1, 2), None), (name, (beyond, 0), first),
                 (name, (1, 0), DIVISION if 'ivision' in name else REFUSED), (name, (beyond, 2), UNDERFLOW)]
    # `total` (or the memory word) is the distance: read before the sibling's write, or after.
    for name in ('encodedHashThenBump', 'encodedBumpThenHash'):
        rows += [('setTotal', (1,), None), (name, (1,), None), ('setTotal', (0,), None), (name, (1,), None),
                 ('setTotal', (lambda now: now + 1,), None), (name, (5,), ...),
                 ('setTotal', (2,), None), (name, (MAX_WORD,), UNDERFLOW)]
    for name in ('memoryThenShift', 'shiftThenMemory'):
        rows += [(name, (1, 1), None), (name, (0, 1), None),
                 (name, (whole, 1), None if name == 'memoryThenShift' else UNDERFLOW),
                 (name, (beyond, 1), UNDERFLOW)]
    rows += [('folded', (0,), None), ('folded', (3,), None)]
    if number < 100:
        rows += [('folded', (lambda now: now + 2,), UNDERFLOW)]
    return rows


def scripted(case):
    """`(block number, function, arguments, expected failure)` of the whole sequence."""
    if case == 'shadow':
        return [(FIRST_BLOCK + index, *row) for index, row in enumerate(
            [('hashOf', (0,), None), ('hashOf', (4,), None), ('hashOf', (MAX_WORD,), UNDERFLOW),
             ('packed', (4,), None), ('packed', (MAX_WORD,), UNDERFLOW)])]
    rows = [(FIRST_BLOCK + index, *row) for index, row in enumerate(height_rows(FIRST_BLOCK))]
    # The first heights whose window does not reach block 0 any more.
    edge = 255
    if rows[-1][0] >= edge:
        raise ValueError('the low heights run into height 256')
    rows += [(edge + index, 'hashOf', (n,), None) for index, n in enumerate((0, 0, 0, 2, 3, 3))]
    rows += [(600 + index, *row) for index, row in enumerate(height_rows(600))]
    return rows


MINIMUM_TRANSACTIONS_BY_CASE = {case: len(scripted(case)) for case in CASES}
MINIMUM_TRANSACTIONS = max(MINIMUM_TRANSACTIONS_BY_CASE.values())


def signature(case, name):
    return f'{name}({",".join(CASES[case][1][name])})'


def functions(case):
    return [signature(case, name) for name in CASES[case][1]]


def driver_text(directory, case, solc_version, via_ir, evm):
    listed = ''.join(f'  function {name}\n' for name in functions(case))
    return f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace BlockHashModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_version}", evmVersion := "{evm}", viaIR := {str(via_ir).lower()},
          optimizerRuns := some 466, bytecodeHash := "none" }}
  contract {CASES[case][0]}
{listed}def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end BlockHashModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept
        (Compiler.CompilationModel.compile BlockHashModel.model selectors .{evm})
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run BlockHashModel.model
        BlockHashModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
'''


def plan(case, count, seed, target, callees, only=None):
    """The scripted transactions, then random reads far above height 256; returns
    `(transactions, expected failures)`."""
    from eth_abi import encode
    from eth_utils import keccak
    rows = [row for row in scripted(case) if not only or row[1] in only or row[1] == 'setTotal']
    rng = random.Random(seed)
    names = [n for n in ('hashOf', 'packed', 'encoded', 'store') if n in CASES[case][1] and (not only or n in only)]
    while len(rows) < count and names:
        number, name = rows[-1][0] + 1, rng.choice(names)
        n = number - rng.choice([0, 1, rng.randrange(257), 255, 256, 257, rng.randrange(600)])
        rows.append((number, name, (max(n, 0), 7)[:len(CASES[case][1][name])], ...))
    calls = []
    for index, (number, name, values, _) in enumerate(rows):
        def resolve(value):
            if callable(value):
                return value(number)
            return int(callees[value[1]], 16) if isinstance(value, tuple) else value
        types = [X if ty in (T, 'uint64') else ty for ty in CASES[case][1][name]]
        encoded = encode(types, [resolve(value) for value in values])
        calls.append({'id': str(index), 'function': name, 'sender': SENDER, 'target': target,
                      'args': [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)],
                      'data': '0x' + keccak(text=signature(case, name))[:4].hex() + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index, 'blockNumber': number})
    return calls, [row[3] for row in rows]


class TwinChain:
    """The source and compiled contracts on one owned node, every transaction sent to both in one
    block. `source` runs the chain and gives its block hashes to `on_hashes`; `compiled` returns
    the twin's observations of that same run, under the source contract's address."""

    def __init__(self, directory, codes, twins, storage, on_hashes):
        self.directory, self.codes, self.twins = Path(directory), tuple(codes), tuple(twins)
        self.storage, self.on_hashes = storage, on_hashes
        self.runs, self.last = 0, None

    def deploy(self, node):
        from .engine import HarnessError
        deployer = node.rpc('eth_accounts')[0]
        for code in self.codes:
            if node.transact({'from': deployer, 'data': code, 'gas': hex(10000000)})['receipt']['status'] != '0x1':
                raise HarnessError('fixture deployment failed')
        for account, slot, value in self.storage:
            node.rpc('anvil_setStorageAt', account, slot, value)

    def mine_pair(self, node, transaction):
        """Mine `transaction` to both twins in one block; returns their two trace records."""
        from .anvil import RPC_SECONDS
        from .engine import HarnessError
        node.rpc('evm_setAutomine', False)
        hashes = [node.rpc('eth_sendTransaction', {
            'from': transaction['sender'], 'to': twin, 'data': transaction['data'],
            'value': transaction['value'], 'gas': hex(10000000)}) for twin in self.twins]
        node.rpc('evm_setNextBlockTimestamp', transaction['timestamp'])
        node.rpc('evm_mine')
        node.rpc('evm_setAutomine', True)
        records = []
        for index, txhash in enumerate(hashes):
            deadline, receipt = time.monotonic() + RPC_SECONDS, None
            while receipt is None and time.monotonic() < deadline:
                receipt = node.rpc('eth_getTransactionReceipt', txhash)
            block = node.rpc('eth_getBlockByNumber', hex(transaction['blockNumber']), False)
            if (receipt is None or receipt['blockHash'] != block['hash']
                    or int(receipt['transactionIndex'], 16) != index
                    or int(block['timestamp'], 16) != transaction['timestamp']):
                raise HarnessError('the twins were not mined together in the requested block')
            records.append({'receipt': receipt} | {key: node.rpc(
                'debug_traceTransaction', txhash, {'tracer': tracer})
                for key, tracer in (('call', 'callTracer'), ('prestate', 'prestateTracer'))})
        return records

    def renamed(self, row, old, new):
        def account(value):
            return new if value == old else value
        return {**row, 'touched': sorted([account(a), s] for a, s in row['touched']),
                'storage': sorted([account(a), s, v] for a, s, v in row['storage']),
                'events': [{**event, 'address': account(event['address'])} for event in row['events']]}

    def source(self, transactions, slots):
        from .anvil import Anvil
        from .engine import HarnessError, write_json
        directory = self.directory / str(self.runs)
        self.runs += 1
        first, second = self.twins
        rows = ([], [])
        with Anvil(directory) as node:
            self.deploy(node)
            for transaction, planned in zip(transactions, slots, strict=True):
                height = int(node.rpc('eth_blockNumber'), 16)
                if transaction['blockNumber'] <= height:
                    raise HarnessError('requested block number precedes transaction position')
                if transaction['blockNumber'] > height + 1:
                    node.rpc('anvil_mine', hex(transaction['blockNumber'] - height - 1), '0x0')
                records = self.mine_pair(node, transaction)
                rows[0].append(node.observe(records[0], transaction['id'], planned))
                swapped = [[second if a == first else a, s] for a, s in planned]
                rows[1].append(self.renamed(node.observe(records[1], transaction['id'], swapped),
                                            second, first))
            height = int(node.rpc('eth_blockNumber'), 16)
            hashes = [(n, node.rpc('eth_getBlockByNumber', hex(n), False)['hash'])
                      for n in range(height + 1)]
        write_json(directory / 'hashes.json', hashes)
        self.on_hashes(hashes)
        self.last = (json.dumps([transactions, slots]), rows[1])
        return rows[0]

    def compiled(self, transactions, slots):
        from .engine import HarnessError
        if self.last is None or self.last[0] != json.dumps([transactions, slots]):
            raise HarnessError('the compiled twin was not run with this sequence')
        return self.last[1]


def expected_word(number, now, hashes):
    """EVM `BLOCKHASH(number)` in block `now` of a chain with these hashes."""
    return hashes[number] if number < now <= number + 256 else '0x' + '00' * 32


def check_source(case, calls, failures, observed, hashes, only=None):
    """Route A answers what `expected_word` and the script say, over every kind of block."""
    from eth_utils import keccak
    from .engine import HarnessError
    kinds, passed = set(), set()
    for call, failure, row in zip(calls, failures, observed, strict=True):
        name, now = call['function'], call['blockNumber']
        if row['status'] == 'ok':
            passed.add(name)
        if case == 'builtin' and name == 'hashOf':
            n = call['args'][0]
            kinds.add('current' if n == now else 'later' if n > now else
                      'oldest' if n + 256 == now else 'older' if n + 256 < now else 'recent')
            if row['data'] != expected_word(n, now, hashes):
                raise HarnessError(f'{call["id"]}: blockhash({n}) in block {now} answered {row["data"]}')
        if failure is ...:
            continue
        want = ('ok', row['data'])
        if failure is not None:
            text, argument = failure
            want = ('revert', '0x' + (keccak(text=text)[:4].hex() + argument.to_bytes(32, 'big').hex()
                                      if text else ''))
        if (row['status'], row['data']) != want:
            raise HarnessError(f'{call["id"]} {name}: expected {failure}, got {row["status"]} {row["data"]}')
    if case == 'builtin' and not only and kinds != {'current', 'later', 'oldest', 'older', 'recent'}:
        raise HarnessError(f'the sequence only read {sorted(kinds)} blocks')
    if passed != set(only or CASES[case][1]) | (passed & {'setTotal'}):
        raise HarnessError(f'some functions never returned: {sorted(passed)}')


def block_zero(directory, chain, denote, case, target, callees):
    """The heights 0 and 1, on the EVM routes by a call with the block number overridden."""
    from .anvil import Anvil
    from .engine import HarnessError
    calls, _ = plan(case, 0, 0, target, callees, ['hashOf', 'previous', 'back', 'packed', 'divisionThenHash'])
    calls = [call for call in calls if call['function'] != 'setTotal' and call['blockNumber'] < 250]
    calls = [{**call, 'id': f'{number}-{call["id"]}', 'blockNumber': number}
             for number in (0, 1) for call in calls]
    with Anvil(directory) as node:
        chain.deploy(node)
        genesis = node.rpc('eth_getBlockByNumber', '0x0', False)['hash']
        rows = []
        for twin in chain.twins:
            rows.append([])
            for call in calls:
                trace = node.rpc('debug_traceCall', {'from': SENDER, 'to': twin, 'data': call['data'],
                                                     'gas': hex(10000000)}, 'latest',
                                 {'tracer': 'callTracer', 'blockOverrides': {'number': hex(call['blockNumber'])}})
                if trace.get('error') not in (None, 'execution reverted'):
                    raise HarnessError(f'exceptional halt in the block {call["blockNumber"]} call')
                rows[-1].append(('revert' if 'error' in trace else 'ok', trace.get('output', '0x')))
    denote.set_block_hashes([(0, genesis)])
    model = [(row['status'], row['data']) for row in denote(calls, [[] for _ in calls])]
    for call, *answers in zip(calls, *rows, model, strict=True):
        if len(set(answers)) != 1:
            raise HarnessError(f'block {call["blockNumber"]} {call["function"]} {call["args"]}: {answers}')
    panic = '0x4e487b71' + (0x11).to_bytes(32, 'big').hex()
    for call, answer in zip(calls, model):
        if call['function'] == 'previous' and answer != (('revert', panic) if call['blockNumber'] == 0
                                                         else ('ok', genesis)):
            raise HarnessError(f'previous() in block {call["blockNumber"]} answered {answer}')
    return len(calls)


def controls(calls, adapters, denote, hashes):
    """A changed hash diverges on the model route, and a missing one stops the replay. `hashes`
    follows the chain of the last run."""
    from .engine import HarnessError
    from .stateful import compare_sequences
    call = next(c for c in calls if c['function'] == 'hashOf' and c['args'][0] + 1 == c['blockNumber'])
    read, slots = call['args'][0], [[]]
    rows = {route: adapters[route]([call], slots) for route in ('source', 'compiled')}
    given = dict(hashes)
    denote.set_block_hashes({**given, read: given[0]}.items())
    if not compare_sequences([call['id']], {**rows, 'model': denote([call], slots)}):
        raise HarnessError('a changed block hash went undetected')
    denote.set_block_hashes((n, value) for n, value in given.items() if n != read)
    try:
        denote([call], slots)
    except HarnessError as error:
        log = (denote.directory / str(denote.runs - 1) / 'lean.log').read_text()
        if 'Denote failure has no exact revert payload' not in log:
            raise HarnessError(f'a missing block hash stopped for another reason: {log[-2000:]}') from error
        return
    raise HarnessError('a missing block hash was answered')


def compile_routes(directory, case, cell):
    """`(driver, creation codes [source, compiled, *oracles], oracle runtime, source text)`."""
    from eth_abi import encode
    from .check_value_call_post_state import cell_source
    from .engine import HarnessError, command, solc_compile, write_json
    _, solc_binary, solc_version, via_ir, evm = cell
    root = Path.cwd()
    solc = root / '.lake/solidity-import' / solc_binary
    contract = CASES[case][0]
    source = cell_source((root / f'Contracts/SolidityImportSmoke/{contract}.sol').read_text(), solc_binary)
    (directory / 'Sequence.sol').write_text(source)
    driver = directory / 'Driver.lean'
    driver.write_text(driver_text(directory, case, solc_version, via_ir, evm))
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}, 'Oracle.sol': {
            'content': cell_source((root / ORACLE_SOURCE).read_text(), solc_binary)}},
        'settings': {'evmVersion': evm, 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                     'metadata': {'bytecodeHash': 'none'}, 'outputSelection': {'*': {'*': [
                         'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    fixture = compiled['Sequence.sol'][contract]['evm']
    if set(fixture['methodIdentifiers']) != set(functions(case)):
        raise HarnessError('the campaign must import every external function of the fixture')
    write_json(directory / 'selectors.json',
               [int(fixture['methodIdentifiers'][name], 16) for name in functions(case)])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1800, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul', 'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    oracle = compiled['Oracle.sol']['WordStaticOracle']['evm']
    codes = ['0x' + fixture['bytecode']['object'],
             '0x' + next(iter(generated.values()))['evm']['bytecode']['object']]
    codes += ['0x' + oracle['bytecode']['object'] + encode(['uint256', 'bool', 'uint256', 'uint256'], row).hex()
              for row in ORACLES]
    return driver, codes, '0x' + oracle['deployedBytecode']['object'], source


def campaign(directory, case, cell, transactions, seed, shrink_attempts, only=None):
    """Run one case in one cell with its controls; returns (exit code, report)."""
    from .check_value_call_post_state import address
    from .denote import SequenceAdapter as Denote
    from .engine import write_json
    from .stateful import replay_three_routes, shrink_sequence
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    driver, codes, runtime, source = compile_routes(directory, case, cell)
    twins = (address(0), address(1))
    oracles = [address(2 + i) for i in range(len(ORACLES))]
    initial = [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
               for account, row in zip(oracles, ORACLES, strict=True) for slot, value in enumerate(row) if value]
    denote = Denote(directory / 'B', driver, twins[0], initial, byte_call_environment={
        'program': 'word-static-oracle-v1', 'gas': '1000000',
        'accounts': [str(int(a, 16)) for a in oracles], 'emptyAccounts': [str(int(EMPTY, 16))]},
        account_code=[(account, runtime) for account in oracles])
    seen = {}

    def on_hashes(hashes):
        seen.clear()
        seen.update(hashes)
        denote.set_block_hashes(hashes)

    chain = TwinChain(directory / 'AC', codes, twins, initial, on_hashes)
    adapters = {'source': chain.source, 'model': denote, 'compiled': chain.compiled}
    calls, failures = plan(case, transactions, seed, twins[0], [*oracles, EMPTY], only)
    write_json(directory / 'transactions.json', calls)
    result = replay_three_routes(calls, adapters)
    report = {'case': case, 'cell': cell[0], 'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
                                  max_attempts=shrink_attempts)
        report['reduced'] = reduced
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    check_source(case, calls, failures, result['observations']['source'], dict(seen), only)
    if case == 'builtin' and (not only or 'hashOf' in only):
        controls(calls, adapters, denote, seen)
        report['blockZeroCalls'] = block_zero(directory / 'block-zero', chain, denote, case, twins[0],
                                              [*oracles, EMPTY])
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    from .engine import write_json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', action='append', choices=list(CASES))
    parser.add_argument('--transactions', type=int,
                        help='of the `builtin` case; default and minimum: MINIMUM_TRANSACTIONS')
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=40)
    parser.add_argument('--cell', action='append', choices=[cell[0] for cell in CELLS])
    parser.add_argument('--only', action='append', choices=list(CASES['builtin'][1]),
                        help='restrict the plan to these entry points (mutation runs)')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not args.only and (args.transactions or MAX_WORD) < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every entry point and height')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='blockhash-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    cases = args.case or list(CASES)
    selected = [cell for cell in CELLS if not args.cell or cell[0] in args.cell]
    summary = []
    for case in cases:
        for cell in selected:
            # A single selected case and cell writes its campaign at `--output` itself (mutation runs).
            directory = output if len(cases) == 1 and len(selected) == 1 else output / case / cell[0]
            count = (args.transactions or 0) if case == 'builtin' else 0
            code, report = campaign(directory, case, cell, count, args.seed, args.shrink_attempts, args.only)
            verdict = 'AGREE' if code == 0 else 'DIVERGE'
            summary.append({'case': case, 'cell': cell[0], 'verdict': verdict,
                            'reduced': report.get('reduced')})
            write_json(output / 'summary.json', summary)
            print(f'{verdict} blockhash {case} [{cell[0]}]', flush=True)
            if code:
                raise SystemExit(f'block hash divergence ({case}, {cell[0]}): {output}')
    print(f'block hash A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
