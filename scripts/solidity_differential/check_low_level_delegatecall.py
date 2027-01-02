"""Imported low-level `target.delegatecall(data)` (#3265) through source EVM, Denote and compiled
model, run behind a delegating proxy, on one solc release and pipeline per run.

Routes: A deploys `LowLevelDelegatecallFixture` (solc), C the compiled model; both then deploy
`LowLevelDelegatecallProxy(implementation)` and two `LowLevelDelegatecallTarget`s (one answering
the fixture's implementation slot, one another word), and every transaction goes to the proxy.
B runs the model in the proxy's account (`address(this)` is the proxy, the `self_` immutable is
the implementation) against `delegate-target-responder-v1`, which computes what the target's code
does in the caller's frame: store any word in the caller's storage (counter, a free slot, the
implementation slot itself), record `CALLER` / `CALLVALUE`, emit a log in the caller's name,
revert with no data or with 4, 33 or 100 bytes, return 1, 5, 31 or 33 bytes, halt exceptionally,
or answer its view selector. An account without code and the sender EOA are also delegate
targets, and so is the executing account itself (the proxy, passed as a parameter): its code
forwards back to the implementation, which B runs as the model's own self-dispatch, with calls to
the fixture's own roots (views, writes under the outer sender, a nested delegate, reverts with and
without data, an unknown selector).

Not expressible here: a delegate that writes transient storage. No storage or transient read is
admitted after a delegatecall to an arbitrary target, so nothing in the transaction reads the slot
after the call, transient storage is gone at the end of the transaction, and no route observes it.

The upgrade root covers the proxy-only and admin checks, the `try` view call and its two
failures, the code-length check, the implementation-slot write and its event before the call,
the empty-data `msg.value` branch and a delegate that changes the slot it was installed in.
`--negative-control` changes the model's no-code test only, so the routes must diverge.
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
from .engine import ROOT, HarnessError, command, solc_compile, source_compiler, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/LowLevelDelegatecallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/LowLevelDelegatecallSequenceModel.lean')
CONTRACT = 'LowLevelDelegatecallFixture'
TARGET = 'LowLevelDelegatecallTarget'
PROXY = 'LowLevelDelegatecallProxy'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "LowLevelDelegatecallSequence.sol"'
PROFILE = ('using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, '
           'bytecodeHash := "none" }')
COMPILERS = {'0.8.28': '0.8.28+commit.7893614a', '0.8.34': '0.8.34+commit.80d5c536'}
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
# A second unlocked Anvil account: an upgrade from it is not the admin's.
OTHER = '0x70997970c51812dc3a010c7d01b50e0d17dc79c8'
EMPTY = '0x' + '00' * 19 + '77'
IMPLEMENTATION_SLOT = int.from_bytes(keccak(text='verity.smoke.delegatecall.implementation'),
                                     'big') - 1
OTHER_WORD = 0xbad
VIEW_SELECTOR = keccak(text='upgradeSlot()')[:4]
# A delegate's log (operation 5) is recorded under this model event's name; its topics are raw.
LOG_EVENT = 'Upgraded'
UPGRADED_TOPIC = int.from_bytes(keccak(text='Upgraded(address)'), 'big')
SIGNATURES = [
    'implementation()', 'install()', 'restore()', 'upgradeAndCall(address,bytes)',
    'forward(address,bytes)', 'delegated(address,bytes)', 'probe(address,bytes)',
    'status(address,bytes)', 'counter()', 'admin()', 'lastWord()', 'lastValue()',
]
TYPES = {signature: ['address', 'bytes'] if '(address,bytes)' in signature else []
         for signature in SIGNATURES}
NEGATIVE_SWAP = ('if (ret.length == 0 && target.code.length == 0) revert NoCode(target);',
                 'if (ret.length == 0 && target.code.length == 1) revert NoCode(target);')
GAS = 9_000_000


def create_address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


IMPLEMENTATION = create_address(0)
PROXY_ADDRESS = create_address(1)
GOOD = create_address(2)
BAD = create_address(3)
DEPLOYMENTS = 4


def op(code, a=0, b=0):
    """Delegate-target calldata: the operation byte, then two words."""
    return bytes([code]) + a.to_bytes(32, 'big') + b.to_bytes(32, 'big')


# The deterministic prefix (every target, behaviour and upgrade shape) plus a short random tail.
MINIMUM_TRANSACTIONS = 152


def self_call(signature, args=()):
    """Calldata of the fixture's own root `signature`, for a delegate to the executing account."""
    return keccak(text=signature)[:4] + (encode(TYPES[signature], list(args)) if args else b'')


def self_payloads():
    """Fixture calls a self-delegate runs: views, writes, a nested delegate, every failure."""
    return [
        self_call('counter()'), self_call('admin()'), self_call('implementation()'),
        self_call('install()'),                                   # AlreadyInstalled: 4 bytes
        self_call('restore()'),                                   # admin-only: outer sender
        self_call('forward(address,bytes)', [GOOD, op(1, 0, 9)]),  # nested delegate writes
        self_call('status(address,bytes)', [GOOD, op(2, 33)]),     # nested failure kept
        self_call('delegated(address,bytes)', [GOOD, op(2, 4)]),   # nested bubble, 4 bytes
        b'',                                                      # no fallback: empty revert
        bytes.fromhex('deadbeef'),                                # unknown selector
    ]


def deterministic_prefix():
    """Every upgrade branch in order, then every direct form against every target behaviour."""
    impl = int(IMPLEMENTATION, 16)
    upgrade = 'upgradeAndCall(address,bytes)'
    rows = [
        ('implementation()', [], SENDER, 0),
        (upgrade, [GOOD, b''], SENDER, 0),                     # not installed: not delegated
        ('restore()', [], SENDER, 0),                            # no admin yet
        ('install()', [], SENDER, 0),
        ('install()', [], SENDER, 0),                            # already installed
        ('implementation()', [], SENDER, 0),
        ('admin()', [], SENDER, 0),
        (upgrade, [GOOD, b''], OTHER, 0),                      # not the admin
        (upgrade, [BAD, b''], SENDER, 0),                      # unsupported slot answer
        (upgrade, [EMPTY, b''], SENDER, 0),                    # view call to no code
        (upgrade, [SENDER, op(1, 0, 5)], SENDER, 0),           # view call to an EOA
        (upgrade, [GOOD, b''], SENDER, 1),                     # value without a call
        (upgrade, [GOOD, op(1, 0, 41)], SENDER, 0),            # delegate writes the counter
        ('counter()', [], SENDER, 0),
        ('implementation()', [], SENDER, 0),
        (upgrade, [GOOD, b''], SENDER, 0),                     # slot moved: not delegated
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, op(1, IMPLEMENTATION_SLOT, impl)], SENDER, 0),  # delegate restores slot
        ('implementation()', [], SENDER, 0),
        (upgrade, [GOOD, op(2, 0)], SENDER, 0),                # empty revert: DelegateFailed
        (upgrade, [GOOD, op(2, 4)], SENDER, 0),                # 4-byte revert bubbled
        (upgrade, [GOOD, op(2, 100)], SENDER, 0),              # 100-byte revert bubbled
        (upgrade, [GOOD, op(7)], SENDER, 0),                   # exceptional halt
        ('implementation()', [], SENDER, 0),
        (upgrade, [GOOD, op(3, 5)], SENDER, 0),                # returned data ignored
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, op(4)], SENDER, 7),                   # CALLER / CALLVALUE kept
        ('lastWord()', [], SENDER, 0),
        ('lastValue()', [], SENDER, 0),
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, VIEW_SELECTOR], SENDER, 0),           # view function in the frame
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, VIEW_SELECTOR], SENDER, 3),           # non-payable view with value
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, op(1, 7, 2 ** 256 - 1)], SENDER, 0),  # a free slot, all bits set
        ('restore()', [], SENDER, 0),
        (upgrade, [GOOD, op(5, UPGRADED_TOPIC, 0xabc)], SENDER, 0),  # delegate's log after ours
        ('restore()', [], SENDER, 0),
    ]
    behaviours = [b'', op(0), op(1, 7, 9), op(1, 0, 3), op(2, 0), op(2, 4), op(2, 33),
                  op(3, 1), op(3, 31), op(3, 33), op(4), op(5, UPGRADED_TOPIC, 7), op(7),
                  VIEW_SELECTOR, b'\x01']
    for function in ('forward(address,bytes)', 'delegated(address,bytes)',
                     'probe(address,bytes)', 'status(address,bytes)'):
        for data in behaviours:
            rows.append((function, [GOOD, data], SENDER, 0))
        for target in (BAD, EMPTY, SENDER):
            rows.append((function, [target, VIEW_SELECTOR], SENDER, 0))
            rows.append((function, [target, b''], SENDER, 0))
    # The executing account as the delegate target: each fixture call once through `forward`
    # or `probe`, the status-only and library forms on a write and a failure, and a write from
    # a sender that is not the admin.
    for index, data in enumerate(self_payloads()):
        function = 'forward(address,bytes)' if index % 2 == 0 else 'probe(address,bytes)'
        rows.append((function, [PROXY_ADDRESS, data], SENDER, 0))
    rows += [
        ('status(address,bytes)', [PROXY_ADDRESS, self_call('restore()')], OTHER, 0),
        ('delegated(address,bytes)', [PROXY_ADDRESS, self_call('install()')], SENDER, 0),
        ('counter()', [], SENDER, 0), ('lastWord()', [], SENDER, 0),
    ]
    return rows


def random_rows(count, seed):
    rng = random.Random(seed)
    impl = int(IMPLEMENTATION, 16)
    keys = [0, 2, 3, 5, 7]
    rows = []
    while len(rows) < count:
        target = rng.choice([GOOD, GOOD, GOOD, BAD, EMPTY, SENDER, PROXY_ADDRESS])
        choice = rng.randrange(7)
        if target == PROXY_ADDRESS:
            data = rng.choice(self_payloads())
        elif choice == 6:
            data = op(5, rng.choice([UPGRADED_TOPIC, rng.getrandbits(256)]), rng.getrandbits(160))
        elif choice == 0:
            data = op(1, rng.choice(keys), rng.choice([0, 1, rng.getrandbits(256)]))
        elif choice == 1:
            data = op(1, IMPLEMENTATION_SLOT, rng.choice([impl, int(GOOD, 16), 0]))
        elif choice == 2:
            data = op(rng.choice([2, 3]), rng.choice([0, 1, 4, 31, 32, 33, 64]))
        elif choice == 3:
            data = rng.choice([b'', op(0), op(4), op(7), VIEW_SELECTOR])
        else:
            data = bytes(rng.getrandbits(8) for _ in range(rng.choice([1, 3, 36])))
        functions = ['forward(address,bytes)', 'delegated(address,bytes)',
                     'probe(address,bytes)', 'status(address,bytes)', 'restore()', 'counter()',
                     'implementation()']
        # The upgrade's `try` view call to the executing account is outside the responder.
        if target != PROXY_ADDRESS:
            functions.append('upgradeAndCall(address,bytes)')
        function = rng.choice(functions)
        args = [target, data] if TYPES[function] else []
        value = rng.choice([0, 0, 0, 2]) if function == 'upgradeAndCall(address,bytes)' else 0
        rows.append((function, args, SENDER, value))
    return rows


def calls_for(rows):
    calls = []
    for index, (signature, args, sender, value) in enumerate(rows):
        encoded = encode(TYPES[signature], args) if TYPES[signature] else b''
        calls.append({
            'id': str(index),
            'function': signature[:signature.index('(')],
            'args': [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)],
            'sender': sender,
            'target': PROXY_ADDRESS,
            'data': '0x' + keccak(text=signature)[:4].hex() + encoded.hex(),
            'value': hex(value),
            'timestamp': 1000000100 + index,
            'blockNumber': DEPLOYMENTS + 1 + index,
        })
    return calls


def compile_routes(directory, source, template, solc_version, legacy, negative_control):
    _, solc = source_compiler({'solc': COMPILERS[solc_version]})
    evm_version = 'cancun' if solc_version == '0.8.28' else 'osaka'
    model_source = source
    if negative_control:
        before, after = NEGATIVE_SWAP
        if model_source.count(before) != 1:
            raise HarnessError('nonunique negative control anchor')
        model_source = model_source.replace(before, after)
    (directory / 'Sequence.sol').write_text(model_source)
    if template.count(ANCHOR) != 1 or template.count(PROFILE) != 1:
        raise HarnessError('nonunique delegatecall driver anchor or profile')
    solc_field = f'solc := "{COMPILERS[solc_version]}", ' if solc_version != '0.8.34' else ''
    profile = (f'using {{ {solc_field}evmVersion := "{evm_version}", '
               f'viaIR := {"false" if legacy else "true"}, optimizerRuns := some 200, '
               'bytecodeHash := "none" }')
    driver = directory / 'Driver.lean'
    driver.write_text(template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                      .replace(PROFILE, profile).replace('.osaka)', f'.{evm_version})'))
    settings = {
        'evmVersion': evm_version, 'viaIR': not legacy,
        'optimizer': {'enabled': True, 'runs': 200}, 'metadata': {'bytecodeHash': 'none'},
        'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}},
    }
    compiled = solc_compile({'language': 'Solidity',
                             'sources': {'Sequence.sol': {'content': source}},
                             'settings': settings},
                            directory, directory / 'solc', solc=solc)['contracts']['Sequence.sol']
    identifiers = compiled[CONTRACT]['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in SIGNATURES])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], timeout=1200, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': 200},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    code = {name: '0x' + compiled[name]['evm']['bytecode']['object'] for name in (TARGET, PROXY)}
    runtime = {name: '0x' + compiled[name]['evm']['deployedBytecode']['object']
               for name in (TARGET, PROXY)}
    return {
        'driver': driver,
        'source': '0x' + compiled[CONTRACT]['evm']['bytecode']['object'],
        'compiled': '0x' + next(iter(generated.values()))['evm']['bytecode']['object'],
        'proxy': code[PROXY] + encode(['address'], [IMPLEMENTATION]).hex(),
        'good': code[TARGET] + IMPLEMENTATION_SLOT.to_bytes(32, 'big').hex(),
        'bad': code[TARGET] + OTHER_WORD.to_bytes(32, 'big').hex(),
        'proxyRuntime': runtime[PROXY],
        'targetRuntime': runtime[TARGET],
    }


def campaign(directory, routes, transactions, seed, shrink_attempts):
    prefix = deterministic_prefix()
    rows = prefix + random_rows(max(0, transactions - len(prefix)), seed)
    calls = calls_for(rows)
    write_json(directory / 'transactions.json', calls)
    environment = {
        'program': 'delegate-target-responder-v1',
        'gas': str(GAS),
        'targets': [{'account': str(int(GOOD, 16)), 'word': str(IMPLEMENTATION_SLOT)},
                    {'account': str(int(BAD, 16)), 'word': str(OTHER_WORD)}],
        'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))],
        'viewSelector': str(int.from_bytes(VIEW_SELECTOR, 'big')),
        'logEvent': LOG_EVENT,
    }
    tail = [routes['proxy'], routes['good'], routes['bad']]
    adapters = {
        'source': EVM(directory / 'A', [routes['source'], *tail]),
        'model': Denote(directory / 'B', routes['driver'], PROXY_ADDRESS,
                        byte_call_environment=environment,
                        account_code=[(GOOD, routes['targetRuntime']),
                                      (BAD, routes['targetRuntime'])],
                        immutables=[('self_', int(IMPLEMENTATION, 16))],
                        self_code=routes['proxyRuntime'], timeout=1200),
        'compiled': EVM(directory / 'C', [routes['compiled'], *tail]),
    }
    result = replay_three_routes(calls, adapters)
    write_json(directory / 'campaign.json', {'transactions': calls, **result})
    if result['divergences']:
        reduced = shrink_sequence(
            calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        return 1, result
    observed = result['observations']['source']
    statuses = {row['status'] for row in observed}
    if statuses != {'ok', 'revert'}:
        raise HarnessError(f'campaign must exercise successful and reverting calls: {statuses}')
    upgrades = [row for call, row in zip(calls, observed, strict=True)
                if call['function'] == 'upgradeAndCall' and row['status'] == 'ok']
    if not any(row['events'] for row in upgrades):
        raise HarnessError('no successful upgrade emitted its event')
    bubbled = [row for call, row in zip(calls[:len(prefix)], observed, strict=False)
               if call['function'] == 'upgradeAndCall' and row['status'] == 'revert'
               and len(row['data']) == 2 + 2 * 100]
    if not bubbled:
        raise HarnessError('no upgrade bubbled the 100-byte revert data')
    self_rows = [(call, row) for call, row in zip(calls, observed, strict=True)
                 if call['args'] and call['args'][0] == int(PROXY_ADDRESS, 16)]
    if {row['status'] for _, row in self_rows} != {'ok', 'revert'}:
        raise HarnessError('delegates to the executing account must both succeed and fail')
    probes = [row for call, row in self_rows if call['function'] == 'probe']
    if not probes:
        raise HarnessError('no probe delegated to the executing account')
    logged = [row for call, row in zip(calls, observed, strict=True)
              if call['function'] != 'upgradeAndCall' and row['status'] == 'ok' and row['events']]
    if not logged:
        raise HarnessError('no delegate emitted a log in the caller\'s name')
    return 0, result


POST_EVENTS_SIGS = [
    'delegateOnly(address,bytes,bool)', 'highLevelDelegate(address,bytes,bool)',
    'branchExec(address,uint256,bytes,bool,bool)', 'callWriteThenDelegate(address,bytes)', 'emitAndRevert()',
    'serial()', 'scratchA()', 'lastCaller()', 'lastValue()',
]
POST_EVENTS_TYPES = {POST_EVENTS_SIGS[0]: ['address', 'bytes', 'bool'],
                     POST_EVENTS_SIGS[1]: ['address', 'bytes', 'bool'],
                     POST_EVENTS_SIGS[2]: ['address', 'uint256', 'bytes', 'bool', 'bool'],
                     POST_EVENTS_SIGS[3]: ['address', 'bytes'], **{s: [] for s in POST_EVENTS_SIGS[4:]}}


def run_post_events(output, args):
    if args.transactions < 48:
        raise SystemExit('post-events requires at least 48 transactions')
    _, solc = source_compiler({'solc': COMPILERS[args.solc]})
    evm = 'cancun' if args.solc == '0.8.28' else 'osaka'
    source = (ROOT / 'Contracts/SolidityImportSmoke/PostDelegatecallEventSequence.sol').read_text()
    (output / 'Sequence.sol').write_text(
        source.replace('emit Outcome(t, ok, sz);', 'emit Outcome(t, !ok, sz);', 1) if args.negative_control else source)
    sf = f'solc := "{COMPILERS[args.solc]}", ' if args.solc != '0.8.34' else ''
    prof = f'using {{ {sf}evmVersion := "{evm}", viaIR := {"false" if args.legacy else "true"}, optimizerRuns := some 200, bytecodeHash := "none" }}'
    drv = output / 'Driver.lean'
    drv.write_text((ROOT / 'Contracts/SolidityImportSmoke/PostDelegatecallEventSequenceModel.lean').read_text()
                   .replace('from "Contracts/SolidityImportSmoke"\n  entry "PostDelegatecallEventSequence.sol"', f'from "{output}" entry "Sequence.sol"')
                   .replace(PROFILE, prof).replace('.osaka)', f'.{evm})'))
    cfg = {'evmVersion': evm, 'viaIR': not args.legacy, 'optimizer': {'enabled': True, 'runs': 200}, 'metadata': {'bytecodeHash': 'none'},
           'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}}
    comp = solc_compile({'language': 'Solidity', 'sources': {'Sequence.sol': {'content': source}, 'Target.sol': {'content': (ROOT / FIXTURE).read_text()}}, 'settings': cfg}, output, output / 'solc', solc=solc)['contracts']
    c_evm, tgt = comp['Sequence.sol']['PostDelegatecallEventFixture']['evm'], comp['Target.sol'][TARGET]['evm']
    write_json(output / 'selectors.json', [int(c_evm['methodIdentifiers'][s], 16) for s in POST_EVENTS_SIGS])
    command(['lake', 'env', 'lean', '--run', drv, 'compile', output / 'selectors.json', output / 'model.yul'], timeout=1200, log=output / 'compile.log')
    gen = solc_compile({'language': 'Yul', 'sources': {'M.yul': {'content': (output / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm, 'optimizer': {'enabled': True, 'runs': 200}, 'outputSelection': {'*': {'*': ['evm.bytecode.object']}}}},
        output, output / 'compiled-solc', solc=solc)['contracts']['M.yul']
    caller, good, bad = create_address(0), create_address(1), create_address(2)
    d, h, b, cw, crev = POST_EVENTS_SIGS[0], POST_EVENTS_SIGS[1], POST_EVENTS_SIGS[2], POST_EVENTS_SIGS[3], keccak(text='emitAndRevert()')[:4]
    rows = [
        (d, [good, op(1, 1, 42), False], 0), ('scratchA()', [], 0), (d, [good, op(5, UPGRADED_TOPIC, 0xabc), False], 0),
        (d, [good, op(3, 33), False], 0), (d, [good, op(2, 4), False], 0), (d, [good, op(7), False], 0),
        (d, [good, op(4), False], 7), ('lastCaller()', [], 0), ('lastValue()', [], 0), (d, [good, op(1, 1, 999), True], 0),
        ('scratchA()', [], 0), (d, [good, op(5, UPGRADED_TOPIC, 0xdef), True], 0), (d, [caller, crev, False], 0),
        (d, [EMPTY, b'', False], 0), (d, [SENDER, b'', False], 0), (h, [good, op(3, 33), False], 0),
        (h, [good, op(2, 33), False], 0), (h, [good, op(5, UPGRADED_TOPIC, 0x55), False], 0), (h, [caller, crev, False], 0),
        (h, [good, op(1, 1, 777), True], 0), (b, [good, 0, op(5, UPGRADED_TOPIC, 0x77), True, False], 0),
        (b, [good, 0, op(1, 1, 55), True, False], 0), (b, [good, 0, op(1, 1, 88), False, False], 0),
        (b, [good, 5, op(4), False, False], 5), (b, [good, 99999, op(0), False, False], 0), (b, [good, 0, op(2, 4), True, False], 0),
        (b, [good, 0, op(7), True, False], 0), (b, [good, 0, op(1, 1, 666), True, True], 0),
        (b, [good, 0, op(1, 1, 666), False, True], 0), (b, [caller, 0, crev, True, False], 0),
        (cw, [good, op(1, 1, 33)], 0), ('scratchA()', [], 0), (cw, [good, op(2, 4)], 0), (cw, [EMPTY, b''], 0), ('serial()', [], 0),
    ]
    rng, pls = random.Random(args.seed), [b'', op(1, 1, 11), op(2, 4), op(3, 17), op(4), op(5, UPGRADED_TOPIC, 9), op(7)]
    while len(rows) < args.transactions:
        fn, t, late = rng.choice(POST_EVENTS_SIGS[:4]), rng.choice([good, good, bad, EMPTY, SENDER, caller]), rng.choice([False, False, True])
        pl = crev if t == caller else rng.choice(pls)
        if fn == cw:
            t_cw = good if t == caller else t
            rows.append((cw, [t_cw, op(1, 1, 19) if pl.startswith(b'\x05') else pl], rng.choice([0, 2])))
        elif fn == b:
            is_d = True if t == caller else rng.choice([True, False])
            pl, amt = (op(1, 1, 19) if not is_d and pl.startswith(b'\x05') else pl), (0 if is_d else rng.choice([0, 3, 50000]))
            rows.append((fn, [t, amt, pl, is_d, late], amt if amt < 100 else 0))
        else:
            rows.append((fn, [t, pl, late], rng.choice([0, 2])))
    calls = [{'id': str(i), 'function': sig[:sig.index('(')], 'args': [int.from_bytes(enc[k:k + 32], 'big') for k in range(0, len(enc), 32)],
              'sender': SENDER, 'target': caller, 'data': '0x' + keccak(text=sig)[:4].hex() + enc.hex(), 'value': hex(val), 'timestamp': 1000000100 + i, 'blockNumber': 4 + i}
             for i, (sig, cargs, val) in enumerate(rows) for enc in [encode(POST_EVENTS_TYPES[sig], cargs) if POST_EVENTS_TYPES[sig] else b'']]
    env = {'program': 'delegate-target-responder-v1', 'gas': str(GAS), 'targets': [{'account': str(int(good, 16)), 'word': str(0x1111)}, {'account': str(int(bad, 16)), 'word': str(0xbad)}],
           'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))], 'viewSelector': str(int.from_bytes(VIEW_SELECTOR, 'big')), 'logEvent': 'Starting'}
    tail, rt = ['0x' + tgt['bytecode']['object'] + w.to_bytes(32, 'big').hex() for w in (0x1111, 0xbad)], '0x' + tgt['deployedBytecode']['object']
    adapters = {'source': EVM(output / 'A', ['0x' + c_evm['bytecode']['object'], *tail]),
                'model': Denote(output / 'B', drv, caller, byte_call_environment=env, account_code=[(good, rt), (bad, rt)], timeout=1200),
                'compiled': EVM(output / 'C', ['0x' + next(iter(gen.values()))['evm']['bytecode']['object'], *tail])}
    res = replay_three_routes(calls, adapters)
    write_json(output / 'campaign.json', {'transactions': calls, **res})
    if res['divergences']:
        write_json(output / 'reduced.json', shrink_sequence(calls, lambda txs: replay_three_routes(txs, adapters)['divergences'], max_attempts=args.shrink_attempts))
        return 1, source
    obs = res['observations']['source']
    if {r['status'] for r in obs} != {'ok', 'revert'} or not any(r['status'] == 'ok' and len(r['events']) >= 3 for r in obs) or not any(r['status'] == 'revert' and not r['events'] for r in obs):
        raise HarnessError('post-events campaign missed required log/rollback observations')
    return 0, source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--variant', choices=('uups', 'post-events'), default='uups')
    parser.add_argument('--transactions', type=int, default=160)
    parser.add_argument('--seed', type=int, default=3265)
    parser.add_argument('--shrink-attempts', type=int, default=60)
    parser.add_argument('--solc', choices=sorted(COMPILERS), default='0.8.34')
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--negative-control', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='low-level-delegatecall-', dir=ROOT / '.lake')).resolve())
    output.mkdir(parents=True, exist_ok=True)
    pipeline = 'legacy' if args.legacy else 'via-IR'
    if args.variant == 'post-events':
        code, source = run_post_events(output, args)
    else:
        if args.transactions < MINIMUM_TRANSACTIONS:
            parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover the deterministic prefix')
        if len(deterministic_prefix()) >= MINIMUM_TRANSACTIONS:
            raise SystemExit('the deterministic prefix leaves no random tail at the minimum')
        source = (ROOT / FIXTURE).read_text()
        routes = compile_routes(output, source, (ROOT / DRIVER).read_text(), args.solc, args.legacy,
                                args.negative_control)
        code, _ = campaign(output, routes, args.transactions, args.seed, args.shrink_attempts)
    if args.negative_control:
        if not code:
            raise SystemExit(f'low-level delegatecall negative control did not diverge: {output}')
        print(f'low-level delegatecall negative control diverges ({args.solc}, {pipeline}): {output}')
        return 0
    if code:
        raise SystemExit(f'low-level delegatecall divergence ({args.solc}, {pipeline}): {output}')
    write_json(output / 'summary.json', {
        'passed': True, 'variant': args.variant, 'transactions': args.transactions, 'seed': args.seed,
        'solc': args.solc, 'pipeline': pipeline,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
    })
    print(f'low-level delegatecall ({args.variant}) A/B/C agree ({args.solc}, {pipeline}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
