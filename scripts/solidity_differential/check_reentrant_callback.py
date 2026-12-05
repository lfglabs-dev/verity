"""Re-entrant callbacks through source EVM, Denote and compiled model.

Covers both the trailing-call fixture (`ReentrantCallbackSequence.sol`: `ReentrantCallbackFixture`)
and the post-CALL state-access fixtures (`PostCallStateAccess.sol`: `SyntheticPostCallWrite`,
`SyntheticCallbackTransfer`, `SyntheticPostCallEvent`).

Each hook (`ReentrantCallbackHook.sol` on the EVM side, `reentrant-callback-v1` in Denote)
answers a value-free `CALL` either inertly (`NO_CALLBACK`), as a read-only view oracle
(`PURE_WORD`), or by calling its caller back once with a 0..3-word payload. Re-entrant
callbacks in the post-CALL contracts execute real post-call storage reads, storage writes,
checked arithmetic panics, and logs on all three routes (source EVM A, Denote B, compiled C):
- `SyntheticPostCallWrite`: `pingThenCount(hook, 5)` calling back `pingThenCount(inert, 7)`
  leaves `(counter=2, total=12)` on A, B and C; `pingThenView` exercises a post-call `STATICCALL`
  to a `PURE_WORD` view responder after a re-entrant `CALL`.
- `SyntheticCallbackTransfer`: same-credit re-spend panics with `Panic(0x11)` on A, B and C;
  double-spend with 20 credit leaves `(credit=0, transfers=2)` on A, B and C. Pull-then-account
  `depositPull`: a token whose `transferFrom` re-enters `deposit(SENDER, 5)` and writes the
  `credit[SENDER]` slot that `depositPull` then reads and updates leaves `(15, 3)`; the same
  callback followed by a `false` answer, a revert, or an overflowing caller addition rolls the
  callback's write back; short and dirty answers revert with no data.
- `SyntheticRestrictedSetter`: a `restricted` modifier asking an authority
  (`SelectorViewCallbackHook.sol`, `selector-view-callback-v1` in the driver) by `STATICCALL`
  for `(bool, uint32)`, then, when delayed, making a `CALL` to it before the setter body. The
  authority allows, denies, delays with an inert consumer, answers short, empty or dirty data,
  or re-enters the setter (`setFee(77)`, `bumpFee(10)`) and writes the `fee` slot that
  `bumpFee` reads after the call; re-entries followed by a consumer revert, a panicking
  callback or a panicking caller roll the callback's write back. Its negative control keeps
  the view answers and makes only the re-entering consumers inert on the model route.
- `SyntheticPostCallEvent`: `notify(hook, 3)` calling back `notify(inert, 4)` leaves
  `(count=2, failures=0)` with the callback's log preceding the caller's on A, B and C.

- `TryCatchClauseReentry`: `try` with `catch Error(string)`, `catch Panic(uint256)` and a
  fallback (or `Error` alone) whose callee's callback reverts with `Error(string)`, panics,
  commits, or commits before the callee reverts with no data: each clause is reached through
  re-entry, the failed frame's writes (the callback's included) roll back and an untaken
  failure is re-raised.
- `TransientReentrantGuard`: a `bool` transient reentrancy lock packed with an `address`
  transient active-caller field read across an internal helper; a re-entrant callback observes
  both transient fields and reverts on re-entry, and a revert leaves both cleared for the next
  transaction.
- `TransientGuardForwardedTuple` (same file), via-IR and legacy (`...Legacy`: the same driver
  imported with `viaIR := false`, solc without via-IR): a transient `nonReentrant` lock around a
  forwarded `(bool, bytes memory)` tuple whose helper ends with the `CALL`, so only the
  modifier tail (a trace write and the lock reset) runs after it; re-entry into either guarded
  root hits the lock, a callback records the lock as held mid-call, and a hook revert rolls
  back the guarded call.

Negative control: each contract replays its witness prefix with every callback hook configured as
an account that answers without calling back on the model route only, and asserts that the model
diverges from source EVM and compiled code. That shows the agreeing campaign really re-enters
the model on all three routes.
"""
import argparse
import hashlib
from pathlib import Path
import random
import re
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import SOLC, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/ReentrantCallbackSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ReentrantCallbackSequenceModel.lean')
POST_CALL_FIXTURE = Path('Contracts/SolidityImportSmoke/PostCallStateAccess.sol')
HOOK = Path('Contracts/SolidityImportSmoke/ReentrantCallbackHook.sol')
HOOK_CONTRACT = 'ReentrantCallbackHook'
PROGRAM = 'reentrant-callback-v1'
VIEW_HOOK = Path('Contracts/SolidityImportSmoke/SelectorViewCallbackHook.sol')
CONTRACT = 'ReentrantCallbackFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "ReentrantCallbackSequence.sol"'
POST_CALL_ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "PostCallStateAccess.sol"'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
RECEIVER = '0x' + '00' * 19 + '99'
EMPTY = '0x' + '00' * 19 + '77'
REVERT_AFTER = 1
NO_CALLBACK = 2
PURE_WORD = 4
RETURN_DATA = 16
# `Panic(0x11)`: checked arithmetic overflow or underflow.
PANIC_OVERFLOW = '0x4e487b71' + (0x11).to_bytes(32, 'big').hex()
# The trailing fixture's `callbacks` slot: the re-entry witness the negative control must lose.
CALLBACKS_SLOT = 1
SETTINGS = {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
            'metadata': {'bytecodeHash': 'none'}}


def selector(signature):
    return int.from_bytes(keccak(text=signature)[:4], 'big')


ENTER, ENTER_SMALL, ENTER_FAIL = selector('enter()'), selector('enterSmall(uint8)'), selector('enterThenFail()')
PING_THEN_COUNT = selector('pingThenCount(address,uint256)')
PING_THEN_READ = selector('pingThenRead(address)')
TRANSFER_OUT = selector('transferOut(address,address,uint256)')
NOTIFY = selector('notify(address,uint256)')
DEPOSIT = selector('deposit(address,uint256)')
TRY_NOTIFY = selector('tryNotify(address,uint256)')
UNKNOWN = 0x12345678

# One configuration per hook: (callback selector, argument count, arg0, arg1, arg2, flags).
HOOKS = [
    (ENTER, 0, 0, 0, 0, 0),                # commits: own sender and selector, sees the pre-call write
    (ENTER_SMALL, 1, 7, 0, 0, 0),          # commits a decoded argument
    (ENTER_SMALL, 1, 256, 0, 0, 0),        # the callback's decoder reverts with no data
    (ENTER_FAIL, 0, 0, 0, 0, 0),           # the callback writes, then reverts with data
    (UNKNOWN, 0, 0, 0, 0, 0),              # no function: the dispatcher reverts with no data
    (ENTER, 0, 0, 0, 0, REVERT_AFTER),     # the callback commits, then the hook reverts
]


def address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def roots(template):
    found = re.findall(r'^  function (\w+\([^)]*\))$', template, re.M)
    if not found:
        raise HarnessError('model driver lists no imported roots')
    return found


def make_call(calls, caller, first_block, function, types, values):
    index = len(calls)
    encoded = encode(types, values)
    words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
    calls.append({'id': str(index), 'function': function[:function.index('(')], 'args': words,
                  'sender': SENDER, 'target': caller,
                  'data': '0x' + keccak(text=function)[:4].hex() + encoded.hex(),
                  'value': '0x0', 'timestamp': 1000000100 + index,
                  'blockNumber': first_block + index})


def transactions_for(count, seed, caller, hooks):
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Every target through every call shape, the callbacks called directly, then random calls.
    # The first call is `poke` of the first hook, which commits its callback.
    for index, target in enumerate(targets):
        add('poke(address,uint256)', ['address', 'uint256'], [target, 100 + index])
        add('tryPoke(address,uint256)', ['address', 'uint256'], [target, 200 + index])
        add('emitPoke(address,uint256)', ['address', 'uint256'], [target, 300 + index])
    add('enter()', [], [])
    add('enterSmall(uint8)', ['uint8'], [9])
    add('enterThenFail()', [], [])
    while len(calls) < count:
        choice = rng.randrange(7)
        target = rng.choice(targets)
        value = rng.choice([0, 1, rng.getrandbits(8), rng.getrandbits(128)])
        if choice < 2:
            add('poke(address,uint256)', ['address', 'uint256'], [target, value])
        elif choice < 4:
            add('tryPoke(address,uint256)', ['address', 'uint256'], [target, value])
        elif choice == 4:
            add('emitPoke(address,uint256)', ['address', 'uint256'], [target, value])
        elif choice == 5:
            add('enter()', [], [])
        else:
            add('enterSmall(uint8)', ['uint8'], [value % 256])
    return calls


def hook_storage(account, hook):
    """The hook constructor's writes: selector, argument count, arg0..arg2 and flags."""
    return [(account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(value).to_bytes(32, 'big').hex())
            for slot, value in enumerate(hook) if value]


def slot_word(row, account, slot):
    """Storage word at `(account, slot)` after one transaction, as a route observed it."""
    for owner, key, value in row['storage']:
        if owner.lower() == account.lower() and int(key, 16) == slot:
            return int(value, 16)
    return None


def callback_witness(row, caller):
    """The trailing fixture's callback count after one transaction, as a route observed it."""
    return slot_word(row, caller, CALLBACKS_SLOT)


def post_call_write_hooks(accounts):
    inert = int(accounts[0], 16)
    # 0: inert callee; 1: failing inert; 2: read-only view oracle returning 42;
    # 3: re-entrant pingThenCount(inert, 7); 4: re-entrant pingThenCount(inert, 7) + revert;
    # 5: re-entrant pingThenRead(inert).
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (0, 0, 42, 0, 0, PURE_WORD),
        (PING_THEN_COUNT, 2, inert, 7, 0, 0),
        (PING_THEN_COUNT, 2, inert, 7, 0, REVERT_AFTER),
        (PING_THEN_READ, 1, inert, 0, 0, 0),
    ]


def post_call_write_txs(count, seed, caller, hooks):
    inert, failing, view_oracle, reenter_count, reenter_revert, reenter_read = hooks
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Tx 0: pinned witness: `pingThenCount(reenter_count, 5)` -> callback adds (1, 7), outer adds
    # (1, 5), leaving `(counter=2, total=12)` on all three routes A, B and C.
    add('pingThenCount(address,uint256)', ['address', 'uint256'], [reenter_count, 5])
    add('pingThenRead(address)', ['address'], [reenter_count])
    add('pingThenView(address,address)', ['address', 'address'], [reenter_count, view_oracle])
    add('twoPingsThenCount(address,address,uint256)', ['address', 'address', 'uint256'],
        [reenter_count, inert, 3])
    add('pingThenRequire(address,uint256)', ['address', 'uint256'], [reenter_count, 7])
    add('pingThenRequire(address,uint256)', ['address', 'uint256'], [reenter_count, 0])
    add('pingLoop(address,uint256)', ['address', 'uint256'], [reenter_count, 4])
    add('pingThenBalance(address)', ['address'], [reenter_count])
    for index, target in enumerate(targets):
        add('pingThenCount(address,uint256)', ['address', 'uint256'], [target, 1 + index])
        add('pingThenRead(address)', ['address'], [target])
        add('pingThenView(address,address)', ['address', 'address'], [target, view_oracle])
    add('pingThenCount(address,uint256)', ['address', 'uint256'], [failing, 1])
    add('pingThenCount(address,uint256)', ['address', 'uint256'], [reenter_revert, 1])
    add('pingThenCount(address,uint256)', ['address', 'uint256'], [reenter_read, 1])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(7)
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), rng.getrandbits(64)])
        if choice == 0:
            add('pingThenCount(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 1:
            add('pingThenRead(address)', ['address'], [target])
        elif choice == 2:
            add('twoPingsThenCount(address,address,uint256)', ['address', 'address', 'uint256'],
                [target, rng.choice(targets), amount])
        elif choice == 3:
            add('pingLoop(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 4:
            add('pingThenBalance(address)', ['address'], [target])
        elif choice == 5:
            add('pingThenView(address,address)', ['address', 'address'], [target, view_oracle])
        else:
            add('read()', [], [])
    return calls


def post_call_write_check(caller, hooks, observations, negative_observations):
    del hooks
    for route, rows in observations.items():
        if rows[0]['status'] != 'ok' or slot_word(rows[0], caller, 0) != 2 or slot_word(rows[0], caller, 1) != 12:
            raise HarnessError(f'{route}: pingThenCount re-entry witness did not leave (2, 12)')
    if (slot_word(negative_observations['source'][0], caller, 0) != 2
            or slot_word(negative_observations['model'][0], caller, 0) != 1):
        raise HarnessError('negative control: pingThenCount without callback went undetected')


def return_words(length, base):
    """Hook flag bits 4 and up: return `length` bytes whose `i`-th word is `base + i`."""
    return RETURN_DATA | (length << 8) | (base << 16)


def callback_transfer_hooks(accounts):
    inert = int(accounts[0], 16)
    receiver = int(RECEIVER, 16)
    sender = int(SENDER, 16)
    # 0: inert token; 1: failing inert token;
    # 2: re-entrant token calling back `transferOut(inert, RECEIVER, 10)`;
    # 3: re-entrant token calling back `transferOut(inert, RECEIVER, 10)` then reverting.
    # `depositPull` tokens (each re-entrant one calls back `deposit(SENDER, x)`, which writes the
    # `credit[SENDER]` slot that `depositPull` reads and updates after the call):
    # 4: re-entrant `deposit(SENDER, 5)`, then returns the 32-byte word `true`;
    # 5: re-entrant `deposit(SENDER, 5)`, then returns `false`;
    # 6: re-entrant `deposit(SENDER, 5)`, then reverts with no data;
    # 7: re-entrant `deposit(SENDER, 2**256 - 1)`, then returns nothing (the caller's checked
    #    addition after the call overflows);
    # 8: inert, returns 31 bytes (short); 9: inert, returns the dirty bool word 2;
    # 10: inert, returns 64 bytes (`true` and extra data).
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (TRANSFER_OUT, 3, inert, receiver, 10, 0),
        (TRANSFER_OUT, 3, inert, receiver, 10, REVERT_AFTER),
        (DEPOSIT, 2, sender, 5, 0, return_words(32, 1)),
        (DEPOSIT, 2, sender, 5, 0, return_words(32, 0)),
        (DEPOSIT, 2, sender, 5, 0, REVERT_AFTER),
        (DEPOSIT, 2, sender, 2 ** 256 - 1, 0, 0),
        (0, 0, 0, 0, 0, NO_CALLBACK | return_words(31, 1)),
        (0, 0, 0, 0, 0, NO_CALLBACK | return_words(32, 2)),
        (0, 0, 0, 0, 0, NO_CALLBACK | return_words(64, 1)),
    ]


def callback_transfer_txs(count, seed, caller, hooks):
    inert, failing, reenter_spend, reenter_revert = hooks[:4]
    pull_true, pull_false, pull_revert, pull_overflow, pull_short, pull_dirty, pull_long = hooks[4:]
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Tx 0..1: pinned witness 1: deposit 10, then re-entrant spend of the same 10 panics (0x11)
    # on A, B and C (rolls back to credit=10, transfers=0).
    add('deposit(address,uint256)', ['address', 'uint256'], [RECEIVER, 10])
    add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
        [reenter_spend, RECEIVER, 10])
    # Tx 2..3: pinned witness 2: deposit 10 more (total 20), then re-entrant double spend
    # succeeds leaving `(credit=0, transfers=2)` on A, B and C.
    add('deposit(address,uint256)', ['address', 'uint256'], [RECEIVER, 10])
    add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
        [reenter_spend, RECEIVER, 10])
    add('read(address)', ['address'], [RECEIVER])
    # Tx 5..14: pinned `depositPull` witnesses (`callback_transfer_check`), from credit[SENDER] = 0.
    # Tx 5: the callback commits credit[SENDER] = 2**256 - 1, then the caller's `+= 1` after the
    # call panics with Panic(0x11), rolling back the callback's write too.
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_overflow, 1])
    # Tx 6: the callback adds 5, the caller then reads and adds 10: (credit=15, transfers=3).
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_true, 10])
    add('read(address)', ['address'], [SENDER])
    # Tx 8..12: false, revert after the callback, short, dirty: each reverts and rolls back.
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_false, 10])
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_revert, 10])
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_short, 10])
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_dirty, 10])
    add('read(address)', ['address'], [SENDER])
    # Tx 13: 64 bytes of return data whose first word is `true`: accepted.
    add('depositPull(address,uint256)', ['address', 'uint256'], [pull_long, 1])
    add('read(address)', ['address'], [SENDER])
    # Exercise every target (including failing and revert-after hooks).
    add('deposit(address,uint256)', ['address', 'uint256'], [RECEIVER, 100])
    for index, target in enumerate(targets):
        add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
            [target, RECEIVER, 1 + index])
        add('depositPull(address,uint256)', ['address', 'uint256'], [target, 1 + index])
    add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
        [failing, RECEIVER, 1])
    add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
        [reenter_revert, RECEIVER, 10])
    add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
        [inert, RECEIVER, 1])
    while len(calls) < count:
        choice = rng.randrange(5)
        holder = rng.choice([RECEIVER, SENDER])
        if choice == 0:
            add('deposit(address,uint256)', ['address', 'uint256'], [holder, rng.choice([0, 5, 10, 25])])
        elif choice in (1, 2):
            add('transferOut(address,address,uint256)', ['address', 'address', 'uint256'],
                [rng.choice(targets), holder, rng.choice([0, 1, 10, 15])])
        elif choice == 3:
            add('depositPull(address,uint256)', ['address', 'uint256'],
                [rng.choice(targets), rng.choice([0, 1, 10, 2 ** 255])])
        else:
            add('read(address)', ['address'], [holder])
    return calls


def pair(first, second):
    return '0x' + encode(['uint256', 'uint256'], [first, second]).hex()


def error_string(message):
    return '0x08c379a0' + encode(['string'], [message]).hex()


def callback_transfer_check(caller, hooks, observations, negative_observations):
    del hooks
    for route, rows in observations.items():
        if rows[1]['status'] != 'revert' or rows[1]['data'] != PANIC_OVERFLOW:
            raise HarnessError(f'{route}: same-credit re-spend did not panic with Panic(0x11)')
        if rows[3]['status'] != 'ok' or slot_word(rows[3], caller, 1) != 2:
            raise HarnessError(f'{route}: double-spend with 20 credit did not leave transfers=2')
        if rows[4]['status'] != 'ok' or rows[4]['data'] != '0x' + encode(['uint256', 'uint256'], [0, 2]).hex():
            raise HarnessError(f'{route}: read(RECEIVER) after double-spend did not return (0, 2)')
        if rows[5]['status'] != 'revert' or rows[5]['data'] != PANIC_OVERFLOW:
            raise HarnessError(f'{route}: depositPull after an overflowing callback did not panic')
        if rows[6]['status'] != 'ok' or rows[7]['data'] != pair(15, 3):
            raise HarnessError(f'{route}: depositPull did not add after the callback\'s credit')
        if rows[8]['status'] != 'revert' or rows[8]['data'] != error_string('transferFrom returned false'):
            raise HarnessError(f'{route}: depositPull accepted a false return')
        if any(rows[i]['status'] != 'revert' or rows[i]['data'] != '0x' for i in (9, 10, 11)):
            raise HarnessError(f'{route}: depositPull did not revert with no data (revert, short, dirty)')
        if rows[12]['data'] != pair(15, 3):
            raise HarnessError(f'{route}: a reverted depositPull kept the callback\'s credit')
        if rows[13]['status'] != 'ok' or rows[14]['data'] != pair(16, 4):
            raise HarnessError(f'{route}: depositPull rejected a long true return')
    if (negative_observations['source'][1]['status'] != 'revert'
            or negative_observations['model'][1]['status'] != 'ok'):
        raise HarnessError('negative control: same-credit re-spend without callback went undetected')
    # Without the callback the model's `depositPull` adds 1 to credit[SENDER] = 0 instead of
    # panicking after the callback's write.
    if (negative_observations['source'][5]['status'] != 'revert'
            or negative_observations['model'][5]['status'] != 'ok'):
        raise HarnessError('negative control: depositPull re-entry without callback went undetected')


def post_call_event_hooks(accounts):
    inert = int(accounts[0], 16)
    # 0: inert callee; 1: failing inert callee;
    # 2: re-entrant notify(inert, 4); 3: re-entrant notify(inert, 4) then revert;
    # 4: re-entrant tryNotify(inert, 4).
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (NOTIFY, 2, inert, 4, 0, 0),
        (NOTIFY, 2, inert, 4, 0, REVERT_AFTER),
        (TRY_NOTIFY, 2, inert, 4, 0, 0),
    ]


def post_call_event_txs(count, seed, caller, hooks):
    inert, failing, reenter_notify, reenter_revert, reenter_try = hooks
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Tx 0: pinned witness: `notify(reenter_notify, 3)` -> callback emits `(inert, 4, 1)` BEFORE
    # caller emits `(reenter_notify, 3, 2)`, leaving `(count=2, failures=0)` on A, B and C.
    add('notify(address,uint256)', ['address', 'uint256'], [reenter_notify, 3])
    for index, target in enumerate(targets):
        add('notify(address,uint256)', ['address', 'uint256'], [target, 5 + index])
        add('tryNotify(address,uint256)', ['address', 'uint256'], [target, 9 + index])
        add('tryNotifyRead(address,uint256)', ['address', 'uint256'], [target, 11 + index])
    add('notify(address,uint256)', ['address', 'uint256'], [failing, 1])
    add('notify(address,uint256)', ['address', 'uint256'], [reenter_revert, 1])
    add('tryNotify(address,uint256)', ['address', 'uint256'], [reenter_try, 1])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(4)
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), rng.getrandbits(64)])
        if choice == 0:
            add('notify(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 1:
            add('tryNotify(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 2:
            add('tryNotifyRead(address,uint256)', ['address', 'uint256'], [target, amount])
        else:
            add('read()', [], [])
    return calls


def post_call_event_check(caller, hooks, observations, negative_observations):
    inert, _, reenter_notify, _, _ = hooks
    expected_first = '0x' + encode(['uint256', 'uint256'], [4, 1]).hex()
    expected_second = '0x' + encode(['uint256', 'uint256'], [3, 2]).hex()
    topic_inert = '0x' + int(inert, 16).to_bytes(32, 'big').hex()
    topic_hook = '0x' + int(reenter_notify, 16).to_bytes(32, 'big').hex()
    for route, rows in observations.items():
        events = rows[0]['events']
        if (rows[0]['status'] != 'ok' or slot_word(rows[0], caller, 0) != 2 or len(events) != 2
                or events[0]['topics'][1] != topic_inert or events[0]['data'] != expected_first
                or events[1]['topics'][1] != topic_hook or events[1]['data'] != expected_second):
            raise HarnessError(f'{route}: notify re-entry did not order callback log before caller log')
    if (len(negative_observations['source'][0]['events']) != 2
            or len(negative_observations['model'][0]['events']) != 1):
        raise HarnessError('negative control: notify without callback went undetected')


def trailing_check(caller, hooks, observations, negative_observations):
    del hooks
    for route, observed in observations.items():
        if callback_witness(observed[0], caller) != 1:
            raise HarnessError(f'{route}: the first committing callback was not observed')
    if (callback_witness(negative_observations['source'][0], caller) != 1
            or callback_witness(negative_observations['model'][0], caller) != 0):
        raise HarnessError('negative control: a model route without callbacks went undetected')


TRY_CLAUSE_ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "TryCatchClauseReentry.sol"'
ENTER_PANIC = selector('enterThenPanic()')
# `Error("callback failed")`, the callback's revert data, bubbled by the hook.
CALLBACK_FAILED = ('0x08c379a0' + encode(['string'], ['callback failed']).hex())


def try_clause_hooks(accounts):
    del accounts
    # 0: callback reverts with Error(string); 1: callback panics (0x11); 2: callback commits;
    # 3: callback commits, then the hook reverts with no data; 4: no such callback (empty
    # revert); 5: inert callee; 6: inert callee that reverts with no data.
    return [
        (ENTER_FAIL, 0, 0, 0, 0, 0),
        (ENTER_PANIC, 0, 0, 0, 0, 0),
        (ENTER, 0, 0, 0, 0, 0),
        (ENTER, 0, 0, 0, 0, REVERT_AFTER),
        (UNKNOWN, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
    ]


def try_clause_txs(count, seed, caller, hooks):
    failing, panicking, entering, entering_revert = hooks[:4]
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Tx 0..5: pinned witnesses (`try_clause_check`).
    add('probe(address,uint256)', ['address', 'uint256'], [failing, 1])
    add('probe(address,uint256)', ['address', 'uint256'], [panicking, 2])
    add('probe(address,uint256)', ['address', 'uint256'], [entering, 3])
    add('probe(address,uint256)', ['address', 'uint256'], [entering_revert, 4])
    add('probeError(address,uint256)', ['address', 'uint256'], [failing, 5])
    add('probeError(address,uint256)', ['address', 'uint256'], [panicking, 6])
    for index, target in enumerate(targets):
        add('probe(address,uint256)', ['address', 'uint256'], [target, 10 + index])
        add('probeError(address,uint256)', ['address', 'uint256'], [target, 20 + index])
    add('enter()', [], [])
    add('enterThenFail()', [], [])
    add('enterThenPanic()', [], [])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(4)
        target = rng.choice(targets)
        value = rng.choice([0, 1, rng.getrandbits(64)])
        if choice < 2:
            add('probe(address,uint256)', ['address', 'uint256'], [target, value])
        elif choice == 2:
            add('probeError(address,uint256)', ['address', 'uint256'], [target, value])
        else:
            add('read()', [], [])
    return calls


def try_clause_check(caller, hooks, observations, negative_observations):
    del hooks
    word = lambda n: '0x' + encode(['uint256'], [n]).hex()
    for route, rows in observations.items():
        # The callback's Error(string) reaches the Error clause; its write is rolled back.
        if (rows[0]['status'] != 'ok' or rows[0]['data'] != word(2)
                or slot_word(rows[0], caller, 1) not in (None, 0)
                or slot_word(rows[0], caller, 2) != len('callback failed')
                or slot_word(rows[0], caller, 0) != 1):
            raise HarnessError(f'{route}: a re-entrant Error(string) did not reach the Error clause')
        if rows[1]['status'] != 'ok' or rows[1]['data'] != word(3) or slot_word(rows[1], caller, 2) != 0x11:
            raise HarnessError(f'{route}: a re-entrant Panic(0x11) did not reach the Panic clause')
        if rows[2]['status'] != 'ok' or rows[2]['data'] != word(1) or slot_word(rows[2], caller, 1) != 1:
            raise HarnessError(f'{route}: a committed callback was not kept')
        if rows[3]['status'] != 'ok' or rows[3]['data'] != word(4) or slot_word(rows[3], caller, 1) != 1:
            raise HarnessError(f'{route}: a callback before an empty revert was not rolled back')
        if rows[4]['status'] != 'ok' or rows[4]['data'] != word(2):
            raise HarnessError(f'{route}: probeError did not catch the re-entrant Error(string)')
        if rows[5]['status'] != 'revert' or not rows[5]['data'].startswith('0x4e487b71'):
            raise HarnessError(f'{route}: probeError did not re-raise the re-entrant Panic')
    if (negative_observations['source'][0]['data'] != word(2)
            or negative_observations['model'][0]['data'] != word(1)):
        raise HarnessError('negative control: a re-entrant Error(string) without callback went undetected')


TRANSIENT_GUARD_ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"'
GUARDED_PING = selector('guardedPing(address)')
OBSERVE_CALLBACK = selector('observeDuringCallback()')
REENTRANT_ERR = '0x' + keccak(text='Reentrant()')[:4].hex()


def transient_guard_hooks(accounts):
    inert = int(accounts[0], 16)
    # 0: inert callee; 1: failing inert; 2: re-entrant guardedPing(inert) (hits _locked);
    # 3: re-entrant observeDuringCallback() (reads _locked and _activeCaller via helper);
    # 4: re-entrant observeDuringCallback() then revert.
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (GUARDED_PING, 1, inert, 0, 0, 0),
        (OBSERVE_CALLBACK, 0, 0, 0, 0, 0),
        (OBSERVE_CALLBACK, 0, 0, 0, 0, REVERT_AFTER),
    ]


def transient_guard_txs(count, seed, caller, hooks):
    inert, failing, reenter_guarded, reenter_observe, reenter_observe_revert = hooks
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    # Tx 0 (negative-control witness): re-entrant guardedPing reverts on _locked; try/catch catches it.
    add('guardedTryPing(address)', ['address'], [reenter_guarded])
    # Tx 1: uncaught re-entry bubbles Reentrant() and rolls back persistent + transient writes.
    add('guardedPing(address)', ['address'], [reenter_guarded])
    # Tx 2: next transaction succeeds, proving Tx 1 left _locked and _activeCaller cleared.
    add('guardedPing(address)', ['address'], [inert])
    # Tx 3: callback reads _activeCaller == SENDER across internal helper _currentCaller().
    add('guardedPing(address)', ['address'], [reenter_observe])
    # Tx 4: revert inside guarded body rolls back count and leaves transient slot 0 cleared.
    add('guardedPingAndRevert(address)', ['address'], [inert])
    # Tx 5: next transaction succeeds after guardedPingAndRevert.
    add('guardedPing(address)', ['address'], [inert])
    # Tx 6: callback commits then hook reverts, rolling back everything.
    add('guardedPing(address)', ['address'], [reenter_observe_revert])
    # Tx 7: read final persistent and transient state.
    add('read()', [], [])
    for target in targets:
        add('guardedPing(address)', ['address'], [target])
        add('guardedTryPing(address)', ['address'], [target])
    add('guardedPing(address)', ['address'], [failing])
    add('observeDuringCallback()', [], [])
    while len(calls) < count:
        choice = rng.randrange(5)
        target = rng.choice(targets)
        if choice == 0:
            add('guardedPing(address)', ['address'], [target])
        elif choice == 1:
            add('guardedTryPing(address)', ['address'], [target])
        elif choice == 2:
            add('guardedPingAndRevert(address)', ['address'], [target])
        elif choice == 3:
            add('observeDuringCallback()', [], [])
        else:
            add('read()', [], [])
    return calls


def transient_guard_check(caller, hooks, observations, negative_observations):
    del hooks
    word = lambda n: '0x' + encode(['uint256'], [n]).hex()
    sender_int = int(SENDER, 16)
    for route, rows in observations.items():
        if (rows[0]['status'] != 'ok' or rows[0]['data'] != word(2)
                or slot_word(rows[0], caller, 0) != 1
                or slot_word(rows[0], caller, 1) != sender_int
                or slot_word(rows[0], caller, 2) != 1):
            raise HarnessError(f'{route}: guardedTryPing did not catch re-entrant lock revert')
        if (rows[1]['status'] != 'revert' or rows[1]['data'] != REENTRANT_ERR
                or slot_word(rows[1], caller, 0) != 1):
            raise HarnessError(f'{route}: guardedPing did not bubble Reentrant() on re-entry')
        if rows[2]['status'] != 'ok' or slot_word(rows[2], caller, 0) != 2:
            raise HarnessError(f'{route}: lock not cleared for next tx after re-entry revert')
        if (rows[3]['status'] != 'ok' or slot_word(rows[3], caller, 0) != 3
                or slot_word(rows[3], caller, 3) != sender_int):
            raise HarnessError(f'{route}: callback did not observe _activeCaller across helper')
        if rows[4]['status'] != 'revert' or slot_word(rows[4], caller, 0) != 3:
            raise HarnessError(f'{route}: guardedPingAndRevert did not roll back')
        if rows[5]['status'] != 'ok' or slot_word(rows[5], caller, 0) != 4:
            raise HarnessError(f'{route}: lock not cleared for next tx after guarded rollback')
        if rows[6]['status'] != 'revert' or slot_word(rows[6], caller, 0) != 4:
            raise HarnessError(f'{route}: reverting hook did not roll back')
    if (negative_observations['source'][0]['data'] != word(2)
            or negative_observations['model'][0]['data'] != word(1)):
        raise HarnessError('negative control: transient lock re-entry without callback went undetected')


GUARDED_PING_PAIR = selector('guardedPingPair(address,uint256)')
GUARDED_PAIR = selector('guardedPair(address,uint256)')


def forwarded_tuple_guard_hooks(accounts):
    inert = int(accounts[0], 16)
    # 0: inert callee; 1: failing inert; 2: re-entrant guardedPingPair(inert, 4) (Reentrant());
    # 3: re-entrant guardedPair(inert, 3) (lock-only `require`, empty revert);
    # 4: re-entrant observeDuringCallback() (records the held lock); 5: the same, then revert.
    return [
        (0, 0, 0, 0, 0, NO_CALLBACK),
        (0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER),
        (GUARDED_PING_PAIR, 2, inert, 4, 0, 0),
        (GUARDED_PAIR, 2, inert, 3, 0, 0),
        (OBSERVE_CALLBACK, 0, 0, 0, 0, 0),
        (OBSERVE_CALLBACK, 0, 0, 0, 0, REVERT_AFTER),
    ]


def forwarded_tuple_guard_txs(count, seed, caller, hooks):
    inert, failing, reenter_ping_pair, reenter_pair, observe, observe_revert = hooks
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    pair_types = ['address', 'uint256']
    # Tx 0 (negative-control witness): the callback records the lock held mid-call (observed = 2).
    add('guardedPingPair(address,uint256)', pair_types, [observe, 6])
    # Tx 1: re-entry into the traced root bubbles Reentrant() and rolls back the trace.
    add('guardedPingPair(address,uint256)', pair_types, [reenter_ping_pair, 5])
    # Tx 2: re-entry into the lock-only root fails its `require` (empty revert).
    add('guardedPair(address,uint256)', pair_types, [reenter_pair, 2])
    # Tx 3, 4: the next guarded calls succeed (odd and even `ok`).
    add('guardedPair(address,uint256)', pair_types, [inert, 1])
    add('guardedPingPair(address,uint256)', pair_types, [inert, 2])
    # Tx 5: the hook reverts after the callback committed: everything rolls back.
    add('guardedPingPair(address,uint256)', pair_types, [observe_revert, 8])
    # Tx 6: lock-only root around the recording callback.
    add('guardedPair(address,uint256)', pair_types, [observe, (1 << 256) - 1])
    add('read()', [], [])
    for target in targets:
        add('guardedPingPair(address,uint256)', pair_types, [target, 10])
        add('guardedPair(address,uint256)', pair_types, [target, 11])
    add('observeDuringCallback()', [], [])
    while len(calls) < count:
        choice = rng.randrange(4)
        target = rng.choice(targets)
        if choice == 0:
            add('guardedPingPair(address,uint256)', pair_types, [target, rng.randrange(1 << 64)])
        elif choice == 1:
            add('guardedPair(address,uint256)', pair_types, [target, rng.randrange(1 << 64)])
        elif choice == 2:
            add('observeDuringCallback()', [], [])
        else:
            add('read()', [], [])
    return calls


def forwarded_tuple_guard_check(caller, hooks, observations, negative_observations):
    del hooks
    # Slots: 0 trace, 1 observed. Return data: (bool ok, bytes data) with data = abi.encode(x, trace).
    for route, rows in observations.items():
        if rows[0]['status'] != 'ok' or slot_word(rows[0], caller, 1) != 2 or slot_word(rows[0], caller, 0) != 0x1e:
            raise HarnessError(f'{route}: callback did not record the held lock, or the trace is wrong')
        if rows[1]['status'] != 'revert' or rows[1]['data'] != REENTRANT_ERR:
            raise HarnessError(f'{route}: re-entry into the traced root did not bubble Reentrant()')
        if rows[2]['status'] != 'revert' or rows[2]['data'] != '0x':
            raise HarnessError(f'{route}: re-entry into the lock-only root did not fail its require')
        if rows[3]['status'] != 'ok' or rows[4]['status'] != 'ok':
            raise HarnessError(f'{route}: the lock was not released after a reverted re-entry')
        if rows[5]['status'] != 'revert' or slot_word(rows[5], caller, 1) != 2:
            raise HarnessError(f'{route}: a reverting hook did not roll back the guarded call')
        if rows[6]['status'] != 'ok' or slot_word(rows[6], caller, 1) != 2:
            raise HarnessError(f'{route}: the lock-only root did not hold the lock during the call')
    # Without the callback the model never records the held lock: `observed` stays unset.
    if (slot_word(negative_observations['source'][0], caller, 1) != 2
            or slot_word(negative_observations['model'][0], caller, 1) == 2):
        raise HarnessError('negative control: forwarded-tuple guard without callback went undetected')


CAN_CALL = selector('canCallWithDelay(address,address,bytes4)')
SET_FEE = selector('setFee(uint256)')
BUMP_FEE = selector('bumpFee(uint256)')
# `SyntheticRestrictedSetter`'s `fee` slot (slot 0 is `authority`).
FEE_SLOT = 1


def view_hook_storage(account, hook):
    """`SelectorViewCallbackHook`'s constructor writes: slots 0..5, then 7..10 (6 is the counter)."""
    return [(account, '0x' + (index if index < 6 else index + 1).to_bytes(32, 'big').hex(),
             '0x' + int(value).to_bytes(32, 'big').hex())
            for index, value in enumerate(hook) if value]


def authority(callback, view_length, immediate, delay):
    """One authority: `ReentrantCallbackHook` callback configuration, then the view entry
    answering `canCallWithDelay` with the first `view_length` bytes of `(immediate, delay)`."""
    return (*callback, CAN_CALL, view_length, immediate, delay)


def restricted_setter_hooks(accounts):
    del accounts
    inert = (0, 0, 0, 0, 0, NO_CALLBACK)
    # Each authority answers `canCallWithDelay` by `STATICCALL` from its view entry and the
    # conditional `consumeScheduledOp` `CALL` as `ReentrantCallbackHook` does. A re-entrant
    # `consumeScheduledOp` calls the setter back; the nested `restricted` asks the authority about
    # itself and gets `(true, 0)`, so the callback's setter body runs and writes `fee`.
    return [
        authority(inert, 64, 1, 0),                                       # 0: allows
        authority(inert, 64, 0, 0),                                       # 1: denies
        authority(inert, 64, 0, 5),                                       # 2: delay, inert consumer
        authority((SET_FEE, 1, 77, 0, 0, 0), 64, 0, 5),                   # 3: re-enters setFee(77)
        authority((BUMP_FEE, 1, 10, 0, 0, 0), 64, 0, 5),                  # 4: re-enters bumpFee(10)
        authority((SET_FEE, 1, 77, 0, 0, REVERT_AFTER), 64, 0, 5),        # 5: re-enters, reverts
        authority((BUMP_FEE, 1, 2 ** 256 - 1, 0, 0, 0), 64, 0, 5),        # 6: callback panics
        authority((SET_FEE, 1, 2 ** 256 - 1, 0, 0, 0), 64, 0, 5),         # 7: caller panics after
        authority(inert, 32, 1, 0),                                       # 8: short answer
        authority(inert, 0, 1, 0),                                        # 9: empty answer
        authority(inert, 64, 2, 0),                                       # 10: dirty bool
        authority(inert, 64, 0, 2 ** 32 + 5),                             # 11: dirty uint32
        authority((0, 0, 0, 0, 0, NO_CALLBACK | REVERT_AFTER), 64, 0, 5),  # 12: consumer reverts
    ]


def restricted_setter_txs(count, seed, caller, hooks):
    targets = [*hooks, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(hooks) + 2

    def add(function, types, values):
        make_call(calls, caller, first_block, function, types, values)

    def via(target, function, amount):
        add('setAuthority(address)', ['address'], [target])
        add(function, ['uint256'], [amount])

    # Tx 0..31: pinned witnesses (`restricted_setter_check`), from fee = 0.
    via(hooks[3], 'bumpFee(uint256)', 5)      # 1: callback fee = 77, then 77 + 5 = 82
    add('setFee(uint256)', ['uint256'], [42])  # 2: callback fee = 77, then fee = 42
    via(hooks[4], 'bumpFee(uint256)', 5)      # 4: callback 42 + 10, then 52 + 5 = 57
    via(hooks[0], 'setFee(uint256)', 1)       # 6: allowed: fee = 1
    add('bumpFee(uint256)', ['uint256'], [2])  # 7: allowed: fee = 3
    via(hooks[1], 'setFee(uint256)', 9)       # 9: Unauthorized(SENDER)
    via(hooks[2], 'bumpFee(uint256)', 4)      # 11: delayed, inert consumer: fee = 7
    via(hooks[5], 'setFee(uint256)', 500)     # 13: callback fee = 77, consumer reverts: fee = 7
    via(hooks[6], 'setFee(uint256)', 1)       # 15: callback panics: Panic(0x11), fee = 7
    via(hooks[7], 'bumpFee(uint256)', 1)      # 17: callback fee = max, caller panics: fee = 7
    for target in (*hooks[8:], EMPTY, SENDER):
        via(target, 'setFee(uint256)', 3)     # 19..31: short, empty, dirty, consumer revert, no code
    add('readFee()', [], [])                   # 32: 7
    while len(calls) < count:
        choice = rng.randrange(4)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), 2 ** 256 - 1])
        if choice == 0:
            add('setAuthority(address)', ['address'], [rng.choice(targets)])
        elif choice == 1:
            add('setFee(uint256)', ['uint256'], [amount])
        elif choice == 2:
            add('bumpFee(uint256)', ['uint256'], [amount])
        else:
            add('readFee()', [], [])
    return calls


def restricted_setter_check(caller, hooks, observations, negative_observations):
    del hooks
    word = lambda n: '0x' + encode(['uint256'], [n]).hex()
    unauthorized = '0x' + keccak(text='Unauthorized(address)')[:4].hex() + encode(['address'], [SENDER]).hex()
    expected = {1: ('ok', word(82), 82), 2: ('ok', '0x', 42), 4: ('ok', word(57), 57),
                6: ('ok', '0x', 1), 7: ('ok', word(3), 3), 9: ('revert', unauthorized, 3),
                11: ('ok', word(7), 7), 13: ('revert', '0x', 7), 15: ('revert', PANIC_OVERFLOW, 7),
                17: ('revert', PANIC_OVERFLOW, 7), 32: ('ok', word(7), 7)}
    expected.update({index: ('revert', '0x', 7) for index in range(19, 32, 2)})
    for route, rows in observations.items():
        for index, (status, data, fee) in expected.items():
            row = rows[index]
            if row['status'] != status or row['data'] != data or slot_word(row, caller, FEE_SLOT) != fee:
                raise HarnessError(f'{route}: restricted setter tx {index} left {row["status"]} '
                                   f'{row["data"]} fee={slot_word(row, caller, FEE_SLOT)}, '
                                   f'expected {status} {data} fee={fee}')
    # Without the callback the model's `bumpFee(5)` reads fee = 0 after the inert consumer.
    if (negative_observations['source'][1]['data'] != word(82)
            or negative_observations['model'][1]['data'] != word(5)):
        raise HarnessError('negative control: restricted setter re-entry without callback went undetected')


SPECS = {
    'ReentrantCallbackFixture': {
        'fixture': FIXTURE,
        'driver': DRIVER,
        'anchor': ANCHOR,
        'hooks': lambda accounts: HOOKS,
        'hook_count': len(HOOKS),
        'plan': transactions_for,
        'negative_prefix': 1,
        'check': trailing_check,
    },
    'SyntheticPostCallWrite': {
        'fixture': POST_CALL_FIXTURE,
        'driver': Path('Contracts/SolidityImportSmoke/PostCallWriteSequenceModel.lean'),
        'anchor': POST_CALL_ANCHOR,
        'hooks': post_call_write_hooks,
        'hook_count': 6,
        'plan': post_call_write_txs,
        'negative_prefix': 1,
        'check': post_call_write_check,
    },
    'SyntheticCallbackTransfer': {
        'fixture': POST_CALL_FIXTURE,
        'driver': Path('Contracts/SolidityImportSmoke/CallbackTransferSequenceModel.lean'),
        'anchor': POST_CALL_ANCHOR,
        'hooks': callback_transfer_hooks,
        'hook_count': 11,
        'plan': callback_transfer_txs,
        'negative_prefix': 6,
        'check': callback_transfer_check,
    },
    'SyntheticPostCallEvent': {
        'fixture': POST_CALL_FIXTURE,
        'driver': Path('Contracts/SolidityImportSmoke/PostCallEventSequenceModel.lean'),
        'anchor': POST_CALL_ANCHOR,
        'hooks': post_call_event_hooks,
        'hook_count': 5,
        'plan': post_call_event_txs,
        'negative_prefix': 1,
        'check': post_call_event_check,
    },
    'SyntheticRestrictedSetter': {
        'fixture': POST_CALL_FIXTURE,
        'driver': Path('Contracts/SolidityImportSmoke/RestrictedSetterSequenceModel.lean'),
        'anchor': POST_CALL_ANCHOR,
        'hooks': restricted_setter_hooks,
        'hook_count': 13,
        'plan': restricted_setter_txs,
        'negative_prefix': 2,
        'check': restricted_setter_check,
        'hook': VIEW_HOOK,
        'hook_contract': 'SelectorViewCallbackHook',
        'program': 'selector-view-callback-v1',
        'storage': view_hook_storage,
        'inert_control': True,
    },
    'TryCatchClauseReentry': {
        'fixture': Path('Contracts/SolidityImportSmoke/TryCatchClauseReentry.sol'),
        'driver': Path('Contracts/SolidityImportSmoke/TryCatchClauseReentryModel.lean'),
        'anchor': TRY_CLAUSE_ANCHOR,
        'hooks': try_clause_hooks,
        'hook_count': 7,
        'plan': try_clause_txs,
        'negative_prefix': 1,
        'check': try_clause_check,
    },
    'TransientReentrantGuard': {
        'fixture': Path('Contracts/SolidityImportSmoke/TransientReentrantGuard.sol'),
        'driver': Path('Contracts/SolidityImportSmoke/TransientReentrantGuardModel.lean'),
        'anchor': TRANSIENT_GUARD_ANCHOR,
        'hooks': transient_guard_hooks,
        'hook_count': 5,
        'plan': transient_guard_txs,
        'negative_prefix': 1,
        'check': transient_guard_check,
    },
    'TransientGuardForwardedTuple': {
        'fixture': Path('Contracts/SolidityImportSmoke/TransientReentrantGuard.sol'),
        'driver': Path('Contracts/SolidityImportSmoke/TransientGuardForwardedTupleModel.lean'),
        'anchor': TRANSIENT_GUARD_ANCHOR,
        'hooks': forwarded_tuple_guard_hooks,
        'hook_count': 6,
        'plan': forwarded_tuple_guard_txs,
        'negative_prefix': 1,
        'check': forwarded_tuple_guard_check,
    },
    # The same contract on solc's legacy pipeline, against the driver imported with
    # `viaIR := false`.
    'TransientGuardForwardedTupleLegacy': {
        'contract': 'TransientGuardForwardedTuple',
        'via_ir': False,
        'fixture': Path('Contracts/SolidityImportSmoke/TransientReentrantGuard.sol'),
        'driver': Path('Contracts/SolidityImportSmoke/TransientGuardForwardedTupleModel.lean'),
        'anchor': TRANSIENT_GUARD_ANCHOR,
        'hooks': forwarded_tuple_guard_hooks,
        'hook_count': 6,
        'plan': forwarded_tuple_guard_txs,
        'negative_prefix': 1,
        'check': forwarded_tuple_guard_check,
    },
}


def campaign(directory, source, template, transactions, seed, shrink_attempts, solc=SOLC, *,
             contract=CONTRACT, anchor=ANCHOR, hook_configs=None, plan=transactions_for,
             negative_prefix=1, check=trailing_check, hook=HOOK, hook_contract=HOOK_CONTRACT,
             program=PROGRAM, storage=hook_storage, inert_control=False, via_ir=True,
             hook_count=None):
    """Run one imported variant and its negative control; returns (exit code, report).
    `via_ir=False` compiles the source without via-IR and imports the driver with
    `viaIR := false`."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path.cwd()
    (directory / 'Sequence.sol').write_text(source)
    if template.count(anchor) != 1:
        raise HarnessError('nonunique imported source anchor')
    driver = directory / 'Driver.lean'
    imported = template.replace(anchor, f'from "{directory}" entry "Sequence.sol"')
    if not via_ir:
        if imported.count('viaIR := true') != 1:
            raise HarnessError('legacy variant needs exactly one `viaIR := true` profile')
        imported = imported.replace('viaIR := true', 'viaIR := false')
    driver.write_text(imported)
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source},
                    hook.name: {'content': (root / hook).read_text()}},
        'settings': {**SETTINGS, 'viaIR': via_ir, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc)['contracts']
    caller_contract = compiled['Sequence.sol'][contract]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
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
    mock = compiled[hook.name][hook_contract]['evm']
    runtime = '0x' + mock['deployedBytecode']['object']
    caller = address(0)
    if hook_configs is None:
        hook_configs = HOOKS
    if callable(hook_configs):
        count_hooks = hook_count if hook_count is not None else SPECS[contract]['hook_count']
        accounts = [address(i + 1) for i in range(count_hooks)]
        configs = hook_configs(accounts)
    else:
        configs = hook_configs
        accounts = [address(i + 1) for i in range(len(configs))]
    hooks = ['0x' + mock['bytecode']['object'] + encode(['uint256'] * len(config), list(config)).hex()
             for config in configs]
    initial = [row for account, config in zip(accounts, configs, strict=True)
               for row in storage(account, config)]
    calls = plan(transactions, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    empty = [str(int(EMPTY, 16)), str(int(SENDER, 16))]

    def adapters(name, environment):
        return {
            'source': EVM(directory / name / 'A', [caller_a, *hooks], initial),
            'model': Denote(directory / name / 'B', driver, caller, initial,
                            byte_call_environment=environment,
                            account_code=[(account, runtime) for account in accounts]),
            'compiled': EVM(directory / name / 'C', [caller_c, *hooks], initial)}

    environment = {'program': program,
                   'accounts': [str(int(a, 16)) for a in accounts],
                   'emptyAccounts': empty, 'gas': '1000000'}
    routes = adapters('campaign', environment)
    result = replay_three_routes(calls, routes)
    report = {'transactions': calls, 'observations': result['observations'],
              'divergences': result['divergences'], 'seed': seed, 'contract': contract,
              'hooks': [[str(v) for v in hook] for hook in configs], 'empty': EMPTY,
              'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
              'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest()}
    if result['divergences']:
        reduced = shrink_sequence(calls, lambda txs: replay_three_routes(txs, routes)['divergences'],
                                  max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    rows = result['observations']['source']
    if {row['status'] for row in rows} != {'ok', 'revert'}:
        raise HarnessError(f'{contract}: campaign must exercise both successful and reverting calls')
    # Negative control: the hooks answer without calling back on the model route only (as
    # accounts without code, or with `inert_control` as inert accounts that keep their view
    # answers and return data).
    if inert_control:
        skipped = {**environment, 'callbacks': False}
    else:
        skipped = {'program': program, 'accounts': [],
                   'emptyAccounts': [str(int(a, 16)) for a in accounts] + empty, 'gas': '1000000'}
    control = replay_three_routes(calls[:negative_prefix], adapters('negative-control', skipped))
    if not control['divergences']:
        raise HarnessError(f'{contract}: negative control without callbacks went undetected')
    check(caller, accounts, result['observations'], control['observations'])
    report['negativeControl'] = {'transactions': negative_prefix,
                                 'divergences': len(control['divergences'])}
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2911)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--only', choices=sorted(SPECS))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    minimum = 3 * (len(HOOKS) + 2) + 3
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every target and call shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='reentrant-callback-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    passed = []
    for name, spec in SPECS.items():
        if args.only and args.only != name:
            continue
        target_dir = output if args.only else output / name
        code, _ = campaign(target_dir, spec['fixture'].read_text(), spec['driver'].read_text(),
                           args.transactions, args.seed, args.shrink_attempts,
                           contract=spec.get('contract', name), anchor=spec['anchor'],
                           hook_configs=spec['hooks'], hook_count=spec.get('hook_count'),
                           via_ir=spec.get('via_ir', True),
                           plan=spec['plan'], negative_prefix=spec['negative_prefix'],
                           check=spec['check'], hook=spec.get('hook', HOOK),
                           hook_contract=spec.get('hook_contract', HOOK_CONTRACT),
                           program=spec.get('program', PROGRAM),
                           storage=spec.get('storage', hook_storage),
                           inert_control=spec.get('inert_control', False))
        if code:
            raise SystemExit(f'reentrant callback divergence ({name}): {target_dir}')
        passed.append(name)
    write_json(output / 'summary.json', {'passed': True, 'contracts': passed,
        'transactions': args.transactions, 'seed': args.seed,
        'scope': 'value-free CALLs whose callee re-enters the caller once (trailing and '
                 'post-CALL state access): source EVM / Denote / compiled model, plus '
                 'no-callback negative controls'})
    print(f'reentrant callback A/B/C agree ({", ".join(passed)}): {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
