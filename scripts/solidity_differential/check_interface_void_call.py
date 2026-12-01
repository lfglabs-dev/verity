"""Imported typed external calls without return values through source EVM, Denote and compiled model.

The fixture calls `nonpayable` and `payable` interface functions that return nothing,
as whole expression statements, with scalar, `enum`, `msg.data`, calldata-bytes and
empty argument lists, and one `nonpayable` function with a `bytes32` result and an
`enum` argument (return data expected: no code check, a no-data revert on short
return data). solc reverts with no data when the target has no code, forwards a
failed call's complete return data and ignores a successful call's return data,
whatever its length or contents. An inline `Kind(raw)` conversion as a whole argument
(void and with a result) converts at the argument's position, left to right beside
checked arithmetic and an increment, and panics with 0x21 out of range before the code
check; `address payable` parameters (a root parameter and a `payable(a)` conversion)
encode as `address` words. The responders record the first four calldata words,
selector included, so a wrong selector or enum word diverges. `try` of the same calls with a catch-all clause, as the
last interaction (nothing after it reads or writes storage), runs the success clause on
any successful call (no return data is decoded), the catch clause on a failed call (its
effects rolled back) and reverts uncaught with no data when the target has no code.
The A/B/C sequence reuses the Yul memory call campaign: the recording responders
(every response shape, success and failure, calldata size and first four words
recorded in storage), one account without code and the sender EOA. A divergence is
shrunk to a deletion-minimal sequence.
"""
import argparse
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .check_yul_memory_call import EMPTY, RESPONDERS, SENDER, campaign
from .engine import write_json

FIXTURE = Path('Contracts/SolidityImportSmoke/InterfaceVoidCallSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/InterfaceVoidCallSequenceModel.lean')
CONTRACT = 'InterfaceVoidCallFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "InterfaceVoidCallSequence.sol"'


def transactions_for(count, seed, caller, responders):
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        encoded = encode(types, values)
        # The model's argument words are the calldata words after the selector, tails included.
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    def add_raw(function, words):
        # Hand-built calldata: argument words the ABI encoder would not produce.
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        data = b''.join(w.to_bytes(32, 'big') for w in words)
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + data.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    def payload():
        return rng.choice([b'', b'\x01', bytes(31), bytes(range(32)), bytes(range(33)),
                           rng.randbytes(rng.randrange(1, 100))])

    # Every target through every call shape, then random calls.
    for index, target in enumerate(targets):
        add('ping(address,uint256)', ['address', 'uint256'], [target, 7 + index])
        add('relay(address)', ['address'], [target])
        add('relayData(address,bytes)', ['address', 'bytes'], [target, bytes(range(index + 30))])
        add('poke(address)', ['address'], [target])
        add('fund(address,uint128)', ['address', 'uint128'], [target, 2 ** 128 - 1 - index])
        add('signal(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, index % 2])
        add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, (index + 1) % 2])
        add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, index % 2])
        add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, (index + 1) % 2])
        add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
            [target, index % 2, index])
        add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
            [target, (index + 1) % 2, 3 * index])
        add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'],
            [target, bytes(range(index + 5)), index % 2])
        add('notifyFlag(address,address)', ['address', 'address'], [target, targets[-1 - index]])
        add('payTo(address,address)', ['address', 'address'], [target, targets[-1 - index]])
        add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, targets[index - 1], index % 2])
        add('tryPing(address,uint256)', ['address', 'uint256'], [target, 11 + index])
        add('tryCast(address,uint8)', ['address', 'uint8'], [target, (index + 1) % 2])
        add('tryRelay(address,bytes)', ['address', 'bytes'], [target, bytes(range(index + 3))])
        add('tryPoke(address,bool)', ['address', 'bool'], [target, False])
        add('tryPoke(address,bool)', ['address', 'bool'], [target, True])
    # An out-of-range ordinal panics (0x21) before the call.
    add('signal(address,address,uint8)', ['address', 'address', 'uint8'], [targets[0], SENDER, 2])
    add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
        [targets[0], SENDER, 255])
    # Inline conversions out of range panic (0x21) before the call, also towards an
    # account without code, and roll back the write before the call.
    for target in (targets[0], EMPTY):
        add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'], [target, SENDER, 2])
        add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
            [target, SENDER, 255])
        add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'], [target, SENDER, 2])
    # `lastAmount` is near 2^128 (set by `fund`): the first failing argument decides.
    huge = 2 ** 256 - 1
    add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 2, huge])
    add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 1, huge])
    add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[0], 2, huge])
    add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'], [targets[1], 2, 0])
    # A dirty `address payable` root parameter: the ABI decoder reverts with no data.
    add_raw('payTo(address,address)', [int(targets[0], 16), (1 << 160) | int(SENDER, 16)])
    add_raw('payToWord(address,address,uint8)', [int(targets[0], 16), 1 << 255, 0])
    add('tryCast(address,uint8)', ['address', 'uint8'], [targets[0], 2])
    add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'], [targets[0], bytes(40), 2])
    add('read()', [], [])
    while len(calls) < count:
        choice = rng.randrange(19)
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(8), rng.getrandbits(256)])
        if choice == 0:
            add('ping(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 1:
            add('relay(address)', ['address'], [target])
        elif choice == 2:
            add('relayData(address,bytes)', ['address', 'bytes'], [target, payload()])
        elif choice == 3:
            add('poke(address)', ['address'], [target])
        elif choice == 4:
            add('fund(address,uint128)', ['address', 'uint128'], [target, amount % 2 ** 128])
        elif choice == 6:
            add('signal(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 1, 2, 255])])
        elif choice == 7:
            add('signalWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 0, 1, 2, 255])])
        elif choice == 11:
            add('castSignal(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 1, 2, 255])])
        elif choice == 12:
            add('castSignalWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 0, 1, 2, 255])])
        elif choice == 13:
            add('castFirst(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
                [target, rng.choice([0, 1, 2]), rng.choice([0, amount, huge])])
        elif choice == 14:
            add('castLast(address,uint8,uint256)', ['address', 'uint8', 'uint256'],
                [target, rng.choice([0, 1, 2]), rng.choice([0, amount, huge])])
        elif choice == 15:
            add('payTo(address,address)', ['address', 'address'], [target, rng.choice(targets)])
        elif choice == 16:
            add('payToWord(address,address,uint8)', ['address', 'address', 'uint8'],
                [target, rng.choice(targets), rng.choice([0, 1, 2])])
        elif choice == 17:
            add('tryCast(address,uint8)', ['address', 'uint8'], [target, rng.choice([0, 1, 2, 255])])
        elif choice == 18:
            add('castRelay(address,bytes,uint8)', ['address', 'bytes', 'uint8'],
                [target, payload(), rng.choice([0, 1, 2, 255])])
        elif choice == 8:
            add('tryPing(address,uint256)', ['address', 'uint256'], [target, amount])
        elif choice == 9:
            add('tryRelay(address,bytes)', ['address', 'bytes'], [target, payload()])
        elif choice == 10:
            add('tryPoke(address,bool)', ['address', 'bool'], [target, rng.random() < 0.5])
        else:
            add('read()', [], [])
    return calls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=256)
    parser.add_argument('--seed', type=int, default=4219)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    minimum = 20 * (len(RESPONDERS) + 2) + 17
    if args.transactions < minimum:
        parser.error(f'at least {minimum} transactions cover every target and call shape')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='interface-void-call-', dir='.lake')).resolve())
    output.mkdir(parents=True, exist_ok=args.output is None)
    code, _ = campaign(output, FIXTURE.read_text(), DRIVER.read_text(), args.transactions, args.seed,
                       args.shrink_attempts, contract=CONTRACT, anchor=ANCHOR, plan=transactions_for)
    if code:
        raise SystemExit(f'interface void call divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'transactions': args.transactions,
        'seed': args.seed, 'scope': 'imported typed external calls without return values: '
                                    'source EVM / Denote / compiled model'})
    print(f'interface void call A/B/C agree: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
