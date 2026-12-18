"""Three-route Anvil differential campaign for conditional multi-result tuples whose
components include `bytes memory` / `string memory` (`ConditionalBytesTupleSequence.sol`).

The fixture is the `SafeERC20Lib.safeTransferFrom` shape: an internal helper returns
`isEmptyOrTrueReturn(success, data) ? (true, bytes("")) : (false, data);` from a low-level
`.call`, the caller reads the returned buffer, and `attemptOrFail` re-reverts with the
dynamic custom error `E_Failed(bool, bytes)`.

Compares across `viaIR` and `legacy` (`--no-via-ir`) with solc 0.8.34:
  Route A: solc bytecode on Anvil
  Route B: Verity Lean Denote model (`ConditionalBytesTupleSequenceModel.lean`)
  Route C: Verity compiled Yul bytecode on Anvil

Covers, on both the `bytes` and the `string` form of the conditional:
- the true branch, where the call succeeds with empty returndata and the helper returns the
  empty literal instead of the (empty) call data;
- the false branch from a *successful* call with non-empty returndata (the length is the
  returned buffer's, not the callee's);
- the false branch from a reverted call, whose revert bytes become the returned buffer;
- `attemptOrFail` / `attemptStringOrFail`, which pass that buffer into `E_Failed(bool, bytes)`
  so the exact revert bytes are compared across all three routes;
- an account without code, an empty-success responder and a reverting responder.

The responders are `RecordingCallResponder` (`ExternalCodeAndLowLevelCallResponder.sol`) on the
EVM routes and `recording-call-responder-v1` in Denote, so the callee's own storage effects,
the success flag and the response length all have to agree as well.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import random
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .check_yul_memory_call import EMPTY, SENDER, campaign
from .engine import write_json

FIXTURE = Path('Contracts/SolidityImportSmoke/ConditionalBytesTupleSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/ConditionalBytesTupleSequenceModel.lean')
CONTRACT = 'ConditionalBytesTupleFixture'
ANCHOR = ('from "Contracts/SolidityImportSmoke" '
          'entry "ConditionalBytesTupleSequence.sol"')
# (response word, failed, response length): empty success, short success, 32-byte revert.
RESPONDERS = [
    (0, False, 0),
    (0x11223344556677889900AABBCCDDEEFF000102030405060708090A0B0C0D0E0F, False, 5),
    (0xCAFEBABE00000000000000000000000000000000000000000000000000000001, True, 32),
]
# Calldata the fixture forwards to the responder; it never decodes it, only forwards it.
PAYLOADS = [b'', b'\xa9', bytes(range(31)), bytes(range(33)), bytes(range(70))]
# Every responder and both accounts without code, through all four entry points.
MINIMUM_TRANSACTIONS = 5 * (len(RESPONDERS) + 2)


def transactions_for(count, seed, caller, responders):
    """Both tuple forms against every responder answer, then seeded random calls."""
    targets = [*responders, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []

    def add(function, types, values):
        index = len(calls)
        selector = keccak(text=function)[:4].hex()
        name = function[:function.index('(')]
        encoded = encode(types, values)
        words = [int.from_bytes(encoded[i:i + 32], 'big') for i in range(0, len(encoded), 32)]
        calls.append({'id': str(index), 'function': name, 'args': words, 'sender': SENDER,
                      'target': caller, 'data': '0x' + selector + encoded.hex(),
                      'value': '0x0', 'timestamp': 1000000100 + index,
                      'blockNumber': len(responders) + 2 + index})

    for index, target in enumerate(targets):
        payload = PAYLOADS[index % len(PAYLOADS)]
        add('attempt(address,bytes)', ['address', 'bytes'], [target, payload])
        add('attemptString(address,bytes)', ['address', 'bytes'], [target, payload])
        add('attemptOrFail(address,bytes)', ['address', 'bytes'],
            [target, PAYLOADS[(index + 1) % len(PAYLOADS)]])
        add('attemptStringOrFail(address,bytes)', ['address', 'bytes'],
            [target, PAYLOADS[(index + 2) % len(PAYLOADS)]])
        add('read()', [], [])
    while len(calls) < count:
        target = rng.choice(targets)
        payload = rng.choice(PAYLOADS)
        choice = rng.randrange(6)
        if choice == 0:
            add('attempt(address,bytes)', ['address', 'bytes'], [target, payload])
        elif choice == 1:
            add('attemptString(address,bytes)', ['address', 'bytes'], [target, payload])
        elif choice == 2:
            add('attemptOrFail(address,bytes)', ['address', 'bytes'], [target, payload])
        elif choice == 3:
            add('attemptStringOrFail(address,bytes)', ['address', 'bytes'], [target, payload])
        else:
            add('read()', [], [])
    return calls


def run(output, transactions, seed, shrink_attempts, via_ir):
    output.mkdir(parents=True, exist_ok=True)
    code, report = campaign(output, FIXTURE.read_text(), DRIVER.read_text(),
                            transactions, seed, shrink_attempts, contract=CONTRACT,
                            anchor=ANCHOR, plan=transactions_for, parameters=RESPONDERS,
                            via_ir=via_ir)
    rows = report['observations']['source']
    statuses = {row['status'] for row in rows}
    if statuses != {'ok', 'revert'}:
        raise SystemExit(f'campaign must exercise both statuses, saw {sorted(statuses)}')
    if not any(row['status'] == 'ok' and row['data'] != '0x' for row in rows):
        raise SystemExit('campaign must return data on the success path')
    if not any(row['status'] == 'revert' and len(row['data']) > 2 + 8 * 2 for row in rows):
        raise SystemExit('campaign must revert with a multi-word custom error payload')
    if code:
        raise SystemExit(f'conditional bytes tuple return divergence: {output}')
    write_json(output / 'summary.json', {'passed': True, 'viaIR': via_ir,
                                         'transactions': transactions, 'seed': seed,
                                         'responders': [list(p) for p in RESPONDERS]})
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=32)
    parser.add_argument('--seed', type=int, default=3106)
    parser.add_argument('--shrink-attempts', type=int, default=200)
    parser.add_argument('--no-via-ir', action='store_true',
                        help='compile the source fixture with the legacy pipeline')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every account '
                     'and tuple form')
    directory = args.output.resolve() if args.output else Path(
        tempfile.mkdtemp(prefix='conditional-bytes-tuple-return-', dir='.lake')).resolve()
    directory.mkdir(parents=True, exist_ok=args.output is None)
    run(directory, args.transactions, args.seed, args.shrink_attempts, not args.no_via_ir)
    pipeline = 'legacy' if args.no_via_ir else 'viaIR'
    print(f'conditional bytes tuple return A/B/C agree ({pipeline}, {args.transactions} '
          f'transactions): {directory}')


if __name__ == '__main__':
    main()
