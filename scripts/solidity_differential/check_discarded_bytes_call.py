"""Three-route Anvil differential campaign for typed external interface `CALL`s
whose single `bytes memory` result is discarded as a whole expression statement
(`DiscardedBytesCallSequence.sol`): a `payable` or `nonpayable` callee, scalar
arguments and an `abi.encodeCall` bytes payload.

Compares across `viaIR` and `legacy` (solc 0.8.34 and 0.8.38):
  Route A: solc bytecode on Anvil
  Route B: Verity Lean Denote model (`DiscardedBytesCallSequenceModel.lean`)
  Route C: Verity compiled Yul bytecode on Anvil

Covers:
- exact request bytes: the responder records calldatasize and its first nine
  calldata words, so selector, scalar arguments and the dynamic tail (including
  the 68-byte `abi.encodeCall` payload and the 4-byte short payload) must agree
- positive stateful success and follow-on effects: the responder counter and
  calldata words and the caller's post-call `receipts[target]` write must persist
- encoded empty bytes, 5-byte odd length with dirty trailing bytes, 65 bytes,
  extra trailing bytes, offset 0, an unaligned offset 33, and an exact boundary
- malformed return data: short replies (0, 31, 32, 63 bytes), offsets past
  `2^64 - 1` and past the reply, a length past `2^64 - 1`, an allocation past
  `2^64 - 1` (`Panic(0x41)`), a truncated tail, and a boundary sweep of
  `length = 2^64 - d` for d in 256..448 (both pipelines and both payload sizes)
- an account without code and the sender EOA (successful CALL, empty reply, the
  decoder reverts with no data; no `extcodesize` precheck)
- bubbled reverts: empty, 4-byte and 100-byte callee revert payloads forwarded
  unchanged
"""
from __future__ import annotations

import argparse
from pathlib import Path
import random
import tempfile

from eth_abi import encode
from eth_utils import keccak
import rlp

from .anvil import SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import HarnessError, command, solc_compile, write_json
from .identity import ImplementationIdentity
from .stateful import replay_three_routes

SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
EMPTY = '0x' + '00' * 19 + '77'
TO = '0x' + '00' * 19 + '42'
FUNCTIONS = [
    'runPayable(address,address,address,uint256)',
    'runNonpayable(address,address,address,uint256)',
    'runShortPayload(address,address)',
    'runAfterVoidCall(address,address,address)',
]
FIXTURE = Path('Contracts/SolidityImportSmoke/DiscardedBytesCallSequence.sol')
RESPONDER = Path('Contracts/SolidityImportSmoke/DiscardedBytesResponder.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/DiscardedBytesCallSequenceModel.lean')
LEGACY_DRIVER = Path('Contracts/SolidityImportSmoke/DiscardedBytesCallLegacyModel.lean')


def word(value: int) -> bytes:
    return value.to_bytes(32, 'big')


def bytes_to_6_words(raw: bytes) -> tuple[int, int, int, int, int, int]:
    assert len(raw) <= 192
    padded = raw.ljust(192, b'\x00')
    return tuple(int.from_bytes(padded[i:i + 32], 'big') for i in range(0, 192, 32))


def canonical_bytes(payload: bytes, extra: bytes = b'') -> bytes:
    return word(32) + word(len(payload)) + payload + extra


def build_responders():
    """Return `(specs, indices)`; a spec is the responder's ten constructor words."""
    specs = []
    names = {}

    def add_spec(name, raw: bytes, *, ret_len: int | None = None, flags: int = 0):
        w0, w1, w2, w3, w4, w5 = bytes_to_6_words(raw)
        specs.append((w0, w1, w2, w3, w4, w5, len(raw) if ret_len is None else ret_len,
                      flags, 0, 0))
        names[name] = len(specs) - 1

    add_spec('empty', canonical_bytes(b''))
    add_spec('odd_5_dirty', canonical_bytes(b'\x11\x22\x33\x44\x55', b'\xff' * 27))
    add_spec('bytes_65', canonical_bytes(bytes(range(65))))
    add_spec('extra_trailing', canonical_bytes(b'\x11\x22\x33\x44\x55', b'\xaa' * 40))
    add_spec('offset_zero', word(0))
    # offset 33: the length word starts at byte 33 (inside the second word).
    unaligned = word(33) + b'\x00' + word(5) + b'\xaa\xbb\xcc\xdd\xee' + b'\x00' * 26
    add_spec('offset_33', unaligned, ret_len=70)
    add_spec('exact_tail', canonical_bytes(b'\x01' * 10))
    add_spec('short_0', b'', ret_len=0)
    add_spec('short_31', b'\x00' * 31, ret_len=31)
    add_spec('short_32', word(32), ret_len=32)
    add_spec('short_63', word(32) + word(0), ret_len=63)
    add_spec('offset_2p64', word(1 << 64), ret_len=32)
    add_spec('offset_2p256m1', word((1 << 256) - 1), ret_len=32)
    add_spec('offset_past_reply', word(65), ret_len=96)
    add_spec('length_2p64', word(32) + word(1 << 64), ret_len=64)
    add_spec('length_2p64m1', word(32) + word((1 << 64) - 1), ret_len=64)
    # Boundary sweep around solc's persistent payload/request allocation for both
    # pipelines and both payload sizes: the allocation guard flips between 2^64-d
    # and empty revert as d crosses the pipeline-dependent free-pointer base.
    for d in range(256, 449, 32):
        add_spec(f'boundary_{d}', word(32) + word((1 << 64) - d), ret_len=64)
    add_spec('near_limit', word(32) + word((1 << 64) - 512))
    add_spec('tail_truncated', word(32) + word(10) + b'\x01' * 4, ret_len=68)
    add_spec('revert_empty', b'', ret_len=0, flags=1)
    add_spec('revert_4', b'\xde\xad\xbe\xef', ret_len=4, flags=1)
    add_spec('revert_100', bytes((i * 3 + 1) % 256 for i in range(100)), ret_len=100, flags=1)
    return specs, names


SPECS, INDICES = build_responders()
MINIMUM_TRANSACTIONS = 3 * (len(SPECS) + 2)


def address(nonce: int) -> str:
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def plan(count: int, seed: int, caller: str, accounts: list[str]) -> list[dict]:
    targets = [*accounts, EMPTY, SENDER]
    rng = random.Random(seed)
    calls = []
    first_block = len(accounts) + 2

    def add(sig: str, types: list[str], values: list):
        n = len(calls)
        sel = keccak(text=sig)[:4].hex()
        name = sig[:sig.index('(')]
        enc = encode(types, values)
        words = [int.from_bytes(enc[i:i + 32], 'big') for i in range(0, len(enc), 32)]
        calls.append({
            'id': str(n),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': caller,
            'data': '0x' + sel + enc.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + n,
            'blockNumber': first_block + n,
        })

    for index, target in enumerate(targets):
        amount = 1 + index * 7
        add('runPayable(address,address,address,uint256)',
            ['address', 'address', 'address', 'uint256'],
            [target, TO, SENDER, amount])
        add('runNonpayable(address,address,address,uint256)',
            ['address', 'address', 'address', 'uint256'],
            [target, SENDER, TO, amount + 1])
        add('runShortPayload(address,address)', ['address', 'address'], [target, TO])
    # Repeat a successful stateful call to accumulate the responder counter.
    add('runPayable(address,address,address,uint256)',
        ['address', 'address', 'address', 'uint256'],
        [accounts[INDICES['odd_5_dirty']], TO, SENDER, 99])
    add('runNonpayable(address,address,address,uint256)',
        ['address', 'address', 'address', 'uint256'],
        [accounts[INDICES['empty']], SENDER, TO, 100])
    # Same-frame composition: a preceding zero-argument void call must not advance
    # the free-memory pointer before the discarded-bytes decoder's 2^64-d boundary.
    void_target = accounts[INDICES['short_0']]
    add('runAfterVoidCall(address,address,address)',
        ['address', 'address', 'address'],
        [void_target, accounts[INDICES['odd_5_dirty']], TO])
    for d in range(256, 449, 32):
        add('runAfterVoidCall(address,address,address)',
            ['address', 'address', 'address'],
            [void_target, accounts[INDICES[f'boundary_{d}']], TO])
    while len(calls) < count:
        target = rng.choice(targets)
        amount = rng.choice([0, 1, 7, rng.getrandbits(64)])
        choice = rng.randrange(3)
        if choice == 0:
            add('runPayable(address,address,address,uint256)',
                ['address', 'address', 'address', 'uint256'],
                [target, rng.choice([TO, SENDER]), SENDER, amount])
        elif choice == 1:
            add('runNonpayable(address,address,address,uint256)',
                ['address', 'address', 'address', 'uint256'],
                [target, SENDER, rng.choice([TO, SENDER]), amount])
        else:
            add('runShortPayload(address,address)', ['address', 'address'],
                [target, rng.choice([TO, SENDER])])
    return calls


def run_mode(*, root: Path, output: Path, solc_path: Path, via_ir: bool,
             transactions: int, seed: int):
    fixture = root / FIXTURE
    responder = root / RESPONDER
    driver = root / (DRIVER if via_ir else LEGACY_DRIVER)
    output.mkdir(parents=True, exist_ok=True)

    settings = {
        'evmVersion': 'osaka',
        'viaIR': via_ir,
        'optimizer': {'enabled': True, 'runs': 466},
        'metadata': {'bytecodeHash': 'none'},
    }
    compiled = solc_compile(
        {
            'language': 'Solidity',
            'sources': {
                fixture.name: {'content': fixture.read_text()},
                responder.name: {'content': responder.read_text()},
            },
            'settings': {
                **settings,
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.deployedBytecode.object',
                                                  'evm.methodIdentifiers']}},
            },
        },
        fixture.parent,
        output / 'solc',
        solc=solc_path,
    )['contracts']
    caller_evm = compiled[fixture.name]['DiscardedBytesCallFixture']['evm']
    identifiers = caller_evm['methodIdentifiers']
    selectors = [int(identifiers[sig], 16) for sig in FUNCTIONS]
    write_json(output / 'selectors.json', selectors)

    identity = ImplementationIdentity(driver, extra_inputs=[fixture, responder])
    command(
        ['lake', 'env', 'lean', '--run', driver, 'compile',
         output / 'selectors.json', output / 'model.yul'],
        timeout=900,
        log=output / 'compile-model.log',
    )
    identity.verify()

    compiled_yul = solc_compile(
        {
            'language': 'Yul',
            'sources': {'Model.yul': {'content': (output / 'model.yul').read_text()}},
            'settings': {
                'evmVersion': 'osaka',
                'optimizer': {'enabled': True, 'runs': 466},
                'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
            },
        },
        fixture.parent,
        output / 'compiled',
        solc=solc_path,
    )
    objects = list(compiled_yul['contracts']['Model.yul'].values())
    if len(objects) != 1:
        raise HarnessError('expected exactly one Verity-compiled Yul object')

    caller_a = '0x' + caller_evm['bytecode']['object']
    caller_c = '0x' + objects[0]['evm']['bytecode']['object']
    mock_bin = compiled[responder.name]['DiscardedBytesResponder']['evm']['bytecode']['object']
    # Runtime code the EVM routes deploy at every responder account (no immutables, so
    # identical for all of them): the model observes it through `extcodesize`, which solc
    # checks before a void typed call such as `touch()`.
    responder_evm = compiled[responder.name]['DiscardedBytesResponder']['evm']
    mock_runtime = '0x' + responder_evm['deployedBytecode']['object']

    caller = address(0)
    accounts = [address(i + 1) for i in range(len(SPECS))]
    responder_bytecodes = [
        '0x' + mock_bin + encode(['uint256'] * 10, list(spec)).hex()
        for spec in SPECS
    ]
    initial = [
        (acct, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(val).to_bytes(32, 'big').hex())
        for acct, spec in zip(accounts, SPECS, strict=True)
        for slot, val in enumerate(spec)
    ]
    calls = plan(transactions, seed, caller, accounts)
    write_json(output / 'transactions.json', calls)

    environment = {
        'program': 'discarded-bytes-responder-v1',
        'gas': '2000000',
        'accounts': [str(int(a, 16)) for a in accounts],
        'emptyAccounts': [str(int(EMPTY, 16)), str(int(SENDER, 16))],
    }
    adapters = {
        'source': EVMAdapter(output / 'A', [caller_a, *responder_bytecodes], initial),
        'model': DenoteAdapter(output / 'B', driver, caller, initial, identity=identity,
                               byte_call_environment=environment,
                               account_code=[(acct, mock_runtime) for acct in accounts]),
        'compiled': EVMAdapter(output / 'C', [caller_c, *responder_bytecodes], initial),
    }

    result = replay_three_routes(calls, adapters)
    identity.verify()
    write_json(output / 'campaign.json', {'transactions': calls, **result})
    if result['divergences']:
        raise HarnessError(
            f'A/B/C divergence [solc={solc_path.name} viaIR={via_ir}]: {output / "campaign.json"}')
    rows = result['observations']['source']
    statuses = {row['status'] for row in rows}
    if statuses != {'ok', 'revert'}:
        raise HarnessError('discarded bytes call campaign must exercise both ok and revert paths')
    ok_count = sum(1 for row in rows if row['status'] == 'ok')
    if ok_count < 3 * 7:
        raise HarnessError('discarded bytes call campaign covered too few successful calls')
    if not any(row['status'] == 'revert' and row['data'].startswith('0x4e487b71')
               for row in rows):
        raise HarnessError('campaign must exercise the allocation Panic(0x41)')
    if not any(row['status'] == 'revert' and row['data'] == '0xdeadbeef' for row in rows):
        raise HarnessError('campaign must forward a callee revert payload')
    print(f'Anvil 3-route A/B/C PASS: {len(calls)}/{len(calls)} transactions agree bit-for-bit '
          f'[solc={solc_path.name} viaIR={via_ir}]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--solc', type=Path, default=None)
    parser.add_argument('--legacy', action='store_true')
    parser.add_argument('--transactions', type=int, default=104)
    parser.add_argument('--seed', type=int, default=5217)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        parser.error(f'at least {MINIMUM_TRANSACTIONS} transactions cover every target')
    root = Path(__file__).resolve().parents[2]
    solc = args.solc if args.solc is not None else root / '.lake/solidity-import/solc-0.8.34'
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=True)
    else:
        output = Path(tempfile.mkdtemp(prefix='discarded-bytes-call-', dir=root / '.lake')).resolve()
    run_mode(root=root, output=output, solc_path=solc, via_ir=not args.legacy,
             transactions=args.transactions, seed=args.seed)


if __name__ == '__main__':
    main()
