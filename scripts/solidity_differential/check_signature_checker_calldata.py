"""Imported OpenZeppelin 5 `SignatureChecker.isValidSignatureNowCalldata` (EOA + ERC-1271
un-advanced free-memory-pointer `calldatacopy` + `staticcall`, #2920) through source EVM,
Denote and compiled model across 4 cells (`solc 0.8.34` & `0.8.38` x `via-IR` & `legacy`).

Exercises:
- Valid 65-byte EOA signatures, wrong-signer EOA signatures, 64-byte compact and malleable
  high-`s` signatures (`ECDSA.tryRecoverCalldata` + `signer.code.length == 0`);
- Direct `isValidERC1271SignatureNowCalldata` on EOA / empty / 4-byte / 31-byte responders
  with scratch `0x00` pre-populated with `0x1626ba7e...`;
- Signature lengths 0, 1, 31, 32, 33, 64, 65, 130 (including ending at the end of calldata
  and malformed calldata offsets/lengths);
- ERC-1271 contract responders (`WordStaticOracle`): exact magic value `0x1626ba7e`, dirty
  low bit, wrong magic value, 0/4/31-byte short returns, 64-byte return (distinguishing
  OZ 5.7 `gt(returndatasize(), 0x1f)` vs OZ 5.0 `eq(returndatasize(), 0x20)`), reverting
  responders, and calldata-folding responders (`mask != 0`) observing every byte of the
  ABI-encoded `isValidSignature(bytes32,bytes)` payload;
- Helper-forwarded `bytes calldata` (`PermitHelper.verifyForwarded`) and post-call memory
  allocation confirming un-advanced `mload(0x40)` causes zero memory corruption;
- Negative control verifying a wrong selector diverges.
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
from .check_ecrecover import KEYS, N, sign, signer as eoa_signer
from .denote import SequenceAdapter as Denote
from .engine import RELEASES, SOLC, HarnessError, command, solc_compile, source_compiler, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/SignatureCheckerCalldataSequence.sol')
DRIVER = Path('Contracts/SolidityImportSmoke/SignatureCheckerCalldataSequenceModel.lean')
CONTRACT = 'SignatureCheckerCalldataFixture'
ANCHOR = 'from "Contracts/SolidityImportSmoke" entry "SignatureCheckerCalldataSequence.sol"'
WORD_ORACLE = Path('Contracts/SolidityImportSmoke/InterfaceWordStaticCallOracle.sol')
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
SPENDER = '0x' + '00' * 19 + '55'
EMPTY_EOA = '0x' + '00' * 19 + '77'
WORD = (1 << 256) - 1
MAGIC = 0x1626ba7e << 224

# (value, failed, response length, mask) of `WordStaticOracle`
WORD_ORACLES = [
    (MAGIC, False, 32, 0),               # 0: exact ERC-1271 magic value -> true
    (MAGIC | 1, False, 32, 0),           # 1: dirty low bit -> false
    (0xdeadbeef << 224, False, 32, 0),   # 2: wrong magic value -> false
    (MAGIC, False, 4, 0),                # 3: 4-byte unpadded return -> false
    (MAGIC, False, 31, 0),               # 4: 31-byte short return -> false
    (MAGIC, False, 0, 0),                # 5: 0-byte empty return -> false
    (MAGIC, False, 64, 0),               # 6: 64-byte return -> true (v5.7), false (v5.0)
    (MAGIC, True, 32, 0),                # 7: reverts with magic value -> false
    (0, True, 0, 0),                     # 8: reverts with empty data -> false
    (MAGIC, False, 32, WORD),            # 9: calldata-folding (observes every calldata byte)
]

CELLS = {
    '0.8.34-via-ir': ('0.8.34', True),
    '0.8.34-legacy': ('0.8.34', False),
    '0.8.38-via-ir': ('0.8.38', True),
    '0.8.38-legacy': ('0.8.38', False),
}

MINIMUM_TRANSACTIONS = 64

CHECK_NOW = 'checkNow(address,bytes32,bytes)'
CHECK_1271 = 'checkERC1271(address,bytes32,bytes)'
CHECK_1271_V50 = 'checkERC1271V50(address,bytes32,bytes)'
CHECK_DIRTY = 'checkERC1271WithDirtyScratch(address,bytes32,bytes)'
PERMIT = 'permitBySig(address,address,uint256,bytes)'


def selector_of(text):
    return keccak(text=text)[:4]


def create_address(nonce):
    return '0x' + keccak(rlp.encode([bytes.fromhex(SENDER[2:]), nonce]))[-20:].hex()


def word(value):
    return value.to_bytes(32, 'big')


def addr_word(addr):
    return bytes(12) + bytes.fromhex(addr[2:])


def sig_bytes(v, r, s):
    return word(r) + word(s) + bytes([v])


def raw_calldata(function, head_words, payload, offset=None, length=None, truncate=None):
    head_bytes = b''.join(head_words)
    canonical = len(head_bytes) + 32
    offset = canonical if offset is None else offset
    length = len(payload) if length is None else length
    body = bytearray(head_bytes + word(offset))
    start = offset if offset <= 1024 else canonical
    if len(body) < start:
        body += b'\x00' * (start - len(body))
    body = body[:start]
    body += word(length) + payload
    pad = (-len(body)) % 32
    body += b'\x00' * pad
    if truncate is not None:
        body = body[:truncate]
    body += b'\x00' * ((-len(body)) % 32)
    return selector_of(function) + bytes(body)


def roots(template):
    found = re.findall(r'^  function (\w+\([^)]*\))$', template, re.M)
    if not found:
        raise HarnessError('model driver lists no imported roots')
    return found


def transactions_for(count, seed, contract, responders):
    rng = random.Random(seed)
    calls = []
    block_offset = 2 + len(responders)

    def add(function, data):
        index = len(calls)
        if (len(data) - 4) % 32:
            raise HarnessError('calldata after selector must be word-aligned')
        words = [int.from_bytes(data[i:i + 32], 'big') for i in range(4, len(data), 32)]
        calls.append({
            'id': str(index),
            'function': function[:function.index('(')],
            'args': words,
            'sender': SENDER,
            'target': contract,
            'data': '0x' + data.hex(),
            'value': '0x0',
            'timestamp': 1000000100 + index,
            'blockNumber': block_offset + index,
        })

    def permit_digest(owner, spender, value, nonce):
        encoded = encode(['address', 'address', 'address', 'uint256', 'uint256'],
                         [contract, owner, spender, value, nonce])
        return keccak(encoded)

    # 1. EOA signatures via checkNow and stateful permitBySig
    key0, key1 = KEYS[0], KEYS[1]
    eoa0, eoa1 = eoa_signer(key0), eoa_signer(key1)
    d0 = keccak(text='sigchecker-eoa-0')
    v0, r0, s0 = sign(key0, d0)
    good0 = sig_bytes(v0, r0, s0)
    high_s0 = sig_bytes(55 - v0, r0, N - s0)
    compact64 = good0[:64]

    # Valid EOA, wrong signer, high-s malleable, 64-byte compact
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(eoa0), d0], good0))
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(eoa1), d0], good0))
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(eoa0), d0], high_s0))
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(eoa0), d0], compact64))

    # Direct ERC-1271 on EOA with dirty scratch 0x00 -> must return false
    add(CHECK_DIRTY, raw_calldata(CHECK_DIRTY, [addr_word(eoa0), d0], good0))
    add(CHECK_DIRTY, raw_calldata(CHECK_DIRTY, [addr_word(EMPTY_EOA), d0], b''))
    add(CHECK_1271_V50, raw_calldata(CHECK_1271_V50, [addr_word(EMPTY_EOA), d0], good0))

    # 2. All ERC-1271 responders across signature lengths 0, 1, 31, 32, 33, 64, 65, 130
    sig_lengths = [
        b'',
        b'\xaa',
        bytes(range(1, 32)),
        bytes(range(1, 33)),
        bytes(range(1, 34)),
        compact64,
        good0,
        bytes((i * 7 + 3) % 256 for i in range(130)),
    ]
    for i, resp in enumerate(responders):
        digest = keccak(text=f'sigchecker-1271-{i}')
        payload = sig_lengths[i % len(sig_lengths)]
        add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(resp), digest], payload))
        add(CHECK_1271, raw_calldata(CHECK_1271, [addr_word(resp), digest], payload))
        add(CHECK_1271_V50, raw_calldata(CHECK_1271_V50, [addr_word(resp), digest], payload))
        add(CHECK_DIRTY, raw_calldata(CHECK_DIRTY, [addr_word(resp), digest], payload))

    # Every signature length against exact-magic (0) and calldata-folding (9) responders
    for payload in sig_lengths:
        d = keccak(b'len-test-' + payload)
        add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(responders[0]), d], payload))
        add(CHECK_1271, raw_calldata(CHECK_1271, [addr_word(responders[9]), d], payload))
        add(CHECK_1271_V50, raw_calldata(CHECK_1271_V50, [addr_word(responders[9]), d], payload))

    # Malformed calldata offset / truncated length (ABI revert)
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(responders[0]), d0], good0, offset=2**64))
    add(CHECK_NOW, raw_calldata(CHECK_NOW, [addr_word(responders[0]), d0], good0, length=200))

    # 3. Stateful permitBySig (helper-forwarded bytes calldata + post-call memory allocation)
    p0 = permit_digest(eoa0, SPENDER, 1000, 0)
    pv0, pr0, ps0 = sign(key0, p0)
    add(PERMIT, raw_calldata(PERMIT, [addr_word(eoa0), addr_word(SPENDER), word(1000)],
                             sig_bytes(pv0, pr0, ps0)))
    # Replayed EOA permit (nonce is now 1) -> reverts InvalidSignature
    add(PERMIT, raw_calldata(PERMIT, [addr_word(eoa0), addr_word(SPENDER), word(1000)],
                             sig_bytes(pv0, pr0, ps0)))
    # Valid ERC-1271 contract permit (responder 0 = exact magic)
    add(PERMIT, raw_calldata(PERMIT, [addr_word(responders[0]), addr_word(SPENDER), word(2000)],
                             bytes(range(1, 34))))
    # Rejected ERC-1271 contract permit (responder 3 = 4-byte short return, responder 7 = revert)
    add(PERMIT, raw_calldata(PERMIT, [addr_word(responders[3]), addr_word(SPENDER), word(3000)],
                             good0))
    add(PERMIT, raw_calldata(PERMIT, [addr_word(responders[7]), addr_word(SPENDER), word(4000)],
                             good0))

    # Random fill up to `count`
    all_signers = [eoa0, eoa1, EMPTY_EOA] + responders
    while len(calls) < count:
        fn = rng.choice([CHECK_NOW, CHECK_1271, CHECK_1271_V50, CHECK_DIRTY])
        target = rng.choice(all_signers)
        digest = rng.randbytes(32)
        payload = rng.choice(sig_lengths)
        add(fn, raw_calldata(fn, [addr_word(target), digest], payload))

    return calls


def run_cell(cell_name, solc_version, via_ir, count, seed, directory, negative=False, shrink_attempts=20):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    _, solc_bin = source_compiler({'solc': RELEASES[solc_version]['long_version']})
    source = FIXTURE.read_text()
    template = DRIVER.read_text()
    if template.count(ANCHOR) != 1 or template.count('viaIR := true') != 1:
        raise HarnessError('nonunique imported source anchor or pipeline setting')

    model_source = source
    if negative:
        model_source = source.replace(
            'bytes4 selector = IERC1271.isValidSignature.selector;',
            'bytes4 selector = bytes4(0xdeadbeef);',
            1,
        )
        if model_source == source:
            raise HarnessError('negative control anchor not found')
    (directory / 'Sequence.sol').write_text(model_source)
    driver = directory / 'Driver.lean'
    driver.write_text(
        template.replace(ANCHOR, f'from "{directory}" entry "Sequence.sol"')
                .replace('viaIR := true', f'viaIR := {"true" if via_ir else "false"}')
    )

    settings = {'evmVersion': 'osaka', 'viaIR': via_ir, 'optimizer': {'enabled': True, 'runs': 466},
                'metadata': {'bytecodeHash': 'none'}}
    compiled = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source}},
        'settings': {**settings, 'outputSelection': {'*': {'*': [
            'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']}}},
    }, directory, directory / 'solc', solc=solc_bin)['contracts']
    oracle_compiled = solc_compile({
        'language': 'Solidity',
        'sources': {WORD_ORACLE.name: {'content': WORD_ORACLE.read_text()}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True,
                     'optimizer': {'enabled': True, 'runs': 466},
                     'metadata': {'bytecodeHash': 'none'},
                     'outputSelection': {'*': {'*': [
                         'evm.bytecode.object', 'evm.deployedBytecode.object']}}},
    }, directory, directory / 'oracle-solc', solc=SOLC)['contracts']
    caller_contract = compiled['Sequence.sol'][CONTRACT]
    identifiers = caller_contract['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json', [int(identifiers[s], 16) for s in roots(template)])
    command(['lake', 'env', 'lean', '--run', str(driver), 'compile',
             str(directory / 'selectors.json'), str(directory / 'model.yul')],
            timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=SOLC)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')

    caller_a = '0x' + caller_contract['evm']['bytecode']['object']
    caller_c = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    caller = create_address(0)
    accounts = [create_address(i + 1) for i in range(len(WORD_ORACLES))]
    mock = oracle_compiled[WORD_ORACLE.name]['WordStaticOracle']['evm']
    deployed = [
        '0x' + mock['bytecode']['object'] + encode(['uint256', 'bool', 'uint256', 'uint256'], list(p)).hex()
        for p in WORD_ORACLES
    ]
    initial = [
        (account, '0x' + slot.to_bytes(32, 'big').hex(), '0x' + int(val).to_bytes(32, 'big').hex())
        for account, words in zip(accounts, WORD_ORACLES, strict=True)
        for slot, val in enumerate(words)
    ]
    empty_accounts = [eoa_signer(KEYS[0]), eoa_signer(KEYS[1]), EMPTY_EOA, SENDER]
    environment = {
        'program': 'ecrecover-and-word-static-oracle-v1',
        'accounts': [str(int(a, 16)) for a in accounts],
        'emptyAccounts': [str(int(a, 16)) for a in empty_accounts],
        'gas': '1000000',
    }
    code = [(account, '0x' + mock['deployedBytecode']['object']) for account in accounts]
    calls = transactions_for(count, seed, caller, accounts)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [caller_a, *deployed], initial),
        'model': Denote(directory / 'B', driver, caller, initial,
                        byte_call_environment=environment, account_code=code),
        'compiled': EVM(directory / 'C', [caller_c, *deployed], initial),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'cell': cell_name, 'transactions': calls, 'observations': result['observations'],
        'divergences': result['divergences'], 'seed': seed, 'viaIR': via_ir, 'solc': solc_version,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    write_json(directory / 'campaign.json', report)
    if negative:
        if not result['divergences']:
            raise HarnessError(f'{cell_name} negative control unexpectedly agreed')
        return {'cell': cell_name, 'negative': True, 'diverged': True,
                'divergences': len(result['divergences'])}
    if result['divergences']:
        reduced = shrink_sequence(
            calls, lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts)
        write_json(directory / 'reduced.json', reduced)
        raise HarnessError(f'{cell_name} diverged ({len(result["divergences"])} divergences); see {directory / "reduced.json"}')
    return {'cell': cell_name, 'ok': True, 'transactions': len(calls)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=MINIMUM_TRANSACTIONS)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--cell', choices=list(CELLS.keys()))
    parser.add_argument('--shrink-attempts', type=int, default=20)
    parser.add_argument('--negative', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.transactions < MINIMUM_TRANSACTIONS:
        raise HarnessError(f'--transactions must be at least {MINIMUM_TRANSACTIONS}')
    workspace = Path.cwd()
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='sigchecker-calldata-', dir=workspace / '.lake')))
    output.mkdir(parents=True, exist_ok=True)
    selected = [args.cell] if args.cell else list(CELLS.keys())
    summary = []
    for name in selected:
        solc_ver, via_ir = CELLS[name]
        cell_dir = output if (args.cell and not args.negative) else output / name
        summary.append(run_cell(name, solc_ver, via_ir, args.transactions, args.seed,
                                cell_dir, negative=False, shrink_attempts=args.shrink_attempts))
    if args.negative or not args.cell:
        summary.append(run_cell('0.8.34-via-ir-negative', '0.8.34', True,
                                MINIMUM_TRANSACTIONS, args.seed,
                                output / 'negative', negative=True,
                                shrink_attempts=args.shrink_attempts))
    write_json(output / 'summary.json', {'results': summary})
    print(f'PASS: {len(summary)} checks passed ({output})')


if __name__ == '__main__':
    main()
