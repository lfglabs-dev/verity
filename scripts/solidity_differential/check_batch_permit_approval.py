"""A/B/C differential check for batch permit approvals, bytes32[] encodePacked, and ERC-7201 EIP-712 strings.

Replays `BatchPermitApprovalSequence.sol` across source EVM (solc), Denote (imported
CompilationModel), and compiled model (Verity Yul -> solc -> EVM) on the 4-cell matrix
(`solc 0.8.34` and `0.8.38` x `via-IR` and `legacy`, `osaka`):

* `Item[] calldata` and `Item calldata` forwarding through internal/library helpers
  (`BatchPermitHelper.executeBatch` -> `_hashItems` -> `_hashItem`, `_scoreItem`);
* `0`, `1`, and `3` struct-array elements across all four `Kind` variants (`ALPHA`, `BETA`,
  `GAMMA`, `DELTA`), including `abi.decode(item.data, ...)` for tuples and flat structs
  with `enum` members;
* `new bytes32[](n)` + loop writes + `keccak256(abi.encodePacked(hashes))` (including
  `n == 0` -> `keccak256("")`, `Panic(0x32)` out-of-bounds, and `bytes32[] calldata`);
* Malformed outer `Item[]` offset/length, malformed inner `item.data` offset/length
  (including wrapped backwards offsets `2^256 - 64`), short/malformed `abi.decode(item.data, ...)`
  payloads, and out-of-range `enum` values (both `Item.kind` and inside `item.data`);
* ERC-7201 EIP-712 `_domainSeparatorV4()` / `hashTypedData()` across `0`, `15`, `31`, `32`,
  `33`, `64`, and `70`-byte storage strings, plus corrupt storage string tags (`Panic(0x22)`).
"""
import argparse
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from eth_abi import encode
from eth_utils import keccak

from .anvil import SequenceAdapter as EVM
from .denote import SequenceAdapter as Denote
from .engine import ROOT, SOLC, WORKSPACE, HarnessError, command, solc_compile, write_json
from .stateful import replay_three_routes, shrink_sequence

FIXTURE = Path('Contracts/SolidityImportSmoke/BatchPermitApprovalSequence.sol')
CONTRACT = 'BatchPermitApprovalFixture'
SENDER = '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266'
DEPLOYED_CONTRACT = '0x5fbdb2315678afecb367f032d93f642f64180aa3'
OWNER_1 = '0x000000000000000000000000000000000000a101'
OWNER_2 = '0x000000000000000000000000000000000000a202'
SPENDER_1 = '0x000000000000000000000000000000000000b101'
SPENDER_2 = '0x000000000000000000000000000000000000b202'

KECCAK_EMPTY = '0x' + keccak(b'').hex()
PANIC_STORAGE_BYTE_ARRAY = '0x4e487b71' + f'{0x22:064x}'
PANIC_ARRAY_BOUNDS = '0x4e487b71' + f'{0x32:064x}'
PANIC_MEMORY_OVERFLOW = '0x4e487b71' + f'{0x41:064x}'
MAX_UINT256 = (1 << 256) - 1

SIGNATURES = {
    'setDomain': 'setDomain(string,string)',
    'corruptNameSlot': 'corruptNameSlot(uint256)',
    'domainSeparator': 'domainSeparator()',
    'hashTypedData': 'hashTypedData(bytes32)',
    'permitBatch': 'permitBatch((uint256,uint256,address,address,uint8,bytes)[],uint256)',
    'hashItemsOnly': 'hashItemsOnly((uint256,uint256,address,address,uint8,bytes)[])',
    'hashEmptyBytes32': 'hashEmptyBytes32()',
    'packedBytes32Probe': 'packedBytes32Probe(uint256,uint256,bytes32)',
    'hashCalldataBytes32': 'hashCalldataBytes32(bytes32[])',
    'readState': 'readState(uint256,address)',
}

LEAN_ROOT_DECLS = (
    'function setDomain(string, string)',
    'function corruptNameSlot(uint256)',
    'function domainSeparator()',
    'function hashTypedData(bytes32)',
    'function permitBatch(«Item[]», uint256)',
    'function hashItemsOnly(«Item[]»)',
    'function hashEmptyBytes32()',
    'function packedBytes32Probe(uint256, uint256, bytes32)',
    'function hashCalldataBytes32(«bytes32[]»)',
    'function readState(uint256, address)',
)

PROFILES = (
    ('0834-osaka-viair', 'solc-0.8.34', '0.8.34+commit.80d5c536', 'osaka', True, 466),
    ('0834-osaka-legacy', 'solc-0.8.34', '0.8.34+commit.80d5c536', 'osaka', False, 466),
    ('0838-osaka-viair', 'solc-0.8.38', '0.8.38+commit.1835d247', 'osaka', True, 466),
    ('0838-osaka-legacy', 'solc-0.8.38', '0.8.38+commit.1835d247', 'osaka', False, 466),
)

MINIMUM_TRANSACTIONS = 48


def solc_binary(name):
    for root in (ROOT, WORKSPACE):
        candidate = root / '.lake/solidity-import' / name
        if candidate.exists():
            return candidate
    if name == 'solc-0.8.34' and SOLC.exists():
        return SOLC
    raise HarnessError(f'missing pinned solc binary {name}; run python3 scripts/setup_solc_import.py --all')


def word(n):
    return (n & MAX_UINT256).to_bytes(32, 'big')


def encode_item_tuple(a, b, owner, spender, kind, data):
    return (a, b, owner, spender, kind, data)


def encode_payload_alpha(amount, flag, mode):
    return encode(['uint256', 'bool', 'uint8'], [amount, flag, mode])


def encode_payload_beta(cap, expiry):
    return encode(['uint128', 'uint64'], [cap, expiry])


def encode_payload_gamma(limit, active, mode):
    return encode(['uint256', 'bool', 'uint8'], [limit, active, mode])


def raw_single_item_calldata(sel_hex, *, outer_offset=0x40, deadline=2_000_000_000,
                             outer_len=1, elem_offset=0x20, a=7, b=11,
                             owner=OWNER_1, spender=SPENDER_1, kind=0,
                             data_offset=0xc0, data_len=96, data_body=None):
    if data_body is None:
        data_body = encode_payload_alpha(5, True, 1)
    padded_body = data_body + bytes(-len(data_body) % 32)
    head = word(outer_offset) + word(deadline)
    arr_len = word(outer_len)
    elem_head = word(elem_offset)
    elem_fields = (
        word(a)
        + word(b)
        + word(int(owner, 16))
        + word(int(spender, 16))
        + word(kind)
        + word(data_offset)
        + word(data_len)
        + padded_body
    )
    return bytes.fromhex(sel_hex) + head + arr_len + elem_head + elem_fields


def transactions_for(count, seed, contract, identifiers):
    rng = random.Random(seed)
    calls = []
    checks = []

    def add_raw(name, raw_bytes, check=None, timestamp=None):
        if len(raw_bytes) < 4 or (len(raw_bytes) - 4) % 32 != 0:
            raise HarnessError(f'non-word-aligned calldata for {name}: {len(raw_bytes)} bytes')
        words = [int.from_bytes(raw_bytes[i:i + 32], 'big') for i in range(4, len(raw_bytes), 32)]
        idx = len(calls)
        calls.append({
            'id': str(idx),
            'function': name,
            'args': words,
            'sender': SENDER,
            'target': contract,
            'data': '0x' + raw_bytes.hex(),
            'value': '0x0',
            'timestamp': (1_000_000_100 + idx) if timestamp is None else timestamp,
            'blockNumber': 2 + idx,
        })
        if check is not None:
            checks.append((str(idx), check))

    def add(name, types, values, check=None, timestamp=None):
        sel = bytes.fromhex(identifiers[SIGNATURES[name]])
        encoded = encode(types, values) if types else b''
        add_raw(name, sel + encoded, check=check, timestamp=timestamp)

    # 1. ERC-7201 EIP-712 domain separator across 0, 15, 31, 32, 33, 64, 70-byte strings.
    domain_pairs = [
        ('', ''),
        ('ShortDomainName', '1'),
        ('A' * 31, 'V' * 31),
        ('B' * 32, 'W' * 32),
        ('C' * 33, 'X' * 33),
        ('D' * 64, 'Y' * 64),
        ('E' * 70, 'Z' * 70),
    ]
    for name_s, ver_s in domain_pairs:
        add('setDomain', ['string', 'string'], [name_s, ver_s], check=('ok',))
        add('domainSeparator', [], [], check=('ok',))
        add('hashTypedData', ['bytes32'], [keccak(text=f'msg-{len(name_s)}')], check=('ok',))

    # 2. Corrupt storage string length tags -> Panic(0x22), then restore valid domain.
    add('corruptNameSlot', ['uint256'], [64], check=('ok',))  # outOfPlace=0, len=32 -> Panic(0x22)
    add('domainSeparator', [], [], check=('revert', PANIC_STORAGE_BYTE_ARRAY))
    add('corruptNameSlot', ['uint256'], [63], check=('ok',))  # outOfPlace=1, len=31 -> Panic(0x22)
    add('domainSeparator', [], [], check=('revert', PANIC_STORAGE_BYTE_ARRAY))
    add('corruptNameSlot', ['uint256'], [0], check=('ok',))   # reset raw slot before normal string write
    add('setDomain', ['string', 'string'], ['LongProtocolDomainNameOverThirtyTwoBytes!', '2.0.0'], check=('ok',))
    add('domainSeparator', [], [], check=('ok',))

    # 3. 0-length bytes32[] encodePacked -> keccak256(""), OOB Panic(0x32), huge n Panic(0x41), calldata bytes32[].
    add('hashEmptyBytes32', [], [], check=('exact_b32', KECCAK_EMPTY))
    add('hashItemsOnly', ['(uint256,uint256,address,address,uint8,bytes)[]'], [[]], check=('exact_b32', KECCAK_EMPTY))
    add('packedBytes32Probe', ['uint256', 'uint256', 'bytes32'], [2, 1, word(0x42)], check=('ok',))
    add('packedBytes32Probe', ['uint256', 'uint256', 'bytes32'], [2, 2, word(0x42)], check=('revert', PANIC_ARRAY_BOUNDS))
    add('packedBytes32Probe', ['uint256', 'uint256', 'bytes32'], [0, 0, word(0x42)], check=('revert', PANIC_ARRAY_BOUNDS))
    add('packedBytes32Probe', ['uint256', 'uint256', 'bytes32'], [1 << 64, 0, word(0x42)], check=('revert', PANIC_MEMORY_OVERFLOW))
    add('hashCalldataBytes32', ['bytes32[]'], [[]], check=('exact_b32', KECCAK_EMPTY))
    add('hashCalldataBytes32', ['bytes32[]'], [[word(1), word(2)]], check=('ok',))

    # 4. Valid permitBatch with 1 item and 3 items across all 4 Kind variants.
    item_alpha = encode_item_tuple(7, 1, OWNER_1, SPENDER_1, 0, encode_payload_alpha(25, True, 2))
    item_beta = encode_item_tuple(7, 2, OWNER_1, SPENDER_2, 1, encode_payload_beta(40, 999))
    item_gamma = encode_item_tuple(7, 3, OWNER_1, SPENDER_1, 2, encode_payload_gamma(12, True, 1))
    item_delta = encode_item_tuple(7, 4, OWNER_1, SPENDER_2, 3, b'\xde\xad\xbe\xef\x01')

    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[item_alpha], 2_000_000_000], check=('ok',))
    add('readState', ['uint256', 'address'], [7, OWNER_1], check=('ok',))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[item_beta, item_gamma, item_delta], 2_000_000_000], check=('ok',))
    add('readState', ['uint256', 'address'], [7, OWNER_1], check=('ok',))

    # 5. Business-logic reverts (empty batch, expired deadline, mismatched group/owner).
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[], 2_000_000_000], check=('revert_any',))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[item_alpha], 999], check=('revert_any',))
    item_bad_group = encode_item_tuple(8, 2, OWNER_1, SPENDER_1, 0, encode_payload_alpha(1, False, 0))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[item_alpha, item_bad_group], 2_000_000_000], check=('revert_any',))
    item_bad_owner = encode_item_tuple(7, 2, OWNER_2, SPENDER_1, 0, encode_payload_alpha(1, False, 0))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[item_alpha, item_bad_owner], 2_000_000_000], check=('revert_any',))

    # 6. Malformed calldata & enum-out-of-range checks (empty revert).
    permit_sel = identifiers[SIGNATURES['permitBatch']]
    # 6a. Malformed outer Item[] offset (out of bounds)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, outer_offset=0x800), check=('revert_empty',))
    # 6b. Malformed outer Item[] length (too large for calldatasize)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, outer_len=100), check=('revert_empty',))
    # 6c. Malformed element offset (wrapped backwards 2^256 - 64)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, elem_offset=(1 << 256) - 64), check=('revert_empty',))
    # 6d. Malformed inner item.data offset (wrapped backwards 2^256 - 64)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, data_offset=(1 << 256) - 64), check=('revert_empty',))
    # 6e. Malformed inner item.data length (exceeds calldatasize)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, data_len=0x1000), check=('revert_empty',))
    # 6f. Out-of-range enum in Item.kind (kind = 4)
    add_raw('permitBatch', raw_single_item_calldata(permit_sel, kind=4), check=('revert_empty',))
    # 6g. Out-of-range enum inside abi.decode(item.data, ...) for ALPHA (Mode = 3)
    bad_alpha = encode_item_tuple(7, 1, OWNER_1, SPENDER_1, 0, encode_payload_alpha(1, True, 3))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[bad_alpha], 2_000_000_000], check=('revert_empty',))
    # 6h. Out-of-range enum inside abi.decode(item.data, (PayloadSpec)) for GAMMA (Mode = 3)
    bad_gamma = encode_item_tuple(7, 1, OWNER_1, SPENDER_1, 2, encode_payload_gamma(1, False, 3))
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[bad_gamma], 2_000_000_000], check=('revert_empty',))
    # 6i. Short/malformed payload for abi.decode(item.data, ...) (only 16 bytes for ALPHA)
    short_alpha = encode_item_tuple(7, 1, OWNER_1, SPENDER_1, 0, b'\x01' * 16)
    add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
        [[short_alpha], 2_000_000_000], check=('revert_empty',))

    # 7. Randomized tail up to `count`.
    pool_items = [item_alpha, item_beta, item_gamma, item_delta]
    while len(calls) < count:
        choice = rng.randrange(5)
        if choice == 0:
            k = rng.choice([0, 1, 2, 3])
            picked = [rng.choice(pool_items) for _ in range(k)]
            add('hashItemsOnly', ['(uint256,uint256,address,address,uint8,bytes)[]'], [picked])
        elif choice == 1:
            k = rng.choice([1, 2, 3])
            picked = [rng.choice(pool_items) for _ in range(k)]
            add('permitBatch', ['(uint256,uint256,address,address,uint8,bytes)[]', 'uint256'],
                [picked, 2_000_000_000])
        elif choice == 2:
            n_len = rng.choice([0, 1, 31, 32, 33, 64, 70])
            add('setDomain', ['string', 'string'], ['N' * n_len, 'V' * (n_len % 35)])
        elif choice == 3:
            add('domainSeparator', [], [])
        else:
            add('readState', ['uint256', 'address'], [7, OWNER_1])

    return calls, checks


def verify_non_vacuous(source_by_id, checks):
    for ident, spec in checks:
        row = source_by_id[ident]
        kind = spec[0]
        if kind == 'ok':
            if row['status'] != 'ok':
                raise HarnessError(f'tx {ident}: expected ok, got {row}')
        elif kind == 'exact_b32':
            if row['status'] != 'ok' or row['data'] != spec[1]:
                raise HarnessError(f'tx {ident}: expected {spec[1]}, got {row}')
        elif kind == 'revert':
            if row['status'] != 'revert' or row['data'] != spec[1]:
                raise HarnessError(f'tx {ident}: expected revert {spec[1]}, got {row}')
        elif kind == 'revert_empty':
            if row['status'] != 'revert' or row['data'] != '0x':
                raise HarnessError(f'tx {ident}: expected empty revert, got {row}')
        elif kind == 'revert_any':
            if row['status'] != 'revert':
                raise HarnessError(f'tx {ident}: expected revert, got {row}')


def render_driver(directory, solc_commit, evm_version, via_ir, runs):
    via_lit = 'true' if via_ir else 'false'
    evm_ctor = '.cancun' if evm_version == 'cancun' else '.osaka'
    fn_lines = '\n'.join(f'  {decl}' for decl in LEAN_ROOT_DECLS)
    driver = directory / 'Driver.lean'
    driver.write_text(f'''import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace BatchPermitApprovalSequenceModel
open Compiler.CompilationModel
solidity_import imported from "{directory}" entry "Sequence.sol"
  using {{ solc := "{solc_commit}", evmVersion := "{evm_version}", viaIR := {via_lit}, optimizerRuns := some {runs}, bytecodeHash := "none" }}
  contract {CONTRACT}
{fn_lines}
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end BatchPermitApprovalSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        BatchPermitApprovalSequenceModel.model selectors {evm_ctor})
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        BatchPermitApprovalSequenceModel.model BatchPermitApprovalSequenceModel.oracle args
''')
    return driver


def run_profile(directory, source, profile, transactions, seed, shrink_attempts,
                source_override=None):
    label, solc_name, solc_commit, evm_version, via_ir, runs = profile
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    solc_bin = solc_binary(solc_name)
    (directory / 'Sequence.sol').write_text(source)
    driver = render_driver(directory, solc_commit, evm_version, via_ir, runs)

    settings = {
        'evmVersion': evm_version,
        'viaIR': via_ir,
        'optimizer': {'enabled': True, 'runs': runs},
        'metadata': {'bytecodeHash': 'none'},
        'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
    }
    evm_source_text = source if source_override is None else source_override
    compiled = solc_compile(
        {'language': 'Solidity', 'sources': {'Sequence.sol': {'content': evm_source_text}},
         'settings': settings},
        directory, directory / 'solc', solc=solc_bin,
    )['contracts']['Sequence.sol'][CONTRACT]
    identifiers = compiled['evm']['methodIdentifiers']
    write_json(directory / 'selectors.json',
               [int(identifiers[sig], 16) for sig in SIGNATURES.values()])
    command(['lake', 'env', 'lean', '--run', driver, 'compile', directory / 'selectors.json',
             directory / 'model.yul'], cwd=WORKSPACE, timeout=900, log=directory / 'compile.log')
    generated = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (directory / 'model.yul').read_text()}},
        'settings': {'evmVersion': evm_version, 'optimizer': {'enabled': True, 'runs': runs},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, directory, directory / 'compiled-solc', solc=solc_bin)['contracts']['Model.yul']
    if len(generated) != 1:
        raise HarnessError('expected exactly one compiled model object')
    source_code = '0x' + compiled['evm']['bytecode']['object']
    compiled_code = '0x' + next(iter(generated.values()))['evm']['bytecode']['object']
    calls, checks = transactions_for(transactions, seed, DEPLOYED_CONTRACT, identifiers)
    write_json(directory / 'transactions.json', calls)
    adapters = {
        'source': EVM(directory / 'A', [source_code], []),
        'model': Denote(directory / 'B', driver, DEPLOYED_CONTRACT, []),
        'compiled': EVM(directory / 'C', [compiled_code], []),
    }
    result = replay_three_routes(calls, adapters)
    report = {
        'profile': label,
        'transactions': calls,
        'observations': result['observations'],
        'divergences': result['divergences'],
        'seed': seed,
        'sourceSha256': hashlib.sha256(source.encode()).hexdigest(),
        'driverSha256': hashlib.sha256(driver.read_bytes()).hexdigest(),
    }
    if result['divergences']:
        reduced = shrink_sequence(
            calls,
            lambda txs: replay_three_routes(txs, adapters)['divergences'],
            max_attempts=shrink_attempts,
        )
        write_json(directory / 'reduced.json', reduced)
        write_json(directory / 'campaign.json', report)
        return 1, report
    verify_non_vacuous({r['id']: r for r in result['observations']['source']}, checks)
    write_json(directory / 'campaign.json', report)
    return 0, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transactions', type=int, default=64)
    parser.add_argument('--seed', type=int, default=2449)
    parser.add_argument('--shrink-attempts', type=int, default=120)
    parser.add_argument('--profile', choices=[p[0] for p in PROFILES], action='append',
                        help='specific profile(s) to run (default: all 4 pinned profiles)')
    parser.add_argument('--source-fixture', type=Path, default=FIXTURE)
    parser.add_argument('--negative-control', action='store_true',
                        help='mutate abi.encodePacked(hashes) on source route and require divergence')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    lake_tmp = WORKSPACE / '.lake'
    lake_tmp.mkdir(parents=True, exist_ok=True)
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='batch-permit-approval-', dir=lake_tmp)).resolve())
    output.mkdir(parents=True, exist_ok=True)
    source = args.source_fixture.read_text()

    if args.negative_control:
        mutated = source.replace('keccak256(abi.encodePacked(hashes))', 'keccak256(abi.encode(hashes))')
        if mutated == source:
            raise HarnessError('negative control anchor missing')
        code, report = run_profile(output / 'negative-control', source, PROFILES[0],
                                   max(MINIMUM_TRANSACTIONS, args.transactions), args.seed, 30,
                                   source_override=mutated)
        if not code:
            raise SystemExit(f'negative control (encode instead of encodePacked) went undetected: {output}')
        if (output / 'negative-control/reduced.json').exists():
            (output / 'reduced.json').write_text((output / 'negative-control/reduced.json').read_text())
        write_json(output / 'campaign.json', report)
        print(f'batch permit approval negative control diverges as expected: {output}')
        return 0

    selected = [p for p in PROFILES if not args.profile or p[0] in args.profile]
    summaries = []
    last_report = None
    for profile in selected:
        sub = output / profile[0]
        code, report = run_profile(sub, source, profile, max(MINIMUM_TRANSACTIONS, args.transactions),
                                   args.seed, args.shrink_attempts)
        last_report = report
        if code:
            if (sub / 'reduced.json').exists():
                (output / 'reduced.json').write_text((sub / 'reduced.json').read_text())
            write_json(output / 'campaign.json', report)
            raise SystemExit(f'batch permit approval divergence on {profile[0]}: {sub}')
        summaries.append({'profile': profile[0], 'transactions': len(report['transactions'])})
        print(f'pass batch-permit-approval {profile[0]} ({len(report["transactions"])} txs)',
              flush=True)
    if last_report is not None:
        write_json(output / 'campaign.json', last_report)
    write_json(output / 'summary.json', {
        'passed': True,
        'profiles': summaries,
        'seed': args.seed,
    })
    print(f'batch permit approval A/B/C agree across {len(summaries)} profiles: {output}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
