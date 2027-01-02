"""Repository/CI entry point for the stateful differential instrument."""
from concurrent.futures import ThreadPoolExecutor
import importlib
from pathlib import Path
import sys

from .engine import HarnessError, command, write_json


# check_storage fixtures run with default arguments, one `storage-<fixture>` check each.
# One entry per line (in run order), so PRs adding different fixtures do not touch the same line.
STORAGE_FIXTURES = (
    'void',
    'bytes',
    'mapping',
    'short-circuit',
    'imported-event',
    'narrow-event',
    'if-else',
    'numeric-literals',
    'constant-arrays',
    'modulo',
    'signed-modulo',
    'signed-compound-assignment',
    'signed-struct-compound',
    'byte-constant-conversions',
    'narrow-for-counters',
    'predeclared-for-counters',
    'storage-array-length-bound',
    'helper-loop-break',
    'helper-loop-return',
    'fixed-bytes-conversions',
    'fixed-bytes-widths',
    'msg-sig',
    'yul-empty-revert',
    'yul-switch',
    'yul-revert-memory',
    'yul-mcopy',
    'yul-buffer-mcopy',
    'yul-for-loop',
    'yul-continue',
    'yul-leave',
    'signed-struct-member-read',
    'signed-mapping-values',
    'packed-signed-int',
    'fixed-memory-arrays',
    'inline-array-literals',
    'helper-name-independence',
    'call-arg-side-effects',
    'struct-param-slot',
    'dynamic-memory-arrays',
    'unchecked-blocks',
    'tuple-destructuring',
    'event-nested-mapping-read',
    'storage-string-members',
    'nested-memory-struct-return',
    'struct-memory-array-helpers',
    'signed-narrow-values',
    'signed-custom-errors',
    'yul-narrow-bool-address',
    'struct-static-array-gaps',
    'struct-nested-mappings',
    'for-loop-stride',
)


# `NamespacedMappingArraySequence.change(x)`: x = c + 10 * k + 30 * v. Every case for every key
# with v = 1 and v = 4 (pushes before the reads, pops and deletes), then the out-of-range ones.
NAMESPACED_MAPPING_ARRAY_PREFIX = ([c + 10 * k + 30 * v for v in (1, 4) for c in range(10) for k in range(3)] +
                                   [4 + 30 * 3, 5 + 10 * 2 + 30 * 7, 8 + 30 * 70000, 2 ** 256 - 1])

# `NamespacedMappingKeysSequence.change(x)`: x = c + 10 * a + 30 * b + 90 * d + 270 * v runs case c
# with keys (a, b, d) and value v. Every case at three key triples that are permutations of each
# other, then case 7 from key 1, a pop of an empty array, and words that fill the narrow
# keys, the second of them overflowing case 2's sum.
NAMESPACED_MAPPING_KEYS_PREFIX = (
    [c + 10 * a + 30 * b + 90 * d + 270 * v
     for v in (0, 1, 4) for a, b, d in ((0, 1, 2), (2, 1, 0), (1, 0, 2)) for c in range(10)] +
    [7 + 270, 6 + 20 + 60 + 180, 2 ** 256 - 4, 2 ** 256 - 4, 2 ** 256 - 3, 2 ** 256 - 5, 2 ** 256 - 7, 2 ** 256 - 1])
# `NamespacedMappingBytesSequence.change(x)`: x = c + 10 * k + 30 * v runs case c with key k and a
# value of the length class v % 8 (0, 1, 31, 32, 33, 64, 65, 100). Key 0 goes through every change
# between the short and long forms, both ways; the header words are then made invalid
# (`Panic(0x22)` in every access) and repaired.
NAMESPACED_MAPPING_BYTES_PREFIX = (
    [c + 30 * v for v in (7, 5, 4, 6, 2, 7, 3, 1, 6, 0, 9) for c in (0, 1)] +
    [c + 10 * k + 30 * v for v in (15, 10, 12) for k in range(3) for c in (0, 1, 3, 5, 6, 7, 8, 9)] +
    [2, 32, 12 + 30 * 5, 22] +
    [x for corrupt in (0, 1, 3) for x in
     [4 + 30 * corrupt] + [c + 30 * v for c, v in ((6, 0), (0, 7), (5, 0), (5, 1), (2, 0), (7, 0), (8, 0))] +
     [4 + 30 * 2, 0 + 30 * 7]] +
    [2 ** 256 - 1])

# `NamespacedStructArrayMemberSequence.change(x)`: x = c + 8 * k + 24 * v runs case c with index k and
# value v. Lengths first, then every case for every index with values of every length class, then
# shorter arrays (`Panic(0x32)`) and the largest argument.
NAMESPACED_STRUCT_ARRAY_MEMBER_PREFIX = (
    [0 + 8 * k + 24 * v for k, v in ((0, 2), (1, 2), (2, 3))] +
    [c + 8 * k + 24 * v for v in (1, 6) for c in (1, 2, 3, 4, 7, 6) for k in range(3)] +
    [3 + 8 * k + 24 * (7 + k) for k in range(3)] + [4 + 8 * k + 24 * (k + 1) for k in range(3)] +
    [5, 5 + 8, 6, 3 + 24 * 3, 0 + 24 * 1, 3 + 8 + 24 * 5, 3 + 24 * 5, 4 + 16 + 24, 4, 7 + 24 * 2, 5 + 16,
     2 ** 256 - 1])

def campaign_minimum(module):
    """`MINIMUM_TRANSACTIONS` of a campaign module, the fewest transactions it accepts. The module
    is imported only here (it needs the differential virtualenv), so a registration can never pass
    fewer transactions than the campaign covers."""
    return importlib.import_module(f'solidity_differential.{module}').MINIMUM_TRANSACTIONS


def capped(module, transactions, cap, floor=0):
    """`transactions` limited to `cap`, but never below `floor` nor the module's own minimum."""
    return max(floor, campaign_minimum(module), min(transactions, cap))


# The variants of a `two_route_campaign` module: its default pipeline (solc 0.8.35, via-IR),
# solc 0.8.35 legacy, solc 0.8.34 via-IR and legacy, then the negative control.
PIPELINE_VARIANTS = (('', []), ('-legacy', ['--legacy']), ('-solc0834', ['--solc', '0.8.34']),
                     ('-legacy-solc0834', ['--legacy', '--solc', '0.8.34']),
                     ('-negative', ['--negative-control']))


def pipeline_checks(output, name, module, transactions, seed, cap, floor=0):
    """The five checks registered for one `two_route_campaign` module (`name` plus each of
    `PIPELINE_VARIANTS`), all at the same capped transaction count."""
    count = str(capped(module, transactions, cap, floor))
    return [(f'{name}{suffix}', ['-m', f'solidity_differential.{module}', *flags,
                                 '--transactions', count, '--seed', str(seed),
                                 '--output', str(output / f'{name}{suffix}')])
            for suffix, flags in PIPELINE_VARIANTS]


def stateful_campaign(output, transactions, seed, jobs=1, shard_index=0, shard_count=1):
    if transactions < 3:
        raise HarnessError('stateful campaign requires at least three transactions')
    if shard_count < 1 or not 0 <= shard_index < shard_count:
        raise HarnessError(
            'invalid shard: require 0 <= shard_index < shard_count and shard_count >= 1 '
            f'(got shard_index={shard_index}, shard_count={shard_count})')
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    # Finish all compilation before taking executable snapshots in adapters.
    command(['lake', 'build', 'SolidityImportSmoke', 'Compiler.Codegen',
             'Compiler.Yul.PrettyPrint', 'Compiler.SolidityImport.SequenceRunner',
             'Compiler.SolidityImport.StaticOracleMocks',
             'Compiler.SolidityImport.CallResponderMocks',
             'Compiler.SolidityImport.ReentrantCallResponderMocks',
             'Compiler.SolidityImport.ModelResponders',
             'verity-importer-check'], timeout=1800, log=output / 'build.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/Transactions.lean'],
            log=output / 'transaction-smoke.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/EventRejections.lean'],
            log=output / 'event-rejections.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/ErrorPayloads.lean'],
            log=output / 'error-payloads.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/TerminalErrorGuard.lean'],
            log=output / 'terminal-error-guard.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/StorageTraceChecks.lean'],
            log=output / 'storage-trace-checks.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/ExplicitAbiChecks.lean'],
            log=output / 'explicit-abi-checks.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/SelectorIdentityChecks.lean'],
            log=output / 'selector-identity-checks.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/DispatchedSpillChecks.lean'],
            log=output / 'dispatched-spill-checks.log')
    command(['lake', 'env', 'lean', '--run',
             'Contracts/SolidityImportSmoke/YulFeeContextChecks.lean'],
            log=output / 'yul-fee-context-checks.log')
    checks = [
        ('protocol', ['-m', 'unittest', 'discover', '-s', 'scripts', '-p', 'test_solidity_stateful*.py']),
        ('anvil', ['-m', 'solidity_differential.check_anvil']),
        ('mocks', ['-m', 'solidity_differential.check_mocks']),
        ('emit-rejections', ['-m', 'solidity_differential.check_emit_rejections']),
        ('rejections', ['-m', 'solidity_differential.check_denote_rejections']),
        ('mutations', ['-m', 'solidity_differential.check_stateful_mutations']),
        ('event-mutations', ['-m', 'solidity_differential.check_event_mutations']),
    ]
    checks.append(('pinned-sequence', ['-m', 'solidity_differential.check_pinned_sequence_fixture',
        '--transactions', str(max(64, transactions)), '--seed', str(seed),
        '--output', str(output / 'pinned-sequence')]))
    checks.append(('pinned-sequence-corpus', ['-m', 'solidity_differential.check_pinned_sequence_corpus',
        '--transactions', str(max(128, transactions)), '--seed', str(seed), '--fetch',
        '--output', str(output / 'pinned-sequence-corpus')]))
    checks.append(('create2-parent-opcode', ['-m', 'solidity_differential.check_deployment_world',
        '--parent-opcode', '--output', str(output / 'create2-parent-opcode')]))
    checks.append(('hashing-programs', ['-m', 'solidity_differential.check_hashing_programs',
        '--output', str(output / 'hashing-programs')]))
    checks.append(('hashing-rejections', ['-m', 'solidity_differential.check_hashing_rejections',
        '--output', str(output / 'hashing-rejections')]))
    checks.append(('reference-arguments', ['-m', 'solidity_differential.check_reference_arguments',
        '--output', str(output / 'reference-arguments')]))
    checks.append(('reference-rejections', ['-m', 'solidity_differential.check_reference_argument_rejections',
        '--output', str(output / 'reference-rejections')]))
    for variant in ('baseline', 'scoped', 'early-return'):
        checks.append((variant, ['-m', 'solidity_differential.check_stateful',
            '--transactions', str(transactions), '--seed', str(seed), '--variant', variant,
            '--output', str(output / variant)]))
    for variant in ('baseline', 'scoped', 'early-return'):
        checks.append(('events-' + variant, ['-m', 'solidity_differential.check_stateful',
            '--transactions', str(transactions), '--seed', str(seed), '--variant', variant,
            '--source-fixture', 'scripts/solidity_differential/fixtures/EventSequence.sol',
            '--model-driver', 'Contracts/SolidityImportSmoke/EventSequenceModel.lean',
            '--output', str(output / ('events-' + variant))]))
    checks.append(('environment', ['-m', 'solidity_differential.check_environment',
        '--transactions', str(transactions), '--seed', str(seed),
        '--output', str(output / 'environment')]))
    checks.append(('storage', ['-m', 'solidity_differential.check_storage',
        '--transactions', str(transactions), '--seed', str(seed),
        '--output', str(output / 'storage')]))
    checks.append(('storage-yul-numeric', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'yul-numeric', '--transactions', str(max(64, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-yul-numeric')]))
    checks.append(('storage-bytes-named-return-slice-struct', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'bytes-named-return-slice-struct', '--transactions', str(max(96, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-bytes-named-return-slice-struct')]))
    checks.append(('storage-bytes-named-return-stateless', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'bytes-named-return-stateless', '--transactions', str(max(96, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-bytes-named-return-stateless')]))
    checks.append(('storage-named-string-return', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'named-string-return', '--transactions', str(max(64, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-named-string-return')]))
    for fixture in ('struct-string-member-param', 'struct-array-param', 'bytes-array-param'):
        # Root ABI parameters: the full deterministic call list (well-formed
        # and malformed ABI inputs) runs before the random calls.
        checks.append(('storage-' + fixture, ['-m', 'solidity_differential.check_storage',
            '--fixture', fixture, '--transactions', str(max(200, transactions)),
            '--seed', str(seed), '--output', str(output / ('storage-' + fixture))]))
    # Signed-tail calldata `bytes` at every offset boundary: the deterministic
    # call list is longer than the shared root-parameter budget.
    checks.append(('storage-calldata-bytes-wrapped-offset', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'calldata-bytes-wrapped-offset', '--transactions', str(max(600, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-calldata-bytes-wrapped-offset')]))
    # Root arrays of dynamic structs (#2841): the deterministic call list
    # (well-formed and malformed ABI inputs) is longer than the shared budget.
    checks.append(('storage-struct-bytes-array-param', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'struct-bytes-array-param', '--transactions', str(max(400, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-struct-bytes-array-param')]))
    # Root struct and S[] parameters with UDVT, signed, bytesN, enum, and bytes/string fields (#2841).
    checks.append(('storage-struct-param-fields', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'struct-param-fields', '--transactions', str(max(200, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-struct-param-fields')]))
    # Byte-buffer shapes admitted on purpose (root `bytes.concat` returns, tuple
    # assignment into a `new bytes(n)` local, `abi.encodeCall` with a static struct
    # beside `bytes` / `string`) on solc 0.8.34 / 0.8.38, via-IR and legacy.
    checks.append(('storage-bytes-concat-rebind-encode-call', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'bytes-concat-rebind-encode-call', '--transactions', str(max(96, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-bytes-concat-rebind-encode-call')]))
    # `S[] memory` of structs with signed members (#3112) on solc 0.8.34 / 0.8.38,
    # via-IR and legacy.
    checks.append(('storage-memory-struct-array-signed', ['-m', 'solidity_differential.check_storage',
        '--fixture', 'memory-struct-array-signed', '--transactions', str(max(96, transactions)),
        '--seed', str(seed), '--output', str(output / 'storage-memory-struct-array-signed')]))
    for fixture in ('dynamic-array-root-returns', 'dynamic-array-root-returns-stateless'):
        checks.append(('storage-' + fixture, ['-m', 'solidity_differential.check_storage',
            '--fixture', fixture, '--transactions', str(max(64, transactions)),
            '--seed', str(seed), '--output', str(output / ('storage-' + fixture))]))
    for fixture in STORAGE_FIXTURES:
        checks.append(('storage-' + fixture, ['-m', 'solidity_differential.check_storage',
            '--fixture', fixture, '--transactions', str(transactions), '--seed', str(seed),
            '--output', str(output / ('storage-' + fixture))]))
    checks.append(('nested-storage-struct', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/NestedStorageStructSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/NestedStorageStructSequenceModel.lean',
        '--transactions', str(max(16, transactions)), '--seed', str(seed),
        '--output', str(output / 'nested-storage-struct')]))
    checks.append(('mapping-dirty', ['-m', 'solidity_differential.check_stateful',
        '--dirty-mappings', '--transactions', str(max(5, transactions)), '--seed', str(seed),
        '--source-fixture', 'Contracts/SolidityImportSmoke/MappingDirtySequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/MappingDirtySequenceModel.lean',
        '--output', str(output / 'mapping-dirty')]))
    checks.append(('abi', ['-m', 'solidity_differential.check_abi_programs',
        '--output', str(output / 'abi')]))
    checks.append(('abi-rejections', ['-m', 'solidity_differential.check_abi_rejections']))
    checks.append(('struct-abi', ['-m', 'solidity_differential.check_struct_abi_programs',
        '--output', str(output / 'struct-abi')]))
    checks.append(('struct-abi-rejections', ['-m', 'solidity_differential.check_struct_abi_rejections']))

    for bits in (8, 16, 248):
        checks.append(('narrow-event-' + str(bits), ['-m', 'solidity_differential.check_storage',
            '--fixture', 'narrow-event', '--narrow-bits', str(bits),
            '--transactions', str(transactions), '--seed', str(seed),
            '--output', str(output / ('narrow-event-' + str(bits)))]))


    checks.append(('scalar-array-abi', ['-m', 'solidity_differential.check_scalar_array_abi_programs',
        '--output', str(output / 'scalar-array-abi')]))
    checks.append(('scalar-array-abi-rejections', ['-m', 'solidity_differential.check_scalar_array_abi_rejections',
        '--output', str(output / 'scalar-array-abi-rejections')]))
    checks.append(('nested-dynamic-struct-abi', ['-m', 'solidity_differential.check_nested_dynamic_struct_abi_programs',
        '--output', str(output / 'nested-dynamic-struct-abi')]))
    checks.append(('nested-dynamic-struct-abi-rejections', ['-m', 'solidity_differential.check_nested_dynamic_struct_abi_rejections',
        '--output', str(output / 'nested-dynamic-struct-abi-rejections')]))
    checks.append(('block-rejections', ['-m', 'solidity_differential.check_block_rejections',
        '--output', str(output / 'block-rejections')]))
    checks.append(('abi-event-composition', ['-m', 'solidity_differential.check_abi_event_composition',
        '--output', str(output / 'abi-event-composition')]))
    checks.append(('multiple-dynamic-abi', ['-m', 'solidity_differential.check_multiple_dynamic_abi_programs',
        '--output', str(output / 'multiple-dynamic-abi')]))
    checks.append(('errors', ['-m', 'solidity_differential.check_stateful',
        '--transactions', str(transactions), '--seed', str(seed),
        '--source-fixture', 'scripts/solidity_differential/fixtures/ErrorSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/ErrorSequenceModel.lean',
        '--output', str(output / 'errors')]))
    checks.append(('checked-oracle-mock', ['-m', 'solidity_differential.check_checked_static_oracle_mock']))
    checks.append(('interface-static-call', ['-m', 'solidity_differential.check_interface_static_call',
        '--transactions', str(max(campaign_minimum('check_interface_static_call'), transactions)), '--seed', str(seed),
        '--output', str(output / 'interface-static-call')]))
    checks.append(('interface-static-call-rejections', ['-m',
        'solidity_differential.check_interface_static_call_rejections',
        '--output', str(output / 'interface-static-call-rejections')]))
    checks.append(('interface-word-static-call', ['-m', 'solidity_differential.check_interface_word_static_call',
        '--transactions', str(max(176, transactions)), '--seed', str(seed),
        '--output', str(output / 'interface-word-static-call')]))
    checks.append(('interface-word-static-call-rejections', ['-m',
        'solidity_differential.check_interface_word_static_call_rejections',
        '--output', str(output / 'interface-word-static-call-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy'])):
        checks.append((f'contract-constant{suffix}', ['-m', 'solidity_differential.check_contract_constant',
            *flags, '--transactions', str(max(48, min(transactions, 96))), '--seed', str(seed),
            '--output', str(output / f'contract-constant{suffix}')]))
    checks.append(('low-level-staticcall', [
        '-m', 'solidity_differential.check_low_level_staticcall',
        '--transactions', str(max(168, transactions)), '--seed', str(seed),
        '--output', str(output / 'low-level-staticcall')]))
    checks.append(('low-level-staticcall-rejections', ['-m',
        'solidity_differential.check_low_level_staticcall_rejections',
        '--output', str(output / 'low-level-staticcall-rejections')]))
    checks.append(('create2-struct-emit', ['-m', 'solidity_differential.check_create2_struct_emit',
        '--transactions', str(max(32, min(transactions, 48))), '--seed', str(seed),
        '--output', str(output / 'create2-struct-emit')]))
    checks.append(('create2-struct-emit-rejections', ['-m',
        'solidity_differential.check_create2_struct_emit_rejections',
        '--output', str(output / 'create2-struct-emit-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'proxy-factory{suffix}', ['-m',
            'solidity_differential.check_proxy_factory', *flags,
            '--transactions', str(capped('check_proxy_factory', transactions, 36)),
            '--seed', str(seed), '--output', str(output / f'proxy-factory{suffix}')]))
    checks.append(('proxy-factory-rejections', ['-m',
        'solidity_differential.check_proxy_factory_rejections',
        '--output', str(output / 'proxy-factory-rejections')]))
    checks.append(('external-code-low-level-call', ['-m',
        'solidity_differential.check_external_code_and_low_level_call',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'external-code-low-level-call')]))
    checks.append(('external-code-low-level-call-rejections', ['-m',
        'solidity_differential.check_external_code_and_low_level_call_rejections',
        '--output', str(output / 'external-code-low-level-call-rejections')]))
    checks.append(('value-free-low-level-call', ['-m',
        'solidity_differential.check_yul_memory_call', '--variant', 'value-free',
        '--transactions', str(max(96, min(transactions, 128))), '--seed', str(seed),
        '--output', str(output / 'value-free-low-level-call')]))
    checks.append(('low-level-call-assignment', ['-m',
        'solidity_differential.check_yul_memory_call', '--variant', 'assignment',
        '--transactions', str(max(128, min(transactions, 160))), '--seed', str(seed),
        '--output', str(output / 'low-level-call-assignment')]))
    checks.append(('root-mutable-slice', ['-m',
        'solidity_differential.check_root_mutable_slice',
        '--output', str(output / 'root-mutable-slice')]))
    checks.append(('early-return-helper', ['-m',
        'solidity_differential.check_early_return_helper',
        '--output', str(output / 'early-return-helper')]))
    checks.append(('early-return-helper-rejections', ['-m',
        'solidity_differential.check_early_return_helper_rejections',
        '--output', str(output / 'early-return-helper-rejections')]))
    checks.append(('terminal-forward', ['-m', 'solidity_differential.check_terminal_forward',
        '--output', str(output / 'terminal-forward')]))
    checks.append(('terminal-forward-rejections', ['-m',
        'solidity_differential.check_terminal_forward_rejections',
        '--output', str(output / 'terminal-forward-rejections')]))
    checks.append(('terminal-input-window-rejections', ['-m',
        'solidity_differential.check_terminal_input_window_rejections',
        '--output', str(output / 'terminal-input-window-rejections')]))
    checks.append(('byte-exact-return', ['-m', 'solidity_differential.check_byte_exact_return',
        '--output', str(output / 'byte-exact-return')]))
    checks.append(('byte-exact-return-rejections', ['-m',
        'solidity_differential.check_byte_exact_return_rejections',
        '--output', str(output / 'byte-exact-return-rejections')]))
    checks.append(('yul-byte-buffer-load', ['-m',
        'solidity_differential.check_yul_byte_buffer_load',
        '--output', str(output / 'yul-byte-buffer-load')]))
    checks.append(('yul-constant-binding', ['-m',
        'solidity_differential.check_yul_constant_binding',
        '--output', str(output / 'yul-constant-binding')]))
    checks.append(('yul-buffer-cursor-sum', ['-m',
        'solidity_differential.check_yul_buffer_cursor_sum',
        '--output', str(output / 'yul-buffer-cursor-sum')]))
    checks.append(('yul-byte-store', ['-m', 'solidity_differential.check_yul_byte_store',
        '--output', str(output / 'yul-byte-store')]))
    checks.append(('yul-byte-pointer-reassign', ['-m',
        'solidity_differential.check_yul_byte_pointer_reassign',
        '--output', str(output / 'yul-byte-pointer-reassign')]))
    checks.append(('yul-bytes-cursor-load-keccak', ['-m',
        'solidity_differential.check_yul_bytes_cursor_load_keccak',
        '--output', str(output / 'yul-bytes-cursor-load-keccak')]))
    checks.append(('cross-base-overload', ['-m',
        'solidity_differential.check_cross_base_overload',
        '--output', str(output / 'cross-base-overload')]))
    checks.append(('overload-dispatch', ['-m',
        'solidity_differential.check_overload_dispatch',
        '--output', str(output / 'overload-dispatch')]))
    checks.append(('fallback-root-rejections', ['-m',
        'solidity_differential.check_fallback_root_rejections',
        '--output', str(output / 'fallback-root-rejections')]))
    checks.append(('fallback-root', ['-m', 'solidity_differential.check_fallback_root',
        '--output', str(output / 'fallback-root')]))
    checks.append(('nonpayable-fallback', ['-m', 'solidity_differential.check_nonpayable_fallback',
        '--output', str(output / 'nonpayable-fallback')]))
    # The CLI is built above: a build here would change the snapshot of the checks beside it.
    checks.append(('import-check-cli', ['-m', 'solidity_differential.check_import_check_cli',
        '--no-build', '--output', str(output / 'import-check-cli')]))
    checks.append(('transient-structured-assembly', ['-m',
        'solidity_differential.check_transient_structured_assembly',
        '--transactions', str(max(96, min(transactions, 128))), '--seed', str(seed),
        '--output', str(output / 'transient-structured-assembly')]))
    checks.append(('extcodecopy-struct-decode', ['-m', 'solidity_differential.check_extcodecopy_struct_decode',
        '--transactions', str(max(96, min(transactions, 128))), '--seed', str(seed),
        '--output', str(output / 'extcodecopy-struct-decode')]))
    checks.append(('extcodecopy-struct-decode-rejections', ['-m',
        'solidity_differential.check_extcodecopy_struct_decode_rejections',
        '--output', str(output / 'extcodecopy-struct-decode-rejections')]))
    checks.append(('extcodehash', ['-m', 'solidity_differential.check_extcodehash',
        '--transactions', str(max(160, min(transactions, 192))), '--seed', str(seed),
        '--output', str(output / 'extcodehash')]))
    checks.append(('extcodehash-rejections', ['-m', 'solidity_differential.check_extcodehash_rejections',
        '--output', str(output / 'extcodehash-rejections')]))
    checks.append(('self-code-length', ['-m', 'solidity_differential.check_self_code_length',
        '--transactions', str(max(48, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'self-code-length')]))
    checks.append(('self-code-length-rejections', ['-m',
        'solidity_differential.check_self_code_length_rejections',
        '--output', str(output / 'self-code-length-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--no-via-ir'])):
        checks.append((f'yul-extcodecopy{suffix}', ['-m', 'solidity_differential.check_yul_extcodecopy',
            *flags, '--output', str(output / f'yul-extcodecopy{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-solc0827', ['--solc', '0.8.27']),
                          ('-legacy-solc0827', ['--legacy', '--solc', '0.8.27']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'self-code-7702{suffix}', ['-m', 'solidity_differential.check_self_code_7702',
            *flags, '--transactions', str(max(24, min(transactions, 48))), '--seed', str(seed),
            '--output', str(output / f'self-code-7702{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'governor-votes-helper-receiver{suffix}', [
            '-m', 'solidity_differential.check_governor_votes_helper_receiver',
            *flags, '--output', str(output / f'governor-votes-helper-receiver{suffix}')]))
    checks.append(('selector-responder', ['-m', 'solidity_differential.check_selector_responder',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'selector-responder')]))
    checks.append(('reentrant-callback', ['-m', 'solidity_differential.check_reentrant_callback',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'reentrant-callback')]))
    checks.append(('post-call-state-access', ['-m',
        'solidity_differential.check_post_call_state_access',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'post-call-state-access')]))
    checks.append(('stateful-comparison-struct-map-rhs', ['-m',
        'solidity_differential.check_stateful_comparison_and_struct_map_rhs',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'stateful-comparison-struct-map-rhs')]))
    checks.append(('stateful-comparison-struct-map-rhs-rejections', ['-m',
        'solidity_differential.check_stateful_comparison_and_struct_map_rhs_rejections',
        '--output', str(output / 'stateful-comparison-struct-map-rhs-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'stateful-binary-call-args{suffix}', ['-m',
            'solidity_differential.check_stateful_binary_and_call_args', *flags,
            '--transactions', str(capped('check_stateful_binary_and_call_args', transactions, 64)),
            '--seed', str(seed), '--output', str(output / f'stateful-binary-call-args{suffix}')]))
    checks.append(('stateful-binary-call-args-rejections', ['-m',
        'solidity_differential.check_stateful_binary_and_call_args_rejections',
        '--output', str(output / 'stateful-binary-call-args-rejections')]))
    # `address(this).balance` beside a call that pays the contract: four solc/pipeline cells.
    for cell in ('0.8.34-via-ir', '0.8.34-legacy', '0.8.38-via-ir', '0.8.38-legacy'):
        checks.append((f'self-balance-order-{cell}', ['-m',
            'solidity_differential.check_self_balance_order', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_self_balance_order'))),
            '--seed', str(seed), '--output', str(output / f'self-balance-order-{cell}')]))
    # One check per fixture: each runs four solc/pipeline cells (~3-4 min each).
    for case in ('call-value-then-write', 'call-value-then-foreach-storage-read',
                 'call-value-then-foreach-storage-read-observed', 'call-value-then-value-loop', 'value-call-then-write',
                 'value-call-before-struct-mapping-write', 'second-call-value', 'typed-value-call-then-state'):
        checks.append((f'value-call-post-state-{case}', ['-m',
            'solidity_differential.check_value_call_post_state', '--case', case,
            '--transactions', '48', '--seed', str(seed),
            '--output', str(output / f'value-call-post-state-{case}')]))
    # Four solc/pipeline cells each, re-entering callees (#2842).
    for case in ('word', 'narrow', 'stateless'):
        checks.append((f'nonview-typed-call-{case}', ['-m',
            'solidity_differential.check_nonview_typed_call', '--case', case,
            '--transactions', str(max(transactions, campaign_minimum('check_nonview_typed_call'))),
            '--seed', str(seed), '--output', str(output / f'nonview-typed-call-{case}')]))
    checks.append(('nonview-typed-call-rejections', ['-m',
        'solidity_differential.check_nonview_typed_call_rejections',
        '--output', str(output / 'nonview-typed-call-rejections')]))
    # Evaluation order beside a state-changing typed call (#3265): eight solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.28-via-ir', '0.8.28-legacy',
                 '0.8.34-via-ir', '0.8.34-legacy', '0.8.38-via-ir', '0.8.38-legacy'):
        checks.append((f'eval-order-typed-call-{cell}', ['-m',
            'solidity_differential.check_eval_order_typed_call', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_eval_order_typed_call'))),
            '--seed', str(seed), '--output', str(output / f'eval-order-typed-call-{cell}')]))
    checks.append(('eval-order-typed-call-rejections', ['-m',
        'solidity_differential.check_eval_order_typed_call_rejections',
        '--output', str(output / 'eval-order-typed-call-rejections')]))
    # A typed call's result assigned to an element or a member (#3265): six solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.28-via-ir', '0.8.28-legacy',
                 '0.8.34-via-ir', '0.8.34-legacy'):
        checks.append((f'call-result-assignment-{cell}', ['-m',
            'solidity_differential.check_call_result_assignment', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_call_result_assignment'))),
            '--seed', str(seed), '--output', str(output / f'call-result-assignment-{cell}')]))
    checks.append(('call-result-assignment-rejections', ['-m',
        'solidity_differential.check_call_result_assignment_rejections',
        '--output', str(output / 'call-result-assignment-rejections')]))
    # Typed view calls inside encoded arguments (#3265): six solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.28-via-ir', '0.8.28-legacy',
                 '0.8.34-via-ir', '0.8.34-legacy'):
        checks.append((f'encoded-call-argument-{cell}', ['-m',
            'solidity_differential.check_encoded_call_argument', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_encoded_call_argument'))),
            '--seed', str(seed), '--output', str(output / f'encoded-call-argument-{cell}')]))
    checks.append(('encoded-call-argument-rejections', ['-m',
        'solidity_differential.check_encoded_call_argument_rejections',
        '--output', str(output / 'encoded-call-argument-rejections')]))
    # Calldata elements and members as typed call arguments (#3265): six solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.28-via-ir', '0.8.28-legacy',
                 '0.8.34-via-ir', '0.8.34-legacy'):
        checks.append((f'calldata-element-call-argument-{cell}', ['-m',
            'solidity_differential.check_calldata_element_call_argument', '--cell', cell,
            '--transactions',
            str(max(transactions, campaign_minimum('check_calldata_element_call_argument'))),
            '--seed', str(seed), '--output', str(output / f'calldata-element-call-argument-{cell}')]))
    checks.append(('calldata-element-call-argument-rejections', ['-m',
        'solidity_differential.check_calldata_element_call_argument_rejections',
        '--output', str(output / 'calldata-element-call-argument-rejections')]))
    # `blockhash(n)` (#3265): six solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.28-via-ir', '0.8.28-legacy',
                 '0.8.34-via-ir', '0.8.34-legacy'):
        checks.append((f'blockhash-{cell}', ['-m', 'solidity_differential.check_blockhash', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_blockhash'))),
            '--seed', str(seed), '--output', str(output / f'blockhash-{cell}')]))
    checks.append(('blockhash-rejections', ['-m', 'solidity_differential.check_blockhash_rejections',
        '--output', str(output / 'blockhash-rejections')]))
    # `try` inside an internal helper that returns a value (#3265): eight solc/pipeline cells.
    for cell in ('0.8.24-via-ir', '0.8.24-legacy', '0.8.27-via-ir', '0.8.27-legacy',
                 '0.8.28-via-ir', '0.8.28-legacy', '0.8.34-via-ir', '0.8.34-legacy'):
        checks.append((f'try-in-helper-{cell}', ['-m',
            'solidity_differential.check_try_in_helper', '--cell', cell,
            '--transactions', str(max(transactions, campaign_minimum('check_try_in_helper'))),
            '--seed', str(seed), '--output', str(output / f'try-in-helper-{cell}')]))
    checks.append(('try-in-helper-rejections', ['-m',
        'solidity_differential.check_try_in_helper_rejections',
        '--output', str(output / 'try-in-helper-rejections')]))
    # Typed non-static interface calls discarding a `bytes memory` result: scalar
    # arguments and an `abi.encodeCall` payload, via-IR and legacy, plus controls.
    for suffix, flags in (('', []), ('-legacy', ['--legacy'])):
        checks.append((f'discarded-bytes-call{suffix}', ['-m',
            'solidity_differential.check_discarded_bytes_call', *flags,
            '--transactions', str(capped('check_discarded_bytes_call', transactions, 104)),
            '--seed', str(seed), '--output', str(output / f'discarded-bytes-call{suffix}')]))
    checks.append(('discarded-bytes-call-rejections', ['-m',
        'solidity_differential.check_discarded_bytes_call_rejections',
        '--output', str(output / 'discarded-bytes-call-rejections')]))
    checks.append(('reentrant-callback-rejections', ['-m',
        'solidity_differential.check_reentrant_callback_rejections',
        '--output', str(output / 'reentrant-callback-rejections')]))
    checks.append(('encoding-arg-super-override', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/EncodingArgSuperOverrideSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/EncodingArgSuperOverrideSequenceModel.lean',
        '--transactions', str(max(16, transactions)), '--seed', str(seed),
        '--change-prefix', '0', '1', '2', '3', str(2**256 - 1),
        '--output', str(output / 'encoding-arg-super-override')]))
    checks.append(('abi-encode-udvt', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AbiEncodeUdvtSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AbiEncodeUdvtSequenceModel.lean',
        '--transactions', str(max(16, transactions)), '--seed', str(seed),
        '--change-prefix', '0', '1', '2', '3', '8', '9', '10', '11', str(2**256 - 1),
        '--output', str(output / 'abi-encode-udvt')]))
    checks.append(('abi-encode-stateful', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AbiEncodeStatefulSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AbiEncodeStatefulSequenceModel.lean',
        '--transactions', str(max(16, transactions)), '--seed', str(seed),
        '--change-prefix', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '10', '11', str(2**256 - 1),
        '--output', str(output / 'abi-encode-stateful')]))
    checks.append(('abi-encode-string-helper', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AbiEncodeStringHelperSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AbiEncodeStringHelperSequenceModel.lean',
        '--transactions', str(max(64, transactions)), '--seed', str(seed),
        '--change-prefix', '306', '61', '74', '62', '64', '77', '63', '180', '61', '74', '62', '64',
        '77', '63', '42', '61', '74', '62', '64', '77', '63', '228', '61', '74', '62', '64', '77', '63',
        '402', '14337', '69', '14355', '61', '65', '108', '14355', '14337', '65', '384', '61', '63',
        str(2**256 - 1),
        '--output', str(output / 'abi-encode-string-helper')]))
    from .check_storage import (
        ABI_DECODE_ENUM_STRUCT_PREFIX,
        BYTES_MEMBER_STRUCT_PREFIX,
        ENUM_FLAT_STRUCT_PREFIX,
    )
    checks.append(('abi-decode-enum-struct', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AbiDecodeEnumStructSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AbiDecodeEnumStructSequenceModel.lean',
        '--transactions', str(max(48, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, ABI_DECODE_ENUM_STRUCT_PREFIX),
        '--output', str(output / 'abi-decode-enum-struct')]))
    checks.append(('enum-flat-struct', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/EnumFlatStructSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/EnumFlatStructSequenceModel.lean',
        '--transactions', str(max(64, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, ENUM_FLAT_STRUCT_PREFIX),
        '--output', str(output / 'enum-flat-struct')]))
    checks.append(('bytes-member-struct', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/BytesMemberStructSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/BytesMemberStructSequenceModel.lean',
        '--transactions', str(max(64, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, BYTES_MEMBER_STRUCT_PREFIX),
        '--output', str(output / 'bytes-member-struct')]))
    checks.append(('assignment-arguments', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AssignmentArgumentSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AssignmentArgumentSequenceModel.lean',
        '--transactions', str(max(32, transactions)), '--seed', str(seed),
        '--change-prefix', '2', '0', '3', '0', '1', '7', '4', '1', '25', '10', '5', '11', '8', '9',
        '6', '12', '13', '2', '14', str(2**256 - 1),
        '--output', str(output / 'assignment-arguments')]))
    # Independent assignment-expression siblings (via-IR and legacy).
    for name, driver, extra in (
            ('assignment-siblings', 'AssignmentSiblingSequenceModel', []),
            ('assignment-siblings-legacy', 'AssignmentSiblingLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/AssignmentSiblingSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(48, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', '0', '98', '1', '155', '2', '3', '4', '18', '74', '36125', '360645',
            '6', '20', '34', '48', '7', '8', '22', '36', '50', '9', '5371', '5385', '10', '24', '11', '12',
            '26', '13', '83',
            '--output', str(output / name)]))
    checks.append(('named-arguments', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/NamedArgumentsSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/NamedArgumentsSequenceModel.lean',
        '--transactions', str(max(16, transactions)), '--seed', str(seed),
        '--change-prefix', '0', '1', '2', '7', '12', str(2**128 - 1), str(2**128),
        '--output', str(output / 'named-arguments')]))
    # Assignment order (MappingWriteOrderSequence): x = 16 * y + c selects assignment c. The
    # prefix makes key and right-hand side revert together (y = 0), runs the key and
    # right-hand-side helper and `i++` index cases (y = 1, 2), in-range writes and an
    # out-of-range index.
    checks.append(('mapping-write-order', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/MappingWriteOrderSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/MappingWriteOrderSequenceModel.lean',
        '--transactions', str(max(32, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [0, 2, 5, 8, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 25, 28, 29, 30, 31, 47, 49, 50, 60, 75, 62, 144, 2 ** 256 - 1]),
        '--output', str(output / 'mapping-write-order')]))
    # Modifiers whose `_;` sits in a branch or appears more than once (#2846), lowered by
    # substitution: ModifierPlaceholderSequence is via-IR (0.8.34), its twin
    # ModifierPlaceholderLegacySequence is legacy (0.8.10). The prefix makes the first copy of
    # the body skip `gate` (0), the second copy skip it (14, 8 after 8), both copies run it (2, 6),
    # takes every `split` branch (even; odd with x % 5 == 1; the skipping `else`), runs `again`'s
    # branch `_;` too (11, 31), reverts in the body (20) and overflows `gate`'s argument (2**256 - 1).
    for name, fixture, extra in (('modifier-placeholder', 'ModifierPlaceholderSequence', []),
                                 ('modifier-placeholder-legacy', 'ModifierPlaceholderLegacySequence',
                                  ['--solc-version', '0.8.10'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', f'Contracts/SolidityImportSmoke/{fixture}.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{fixture}Model.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [0, 2, 5, 3, 3, 9, 20, 14, 1, 8, 8, 4, 6, 11, 31, 2 ** 256 - 1]),
            '--output', str(output / name)]))
    # Modifiers on roots and helpers in forwarded `(bool, bytes memory)` tuple call trees (#2803),
    # across solc 0.8.34 via-IR and legacy (`--no-via-ir`).
    for name, driver, extra in (('forwarded-tuple-modifiers',
                                 'ForwardedTupleModifiersSequenceModel', []),
                                ('forwarded-tuple-modifiers-legacy',
                                 'ForwardedTupleModifiersLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/ForwardedTupleModifiersSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(44, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [0, 1, 0x12342, 0x56783, 0x9abc4, 11, 12, 13, 14, 15]),
            '--output', str(output / name)]))
    # `assert` and discarded expression statements (AssertStatementSequence): x = 8 * y + c
    # selects case c. The prefix runs each assert holding and failing (Panic(0x01)), the
    # state-changing condition until it fails, a panicking condition, every discarded-value
    # panic (0x11, 0x12, 0x21, 0x32) and its passing twin, and the helper assert.
    checks.append(('assert-statement', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/AssertStatementSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/AssertStatementSequenceModel.lean',
        '--transactions', str(max(32, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [0, 8, 1, 9, 17, 2, 26, 10, 3, 11, 4, 12, 5, 21, 6, 30, 7, 111, 1, 2 ** 256 - 1]),
        '--output', str(output / 'assert-statement')]))
    # Storage-pointer library helper on a mapping of structs (StoragePointerMappingHelperSequence):
    # x = 32 * v + 8 * k + c runs case c on key k with value v. The prefix lists keys 1-3, runs
    # every case on a listed key and on the never-listed key 0 (the custom-error reverts), with
    # packed values that fill the narrow members, deletes key 1, misses it, then relists it.
    checks.append(('storage-pointer-mapping-helper', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/StoragePointerMappingHelperSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/StoragePointerMappingHelperSequenceModel.lean',
        '--transactions', str(max(40, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [8, 16, 24, 1, 23612620949129, 10, 2, 171, 19, 251, 3, 12, 20, 4,
                                       14, 6, 16367, 1375, 7, 35184372088817, 18, 13, 105, 10, 12, 14,
                                       303, 8, 2473, 12, 2 ** 256 - 1]),
        '--output', str(output / 'storage-pointer-mapping-helper')]))
    # Plain one-key scalar mapping state variables as helper arguments (via-IR and legacy).
    for name, driver, extra in (
            ('scalar-mapping-helper', 'ScalarMappingHelperSequenceModel', []),
            ('scalar-mapping-helper-legacy', 'ScalarMappingHelperLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/ScalarMappingHelperSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(40, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [0, 10, 20, 40, 120, 140, 41, 122, 43, 4, 24, 84, 5, 40005, 6, 6,
                                           47, 57, 48, 9, 19, 160, 170, 2 ** 256 - 1]),
            '--output', str(output / name)]))
    # Array-valued mapping members of a namespaced storage struct (via-IR and legacy):
    # x = c + 10 * k + 30 * v runs case c with key k and value v.
    for name, driver, extra in (
            ('namespaced-mapping-array', 'NamespacedMappingArraySequenceModel', []),
            ('namespaced-mapping-array-legacy', 'NamespacedMappingArrayLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/NamespacedMappingArraySequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(110, transactions)), '--seed', str(seed), '--senders', '2', *extra,
            '--change-prefix', *map(str, NAMESPACED_MAPPING_ARRAY_PREFIX),
            '--output', str(output / name)]))
    # Mapping members of a namespaced storage struct behind three and four keys, and with `bytes`
    # and `string` values (via-IR and legacy).
    for name, driver, count, prefix, extra in (
            ('namespaced-mapping-keys', 'Keys', 150, NAMESPACED_MAPPING_KEYS_PREFIX, []),
            ('namespaced-mapping-keys-legacy', 'KeysLegacy', 150, NAMESPACED_MAPPING_KEYS_PREFIX, ['--no-via-ir']),
            ('namespaced-mapping-bytes', 'Bytes', 190, NAMESPACED_MAPPING_BYTES_PREFIX, []),
            ('namespaced-mapping-bytes-legacy', 'BytesLegacy', 190, NAMESPACED_MAPPING_BYTES_PREFIX, ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', f'Contracts/SolidityImportSmoke/NamespacedMapping{driver.removesuffix("Legacy")}Sequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/NamespacedMapping{driver}SequenceModel.lean',
            '--transactions', str(max(count, transactions)), '--seed', str(seed), '--senders', '2', *extra,
            '--change-prefix', *map(str, prefix),
            '--output', str(output / name)]))
    # Partly modelled members of a namespaced storage struct (`Item[]` with a `string` in `Item`, ...)
    # and the members around them (via-IR and legacy).
    for name, driver, extra in (
            ('namespaced-struct-array-member', 'NamespacedStructArrayMemberSequenceModel', []),
            ('namespaced-struct-array-member-legacy', 'NamespacedStructArrayMemberLegacySequenceModel',
             ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/NamespacedStructArrayMemberSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(90, transactions)), '--seed', str(seed), '--senders', '2', *extra,
            '--change-prefix', *map(str, NAMESPACED_STRUCT_ARRAY_MEMBER_PREFIX),
            '--output', str(output / name)]))
    # Storage `bytes` / `string` values converted to memory beside an expression that can panic
    # (via-IR and legacy): the prefix runs every case with every divisor and form of the values.
    for name, driver, extra in (
            ('storage-bytes-conversion-order', 'StorageBytesConversionOrderSequenceModel', []),
            ('storage-bytes-conversion-order-legacy', 'StorageBytesConversionOrderLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/StorageBytesConversionOrderSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(134, transactions)), '--seed', str(seed), '--senders', '2', *extra,
            '--change-prefix', *map(str, range(120)),
            '--output', str(output / name)]))
    # Top-level fixed-size storage arrays of packed value structs (via-IR and legacy).
    for name, driver, extra in (
            ('struct-fixed-storage-array', 'StructFixedStorageArraySequenceModel', []),
            ('struct-fixed-storage-array-legacy', 'StructFixedStorageArrayLegacySequenceModel', ['--no-via-ir'])):
        checks.append((name, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/StructFixedStorageArraySequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(40, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [0, 10, 20, 1, 11, 21, 2, 12, 22, 3, 13, 4, 14, 24,
                5, 35, 65, 6, 16, 7, 17, 27, 37, 47, 57, 8, 18, 28, 38, 48, 58, 68, 78, 9, 19, 2 ** 256 - 1]),
            '--output', str(output / name)]))
    # Struct copy and `string` write order (StructCopyWriteOrderSequence): x = 8 * y + c selects
    # case c. The prefix runs every case with y = 0 (key and source both revert), 1, 2 and 3.
    checks.append(('struct-copy-write-order', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/StructCopyWriteOrderSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/StructCopyWriteOrderSequenceModel.lean',
        '--transactions', str(max(40, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 2 ** 256 - 1]),
        '--output', str(output / 'struct-copy-write-order')]))
    # Encoding arguments (EncodingArgumentOrderSequence): x = 8 * y + c selects case c; y = 0
    # makes two arguments revert, an even y corrupts the storage `bytes` / `string` argument.
    # The prefix runs every case at y = 0, 1 and (for the corrupt cases) 2; case 6 also at
    # y = 5 and 6 (its event form without the overflow).
    checks.append(('encoding-argument-order', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/EncodingArgumentOrderSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/EncodingArgumentOrderSequenceModel.lean',
        '--transactions', str(max(32, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [0, 8, 24, 1, 9, 2, 10, 18, 3, 11, 4, 12, 20, 5, 13, 21, 6, 14,
            22, 46, 54, 7, 15, 2 ** 256 - 1]),
        '--output', str(output / 'encoding-argument-order')]))
    # String/bytes results among several helper results (MultiReturnBufferSequence):
    # x = 8 * n + c selects case c with length n. The prefix runs (bool, bytes) of length
    # 0, 31, 32, 33, 40 and the reverting 41, both (string, string) helpers (short and
    # 57-byte names), the twice-returned buffer, the returned parameter written after the
    # call, the storage snapshot, the tuple assignment and the forwarded helper.
    checks.append(('multi-return-buffers', ['-m', 'solidity_differential.check_stateful',
        '--source-fixture', 'Contracts/SolidityImportSmoke/MultiReturnBufferSequence.sol',
        '--model-driver', 'Contracts/SolidityImportSmoke/MultiReturnBufferSequenceModel.lean',
        '--transactions', str(max(32, transactions)), '--seed', str(seed),
        '--change-prefix', *map(str, [0, 248, 256, 264, 320, 328, 1, 2, 10, 3, 251, 331, 4, 260,
            332, 5, 6, 5, 7, 263, 335, 2 ** 256 - 1]),
        '--output', str(output / 'multi-return-buffers')]))
    # Statically bounded, non-bumping inline-assembly scratch write+keccak (`let m := mload(0x40)`
    # without modifying `0x40`): 7 cases across x % 7 (5-word hash, multi-return string buffers
    # before scratch hash, unaligned overlapping + chained keccak, switch-with-default all-arms
    # intersection, constant stride + empty keccak, high-level abi.encode/new bytes after, and
    # live high-level bytes/string buffers allocated before and read after) across solc 0.8.34
    # via-IR and legacy (`--no-via-ir`), plus packed 58-byte scratch position-key liquidity updates.
    for check, model_driver, extra in (
            ('yul-scratch-keccak', 'YulScratchKeccakSequenceModel', []),
            ('yul-scratch-keccak-legacy', 'YulScratchKeccakLegacySequenceModel', ['--no-via-ir'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/YulScratchKeccakSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{model_driver}.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [0, 1, 8, 2, 9, 3, 10, 17, 4, 5, 12, 6, 13, 20, 27, 2 ** 256 - 1]),
            '--output', str(output / check)]))
    for check, model_driver, extra in (
            ('yul-scratch-revert', 'YulScratchRevertSequenceModel', []),
            ('yul-scratch-revert-legacy', 'YulScratchRevertLegacySequenceModel', ['--no-via-ir'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/YulScratchRevertSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{model_driver}.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            # 20 and 31 reach both `mstore8` payloads with a nonzero word under the byte.
            '--change-prefix', *map(str, [*range(21), 31, 2 ** 256 - 1]),
            '--output', str(output / check)]))
    checks.append(('yul-scratch-position-key', ['-m', 'solidity_differential.check_yul_scratch_position_key',
        '--transactions', str(capped('check_yul_scratch_position_key', transactions, 24)),
        '--seed', str(seed), '--output', str(output / 'yul-scratch-position-key')]))
    for check, model_driver, extra in (
            ('struct-mapping-memory-key', 'StructMappingMemoryKeySequenceModel', []),
            ('struct-mapping-memory-key-legacy', 'StructMappingMemoryKeyLegacySequenceModel', ['--no-via-ir'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/StructMappingMemoryKeySequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{model_driver}.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, range(18)), '--output', str(output / check)]))
    # Narrow `T[] calldata` arrays copied to memory (returned as `T[] memory`, passed to a memory
    # helper) with clean and out-of-range elements (check_stateful's NARROW_COPY_CALLS prefix).
    # The 0.8.34 fixture runs via-IR (the copy reverts); its solc 0.8.10 twin runs the legacy
    # pipeline (the copy cleans each element).
    for check, fixture, extra in (
            ('calldata-narrow-array-copy', 'CalldataNarrowArrayCopySequence', []),
            ('calldata-narrow-array-copy-solc0810', 'CalldataNarrowArrayCopySolc0810Sequence',
             ['--solc-version', '0.8.10'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', f'Contracts/SolidityImportSmoke/{fixture}.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{fixture}Model.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', '0', '1', '999', str(2 ** 256 - 1),
            '--output', str(output / check)]))
    # A stateful helper call beside a local / parameter `+` operand, as a helper's lone argument
    # and as a using-for receiver, with one state variable (StatefulCallOperand*Sequence):
    # x % 5 selects the case, x / 5 drives it. The prefix runs every case at x / 5 = 0, 1, 2 and
    # with the largest inputs (checked overflow in or after the call). The 0.8.34 fixture runs
    # via-IR (left operand first); its solc 0.8.10 twin runs the legacy pipeline (right first).
    # StatefulCallConstantOperand*Sequence: the same beside a contract or file-level `constant`
    # or an `immutable` operand (x % 3 selects it, x / 3 drives it).
    for check, fixture, extra in (
            ('stateful-call-operand', 'StatefulCallOperandSequence', []),
            ('stateful-call-operand-solc0810', 'StatefulCallOperandSolc0810Sequence',
             ['--solc-version', '0.8.10']),
            ('stateful-call-constant-operand', 'StatefulCallConstantOperandSequence', []),
            ('stateful-call-constant-operand-solc0810', 'StatefulCallConstantOperandSolc0810Sequence',
             ['--solc-version', '0.8.10'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', f'Contracts/SolidityImportSmoke/{fixture}.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{fixture}Model.lean',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [*range(15), *(2 ** 256 - k for k in range(1, 6))]),
            '--output', str(output / check)]))
    # Checked binary operations and conditionals in unordered `checkEncodingScalar` positions
    # (#2830), across solc 0.8.34 via-IR and legacy (`--no-via-ir`), in a one-state-variable
    # contract. `c = x % 8`, `flag = ((x / 8) % 2 == 1)`, `y = x / 16`: `0..31` covers both
    # `flag` values at `y = 0` (competing panics) and `y = 1`, and the largest words overflow `y * 32`.
    for check, driver, extra in (
            ('encoding-scalar-unordered', 'EncodingScalarUnorderedSequenceModel', []),
            ('encoding-scalar-unordered-legacy', 'EncodingScalarUnorderedLegacySequenceModel',
             ['--no-via-ir'])):
        checks.append((check, ['-m', 'solidity_differential.check_stateful',
            '--source-fixture', 'Contracts/SolidityImportSmoke/EncodingScalarUnorderedSequence.sol',
            '--model-driver', f'Contracts/SolidityImportSmoke/{driver}.lean',
            '--transactions', str(max(44, transactions)), '--seed', str(seed), *extra,
            '--change-prefix', *map(str, [*range(32), *(2 ** 256 - k for k in range(1, 5))]),
            '--output', str(output / check)]))
    checks.append(('immutable-lowering', ['-m', 'solidity_differential.check_immutable_lowering',
        '--output', str(output / 'immutable-lowering')]))
    for suffix, extra in (('', []), ('-legacy', ['--legacy'])):
        checks.append((f'immutable-self-address-proxy{suffix}', [
            '-m', 'solidity_differential.check_immutable_self_address_proxy', *extra,
            '--output', str(output / f'immutable-self-address-proxy{suffix}')]))
    checks.append(('yul-memory-call', ['-m', 'solidity_differential.check_yul_memory_call',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'yul-memory-call')]))
    for suffix, extra in (('', []), ('-legacy', ['--legacy'])):
        checks.append((f'scratch-output-call{suffix}', [
            '-m', 'solidity_differential.check_scratch_output_call', *extra,
            '--transactions', str(max(128, transactions)), '--seed', str(seed),
            '--output', str(output / f'scratch-output-call{suffix}')]))
        checks.append((f'scratch-output-batch{suffix}', [
            '-m', 'solidity_differential.check_scratch_output_call', '--batch', *extra,
            '--transactions', str(max(128, transactions)), '--seed', str(seed),
            '--output', str(output / f'scratch-output-batch{suffix}')]))
    checks.append(('yul-memory-value-call', ['-m', 'solidity_differential.check_yul_memory_call',
        '--variant', 'value', '--transactions', str(max(96, min(transactions, 128))),
        '--seed', str(seed), '--output', str(output / 'yul-memory-value-call')]))
    for suffix, extra in (('', []), ('-legacy', ['--legacy'])):
        checks.append((f'yul-returndata-copy{suffix}', ['-m', 'solidity_differential.check_yul_memory_call',
            '--variant', 'returndata-copy', *extra, '--transactions', str(max(145, transactions)),
            '--seed', str(seed), '--output', str(output / f'yul-returndata-copy{suffix}')]))
        checks.append((f'yul-guarded-staticcall-scratch{suffix}', ['-m', 'solidity_differential.check_yul_memory_call',
            '--variant', 'guarded-staticcall', *extra, '--transactions', str(max(96, transactions)),
            '--seed', str(seed), '--output', str(output / f'yul-guarded-staticcall-scratch{suffix}')]))
    for check, extra in (('yul-scratch-call-input', []),
                         ('yul-scratch-call-input-legacy', ['--no-via-ir'])):
        checks.append((check, ['-m', 'solidity_differential.check_yul_scratch_call_input',
            '--transactions', str(max(32, transactions)), '--seed', str(seed), *extra,
            '--output', str(output / check)]))
    checks.append(('yul-scratch-call-input-rejections', ['-m',
        'solidity_differential.check_yul_scratch_call_input', '--rejections',
        '--output', str(output / 'yul-scratch-call-input-rejections')]))
    checks.append(('self-delegate-call', ['-m', 'solidity_differential.check_self_delegate_call',
        '--transactions', str(max(48, min(transactions, 64))), '--seed', str(seed),
        '--output', str(output / 'self-delegate-call')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'self-delegate-batch{suffix}', ['-m',
            'solidity_differential.check_self_delegate_batch', *flags,
            '--transactions', str(capped('check_self_delegate_batch', transactions, 64)),
            '--seed', str(seed), '--output', str(output / f'self-delegate-batch{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'low-level-delegatecall{suffix}', ['-m',
            'solidity_differential.check_low_level_delegatecall', *flags,
            '--transactions', str(capped('check_low_level_delegatecall', transactions, 160)),
            '--seed', str(seed), '--output', str(output / f'low-level-delegatecall{suffix}')]))
        checks.append((f'post-delegatecall-events{suffix}', ['-m',
            'solidity_differential.check_low_level_delegatecall', '--variant', 'post-events',
            *flags, '--transactions', str(capped('check_low_level_delegatecall', transactions, 160)),
            '--seed', str(seed), '--output', str(output / f'post-delegatecall-events{suffix}')]))
    checks.append(('ecrecover', ['-m', 'solidity_differential.check_ecrecover',
        '--transactions', str(max(200, min(transactions, 240))), '--seed', str(seed),
        '--output', str(output / 'ecrecover')]))
    checks.append(('ecrecover-rejections', ['-m', 'solidity_differential.check_ecrecover_rejections',
        '--output', str(output / 'ecrecover-rejections')]))
    checks.append(('linked-library-call', ['-m', 'solidity_differential.check_linked_library_call',
        '--transactions', str(max(200, min(transactions, 240))), '--seed', str(seed),
        '--output', str(output / 'linked-library-call')]))
    checks.append(('linked-library-call-negative', ['-m',
        'solidity_differential.check_linked_library_call', '--negative-control',
        '--transactions', '60', '--seed', str(seed),
        '--output', str(output / 'linked-library-call-negative')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'overloaded-roots{suffix}', ['-m',
            'solidity_differential.check_overloaded_roots', *flags,
            '--transactions', str(capped('check_overloaded_roots', transactions, 64)),
            '--seed', str(seed), '--output', str(output / f'overloaded-roots{suffix}')]))
    checks.append(('signature-calldata', ['-m', 'solidity_differential.check_signature_calldata',
        '--transactions', str(max(200, min(transactions, 240))), '--seed', str(seed),
        '--output', str(output / 'signature-calldata')]))
    checks.append(('signature-calldata-rejections', ['-m',
        'solidity_differential.check_signature_calldata_rejections',
        '--output', str(output / 'signature-calldata-rejections')]))
    checks.append(('signature-checker-calldata', ['-m',
        'solidity_differential.check_signature_checker_calldata',
        '--transactions', str(capped('check_signature_checker_calldata', transactions, 128)),
        '--seed', str(seed),
        '--output', str(output / 'signature-checker-calldata')]))
    checks.append(('signature-checker-calldata-rejections', ['-m',
        'solidity_differential.check_signature_checker_calldata_rejections',
        '--output', str(output / 'signature-checker-calldata-rejections')]))
    checks.append(('interface-void-call', ['-m', 'solidity_differential.check_interface_void_call',
        '--transactions', str(max(320, min(transactions, 384))), '--seed', str(seed),
        '--output', str(output / 'interface-void-call')]))
    # The flag plan is exact by construction (12 successful relays, 20 expected reverts, 8 reads)
    # and runs both solc pipelines, so its transaction count is fixed rather than scaled.
    checks.append(('interface-void-call-flag', ['-m', 'solidity_differential.check_interface_void_call',
        '--part', 'flag', '--transactions', '40', '--seed', str(seed),
        '--output', str(output / 'interface-void-call-flag')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'try-named-args{suffix}', ['-m',
            'solidity_differential.check_try_named_args', *flags,
            '--transactions', str(capped('check_try_named_args', transactions, 120, floor=96)),
            '--seed', str(seed), '--output', str(output / f'try-named-args{suffix}')]))
        checks.append((f'try-catch-clauses{suffix}', ['-m',
            'solidity_differential.check_try_catch_clauses', *flags,
            '--transactions', str(capped('check_try_catch_clauses', transactions, 220)),
            '--seed', str(seed), '--output', str(output / f'try-catch-clauses{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28',
                                                '--evm-version', 'cancun']),
                          ('-solc0827', ['--solc', '0.8.27', '--evm-version', 'cancun']),
                          ('-legacy-solc0827', ['--legacy', '--solc', '0.8.27', '--evm-version', 'cancun']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'custom-error-dynamic{suffix}', ['-m',
            'solidity_differential.check_custom_error_dynamic', *flags,
            '--transactions', str(capped('check_custom_error_dynamic', transactions, 320)),
            '--seed', str(seed), '--output', str(output / f'custom-error-dynamic{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'msg-data-return{suffix}', ['-m',
            'solidity_differential.check_msg_data_return', *flags,
            '--transactions', str(max(60, min(transactions, 80))), '--seed', str(seed),
            '--output', str(output / f'msg-data-return{suffix}')]))
    checks.extend(pipeline_checks(output, 'calldata-slice-selector-arg',
                                  'check_calldata_slice_selector_arg', transactions, seed, 400,
                                  floor=320))
    checks.extend(pipeline_checks(output, 'root-loop-jump', 'check_root_loop_jump', transactions,
                                  seed, 400, floor=300))
    checks.extend(pipeline_checks(output, 'interval-search', 'check_interval_search', transactions,
                                  seed, 64, floor=36))
    checks.extend(pipeline_checks(output, 'interface-string-return', 'check_interface_string_return',
                                  transactions, seed, 400, floor=320))
    checks.extend(pipeline_checks(output, 'value-call-options', 'check_value_call_options',
                                  transactions, seed, 400, floor=320))
    checks.extend(pipeline_checks(output, 'bool-bytes-call', 'check_bool_bytes_call',
                                  transactions, seed, 400, floor=320))
    checks.extend(pipeline_checks(output, 'batch-calldata-array', 'check_batch_calldata_array',
                                  transactions, seed, 400, floor=320))
    checks.extend(pipeline_checks(output, 'struct-array-bytes-arg', 'check_struct_array_bytes_arg',
                                  transactions, seed, 400, floor=320))
    # Static struct parameters beside dynamic ones (#3265). The calls are pure decoders, so the
    # campaign's own minimum (every malformed encoding of every root) is also its cap.
    checks.extend(pipeline_checks(output, 'mixed-struct-params', 'check_mixed_struct_params',
                                  transactions, seed, 0))
    # Several results with static structs (#3265); the minimum covers every root and shape.
    checks.extend(pipeline_checks(output, 'static-struct-tuple-return',
                                  'check_static_struct_tuple_return', transactions, seed, 0))
    # `S[] calldata` arguments of `S[] memory` parameters (#3265).
    checks.extend(pipeline_checks(output, 'struct-array-memory-copy', 'check_struct_array_memory_copy',
                                  transactions, seed, 0))
    checks.append(('struct-array-memory-copy-rejections', ['-m',
        'solidity_differential.check_struct_array_memory_copy_rejections',
        '--output', str(output / 'struct-array-memory-copy-rejections')]))
    # `S[] calldata` values initializing, assigned to or returned as `S[] memory` (#3188).
    checks.extend(pipeline_checks(output, 'struct-array-memory-assign',
                                  'check_struct_array_memory_assign', transactions, seed, 0))
    # `bytes.concat` with calldata slices (#3265): every order of two failures is in the minimum.
    checks.extend(pipeline_checks(output, 'calldata-slice-concat', 'check_calldata_slice_concat',
                                  transactions, seed, 0))
    # `mload(add(p, k))` over the length word and dirty narrow locals (#3265).
    checks.extend(pipeline_checks(output, 'yul-header-word-load', 'check_yul_header_word_load',
                                  transactions, seed, 0))
    # Storage structs with `string`/`bytes` members copied to memory (#3265).
    checks.extend(pipeline_checks(output, 'storage-text-struct-return',
                                  'check_storage_text_struct_return', transactions, seed, 0))
    checks.extend(pipeline_checks(output, 'storage-text-struct-local',
                                  'check_storage_text_struct_local', transactions, seed, 0))
    # Four contracts per run, so the campaign's own minimum (every shape of every variant) is
    # also its cap.
    checks.extend(pipeline_checks(output, 'payable-dispatch', 'check_payable_dispatch',
                                  transactions, seed, 200))
    checks.extend(pipeline_checks(output, 'payable-root', 'check_payable_root',
                                  transactions, seed, 400, floor=260))
    checks.extend(pipeline_checks(output, 'yul-scratch-calldatacopy',
                                  'check_yul_scratch_calldatacopy', transactions, seed, 120,
                                  floor=80))
    checks.append(('yul-scratch-calldatacopy-rejections', ['-m',
        'solidity_differential.check_yul_scratch_calldatacopy_rejections',
        '--output', str(output / 'yul-scratch-calldatacopy-rejections')]))
    checks.append(('msg-data-return-rejections', ['-m',
        'solidity_differential.check_msg_data_return_rejections',
        '--output', str(output / 'msg-data-return-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'mutable-nested-memory-structs{suffix}', ['-m',
            'solidity_differential.check_mutable_nested_memory_structs', *flags,
            '--transactions', str(capped('check_mutable_nested_memory_structs', transactions, 64)),
            '--seed', str(seed),
            '--output', str(output / f'mutable-nested-memory-structs{suffix}')]))
    checks.append(('mutable-nested-memory-structs-rejections', ['-m',
        'solidity_differential.check_mutable_nested_memory_structs_rejections',
        '--output', str(output / 'mutable-nested-memory-structs-rejections')]))
    checks.append(('yul-memory-call-rejections', ['-m',
        'solidity_differential.check_yul_memory_call_rejections',
        '--output', str(output / 'yul-memory-call-rejections')]))
    checks.append(('yul-narrow-result', ['-m', 'solidity_differential.check_yul_narrow_result',
        '--transactions', str(max(120, min(transactions, 160))), '--seed', str(seed),
        '--output', str(output / 'yul-narrow-result')]))
    checks.append(('raw-slot-2d-struct-mapping', ['-m', 'solidity_differential.check_raw_slot_2d_struct_mapping',
        '--output', str(output / 'raw-slot-2d-struct-mapping')]))
    checks.append(('interface-multi-return-and-receiver', ['-m', 'solidity_differential.check_interface_multi_return_and_receiver',
        '--output', str(output / 'interface-multi-return-and-receiver')]))
    checks.append(('interface-multi-return-and-receiver-legacy', ['-m', 'solidity_differential.check_interface_multi_return_and_receiver',
        '--legacy', '--output', str(output / 'interface-multi-return-and-receiver-legacy')]))
    checks.append(('forwarded-bytes-tuple-call', ['-m', 'solidity_differential.check_forwarded_bytes_tuple_call',
        '--output', str(output / 'forwarded-bytes-tuple-call')]))
    checks.append(('forwarded-bytes-tuple-call-legacy', ['-m', 'solidity_differential.check_forwarded_bytes_tuple_call',
        '--legacy', '--output', str(output / 'forwarded-bytes-tuple-call-legacy')]))
    checks.append(('forwarded-bytes-tuple-call-negative', ['-m', 'solidity_differential.check_forwarded_bytes_tuple_call',
        '--negative-control', '--output', str(output / 'forwarded-bytes-tuple-call-negative')]))
    checks.append(('forwarded-bytes-tuple-call-rejections', ['-m', 'solidity_differential.check_forwarded_bytes_tuple_call_rejections',
        '--output', str(output / 'forwarded-bytes-tuple-call-rejections')]))
    # Conditional multi-result tuples with `bytes` / `string` components (the
    # `SafeERC20Lib.safeTransferFrom` shape): the empty true branch, the non-empty
    # revert-bytes and successful-call false branches, and the `E_Failed(bool, bytes)`
    # re-revert, on both pipelines.
    for suffix, flags in (('', []), ('-legacy', ['--no-via-ir'])):
        checks.append((f'conditional-bytes-tuple-return{suffix}', ['-m',
            'solidity_differential.check_conditional_bytes_tuple_return',
            '--transactions', str(capped('check_conditional_bytes_tuple_return', transactions, 48)),
            '--seed', str(seed), *flags, '--output',
            str(output / f'conditional-bytes-tuple-return{suffix}')]))
    checks.append(('conditional-bytes-tuple-return-rejections', ['-m',
        'solidity_differential.check_conditional_bytes_tuple_return_rejections',
        '--output', str(output / 'conditional-bytes-tuple-return-rejections')]))
    checks.append(('checked-arguments', ['-m', 'solidity_differential.check_checked_arguments',
        '--output', str(output / 'checked-arguments')]))
    checks.append(('loops-storage-guards-enum-decode', ['-m', 'solidity_differential.check_loops_storage_guards_and_enum_decode',
        '--output', str(output / 'loops-storage-guards-enum-decode')]))
    checks.append(('state-count-invariance', ['-m', 'solidity_differential.check_state_count_invariance',
        '--output', str(output / 'state-count-invariance')]))
    checks.append(('yul-array-length-shrink', ['-m', 'solidity_differential.check_yul_array_length_shrink',
        '--transactions', str(max(64, min(transactions, 96))), '--seed', str(seed),
        '--output', str(output / 'yul-array-length-shrink')]))
    checks.append(('yul-array-length-shrink-negative', ['-m',
        'solidity_differential.check_yul_array_length_shrink', '--negative-control',
        '--transactions', '40', '--seed', str(seed),
        '--output', str(output / 'yul-array-length-shrink-negative')]))
    checks.append(('yul-array-length-shrink-rejections', ['-m',
        'solidity_differential.check_yul_array_length_shrink_rejections',
        '--output', str(output / 'yul-array-length-shrink-rejections')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'yul-memory-arena{suffix}', ['-m',
            'solidity_differential.check_yul_memory_arena', *flags,
            '--transactions', str(capped('check_yul_memory_arena', transactions, 64)),
            '--seed', str(seed), '--output', str(output / f'yul-memory-arena{suffix}')]))
    checks.append(('batch-permit-approval', ['-m', 'solidity_differential.check_batch_permit_approval',
        '--transactions', str(capped('check_batch_permit_approval', transactions, 64)), '--seed', str(seed),
        '--output', str(output / 'batch-permit-approval')]))
    checks.append(('batch-permit-approval-negative', ['-m',
        'solidity_differential.check_batch_permit_approval', '--negative-control',
        '--transactions', str(capped('check_batch_permit_approval', transactions, 48)), '--seed', str(seed),
        '--output', str(output / 'batch-permit-approval-negative')]))
    checks.append(('batch-permit-approval-rejections', ['-m',
        'solidity_differential.check_batch_permit_approval_rejections',
        '--output', str(output / 'batch-permit-approval-rejections')]))
    checks.append(('dispatched-spill', ['-m',
        'solidity_differential.check_dispatched_spill',
        '--output', str(output / 'dispatched-spill')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0838', ['--solc', '0.8.38']),
                          ('-legacy-solc0838', ['--legacy', '--solc', '0.8.38']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'general-while-helper-continue{suffix}', ['-m',
            'solidity_differential.check_general_while_and_helper_continue', *flags,
            '--transactions', str(capped('check_general_while_and_helper_continue', transactions, 64)),
            '--seed', str(seed),
            '--output', str(output / f'general-while-helper-continue{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-solc0827', ['--solc', '0.8.27']),
                          ('-legacy-solc0827', ['--legacy', '--solc', '0.8.27']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'struct-string-copy-delete{suffix}', ['-m',
            'solidity_differential.check_struct_string_copy_delete', *flags,
            '--transactions', str(capped('check_struct_string_copy_delete', transactions, 80)),
            '--seed', str(seed),
            '--output', str(output / f'struct-string-copy-delete{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'struct-string-member-write{suffix}', ['-m',
            'solidity_differential.check_struct_string_member_write', *flags,
            '--transactions', str(capped('check_struct_string_member_write', transactions, 204)),
            '--seed', str(seed),
            '--output', str(output / f'struct-string-member-write{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'struct-bytesn-member{suffix}', ['-m',
            'solidity_differential.check_struct_bytesn_member', *flags,
            '--transactions', str(capped('check_struct_bytesn_member', transactions, 200)),
            '--seed', str(seed),
            '--output', str(output / f'struct-bytesn-member{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-solc0827', ['--solc', '0.8.27']),
                          ('-legacy-solc0827', ['--legacy', '--solc', '0.8.27']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'computed-key-member-write{suffix}', ['-m',
            'solidity_differential.check_computed_key_member_write', *flags,
            '--transactions', str(capped('check_computed_key_member_write', transactions, 160)),
            '--seed', str(seed),
            '--output', str(output / f'computed-key-member-write{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828-noopt', ['--legacy', '--solc', '0.8.28', '--no-optimizer']),
                          ('-solc0827', ['--solc', '0.8.27']),
                          ('-legacy-solc0827', ['--legacy', '--solc', '0.8.27']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'struct-array-return{suffix}', ['-m',
            'solidity_differential.check_struct_array_return', *flags,
            '--transactions', str(capped('check_struct_array_return', transactions, 120)),
            '--seed', str(seed),
            '--output', str(output / f'struct-array-return{suffix}')]))
    for suffix, flags in (('', []), ('-legacy', ['--legacy']), ('-solc0828', ['--solc', '0.8.28']),
                          ('-legacy-solc0828', ['--legacy', '--solc', '0.8.28']),
                          ('-negative', ['--negative-control'])):
        checks.append((f'nested-memory-arrays{suffix}', ['-m',
            'solidity_differential.check_nested_memory_arrays', *flags,
            '--transactions', str(capped('check_nested_memory_arrays', transactions, 64)),
            '--seed', str(seed),
            '--output', str(output / f'nested-memory-arrays{suffix}')]))
    for suffix, flags in (('', ['--legacy']), ('-via-ir-solc0834', ['--solc', '0.8.34']),
                          ('-via-ir', []), ('-legacy-solc0834', ['--legacy', '--solc', '0.8.34']),
                          ('-negative', ['--legacy', '--negative-control'])):
        checks.append((f'calldata-view-helper-results{suffix}', ['-m',
            'solidity_differential.check_calldata_view_helper_results', *flags,
            '--transactions', str(capped('check_calldata_view_helper_results', transactions, 288)),
            '--seed', str(seed),
            '--output', str(output / f'calldata-view-helper-results{suffix}')]))
        checks.append((f'slice-two-calldata-views{suffix}', ['-m',
            'solidity_differential.check_slice_two_calldata_views', *flags,
            '--transactions', str(capped('check_slice_two_calldata_views', transactions, 240)),
            '--seed', str(seed),
            '--output', str(output / f'slice-two-calldata-views{suffix}')]))
    checks.append(('calldata-view-helper-results-rejections', ['-m',
        'solidity_differential.check_calldata_view_helper_results_rejections',
        '--output', str(output / 'calldata-view-helper-results-rejections')]))
    checks.append(('reassigned-storage-ptr', ['-m',
        'solidity_differential.check_reassigned_storage_ptr',
        '--output', str(output / 'reassigned-storage-ptr')]))
    # Schedule the longest multi-variant campaigns first (LPT order) so ~30-45 min
    # checks start at t=0 on a 6-wide pool instead of straggling past the step cap.
    heavy_first = (
        'extcodecopy-struct-decode',
        'create2-struct-emit',
        'hashing-programs',
        'nested-dynamic-struct-abi',
        'multiple-dynamic-abi',
        'scalar-array-abi',
        'event-mutations',
        'mutations',
        'pinned-sequence',
        'pinned-sequence-corpus',
        'struct-abi',
        'abi',
        'interface-static-call',
        'abi-event-composition',
        'reference-arguments',
        'external-code-low-level-call',
        'interface-word-static-call',
    )
    priority = {name: rank for rank, name in enumerate(heavy_first)}
    checks.sort(key=lambda item: priority.get(item[0], len(heavy_first)))
    # Deterministic stride partition for the 4-way CI shards: interleaving
    # spreads the adjacent multi-part/heavy checks evenly across all shards,
    # so no shard owns a contiguous tail of slow checks.
    if shard_count > 1:
        checks = checks[shard_index::shard_count]
    report = run_checks(output, checks, transactions, seed, jobs)
    report['shard_index'] = shard_index
    report['shard_count'] = shard_count
    return report


def run_checks(output, checks, transactions, seed, jobs=1):
    """Run named checks, printing each one before it starts.

    ``command`` captures subprocess output until the process exits, so a
    multi-check campaign otherwise looks idle for its whole wall time.
    Checks write separate output directories and only read the shared Lake
    build (prepared up front by ``stateful_campaign``), so up to ``jobs`` of
    them run at once. Completion is still recorded in check order. A failing
    check does not cancel the others: every check runs, and all failures are
    raised together, so one CI run reports every stale control at once.
    """
    completed = []
    total = len(checks)
    # The primary script installs scripts/ on sys.path, but subprocess modules
    # need it explicitly; use a small launcher without altering caller state.
    launcher = ('import os,runpy,sys; sys.path.insert(0,"scripts"); '
                'os.environ["PYTHONPATH"]=os.path.abspath("scripts")+os.pathsep+os.environ.get("PYTHONPATH",""); '
                'module=sys.argv.pop(1); runpy.run_module(module,run_name="__main__")')

    def run(index, name, args):
        print(f'stateful check {index}/{total}: {name}', flush=True)
        argv = [sys.executable, '-c', launcher, args[1], *args[2:]]
        # Per-check guard against hangs. Checks run `jobs` wide on one runner, so
        # the slowest (extcodecopy-struct-decode, ~45 min under load) needs headroom.
        try:
            command(argv, timeout=3600, log=output / f'{name}.log')
        except BaseException:
            print(f'stateful check {index}/{total}: {name} FAILED', flush=True)
            raise
        print(f'stateful check {index}/{total}: {name} done', flush=True)

    failures = []
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futures = [pool.submit(run, index, name, args)
                   for index, (name, args) in enumerate(checks, start=1)]
        for (name, _), future in zip(checks, futures):
            try:
                future.result()
            except Exception as error:  # noqa: BLE001 - reported below, by name
                failures.append((name, error))
                continue
            completed.append(name)
            write_json(output / 'completed.json', completed)
    if failures:
        if len(failures) == 1:
            raise failures[0][1]
        details = '\n'.join(f'- {name}: {error}' for name, error in failures)
        raise HarnessError(f'{len(failures)} stateful checks failed:\n{details}')
    return {'checks': completed, 'transactionsPerVariant': transactions, 'seed': seed,
            'divergences': []}
