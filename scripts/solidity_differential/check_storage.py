"""Run actual imported packed storage variants through all three stateful routes."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

from .anvil import Anvil, SequenceAdapter as EVMAdapter
from .denote import SequenceAdapter as DenoteAdapter
from .engine import HarnessError, SOLC, command, solc_compile, write_json
from .stateful import replay_three_routes, validate_observation
from .programs import call_arg_source
from .programs import SYNTHETIC_STORAGE_VARIANTS, stateful_synthetic_storage_source
from .programs import storage_struct_param_slot_source
from .programs import (
    ROOT_PARAM_RENAMES,
    stateful_abi_decode_and_verifier_source,
    stateful_access_manager_target_role_source,
    stateful_array_string_params_and_context_source,
    stateful_array_write_order_source,
    stateful_byte_constant_conversions_source,
    stateful_bytes_and_string_storage_source,
    stateful_bytes_memory_and_abi_encode_call_source,
    stateful_bytes_named_return_slice_struct_source,
    stateful_bytes_named_return_stateless_source,
    stateful_checkpoints_and_struct_arrays_source,
    stateful_constant_array_source,
    stateful_create2_clones_msgdata_deque_source,
    stateful_custom_error_fixed_bytes_source,
    stateful_signed_custom_error_source,
    stateful_default_local_source,
    stateful_discarded_helper_source,
    stateful_dynamic_array_root_return_source,
    stateful_dynamic_bytes_and_string_return_source,
    stateful_dynamic_memory_array_source,
    stateful_dynamic_revert_string_source,
    stateful_ecdsa_merkle_checkpoints_storage_slot_source,
    stateful_ecrecover_authorizer_arrays_map_source,
    stateful_empty_array_bytes_calldata_source,
    stateful_empty_revert_source,
    stateful_encoded_byte_local_source,
    stateful_enumerable_set_map_storage_arrays_source,
    stateful_erc2981_holders_arrays_msghash_source,
    stateful_event_nested_mapping_read_source,
    stateful_exp_and_bitwise_shift_source,
    stateful_fixed_array_source,
    stateful_fixed_bytes_conversions_source,
    stateful_fixed_bytes_widths_source,
    stateful_fixed_memory_array_source,
    stateful_fn_ptr_struct_delete_modifier_source,
    stateful_governor_slice_proposer_delay_source,
    stateful_helper_effect_source,
    stateful_helper_loop_source,
    stateful_helper_name_independence_source,
    stateful_if_else_source,
    stateful_imported_event_source,
    stateful_inheritance_source,
    stateful_inline_array_literal_source,
    stateful_int256_contract_type_source,
    stateful_invariant_for_source,
    stateful_local_write_source,
    stateful_mapping_source,
    stateful_merkle_and_nonces_source,
    stateful_modifier_unchecked_compound_source,
    stateful_modulo_source,
    stateful_msg_data_and_enum_source,
    stateful_msg_sig_source,
    stateful_multiproof_mapping_keys_verifiers_source,
    stateful_named_helper_return_source,
    stateful_named_string_return_source,
    stateful_narrow_for_counters_source,
    stateful_predeclared_for_counters_source,
    stateful_storage_array_length_bound_source,
    stateful_helper_loop_break_source,
    stateful_helper_loop_return_source,
    stateful_for_loop_stride_source,
    stateful_numeric_literal_source,
    stateful_overload_const_error_cond_tuple_tload_source,
    stateful_packed_member_write_source,
    stateful_packed_signed_int_source,
    stateful_signed_narrow_value_source,
    stateful_packed_struct_mapping_ternary_tuple_source,
    stateful_public_getters_and_builtins_source,
    stateful_root_param_source,
    stateful_short_circuit_source,
    stateful_signed_compound_assignment_source,
    stateful_signed_mapping_values_source,
    stateful_signed_modulo_source,
    stateful_signed_struct_compound_source,
    stateful_signed_struct_member_read_source,
    stateful_storage_string_member_source,
    stateful_solc_0810_source,
    stateful_storage_source,
    stateful_storage_word_source,
    stateful_string_bytes_mappings_uri_storage_strings_source,
    stateful_string_event_param_source,
    stateful_strings_hex_arrays_bitmaps_source,
    stateful_struct_fixed_array_and_fixed_return_source,
    stateful_struct_hash_and_domain_separator_source,
    stateful_struct_mapping_and_bytes4_interface_source,
    stateful_struct_params_and_balances_source,
    stateful_timelock_and_bytes4_cast_source,
    stateful_tuple_destructuring_source,
    stateful_tuple_helper_source,
    stateful_udvt_param_assign_struct_hash_source,
    stateful_unchecked_blocks_source,
    stateful_void_helper_guard_source,
    stateful_votes_checkpoints_arrays_bitmaps_source,
    stateful_wad_exp_and_three_key_mapping_source,
    stateful_while_clz_and_struct_loc_source,
    stateful_yul_block_mulmod_tstore_source,
    stateful_yul_builtins_and_encode_selector_source,
    stateful_yul_empty_revert_source,
    stateful_yul_switch_source,
    stateful_yul_revert_memory_source,
    stateful_yul_mcopy_source,
    stateful_yul_buffer_mcopy_source,
    stateful_yul_for_loop_source,
    stateful_yul_continue_source,
    stateful_yul_leave_source,
    stateful_yul_numeric_source,
)



from .stateful import replay_three_routes, validate_observation


def _call_calldata(selector_hex: str, args: list[int]) -> str:
    return '0x' + selector_hex + ''.join(format(arg, '064x') for arg in args)


def _check_for_loop_stride_routes(root: Path, output: Path) -> None:
    """Verify constant-stride `for` loops (#2975) across Denote, Verity Yul, and solc
    0.8.34 + 0.8.38 (both legacy and via-IR): k = 32 and k = 3, divisible/non-divisible
    bounds (0, 1, k - 1, k, k + 1, 2k, 2k + 1), non-zero start, helper continue/break/return,
    root early return, exact Panic(0x11) post-step overflow rolling back storage writes, and
    a wrong-stride negative control that must diverge."""
    sub = output / 'stride-routes'
    sub.mkdir(parents=True, exist_ok=True)
    fixture_path = root / 'Contracts/SolidityImportSmoke/ForLoopStrideSequence.sol'
    driver_path = root / 'Contracts/SolidityImportSmoke/ForLoopStrideSequenceModel.lean'
    source_text = fixture_path.read_text()
    names = ['change(uint256)', 'fail()', 'read()']
    solc_0834 = root / '.lake/solidity-import/solc-0.8.34'
    solc_0838 = root / '.lake/solidity-import/solc-0.8.38'
    solc_targets = [
        ('0.8.34-via-ir', solc_0834, 'osaka', True),
        ('0.8.34-legacy', solc_0834, 'osaka', False),
        ('0.8.38-via-ir', solc_0838, 'cancun', True),
        ('0.8.38-legacy', solc_0838, 'cancun', False),
    ]
    solc_codes: dict[str, str] = {}
    method_ids = None
    for label, solc_bin, evm_ver, via_ir in solc_targets:
        evm = solc_compile({
            'language': 'Solidity',
            'sources': {'Sequence.sol': {'content': source_text}},
            'settings': {
                'evmVersion': evm_ver,
                'viaIR': via_ir,
                'optimizer': {'enabled': True, 'runs': 466},
                'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
            },
        }, fixture_path.parent, sub / f'solc-{label}', solc=solc_bin)['contracts']['Sequence.sol']['SequenceFixture']['evm']
        solc_codes[label] = '0x' + evm['bytecode']['object']
        if method_ids is None:
            method_ids = evm['methodIdentifiers']

    assert method_ids is not None
    selectors = [int(method_ids[name], 16) for name in names]
    write_json(sub / 'selectors.json', selectors)
    command(['lake', 'env', 'lean', '--run', driver_path, 'compile',
             sub / 'selectors.json', sub / 'model.yul'],
            timeout=900, log=sub / 'compile-model.log')
    compiled = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (sub / 'model.yul').read_text()}},
        'settings': {
            'evmVersion': 'osaka',
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
        },
    }, fixture_path.parent, sub / 'compiled', solc=solc_0834)
    verity_code = '0x' + next(iter(compiled['contracts']['Model.yul'].values()))['evm']['bytecode']['object']

    with Anvil(sub / 'addr-probe') as probe:
        senders = probe.rpc('eth_accounts')[:2]
        deployed = probe.transact({'from': senders[0], 'data': solc_codes['0.8.34-via-ir'], 'gas': hex(10_000_000)})
        contract_addr = deployed['receipt']['contractAddress']

    max_u256 = (1 << 256) - 1
    calls = [
        # k = 32 and k = 3 boundaries: n = 0, 1, 31, 32, 33, 63, 64, 65, 96; n3 = 0, 1, 3, 4, 6, 7
        ('change(uint256)', [0]),
        ('change(uint256)', [1]),
        ('change(uint256)', [31 | (1 << 7)]),
        ('change(uint256)', [32 | (3 << 7)]),
        ('change(uint256)', [33 | (4 << 7) | (1 << 11)]),
        ('change(uint256)', [63 | (6 << 7) | (4 << 11)]),
        ('change(uint256)', [64 | (7 << 7) | (7 << 11)]),
        ('change(uint256)', [65 | (9 << 7) | (9 << 11) | (1 << 15) | (3 << 17) | (2 << 20)]),
        ('change(uint256)', [96 | (10 << 7) | (2 << 11) | (2 << 15) | (4 << 17) | (1 << 20)]),
        ('read()', []),
        # Exact 2^256 boundaries:
        # max - 6: last non-overflowing bound (start = max - 63, bound = max - 31) -> succeeds
        ('change(uint256)', [max_u256 - 6]),
        ('read()', []),
        # max - 7: first overflowing bound (start = max - 63, bound = max - 30) -> Panic(0x11), rolls back
        ('change(uint256)', [max_u256 - 7]),
        ('read()', []),
        # max: bound = type(uint256).max normal completion -> Panic(0x11), rolls back storage writes
        ('change(uint256)', [max_u256]),
        ('read()', []),
        # max - 2: continue on final iteration -> still runs post-step -> Panic(0x11), rolls back
        ('change(uint256)', [max_u256 - 2]),
        ('read()', []),
        # max - 1: helper early return on final iteration -> skips post-step -> succeeds!
        ('change(uint256)', [max_u256 - 1]),
        ('read()', []),
        # max - 3: helper early break on final iteration -> skips post-step -> succeeds!
        ('change(uint256)', [max_u256 - 3]),
        ('read()', []),
        # max - 4: helper break not taken -> Panic(0x11), rolls back
        ('change(uint256)', [max_u256 - 4]),
        ('read()', []),
        # max - 5: root early return on final iteration -> skips post-step -> succeeds!
        ('change(uint256)', [max_u256 - 5]),
        ('fail()', []),
        ('read()', []),
    ]
    txs = []
    for idx, (sig, args) in enumerate(calls):
        txs.append({
            'id': f'for-stride-{idx}',
            'function': sig.partition('(')[0],
            'sender': senders[idx % len(senders)],
            'target': contract_addr,
            'value': '0x0',
            'timestamp': 1_000_000_001 + idx,
            'blockNumber': 2 + idx,
            'args': args,
            'data': _call_calldata(method_ids[sig], args),
        })

    panic_11_hex = '0x4e487b710000000000000000000000000000000000000000000000000000000000000011'
    panic_indices = {12, 14, 16, 22, 25}
    for label, solc_code in solc_codes.items():
        run_dir = sub / f'abc-{label}'
        adapters = {
            'source': EVMAdapter(run_dir / 'source', [solc_code]),
            'model': DenoteAdapter(run_dir / 'model', driver_path, contract_addr),
            'compiled': EVMAdapter(run_dir / 'compiled', [verity_code]),
        }
        report = replay_three_routes(txs, adapters)
        write_json(run_dir / 'report.json', report)
        if report['divergences']:
            raise RuntimeError(f'for-loop-stride {label} A/B/C diverged: {report["divergences"][0]}')
        for pidx in panic_indices:
            obs = report['observations']['source'][pidx]
            if obs['status'] != 'revert' or obs['data'] != panic_11_hex:
                raise RuntimeError(f'for-loop-stride {label} tx {pidx} expected Panic(0x11), got {obs}')

    # Negative control: wrong stride (16 instead of 32) must diverge against the imported model.
    wrong_src = source_text.replace('for (uint256 i; i < n; i += 32)', 'for (uint256 i; i < n; i += 16)', 1)
    assert wrong_src != source_text
    wrong_evm = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': wrong_src}},
        'settings': {
            'evmVersion': 'osaka',
            'viaIR': True,
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
        },
    }, fixture_path.parent, sub / 'solc-wrong-stride', solc=solc_0834)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    wrong_code = '0x' + wrong_evm['bytecode']['object']
    neg_dir = sub / 'negative-wrong-stride'
    neg_report = replay_three_routes(txs[:6], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code]),
        'model': DenoteAdapter(neg_dir / 'model', driver_path, contract_addr),
        'compiled': EVMAdapter(neg_dir / 'compiled', [verity_code]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('for-loop-stride negative control with wrong stride failed to diverge')


def _check_helper_loop_early_exit_routes(root: Path, output: Path) -> None:
    """Verify helper-loop early `return` / `break` (#2916) across Denote, pinned
    solc legacy, pinned solc via-IR, and Verity Yul: first/middle/last match,
    no match, n == 0, uint256-large n with early exit, and large n without exit
    hitting the gas cap with identical out-of-gas rollback on all EVM routes."""
    sub = output / 'early-exit-routes'
    sub.mkdir(parents=True, exist_ok=True)
    fixture_path = root / 'Contracts/SolidityImportSmoke/HelperLoopReturnSequence.sol'
    driver_path = root / 'Contracts/SolidityImportSmoke/HelperLoopReturnSequenceModel.lean'
    source_text = fixture_path.read_text()
    names = [
        'change(uint256)',
        'fail()',
        'read()',
        'scanLarge(uint256,uint256,uint32)',
        'countUntilBreak(uint256,uint256)',
    ]
    via_ir = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source_text}},
        'settings': {
            'evmVersion': 'osaka',
            'viaIR': True,
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
        },
    }, fixture_path.parent, sub / 'solc-via-ir', solc=SOLC)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    legacy = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source_text}},
        'settings': {
            'evmVersion': 'osaka',
            'viaIR': False,
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
        },
    }, fixture_path.parent, sub / 'solc-legacy', solc=SOLC)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    selectors = [int(via_ir['methodIdentifiers'][name], 16) for name in names]
    write_json(sub / 'selectors.json', selectors)
    command(['lake', 'env', 'lean', '--run', driver_path, 'compile',
             sub / 'selectors.json', sub / 'model.yul'],
            timeout=900, log=sub / 'compile-model.log')
    compiled = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (sub / 'model.yul').read_text()}},
        'settings': {
            'evmVersion': 'osaka',
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
        },
    }, fixture_path.parent, sub / 'compiled', solc=SOLC)
    verity_code = '0x' + next(iter(compiled['contracts']['Model.yul'].values()))['evm']['bytecode']['object']
    via_ir_code = '0x' + via_ir['bytecode']['object']
    legacy_code = '0x' + legacy['bytecode']['object']

    with Anvil(sub / 'addr-probe') as probe:
        senders = probe.rpc('eth_accounts')[:2]
        deployed = probe.transact({'from': senders[0], 'data': via_ir_code, 'gas': hex(10_000_000)})
        contract_addr = deployed['receipt']['contractAddress']

    packed = 11 | (22 << 32) | (33 << 64) | (44 << 96) | (55 << 224)
    huge = 1 << 200
    max_u256 = (1 << 256) - 1
    sel = via_ir['methodIdentifiers']
    calls = [
        ('scanLarge(uint256,uint256,uint32)', [packed, 0, 11]),
        ('scanLarge(uint256,uint256,uint32)', [packed, 8, 11]),
        ('scanLarge(uint256,uint256,uint32)', [packed, 8, 33]),
        ('scanLarge(uint256,uint256,uint32)', [packed, 8, 55]),
        ('scanLarge(uint256,uint256,uint32)', [packed, 4, 99]),
        ('scanLarge(uint256,uint256,uint32)', [1, 300, 99]),
        ('scanLarge(uint256,uint256,uint32)', [packed, huge, 11]),
        ('scanLarge(uint256,uint256,uint32)', [packed, huge, 33]),
        ('scanLarge(uint256,uint256,uint32)', [max_u256, max_u256, 0]),
        ('countUntilBreak(uint256,uint256)', [0, 5]),
        ('countUntilBreak(uint256,uint256)', [300, 0]),
        ('countUntilBreak(uint256,uint256)', [300, 150]),
        ('countUntilBreak(uint256,uint256)', [300, 299]),
        ('countUntilBreak(uint256,uint256)', [300, 500]),
        ('countUntilBreak(uint256,uint256)', [huge, 5]),
        ('countUntilBreak(uint256,uint256)', [max_u256, 0]),
        ('read()', []),
    ]
    txs = []
    for idx, (sig, args) in enumerate(calls):
        txs.append({
            'id': f'early-exit-{idx}',
            'function': sig.partition('(')[0],
            'sender': senders[idx % len(senders)],
            'target': contract_addr,
            'value': '0x0',
            'timestamp': 1_000_000_001 + idx,
            'blockNumber': 2 + idx,
            'args': args,
            'data': _call_calldata(sel[sig], args),
        })

    for label, solc_code in (('via-ir', via_ir_code), ('legacy', legacy_code)):
        run_dir = sub / f'abc-{label}'
        adapters = {
            'source': EVMAdapter(run_dir / 'source', [solc_code]),
            'model': DenoteAdapter(run_dir / 'model', driver_path, contract_addr),
            'compiled': EVMAdapter(run_dir / 'compiled', [verity_code]),
        }
        report = replay_three_routes(txs, adapters)
        write_json(run_dir / 'report.json', report)
        if report['divergences']:
            raise RuntimeError(f'helper-loop-return {label} A/B/C diverged: {report["divergences"][0]}')

    # Gas-capped EVM check across solc legacy, solc via-IR, and Verity Yul:
    # huge n WITH early exit succeeds identically; huge n WITHOUT exit runs out
    # of gas identically and rolls back storage on all three routes.
    gas_cap = 500_000
    with Anvil(sub / 'gas-bound') as node:
        deployer = node.rpc('eth_accounts')[0]
        addrs = {}
        for route, code in (('legacy', legacy_code), ('via_ir', via_ir_code), ('verity', verity_code)):
            dep = node.transact({'from': deployer, 'data': code, 'gas': hex(10_000_000)})
            addrs[route] = dep['receipt']['contractAddress']

        for ok_data in (
            _call_calldata(sel['scanLarge(uint256,uint256,uint32)'], [packed, huge, 33]),
            _call_calldata(sel['countUntilBreak(uint256,uint256)'], [huge, 4]),
        ):
            outputs = {}
            for route, addr in addrs.items():
                rec = node.transact({'from': deployer, 'to': addr, 'data': ok_data, 'gas': hex(gas_cap)})
                if rec['receipt'].get('status') != '0x1':
                    raise RuntimeError(f'{route} failed under {gas_cap} gas on early-exit call: {rec["call"]}')
                outputs[route] = rec['call'].get('output', '0x')
            if len(set(outputs.values())) != 1:
                raise RuntimeError(f'early-exit outputs differed across routes: {outputs}')

        read_data = _call_calldata(sel['read()'], [])
        before_states = {
            route: node.transact({'from': deployer, 'to': addr, 'data': read_data, 'gas': hex(gas_cap)})['call'].get('output')
            for route, addr in addrs.items()
        }
        if len(set(before_states.values())) != 1:
            raise RuntimeError(f'pre-OOG state differed across routes: {before_states}')

        for oog_data in (
            _call_calldata(sel['scanLarge(uint256,uint256,uint32)'], [0, huge, 7]),
            _call_calldata(sel['countUntilBreak(uint256,uint256)'], [huge, huge]),
        ):
            for route, addr in addrs.items():
                rec = node.transact({'from': deployer, 'to': addr, 'data': oog_data, 'gas': hex(gas_cap)})
                err = str(rec['call'].get('error', ''))
                if rec['receipt'].get('status') != '0x0' or not err.startswith('out of gas'):
                    raise RuntimeError(f'{route} did not hit out-of-gas as expected: {rec["call"]}')
                if rec['call'].get('output', '0x') != '0x':
                    raise RuntimeError(f'{route} returned unexpected data on out-of-gas: {rec["call"]}')

        after_states = {
            route: node.transact({'from': deployer, 'to': addr, 'data': read_data, 'gas': hex(gas_cap)})['call'].get('output')
            for route, addr in addrs.items()
        }
        if after_states != before_states:
            raise RuntimeError(f'out-of-gas call did not preserve state identically: {after_states} != {before_states}')


# 25 hits the out-of-range small[small.length] += 1 (x % 13 == 12, Panic(0x32));
# 65334 overflows the uint8 small[1] += x % 64 (Panic(0x11)).
DYNAMIC_MEMORY_ARRAY_PREFIX = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 21, 25, 65334, 0x01020304050607,
                               (0xffff << 16) | 4, (1 << 256) - 1]
INLINE_ARRAY_LITERAL_PREFIX = [0, 1, 2, 3, 4, 7, 8, 16, 17, 0xffff, 0x10000,
                               (0xabcd << 240) | 5, (1 << 256) - 1]
FIXED_MEMORY_ARRAY_PREFIX = [0, 1, 2, 3, 6, 7, 11, 13, 34, 41, 0x5a00000003,
                             (3 << 40) | 0x01020304, (1 << 256) - 1]
# check_stateful first runs change(7) (cell 0, most negative inputs), fail() and read(). Then
# k = x % length: 0 pushes cell 1 and rewrites cell 0; the second value pushes cell 2 and writes
# the largest positive inputs into it (x % 3 == 2); the third writes -5 / -5 / 5 - 2^31 into
# cell 1 (x % 3 == 1), so the state-variable struct also holds negative values. Both have an
# unsigned tag >= 128. Bit 64 skips the writes, so the next calls only read cells 0, 1, 2.
# int24 accumulator at both ends of its range (checked overflow panics), int8 `+= 1` at 127 and
# `--` at -128, `acc++` at the maximum, high words; the unchecked wraps of `w += d` (0x80000000),
# `w++` (0x808000fa) and `w -= ..` (the 1 << 248 value), each in a call that does not revert; and
# dirty high bits in the Yul-assigned int24 local (`shr(64, x)` is dirty for the 255 << 248 value,
# the 1 << 248 value and the last value; also for 2^256 - 1, which reverts earlier at `a += d`).
# The first value wraps `w` in `w -= 9` and again in the last `w++` (after change(7)): the
# unchecked result that `word := w` sees.
SIGNED_COMPOUND_PREFIX = [(9 << 248) | 0x800000, 0x800000, 0, 0xffffff, (1 << 40) | 0xffffff, (1 << 40) | 0x800000,
                          (255 << 24) | 0x800000, (1 << 32) | 0x800000, (255 << 248) | 0x800000,
                          (1 << 256) - 1, 0x80000000, 0x800000fa, 0x808000fa,
                          (1 << 248) | 0x80800000, (0x123 << 88) | (5 << 64) | (128 << 24) | 0x800000,
                          # Bits 41-42 = 1 multiply by bits 43-54 minus 0x800: by zero, by -3 (from
                          # 5), then past the int24 range (Panic(0x11)).
                          (1 << 41) | (0x800 << 43) | 0x800000, (1 << 41) | (0x7fd << 43) | 0x800005,
                          (1 << 41) | (0xfff << 43) | 0x8fffff]
# After change(7), fail(), read(): bit 16 stores t = -5, s = -5, u = -300 (negative members, a
# narrower signed right-hand side); bit 17 puts t near type(int24).max, so `+= d` overflows for
# d > 100 (Panic(0x11)); bit 18 wraps u in an unchecked block; k = x % length visits every cell.
# Bits 19-20 = 1 run the `*=` block: t = -5 times -3 times -5, then t near the maximum times 2.
SIGNED_STRUCT_COMPOUND_PREFIX = [(1 << 16) | (128 << 8) | 1, (1 << 16) | (128 << 8) | 2,
                                 (1 << 16) | (127 << 24) | (130 << 8) | 3,
                                 (1 << 16) | (1 << 18) | (128 << 8) | 4, (1 << 17) | (127 << 8) | 5,
                                 (1 << 17) | (255 << 8) | 6, (1 << 16) | (1 << 17) | (128 << 8) | 7,
                                 (255 << 8) | 8, (1 << 16) | 9, (1 << 256) - 1,
                                 (1 << 19) | (1 << 16) | (125 << 8) | 1,
                                 (1 << 19) | (1 << 17) | (130 << 8) | 2]
# Covers negative/positive/min/max writes across int8..int256, 2-key nested mappings,
# checked +=/-=/*= overflows (incl. int248.min * int248.min wrapping mod 2^256 to 0),
# prefix/postfix ++/-- on negative slots, unchecked wrapping, delete, inner-mapping alias,
# narrow signed UDVT leaf, and read-only mode.
SIGNED_MAPPING_VALUES_PREFIX = [
    (0xff << 16) | (0x800105 << 24) | (1 << 51), (0x80 << 16) | (0x800000 << 24) | (0xf << 48),
    (0x7f << 16) | (5 << 24), (1 << 3) | (0xff << 16) | (1 << 51),
    1 | (1 << 16) | (257 << 24), 1 | (1 << 3) | (0xff << 16) | (255 << 24),
    2 | (2 << 16), 2 | (1 << 3) | (0xfd << 16), 2 | (1 << 24),
    (1 << 3) | (0xff << 16) | (1 << 51), 3 | (1 << 3),
    4 | (1 << 3) | (1 << 24), 4 | (1 << 3) | (0x7f << 16), 5 | (1 << 3), 6 | (0xfffd << 16), 7]
# Bit 64 skips the writes; bit 65 scales the written values into each member's top byte (the
# maxima, the minima and mid-range values, read back on the same call).
SIGNED_STRUCT_MEMBER_READ_PREFIX = [0, 128 | (0xffff << 8) | (0xff << 24) | (0xffffffff << 32),
                                    128 | (32763 << 8) | (123 << 24) | (5 << 32),
                                    (1 << 65) | 128 | (0xffff << 8) | (0xff << 24) | (0xffffffff << 32),
                                    (1 << 65) | 129,
                                    (1 << 65) | 130 | (12345 << 8) | (77 << 24) | (123456789 << 32),
                                    (1 << 64) | 2, 1 << 64, (1 << 64) | 1, (1 << 256) - 1]
# int8 / int24 / int128 at their minimum (0) and maximum (2^256 - 1), at -1 / -5 / -2 with a
# nonzero address, just above zero (1 / 1 / 1), and a single high bit (int128 at its minimum).
PACKED_SIGNED_INT_PREFIX = [0, (1 << 256) - 1,
                            127 | (8388603 << 8) | ((2 ** 127 - 2) << 32) | (0xdead << 160),
                            129 | (8388609 << 8) | ((2 ** 127 + 1) << 32), 1 << 255]
# Every `next % 4` arm of the signed custom-error fixture: in-range and overflowing
# int104 downcasts on both sides (the int256 argument is negative for high words), and
# int8 / int104 / int24 truncations at both ends of each width.
SIGNED_CUSTOM_ERROR_PREFIX = [0, 1, 2, 3, 5, 2**103 - 3, 2**103 + 1, 2**256 - 3,
                              2**256 - 2**103 + 1, 2**256 - 2**103 - 3, 2**255 + 1,
                              0x7e, 0x82, 2**256 - 2, (2**103 << 8) | 0x7e,
                              ((2**103 - 1) << 8) | 0x82, (0x800000 << 112) | 2,
                              (0x7fffff << 112) | 6, 2**256 - 1, 2**255 + 3]

# Words whose int128 / int64 truncations hit both ends of each range, -1, -2, zero and small
# positives, with dirty bits above bit 128 / 64; 20 reverts at the message-less `require`.
SIGNED_NARROW_VALUE_PREFIX = [0, 1, 2, 20, 21, 2**127 - 1, 2**127, 2**128 - 1, 2**128, 2**255,
                              2**256 - 1, 2**256 - 2, 2**63, 2**63 - 1, 2**64 - 1, 2**64,
                              (1 << 200) | 5, (0xabcdef << 128) | (2**127 + 7),
                              (0x1234 << 64) | (2**63 + 9), 3 * 2**127 + 3]

STORAGE_STRING_MEMBER_PREFIX = [0, 1, 2, 255, 256, 257, (0xab << 200) | (0x1234 << 136) | (0xff << 8) | 3,
                                (1 << 255) | (1 << 136) | 4, (1 << 256) - 1, (1 << 256) - 2]


def canonical_observations(observations):
    """Slot order is not observable; retain every key/value and ordered event."""
    result = {}
    for route, rows in observations.items():
        result[route] = []
        for row in rows:
            touched, storage = validate_observation(row)
            result[route].append({**row,
                'touched': [list(key) for key in sorted(touched)],
                'storage': [[*key, storage[key]] for key in sorted(storage)]})
    return result


# Every `x % 8` arm of YulMcopySequence (0-5 copy, 6-7 store only), with small words and
# high-bit words whose bytes differ across each copy boundary.
SYNTHETIC_STORAGE_PREFIX = [0, 1, 2, 3, 6, 13, 0xff, 0x100, 0x1ff, 0xff00, 2 ** 160 - 1, 2 ** 160,
                            2 ** 255, 2 ** 255 + 0x100, 2 ** 256 - 1]
YUL_MCOPY_PREFIX = [8, 9, 10, 11, 12, 13, 14, 15, 2 ** 255 + 8, 2 ** 255 + 1, 2 ** 256 - 6,
                    2 ** 255 + 3, 2 ** 256 - 4, 2 ** 255 + 5, 2 ** 256 - 1,
                    0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20 * 8 + 1,
                    0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20 * 8 + 2,
                    0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20 * 8 + 5]

# Every `x % 8` arm of YulBufferMcopySequence (0-7), with distinct-byte and high-bit words.
_DISTINCT_WORD = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20
YUL_BUFFER_MCOPY_PREFIX = [
    8, 9, 10, 11, 12, 13, 14, 15,
    (_DISTINCT_WORD & ~7) | 0,
    (_DISTINCT_WORD & ~7) | 1,
    (_DISTINCT_WORD & ~7) | 2,
    (_DISTINCT_WORD & ~7) | 3,
    (_DISTINCT_WORD & ~7) | 4,
    (_DISTINCT_WORD & ~7) | 5,
    (_DISTINCT_WORD & ~7) | 6,
    (_DISTINCT_WORD & ~7) | 7,
    2 ** 256 - 1,
]


def _encode_pack_and_slice_args(
    len_a: int, words_a: tuple[int, ...], len_b: int, words_b: tuple[int, ...], mode: int
) -> list[int]:
    off_a = 96
    off_b = off_a + 32 * (1 + len(words_a))
    return [off_a, off_b, mode, len_a, *words_a, len_b, *words_b]


def _check_pipeline_routes(root: Path, output: Path, name: str, calls, seed_storage=None) -> dict:
    """Replay `calls` (signature, raw argument words) on solc 0.8.34 and 0.8.38,
    via-IR and legacy, each against a model imported with that pipeline (the
    fixture's Model.lean with `viaIR := false` for legacy), as A/B/C with no
    divergence allowed. Returns the transactions, deployed address, solc codes
    and the per-pipeline drivers and Verity codes for fixture-specific controls."""
    sub = output / 'pipeline-routes'
    sub.mkdir(parents=True, exist_ok=True)
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    template = (root / f'Contracts/SolidityImportSmoke/{name}Model.lean').read_text()
    (sub / 'Sequence.sol').write_text(source_text)
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{name}.sol"'
    drivers = {True: sub / 'DriverViaIR.lean', False: sub / 'DriverLegacy.lean'}
    drivers[True].write_text(template.replace(anchor, f'from "{sub}" entry "Sequence.sol"'))
    drivers[False].write_text(template.replace(anchor, f'from "{sub}" entry "Sequence.sol"')
                              .replace('viaIR := true', 'viaIR := false'))
    names = ['change(uint256)', 'fail()', 'read()']
    names += [sig for sig in dict.fromkeys(sig for sig, _ in calls) if sig not in names]
    solc_0834 = root / '.lake/solidity-import/solc-0.8.34'
    solc_0838 = root / '.lake/solidity-import/solc-0.8.38'
    targets = [('0.8.34-via-ir', solc_0834, '0.8.34', 'osaka', True),
               ('0.8.34-legacy', solc_0834, '0.8.34', 'osaka', False),
               ('0.8.38-via-ir', solc_0838, '0.8.38', 'cancun', True),
               ('0.8.38-legacy', solc_0838, '0.8.38', 'cancun', False)]
    codes, method_ids = {}, None
    for label, solc_bin, version, evm_ver, via_ir in targets:
        text = source_text.replace('pragma solidity 0.8.34;', f'pragma solidity {version};', 1)
        evm = solc_compile({
            'language': 'Solidity', 'sources': {'Sequence.sol': {'content': text}},
            'settings': {'evmVersion': evm_ver, 'viaIR': via_ir,
                         'optimizer': {'enabled': True, 'runs': 466},
                         'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}},
        }, sub, sub / f"solc-{label.replace('.', '_')}", solc=solc_bin)['contracts']['Sequence.sol']['SequenceFixture']['evm']
        codes[label] = '0x' + evm['bytecode']['object']
        if method_ids is None:
            method_ids = evm['methodIdentifiers']
        elif evm['methodIdentifiers'] != method_ids:
            raise RuntimeError(f'{name} {label}: selectors differ')
    write_json(sub / 'selectors.json', [int(method_ids[sig], 16) for sig in names])
    verity = {}
    for via_ir, driver in drivers.items():
        tag = 'via-ir' if via_ir else 'legacy'
        command(['lake', 'env', 'lean', '--run', driver, 'compile', sub / 'selectors.json',
                 sub / f'model-{tag}.yul'], timeout=1800, log=sub / f'compile-model-{tag}.log')
        compiled = solc_compile({
            'language': 'Yul',
            'sources': {'Model.yul': {'content': (sub / f'model-{tag}.yul').read_text()}},
            'settings': {'evmVersion': 'cancun', 'optimizer': {'enabled': True, 'runs': 466},
                         'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
        }, sub, sub / f'compiled-{tag}', solc=solc_0834)
        verity[via_ir] = '0x' + next(iter(compiled['contracts']['Model.yul'].values()))['evm']['bytecode']['object']
    with Anvil(sub / 'addr-probe') as probe:
        senders = probe.rpc('eth_accounts')[:2]
        deployed = probe.transact({'from': senders[0], 'data': codes['0.8.34-via-ir'], 'gas': hex(10_000_000)})
        contract_addr = deployed['receipt']['contractAddress']
        initial = seed_storage(probe, contract_addr, senders) if seed_storage is not None else ()
    sequence = list(calls) + [('read()', []), ('fail()', [])]
    txs = [{'id': f'{name}-{idx}', 'function': sig.partition('(')[0],
            'sender': senders[idx % len(senders)], 'target': contract_addr, 'value': '0x0',
            'timestamp': 1_000_000_001 + idx, 'blockNumber': 2 + idx, 'args': words,
            'data': _call_calldata(method_ids[sig], words)} for idx, (sig, words) in enumerate(sequence)]
    reports = {}
    for label, _, _, _, via_ir in targets:
        run_dir = sub / f'abc-{label}'
        report = replay_three_routes(txs, {
            'source': EVMAdapter(run_dir / 'source', [codes[label]], initial_storage=initial),
            'model': DenoteAdapter(run_dir / 'model', drivers[via_ir], contract_addr, initial_storage=initial),
            'compiled': EVMAdapter(run_dir / 'compiled', [verity[via_ir]], initial_storage=initial),
        })
        write_json(run_dir / 'report.json', report)
        if report['divergences']:
            raise RuntimeError(f'{name} {label} A/B/C diverged: {report["divergences"][0]}')
        reports[label] = report
    return {'sub': sub, 'txs': txs, 'codes': codes, 'drivers': drivers, 'verity': verity,
            'address': contract_addr, 'reports': reports}


def _check_calldata_bytes_wrapped_offset_routes(root: Path, output: Path) -> None:
    """Signed-tail calldata `bytes` at every offset boundary (no issue: the PR is
    the record). Beyond agreement on all four pipelines: via-IR and legacy solc
    must split on some transaction (the wrapped pointer), and the negative
    control, via-IR solc against the legacy-imported model, must diverge."""
    from .check_stateful import _calldata_bytes_wrapped_offset_calls
    run = _check_pipeline_routes(root, output, 'CalldataBytesWrappedOffsetSequence',
                                 _calldata_bytes_wrapped_offset_calls())
    observed = {label: [(o['status'], o.get('data')) for o in r['observations']['source']]
                for label, r in run['reports'].items()}
    split = [i for i, (a, b) in enumerate(zip(observed['0.8.34-via-ir'], observed['0.8.34-legacy'])) if a != b]
    if not split:
        raise RuntimeError('calldata-bytes-wrapped-offset: via-IR and legacy solc never split')
    if observed['0.8.34-via-ir'] != observed['0.8.38-via-ir'] or observed['0.8.34-legacy'] != observed['0.8.38-legacy']:
        raise RuntimeError('calldata-bytes-wrapped-offset: solc 0.8.34 and 0.8.38 differ')
    write_json(run['sub'] / 'via-ir-legacy-split.json', split)
    neg_dir = run['sub'] / 'negative-legacy-model-vs-via-ir'
    neg_report = replay_three_routes([run['txs'][i] for i in split[:4]], {
        'source': EVMAdapter(neg_dir / 'source', [run['codes']['0.8.34-via-ir']]),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][False], run['address']),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][False]]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('calldata-bytes-wrapped-offset negative control did not diverge')


def _check_struct_param_fields_routes(root: Path, output: Path) -> None:
    """Root static/dynamic struct and `S[]` parameters with UDVT, signed,
    `bytesN`, `enum`, and `bytes`/`string` fields (#2841) on all four pipelines
    (`_check_pipeline_routes`), plus a negative control."""
    from .check_stateful import _struct_param_fields_calls
    name = 'StructParamFieldsSequence'
    run = _check_pipeline_routes(root, output, name, _struct_param_fields_calls())
    for label, report in run['reports'].items():
        statuses = {obs['status'] for obs in report['observations']['source']}
        if statuses != {'ok', 'revert'}:
            raise RuntimeError(f'struct-param-fields {label}: expected successes and reverts, got {statuses}')
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    wrong = source_text.replace('return Fee24.unwrap(c.fee);', 'return Fee24.unwrap(c.fee) + 1;', 1)
    if wrong == source_text:
        raise RuntimeError('struct-param-fields negative control anchor missing')
    wrong_code = '0x' + solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': wrong}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, run['sub'], run['sub'] / 'solc-negative', solc=root / '.lake/solidity-import/solc-0.8.34'
    )['contracts']['Sequence.sol']['SequenceFixture']['evm']['bytecode']['object']
    neg_dir = run['sub'] / 'negative-static-fee'
    neg_report = replay_three_routes([tx for tx in run['txs'] if tx['function'] == 'readStaticCalldataFee'][:4], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code]),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][True], run['address']),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][True]]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('struct-param-fields negative control did not diverge')


def _check_struct_bytes_array_routes(root: Path, output: Path) -> None:
    """Root arrays of dynamic structs (#2841) on all four pipelines
    (`_check_pipeline_routes`), then a negative control: a source whose `nodeAt`
    digest differs must diverge from the imported model."""
    from .check_stateful import _struct_bytes_array_param_calls
    name = 'StructBytesArrayParamSequence'
    run = _check_pipeline_routes(root, output, name, _struct_bytes_array_param_calls())
    for label, report in run['reports'].items():
        statuses = {obs['status'] for obs in report['observations']['source']}
        if statuses != {'ok', 'revert'}:
            raise RuntimeError(f'struct-bytes-array {label}: expected successes and reverts, got {statuses}')
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    wrong = source_text.replace('abi.encodePacked(parent, tag, size, h)', 'abi.encodePacked(parent, tag, size + 1, h)', 1)
    if wrong == source_text:
        raise RuntimeError('struct-bytes-array negative control anchor missing')
    wrong_code = '0x' + solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': wrong}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, run['sub'], run['sub'] / 'solc-negative', solc=root / '.lake/solidity-import/solc-0.8.34'
    )['contracts']['Sequence.sol']['SequenceFixture']['evm']['bytecode']['object']
    neg_dir = run['sub'] / 'negative-nodeAt-digest'
    neg_report = replay_three_routes([tx for tx in run['txs'] if tx['function'] == 'nodeAt'][:4], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code]),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][True], run['address']),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][True]]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('struct-bytes-array negative control did not diverge')


def _check_bytes_concat_rebind_encode_call_routes(root: Path, output: Path) -> None:
    """Root `bytes.concat` returns, tuple assignment into a `new bytes(n)` local
    and `abi.encodeCall` with a static struct beside `bytes` / `string` on all
    four pipelines (`_check_pipeline_routes`): every root must succeed and
    revert somewhere on every pipeline (`concatWord` and the struct-beside-literal
    call never revert, so they only need to succeed), then a negative control: a
    source whose `concatWords` drops its trailing `tag` word must diverge from the
    imported model."""
    from .check_stateful import _bytes_concat_rebind_encode_call_calls
    name = 'BytesConcatRebindEncodeCallSequence'
    run = _check_pipeline_routes(root, output, name, _bytes_concat_rebind_encode_call_calls())
    always_ok = {'concatWord', 'concatWords', 'concatHead', 'encodeStructBesideLiteral', 'read'}
    for label, report in run['reports'].items():
        seen = {}
        for tx, obs in zip(run['txs'], report['observations']['source']):
            seen.setdefault(tx['function'], set()).add(obs['status'])
        for function, statuses in seen.items():
            wanted = {'ok'} if function in always_ok else {'revert'} if function == 'fail' else {'ok', 'revert'}
            if statuses != wanted:
                raise RuntimeError(f'bytes-concat-rebind-encode-call {label}: {function} '
                                   f'expected {sorted(wanted)}, got {sorted(statuses)}')
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    wrong = source_text.replace('bytes.concat(bytes4(tag), bytes32(x), tag)', 'bytes.concat(bytes4(tag), bytes32(x))', 1)
    if wrong == source_text:
        raise RuntimeError('bytes-concat-rebind-encode-call negative control anchor missing')
    wrong_code = '0x' + solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': wrong}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, run['sub'], run['sub'] / 'solc-negative', solc=root / '.lake/solidity-import/solc-0.8.34'
    )['contracts']['Sequence.sol']['SequenceFixture']['evm']['bytecode']['object']
    neg_dir = run['sub'] / 'negative-concatWords-tag'
    neg_report = replay_three_routes([tx for tx in run['txs'] if tx['function'] == 'concatWords'][:4], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code]),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][True], run['address']),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][True]]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('bytes-concat-rebind-encode-call negative control did not diverge')



def _check_signed_mapping_values_routes(root: Path, output: Path) -> None:
    """1- and 2-key narrow/full signed mapping values across 0.8.34 and 0.8.38 (via-IR and
    legacy) with seeded dirty upper slot bits, public getters, compound updates, inc/dec,
    delete, rollback, explicit upper-bit preservation checks, and a negative control."""
    name = 'SignedMappingValuesSequence'
    tracked = {}
    neg2 = (1 << 256) - 2
    neg7 = (1 << 256) - 7
    def seed(probe, addr, _senders):
        def mslot(base, key):
            return int(probe.rpc('web3_sha3', '0x' + format(key, '064x') + format(base, '064x')), 16)
        s_t1, s_t2 = mslot(0, 1), mslot(0, 2)
        s_m5, s_m6 = mslot(1, 5), mslot(1, 6)
        s_h7, s_w9 = mslot(2, neg7), mslot(3, 9)
        s_n1 = mslot(mslot(5, 1), neg2)
        tracked.update(t1=format(s_t1, '064x'), m5=format(s_m5, '064x'),
                       w9=format(s_w9, '064x'), n1=format(s_n1, '064x'))
        rows = [(s_t1, (0xab << 248) | (0x1234 << 8) | 0xff), (s_t2, (0xcd << 248) | (0x5678 << 8) | 0x7f),
                (s_m5, (0xef << 248) | 0x800000), (s_m6, (0xde << 248) | 0x000005),
                (s_h7, (0xbe << 248) | (1 << 127)), (s_w9, (0xab << 248) | ((1 << 247) - 1)),
                (s_n1, (0x99 << 248) | ((1 << 128) - 1))]
        return [[addr, '0x' + format(s, '064x'), '0x' + format(v, '064x')] for s, v in rows]
    calls = [('tinySigned(uint8)', [1]), ('tinySigned(uint8)', [3]), ('mediumSigned(uint24)', [5]),
             ('mediumSigned(uint24)', [6]), ('halfSigned(int16)', [neg7]), ('wideSigned(uint256)', [9]),
             ('fullSigned(uint256)', [1]), ('nestedSigned(uint8,int16)', [1, neg2]),
             ('change(uint256)', [7]), ('fail()', []), ('tinySigned(uint8)', [1]),
             *[('change(uint256)', [v]) for v in SIGNED_MAPPING_VALUES_PREFIX],
             ('tinySigned(uint8)', [1]), ('tinySigned(uint8)', [2]), ('fullSigned(uint256)', [1]),
             ('nestedSigned(uint8,int16)', [1, neg2]), ('change(uint256)', [5]),
             ('tinySigned(uint8)', [1]), ('wideSigned(uint256)', [9])]
    run = _check_pipeline_routes(root, output, name, calls, seed_storage=seed)
    want_neg1 = '0x' + 'f' * 64
    del_idx = len(calls) - 3
    for label, report in run['reports'].items():
        obs = report['observations']['source']
        if obs[0]['data'] != want_neg1 or int(obs[1]['data'], 16) != 0 or int(obs[3]['data'], 16) != 5:
            raise RuntimeError(f'signed-mapping-values {label}: getter sign-extension mismatch')
        if obs[7]['data'] != want_neg1 or int(obs[6]['data'], 16) != 0 or int(obs[del_idx - 2]['data'], 16) != 21:
            raise RuntimeError(f'signed-mapping-values {label}: nested/fullSigned getter mismatch')
        if obs[9]['status'] != 'revert' or obs[10]['data'] != want_neg1:
            raise RuntimeError(f'signed-mapping-values {label}: fail() did not roll back tinySigned[1]')
        last_slots = {slot.lower().removeprefix('0x'): int(val, 16) for _, slot, val in obs[del_idx]['storage']}
        if (last_slots[tracked['t1']] >> 8) != ((0xab << 240) | 0x1234) or (last_slots[tracked['t1']] & 0xff) != 0:
            raise RuntimeError(f'signed-mapping-values {label}: delete clobbered upper bits of tinySigned[1]')
        if (last_slots[tracked['w9']] >> 248) != 0xab or (last_slots[tracked['w9']] & ((1 << 248) - 1)) != 0:
            raise RuntimeError(f'signed-mapping-values {label}: delete clobbered upper bits of wideSigned[9]')
        if (last_slots[tracked['n1']] >> 128) != (0x99 << 120):
            raise RuntimeError(f'signed-mapping-values {label}: upper bits of nestedSigned[1][-2] changed')
        if any(obs[i]['status'] != 'revert' for i in (11 + 4, 11 + 6, 11 + 8)):
            raise RuntimeError(f'signed-mapping-values {label}: expected checked overflow revert')
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    wrong = source_text.replace('int256(tinySigned[1]) * 17', 'int256(uint256(uint8(tinySigned[1]))) * 17', 1)
    if wrong == source_text:
        raise RuntimeError('signed-mapping-values negative control anchor missing')
    wrong_code = '0x' + solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': wrong}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, run['sub'], run['sub'] / 'solc-negative', solc=root / '.lake/solidity-import/solc-0.8.34'
    )['contracts']['Sequence.sol']['SequenceFixture']['evm']['bytecode']['object']
    neg_dir = run['sub'] / 'negative-sign-extend'
    neg_seed = [[run['address'], '0x' + tracked['t1'], '0x' + format((0xab << 248) | 0xff, '064x')]]
    neg_report = replay_three_routes([run['txs'][8]], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code], initial_storage=neg_seed),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][True], run['address'], initial_storage=neg_seed),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][True]], initial_storage=neg_seed),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('signed-mapping-values negative control did not diverge')


def _check_memory_struct_array_signed_routes(root: Path, output: Path) -> None:
    """`S[] memory` of structs with signed members (#3112's scalar member kinds) on
    all four pipelines (`_check_pipeline_routes`): every root must succeed and revert
    somewhere on every pipeline (`aliasCells`, `narrowCell` and `loadCell` never
    revert), then a negative control: a source whose helper returns `c.v` instead of
    `-c.v` must diverge from the imported model."""
    from .check_stateful import _memory_struct_array_signed_calls
    name = 'MemoryStructArraySignedSequence'
    run = _check_pipeline_routes(root, output, name, _memory_struct_array_signed_calls())
    always_ok = {'aliasCells', 'narrowCell', 'loadCell', 'read'}
    for label, report in run['reports'].items():
        seen = {}
        for tx, obs in zip(run['txs'], report['observations']['source']):
            seen.setdefault(tx['function'], set()).add(obs['status'])
        for function, statuses in seen.items():
            wanted = {'ok'} if function in always_ok else {'revert'} if function == 'fail' else {'ok', 'revert'}
            if statuses != wanted:
                raise RuntimeError(f'memory-struct-array-signed {label}: {function} '
                                   f'expected {sorted(wanted)}, got {sorted(statuses)}')
    source_text = (root / f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    wrong = source_text.replace('return -c.v;', 'return c.v;', 1)
    if wrong == source_text:
        raise RuntimeError('memory-struct-array-signed negative control anchor missing')
    wrong_code = '0x' + solc_compile({
        'language': 'Solidity', 'sources': {'Sequence.sol': {'content': wrong}},
        'settings': {'evmVersion': 'osaka', 'viaIR': True, 'optimizer': {'enabled': True, 'runs': 466},
                     'outputSelection': {'*': {'*': ['evm.bytecode.object']}}},
    }, run['sub'], run['sub'] / 'solc-negative', solc=root / '.lake/solidity-import/solc-0.8.34'
    )['contracts']['Sequence.sol']['SequenceFixture']['evm']['bytecode']['object']
    neg_dir = run['sub'] / 'negative-negCell-sign'
    neg_report = replay_three_routes([tx for tx in run['txs'] if tx['function'] == 'negCell'][:4], {
        'source': EVMAdapter(neg_dir / 'source', [wrong_code]),
        'model': DenoteAdapter(neg_dir / 'model', run['drivers'][True], run['address']),
        'compiled': EVMAdapter(neg_dir / 'compiled', [run['verity'][True]]),
    })
    write_json(neg_dir / 'report.json', neg_report)
    if not neg_report['divergences']:
        raise RuntimeError('memory-struct-array-signed negative control did not diverge')

def _check_struct_array_routes(root: Path, output: Path) -> None:
    """Root `S[]` arrays of flat structs (#2708) on all four pipelines
    (`_check_pipeline_routes`), beside the via-IR metamorphic variants: the
    element copies into storage (`kept = items[i]`, `keptList.push(items[i])`)
    must succeed, write storage, and revert on some inputs on every pipeline."""
    from .check_stateful import _struct_array_param_calls
    run = _check_pipeline_routes(root, output, 'StructArrayParamSequence', _struct_array_param_calls())
    copies = ('keepCalldata', 'keepMemory', 'appendCalldata', 'appendMemory')
    for label, report in run['reports'].items():
        rows = [(tx['function'], obs) for tx, obs in zip(run['txs'], report['observations']['source'])]
        statuses = {obs['status'] for fn, obs in rows if fn in copies}
        if statuses != {'ok', 'revert'}:
            raise RuntimeError(f'struct-array storage copies {label}: expected successes and reverts, got {statuses}')
        if not any(obs['touched'] for fn, obs in rows if fn in copies and obs['status'] == 'ok'):
            raise RuntimeError(f'struct-array storage copies {label}: no storage write observed')


def _check_yul_buffer_mcopy_routes(root: Path, output: Path) -> None:
    """Verify buffer-to-buffer Yul `mcopy` (#2804) on Cancun across Denote (`viaIR`
    and `legacy`), pinned `solc` (`cancun`, `viaIR` and `legacy`), and Verity Yul."""
    sub = output / 'cancun-routes'
    sub.mkdir(parents=True, exist_ok=True)
    fixture_path = root / 'Contracts/SolidityImportSmoke/YulBufferMcopySequence.sol'
    template = (root / 'Contracts/SolidityImportSmoke/YulBufferMcopySequenceModel.lean').read_text()
    source_text = fixture_path.read_text()
    sub_sol = sub / 'Sequence.sol'
    sub_sol.write_text(source_text)
    anchor = 'from "Contracts/SolidityImportSmoke" entry "YulBufferMcopySequence.sol"'
    driver_via_ir = sub / 'DriverViaIR.lean'
    driver_legacy = sub / 'DriverLegacy.lean'
    driver_via_ir.write_text(template.replace(anchor, f'from "{sub}" entry "Sequence.sol"'))
    driver_legacy.write_text(
        template.replace(anchor, f'from "{sub}" entry "Sequence.sol"')
        .replace('viaIR := true', 'viaIR := false')
    )
    names = [
        'change(uint256)',
        'fail()',
        'read()',
        'packAndSlice(bytes,bytes,uint256)',
    ]
    via_ir = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source_text}},
        'settings': {
            'evmVersion': 'cancun',
            'viaIR': True,
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
        },
    }, sub, sub / 'solc-via-ir', solc=SOLC)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    legacy = solc_compile({
        'language': 'Solidity',
        'sources': {'Sequence.sol': {'content': source_text}},
        'settings': {
            'evmVersion': 'cancun',
            'viaIR': False,
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}},
        },
    }, sub, sub / 'solc-legacy', solc=SOLC)['contracts']['Sequence.sol']['SequenceFixture']['evm']
    selectors = [int(via_ir['methodIdentifiers'][name], 16) for name in names]
    write_json(sub / 'selectors.json', selectors)
    command(['lake', 'env', 'lean', '--run', driver_via_ir, 'compile',
             sub / 'selectors.json', sub / 'model.yul'],
            timeout=900, log=sub / 'compile-model.log')
    compiled = solc_compile({
        'language': 'Yul',
        'sources': {'Model.yul': {'content': (sub / 'model.yul').read_text()}},
        'settings': {
            'evmVersion': 'cancun',
            'optimizer': {'enabled': True, 'runs': 466},
            'outputSelection': {'*': {'*': ['evm.bytecode.object']}},
        },
    }, sub, sub / 'compiled', solc=SOLC)
    verity_code = '0x' + next(iter(compiled['contracts']['Model.yul'].values()))['evm']['bytecode']['object']
    via_ir_code = '0x' + via_ir['bytecode']['object']
    legacy_code = '0x' + legacy['bytecode']['object']

    with Anvil(sub / 'addr-probe') as probe:
        senders = probe.rpc('eth_accounts')[:2]
        deployed = probe.transact({'from': senders[0], 'data': via_ir_code, 'gas': hex(10_000_000)})
        contract_addr = deployed['receipt']['contractAddress']

    w_31 = (_DISTINCT_WORD & ~0xff,)
    w_32 = (_DISTINCT_WORD,)
    w_33 = (_DISTINCT_WORD, 0xa5 << 248)
    sel = via_ir['methodIdentifiers']
    calls: list[tuple[str, list[int]]] = [
        *(('change(uint256)', [v]) for v in YUL_BUFFER_MCOPY_PREFIX),
        ('packAndSlice(bytes,bytes,uint256)', _encode_pack_and_slice_args(0, (), 0, (), 0x123400)),
        ('packAndSlice(bytes,bytes,uint256)', _encode_pack_and_slice_args(31, w_31, 33, w_33, 0xabcd00)),
        ('packAndSlice(bytes,bytes,uint256)', _encode_pack_and_slice_args(32, w_32, 31, w_31, 1)),
        ('packAndSlice(bytes,bytes,uint256)', _encode_pack_and_slice_args(33, w_33, 32, w_32, 2)),
        ('packAndSlice(bytes,bytes,uint256)', _encode_pack_and_slice_args(31, w_31, 33, w_33, 3)),
        ('fail()', []),
        ('read()', []),
    ]
    txs = []
    for idx, (sig, args) in enumerate(calls):
        txs.append({
            'id': f'buffer-mcopy-{idx}',
            'function': sig.partition('(')[0],
            'sender': senders[idx % len(senders)],
            'target': contract_addr,
            'value': '0x0',
            'timestamp': 1_000_000_001 + idx,
            'blockNumber': 2 + idx,
            'args': args,
            'data': _call_calldata(sel[sig], args),
        })

    for label, solc_code, drv in (
        ('cancun-via-ir', via_ir_code, driver_via_ir),
        ('cancun-legacy', legacy_code, driver_legacy),
    ):
        run_dir = sub / f'abc-{label}'
        adapters = {
            'source': EVMAdapter(run_dir / 'source', [solc_code]),
            'model': DenoteAdapter(run_dir / 'model', drv, contract_addr),
            'compiled': EVMAdapter(run_dir / 'compiled', [verity_code]),
        }
        report = replay_three_routes(txs, adapters)
        write_json(run_dir / 'report.json', report)
        if report['divergences']:
            raise RuntimeError(f'yul-buffer-mcopy {label} A/B/C diverged: {report["divergences"][0]}')

# One call per Yul revert shape (x % 8 in 0..5) with small arguments, the argument shapes with
# high-bit payload words (selector + argument, two words with `add(x, 1)` near 2^256,
# `mul(x, 3)` wrapping), and calls that store (x % 8 in 6, 7).
YUL_REVERT_MEMORY_PREFIX = [16, 17, 18, 19, 20, 21, 22, 23, 2 ** 255 + 2, 2 ** 255 + 3,
                            2 ** 256 - 5, 2 ** 255 + 4, 2 ** 255 + 5, 2 ** 256 - 1, 2 ** 255 + 6]


def _abi_decode_enum_struct_word(shape, mode=0, tier=0, ident=7, oracle=0xbeef, dirty_id=0, dirty_oracle=0):
    """`change(x)` of AbiDecodeEnumStructSequence: `x % 4` picks the shape, `y = x >> 2` the words."""
    y = ident | dirty_id << 64 | mode << 65 | tier << 68 | dirty_oracle << 71 | oracle << 72
    return (y << 2 | shape) % (1 << 256)


# abi.decode into a flat struct with enum members: every in-range (mode, tier) pair, each enum at
# its count and at 7, a `uint64` and an `address` word one bit too wide, a full-width oracle and id,
# the tuple form (with `Tier.Max`), raw mode words 0..3 and 2^253 (shape 2), a short buffer (shape 3).
ABI_DECODE_ENUM_STRUCT_PREFIX = (
    [_abi_decode_enum_struct_word(0, m, t) for m in range(3) for t in range(5)]
    + [_abi_decode_enum_struct_word(0, mode=3), _abi_decode_enum_struct_word(0, mode=7),
       _abi_decode_enum_struct_word(0, tier=5), _abi_decode_enum_struct_word(0, tier=7),
       _abi_decode_enum_struct_word(0, dirty_id=1), _abi_decode_enum_struct_word(0, dirty_oracle=1),
       _abi_decode_enum_struct_word(0, 2, 4, ident=(1 << 64) - 1, oracle=(1 << 160) - 1),
       _abi_decode_enum_struct_word(1, 2, 4), _abi_decode_enum_struct_word(1, 1, 0),
       _abi_decode_enum_struct_word(1, mode=5), _abi_decode_enum_struct_word(1, tier=6),
       _abi_decode_enum_struct_word(1, dirty_id=1),
       2, 6, 10, 14, (1 << 255) | 2, 3, _abi_decode_enum_struct_word(3, 1, 1), (1 << 256) - 1])


def _enum_flat_struct_word(shape, y):
    """`change(x)` of EnumFlatStructSequence: `x % 6` picks the shape, `y = x // 6` the payload."""
    return (y * 6 + shape) % (1 << 256)


# Memory/flat structs with enum members: every in-range (Kind, Stage) pair in shape 0 (populated and
# zero-default named helper return), out-of-range Kind(3..7) and Stage(5..7) Panic(0x21) casts,
# multi-return _loadRule/_unpackRule (forwarded and promoted, plus out-of-range abi.decode empty
# reverts on kind, stage, and uint64), uninitialized local + enum member writes + delete (shape 2),
# signed int256-to-enum casts (-2, -1, 0..2, 3, 4 in shape 3), unmasked high-word uint256 casts
# (256, 2^255 in shape 4 -> Panic(0x21)), and raw abi.decode words (0..3, 256, 2^255 in shape 5).
ENUM_FLAT_STRUCT_PREFIX = (
    [_enum_flat_struct_word(0, k | (s << 3) | (11 << 24)) for k in range(3) for s in range(5)]
    + [_enum_flat_struct_word(0, 2 | (4 << 3) | (1 << 6) | (19 << 24)),
       _enum_flat_struct_word(0, 3), _enum_flat_struct_word(0, 7),
       _enum_flat_struct_word(0, 5 << 3), _enum_flat_struct_word(0, 7 << 3),
       _enum_flat_struct_word(1, 5 | (1 << 65) | (3 << 68)),
       _enum_flat_struct_word(1, 9 | (2 << 65) | (4 << 68) | (1 << 71)),
       _enum_flat_struct_word(1, 5 | (3 << 65) | (1 << 68)),
       _enum_flat_struct_word(1, 5 | (1 << 65) | (5 << 68)),
       _enum_flat_struct_word(1, 1 << 64),
       _enum_flat_struct_word(2, 0), _enum_flat_struct_word(2, 1),
       _enum_flat_struct_word(2, 2 | (3 << 4)), _enum_flat_struct_word(2, 4 | (4 << 4)),
       _enum_flat_struct_word(2, 8 | (2 << 4)),
       *[_enum_flat_struct_word(3, r) for r in range(7)],
       _enum_flat_struct_word(4, 0), _enum_flat_struct_word(4, 2),
       _enum_flat_struct_word(4, 3), _enum_flat_struct_word(4, 256), _enum_flat_struct_word(4, 1 << 255),
       _enum_flat_struct_word(5, 0), _enum_flat_struct_word(5, 2),
       _enum_flat_struct_word(5, 3), _enum_flat_struct_word(5, 256), _enum_flat_struct_word(5, 1 << 255),
       (1 << 256) - 1])


def _bytes_member_struct_word(shape, y):
    """`change(x)` of BytesMemberStructSequence: `x % 8` picks the shape, `y = x // 8` the payload."""
    return (y * 8 + shape) % (1 << 256)


# Memory structs with `bytes` and `enum` members: all five payload lengths (0, 31, 32, 33, 70) in
# shape 0 (populated and zero-default named helper return) plus out-of-range Kind(4) / Mode(3)
# Panic(0x21) casts; struct aliasing + helper `S memory` param mutation/rebind/wipe + `delete s.m`
# vs `delete s` in shape 1; bidirectional `bytes memory` <-> `s.payload` sharing vs storage copy in
# shape 2; multi-return `(Clause memory, uint256)` + tuple reassignment in shape 3; uninitialized
# `Clause memory` local + out-of-bounds `Panic(0x32)` in shape 4; `abi.decode(bytes memory, (Clause))`
# valid lengths + malformed ordinals/scalars/truncated payload (`0x`) + 2^64 length (`Panic(0x41)`) in
# shape 5; named helper bare `return;` + `bytes.concat` reassignment in shape 6; and
# `abi.encodeWithSignature` in shape 7.
BYTES_MEMBER_STRUCT_PREFIX = (
    [_bytes_member_struct_word(0, 1 | (2 << 3) | (ls << 5) | (9 << 17) | (1 << 25)) for ls in range(5)]
    + [_bytes_member_struct_word(0, 2 | (1 << 3) | (3 << 5) | (1 << 8) | (7 << 17)),
       _bytes_member_struct_word(0, 4),
       _bytes_member_struct_word(0, 3 << 3),
       _bytes_member_struct_word(1, 3 | (5 << 0) | (2 << 6)),
       _bytes_member_struct_word(1, 4 | (9 << 0) | (3 << 6) | (1 << 11)),
       _bytes_member_struct_word(1, 2 | (7 << 0) | (1 << 6) | (1 << 12)),
       _bytes_member_struct_word(1, 3 | (5 << 0) | (1 << 13)),
       _bytes_member_struct_word(1, 3 | (5 << 0) | (1 << 14)),
       _bytes_member_struct_word(1, 3 | (5 << 0) | (1 << 14) | (1 << 15)),
       *[_bytes_member_struct_word(2, ls | (11 << 8) | (1 << 16)) for ls in range(5)],
       *[_bytes_member_struct_word(3, ls | (2 << 8) | (1 << 10) | (1 << 21) | ((ls & 1) << 22)) for ls in range(5)],
       _bytes_member_struct_word(4, 0),
       _bytes_member_struct_word(4, 2),
       _bytes_member_struct_word(4, 1 | (3 << 0)),
       _bytes_member_struct_word(4, 3 | (5 << 4)),
       _bytes_member_struct_word(4, 3 | (60 << 4)),
       *[_bytes_member_struct_word(5, 0 + (ls << 3) * 7) for ls in range(5)],
       *[_bytes_member_struct_word(5, v) for v in range(1, 7)],
       _bytes_member_struct_word(6, 0 | (15 << 1) | (1 << 9) | (3 << 10)),
       _bytes_member_struct_word(6, 1 | (15 << 1)),
       *[_bytes_member_struct_word(7, ls | (3 << 3) | (2 << 5)) for ls in range(5)],
       (1 << 256) - 1])

# Fixture name -> Contracts/SolidityImportSmoke/<contract>.sol. One entry per line,
# sorted, so PRs adding different fixtures do not touch the same line.
FIXTURE_CONTRACTS = {
    'abi-decode-and-verifier': 'AbiDecodeAndVerifierSequence',
    'access-manager-target-role': 'AccessManagerTargetRoleSequence',
    'array-string-params-and-context': 'ArrayStringParamsAndContextSequence',
    'array-write-order': 'FixedArrayWriteOrderSequence',
    'byte-constant-conversions': 'ByteConstantConversionSequence',
    'calldata-bytes-wrapped-offset': 'CalldataBytesWrappedOffsetSequence',
    'bytes': 'StorageBytesSequence',
    'bytes-and-string-storage': 'BytesAndStringStorageSequence',
    'bytes-array-param': 'BytesArrayParamSequence',
    'bytes-member-struct': 'BytesMemberStructSequence',
    'bytes-memory-and-abi-encode-call': 'BytesMemoryAndAbiEncodeCallSequence',
    'bytes-named-return-slice-struct': 'BytesNamedReturnSliceStructSequence',
    'bytes-named-return-stateless': 'BytesNamedReturnStatelessSequence',
    'checkpoints-and-struct-arrays': 'CheckpointsAndStructArraysSequence',
    'constant-arrays': 'ConstantArraySequence',
    'create2-clones-msgdata-deque': 'Create2ClonesMsgDataDequeSequence',
    'custom-error-fixed-bytes': 'CustomErrorFixedBytesSequence',
    'signed-custom-errors': 'SignedCustomErrorSequence',
    'default-locals': 'DefaultLocalSequence',
    'discarded-helper': 'DiscardedHelperSequence',
    'dynamic-array-root-returns': 'DynamicArrayRootReturnSequence',
    'dynamic-array-root-returns-stateless': 'DynamicArrayRootReturnStatelessSequence',
    'dynamic-bytes-and-string-return': 'DynamicBytesAndStringReturnSequence',
    'dynamic-memory-arrays': 'DynamicMemoryArraySequence',
    'dynamic-revert-string': 'DynamicRevertStringSequence',
    'ecdsa-merkle-checkpoints-storage-slot': 'EcdsaMerkleCheckpointsStorageSlotSequence',
    'ecrecover-authorizer-arrays-map': 'EcrecoverAuthorizerArraysMapSequence',
    'empty-array-bytes-calldata': 'EmptyArrayReturnBytesCalldataSequence',
    'empty-revert': 'EmptyRevertSequence',
    'encoded-byte-locals': 'EncodedByteLocalSequence',
    'enumerable-set-map-storage-arrays': 'EnumerableSetMapSequence',
    'erc2981-holders-arrays-msghash': 'ERC2981HoldersArraysMsgHashSequence',
    'event-nested-mapping-read': 'EventNestedMappingReadSequence',
    'exp-and-bitwise-shifts': 'ExpAndBitwiseShiftSequence',
    'fixed-arrays': 'MappingFixedArraySequence',
    'fixed-bytes-conversions': 'FixedBytesConversionSequence',
    'fixed-bytes-widths': 'FixedBytesWidthSequence',
    'fixed-memory-arrays': 'FixedMemoryArraySequence',
    'fn-ptr-struct-delete-modifier': 'FnPtrStructDeleteModifierSequence',
    'governor-slice-proposer-delay': 'GovernorSliceProposerDelaySequence',
    'helper-effects': 'HelperEffectSequence',
    'helper-loops': 'HelperLoopSequence',
    'helper-name-independence': 'HelperNameIndependenceSequence',
    'if-else': 'IfElseSequence',
    'imported-event': 'ImportedEventSequence',
    'inheritance': 'InheritanceSequence',
    'inline-array-literals': 'InlineArrayLiteralSequence',
    'int256-contract-types': 'Int256ContractTypeSequence',
    'invariant-for': 'InvariantForSequence',
    'local-writes': 'LocalWriteSequence',
    'mapping': 'MappingSequence',
    'merkle-and-nonces': 'MerkleAndNoncesSequence',
    'modifier-unchecked-compound': 'ModifierUncheckedCompoundSequence',
    'modulo': 'ModuloSequence',
    'msg-data-and-enum': 'MsgDataAndEnumSequence',
    'msg-sig': 'MsgSigSequence',
    'multiproof-mapping-keys-verifiers': 'MultiProofMappingKeysVerifiersSequence',
    'named-helper-returns': 'NamedHelperReturnSequence',
    'named-string-return': 'NamedStringReturnSequence',
    'narrow-event': 'NarrowEventSequence',
    'narrow-for-counters': 'NarrowForCounterSequence',
    'call-arg-side-effects': 'CallArgSideEffectSequence',
    'predeclared-for-counters': 'PredeclaredForCounterSequence',
    'storage-array-length-bound': 'StorageArrayLengthBoundSequence',
    'helper-loop-break': 'HelperLoopBreakSequence',
    'helper-loop-return': 'HelperLoopReturnSequence',
    'for-loop-stride': 'ForLoopStrideSequence',
    'struct-param-slot': 'StorageStructParamSlotSequence',
    'numeric-literals': 'NumericLiteralSequence',
    'overload-const-error-cond-tuple-tload': 'OverloadConstErrorCondTupleTloadSequence',
    'packed': 'StorageSequence',
    'packed-member-writes': 'PackedMemberWriteSequence',
    'packed-signed-int': 'PackedSignedIntSequence',
    'packed-struct-mapping-ternary-tuple': 'PackedStructMappingAndTernaryTupleSequence',
    'public-getters-and-builtins': 'PublicGettersAndBuiltinsSequence',
    'short-circuit': 'ShortCircuitSequence',
    'signed-compound-assignment': 'SignedCompoundAssignmentSequence',
    'signed-mapping-values': 'SignedMappingValuesSequence',
    'signed-modulo': 'SignedModuloSequence',
    'signed-struct-compound': 'SignedStructCompoundSequence',
    'signed-struct-member-read': 'SignedStructMemberReadSequence',
    'signed-narrow-values': 'SignedNarrowValueSequence',
    'solc-0810': 'Solc0810Sequence',
    'storage-string-members': 'StorageStringMemberSequence',
    'nested-memory-struct-return': 'NestedMemoryStructReturnSequence',
    'struct-memory-array-helpers': 'StructMemoryArrayHelperSequence',
    'string-bytes-mappings-uri-storage-strings': 'StringBytesMappingsUriStorageStringsSequence',
    'string-event-param': 'StringEventParamSequence',
    'strings-hex-arrays-bitmaps': 'StringsHexArraysBitmapsSequence',
    'struct-array-param': 'StructArrayParamSequence',
    'struct-bytes-array-param': 'StructBytesArrayParamSequence',
    'struct-param-fields': 'StructParamFieldsSequence',
    'bytes-concat-rebind-encode-call': 'BytesConcatRebindEncodeCallSequence',
    'memory-struct-array-signed': 'MemoryStructArraySignedSequence',
    'struct-fixed-array-and-fixed-return': 'StructFixedArrayAndFixedReturnSequence',
    'struct-hash-and-domain-separator': 'StructHashAndDomainSeparatorSequence',
    'struct-mapping-and-bytes4-interface': 'StructMappingAndBytes4InterfaceSequence',
    'struct-params-and-balances': 'StructParamsAndBalancesSequence',
    'struct-string-member-param': 'StructStringMemberParamSequence',
    'timelock-and-bytes4-cast': 'TimelockAndBytes4CastSequence',
    'tuple-destructuring': 'TupleSequence',
    'tuple-helper': 'TupleHelperSequence',
    'udvt-param-assign-struct-hash': 'UdvtParamAssignStructHashSequence',
    'unchecked-blocks': 'UncheckedSequence',
    'void': 'StorageVoidSequence',
    'void-helper-guards': 'VoidHelperGuardSequence',
    'votes-checkpoints-arrays-bitmaps': 'VotesCheckpointsArraysBitMapsSequence',
    'wad-exp-and-three-key-mapping': 'WadExpAndThreeKeyMappingSequence',
    'while-clz-and-struct-loc': 'WhileClzAndStructLocSequence',
    'yul-block-mulmod-tstore': 'YulBlockMulmodTstoreSequence',
    'yul-builtins-and-encode-selector': 'YulBuiltinsAndEncodeSelectorSequence',
    'yul-empty-revert': 'YulEmptyRevertSequence',
    'yul-switch': 'YulSwitchSequence',
    'yul-buffer-mcopy': 'YulBufferMcopySequence',
    'yul-for-loop': 'YulForLoopSequence',
    'yul-continue': 'YulContinueSequence',
    'yul-leave': 'YulLeaveSequence',
    'yul-mcopy': 'YulMcopySequence',
    'yul-revert-memory': 'YulRevertMemorySequence',
    'yul-numeric': 'YulNumericSequence',
    'yul-narrow-bool-address': 'SyntheticNarrowYulSequence',
    'struct-static-array-gaps': 'SyntheticGapStorageSequence',
    'struct-nested-mappings': 'SyntheticNestedMappingSequence',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixture', choices=tuple(FIXTURE_CONTRACTS), default='packed')



    parser.add_argument('--narrow-bits', type=int, choices=range(8, 257, 8), default=128)
    parser.add_argument('--transactions', type=int, default=32)
    parser.add_argument('--seed', type=int, default=2453)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='storage-', dir='.lake')).resolve()
    output.mkdir(parents=True, exist_ok=args.output is None)
    name = FIXTURE_CONTRACTS[args.fixture]



    fixture = Path(f'Contracts/SolidityImportSmoke/{name}.sol').read_text()
    template = Path(f'Contracts/SolidityImportSmoke/{name}Model.lean').read_text()
    if args.fixture == 'narrow-event':
        fixture = fixture.replace('uint128', f'uint{args.narrow_bits}')
        template = template.replace('change(uint128)', f'change(uint{args.narrow_bits})')
    anchor = f'from "Contracts/SolidityImportSmoke" entry "{name}.sol"'
    if template.count(anchor) != 1:
        raise RuntimeError('nonunique imported storage source anchor')
    completed = []
    baseline = None
    variants = ('baseline', 'bindings', 'reordered' if args.fixture in ('packed', 'mapping') else 'expression')
    if args.fixture == 'empty-revert':
        variants = ('baseline', 'renamed', 'expression')
    if args.fixture == 'event-nested-mapping-read':
        variants = ('baseline', 'renamed', 'expanded')
    if args.fixture == 'dynamic-revert-string':
        variants = ('baseline', 'renamed', 'expanded')
    if args.fixture == 'custom-error-fixed-bytes':
        variants = ('baseline', 'renamed', 'expanded')
    if args.fixture == 'signed-custom-errors':
        variants = ('baseline', 'renamed', 'expanded')
        # 3 seed calls, 20 prefix calls and read(): never fewer transactions.
        args.transactions = max(args.transactions, 24)
    if args.fixture == 'string-event-param':
        variants = ('baseline', 'renamed', 'expanded')
    if args.fixture == 'short-circuit':
        variants = ('baseline', 'conditional', 'de-morgan')
    if args.fixture in ('numeric-literals', 'constant-arrays'):
        variants = ('baseline', 'renamed', 'normalized')
    if args.fixture in ('invariant-for', 'helper-loops'):
        variants = ('baseline', 'renamed', 'assignment-step')
    if args.fixture in ('packed-member-writes', 'helper-effects', 'fixed-arrays'):
        variants = ('baseline', 'renamed', 'explicit-delete')
    if args.fixture == 'access-manager-target-role':
        variants = ('baseline', 'renamed', 'expanded-access-manager-target-role')
    if args.fixture == 'governor-slice-proposer-delay':
        variants = ('baseline', 'renamed', 'expanded-governor-slice-proposer-delay')
    if args.fixture == 'unchecked-blocks':
        variants = ('baseline', 'split', 'explicit')
    if args.fixture == 'tuple-destructuring':
        variants = ('baseline', 'expanded', 'inline')
    if args.fixture == 'create2-clones-msgdata-deque':
        variants = ('baseline', 'renamed', 'expanded-create2-clones-msgdata-deque')
    if args.fixture == 'ecdsa-merkle-checkpoints-storage-slot':
        variants = ('baseline', 'renamed', 'expanded-ecdsa-merkle-checkpoints-storage-slot')
    if args.fixture == 'strings-hex-arrays-bitmaps':
        variants = ('baseline', 'renamed', 'expanded-strings-hex-arrays-bitmaps')
    if args.fixture == 'string-bytes-mappings-uri-storage-strings':
        variants = ('baseline', 'renamed', 'expanded-string-bytes-mappings-uri-storage-strings')
    if args.fixture == 'timelock-and-bytes4-cast':
        variants = ('baseline', 'renamed', 'expanded-timelock-and-bytes4-cast')
    if args.fixture == 'packed-struct-mapping-ternary-tuple':
        variants = ('baseline', 'renamed', 'expanded-packed-struct-mapping-ternary-tuple')
    if args.fixture == 'struct-params-and-balances':
        variants = ('baseline', 'renamed', 'expanded-struct-params-and-balances')
    if args.fixture == 'ecrecover-authorizer-arrays-map':
        variants = ('baseline', 'renamed', 'expanded-ecrecover-authorizer-arrays-map')
    if args.fixture == 'public-getters-and-builtins':
        variants = ('baseline', 'renamed', 'expanded-public-getters-and-builtins')
    if args.fixture == 'votes-checkpoints-arrays-bitmaps':
        variants = ('baseline', 'renamed', 'expanded-votes-checkpoints-arrays-bitmaps')
    if args.fixture == 'abi-decode-and-verifier':
        variants = ('baseline', 'renamed', 'expanded-abi-decode-and-verifier')
    if args.fixture == 'struct-hash-and-domain-separator':
        variants = ('baseline', 'renamed', 'expanded-struct-hash-and-domain-separator')
    if args.fixture == 'wad-exp-and-three-key-mapping':
        variants = ('baseline', 'renamed', 'expanded-wad-exp-and-three-key-mapping')
    if args.fixture == 'checkpoints-and-struct-arrays':
        variants = ('baseline', 'renamed', 'expanded-checkpoints-and-struct-arrays')
    if args.fixture == 'enumerable-set-map-storage-arrays':
        variants = ('baseline', 'renamed', 'expanded-enumerable-set-map-storage-arrays')
    if args.fixture == 'erc2981-holders-arrays-msghash':
        variants = ('baseline', 'renamed', 'expanded-erc2981-holders-arrays-msghash')
    if args.fixture == 'struct-mapping-and-bytes4-interface':
        variants = ('baseline', 'renamed', 'expanded-struct-mapping-bytes4')
    if args.fixture == 'udvt-param-assign-struct-hash':
        variants = ('baseline', 'renamed', 'expanded-udvt-param-struct-hash')
    if args.fixture == 'multiproof-mapping-keys-verifiers':
        variants = ('baseline', 'renamed', 'expanded-multiproof-verifiers')
    if args.fixture == 'merkle-and-nonces':
        variants = ('baseline', 'renamed', 'expanded-merkle-and-nonces')
    if args.fixture == 'yul-block-mulmod-tstore':
        variants = ('baseline', 'renamed', 'expanded-yul-mulmod-tstore')
    if args.fixture == 'bytes-and-string-storage':
        variants = ('baseline', 'renamed', 'expanded-bytes-string-storage')
    if args.fixture == 'dynamic-bytes-and-string-return':
        variants = ('baseline', 'renamed', 'expanded-dynamic-return')
    if args.fixture == 'bytes-memory-and-abi-encode-call':
        variants = ('baseline', 'renamed', 'expanded-bytes-memory-encode-call')
    if args.fixture == 'array-string-params-and-context':
        variants = ('baseline', 'renamed', 'expanded-array-string-context')
    if args.fixture == 'yul-builtins-and-encode-selector':
        variants = ('baseline', 'renamed', 'expanded-selector-and-yul')
    if args.fixture == 'while-clz-and-struct-loc':
        variants = ('baseline', 'renamed', 'expanded-while-and-struct-loc')
    if args.fixture == 'exp-and-bitwise-shifts':
        variants = ('baseline', 'renamed', 'expanded-exp-and-bitwise')
    if args.fixture == 'msg-data-and-enum':
        variants = ('baseline', 'renamed', 'expanded-enum-and-msgdata')
    if args.fixture == 'struct-fixed-array-and-fixed-return':
        variants = ('baseline', 'renamed', 'expanded-array-and-return')
    if args.fixture == 'overload-const-error-cond-tuple-tload':
        variants = ('baseline', 'renamed', 'expanded-error-and-accum')
    if args.fixture == 'empty-array-bytes-calldata':
        variants = ('baseline', 'renamed', 'expanded-length-and-accum')
    if args.fixture == 'fn-ptr-struct-delete-modifier':
        variants = ('baseline', 'renamed', 'expanded-delete-and-modifier')
    if args.fixture == 'int256-contract-types':
        variants = ('baseline', 'renamed', 'expanded-signed-and-cast')
    if args.fixture == 'tuple-helper':
        variants = ('baseline', 'renamed', 'explicit-return-and-literal')
    if args.fixture == 'modifier-unchecked-compound':
        variants = ('baseline', 'renamed', 'expanded-compound')
    if args.fixture == 'void-helper-guards':
        variants = ('baseline', 'renamed', 'explicit-else-and-return')
    if args.fixture == 'inheritance':
        variants = ('baseline', 'renamed', 'qualified-super')
    if args.fixture == 'solc-0810':
        variants = ('baseline', 'renamed', 'double-quoted')
    if args.fixture == 'yul-numeric':
        variants = ('baseline', 'renamed', 'normalized')
    if args.fixture == 'named-helper-returns':
        variants = ('baseline', 'renamed', 'explicit-fallthrough')
    if args.fixture == 'encoded-byte-locals':
        variants = ('baseline', 'renamed', 'copy-alias')
    if args.fixture == 'discarded-helper':
        variants = ('baseline', 'renamed', 'explicit-result')
    if args.fixture == 'array-write-order':
        variants = ('baseline', 'renamed', 'captured-rhs')
    if args.fixture == 'local-writes':
        variants = ('baseline', 'renamed', 'explicit-zero')
    if args.fixture == 'default-locals':
        variants = ('baseline', 'renamed', 'explicit')
    if args.fixture == 'msg-sig':
        variants = ('baseline', 'renamed', 'selector-constants')
    if args.fixture == 'modulo':
        variants = ('baseline', 'renamed', 'quotient')
    if args.fixture == 'fixed-memory-arrays':
        variants = ('baseline', 'renamed', 'unrolled')
    if args.fixture == 'narrow-for-counters':
        variants = ('baseline', 'renamed', 'checked-increment')
    if args.fixture == 'predeclared-for-counters':
        variants = ('baseline', 'renamed', 'declared')
    if args.fixture == 'storage-array-length-bound':
        variants = ('baseline', 'renamed', 'cached')
    if args.fixture == 'helper-loop-break':
        variants = ('baseline', 'renamed', 'structured')
    if args.fixture == 'helper-loop-return':
        variants = ('baseline', 'renamed', 'structured')
    if args.fixture == 'for-loop-stride':
        variants = ('baseline', 'renamed', 'unit-stride')
        args.transactions = max(args.transactions, 24)
    if args.fixture == 'inline-array-literals':
        variants = ('baseline', 'renamed', 'element-writes')
    if args.fixture == 'helper-name-independence':
        variants = ('baseline', 'renamed', 'inlined')
    if args.fixture == 'fixed-bytes-conversions':
        variants = ('baseline', 'renamed', 'hex-literals')
    if args.fixture == 'fixed-bytes-widths':
        variants = ('baseline', 'renamed', 'word-arithmetic')
        # 3 seed calls, 7 prefix calls, 24 root calls (check_stateful's _fixed_bytes_width_calls,
        # including every dirty bytes16 word) and read(): never fewer transactions (#2831).
        args.transactions = max(args.transactions, 35)
    if args.fixture == 'call-arg-side-effects':
        variants = ('baseline', 'renamed', 'explicit')
    if args.fixture == 'struct-param-slot':
        variants = ('baseline', 'renamed', 'direct-library-calls')
    if args.fixture == 'dynamic-memory-arrays':
        variants = ('baseline', 'renamed', 'explicit')
    if args.fixture == 'signed-modulo':
        variants = ('baseline', 'renamed', 'truncated-quotient')
    if args.fixture in ('signed-compound-assignment', 'signed-struct-compound'):
        variants = ('baseline', 'renamed', 'explicit')
    if args.fixture == 'byte-constant-conversions':
        variants = ('baseline', 'renamed', 'literal-initializers')
    if args.fixture == 'yul-empty-revert':
        variants = ('baseline', 'renamed', 'offsets')
    if args.fixture == 'yul-switch':
        variants = ('baseline', 'renamed', 'computed')
    if args.fixture == 'yul-revert-memory':
        variants = ('baseline', 'renamed', 'reordered')
    if args.fixture == 'yul-mcopy':
        variants = ('baseline', 'renamed', 'reordered')
    if args.fixture == 'yul-buffer-mcopy':
        variants = ('baseline', 'renamed', 'commuted-add')
    if args.fixture == 'yul-for-loop':
        variants = ('baseline', 'renamed', 'division')
    if args.fixture == 'yul-continue':
        variants = ('baseline', 'renamed', 'commuted-add')
    if args.fixture == 'yul-leave':
        variants = ('baseline', 'renamed', 'commuted-add')
    if args.fixture in ('signed-struct-member-read', 'signed-mapping-values'):
        variants = ('baseline', 'renamed', 'local-reads')
    if args.fixture == 'storage-string-members':
        variants = ('baseline', 'renamed', 'direct-members')
    if args.fixture == 'packed-signed-int':
        variants = ('baseline', 'renamed', 'split-buffer')
    if args.fixture == 'signed-narrow-values':
        variants = ('baseline', 'renamed', 'locals')
    if args.fixture in ('bytes-named-return-slice-struct', 'bytes-named-return-stateless', 'named-string-return',
                        'dynamic-array-root-returns', 'dynamic-array-root-returns-stateless'):
        variants = ('baseline', 'renamed', 'unnamed-returns')
    if args.fixture == 'if-else':
        variants = ('baseline', 'inverted', 'ternary')
    if args.fixture in ROOT_PARAM_RENAMES:
        variants = ('baseline', 'renamed', 'members-renamed')
    if args.fixture in SYNTHETIC_STORAGE_VARIANTS:
        variants = ('baseline', 'renamed', SYNTHETIC_STORAGE_VARIANTS[args.fixture][1][0])
    if args.fixture in ('imported-event', 'narrow-event'):
        variants = ('baseline', 'renamed', 'reordered' if args.fixture == 'narrow-event' else 'bindings')
    for variant in variants:
        directory = output / variant
        directory.mkdir()
        if args.fixture == 'solc-0810':
            (directory / 'Solc0810Imported.sol').write_text(
                Path('Contracts/SolidityImportSmoke/Solc0810Imported.sol').read_text())
        if args.fixture == 'inheritance':
            (directory / 'InheritanceBase.sol').write_text(
                Path('Contracts/SolidityImportSmoke/InheritanceBase.sol').read_text())
        source = directory / 'Sequence.sol'
        source.write_text(stateful_imported_event_source(fixture, variant, args.fixture == "narrow-event") if args.fixture in ("imported-event", "narrow-event")
                          else stateful_empty_revert_source(fixture, variant) if args.fixture == "empty-revert"
                          else stateful_event_nested_mapping_read_source(fixture, variant) if args.fixture == "event-nested-mapping-read"
                          else stateful_dynamic_revert_string_source(fixture, variant) if args.fixture == "dynamic-revert-string"
                          else stateful_custom_error_fixed_bytes_source(fixture, variant) if args.fixture == "custom-error-fixed-bytes"
                          else stateful_signed_custom_error_source(fixture, variant) if args.fixture == "signed-custom-errors"
                          else stateful_string_event_param_source(fixture, variant) if args.fixture == "string-event-param"
                          else stateful_access_manager_target_role_source(fixture, variant) if args.fixture == "access-manager-target-role"
                          else stateful_governor_slice_proposer_delay_source(fixture, variant) if args.fixture == "governor-slice-proposer-delay"
                          else stateful_unchecked_blocks_source(fixture, variant) if args.fixture == "unchecked-blocks"
                          else stateful_msg_sig_source(fixture, variant) if args.fixture == "msg-sig"
                          else stateful_tuple_destructuring_source(fixture, variant) if args.fixture == "tuple-destructuring"
                          else stateful_create2_clones_msgdata_deque_source(fixture, variant) if args.fixture == "create2-clones-msgdata-deque"
                          else stateful_narrow_for_counters_source(fixture, variant) if args.fixture == "narrow-for-counters"
                          else stateful_predeclared_for_counters_source(fixture, variant) if args.fixture == "predeclared-for-counters"
                          else stateful_storage_array_length_bound_source(fixture, variant) if args.fixture == "storage-array-length-bound"
                          else stateful_helper_loop_break_source(fixture, variant) if args.fixture == "helper-loop-break"
                          else stateful_helper_loop_return_source(fixture, variant) if args.fixture == "helper-loop-return"
                          else stateful_for_loop_stride_source(fixture, variant) if args.fixture == "for-loop-stride"
                          else stateful_ecdsa_merkle_checkpoints_storage_slot_source(fixture, variant) if args.fixture == "ecdsa-merkle-checkpoints-storage-slot"
                          else stateful_strings_hex_arrays_bitmaps_source(fixture, variant) if args.fixture == "strings-hex-arrays-bitmaps"
                          else stateful_string_bytes_mappings_uri_storage_strings_source(fixture, variant) if args.fixture == "string-bytes-mappings-uri-storage-strings"
                          else stateful_timelock_and_bytes4_cast_source(fixture, variant) if args.fixture == "timelock-and-bytes4-cast"
                          else stateful_fixed_bytes_conversions_source(fixture, variant) if args.fixture == "fixed-bytes-conversions"
                          else stateful_fixed_bytes_widths_source(fixture, variant) if args.fixture == "fixed-bytes-widths"
                          else stateful_packed_struct_mapping_ternary_tuple_source(fixture, variant) if args.fixture == "packed-struct-mapping-ternary-tuple"
                          else stateful_struct_params_and_balances_source(fixture, variant) if args.fixture == "struct-params-and-balances"
                          else stateful_ecrecover_authorizer_arrays_map_source(fixture, variant) if args.fixture == "ecrecover-authorizer-arrays-map"
                          else stateful_public_getters_and_builtins_source(fixture, variant) if args.fixture == "public-getters-and-builtins"
                          else stateful_votes_checkpoints_arrays_bitmaps_source(fixture, variant) if args.fixture == "votes-checkpoints-arrays-bitmaps"
                          else stateful_abi_decode_and_verifier_source(fixture, variant) if args.fixture == "abi-decode-and-verifier"
                          else stateful_struct_hash_and_domain_separator_source(fixture, variant) if args.fixture == "struct-hash-and-domain-separator"
                          else stateful_wad_exp_and_three_key_mapping_source(fixture, variant) if args.fixture == "wad-exp-and-three-key-mapping"
                          else stateful_checkpoints_and_struct_arrays_source(fixture, variant) if args.fixture == "checkpoints-and-struct-arrays"
                          else stateful_enumerable_set_map_storage_arrays_source(fixture, variant) if args.fixture == "enumerable-set-map-storage-arrays"
                          else stateful_erc2981_holders_arrays_msghash_source(fixture, variant) if args.fixture == "erc2981-holders-arrays-msghash"
                          else stateful_struct_mapping_and_bytes4_interface_source(fixture, variant) if args.fixture == "struct-mapping-and-bytes4-interface"
                          else stateful_udvt_param_assign_struct_hash_source(fixture, variant) if args.fixture == "udvt-param-assign-struct-hash"
                          else stateful_multiproof_mapping_keys_verifiers_source(fixture, variant) if args.fixture == "multiproof-mapping-keys-verifiers"
                          else stateful_merkle_and_nonces_source(fixture, variant) if args.fixture == "merkle-and-nonces"
                          else stateful_yul_block_mulmod_tstore_source(fixture, variant) if args.fixture == "yul-block-mulmod-tstore"
                          else stateful_bytes_and_string_storage_source(fixture, variant) if args.fixture == "bytes-and-string-storage"
                          else stateful_dynamic_bytes_and_string_return_source(fixture, variant) if args.fixture == "dynamic-bytes-and-string-return"
                          else stateful_bytes_memory_and_abi_encode_call_source(fixture, variant) if args.fixture == "bytes-memory-and-abi-encode-call"
                          else stateful_array_string_params_and_context_source(fixture, variant) if args.fixture == "array-string-params-and-context"
                          else stateful_yul_builtins_and_encode_selector_source(fixture, variant) if args.fixture == "yul-builtins-and-encode-selector"
                          else stateful_while_clz_and_struct_loc_source(fixture, variant) if args.fixture == "while-clz-and-struct-loc"
                          else stateful_exp_and_bitwise_shift_source(fixture, variant) if args.fixture == "exp-and-bitwise-shifts"
                          else stateful_msg_data_and_enum_source(fixture, variant) if args.fixture == "msg-data-and-enum"
                          else stateful_struct_fixed_array_and_fixed_return_source(fixture, variant) if args.fixture == "struct-fixed-array-and-fixed-return"
                          else stateful_overload_const_error_cond_tuple_tload_source(fixture, variant) if args.fixture == "overload-const-error-cond-tuple-tload"
                          else stateful_empty_array_bytes_calldata_source(fixture, variant) if args.fixture == "empty-array-bytes-calldata"
                          else stateful_fn_ptr_struct_delete_modifier_source(fixture, variant) if args.fixture == "fn-ptr-struct-delete-modifier"
                          else stateful_int256_contract_type_source(fixture, variant) if args.fixture == "int256-contract-types"
                          else stateful_tuple_helper_source(fixture, variant) if args.fixture == "tuple-helper"
                          else stateful_modifier_unchecked_compound_source(fixture, variant) if args.fixture == "modifier-unchecked-compound"
                          else stateful_void_helper_guard_source(fixture, variant) if args.fixture == "void-helper-guards"
                          else stateful_inheritance_source(fixture, variant) if args.fixture == "inheritance"
                          else stateful_solc_0810_source(fixture, variant) if args.fixture == "solc-0810"
                          else stateful_yul_numeric_source(fixture, variant) if args.fixture == "yul-numeric"
                          else stateful_named_helper_return_source(fixture, variant) if args.fixture == "named-helper-returns"
                          else stateful_encoded_byte_local_source(fixture, variant) if args.fixture == "encoded-byte-locals"
                          else stateful_discarded_helper_source(fixture, variant) if args.fixture == "discarded-helper"
                          else call_arg_source(fixture, variant) if args.fixture == 'call-arg-side-effects'
                          else storage_struct_param_slot_source(fixture, variant) if args.fixture == 'struct-param-slot'
                          else stateful_array_write_order_source(fixture, variant) if args.fixture == "array-write-order"
                          else stateful_fixed_array_source(fixture, variant) if args.fixture == "fixed-arrays"
                          else stateful_helper_effect_source(fixture, variant) if args.fixture == "helper-effects"
                          else stateful_packed_member_write_source(fixture, variant) if args.fixture == "packed-member-writes"
                          else stateful_helper_loop_source(fixture, variant) if args.fixture == "helper-loops"
                          else stateful_invariant_for_source(fixture, variant) if args.fixture == "invariant-for"
                          else stateful_local_write_source(fixture, variant) if args.fixture == "local-writes"
                          else stateful_default_local_source(fixture, variant) if args.fixture == "default-locals"
                          else stateful_modulo_source(fixture, variant) if args.fixture == "modulo"
                          else stateful_fixed_memory_array_source(fixture, variant) if args.fixture == "fixed-memory-arrays"
                          else stateful_inline_array_literal_source(fixture, variant) if args.fixture == "inline-array-literals"
                          else stateful_helper_name_independence_source(fixture, variant) if args.fixture == "helper-name-independence"
                          else stateful_dynamic_memory_array_source(fixture, variant) if args.fixture == "dynamic-memory-arrays"
                          else stateful_signed_mapping_values_source(fixture, variant) if args.fixture == "signed-mapping-values"
                          else stateful_signed_modulo_source(fixture, variant) if args.fixture == "signed-modulo"
                          else stateful_signed_compound_assignment_source(fixture, variant) if args.fixture == "signed-compound-assignment"
                          else stateful_signed_struct_compound_source(fixture, variant) if args.fixture == "signed-struct-compound"
                          else stateful_byte_constant_conversions_source(fixture, variant) if args.fixture == "byte-constant-conversions"
                          else stateful_yul_empty_revert_source(fixture, variant) if args.fixture == "yul-empty-revert"
                          else stateful_yul_switch_source(fixture, variant) if args.fixture == "yul-switch"
                          else stateful_yul_revert_memory_source(fixture, variant) if args.fixture == "yul-revert-memory"
                          else stateful_yul_mcopy_source(fixture, variant) if args.fixture == "yul-mcopy"
                          else stateful_yul_buffer_mcopy_source(fixture, variant) if args.fixture == "yul-buffer-mcopy"
                          else stateful_yul_for_loop_source(fixture, variant) if args.fixture == "yul-for-loop"
                          else stateful_yul_continue_source(fixture, variant) if args.fixture == "yul-continue"
                          else stateful_yul_leave_source(fixture, variant) if args.fixture == "yul-leave"
                          else stateful_signed_struct_member_read_source(fixture, variant) if args.fixture == "signed-struct-member-read"
                          else stateful_storage_string_member_source(fixture, variant) if args.fixture == "storage-string-members"
                          else stateful_packed_signed_int_source(fixture, variant) if args.fixture == "packed-signed-int"
                          else stateful_signed_narrow_value_source(fixture, variant) if args.fixture == "signed-narrow-values"
                          else stateful_bytes_named_return_slice_struct_source(fixture, variant) if args.fixture == "bytes-named-return-slice-struct"
                          else stateful_bytes_named_return_stateless_source(fixture, variant) if args.fixture == "bytes-named-return-stateless"
                          else stateful_named_string_return_source(fixture, variant) if args.fixture == "named-string-return"
                          else stateful_synthetic_storage_source(fixture, variant, args.fixture) if args.fixture in SYNTHETIC_STORAGE_VARIANTS
                          else stateful_root_param_source(fixture, variant, args.fixture) if args.fixture in ROOT_PARAM_RENAMES
                          else stateful_dynamic_array_root_return_source(fixture, variant, args.fixture) if args.fixture.startswith("dynamic-array-root-returns")
                          else stateful_constant_array_source(fixture, variant) if args.fixture == "constant-arrays"
                          else stateful_numeric_literal_source(fixture, variant) if args.fixture == "numeric-literals"
                          else stateful_if_else_source(fixture, variant) if args.fixture == "if-else"
                          else stateful_short_circuit_source(fixture, variant) if args.fixture == "short-circuit"
                          else stateful_mapping_source(fixture, variant) if args.fixture == "mapping"
                          else stateful_storage_source(fixture, variant) if args.fixture == "packed"
                          else stateful_storage_word_source(fixture, variant, args.fixture))
        driver = directory / 'Driver.lean'
        driver.write_text(template.replace(anchor, f'from "{directory}" entry "Sequence.sol"'))
        extra = ['--change-prefix', *map(str, list(range(9)) + [65535, 65536, (1 << 256) - 1])] if args.fixture == 'fixed-arrays' else []
        if args.fixture == 'empty-array-bytes-calldata':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 16, 17, 18, (1 << 256) - 1])]
        if args.fixture == 'custom-error-fixed-bytes':
            # Each `next % 4` arm with nonzero `bytesN` contents, and `next * 3` overflow.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 0xdeadbeef * 2 ** 224 + 1,
                                                   0x0123456789abcdef * 2 ** 192 + 0x7e,
                                                   2 ** 200 + 3, 2 ** 256 - 1, 2 ** 256 - 4])]
        if args.fixture in ('inheritance', 'void-helper-guards', 'modifier-unchecked-compound', 'tuple-helper', 'int256-contract-types', 'fn-ptr-struct-delete-modifier', 'overload-const-error-cond-tuple-tload', 'struct-fixed-array-and-fixed-return', 'msg-data-and-enum', 'exp-and-bitwise-shifts', 'while-clz-and-struct-loc', 'yul-builtins-and-encode-selector', 'array-string-params-and-context', 'bytes-memory-and-abi-encode-call', 'dynamic-bytes-and-string-return', 'bytes-and-string-storage', 'yul-block-mulmod-tstore', 'merkle-and-nonces', 'multiproof-mapping-keys-verifiers', 'udvt-param-assign-struct-hash', 'struct-mapping-and-bytes4-interface', 'erc2981-holders-arrays-msghash', 'enumerable-set-map-storage-arrays', 'checkpoints-and-struct-arrays', 'wad-exp-and-three-key-mapping', 'struct-hash-and-domain-separator', 'abi-decode-and-verifier', 'votes-checkpoints-arrays-bitmaps', 'public-getters-and-builtins', 'ecrecover-authorizer-arrays-map', 'struct-params-and-balances', 'packed-struct-mapping-ternary-tuple', 'timelock-and-bytes4-cast', 'string-bytes-mappings-uri-storage-strings', 'strings-hex-arrays-bitmaps', 'ecdsa-merkle-checkpoints-storage-slot', 'create2-clones-msgdata-deque', 'governor-slice-proposer-delay', 'access-manager-target-role'):

            extra = ['--change-prefix', *map(str, list(range(9)) + [19, 20, 21, 96, 97, 98, 99999, 100000, (1 << 256) - 1])]
        if args.fixture == 'yul-empty-revert':
            # Both zero-size revert branches (x % 5 == 0 and 1) and a call that stores.
            extra = ['--change-prefix', '10', '11', '12', '15', '16', '17']
        if args.fixture == 'yul-switch':
            # Every `x % 8` arm, the no-`default` switch, and all three `x % 3` arms.
            extra = ['--change-prefix', *map(str, list(range(16)) + [19, 23, 31, 32, 33, 65535,
                                                                    (1 << 256) - 1])]
        if args.fixture == 'yul-revert-memory':
            # Every revert shape (x % 8 in 0..5), with small and high-bit payload words, and
            # calls that store (x % 8 in 6, 7).
            extra = ['--change-prefix', *map(str, YUL_REVERT_MEMORY_PREFIX)]
        if args.fixture in SYNTHETIC_STORAGE_VARIANTS:
            # Zero, small, byte-boundary, sign-bit, address-width and all-ones words.
            extra = ['--change-prefix', *map(str, SYNTHETIC_STORAGE_PREFIX)]
        if args.fixture == 'yul-mcopy':
            # Every copy shape (x % 8 in 0..5) and calls that only store (x % 8 in 6, 7).
            extra = ['--change-prefix', *map(str, YUL_MCOPY_PREFIX)]
        if args.fixture == 'yul-buffer-mcopy':
            extra = ['--evm-version', 'cancun', '--change-prefix', *map(str, YUL_BUFFER_MCOPY_PREFIX)]
        if args.fixture == 'signed-mapping-values':
            extra = ['--change-prefix', *map(str, SIGNED_MAPPING_VALUES_PREFIX)]
        if args.fixture == 'signed-struct-member-read':
            # Negative, positive-extreme, top-byte and read-only calls on every cell and both struct paths.
            extra = ['--change-prefix', *map(str, SIGNED_STRUCT_MEMBER_READ_PREFIX)]
        if args.fixture == 'storage-string-members':
            # Ids 0/1/255 (uint8 truncation, both `active` parities), high-word bitmap, tail and
            # flag bytes, the two-key mapping's three outer keys, and the all-ones word.
            extra = ['--change-prefix', *map(str, STORAGE_STRING_MEMBER_PREFIX)]
        if args.fixture == 'signed-compound-assignment':
            extra = ['--change-prefix', *map(str, SIGNED_COMPOUND_PREFIX)]
        if args.fixture == 'signed-struct-compound':
            extra = ['--change-prefix', *map(str, SIGNED_STRUCT_COMPOUND_PREFIX)]
        if args.fixture == 'packed-signed-int':
            # Both ends of every signed width, small negatives, and high-word operands.
            extra = ['--change-prefix', *map(str, PACKED_SIGNED_INT_PREFIX)]
        if args.fixture == 'signed-narrow-values':
            extra = ['--change-prefix', *map(str, SIGNED_NARROW_VALUE_PREFIX)]
        if args.fixture == 'signed-custom-errors':
            extra = ['--change-prefix', *map(str, SIGNED_CUSTOM_ERROR_PREFIX)]
        if args.fixture == 'signed-modulo':
            # Centered-reduction boundaries (ALPHA / 2, ALPHA, the 8380417
            # reduction), the narrow int8 range, and both min % -1 parities.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 127, 128, 255, 256,
                     261888, 261889, 523775, 523776, 8380416, 8380417, (1 << 256) - 1])]
        if args.fixture == 'byte-constant-conversions':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 5, 6, 15, 30, 99, 100])]
        if args.fixture == 'bytes-named-return-slice-struct':
            # Every `x % 3` arm of the named-return helper (unassigned, early
            # `return out`, assigned) and the uint8 truncation boundary.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 255, 256, 257, (1 << 256) - 1])]
        if args.fixture == 'bytes-named-return-stateless':
            # Both arms of the named-return `change` and the uint8 domain truncation.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 255, 256, 257, (1 << 256) - 1])]
        if args.fixture == 'named-string-return':
            # Every `x % 5` arm of the named-string `change` (unassigned,
            # literal, storage copy, early literal return, encoded bytes32).
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255, (1 << 256) - 1])]
        if args.fixture.startswith('dynamic-array-root-returns'):
            # Every `x % 4` / `x % 5` length or arm, the `x % 7 == 6` storage
            # tuple return, and high bytes for the pushed addresses.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 7, 13, 20, 27, 255,
                     0x0102030405060708, (1 << 256) - 1])]
        if args.fixture == 'dynamic-memory-arrays':
            # Every length n = x % 5, the scaled alias (x % 3 == 0), the
            # out-of-range c[n] (x % 7 == 6) and v[2][0] (x % 11 == 10) panics.
            extra = ['--change-prefix', *map(str, DYNAMIC_MEMORY_ARRAY_PREFIX)]
        if args.fixture == 'helper-name-independence':
            # Negative and positive tick ranges, zero and high-word owners.
            extra = ['--change-prefix', *map(str, [0, 1, 499, 500, 999, 1000, 1 << 10, 99 << 10,
                     (1 << 96) | 7, (1 << 256) - 1])]
        if args.fixture == 'inline-array-literals':
            # Every mixed / small / table slot, the x % 9 == 8 out-of-range
            # table read (Panic(0x32): 8, 17), high words for x >> 240.
            extra = ['--change-prefix', *map(str, INLINE_ARRAY_LITERAL_PREFIX)]
        if args.fixture == 'fixed-memory-arrays':
            # Every pick offset (x % 4, including the aliasing k == 3 return),
            # every narrow slot, the x % 7 == 6 probe in range (6, 13) and out
            # of range (34, 41: Panic(0x32)), and high-byte selectors.
            extra = ['--change-prefix', *map(str, FIXED_MEMORY_ARRAY_PREFIX)]
        if args.fixture == 'msg-sig':
            # change(2^256 - 1) fills the 28 argument bytes that the msg.sig mask clears.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 10, 17, 999, 1000, (1 << 256) - 1])]
        if args.fixture == 'struct-param-slot':
            # Every mapping key (x % 3), the x == 20 rollback, and high words
            # that reach both packed halves of the struct's first slot.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 20, 21, (1 << 130) + 5, (1 << 256) - 1])]
        if args.fixture == 'timelock-and-bytes4-cast':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 20, 21, 22])]
        if args.fixture == 'string-bytes-mappings-uri-storage-strings':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 4, 8, 20, 21])]
        if args.fixture == 'strings-hex-arrays-bitmaps':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 20, 21])]
        if args.fixture == 'ecdsa-merkle-checkpoints-storage-slot':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 20])]
        if args.fixture == 'create2-clones-msgdata-deque':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 20])]
        if args.fixture == 'narrow-for-counters':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 19, 20, 255, 256, 257, 299, 300, 555, 556, 999, 255000, 256000, (1 << 256) - 1])]
        if args.fixture == 'predeclared-for-counters':
            # Zero and odd/even bounds, the last uint8 bound (255) and the first that
            # panics (256, 556), helper bounds 0, 2 and 16 for x % 17, a parameter counter (19)
            # and dirty narrow / sign-widened bounds (257).
            extra = ['--change-prefix', *map(str, [0, 1, 2, 17, 19, 39, 40, 41, 255, 256, 257, 299, 300, 555, 556, (1 << 256) - 1])]
        if args.fixture == 'storage-array-length-bound':
            # Pushes, a pop back to an empty array (x % 5 == 0), then growth again.
            extra = ['--change-prefix', *map(str, [1, 5, 10, 0, 2, 3, 4, 6, 7, 999, 1000, (1 << 256) - 1])]
        if args.fixture == 'helper-loop-break':
            # The early `return` (x % 4096 == 0), caps reached early and never, a
            # breaking void helper (x % 9 >= 7), and grid sums past 500.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 7, 8, 12, 49, 256, 257, 299, 300, 4095, 4096, 12345, (1 << 256) - 1])]
        if args.fixture == 'helper-loop-return':
            # Matches on the first, a middle and the last iteration, no match, n == 0,
            # bounds > 256 (300 and 2000), the unchecked return, and the `break` at 9.
            extra = ['--change-prefix', *map(str, [
                0, 1, 7, 3355393,
                (300 << 24) | (0 << 40),
                (300 << 24) | (150 << 40),
                (300 << 24) | (299 << 40),
                (300 << 24) | (300 << 40) | (5 << 56),
                (260 << 64) | (10 << 16) | 7,
                115339776388732929035197660848497720713218148788040405586178471965091600352261,
                5427754182999196660479889922282245680622030531201901439497581965808238696711,
                5427754182999196660479889922282245680622030531201901439349574250392419434499,
                3618502788666131106986593281521497120414687020801267626344091381866793796871,
                1356938545749799165119972480570561420155507632800475359837920554324574865158,
                (1 << 256) - 1,
            ])]
        if args.fixture == 'for-loop-stride':
            max_u256 = (1 << 256) - 1
            extra = ['--change-prefix', *map(str, [
                0, 1, 31, 32, 33, 63, 64, 65, 96,
                32 | (3 << 7),
                33 | (4 << 7) | (1 << 11),
                64 | (7 << 7) | (7 << 11),
                65 | (9 << 7) | (2 << 11) | (1 << 15) | (3 << 17) | (2 << 20),
                max_u256 - 7, max_u256 - 6, max_u256 - 5, max_u256 - 4,
                max_u256 - 3, max_u256 - 2, max_u256 - 1, max_u256,
            ])]
        if args.fixture == 'governor-slice-proposer-delay':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 20])]
        if args.fixture == 'access-manager-target-role':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 20])]
        if args.fixture == 'unchecked-blocks':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 9, 10, 100, 101, 129, 130, 255, 256, 262, 263, (1 << 256) - 1])]
        if args.fixture == 'dynamic-revert-string':
            # Every `next % 5` arm, the always-evaluated hex message helper
            # (its own revert for next > 65535 with a holding condition), and the
            # `bounded` failure.
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 10, 999, 1000, 1005, 65535, 65536, 70000])]
        if args.fixture == 'tuple-destructuring':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 15, 31, 86399, 86400, 86401, 604799, 604800, 691199])]

        if args.fixture == 'solc-0810':
            extra = ['--solc-version', '0.8.10', '--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 100, 1000, 50000, 100000, 999999, (1 << 256) - 1])]
        if args.fixture == 'fixed-bytes-conversions':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 4, 5, 6, 13, 4294967295, 4294967296, (1 << 256) - 1])]
        if args.fixture == 'fixed-bytes-widths':
            # Low byte only, one past it, a full address word, bit 255 alone and all ones.
            extra = ['--change-prefix', *map(str, [0, 7, 255, 256, (1 << 160) - 1, 1 << 255, (1 << 256) - 1])]
        if args.fixture == 'yul-numeric':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 30, 31, 32, 33, 255, 256, (1 << 255) - 1, 1 << 255, (1 << 256) - 2, (1 << 256) - 1])]
        if args.fixture == 'named-helper-returns':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 30, 31, 40, 50, 60, 70, 255, 256, 257, (1 << 160) - 1, 1 << 160, (1 << 160) + 1, (1 << 256) - 1])]
        if args.fixture == 'encoded-byte-locals':
            extra = ['--change-prefix', *map(str, [0, 1, 2, 3, 19, 20, 21, 31, 32, 33, 255, 256, (1 << 256) - 1])]
        if args.fixture in ('array-write-order', 'discarded-helper'):
            extra = ['--change-prefix', *map(str, list(range(9)) + [19, 20, 25, 30, 40, (1 << 256) - 1])]
        command([sys.executable, '-m', 'solidity_differential.check_stateful',
                 '--model-driver', driver, '--source-fixture', source,
                 '--argument-bits', str(args.narrow_bits) if args.fixture == 'narrow-event' else '256',
                 '--senders', '3', '--transactions', str(args.transactions), '--seed', str(args.seed),
                 '--output', directory / 'campaign'] + extra, timeout=1800, log=directory / 'check.log')
        result = json.loads((directory / 'campaign' / 'campaign.json').read_text())
        observable = {'transactions': result['transactions'],
                      'observations': canonical_observations(result['observations'])}
        if baseline is None:
            baseline = observable
        elif observable != baseline:
            write_json(output / 'metamorphic-divergence.json',
                       {'variant': variant, 'baseline': baseline, 'actual': observable})
            raise RuntimeError(f'storage variant {variant} changed observable behavior')
        completed.append(variant)
        write_json(output / 'completed.json', completed)
    if args.fixture == 'helper-loop-return':
        _check_helper_loop_early_exit_routes(Path.cwd(), output)
    if args.fixture == 'for-loop-stride':
        _check_for_loop_stride_routes(Path.cwd(), output)
    if args.fixture == 'yul-buffer-mcopy':
        _check_yul_buffer_mcopy_routes(Path.cwd(), output)
    if args.fixture == 'calldata-bytes-wrapped-offset':
        _check_calldata_bytes_wrapped_offset_routes(Path.cwd(), output)
    if args.fixture == 'struct-bytes-array-param':
        _check_struct_bytes_array_routes(Path.cwd(), output)
    if args.fixture == 'struct-param-fields':
        _check_struct_param_fields_routes(Path.cwd(), output)
    if args.fixture == 'bytes-concat-rebind-encode-call':
        _check_bytes_concat_rebind_encode_call_routes(Path.cwd(), output)
    if args.fixture == 'memory-struct-array-signed':
        _check_memory_struct_array_signed_routes(Path.cwd(), output)
    if args.fixture == 'signed-mapping-values':
        _check_signed_mapping_values_routes(Path.cwd(), output)
    if args.fixture == 'struct-array-param':
        _check_struct_array_routes(Path.cwd(), output)
    print(f'Imported storage variants agree: {output}')


if __name__ == '__main__':
    main()
