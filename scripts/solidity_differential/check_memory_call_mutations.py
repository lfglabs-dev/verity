"""Memory-call mutants in isolated source/cache snapshots: inline-assembly `call` /
`staticcall` over memory, typed external calls without return values and the `ecrecover`
builtin, which share the closed memory-call transport, the Yul `calldataload` split of a
`bytes calldata` signature in front of it, and post-CALL state-access admission,
re-entrant callback commit semantics and the calldata copy behind `return msg.data`.

Each runtime mutant must survive an unmodified positive control of its A/B/C campaign and then
produce a divergence with a reproduced deletion-minimal witness. An admission-guard mutant must
turn a pinned located rejection (or positive/classifier check) into a failure of that exact
check. A mutant that fails to build is invalid, never detected.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from solidity_differential.engine import HarnessError, command, write_json
from solidity_differential.mutations import release, snapshot

IMPORT = 'Compiler/SolidityImport/Import.lean'
SLICE_CONCAT = ('solidity_differential.check_calldata_slice_concat', '--transactions', '520',
                '--seed', '3265', 'Contracts.SolidityImportSmoke.CalldataSliceConcatSequenceModel')
HEADER_LOAD = ('solidity_differential.check_yul_header_word_load', '--transactions', '697',
               '--seed', '3265', 'Contracts.SolidityImportSmoke.YulHeaderWordLoadSequenceModel')
FRESH_TAIL = 'Compiler/SolidityImport/Lowering/FreshParamTail.lean'
EXPR_HELPERS = 'Compiler/SolidityImport/ExprHelpers.lean'
YUL_MCOPY = 'Compiler/SolidityImport/YulBufferMcopy.lean'
YUL_BYTE_STORE = 'Compiler/SolidityImport/YulByteStore.lean'
ABI_LOWERING = 'Compiler/SolidityImport/AbiLowering.lean'
TRANSPORT = 'Compiler/SolidityImport/TransportBarriers.lean'
DENOTE = 'Verity/Core/Model/Denote.lean'
RAWDISPATCH = 'Verity/Core/Model/DenoteRawDispatch.lean'
ECM = 'Verity/Core/Model/ECM.lean'
PRECOMPILE = 'Compiler/SolidityImport/PrecompileResponderMocks.lean'
REENTRANT_MOCK = 'Compiler/SolidityImport/ReentrantCallResponderMocks.lean'
YUL = ('solidity_differential.check_yul_memory_call', '--transactions', '64', '--seed', '2531',
       'Contracts.SolidityImportSmoke.YulMemoryCallSequenceModel')
RETURNDATA_COPY = ('solidity_differential.check_yul_memory_call', '--variant', 'returndata-copy',
                   '--transactions', '145', '--seed', '2531',
                   'Contracts.SolidityImportSmoke.YulReturndataCopySequenceModel')
YUL_VALUE = ('solidity_differential.check_yul_memory_call', '--variant', 'value',
             '--transactions', '96', '--seed', '2531',
             'Contracts.SolidityImportSmoke.ValueCallSequenceModel')
VOID = ('solidity_differential.check_interface_void_call', '--transactions', '320', '--seed', '4219',
        'Contracts.SolidityImportSmoke.InterfaceVoidCallSequenceModel')
VALUE_FREE = ('solidity_differential.check_yul_memory_call', '--variant', 'value-free',
              '--transactions', '96', '--seed', '2531',
              'Contracts.SolidityImportSmoke.ValueFreeLowLevelCallSequenceModel')
ASSIGNMENT = ('solidity_differential.check_yul_memory_call', '--variant', 'assignment',
              '--transactions', '112', '--seed', '2531',
              'Contracts.SolidityImportSmoke.LowLevelCallAssignmentSequenceModel')
ECRECOVER = ('solidity_differential.check_ecrecover', '--transactions', '200', '--seed', '2698',
             'Contracts.SolidityImportSmoke.EcrecoverSequenceModel')
SIGNATURE = ('solidity_differential.check_signature_calldata', '--transactions', '200', '--seed', '2920',
             'Contracts.SolidityImportSmoke.SignatureCalldataSequenceModel')
CALLDATA_VIEW = ('solidity_differential.check_calldata_view_helper_results', '--legacy',
                 '--transactions', '232', '--seed', '3106',
                 'Contracts.SolidityImportSmoke.CalldataViewHelperResultsSequenceModel')
SIGNATURE_CHECKER = ('solidity_differential.check_signature_checker_calldata',
                     '--cell', '0.8.34-via-ir', '--transactions', '64', '--seed', '2449',
                     'Contracts.SolidityImportSmoke.SignatureCheckerCalldataSequenceModel')
REENTRANT_WRITE = ('solidity_differential.check_reentrant_callback', '--only', 'SyntheticPostCallWrite',
                   '--transactions', '64', '--seed', '2911',
                   'Contracts.SolidityImportSmoke.PostCallWriteSequenceModel')

DELEGATE = ('solidity_differential.check_low_level_delegatecall', '--transactions', '160', '--seed', '3265',
            'Contracts.SolidityImportSmoke.LowLevelDelegatecallSequenceModel')

NONVIEW = ('solidity_differential.check_nonview_typed_call', '--case', 'word',
           '--cell', '0.8.34-via-ir', '--transactions', '144', '--seed', '2842',
           'Compiler.SolidityImport.ReentrantCallResponderMocks')
EVAL_ORDER = ('solidity_differential.check_eval_order_typed_call', '--case', 'order',
              '--cell', '0.8.28-legacy', '--transactions', '271', '--seed', '3265',
              'Compiler.SolidityImport.ReentrantCallResponderMocks')
CALL_ASSIGN = ('solidity_differential.check_call_result_assignment', '--case', 'assign',
               '--cell', '0.8.28-legacy', '--transactions', '288', '--seed', '3265',
               'Compiler.SolidityImport.ReentrantCallResponderMocks')
TRY_IN_HELPER = ('solidity_differential.check_try_in_helper', '--case', 'helper',
                 '--cell', '0.8.28-legacy', '--transactions', '337', '--seed', '3265',
                 'Compiler.SolidityImport.ReentrantCallResponderMocks')
UNCHECKED_BRANCH = ('solidity_differential.check_try_in_helper', '--case', 'unchecked',
                    '--cell', '0.8.34-via-ir', '--transactions', '301', '--seed', '3265',
                    'Compiler.SolidityImport.ReentrantCallResponderMocks')
LOOP_RETURN = ('solidity_differential.check_try_in_helper', '--case', 'loop-return',
               '--cell', '0.8.34-via-ir', '--transactions', '141', '--seed', '3265',
               'Compiler.SolidityImport.ReentrantCallResponderMocks')
NONVIEW_NARROW = ('solidity_differential.check_nonview_typed_call', '--case', 'narrow',
                  '--cell', '0.8.34-via-ir', '--transactions', '261', '--seed', '2842',
                  'Compiler.SolidityImport.ReentrantCallResponderMocks')

STATICCALL = (
    'solidity_differential.check_low_level_staticcall', '--single', '--pipeline', 'via-ir',
    '--part', 'word', '--transactions', '180', '--seed', '2948',
    'Contracts.SolidityImportSmoke.LowLevelStaticcallSequenceModel')
MSG_DATA = ('solidity_differential.check_msg_data_return', '--transactions', '60', '--seed', '3017',
            'Contracts.SolidityImportSmoke.MsgDataReturnSequenceModel')
PROXY_FACTORY = ('solidity_differential.check_proxy_factory', '--transactions', '30', '--seed', '2449',
                 'Contracts.SolidityImportSmoke.ProxyFactorySequenceModel')
THIS_VALUE = (
    'solidity_differential.check_low_level_staticcall', '--single', '--pipeline', 'via-ir',
    '--part', 'this', '--transactions', '180', '--seed', '2948',
    'Contracts.SolidityImportSmoke.ThisValueSequenceModel')
BYTE_LOAD = ('solidity_differential.check_yul_byte_buffer_load', '--pipeline', 'via-ir',
             'Contracts.SolidityImportSmoke.YulByteBufferLoadModel')
OVERLOAD_DISPATCH = ('solidity_differential.check_overload_dispatch', '--pipeline', 'via-ir',
                     'Contracts.SolidityImportSmoke.OverloadDispatchModel')
YUL_CONSTANT = ('solidity_differential.check_yul_constant_binding', '--pipeline', 'via-ir',
                'Contracts.SolidityImportSmoke.YulConstantBindingModel')
YUL_FUNCTION_NAMES = 'Compiler/SolidityImport/Lowering/YulFunctionNames.lean'
NARROW_INDEX = 'Compiler/SolidityImport/Lowering/NarrowStorageIndex.lean'


def yul_function_names(version, pipeline):
    return ('solidity_differential.check_yul_function_names', '--evm-version', version,
            '--pipeline', pipeline,
            f'Contracts.SolidityImportSmoke.YulFunctionNames{version.capitalize()}Model')


PAYLOAD_WORD = ('solidity_differential.check_yul_payload_word_load', '--pipeline', 'via-ir',
                'Contracts.SolidityImportSmoke.YulPayloadWordLoadModel')


def payload_word_rejection(row):
    return ('rejection', 'solidity_differential.check_yul_payload_word_load', row)


SELF_BALANCE = ('solidity_differential.check_self_balance_order', '--cell', '0.8.34-via-ir',
                '--transactions', '216', '--seed', '3281',
                'Compiler.SolidityImport.ReentrantCallResponderMocks')
EXPR_HELPERS = 'Compiler/SolidityImport/ExprHelpers.lean'
HAZARDS = 'Compiler/SolidityImport/Lowering/EvalOrderHazards.lean'
BYTE_PTR = ('solidity_differential.check_yul_byte_pointer_reassign', '--pipeline', 'via-ir',
            'Contracts.SolidityImportSmoke.YulBytePointerReassignModel')
BYTE_CURSOR_KECCAK = ('solidity_differential.check_yul_bytes_cursor_load_keccak', '--pipeline', 'via-ir',
                      'Contracts.SolidityImportSmoke.YulBytesCursorLoadKeccakModel')

SCRATCH_OUTPUT = 'Contracts/SolidityImportSmoke/ScratchOutputCallChecks.lean'
SCRATCH_BATCH = 'Contracts/SolidityImportSmoke/ScratchOutputBatchChecks.lean'
# The leftover word asked for by the world at the read instead of the frame's entry world.
SCRATCH_CURRENT_WORLD = (DENOTE,
    '  let some word := adversary.leftoverWord entry state.externalCallIndex\n',
    '  let some word := adversary.leftoverWord { entry with world := state.world } state.externalCallIndex\n')

CALL_ASSIGN_RETURN = '  return converted.pre.push (.letVar binding converted.expr) ++ rest\n'


# The end of `lowerInterfaceStaticCall`'s ordered argument path.
ELEMENT_CALL = '    let callPre := pre.push (.ecm mod (target.expr :: words.toList))\n'


def call_assign_early_target(selected):
    """`lowerHoistedAssignment`'s result with the target statements matching the Lean match arms
    `selected` moved before the call, when they depend on nothing that stays after it."""
    return (
        '  let mut early : Array Stmt := #[]\n'
        '  let mut late : Array Stmt := #[]\n'
        '  let mut blocked := #[binding]\n'
        '  for stmt in rest.pop do\n'
        f'    let selected := match stmt with {selected}\n'
        '    if selected && !(collectStmtNames stmt).any (blocked.contains ·) then\n'
        '      early := early.push stmt\n'
        '    else\n'
        '      late := late.push stmt\n'
        '      if let .letVar name _ := stmt then blocked := blocked.push name\n'
        '  return early ++ converted.pre.push (.letVar binding converted.expr) ++ late ++\n'
        '    rest.back?.toArray\n')


def rejection_case(case):
    """An admission-guard mutant's campaign: the pinned located rejection `case` of
    `check_signature_calldata_rejections.py` must pass unmodified and fail mutated."""
    return ('rejection', 'solidity_differential.check_signature_calldata_rejections', case)


def calldata_view_case(case):
    """An admission-guard mutant of #3106: the pinned located rejection `case` of
    `check_calldata_view_helper_results_rejections.py` must pass unmodified and fail mutated."""
    return ('rejection', 'solidity_differential.check_calldata_view_helper_results_rejections', case)


def positive_case(module, case, expected_diagnostic):
    """A positive-control admission mutant: `case` must elaborate unmodified and fail with
    `expected_diagnostic` when mutated."""
    return ('positive_control', module, case, expected_diagnostic)


def campaign_failure_case(module, options, expected, *extra_modules):
    """A mutant that a campaign without a divergence report must fail: the campaign must pass
    unmodified and fail mutated with `expected` in its output."""
    return ('campaign_failure', module, options, expected, extra_modules)


def encoded_call_campaign(*entries, cell='0.8.34-via-ir'):
    """The A/B/C campaign of #3265's encoded view calls, restricted to `entries`."""
    return ('solidity_differential.check_encoded_call_argument', '--cell', cell,
            *(option for entry in entries for option in ('--only', entry)),
            '--transactions', '64', '--seed', '3265', 'Compiler.SolidityImport.CallResponderMocks')


def element_campaign(case, *entries):
    """The A/B/C campaign of #3265's calldata element arguments, restricted to `entries`."""
    return ('solidity_differential.check_calldata_element_call_argument', '--case', case,
            '--cell', '0.8.34-via-ir', *(option for entry in entries for option in ('--only', entry)),
            '--transactions', '64', '--seed', '3265', 'Compiler.SolidityImport.CallResponderMocks')


def block_hash_campaign(case, *entries):
    """The A/B/C campaign of #3265's `blockhash(n)`, restricted to `entries`."""
    return ('solidity_differential.check_blockhash', '--case', case, '--cell', '0.8.34-via-ir',
            *(option for entry in entries for option in ('--only', entry)),
            '--seed', '3265', 'Compiler.SolidityImport.CallResponderMocks')


# The model's answer to `blockhash(n)`, and the same with other window bounds (`DenoteBlockHash`
# proves the window, so its own definition cannot be mutated).
BLOCK_HASH_READ = ('  let some hash := DenoteBlockHash.blockHashWord? state.world (wordNormalize number)\n'
                   '    | throw "block hash was not supplied"\n')


def block_hash_window(condition):
    return ('  let n := wordNormalize number\n  let current := state.world.blockNumber.val\n'
            f'  let hash := if {condition} then ((state.world.blockHashes n).map (·.val)).getD 0 else 0\n')


def guard_check_case(lean_file, expected_expr):
    """A Lean `#guard` classifier check: `lean_file` must elaborate unmodified and fail on a
    `#guard` assertion mentioning `expected_expr` when mutated."""
    return ('guard_check', lean_file, expected_expr)


# name: (file, anchor, replacement, campaign)
MUTANTS = {
    # A `call` lowered as a `staticcall`: the responders' fallback writes storage, so it fails.
    # (The opposite mutation makes the view root write state, which compilation rejects.)
    'import-yul-call-kind': (IMPORT,
        'return { pre := #[.ecm (Compiler.ECM.YulMemoryCall.module isStatic result) xs.toList],',
        'return { pre := #[.ecm (Compiler.ECM.YulMemoryCall.module true result) xs.toList],', YUL),
    # Call output over a scratch word the block did not write. A model that fixes the leftover
    # bytes to zero, one that drops the returned prefix and one that takes the word of a complete
    # return as arbitrary each fail a check of `ScratchOutputCallChecks.lean`; the admission
    # guards fail their located rejection.
    'import-scratch-leftover-zero': (IMPORT,
        'return some #[.ecm (Compiler.ECM.YulScratchLeftover.module leftover) [.literal 0],',
        'return some #[.letVar leftover (.literal 0),',
        guard_check_case(SCRATCH_OUTPUT, 'strict (returning (zeros 31)) one == some true')),
    'import-scratch-leftover-prefix': (IMPORT,
        'return { pre := leftover.push (.ecm (Compiler.ECM.YulMemoryCall.module false result)\n'
        '                     xs.toList),',
        'return { pre := leftover.push (.ecm (Compiler.ECM.YulMemoryCall.module false result)\n'
        '                     (xs.set! 4 (.literal 0)).toList),',
        guard_check_case(SCRATCH_OUTPUT, 'raw (returning [17]) junk')),
    'import-scratch-leftover-complete-return': (IMPORT,
        'return { pre := leftover.push (.ecm (Compiler.ECM.YulMemoryCall.module false result)\n'
        '                     xs.toList),',
        'return { pre := #[.ecm (Compiler.ECM.YulMemoryCall.module false result)\n'
        '                     xs.toList] ++ leftover,',
        guard_check_case(SCRATCH_OUTPUT, 'strict (returning (Denote.wordBytes 0)) w')),
    'import-scratch-leftover-shared-guard': (IMPORT,
        '  if written.testBit yulLeftoverWordBit then\n', '  if false then\n',
        ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-two-calls')),
    'import-scratch-leftover-byte-write-guard': (IMPORT,
        'let written := markYulWrittenBytes e.yulWrittenBytes off 1', 'let written := e.yulWrittenBytes',
        ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-byte-write')),
    # Two frames of a batch reach the read in equal worlds with different words on the EVM.
    'denote-scratch-leftover-current-world': (*SCRATCH_CURRENT_WORLD,
        guard_check_case(SCRATCH_BATCH, 'probeBatch traced model lastKey == some (true, 1)')),
    'denote-scratch-leftover-current-world-campaign': (*SCRATCH_CURRENT_WORLD,
        campaign_failure_case('solidity_differential.check_scratch_output_call',
            ('--batch',),
            'model differs from an EVM route given its own leftover words',
            'Contracts.SolidityImportSmoke.ScratchLeftoverWords')),
    'import-scratch-leftover-part-guard': (IMPORT,
        '      if yulMasksLeftoverWord (← get) fname args then\n', '      if false then\n',
        ('rejection', 'solidity_differential.check_yul_memory_call_rejections',
         'leftover-shifted-read')),
    # `returndatasize() >= 0x20`-guarded `staticcall(..., 0x00, 0x20)` over unwritten scratch `0x00`.
    'import-yul-staticcall-guarded-scratch-guard-drop': (IMPORT, 'if (isStatic && !allowGuardedStaticcallLeftover) || valueArg?.isSome then pure none', 'if valueArg?.isSome then pure none', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall')),
    'import-yul-staticcall-guarded-scratch-eq-bound': (IMPORT, '(yulIsReturndatasize a && (yulStrictNatLit? b).any (· ≥ 0x20)) ||', '(yulIsReturndatasize a && (yulStrictNatLit? b).any (· ≥ 0x1f)) ||', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-eq-31')),
    'import-yul-staticcall-guarded-scratch-gt-bound': (IMPORT, '| some ("gt", #[a, b]) => yulIsReturndatasize a && (yulStrictNatLit? b).any (· ≥ 0x1f)', '| some ("gt", #[a, b]) => yulIsReturndatasize a && (yulStrictNatLit? b).any (· ≥ 0x1e)', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-gt-30')),
    'import-yul-staticcall-guarded-scratch-clobber-guard': (IMPORT, 'userFns.contains fname || !yulNonClobberingBuiltins.contains fname ||', 'false ||', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-clobbered-rd')),
    'import-yul-staticcall-guarded-scratch-tail-check': (IMPORT, 'let tail := stmts.extract (i + 1) stmts.size', 'let tail := stmts.extract (i + 1) (min (i + 2) stmts.size)', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-second-unguarded')),
    'import-yul-staticcall-guarded-scratch-mload-offset-guard': (IMPORT, '| some n => if n < 0x20 then none else some false\n                    | none => none', '| some n => if n < 0x20 then none else some false\n                    | none => yulExprScratch0Safe userFns rdFresh rdGuarded false fuel a', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-bool-offset')),
    'import-yul-staticcall-guarded-scratch-user-fn-guard': (IMPORT, 'userFns.contains fname || !yulNonClobberingBuiltins.contains fname ||', '!yulNonClobberingBuiltins.contains fname ||', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-shadowed-clz')),
    'import-yul-staticcall-guarded-scratch-yul-fn-guard': (IMPORT, 'let allowGuardedStaticcall := allowGuardedStaticcall && !(← get).yulFnsGet.inFunction', 'let allowGuardedStaticcall := allowGuardedStaticcall', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-yul-fn')),
    'import-yul-staticcall-guarded-scratch-fun-fuel-guard': (IMPORT, 'private def yulDefinedFunNames : Nat → Json → Option (Array String)\n  | 0, _ => none', 'private def yulDefinedFunNames : Nat → Json → Option (Array String)\n  | 0, _ => some #[]', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-deep-shadowed-clz')),
    'import-yul-staticcall-guarded-scratch-expr-clobber-guard': (IMPORT, 'else if yulNodeMayClobberRd userFns 256 node then fold false false false args', 'else if yulNodeMayClobberRd userFns 256 node then fold false rdGuarded false args', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'leftover-staticcall-expr-call-clobber')),
    'import-yul-returndata-bubble': (IMPORT,
        'out := out.push .revertReturndata', 'out := out.push .revertEmpty', YUL),
    'import-yul-returndata-revert-prefix-len': (IMPORT, 'let revSize : Expr := if prefixLen == 0 then .localVar lenVar else .add (.localVar lenVar) (.literal prefixLen)', 'let revSize : Expr := .localVar lenVar', RETURNDATA_COPY),
    'import-yul-returndata-revert-src-offset': (IMPORT, '.returndataCopy (mkAddr copyOff) (.localVar srcVar) (.localVar lenVar),', '.returndataCopy (mkAddr copyOff) (.literal 0) (.localVar lenVar),', guard_check_case('Contracts/SolidityImportSmoke/YulReturndataCopySequenceModel.lean', 'oobHalts')),
    'import-yul-returndata-copy-temp-ptr': (EXPR_HELPERS, 'if isTemp then\n      let (res, rhs) ← yulSingleAssign? stmts[stmts.size - 1]!', 'if false then\n      let (res, rhs) ← yulSingleAssign? stmts[stmts.size - 1]!', positive_case('solidity_differential.check_yul_memory_call_rejections', 'copy-bump-first-temp', 'unsupported Yul expression statement returndatacopy')),
    'import-yul-returndata-revert-written-guard': (IMPORT, 'unless (List.range (copyOff - revOff)).all (sb.writtenBytes.testBit <| revOff + ·) do', 'unless true do', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'returndata-unwritten-free-ptr')),
    'import-yul-returndata-revert-len-guard': (IMPORT, 'unless rLit == cLit + prefixLen && optPureEq rOther? cOther? do', 'unless optPureEq rOther? cOther? do', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'returndata-revert-len-over')),
    'import-yul-returndata-revert-src-overflow-guard': (IMPORT, 'if (yulScratchConstNat? env.yulNames sbName cargs[1]!).any (· ≥ 2 ^ 64) then', 'if false then', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'returndata-src-overflow')),
    'denote-yul-call-copy-length': (DENOTE,
        'let copied := Nat.min outSize observed.returndata.length',
        'let copied := Nat.min outSize (observed.returndata.length - 1)', YUL),
    # An empty range at an offset past the range limit expands no memory on the EVM.
    'denote-yul-call-empty-range': (DENOTE,
        'if (inSize != 0 && yulMemoryCallRangeLimit < inOffset + inSize) ||',
        'if (yulMemoryCallRangeLimit < inOffset + inSize) ||', YUL),
    # Post-CALL committed world in Denote and in the re-entrant callback responder.
    'denote-yul-call-commit-world': (DENOTE,
        'let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)\n'
        '    outOffset 0 copied',
        'let world := state.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)\n'
        '    outOffset 0 copied',
        REENTRANT_WRITE),
    'reentrant-callback-commit-world': (REENTRANT_MOCK,
        'else .success (commitCallback counted result.world) (returnBytes world account) touched',
        'else .success counted (returnBytes world account) touched', REENTRANT_WRITE),
    # `atom` leaves `address(this).balance` unbound again, so a multi-value `return` reads it
    # after the next component's call, past the callee's payment (`tupleBalanceThenCall`). The
    # mutant is in `atom`: `isAtom .selfBalance = false` is pinned by a `decide` witness.
    'import-self-balance-unbound': (EXPR_HELPERS,
        '  if v.pre.isEmpty && isAtom v.expr then',
        '  if v.pre.isEmpty && (isAtom v.expr || v.expr matches .selfBalance) then', SELF_BALANCE),
    # The paying responder credits nothing in Denote: the model's balances fall behind.
    'reentrant-value-pay-caller': (REENTRANT_MOCK,
        '      let counted := answeredWorld world account valueCalls',
        '      let counted := countCall world account', SELF_BALANCE),
    'ecm-yul-call-value': (ECM,
        'YulExpr.call "call" [gas, target, .lit 0, inOffset, inSize, outOffset, outSize]',
        'YulExpr.call "call" [gas, target, .lit 1, inOffset, inSize, outOffset, outSize]', YUL),
    # Value-transferring low-level call: dropping the selfBalance debit in Denote or swapping
    # target and value in ECM compilation must diverge against the A/B/C value-call campaign.
    'denote-yul-value-call-debit': (DENOTE,
        'selfBalance := before.selfBalance - debit',
        'selfBalance := before.selfBalance', YUL_VALUE),
    'ecm-yul-value-call-swap': (ECM,
        '(.call "call" [.call "gas" [], target, value, inOffset, inSize, outOffset, outSize])]',
        '(.call "call" [.call "gas" [], value, target, inOffset, inSize, outOffset, outSize])]',
        YUL_VALUE),
    'import-void-call-code-check': (IMPORT,
        '.ite (.eq (.localVar codeSize) (.literal 0)) [.revertEmpty] []]',
        '.ite (.eq (.localVar codeSize) (.literal 0)) [] []]', VOID),
    'import-void-call-forward': (IMPORT,
        '.ite (.eq (.localVar success) (.literal 0)) [.revertReturndata] [])',
        '.ite (.eq (.localVar success) (.literal 0)) [.revertEmpty] [])', VOID),
    # `try` runs the success clause on a successful call and the catch clause on a failed one.
    'import-try-call-clauses': (IMPORT,
        'return some { condition := { pre, expr := .localVar success }, yes := yesStmts, '
        'no := noStmts,\n                  noSetup, dispatch, arms, bubble }',
        'return some { condition := { pre, expr := .localVar success }, yes := noStmts, '
        'no := yesStmts,\n                  noSetup, dispatch, arms, bubble }', VOID),
    'import-void-call-selector': (IMPORT,
        '  pre := pre ++ #[\n    .mstore (.localVar callBase) (.literal selector),\n    .forEach index words [',
        '  pre := pre ++ #[\n    .mstore (.localVar callBase) (.literal (selector + 1)),\n    .forEach index words [', VOID),
    # #2719: an `enum` conversion as a whole argument panics (0x21) out of range before the
    # call, and the selector names `enum` and `address payable` parameters `uint8` and
    # `address`. Each mutant uses a selector of the fixture's interface with the parameter
    # type string `INotified.Kind` / `address payable`, as a non-canonical encoder would.
    'import-external-enum-cast-bound': (IMPORT,
        '      [.assignVar dest a.expr] [.panicCode (.literal 0x21)]',
        '      [.assignVar dest a.expr] [.assignVar dest a.expr]', VOID),
    'import-void-call-enum-selector-type': (IMPORT,
        '  pre := pre ++ #[\n    .mstore (.localVar callBase) (.literal selector),\n    .forEach index words [',
        '  pre := pre ++ #[\n    .mstore (.localVar callBase)\n      (.literal (if selector == 0xd8bf66fa then 0x3fc59b82 else selector)),\n'
        '    .forEach index words [', VOID),
    'import-void-call-payable-selector-type': (IMPORT,
        '  pre := pre ++ #[\n    .mstore (.localVar callBase) (.literal selector),\n    .forEach index words [',
        '  pre := pre ++ #[\n    .mstore (.localVar callBase)\n      (.literal (if selector == 0xd8fa38a7 then 0x4f4101a4 else selector)),\n'
        '    .forEach index words [', VOID),
    'import-external-enum-cast-admission': (IMPORT,
        '    checkEncodingScalar inner true\n  else\n    checkEncodingScalar arg true',
        '    checkEncodingScalar node true\n  else\n    checkEncodingScalar arg true',
        positive_case('solidity_differential.check_interface_word_static_call_rejections',
                      'enum-cast-void-argument',
                      'fallible enum conversion in ABI encoding argument is unsupported')),
    'import-void-call-calldata-start': (IMPORT,
        '    .letVar dataPtr (.add (.localVar callBase) (.literal 28)),\n    .letVar dataSize (.add payloadSize (.literal 4))]',
        '    .letVar dataPtr (.add (.localVar callBase) (.literal 27)),\n    .letVar dataSize (.add payloadSize (.literal 4))]', VOID),
    'import-void-call-calldata-size': (IMPORT,
        '.letVar dataSize (.add payloadSize (.literal 4))]',
        '.letVar dataSize (.add payloadSize (.literal 3))]', VOID),
    # `ecrecover`: the ABI words (hash, v, r, s) in order, and the 160-bit result mask.
    'import-ecrecover-word-order': (IMPORT,
        'pre := pre.push (.mstore (.add (.localVar ptr) (.literal (32 * index))) word)',
        'pre := pre.push (.mstore (.add (.localVar ptr) (.literal (32 * (3 - index)))) word)',
        ECRECOVER),
    # A plain local argument left unbound is read after a later argument reassigns it.
    'import-ecrecover-argument-copy': (IMPORT,
        'pre := pre ++ converted.pre.push (.letVar word value)\n    words := words.push (.localVar word)',
        'pre := pre ++ converted.pre\n    words := words.push value', ECRECOVER),
    # A dirty `uint8` word (assigned in inline assembly) reaches the precompile uncleaned.
    'import-ecrecover-v-cleanup': (IMPORT,
        'let value := if paramTy == "uint8" then .bitAnd converted.expr (.literal 255)',
        'let value := if paramTy == "uint8x" then .bitAnd converted.expr (.literal 255)', ECRECOVER),
    'import-ecrecover-address-mask': (IMPORT,
        '.letVar result (.bitAnd (.mload (.literal 0)) (.literal (2 ^ 160 - 1)))]',
        '.letVar result (.bitAnd (.mload (.literal 0)) (.literal (2 ^ 159 - 1)))]', ECRECOVER),
    # The harness precompile program: high `s` is accepted, `v` selects the parity of `y`.
    'mock-ecrecover-high-s': (PRECOMPILE,
        'unless (v == 27 || v == 28) && 0 < r && r < n && 0 < s && s < n do none',
        'unless (v == 27 || v == 28) && 0 < r && r < n && 0 < s && s ≤ n / 2 do none', ECRECOVER),
    'mock-ecrecover-parity': (PRECOMPILE,
        'let y := if beta % 2 == v - 27 then beta else p - beta',
        'let y := if beta % 2 != v - 27 then beta else p - beta', ECRECOVER),
    # Yul `calldataload` over a root `bytes calldata` parameter (#2920): the `add` literal is
    # dropped (r, s and v all read the first word), or the offset is the head word, not the
    # payload start.
    'import-calldataload-offset-literal': (IMPORT,
        'return some (.add base (.literal k))', 'return some base', SIGNATURE),
    'import-calldataload-offset-binding': (IMPORT,
        'e.yulNames.insert (yulCalldataOffsetKey src) (.localVar cb.dataBinding)',
        'e.yulNames.insert (yulCalldataOffsetKey src) (.localVar cb.headerBinding)', SIGNATURE),
    # Admission guards: a calldata slice's payload offset and a literal at or above 2^64.
    'import-calldataload-root-guard': (IMPORT,
        '!cb.inMemory && cb.offsetBinding != "" && cb.dataBinding != "" then',
        '!cb.inMemory && cb.dataBinding != "" then', rejection_case('slice-argument')),
    # `bytes calldata` views set by inline assembly in multi-return helpers (#3106): the zero
    # value of an unassigned half and the word each Yul assignment writes (A/B/C), then each
    # admission guard against its pinned located rejection.
    'import-calldata-view-zero-offset': (IMPORT,
        'pre := pre ++ #[.letVar off .calldatasize, .letVar len (.literal 0)]',
        'pre := pre ++ #[.letVar off (.literal 0), .letVar len (.literal 0)]', CALLDATA_VIEW),
    'import-calldata-view-assign-target': (IMPORT,
        'return .assignVar (if suffix == some "offset" then offB else lenB) rhsVal.expr',
        'return .assignVar (if suffix == some "length" then offB else lenB) rhsVal.expr',
        CALLDATA_VIEW),
    'import-calldata-view-use-guard': (IMPORT,
        '      else if env.calldataViews.contains n then\n',
        '      else if false then\n', calldata_view_case('index')),
    'import-calldata-view-buffer-guard': (IMPORT,
        '      if (← get).calldataViews.contains id.toNat then\n        failAt j calldataViewUseMessage',
        '      if false then\n        failAt j calldataViewUseMessage', calldata_view_case('hash')),
    # A view's offset taken as a root payload offset: `calldataload` at a view offset that
    # wraps below 4 would skip the selector-byte rebuild (A/B/C, `loads`).
    'import-calldata-view-calldataload-key': (IMPORT,
        'e.yulNames.insert (yulCalldataViewOffsetKey src) (.localVar offB)',
        'e.yulNames.insert (yulCalldataOffsetKey src) (.localVar offB)',
        CALLDATA_VIEW),
    # Yul `calldataload` at any other word (#3106): without the rebuild of the selector bytes
    # below 4, or with it skipped for a literal below 4, the model's word differs (A/B/C).
    'import-calldataload-low-word': (IMPORT,
        '.ite (.lt x (.literal 4)) [.assignVar w low]',
        '.ite (.literal 0) [.assignVar w low]', CALLDATA_VIEW),
    'import-calldataload-literal-shortcut': (IMPORT,
        'if 4 ≤ n then return { pre := v.pre, expr := .calldataload v.expr }',
        'if 0 ≤ n then return { pre := v.pre, expr := .calldataload v.expr }', CALLDATA_VIEW),
    'import-calldata-view-return-guard': (IMPORT,
        '    if ← stmtContainsReturn body then\n'
        '      failAt fn "a multi-return helper with a bytes calldata result',
        '    if false then\n'
        '      failAt fn "a multi-return helper with a bytes calldata result',
        calldata_view_case('return-in-helper')),
    'import-calldata-view-unnamed-guard': (IMPORT,
        '      if rname == "" then\n'
        '        failAt r "an unnamed bytes calldata result',
        '      if false then\n'
        '        failAt r "an unnamed bytes calldata result',
        calldata_view_case('unnamed-result')),
    'import-calldata-view-elided-guard': (IMPORT,
        'if decls.any (·.isNull) && retExprs.any (fun (_, ty) => ty == calldataViewResultTag) then',
        'if false then', calldata_view_case('elided')),
    'import-calldata-view-reassigned-guard': (IMPORT,
        'if (← get).bodyAssigned.contains id then\n'
        '          failAt d "a reassigned bytes calldata view local',
        'if false then\n'
        '          failAt d "a reassigned bytes calldata view local',
        calldata_view_case('reassigned')),
    # Low-level `staticcall` (#2948): the target, the payload range, the returndata copy and the
    # empty-returndata branch; `this` as a value (#2947) is the contract's own address.
    'import-staticcall-target': (IMPORT,
        'target.pre.push (.letVar targetVar target.expr) ++ payload.pre',
        'target.pre.push (.letVar targetVar .caller) ++ payload.pre',
        STATICCALL),
    'import-staticcall-payload-size': (IMPORT,
        '    .letVar inSize payload.size,\n',
        '    .letVar inSize (.shr (.literal 1) payload.size),\n', STATICCALL),
    'import-staticcall-returndata-copy': (IMPORT,
        '.returndataCopy (.localVar data) (.literal 0) (.localVar size)])]',
        '.returndataCopy (.localVar data) (.literal 0) (.literal 0)])]', STATICCALL),
    'import-staticcall-returndata-length': (IMPORT,
        '    .letVar size .returndataSize,\n'
        '    .letVar data (.literal 128),\n',
        '    .letVar size (.shr (.literal 1) .returndataSize),\n'
        '    .letVar data (.literal 128),\n', STATICCALL),
    # A `bytes4` selector value (#2948 repro): its four left-aligned bytes are the prefix.
    'import-selector-value-mask': (IMPORT,
        '    let mask := cleanHelperResultExpr "bytes4" value\n'
        '    let word := if (← get).viaIR then value.expr else mask',
        '    let word := Expr.bitAnd value.expr (.literal (0xffffff * 16 ^ 58))', STATICCALL),
    'import-this-value-address': (IMPORT,
        '        return .expr { pre := #[], expr := .contractAddress }',
        '        return .expr { pre := #[], expr := .caller }', THIS_VALUE),
    # Admission guards: effectful selector values, reassigned return data, and Yul word loads.
    'import-selector-value-effect-guard': (IMPORT,
        '    unless ty.startsWith "literal_string " do\n'
        '      checkEncodingScalar j\n'
        '    let value ← atom (← lowerConverted "bytes4" j)',
        '    let value ← atom (← lowerConverted "bytes4" j)',
        ('rejection', 'solidity_differential.check_low_level_staticcall_rejections',
         'selector-value-effect')),
    'import-staticcall-reassigned-guard': (IMPORT,
        'if (← get).bodyAssigned.contains id then\n'
        '            failAt d "reassigned low-level staticcall',
        'if false then\n'
        '            failAt d "reassigned low-level staticcall',
        ('rejection', 'solidity_differential.check_low_level_staticcall_rejections',
         'staticcall-reassigned-data')),
    # Low-level call results assigned to pre-declared locals (`CallResultBinding.assign`):
    # The block rule of the definite-revert analysis: dropping the sequential stop at a
    # `return`/`break`/`continue` restores `stmts.anyM`, so a helper that returns on one path
    # and reverts on another is treated as always reverting and the caller's next statement is
    # rejected. The `early-return-helper-caller` positive control must fail with that
    # diagnostic.
    # `callvalue()` must be the frame's value, not a constant.
    'import-yul-callvalue-zero': (IMPORT,
        '      | "callvalue", #[] => pure { pre, expr := .msgValue }\n',
        '      | "callvalue", #[] => pure { pre, expr := .literal 0 }\n',
        ('guard_check', 'Contracts/SolidityImportSmoke/TerminalForwardChecks.lean',
         'runAt "valueOf" [] 5')),
    # The raw slice return must send exactly `size` bytes, not one fewer.
    'import-raw-return-length': (DENOTE,
        '  let bytes := (List.range size).map fun index =>\n',
        '  let bytes := (List.range (size - 1)).map fun index =>\n',
        ('guard_check', 'Contracts/SolidityImportSmoke/ByteExactReturnChecks.lean',
         'runAt "slice"')),
    # A selector is a full four-byte word: truncating it to 31 bits turns every selector with the
    # high bit set into a non-match, so the call falls back instead of reaching the function.
    'raw-dispatch-selector-width': (RAWDISPATCH,
        '  ((bytes.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0) % 2 ^ 32',
        '  ((bytes.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0) % 2 ^ 31',
        ('guard_check', 'Contracts/SolidityImportSmoke/RawDispatchChecks.lean',
         'routes table (bytes4 selNamed)')),
    # The self-only exceptions must require `address(this)` as the delegate target.
    'import-self-delegate-target': (TRANSPORT,
        '  isClosedSelfDelegateCall mod &&\n'
        '    (match args with\n'
        '     | .contractAddress :: _ => true\n'
        '     | _ => false)\n',
        '  isClosedSelfDelegateCall mod\n',
        ('guard_check', 'Contracts/SolidityImportSmoke/TerminalForwardChecks.lean',
         'isClosedSelfDelegateCallTo')),
    'import-stmt-always-reverts-order': (IMPORT,
        '    if (← stmtContainsReturnM child) || (← stmtContainsJumpM "Break" child) ||\n'
        '        (← stmtContainsJumpM "Continue" child) then\n'
        '      return false\n',
        '    if false then\n'
        '      return false\n',
        ('positive_control', 'solidity_differential.check_early_return_helper_rejections',
         'early-return-helper-caller', 'statement after root return')),
    # The returndata sequence itself (`extractReturndataInto`) is shared by every call form
    # after the refactor, so it is mutated on the declaration campaigns that already own it
    # (`import-value-free-call-returndata-size`, `import-staticcall-returndata-copy`); a
    # duplicate assignment-path mutant of the same lines would only repeat them. An
    # allocation-advance mutant (`roundUp(size)` -> `(size + 30) / 32`, observable in solc
    # only when `size % 32 == 1`) was measured against `payloadAfterAllocation` and survives
    # the A/B/C campaign, so it is not registered as a guard.
    # 1. Binding a constant success bit instead of the transport's answer hides every failure.
    'import-assignment-success-bit': (IMPORT,
        '        | failAt d "low-level call success must be assigned to a bool local declared earlier"\n'
        '      pure #[.assignVar binding value]',
        '        | failAt d "low-level call success must be assigned to a bool local declared earlier"\n'
        '      pure #[.assignVar binding (.literal 1)]', ASSIGNMENT),
    # 3. Dropping the declaration/assignment exclusivity admits a buffer bound twice.
    'import-assignment-reassigned-guard': (IMPORT,
        '  if (← get).bodyAssigned.contains id then\n'
        '    failAt d "reassigned call return data locals are outside this slice"',
        '  if false then\n'
        '    failAt d "reassigned call return data locals are outside this slice"',
        ('rejection', 'solidity_differential.check_low_level_staticcall_rejections',
         'assignment-reassigned-declaration')),
    'import-staticcall-yul-mload-guard': (IMPORT,
        '  checkYulByteWordLoads lowered.1\n',
        '  pure ()\n',
        ('rejection', 'solidity_differential.check_low_level_staticcall_rejections',
         'staticcall-yul-mload')),
    # A wide `add` literal taken as a root payload offset: `add(blob.offset, k)` wrapping to
    # offset 1 would skip the selector-byte rebuild (A/B/C, `loads`).
    'import-calldataload-literal-bound': (IMPORT,
        'unless k < 2^64 do return none', 'unless k < 2^256 do return none', CALLDATA_VIEW),
    # OZ 5 `SignatureChecker.isValidERC1271SignatureNowCalldata` (#2920):
    # 1. Allowing 32-byte length round-up without a trailing zero-word mstore must fail the
    #    pinned located rejection `rounded-without-trailing-zero`.
    'import-erc1271-calldata-trailing-zero-guard': (IMPORT,
        '  if hasTrailingZeroWord && idx < stmts.size then',
        '  if idx < stmts.size then',
        ('rejection', 'solidity_differential.check_signature_checker_calldata_rejections',
         'rounded-without-trailing-zero')),
    # 2. Tightening `gt(returndatasize(), 0x1f)` to `gt(returndatasize(), 0x20)` breaks exact
    #    32-byte ERC-1271 magic-value responses and must diverge on A/B/C.
    'import-erc1271-calldata-rdsize-guard': (IMPORT,
        '            if k ≥ 0x1f then rdGuard? := some (.gt .returndataSize (.literal k), a); continue',
        '            if k ≥ 0x1f then rdGuard? := some (.gt .returndataSize (.literal 0x20), a); continue',
        SIGNATURE_CHECKER),
    # Post-CALL transport-barrier classifiers (`TransportBarriers.lean`):
    # 1. Dropping closed-CALL erasure in `eraseClosedInteractions` causes `write-after-call` to
    #    hit the located defense-in-depth rejection at `Import.lean`.
    'transport-erase-closed-interactions': (TRANSPORT,
        'if isClosedCallTransport mod then .letVar (mod.resultVars.headD "") (.literal 0)',
        'if false then .letVar (mod.resultVars.headD "") (.literal 0)',
        positive_case('solidity_differential.check_reentrant_callback_rejections',
                      'write-after-call',
                      'storage reads, storage writes and logs after an external CALL are '
                      'supported only when every external interaction of the function is a '
                      'closed transport')),
    # 2. Dropping the CEI-after-erasure conjunct in `onlyClosedCallStateWindows` causes the
    #    classifier `#guard` on `[closedCall, .internalCall "helper" [], write]` to fail.
    'transport-only-closed-call-state-windows': (TRANSPORT,
        '(Compiler.CompilationModel.stmtListCEIViolation erased false).isNone &&',
        'true &&',
        guard_check_case('Contracts/SolidityImportSmoke/PostCallStateAccessChecks.lean',
                         '!onlyClosedCallStateWindows')),
    # 3. Dropping the no-persistent-write-or-log guard in `onlySelfDelegatePostCheckWindows`
    #    causes the classifier `#guard` on `[selfDelegateStmt, persistentWrite]` to fail.
    # A raw storage-array read (an array-valued mapping member of a namespaced struct) after a
    # typed call that the post-call classifiers no longer see: the open window loses its flags.
    'transport-post-call-raw-array-read': (TRANSPORT,
        '| .storageArrayLength _\n    | .storageArrayElement _ _ | .tload _',
        '| .storageArrayLength _\n    | .tload _',
        guard_check_case('Contracts/SolidityImportSmoke/NamespacedMappingArrayChecks.lean',
                         'flags ir "pingThenLast"')),
    'transport-self-delegate-post-persistent-write': (TRANSPORT,
        'noPersistentWriteOrLogAfterSelfDelegateList transientFields false body &&',
        'true &&',
        guard_check_case('Contracts/SolidityImportSmoke/SelfDelegateBatchChecks.lean',
                         '!onlySelfDelegatePostCheckWindows')),
    # 4. Erasing arbitrary-target `YulMemoryDelegateCall` instead of `.contractAddress`-only
    #    `isClosedSelfDelegateStmt` causes `[foreignDelegateStmt, transientReset]` to pass.
    'transport-self-delegate-target-check': (TRANSPORT,
        'if isClosedSelfDelegateStmt s then .letVar (mod.resultVars.headD "") (.literal 0)',
        'if isClosedSelfDelegateCall mod then .letVar (mod.resultVars.headD "") (.literal 0)',
        guard_check_case('Contracts/SolidityImportSmoke/SelfDelegateBatchChecks.lean',
                         '!onlySelfDelegatePostCheckWindows')),
    # Post-delegatecall storage-free log window guards (`onlyClosedPostDelegateLogWindows`):
    'transport-post-delegate-log-window': (TRANSPORT,
        'onlyLogAfterDelegateList false body &&', 'true &&',
        guard_check_case('Contracts/SolidityImportSmoke/PostDelegatecallEventChecks.lean',
                         '!onlyClosedPostDelegateLogWindows')),
    'transport-post-delegate-log-storage-guard': (TRANSPORT,
        '| .emit _ values => values.all exprStorageFree', '| .emit _ _ => true',
        guard_check_case('Contracts/SolidityImportSmoke/PostDelegatecallEventChecks.lean',
                         '!onlyClosedPostDelegateLogWindows')),
    'transport-post-delegate-log-loop-guard': (TRANSPORT,
        '!b.any stmtContainsClosedDelegateCall &&', 'true &&',
        guard_check_case('Contracts/SolidityImportSmoke/PostDelegatecallEventChecks.lean',
                         '!onlyClosedPostDelegateLogWindows')),
    'transport-post-delegate-log-cei-guard': (TRANSPORT,
        '(Compiler.CompilationModel.stmtListCEIViolation erasedDelegate false).isNone &&', 'true &&',
        guard_check_case('Contracts/SolidityImportSmoke/PostDelegatecallEventChecks.lean',
                         '!onlyClosedPostDelegateLogWindows')),
    # External `try` with typed catch clauses (#2700): each mutant must fail an Anvil-derived
    # observation `#guard` of `TryCatchClauseChecks.lean`.
    # `Error(string)` decoding starts at 0x43 bytes instead of 0x44 (a 67-byte payload with a
    # zero head offset would decode).
    'import-try-error-min-size': (IMPORT,
        '[.ite (.lt .returndataSize (.literal 0x44)) []',
        '[.ite (.lt .returndataSize (.literal 0x43)) []',
        guard_check_case('Contracts/SolidityImportSmoke/TryCatchClauseChecks.lean', 'agrees')),
    # `Panic(uint256)` needs 37 bytes instead of 36.
    'import-try-panic-min-size': (IMPORT,
        '[.ite (.gt .returndataSize (.literal 0x23))',
        '[.ite (.gt .returndataSize (.literal 0x24))',
        guard_check_case('Contracts/SolidityImportSmoke/TryCatchClauseChecks.lean', 'agrees')),
    # Without a fallback clause, an untaken failure reverts with no data instead of its own.
    'import-try-bubble': (IMPORT,
        'if parts.bubble then pure (#[Stmt.revertReturndata], true)',
        'if parts.bubble then pure (#[Stmt.revertEmpty], true)',
        guard_check_case('Contracts/SolidityImportSmoke/TryCatchClauseChecks.lean', 'agrees')),
    # The reason's bytes start at its length word instead of after it.
    'import-try-reason-pointer': (IMPORT,
        'return #[.letVar size (.mload message), .letVar pointer (.add message (.literal 32))]',
        'return #[.letVar size (.mload message), .letVar pointer message]',
        guard_check_case('Contracts/SolidityImportSmoke/TryCatchClauseChecks.lean', 'agrees')),
    # Custom errors with `string` / `bytes` parameters (#3029): each mutant must fail an
    # Anvil-derived observation `#guard` of `CustomErrorDynamicChecks.lean`.
    # The revert data starts with another selector than the declaration's `errorSelector`.
    'import-custom-error-dynamic-selector': (IMPORT,
        '        [.literal (selector * 2 ^ 224)]).toArray,',
        '        [.literal ((selector + 1) * 2 ^ 224)]).toArray,',
        guard_check_case('Contracts/SolidityImportSmoke/CustomErrorDynamicChecks.lean', 'agrees')),
    # `require(c, E(s))` reverts when `c` holds instead of when it fails.
    'import-custom-error-dynamic-require-branch': (IMPORT,
        '      return condition.pre.push (.ite condition.expr [] stmts.toList)',
        '      return condition.pre.push (.ite condition.expr stmts.toList [])',
        guard_check_case('Contracts/SolidityImportSmoke/CustomErrorDynamicChecks.lean', 'agrees')),
    # State-changing typed interface calls (#2842). A `nonpayable` tuple call issued as a
    # `staticcall`: a callee that writes its counter (or re-enters) fails, the source succeeds.
    # Value-free `target.call(payload)` declarations: the transport is the closed value-free
    # memory call, so a `staticcall` mutant fails against responders whose fallback writes
    # storage, a payload-size mutant changes the calldata the recording responder sees, a
    # returndata-size mutant changes every `data.length` read, admitting a strict validation into
    # the two-statement optional-bool sequence makes an empty answer pass, and dropping the
    # reassigned-returndata guard turns its located rejection into a successful import.
    'import-value-free-call-kind': (IMPORT,
        '    else Compiler.ECM.YulMemoryCall.module false result',
        '    else Compiler.ECM.YulMemoryCall.module true result', VALUE_FREE),
    'import-value-free-call-payload-size': (IMPORT,
        '    (.ecm module [target.expr, payloadPtr.expr, payloadSize.expr, .literal 0, .literal 0])',
        '    (.ecm module [target.expr, payloadPtr.expr, (.add payloadSize.expr (.literal 1)),'
        ' .literal 0, .literal 0])', VALUE_FREE),
    'import-value-free-call-returndata-size': (IMPORT,
        '  return #[\n    bindValue size .returndataSize,\n    bindValue pointer (.literal 0x80),',
        '  return #[\n    bindValue size (.add .returndataSize (.literal 1)),\n'
        '    bindValue pointer (.literal 0x80),', VALUE_FREE),
    'import-value-free-call-validation-guard': (IMPORT,
        'unless ← isOptionalBoolValidation validation dataId do',
        'unless true do', VALUE_FREE),
    'import-value-free-call-reassigned-guard': (IMPORT,
        '  if (← get).bodyAssigned.contains id then\n'
        '    failAt d "reassigned call return data locals are outside this slice"',
        '  if false then\n'
        '    failAt d "reassigned call return data locals are outside this slice"',
        ('rejection', 'solidity_differential.check_external_code_and_low_level_call_rejections',
         'reassigned-returndata')),
    # An external interface call inside an internal `view` helper reads no caller storage enum,
    # so its result is not an effectful ABI-encoding argument. Restoring the old guard makes that
    # positive control reject again with the binary-encoding diagnostic.
    'import-storage-enum-read-external-guard': (IMPORT,
        'if internalCallee && env.funs.contains targetId then bodyHas targetId',
        'if env.funs.contains targetId then bodyHas targetId',
        positive_case('solidity_differential.check_external_code_and_low_level_call_rejections',
                      'external-flag-argument',
                      'effectful ABI encoding argument is unsupported')),
    'import-nonview-multi-call-kind': (IMPORT,
        '    .ecm (Compiler.ECM.YulMemoryCall.module (!isNonpayable) success)',
        '    .ecm (Compiler.ECM.YulMemoryCall.module true success)', NONVIEW),
    # The parameterless single-word call is no longer admitted: the route requires a parameter
    # again (#3022's mutant, retargeted onto the route's current condition).
    'import-nonview-zero-param-admission': (IMPORT,
        '    callWordGuard?.any fun guard => !env.abiCoderV1 || guard.isNone',
        '    !params.isEmpty && callWordGuard?.any fun guard => !env.abiCoderV1 || guard.isNone',
        positive_case('solidity_differential.check_nonview_typed_call_rejections',
                      'zero-param-word',
                      'typed interface calls to non-view functions are outside this slice')),
    # The single-word call route is gated on the contract having state variables again.
    'import-nonview-state-gate': (IMPORT,
        '  let isNonpayableCallback := isCallMutability &&',
        '  let isNonpayableCallback := !env.stateVars.isEmpty && isCallMutability &&',
        positive_case('solidity_differential.check_nonview_typed_call_rejections',
                      'stateless-zero-param-word',
                      'typed interface calls to non-view functions are outside this slice')),
    # `return msg.data` (#3017): the returned length is the calldata size, and the copy into
    # memory covers every calldata word, not only the first.
    'import-msgdata-return-length': (IMPORT,
        '#[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding buf.size] ++ env.rootPost).push',
        '#[Stmt.letVar dataBinding buf.pointer, Stmt.letVar lenBinding (.literal 32)] ++ env.rootPost).push',
        MSG_DATA),
    'import-msgdata-buffer-words': (IMPORT,
        'let wordCount := Expr.div (.add .calldatasize (.literal 31)) (.literal 32)',
        'let wordCount := Expr.literal 1', MSG_DATA),
    # Sibling evaluation order beside a typed call (#3265). 1. The value of an ordered helper
    # argument is no longer bound at its position: the result of an internal helper on the call's
    # left (`_bump()`, which returns `total`) is read after the call and its re-entrant `poke`
    # (`argsBumpThenCall`).
    'import-eval-order-call-args-read-late': (IMPORT,
        '      else if orderedStatefulArgs && !(val.pre.isEmpty && (val.expr matches .literal _)) then',
        '      else if false && orderedStatefulArgs then', EVAL_ORDER),
    # 2. The argument preludes run right to left: an internal helper on the call's right
    # (`_bump()`) runs before the call and its re-entrant `poke` (`argsCallThenBump`).
    'import-eval-order-call-args-swap-order': (IMPORT,
        '        (fun acc v => match v with | .scalar s => acc ++ s.pre | _ => acc) #[]',
        '        (fun acc v => match v with | .scalar s => s.pre ++ acc | _ => acc) #[]', EVAL_ORDER),
    # 3. A multi-value helper `return` runs its components right to left (`tupleReadThenCall`).
    'import-eval-order-tuple-swap-order': (IMPORT,
        '                pre := pre ++ v.pre\n                let finalExpr ← match v.expr with\n'
        '                  | .localVar name => do\n'
        '                      if isMutableLocalBinding (← get) name then\n'
        '                        let snap ← fresh\n'
        '                        pre := pre.push (.letVar snap (.localVar name))\n'
        '                        pure (.localVar snap)\n'
        '                      else\n'
        '                        pure v.expr\n'
        '                  | .literal n => pure (.literal n)\n',
        '                pre := v.pre ++ pre\n                let finalExpr ← match v.expr with\n'
        '                  | .localVar name => do\n'
        '                      if isMutableLocalBinding (← get) name then\n'
        '                        let snap ← fresh\n'
        '                        pre := pre.push (.letVar snap (.localVar name))\n'
        '                        pure (.localVar snap)\n'
        '                      else\n'
        '                        pure v.expr\n'
        '                  | .literal n => pure (.literal n)\n', EVAL_ORDER),
    # A typed call's result assigned to an element or a member (#3265). The first two run part of
    # the target before the call: each moves the target statements it selects, except the final
    # write and whatever depends on the right-hand side's temporary or on a statement that stays.
    # 1. The index or key, the base slot and the bounds check run before the call (raw slot reads
    # stay): `storageElement` uses the index and the length from before `poke`.
    'import-call-assign-bounds-before-call': (IMPORT, CALL_ASSIGN_RETURN,
        call_assign_early_target('| .letVar _ (.storageArrayElement _ _) => false | _ => true'),
        CALL_ASSIGN),
    # 2. Only the packed slot read (and the literal slot it reads) runs before the call:
    # `packedNamespaced` writes back the neighbour from before `poke`.
    'import-call-assign-packed-read-before-call': (IMPORT, CALL_ASSIGN_RETURN,
        call_assign_early_target(
            '| .letVar _ (.storageArrayElement _ _) => true | .letVar _ (.literal _) => true '
            '| _ => false'),
        CALL_ASSIGN),
    # 3. The write is dropped: the call runs, the element or member keeps its old word.
    'import-call-assign-drop-write': (IMPORT, CALL_ASSIGN_RETURN,
        '  return converted.pre.push (.letVar binding converted.expr)\n', CALL_ASSIGN),
    # Typed view calls inside encoded arguments (#3265). An `abi.encodeCall` argument's call runs
    # after the arguments on its right: the wrong failure wins.
    'import-encoded-call-after-sibling': (IMPORT,
        '        pre := pre ++ value.pre ++ snapPre\n        words := words ++ [snapped]\n'
        '  return (pre, words)\n',
        '        pre := value.pre ++ snapPre ++ pre\n        words := words ++ [snapped]\n'
        '  return (pre, words)\n', encoded_call_campaign('encodeCallData')),
    # The same in an outer typed call's argument list.
    'import-encoded-call-after-typed-sibling': (IMPORT,
        '      let value ← atom raw\n      pre := pre ++ value.pre\n'
        '      let word := cleanHelperResultExpr targetTy value\n      if ordered',
        '      let value ← atom raw\n      pre := value.pre ++ pre\n'
        '      let word := cleanHelperResultExpr targetTy value\n      if ordered', encoded_call_campaign('putCallThenGuard')),
    # The inner call still runs, but its result is dropped from the encoded words.
    'import-encoded-call-result-dropped': (IMPORT,
        '        pre := pre ++ value.pre ++ snapPre\n        words := words ++ [snapped]\n'
        '  return (pre, words)\n',
        '        pre := pre ++ value.pre ++ snapPre\n'
        '        words := words ++ [if value.pre.isEmpty then snapped else .literal 0]\n'
        '  return (pre, words)\n', encoded_call_campaign('encodeCallData')),
    # The encoding buffer's head is allocated before the arguments' calls, not after them.
    'import-encoded-call-buffer-first': (IMPORT,
        '    pre := pre ++ (AbiEncoding.reserve pointer headFinish '
        '(.literal (32 * headWords.size))).toArray\n',
        '    pre := (AbiEncoding.reserve pointer headFinish '
        '(.literal (32 * headWords.size))).toArray ++ pre\n', encoded_call_campaign('encodeCallBytes')),
    # Legacy runs a `using for` receiver before the arguments, as via-IR does.
    'import-attached-receiver-first': (IMPORT,
        '  if receiverLast then\n'
        '    pre := pre.extract receiverEnd pre.size ++ pre.extract 0 receiverEnd\n',
        '', encoded_call_campaign('receiverHashed', cell='0.8.34-legacy')),
    # A `nonpayable` inner call is admitted as if it were `view`; a call in an index is admitted.
    'import-encoded-call-view-guard': (IMPORT,
        '  return isView && !statefulCallIn j env && !assignmentIn j && !memoryWriteIn j env\n',
        '  return isView || !assignmentIn j\n',
        ('rejection', 'solidity_differential.check_encoded_call_argument_rejections',
         'nonview-encode-call')),
    'import-encoded-call-index-guard': (IMPORT,
        '  rejectEncodedInterfaceCall index\n', '',
        ('rejection', 'solidity_differential.check_encoded_call_argument_rejections', 'index')),
    # Calldata elements as typed call arguments (#3265). 1. The arguments' checks (index bounds,
    # dirty words, divisors) run after the call: a callee is entered, or its failure wins.
    'import-element-argument-check-after-call': (IMPORT, ELEMENT_CALL,
        '    let isCheck : Stmt → Bool := fun | .ite .. => true | _ => false\n'
        '    let callPre := (pre.filter (!isCheck ·)).push (.ecm mod (target.expr :: words.toList)) ++\n'
        '      pre.filter isCheck\n', element_campaign('view', 'word', 'narrowPair')),
    # 2. The checks are lost: an index out of range reads past the array.
    'import-element-argument-check-dropped': (IMPORT, ELEMENT_CALL,
        '    let isCheck : Stmt → Bool := fun | .ite .. => true | _ => false\n'
        '    let callPre := (pre.filter (!isCheck ·)).push (.ecm mod (target.expr :: words.toList))\n',
        element_campaign('view', 'word')),
    # 3. The arguments are evaluated right to left: the wrong failure wins.
    'import-element-argument-order': (IMPORT,
        '        pre := pre ++ word.pre\n        words := words.push word.expr\n',
        '        pre := word.pre ++ pre\n        words := words.push word.expr\n',
        element_campaign('view', 'indexThenDivision', 'divisionThenIndex')),
    # 4. The callee's code is checked before the arguments of a call without return values.
    'import-element-argument-after-code-check': (IMPORT,
        '  let mut pre := target.pre\n  -- `I(a).f{value: v}(args)`: both pipelines',
        '  let early ← fresh\n'
        '  let mut pre := target.pre ++ (if codeCheck then #[\n'
        '    .ecm (Compiler.ECM.SolidityExtCodeSize.module early) [target.expr],\n'
        '    .ite (.eq (.localVar early) (.literal 0)) [.revertEmpty] []] else #[])\n'
        '  -- `I(a).f{value: v}(args)`: both pipelines', element_campaign('call', 'note')),
    # 5. A storage element is admitted with the calldata ones.
    'import-element-argument-location-guard': (IMPORT,
        '      ty.endsWith " calldata" || ty.endsWith " memory") &&\n',
        '      ty.endsWith " calldata" || ty.contains " storage" || ty.endsWith " memory") &&\n',
        ('rejection', 'solidity_differential.check_calldata_element_call_argument_rejections',
         'storage-element')),
    # 6. Under ABI coder v1, elements whose word legacy code cleans are admitted too.
    'import-element-argument-coder-v1': (IMPORT,
        '  if hasElementArg && env.abiCoderV1 then\n', '  if hasElementArg && false then\n',
        ('rejection', 'solidity_differential.check_calldata_element_call_argument_rejections',
         'coder-v1-memory-element')),
    # `blockhash(n)` (#3265).
    # 1-4. The 256-block window: one block too long, one too short, the current block included, no window.
    'denote-block-hash-window-long': (DENOTE, BLOCK_HASH_READ,
        block_hash_window('n < current ∧ current ≤ n + 257'), block_hash_campaign('builtin', 'hashOf')),
    'denote-block-hash-window-short': (DENOTE, BLOCK_HASH_READ,
        block_hash_window('n < current ∧ current ≤ n + 255'), block_hash_campaign('builtin', 'hashOf')),
    'denote-block-hash-current-block': (DENOTE, BLOCK_HASH_READ,
        block_hash_window('n ≤ current ∧ current ≤ n + 256'), block_hash_campaign('builtin', 'hashOf')),
    'denote-block-hash-no-window': (DENOTE, BLOCK_HASH_READ,
        block_hash_window('True'), block_hash_campaign('builtin', 'hashOf')),
    # 5. A hash the world does not supply reads as `0`.
    'denote-block-hash-missing-is-zero': (DENOTE, BLOCK_HASH_READ,
        block_hash_window('n < current ∧ current ≤ n + 256'),
        ('campaign_failure', 'solidity_differential.check_blockhash',
         ('--case', 'builtin', '--cell', '0.8.34-via-ir', '--only', 'hashOf'),
         'a missing block hash was answered', ['Compiler.SolidityImport.CallResponderMocks'])),
    # 6. The block number runs after the other packed arguments: the wrong failure wins.
    'import-block-hash-late-argument': (IMPORT,
        '    pre := pre ++ buffer.pre\n    buffers := buffers.set! idx buffer\n'
        '  for (idx, name, slot, arg) in deferred do\n',
        '    pre := if (field? arg "expression").bind (optStr · "name") == some "blockhash" then\n'
        '      pre ++ buffer.pre else buffer.pre ++ pre\n    buffers := buffers.set! idx buffer\n'
        '  for (idx, name, slot, arg) in deferred do\n',
        block_hash_campaign('builtin', 'hashThenDivision')),
    # 7. A user function named `blockhash` is taken for the builtin.
    'import-block-hash-by-name': (IMPORT, '      if calleeId == -5 then\n',
        '      if optStr callee "name" == some "blockhash" then\n', block_hash_campaign('shadow')),
    # `try` inside an internal helper with a result (#3265).
    # 1. The rest of the helper also runs after a clause that returned (`named`).
    'import-try-helper-return-falls-through': (IMPORT,
        '          pure (#[.letVar dest (.literal 0)] ++ pre, some (.localVar dest))\n',
        '          let (tail, result) ← lowerHelperFrom rest retName inTail\n'
        '          let again := match result with\n'
        '            | some expr => tail.push (.assignVar dest expr)\n'
        '            | none => #[]\n'
        '          pure (#[.letVar dest (.literal 0)] ++ pre ++ again, some (.localVar dest))\n',
        TRY_IN_HELPER),
    # 2. `return true` and `return false` give the other clause's result (`condition`).
    'import-try-helper-other-clause-result': (IMPORT,
        '            pure (clausePre.push (.assignVar dest expr))\n',
        '            let other := match expr with\n'
        '              | .literal n => Expr.literal (1 - n)\n'
        '              | expr => expr\n'
        '            pure (clausePre.push (.assignVar dest other))\n', TRY_IN_HELPER),
    # 3. The callee that re-enters and then reverts keeps its writes and the callback's. A failed
    # response carries no world, so the mutant commits it as a success with no data.
    'reentrant-callback-revert-commits': (REENTRANT_MOCK,
        '            else if isRevertAfter world account then .revert [] touched',
        '            else if isRevertAfter world account then\n'
        '              .success (commitCallback counted result.world) [] touched', TRY_IN_HELPER),
    # The next branch of an `if` or a `try` in a helper keeps the arithmetic mode the previous one
    # ended with: `unchecked` is lost, or leaks into checked code (#3300).
    'import-helper-branch-unchecked-scope': (IMPORT,
        '             yulMemoryStructs := saved.yulMemoryStructs, unchecked := saved.unchecked }\n',
        '             yulMemoryStructs := saved.yulMemoryStructs }\n', UNCHECKED_BRANCH),
    # The statements after the enclosing branch run although a loop inside it returned.
    'import-helper-loop-return-continues': (IMPORT,
        '      pure (.ite (.eq (.localVar retFlag) (.literal 0)) (← kRest).toList post.toList)\n',
        '      pure (.ite (.literal 1) (← kRest).toList post.toList)\n',
        LOOP_RETURN),
    # A narrow signed word is no longer checked for sign extension: `int8` accepts 128 and 255.
    'import-nonview-signed-word-guard': (IMPORT,
        '              (.eq word (.signextend (.literal (bits / 8 - 1)) word))))',
        '              (.literal 1)))', NONVIEW_NARROW),
    # `type(C).creationCode` + OZ 5.5 `Create2.computeAddress` (#2919):
    # 1. Dropping the unlinked-placeholder guard admits `__$...$__` bytecode in `type(C).creationCode`.
    'import-creation-code-unlinked-guard': (IMPORT,
        "  if hex.any (fun c => c == '_' || c == '$') then\n"
        '    failAt j s!"type({cname}).creationCode with unlinked library placeholders is unsupported"\n'
        '  if hex.isEmpty then\n'
        '    failAt j s!"type({cname}).creationCode has empty creation bytecode"\n'
        '  unless hex.length % 2 == 0 do\n'
        '    failAt j s!"invalid creation bytecode hex length {hex.length} for {cname}"\n'
        '  let chars := hex.toList.toArray\n'
        '  let mut words : List Expr := []\n'
        '  let mut word := 0\n'
        '  for index in [:chars.size] do\n'
        '    let some digit := Compiler.Hex.hexCharToNat? chars[index]!',
        '  if hex.isEmpty then\n'
        '    failAt j s!"type({cname}).creationCode has empty creation bytecode"\n'
        '  unless hex.length % 2 == 0 do\n'
        '    failAt j s!"invalid creation bytecode hex length {hex.length} for {cname}"\n'
        '  let chars := hex.toList.toArray\n'
        '  let mut words : List Expr := []\n'
        '  let mut word := 0\n'
        '  for index in [:chars.size] do\n'
        '    let some digit := (Compiler.Hex.hexCharToNat? chars[index]! <|> some 0)',
        ('rejection', 'solidity_differential.check_proxy_factory_rejections',
         'unlinked-library-placeholder')),
    # 2. Hashing 84 bytes instead of 85 bytes in `Create2.computeAddress` diverges on `predictProxy`.
    'import-create2-compute-address-length': (IMPORT,
        '    let rawKeccak := Expr.keccak256 (.localVar ptrBinding) (.literal 85)',
        '    let rawKeccak := Expr.keccak256 (.localVar ptrBinding) (.literal 84)',
        PROXY_FACTORY),
    # 3. Skipping backward pointer-origin closure in `clobberedCreate2Sites` lets a helper `create2`
    #    in a loop miss an in-place `mcopy` clobber on the caller's `creationCode` buffer.
    'yul-mcopy-create2-backward-taint': (YUL_MCOPY,
        '    let origins0 := computePtrOrigins stmts #[c2.rootPtrVar]',
        '    let origins0 := #[c2.rootPtrVar]',
        ('rejection', 'solidity_differential.check_proxy_factory_rejections',
         'clobbered-creation-code-loop-mcopy')),
    # Bounded dynamic/unaligned Yul `mload` over modelled `bytes`/`string memory` buffers.
    'import-yul-byte-load-bounds-guard': (YUL_MCOPY,
        '      proveLeq st (rawOff.add (.ofConst site.readEnd))\n'
        '        ((expandAff st (.ofVar (.prog site.sizeVar))).add (.ofConst (site.subOff + 32)))',
        '      true',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load', 'off-by-one')),
    'import-yul-byte-load-header-guard': (YUL_MCOPY,
        'proveLeq st (.ofConst (site.subOff + if site.readsHeader then 0 else 32)) rawOff',
        'proveLeq st (.ofConst (site.subOff + 0)) rawOff',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load', 'dynamic-below-32')),
    'import-yul-byte-load-short-string-taint': (YUL_MCOPY,
        '(fun ts s => !s.isFirstWord && ts.contains s.ptrVar)', '(fun _ _ => false)',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load', 'short-string-alias')),
    'import-yul-byte-load-shr-span': (IMPORT,
        '    else if fname == "shr" && k < 256 then pure ((256 - k + 7) / 8) else return none',
        '    else if fname == "shr" && k < 256 then pure ((256 - k) / 8) else return none',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load', 'narrow-shr-oob')),
    'import-yul-byte-load-offset-drop': (IMPORT,
        '    else Expr.add (.localVar ptrVar) (.sub (buildMcopyOffsetExpr litSum offVars) (.literal 32))',
        '    else Expr.add (.localVar ptrVar) (buildMcopyOffsetExpr litSum offVars)', BYTE_LOAD),
    # `bytes.concat` with calldata slices: a slice end past its base, or a start past its end
    # read as an empty slice (without any check the length wraps and the model cannot run).
    'import-slice-concat-end-bound': (IMPORT,
        '    AbiLowering.guard (.le (.localVar startVar) (.localVar endVar)),\n'
        '    AbiLowering.guard (.le (.localVar endVar) baseLen),\n'
        '    .letVar offVar offExpr,\n',
        '    AbiLowering.guard (.le (.localVar startVar) (.localVar endVar)),\n'
        '    .letVar offVar offExpr,\n', SLICE_CONCAT),
    'import-slice-concat-start-bound': (IMPORT,
        '    AbiLowering.guard (.le (.localVar startVar) (.localVar endVar)),\n'
        '    AbiLowering.guard (.le (.localVar endVar) baseLen),\n'
        '    .letVar offVar offExpr,\n',
        '    .ite (.lt (.localVar endVar) (.localVar startVar)) [.assignVar startVar (.localVar endVar)] [],\n'
        '    AbiLowering.guard (.le (.localVar endVar) baseLen),\n'
        '    .letVar offVar offExpr,\n', SLICE_CONCAT),
    # `mload(add(p, k))` over the length word: its part of the word, the proof of the payload
    # bytes, the zeros after a parameter that is no longer followed by fresh memory, and the
    # cleanup of the dirty narrow local at its uses. Taking a parameter that is not the last one
    # has no mutant: the model allocates every later memory parameter, whatever its type, so
    # `loadBeforeAnyWrite` refuses these roots too (`header-not-last-parameter` and its neighbours
    # hold either way).
    'import-yul-header-load-length-part': (IMPORT,
        '  let word := Expr.bitOr (.shl (.literal (8 * k)) (.localVar sizeVar))\n',
        '  let word := Expr.bitOr (.literal 0)\n', HEADER_LOAD),
    'import-yul-header-load-payload-proof': (IMPORT,
        '  let sites := if payloadEnd == 0 then #[] else\n',
        '  let sites := if payloadEnd < 32 then #[] else\n',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load', 'header-packed-short')),
    'import-yul-header-load-heap-untouched': (FRESH_TAIL,
        '      leavesHeapAlone env true names last [((field? fn "id").bind (·.getNat?.toOption)).getD 0]\n'
        '        code &&\n', '',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load',
         'header-after-struct')),
    # The two conditions for those zeros: a `bytes` constant is copied to memory by solc only, and
    # the lowered root must not write memory before the load, whatever the source looks like.
    'import-yul-header-load-reference-expression': (FRESH_TAIL,
        '  if (field? j "typeDescriptions").isSome && isReferenceType (typeOf j) then isNameOf names j else\n',
        '',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load',
         'header-constant-statement')),
    'import-yul-header-load-lowered-write': (FRESH_TAIL,
        '        code &&\n'
        '      loadBeforeAnyWrite body cb.memoryPointer cb.lengthBinding site.sizeVar\n',
        '        code\n',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load',
         'header-payload-write')),
    # via-IR compares the uncleaned index with the length of a storage array.
    'import-yul-header-load-storage-index': (IMPORT,
        '          refused := (Lowering.narrowStorageIndexes env fn).map',
        '          refused := (#[] : Array (Lean.Json × List Nat)).map',
        ('rejection', 'solidity_differential.check_yul_byte_buffer_load',
         'narrow-index-fixed-read')),
    # Through via-IR a narrow storage array index that assembly leaves dirty imports again: always,
    # or when the dirty local is copied first.
    'import-dirty-storage-index-rule': (NARROW_INDEX,
        '  if dirty.isEmpty then return #[]\n', '  if dirty.length ≥ 0 then return #[]\n',
        ('rejection', 'solidity_differential.check_dirty_storage_index', 'local-from-word')),
    'import-dirty-storage-index-copies': (NARROW_INDEX,
        '  for _ in [0:flow.edges.length + 1] do\n', '  for _ in [0:0] do\n',
        ('rejection', 'solidity_differential.check_dirty_storage_index', 'copied-local')),
    'import-yul-header-load-narrow-cleanup': (IMPORT,
        '                  | .literal n => .literal (n % 2 ^ width)\n'
        '                  | _ => Expr.bitAnd v.expr (.literal (2^width-1))\n',
        '                  | .literal n => .literal (n % 2 ^ width)\n'
        '                  | _ => v.expr\n', HEADER_LOAD),
    # Low-level `address.delegatecall(data)`: lowering it as a CALL, keeping the caller's
    # storage after a successful delegatecall, or dropping the revert data of a failed one
    # must each diverge against the A/B/C delegatecall campaign.
    'import-delegatecall-as-call': (IMPORT,
        '  let module := if delegate then Compiler.ECM.YulMemoryDelegateCall.module result\n',
        '  let module := if delegate then Compiler.ECM.YulMemoryCall.module false result\n',
        DELEGATE),
    'denote-delegatecall-caller-storage-kept': (DENOTE,
        'let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)\n'
        '    outOffset 0 copied',
        'let world := (if kind == .delegatecall then state.world else observed.world).copyPhysicalMemory\n'
        '    (rawPhysicalByte observed.returndata) outOffset 0 copied',
        DELEGATE),
    'denote-delegatecall-revert-data-dropped': (DENOTE,
        'let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)\n'
        '    outOffset 0 copied\n'
        '  return (.continue { state with\n'
        '    world := { world with rawReturndata := Option.some observed.returndata }',
        'let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)\n'
        '    outOffset 0 copied\n'
        '  return (.continue { state with\n'
        '    world := { world with rawReturndata := Option.some (if kind == .delegatecall &&'
        ' !observed.success then [] else observed.returndata) }',
        DELEGATE),
    # The bound-length forwarding revert `let size := mload(ret) revert(add(32, ret), size)`
    # (`yulBoundLengthRevert?`): reverting one byte short in that branch alone must diverge on
    # the 4- and 100-byte bubbles of `upgradeAndCall`.
    'import-bound-length-revert-size': (IMPORT,
        '    return buffer.pre.push (.revertMemory buffer.pointer buffer.size)\n',
        '    return buffer.pre.push (.revertMemory buffer.pointer (.sub buffer.size (.literal 1)))\n',
        DELEGATE),
    'import-bytes-memory-head-tail-zero': (ABI_LOWERING,
        '  , .mstore (.add (.add freePointer (.literal 32)) (.localVar lengthBinding)) (.literal 0) ]\n\n/-- Allocate',
        '  ]\n\n/-- Allocate', BYTE_LOAD),
    # A constant keyed by its bare name is any other binding of that name in scope (#3289).
    'import-yul-constant-declaration-key': (EXPR_HELPERS,
        '  s!"{name}@{id}"\n\n/-- The external references of a block by Yul name',
        '  let _ := id; name\n\n/-- The external references of a block by Yul name', YUL_CONSTANT),
    # A sum counts as a cursor into the fresh buffer whatever it adds (#3265): the write into
    # another live buffer, or through two added pointers, no longer raises the hazard.
    'import-yul-cursor-any-sum': (HAZARDS,
        '  leaves.size ≥ 2 && (leaves.filter isBuffer).size == 1 &&\n'
        '    leaves.all fun leaf => isBuffer leaf || isYulBufOffsetLeaf (baseBufs ++ pointers) leaf',
        '  let _ := isBuffer; let _ := isYulBufOffsetLeaf pointers\n  leaves.size ≥ 2',
        ('rejection', 'solidity_differential.check_yul_buffer_cursor_sum', 'other-buffer')),
    'import-yul-cursor-second-pointer': (HAZARDS,
        '      let pointers := memoryPointerNames 128 fn\n', '      let pointers := #[]\n',
        ('rejection', 'solidity_differential.check_yul_buffer_cursor_sum', 'two-pointers')),
    # `mstore8` outside the memory the model tracks (#3290).
    'import-yul-mstore8-fixed-address-guard': (IMPORT,
        '            if off < 0x40 then\n              modify fun e =>\n'
        '                let written := markYulWrittenBytes',
        '            if off < 0x60 then\n              modify fun e =>\n'
        '                let written := markYulWrittenBytes',
        ('rejection', 'solidity_differential.check_yul_byte_store', 'free-pointer-first-byte')),
    # The arena flow check still refuses this root, with another diagnostic at another place.
    'import-yul-mstore8-computed-address-guard': (EXPR_HELPERS,
        '      | .computedMstore8 op =>\n          unless !flow.exhausted &&',
        '      | .computedMstore8 op =>\n          unless true || !flow.exhausted &&',
        ('rejection', 'solidity_differential.check_yul_byte_store', 'arena-argument-offset')),
    'import-yul-mstore8-payload-bound': (YUL_BYTE_STORE,
        "          s == s' && (k + (wordMod - k')) % wordMod < min (st3.range n).1 (2 ^ 64)",
        "          s == s' && (k + (wordMod - k')) % wordMod ≤ min (st3.range n).1 (2 ^ 64)",
        ('rejection', 'solidity_differential.check_yul_byte_store', 'payload-past-end')),
    # One iteration more than the loop has writes below a payload that is filled exactly.
    'import-yul-mstore8-loop-extra-iteration': (YUL_BYTE_STORE,
        '              if entered.contains s.facts then\n', '              if true then\n',
        positive_case('solidity_differential.check_yul_byte_store', 'payload-cursor-exact',
                      "must be proved inside a byte buffer's payload")),
    # Without the single pass every iteration splits `a` again, until the work limit refuses.
    'import-yul-mstore8-loop-one-pass': (YUL_BYTE_STORE,
        '    if once && !assigned.any keep.contains then\n', '    if false then\n',
        positive_case('solidity_differential.check_yul_byte_store', 'payload-loop-one-pass',
                      "must be proved inside a byte buffer's payload")),
    'import-yul-scratch-revert-empty': (IMPORT,
        '                  out := out.push (.revertMemory addrExpr (.literal size))',
        '                  out := out.push .revertEmpty',
        ('solidity_differential.check_stateful', '--source-fixture', 'Contracts/SolidityImportSmoke/YulScratchRevertSequence.sol', '--model-driver', 'Contracts/SolidityImportSmoke/YulScratchRevertSequenceModel.lean', '--transactions', '26', '--seed', '2806', '--change-prefix', *map(str, range(22)), 'Contracts.SolidityImportSmoke.YulScratchRevertSequenceModel')),
    'import-yul-scratch-revert-offset': (IMPORT,
        '                  let addrExpr := if off == 0 then Expr.localVar sb.binding else .add (.localVar sb.binding) (.literal off)\n                  out := out.push (.revertMemory addrExpr (.literal size))',
        '                  out := out.push (.revertMemory (.localVar sb.binding) (.literal size))',
        ('solidity_differential.check_stateful', '--source-fixture', 'Contracts/SolidityImportSmoke/YulScratchRevertSequence.sol', '--model-driver', 'Contracts/SolidityImportSmoke/YulScratchRevertSequenceModel.lean', '--transactions', '26', '--seed', '2806', '--change-prefix', *map(str, range(22)), 'Contracts.SolidityImportSmoke.YulScratchRevertSequenceModel')),
    'import-yul-scratch-revert-written-guard': (IMPORT, 'unless (List.range size).all (fun k => sb.writtenBytes.testBit (off + k)) do', 'unless true do', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'scratch-revert-cond-write')),
    # One `mstore8` marks one byte, not the one after it.
    'import-yul-scratch-revert-mstore8-width': (IMPORT,
        'Nat.lor cur.writtenBytes (Nat.shiftLeft 1 off)', 'Nat.lor cur.writtenBytes (Nat.shiftLeft 3 off)',
        ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'scratch-revert-mstore8-tail')),
    'import-yul-scratch-revert-bump-guard': (IMPORT, 'unless off + size ≤ bump do', 'unless true do', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'scratch-revert-bump-short')),
    'import-yul-scratch-fn-extcodecopy-guard': (IMPORT, 'if callerScratchBase || (← get).arenaState.yulScratchBase.isSome then', 'if (← get).arenaState.yulScratchBase.isSome then', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'scratch-revert-fn-extcodecopy')),
    'import-yul-lit-val-number-guard': (IMPORT, 'if optStr e "nodeType" == some "YulLiteral" && optStr e "kind" == some "number" then', 'if optStr e "nodeType" == some "YulLiteral" then', ('rejection', 'solidity_differential.check_yul_memory_call_rejections', 'scratch-revert-str-lit-64')),
    'import-yul-byte-ptr-bounds-guard': (YUL_MCOPY, '      proveLeq st (ptrOff.add newLen) (expandAff st (.ofVar (.prog site.srcSizeVar)))', '      true', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'off-by-one-payload')),
    'import-yul-byte-ptr-header-guard': (YUL_MCOPY, '      proveLeq st (.ofConst 32) ptrOff &&\n', '      proveLeq st (.ofConst 0) ptrOff &&\n', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'below-header-dynamic')),
    'import-yul-byte-ptr-short-string-taint': (YUL_MCOPY, '  checkBufferSites stmts sites shortStringPtrVars (fun ts s => ts.contains s.srcPtrVar)', '  checkBufferSites stmts sites shortStringPtrVars (fun _ _ => false)', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'short-string-source')),
    'import-yul-byte-ptr-clobber-guard': (YUL_MCOPY, '    hasStructBytesElemWrite || (mcopySites.any fun m => tainted.contains m.dstPtrVar) ||\n      (clobberPtrVars.any tainted.contains)', '    hasStructBytesElemWrite || (mcopySites.any fun m => tainted.contains m.dstPtrVar)', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'mutated-source-buf')),
    'import-yul-byte-ptr-memload-invalidation': (YUL_MCOPY, 'private def clearMemIf (dirty : Bool) (st : AbsState) : AbsState :=\n  if dirty then { st with memLoads := #[] } else st', 'private def clearMemIf (_dirty : Bool) (st : AbsState) : AbsState :=\n  st', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'stale-memload-after-mstore')),
    'import-yul-byte-ptr-offset-drop': (IMPORT, '    .letVar newDataVar (.add (.localVar hdrVar) (.literal 32))] ++ assignStmts)', '    .letVar newDataVar (.localVar hdrVar)] ++ assignStmts)', BYTE_PTR),
    'import-yul-byte-ptr-unguarded-mload': (IMPORT, '      if !env.repointedBytePtrVars.isEmpty then\n        let repTainted := (ptrTaintClosure body.toList env.repointedBytePtrVars).toArray', '      if false then\n        let repTainted := (ptrTaintClosure body.toList env.repointedBytePtrVars).toArray', ('rejection', 'solidity_differential.check_yul_byte_pointer_reassign', 'unguarded-mload-loop-backedge')),
    # The first overload solc lists, not the one it chose (#3265).
    'import-overload-first-candidate': (EXPR_HELPERS,
        '        failAt j "ambiguous declaration"\n  pure i\n',
        '        failAt j "ambiguous declaration"\n      return candidates[0]!\n  pure i\n',
        OVERLOAD_DISPATCH),
    # The declaration the call names, not its most derived override.
    'import-overload-override-skipped': (EXPR_HELPERS,
        '  candId == targetId ||\n    (inherited && name? candId',
        '  candId == targetId ||\n    (false && name? candId',
        OVERLOAD_DISPATCH),
    # `super` that follows `baseFunctions` only skips a base the named function is unrelated to.
    'import-super-signature-dispatch': (EXPR_HELPERS,
        '      ((signature? targetId).isSome && signature? candId',
        '      (false && signature? candId', OVERLOAD_DISPATCH),
    # A library function judged by the contract's function of the same signature.
    'import-overload-library-target': (EXPR_HELPERS,
        '  let inherited := (env.funContractId.find? targetId).any env.linearizedBases.contains\n',
        '  let inherited := true\n',
        ('solidity_differential.check_overload_dispatch', '--pipeline', 'legacy',
         'Contracts.SolidityImportSmoke.OverloadDispatchModel')),
    # `function (bytes calldata)` and `function (bytes memory)` parameters taken as one type.
    'import-overload-function-type-location': (EXPR_HELPERS,
        '    pure (declared, optStr p "storageLocation" == some "storage")\n',
        '    pure (declared.replace "_calldata_ptr" "_memory_ptr",\n'
        '      optStr p "storageLocation" == some "storage")\n', OVERLOAD_DISPATCH),
    # A call of another contract judged by this contract's function of the same signature.
    'import-overload-foreign-call-target': (EXPR_HELPERS,
        '      -- that is known, whatever this contract declares under the same signature.\n      some id\n',
        '      some ((resolveInContracts env env.linearizedBases.toList id).getD id)\n',
        ('rejection', 'solidity_differential.check_overload_dispatch',
         'foreign-call-of-implemented-interface')),
    # Bounded Yul byte-buffer cursor `mload` and `keccak256`.
    'import-yul-bytes-cursor-snapshot-drop': (IMPORT,
        '          let snapBuf : EncodedBytes :=\n            { buf with pointer := .localVar ptrSnap, size := .localVar sizeSnap }\n          let cur : YulBufferCursor :=\n            { declId, buffer := snapBuf, litOffset := litOff, offsetVars := baseOffVars ++ extraVars }',
        '          let cur : YulBufferCursor :=\n            { declId, buffer := buf, litOffset := litOff, offsetVars := baseOffVars ++ extraVars }',
        BYTE_CURSOR_KECCAK),
    'import-yul-bytes-cursor-offset-drop': (IMPORT,
        '  let (pre, extraOffVars) ← lowerYulByteOffVars addrNode others lowerYulFn\n  let offVars := cursorOffVars ++ extraOffVars',
        '  let (pre, extraOffVars) ← lowerYulByteOffVars addrNode others lowerYulFn\n  let offVars := extraOffVars',
        BYTE_CURSOR_KECCAK),
    'import-yul-bytes-keccak-offset-drop': (IMPORT,
        '    if rawLitOff ≥ 32 then\n      Expr.add (.localVar bufPtrVar) (buildMcopyOffsetExpr (rawLitOff - 32) hashOffVars)',
        '    if rawLitOff ≥ 32 then\n      Expr.add (.localVar bufPtrVar) (buildMcopyOffsetExpr rawLitOff hashOffVars)',
        BYTE_CURSOR_KECCAK),
    'import-yul-bytes-keccak-bounds-guard': (YUL_MCOPY,
        '        proveLeq stPos (rawOff.add lenAff)\n          ((expandAff stPos (.ofVar (.prog site.sizeVar))).add (.ofConst 32))',
        '        true',
        ('rejection', 'solidity_differential.check_yul_bytes_cursor_load_keccak', 'keccak-off-by-one')),
    'import-yul-bytes-keccak-header-guard': (YUL_MCOPY,
        '        proveLeq stPos (.ofConst 32) rawOff &&\n',
        '        proveLeq stPos (.ofConst 0) rawOff &&\n',
        ('rejection', 'solidity_differential.check_yul_bytes_cursor_load_keccak', 'keccak-dynamic-below-header')),
    'import-yul-bytes-keccak-short-string-taint': (YUL_MCOPY,
        '  checkBufferSites stmts sites shortStringPtrVars (fun ts k => ts.contains k.ptrVar)',
        '  checkBufferSites stmts sites shortStringPtrVars (fun _ _ => false)',
        ('rejection', 'solidity_differential.check_yul_bytes_cursor_load_keccak', 'keccak-short-string')),
    # A Yul function called `clz` read as the Osaka builtin on Prague (#3333).
    'import-yul-function-names': (IMPORT,
        'asts.push (logical, Lowering.separateYulFunctionNames (← field unit "ast"))',
        'asts.push (logical, ← field unit "ast")', yul_function_names('prague', 'via-ir')),
    # A builtin missing from the list: `tload` before Cancun.
    'import-yul-function-names-list': (YUL_FUNCTION_NAMES,
        '"sstore", "tload",', '"sstore",',
        yul_function_names('shanghai', 'legacy')),
    # The new name is one the block already uses.
    'import-yul-function-names-unused': (YUL_FUNCTION_NAMES,
        'if used.contains base then', 'if used.isEmpty then',
        campaign_failure_case('solidity_differential.check_yul_function_names',
            ('--evm-version', 'prague', '--pipeline', 'legacy'),
            'duplicate Yul function definition clz_fn')),
    # A word of a `bytes memory` buffer may start one byte past its payload (#3311).
    'import-yul-payload-word-first-byte': (YUL_MCOPY,
        '        ((expandAff st (.ofVar (.prog site.sizeVar))).add (.ofConst (site.subOff + 32)))',
        '        ((expandAff st (.ofVar (.prog site.sizeVar))).add (.ofConst (site.subOff + 33)))',
        payload_word_rejection('empty-before-encoding')),
    # Every buffer is taken to end in zeros, not only those solc pads.
    'import-yul-payload-word-claimed-padding': (YUL_MCOPY,
        'if s.payloadWord && (known.contains s.ptrVar || shortStrings.contains s.ptrVar) then',
        'if s.payloadWord then', payload_word_rejection('selector-after-event')),
    # One padded value is enough for a pointer that is assigned twice.
    'import-yul-payload-word-padding-merge': (YUL_MCOPY,
        '          (if value?.any (isPayload ps hs) then ps else ps.erase name,',
        '          (if values.any (fun (n, v?, _) => n == name && v?.any (isPayload ps hs)) then ps\n'
        '            else ps.erase name,', payload_word_rejection('selector-reassigned')),
    # A packed scalar at an unknown position is taken to end in zeros.
    'import-yul-payload-word-packed-padding': (IMPORT,
        '      | none => stored ≤ 1\n', '      | none => stored ≤ 32\n',
        payload_word_rejection('packed-unknown-start')),
    # So is a literal of several words on the legacy pipeline.
    'import-yul-payload-word-literal-padding': (IMPORT,
        '  if (← get).viaIR || bytes ≤ 32 || bytes % 32 == 0 then markZeroPadded pointer\n',
        '  let _ := bytes\n  markZeroPadded pointer\n', payload_word_rejection('long-literal')),
    # A `ShortStrings` buffer is one word long, whatever its length says.
    'import-yul-payload-word-short-string': (YUL_MCOPY,
        'site.offVars.isEmpty && site.litOff == 32', 'site.offVars.isEmpty',
        payload_word_rejection('short-string-second-word')),
    # Every later word is proved as if it were the first.
    'import-yul-payload-word-offset': (IMPORT,
        '        { ptrVar, offVars := [], litOff := k, readEnd, sizeVar,',
        '        { ptrVar, offVars := [], litOff := 32, readEnd, sizeVar,',
        payload_word_rejection('short-before-encoding-second-word')),
    # A tail word may start before the length word.
    'import-yul-tail-word-start': (YUL_MCOPY,
        'proveLeq st (.ofConst (site.subOff + if site.readsHeader then 0 else 32)) rawOff',
        'proveLeq st (.ofConst (if site.readsHeader then 0 else 32)) rawOff',
        payload_word_rejection('tail-below-length-word')),
    # The part of a tail word before the payload is no longer the buffer's length.
    'import-yul-tail-word-length-part': (IMPORT,
        'joined (.localVar sizeVar) (.mload (.localVar ptrVar))',
        'joined (.literal 0) (.mload (.localVar ptrVar))', PAYLOAD_WORD),
    # An encoding is taken to hold one word more than its heads and tail lengths.
    'import-yul-payload-word-encoding-floor': (IMPORT,
        '(totalSize, 32 * (headWords.size + dynTails.size))',
        '(totalSize, 32 * (headWords.size + dynTails.size + 1))',
        payload_word_rejection('encoding-of-empty-third-word')),
    # Calldata of unknown size is taken to be long.
    'import-yul-payload-word-calldata-size': (YUL_MCOPY,
        '  | .calldatasize => some (.ofVar calldataSizeKey)',
        '  | .calldatasize => some (.ofConst maxAllocVal)',
        payload_word_rejection('call-data-second-word')),
}
MODULES = ['Compiler.SolidityImport.Import', 'Compiler.SolidityImport.Differential',
           'Compiler.SolidityImport.SequenceRunner', 'Compiler.SolidityImport.Transactions',
           'Compiler.SolidityImport.CallResponderMocks',
           'Compiler.SolidityImport.ReentrantCallResponderMocks',
           'Compiler.SolidityImport.StaticOracleMocks',
           'Compiler.SolidityImport.ModelResponders',
           'Compiler.Codegen', 'Compiler.Yul.PrettyPrint']


KINDS = ('rejection', 'positive_control', 'guard_check', 'campaign_failure')


def environment(directory):
    env = dict(os.environ)
    env['PYTHONPATH'] = str(directory / 'scripts') + os.pathsep + env.get('PYTHONPATH', '')
    return env


def runtime(directory, campaign, output):
    module, *options, _ = campaign
    argv = [sys.executable, '-m', module, *options, '--shrink-attempts', '40', '--output', str(output)]
    result = subprocess.run(argv, cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=10800)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    report_path = output / 'campaign.json'
    if not report_path.exists():
        raise HarnessError(f'no differential report; tool failure is not detection: {output.with_suffix(".log")}')
    return result.returncode, json.loads(report_path.read_text())


def rejection(directory, campaign, output):
    module, case = campaign[1], campaign[2]
    argv = [sys.executable, '-m', module, '--only', case, '--output', str(output)]
    result = subprocess.run(argv, cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=1800)
    output.with_suffix('.log').write_text(result.stdout + result.stderr)
    return result.returncode, result.stdout + result.stderr


def guard_check(directory, campaign, output):
    lean_file = campaign[1]
    artifact = output.with_suffix('.olean')
    artifact.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(['lake', 'env', 'lean', lean_file, '-o', str(artifact)],
                            cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=1800)
    log = result.stdout + result.stderr
    output.with_suffix('.log').write_text(log)
    return result.returncode, log


def campaign_failure(directory, campaign, output):
    _, module, options, _, _ = campaign
    result = subprocess.run([sys.executable, '-m', module, *options, '--output', str(output)],
                            cwd=directory, env=environment(directory), text=True,
                            capture_output=True, timeout=10800)
    log = result.stdout + result.stderr
    output.with_suffix('.log').write_text(log)
    return result.returncode, log


def mutation_campaign(output, selected=None):
    root = Path.cwd()
    for name in selected or MUTANTS:
        relative, before, _, _ = MUTANTS[name]
        if (root / relative).read_text().count(before) != 1:
            raise HarnessError(f'{name}: mutation anchor must occur exactly once in {relative}')
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    for name in selected or MUTANTS:
        relative, before, after, campaign = MUTANTS[name]
        kind = campaign[0] if campaign[0] in KINDS else 'runtime'
        extra = campaign[-1] if kind == 'campaign_failure' else [campaign[-1]] if kind == 'runtime' else []
        modules = [*MODULES, *extra]
        directory = output / name
        snapshot(directory)
        try:
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'baseline-build.log')
            if kind in ('rejection', 'positive_control'):
                code, log = rejection(directory, campaign, directory / '.lake/baseline-rejection')
                if code:
                    raise HarnessError(f'{name}: unmodified admission check failed\n{log[-2000:]}')
            elif kind == 'guard_check':
                code, log = guard_check(directory, campaign, directory / '.lake/baseline-guard')
                if code:
                    raise HarnessError(f'{name}: unmodified classifier guard failed\n{log[-2000:]}')
            elif kind == 'campaign_failure':
                code, log = campaign_failure(directory, campaign, directory / '.lake/baseline-campaign')
                if code:
                    raise HarnessError(f'{name}: unmodified campaign failed\n{log[-2000:]}')
            else:
                code, baseline = runtime(directory, campaign, directory / '.lake/baseline')
                if code or baseline['divergences'] or not baseline['transactions']:
                    raise HarnessError(f'{name}: unmodified positive control failed')
            source = directory / relative
            text = source.read_text()
            if text.count(before) != 1:
                raise HarnessError(f'{name}: nonunique mutation anchor')
            source.write_text(text.replace(before, after))
            command(['lake', 'build', *modules], cwd=directory, timeout=3600, log=directory / 'build.log')
            if kind == 'rejection':
                case = campaign[2]
                code, log = rejection(directory, campaign, directory / '.lake/mutated-rejection')
                if code == 0 or f'{case}: expected exact located rejection' not in log:
                    raise HarnessError(f'{name}: guard removal escaped the {case} near-miss check')
                entry = {'kind': 'unsupported-admission', 'case': case}
            elif kind == 'positive_control':
                case, expected_diagnostic = campaign[2], campaign[3]
                code, log = rejection(directory, campaign, directory / '.lake/mutated-rejection')
                if code == 0 or f'{case}: positive control failed' not in log or expected_diagnostic not in log:
                    raise HarnessError(f'{name}: positive control {case} did not fail with expected diagnostic')
                entry = {'kind': 'positive-control-rejection', 'case': case}
            elif kind == 'guard_check':
                expected_expr = campaign[2]
                code, log = guard_check(directory, campaign, directory / '.lake/mutated-guard')
                if code == 0 or 'did not evaluate to `true`' not in log or expected_expr not in log:
                    raise HarnessError(f'{name}: classifier guard did not detect mutation\n{log[-2000:]}')
                entry = {'kind': 'classifier-guard', 'file': campaign[1]}
            elif kind == 'campaign_failure':
                code, log = campaign_failure(directory, campaign, directory / '.lake/mutated-campaign')
                if code == 0 or campaign[3] not in log:
                    raise HarnessError(f'{name}: campaign did not detect the mutation\n{log[-2000:]}')
                entry = {'kind': 'campaign-failure', 'expected': campaign[3]}
            else:
                mutated = directory / '.lake/mutated'
                code, report = runtime(directory, campaign, mutated)
                if code == 0 or not report['divergences']:
                    raise HarnessError(f'{name}: mutation survived')
                reduced = json.loads((mutated / 'reduced.json').read_text())
                if not reduced['deletion_minimal'] or not reduced['transactions'] or not reduced['signature']:
                    raise HarnessError(f'{name}: unexpected or unreproduced minimal witness: {reduced}')
                entry = {'witness': reduced, 'campaign': str(mutated)}
        finally:
            release(directory)
        reports.append({'mutant': name, 'status': 'detected', 'detected': True, 'baselinePassed': True,
                        'path': relative, **entry})
        write_json(output / 'mutation-results.json', reports)
        print(f'{name}: detected', flush=True)
    return {'mutants': reports, 'divergences': []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', nargs='*')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    selected = None
    if args.only:
        selected = [name for name in MUTANTS if name in args.only]
        if len(selected) != len(set(args.only)):
            raise HarnessError(f'unknown mutants in --only {args.only}')
    output = (args.output.resolve() if args.output else
              Path(tempfile.mkdtemp(prefix='memory-call-mutations-', dir='.lake')).resolve())
    result = mutation_campaign(output, selected)
    write_json(output / 'complete.json', {'exit': 0, 'selected': selected or list(MUTANTS),
                                          'results': result['mutants']})
    print(output)


if __name__ == '__main__':
    main()
