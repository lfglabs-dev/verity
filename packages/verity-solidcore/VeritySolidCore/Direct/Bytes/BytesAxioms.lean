import VeritySolidCore.Direct.Bytes.AbiEncode
import VeritySolidCore.Direct.Bytes.AccessManagedCoreBranches
import VeritySolidCore.Direct.Bytes.AccessManagedCoreCheck
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayCall
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayed
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelay
import VeritySolidCore.Direct.Bytes.AccessManagedCore
import VeritySolidCore.Direct.Bytes.AccessManagedCoreMod
import VeritySolidCore.Direct.Bytes.AccessManagedDelayedModel
import VeritySolidCore.Direct.Bytes.AccessManagedDelayedPayload
import VeritySolidCore.Direct.Bytes.AccessManagedModelCalls
import VeritySolidCore.Direct.Bytes.AccessManagedModel
import VeritySolidCore.Direct.Bytes.AnswererJudgments
import VeritySolidCore.Direct.Bytes.ByteCopyLoop
import VeritySolidCore.Direct.Bytes.ByteObs
import VeritySolidCore.Direct.Bytes.CalldataDecodeSound
import VeritySolidCore.Direct.Bytes.CalldataCopy
import VeritySolidCore.Direct.Bytes.CallTransport
import VeritySolidCore.Direct.Bytes.CertMod
import VeritySolidCore.Direct.Bytes.CertModSound
import VeritySolidCore.Direct.Bytes.CertModESound
import VeritySolidCore.Direct.Bytes.CertFnESound
import VeritySolidCore.Direct.Bytes.InitCodeRuleE
import VeritySolidCore.Direct.Bytes.InitSlotPtrE
import VeritySolidCore.Direct.Bytes.MutSafeRulesE
import VeritySolidCore.Direct.Bytes.SafeERC20MemE3c
import VeritySolidCore.Direct.Bytes.SafeERC20ModelE3c
import VeritySolidCore.Direct.Bytes.SafeERC20RuleE3c
import VeritySolidCore.Direct.Bytes.StateEnvSafeC
import VeritySolidCore.Direct.Bytes.StaticCallRuleE2b
import VeritySolidCore.Direct.Bytes.ValueCallRuleE3
import VeritySolidCore.Direct.Bytes.ConstStringEntry
import VeritySolidCore.Direct.Bytes.Digit
import VeritySolidCore.Direct.Bytes.ExecuteBodyEntry
import VeritySolidCore.Direct.Bytes.ExtCodeAndErrors
import VeritySolidCore.Direct.Bytes.FreePtrAlloc
import VeritySolidCore.Direct.Bytes.InternalCallBytesA
import VeritySolidCore.Direct.Bytes.LiftPostBody
import VeritySolidCore.Direct.Bytes.MemStep
import VeritySolidCore.Direct.Bytes.ModCoreEntry
import VeritySolidCore.Direct.Bytes.ModEntry
import VeritySolidCore.Direct.Bytes.ModSliceBridge
import VeritySolidCore.Direct.Bytes.ModSliceModel
import VeritySolidCore.Direct.Bytes.ModSliceSound
import VeritySolidCore.Direct.Bytes.PackedSlotSteps
import VeritySolidCore.Direct.Bytes.ScMemory
import VeritySolidCore.Direct.Bytes.Selector
import VeritySolidCore.Direct.Bytes.StmtCallRulesA
import VeritySolidCore.Direct.Bytes.WordCopyLoop
import VeritySolidCore.Direct.Bytes.ZeroFillLoop

/-! Axiom audit of `VeritySolidCore.Direct.Bytes` (Layers 1-3): every declaration depends on
`propext`, `Classical.choice`, `Quot.sound` at most. -/

open VeritySolidCore.Direct.Bytes

#print axioms VeritySolidCore.Direct.Bytes.modulus_eq
#print axioms VeritySolidCore.Direct.Bytes.u_lt
#print axioms VeritySolidCore.Direct.Bytes.pow256_pos
#print axioms VeritySolidCore.Direct.Bytes.div_split
#print axioms VeritySolidCore.Direct.Bytes.dig_low
#print axioms VeritySolidCore.Direct.Bytes.dig_add
#print axioms VeritySolidCore.Direct.Bytes.add_digit_lt
#print axioms VeritySolidCore.Direct.Bytes.u_add
#print axioms VeritySolidCore.Direct.Bytes.u_sub
#print axioms VeritySolidCore.Direct.Bytes.u_mul
#print axioms VeritySolidCore.Direct.Bytes.u_div
#print axioms VeritySolidCore.Direct.Bytes.shr_and_255
#print axioms VeritySolidCore.Direct.Bytes.shl_byte
#print axioms VeritySolidCore.Direct.Bytes.wordValue_dig
#print axioms VeritySolidCore.Direct.Bytes.wordValue_lt
#print axioms VeritySolidCore.Direct.Bytes.valueWord_zero
#print axioms VeritySolidCore.Direct.Bytes.setByteW_readByte
#print axioms VeritySolidCore.Direct.Bytes.readByte_copyFrom_in
#print axioms VeritySolidCore.Direct.Bytes.readByte_copyFrom_out
#print axioms VeritySolidCore.Direct.Bytes.coherent_install
#print axioms VeritySolidCore.Direct.Bytes.install_self
#print axioms VeritySolidCore.Direct.Bytes.eval_sub
#print axioms VeritySolidCore.Direct.Bytes.eval_mul
#print axioms VeritySolidCore.Direct.Bytes.eval_div
#print axioms VeritySolidCore.Direct.Bytes.eval_shl
#print axioms VeritySolidCore.Direct.Bytes.eval_mload
#print axioms VeritySolidCore.Direct.Bytes.lit_small
#print axioms VeritySolidCore.Direct.Bytes.eval_mod32
#print axioms VeritySolidCore.Direct.Bytes.eval_shift8
#print axioms VeritySolidCore.Direct.Bytes.eval_wordBase
#print axioms VeritySolidCore.Direct.Bytes.length_wordToBytesBE
#print axioms VeritySolidCore.Direct.Bytes.length_w32
#print axioms VeritySolidCore.Direct.Bytes.getElem_wordToBytesBE
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_nil
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_append
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_take
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_drop
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_congr
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_writeWord
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_writeWord_zero
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_writeWord_outside
#print axioms VeritySolidCore.Direct.Bytes.request_calldata_of_obs
#print axioms VeritySolidCore.Direct.Bytes.zeroFillMem_readByte
#print axioms VeritySolidCore.Direct.Bytes.zeroFillBody_exec
#print axioms VeritySolidCore.Direct.Bytes.zeroFillLoop_exec
#print axioms VeritySolidCore.Direct.Bytes.forEach_zeroFill
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_zeroFillMem
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_zeroFillMem_frame
#print axioms VeritySolidCore.Direct.Bytes.wordCopyMem_readByte
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_wordCopyMem
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_wordCopyMem_frame
#print axioms VeritySolidCore.Direct.Bytes.wordCopyBody_exec
#print axioms VeritySolidCore.Direct.Bytes.wordCopyLoop_exec
#print axioms VeritySolidCore.Direct.Bytes.forEach_wordCopy
#print axioms VeritySolidCore.Direct.Bytes.wordCopyTempBody_exec
#print axioms VeritySolidCore.Direct.Bytes.wordCopyTempLoop_exec
#print axioms VeritySolidCore.Direct.Bytes.forEach_wordCopyTemp
#print axioms VeritySolidCore.Direct.Bytes.cpMem_readByte
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_cpMem
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_cpMem_frame
#print axioms VeritySolidCore.Direct.Bytes.cpBody_exec
#print axioms VeritySolidCore.Direct.Bytes.cpLoop_exec
#print axioms VeritySolidCore.Direct.Bytes.forEach_copy
#print axioms VeritySolidCore.Direct.Bytes.zeroFill_then_byteCopy
#print axioms VeritySolidCore.Direct.Bytes.wordToBytesBE_shift
#print axioms VeritySolidCore.Direct.Bytes.fixedBytes_eq_word
#print axioms VeritySolidCore.Direct.Bytes.b4_bytes_eq_word
#print axioms VeritySolidCore.Direct.Bytes.drop_w32_eq_wordToBytesBE
#print axioms VeritySolidCore.Direct.Bytes.slice_prefix4
#print axioms VeritySolidCore.Direct.Bytes.slice_prefix4_short
#print axioms VeritySolidCore.Direct.Bytes.fixedBytes_of_prefix
#print axioms VeritySolidCore.Direct.Bytes.fixedBytes4_of_prefix
#print axioms VeritySolidCore.Direct.Bytes.selector_mask
#print axioms VeritySolidCore.Direct.Bytes.model_selector
#print axioms VeritySolidCore.Direct.Bytes.map_normByte_wordToBytesBE
#print axioms VeritySolidCore.Direct.Bytes.foldl_wordToBytesBE'
#print axioms VeritySolidCore.Direct.Bytes.sc_selector
#print axioms VeritySolidCore.Direct.Bytes.or_mul_two_pow
#print axioms VeritySolidCore.Direct.Bytes.combined_word_dig
#print axioms VeritySolidCore.Direct.Bytes.cdWord_zero
#print axioms VeritySolidCore.Direct.Bytes.cdWord_succ
#print axioms VeritySolidCore.Direct.Bytes.cdWord_lt
#print axioms VeritySolidCore.Direct.Bytes.cdWord_dig
#print axioms VeritySolidCore.Direct.Bytes.cdCopyMem_readByte
#print axioms VeritySolidCore.Direct.Bytes.eval_calldatasize
#print axioms VeritySolidCore.Direct.Bytes.eval_bitOr
#print axioms VeritySolidCore.Direct.Bytes.eval_eq'
#print axioms VeritySolidCore.Direct.Bytes.cdCopyBody_exec
#print axioms VeritySolidCore.Direct.Bytes.cdCopyLoop_exec
#print axioms VeritySolidCore.Direct.Bytes.forEach_calldataCopy
#print axioms VeritySolidCore.Direct.Bytes.abiStatic_uint256
#print axioms VeritySolidCore.Direct.Bytes.abiStatic_int256
#print axioms VeritySolidCore.Direct.Bytes.abiStatic_address
#print axioms VeritySolidCore.Direct.Bytes.abiStatic_bool
#print axioms VeritySolidCore.Direct.Bytes.abiStatic_fixedBytes
#print axioms VeritySolidCore.Direct.Bytes.abiEncodeValuesAux_static_offset_irrel
#print axioms VeritySolidCore.Direct.Bytes.abiEncodeValues_nil
#print axioms VeritySolidCore.Direct.Bytes.abiEncodeValues_static_iff
#print axioms VeritySolidCore.Direct.Bytes.abiEncodeValues_static_cons
#print axioms VeritySolidCore.Direct.Bytes.abiEncodeValues_static_append
#print axioms VeritySolidCore.Direct.Bytes.encode_addr_addr_b4
#print axioms VeritySolidCore.Direct.Bytes.encode_addr_bytes
#print axioms VeritySolidCore.Direct.Bytes.packed_concat
#print axioms VeritySolidCore.Direct.Bytes.decode_one_word
#print axioms VeritySolidCore.Direct.Bytes.decode_two_words
#print axioms VeritySolidCore.Direct.Bytes.loadMemory?_allocMemory_same
#print axioms VeritySolidCore.Direct.Bytes.loadMemory?_allocMemory_other
#print axioms VeritySolidCore.Direct.Bytes.state_allocMemory
#print axioms VeritySolidCore.Direct.Bytes.locals_allocMemory
#print axioms VeritySolidCore.Direct.Bytes.ref_allocMemory
#print axioms VeritySolidCore.Direct.Bytes.nextMemory_allocMemory
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValue_word
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValue_bytes
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValue_memoryRef
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValueDeep_word
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValueDeep_bytes
#print axioms VeritySolidCore.Direct.Bytes.derefMemoryValueDeep_memoryRef_bytes
#print axioms VeritySolidCore.Direct.Bytes.loadMemory?_declareLocal
#print axioms VeritySolidCore.Direct.Bytes.declareMemoryLocal_bytes
#print axioms VeritySolidCore.Direct.Bytes.declareMemoryLocal_bytes_lookup
#print axioms VeritySolidCore.Direct.Bytes.loadMemory?_assignLocalRaw?
#print axioms VeritySolidCore.Direct.Bytes.ExprEvalsA.eval
#print axioms VeritySolidCore.Direct.Bytes.runAns_caught_ok
#print axioms VeritySolidCore.Direct.Bytes.runAns_caught_revert
#print axioms VeritySolidCore.Direct.Bytes.exprEvals_to_A
#print axioms VeritySolidCore.Direct.Bytes.stmtEvals_to_A
#print axioms VeritySolidCore.Direct.Bytes.stmtListEvals_to_A
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_skip
#print axioms VeritySolidCore.Direct.Bytes.stmtListEvalsA_nil
#print axioms VeritySolidCore.Direct.Bytes.stmtListEvalsA_cons_normal
#print axioms VeritySolidCore.Direct.Bytes.stmtListEvalsA_cons_abrupt
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_block
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_ifElse_true
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_ifElse_false
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_varDecl_none
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_varDecl_some
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_assignTuple
#print axioms VeritySolidCore.Direct.Bytes.exprEvalsA_lowLevel_staticcall
#print axioms VeritySolidCore.Direct.Bytes.exprEvalsA_lowLevel_call
#print axioms VeritySolidCore.Direct.Bytes.scratch_byte
#print axioms VeritySolidCore.Direct.Bytes.scratch64_byte
#print axioms VeritySolidCore.Direct.Bytes.scPad_getD
#print axioms VeritySolidCore.Direct.Bytes.foldl_ofFn_eq
#print axioms VeritySolidCore.Direct.Bytes.scratch_word_agrees
#print axioms VeritySolidCore.Direct.Bytes.immediate_agrees
#print axioms VeritySolidCore.Direct.Bytes.delay_agrees
#print axioms VeritySolidCore.Direct.Bytes.storageAgrees_adoptWorld
#print axioms VeritySolidCore.Direct.Bytes.storageAgrees_echo_noop
#print axioms VeritySolidCore.Direct.Bytes.worldRel_snapshotWorld_self
#print axioms VeritySolidCore.Direct.Bytes.exec_revertReturndata
#print axioms VeritySolidCore.Direct.Bytes.executeByteYulMemoryCall_ok
#print axioms VeritySolidCore.Direct.Bytes.reqImage_of_obs
#print axioms VeritySolidCore.Direct.Bytes.memAllocInv_updateFp
#print axioms VeritySolidCore.Direct.Bytes.memAllocInv_init
#print axioms VeritySolidCore.Direct.Bytes.memAllocInv_congr
#print axioms VeritySolidCore.Direct.Bytes.memAllocInv_writeWord_outside
#print axioms VeritySolidCore.Direct.Bytes.memAllocInv_copyFrom_outside
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_updateFp
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_writeWord_above
#print axioms VeritySolidCore.Direct.Bytes.eval_mload_64
#print axioms VeritySolidCore.Direct.Bytes.eval_wordCeil32_left
#print axioms VeritySolidCore.Direct.Bytes.eval_wordCeil32_right
#print axioms VeritySolidCore.Direct.Bytes.exec_initFreePtr
#print axioms VeritySolidCore.Direct.Bytes.exec_allocBlock
#print axioms VeritySolidCore.Direct.Bytes.bytesObs_of_allocBlock_frame
#print axioms VeritySolidCore.Direct.Bytes.exec_extCodeSize_ecm
#print axioms VeritySolidCore.Direct.Bytes.eval_extcodesize_agrees
#print axioms VeritySolidCore.Direct.Bytes.byteArray_toList_eq
#print axioms VeritySolidCore.Direct.Bytes.byteArrayToBytes_eq
#print axioms VeritySolidCore.Direct.Bytes.envAccountHasCode_of_worldRel_adopted
#print axioms VeritySolidCore.Direct.Bytes.envAccountHasCode_of_seed
#print axioms VeritySolidCore.Direct.Bytes.abi_wordToBytesBE_eq
#print axioms VeritySolidCore.Direct.Bytes.abi_encodeWord_eq_w32
#print axioms VeritySolidCore.Direct.Bytes.errorAgrees_scalars
#print axioms VeritySolidCore.Direct.Bytes.errorAgrees_zero
#print axioms VeritySolidCore.Direct.Bytes.errorAgrees_address
#print axioms VeritySolidCore.Direct.Bytes.errorAgrees_uint256
#print axioms VeritySolidCore.Direct.Bytes.encodeRevertData_custom_address
#print axioms VeritySolidCore.Direct.Bytes.exec_panicCode
#print axioms VeritySolidCore.Direct.Bytes.encodeRevertData_panic
#print axioms VeritySolidCore.Direct.Bytes.panicBytes_map_toNat
#print axioms VeritySolidCore.Direct.Bytes.encodeRevertData_panic_agrees
#print axioms VeritySolidCore.Direct.Bytes.encodeRevertData_raw_panic_agrees
#print axioms VeritySolidCore.Direct.Bytes.exprEvals_to_evalWithRuntime
#print axioms VeritySolidCore.Direct.Bytes.encodeRevertData_fromRawBytes
#print axioms VeritySolidCore.Direct.Bytes.storageMapWF_storageToWordMap
#print axioms VeritySolidCore.Direct.Bytes.storageMapWF_adoptWorld
#print axioms VeritySolidCore.Direct.Bytes.transientMapWF_adoptWorld
#print axioms VeritySolidCore.Direct.Bytes.storageMapWF_storeSlot
#print axioms VeritySolidCore.Direct.Bytes.storageAgrees_and_wf_adoptWorld
#print axioms VeritySolidCore.Direct.Bytes.worldRel_snapshotWorld_adopted
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_tryExternalCall_noCode
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_tryExternalCall_void_ok
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_tryExternalCall_typed_ok
#print axioms VeritySolidCore.Direct.Bytes.findMatch?_nil
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_tryExternalCall_revert
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_revertBytes
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_revert_custom
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_returnValues_nil
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_returnValues
#print axioms VeritySolidCore.Direct.Bytes.runAns_map
#print axioms VeritySolidCore.Direct.Bytes.callAns_of_stmtEvalsA
#print axioms VeritySolidCore.Direct.Bytes.callAns_of_rejectedValue
#print axioms VeritySolidCore.Direct.Bytes.bindArgRef?_memoryRef
#print axioms VeritySolidCore.Direct.Bytes.bindArgRef?_word
#print axioms VeritySolidCore.Direct.Bytes.bindArgsRef?_nil
#print axioms VeritySolidCore.Direct.Bytes.bindArgsRef?_cons
#print axioms VeritySolidCore.Direct.Bytes.initialFrame?_of_bindArgsRef
#print axioms VeritySolidCore.Direct.Bytes.internalCallEnter?_of_frame
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_internalCall
#print axioms VeritySolidCore.Direct.Bytes.internalCallAssign_nil
#print axioms VeritySolidCore.Direct.Bytes.internalCallAssign_ok
#print axioms VeritySolidCore.Direct.Bytes.coerceReturnBindingsRef_one
#print axioms VeritySolidCore.Direct.Bytes.coerceReturnBindingsRef_two
#print axioms VeritySolidCore.Direct.Bytes.internalCallFinish_returned
#print axioms VeritySolidCore.Direct.Bytes.internalCallFinish_normal
#print axioms VeritySolidCore.Direct.Bytes.collectReturnBindingsRef_nil
#print axioms VeritySolidCore.Direct.Bytes.internalCallFinish_reverted
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_internalCall_void
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_internalCall_ret1
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_internalCall_ret2
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_internalCall_revert
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_captureReturn_assign
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_captureReturn_empty
#print axioms VeritySolidCore.Direct.Bytes.stmtEvalsA_captureReturn_passthrough
#print axioms executeBody_eq_finishFrame
#print axioms entryState_selector
#print axioms calldataAgrees_beginTransaction
#print axioms envAgrees_beginTransaction
#print axioms worldRel_beginTransaction
#print axioms codeChannelAgrees_beginTransaction
#print axioms execStmt_stop
#print axioms execStmtList_stop_nil
#print axioms execStmtList_cons_revert
#print axioms execStmtList_append_revert
#print axioms executeBody_of_stop
#print axioms executeBody_of_return
#print axioms executeBody_of_revertWithData
#print axioms resultAgreesA_of_stop_normal
#print axioms resultAgreesA_of_revert
#print axioms eval_rawSlotRead
#print axioms eval_packedLaneRead
#print axioms exec_rawSlotWrite
#print axioms eval_shl_lane
#print axioms exec_packedLaneRMW
#print axioms writePhysicalSlots_code
#print axioms writePhysicalSlots_frame
#print axioms stmtEvalsA_storageAliasAssignSlot
#print axioms stmtEvalsA_storageAlias
#print axioms stmtEvalsA_storageAliasFrom
#print axioms exprEvals_structPackedRead
#print axioms write_path_packed_scalar
#print axioms stmtEvalsA_structPackedWrite
#print axioms storageAgrees_and_wf_storeSlot
#print axioms snapshotWorld_code_storeSlot
#print axioms worldRel_storeSlot_snapshot
#print axioms exec_amAuthorityRead
#print axioms mload_mask_bytes4
#print axioms exec_amSelector_short
#print axioms exec_amSelector_ok
#print axioms length_canCallPayloadBytes
#print axioms w32_shift224
#print axioms exec_amUnauthorizedRevert
#print axioms exec_mstore_off
#print axioms memAllocInv_writeWord_ge96
#print axioms eval_caller_masked
#print axioms eval_self_masked
#print axioms exec_amCanCallPayload_sel
#print axioms bytesObs_write3Words
#print axioms exec_amCanCallPayload_args
#print axioms exec_amCanCallPayload_allocZero
#print axioms exec_amCanCallPayload_copy4
#print axioms exec_amCanCallPayload_copy96
#print axioms exec_amCanCallStaticCall_prefix
#print axioms exec_amCanCallDecode_fail
#print axioms exec_amCanCallDecode_ok
#print axioms exec_amConsumePayload_head1
#print axioms exec_amConsumePayload_head2
#print axioms wordCopyAdd32Body_exec
#print axioms forEach_wordCopy_add32
#print axioms exec_amConsumeCall_emptyCode
#print axioms exec_amConsumeCall_revert
#print axioms exec_amConsumeCall_ok
#print axioms bytesObs_zeroFill_copy_pad
#print axioms memAllocInv_zeroFill_cpMem
#print axioms exec_amConsumePayload_body
#print axioms bytesObs_consumeWrap
#print axioms exec_amConsumePayload_wrapCore
#print axioms exec_amConsumePayload_wrap
#print axioms stmtEvalsA_memoryVarDecl_none
#print axioms stmtEvalsA_memoryVarDecl_some
#print axioms stmtEvalsA_varDecl_revert
#print axioms ozMsgData_body
#print axioms ozMsgData_call
#print axioms ozGetAMStorage_body
#print axioms ozGetAMStorage_call
#print axioms ozAuthority_body
#print axioms exprEvals_slice_bytes4_short
#print axioms exprEvals_slice_bytes4_ok
#print axioms stmtEvalsA_assign_var
#print axioms ozCanCall_payload_eq
#print axioms eval_ozCanCall_encode
#print axioms eval_ozCanCall_decode
#print axioms map_normByte_byteArrayToBytes
#print axioms decode_words_eq_scPad
#print axioms stmtList_six_skips
#print axioms ozCanCall_delay_branch
#print axioms bytesToWordBE_lt_256
#print axioms map_normByte_canCallPayloadBytes
#print axioms stmtEvalsA_memoryVarDecl_val
#print axioms ozCanCallWithDelay_body
#print axioms ozAuthority_call
#print axioms ozCanCallWithDelay_call
#print axioms ozCheck_hoist_authority
#print axioms ozCheck_prefix
#print axioms ozCheckCanCall_short
#print axioms bytesToWordBE_lt_32
#print axioms ozCheck_after_canCall
#print axioms ozCheckCanCall_immediate
#print axioms ozCheckCanCall_unauth
#print axioms ozAM_write_consumingSchedule
#print axioms eval_ozConsume_encode
#print axioms map_normByte_consumePayloadBytes
#print axioms stmtListEvalsA_singleton
#print axioms ozCheck_delayed_prefix
#print axioms ozCheckCanCall_delayed_noCode
#print axioms ozCheckCanCall_delayed_revert
#print axioms ozCheckCanCall_delayed_ok
#print axioms ozCheckCanCall_evalArgs
#print axioms ozCheckCanCall_call_normal
#print axioms ozCheckCanCall_call_reverted
#print axioms ozModBody_reverted
#print axioms ozModBody_normal
#print axioms postBody_agrees
#print axioms restricted_agrees
#print axioms ozModel_cdCopy
#print axioms ozModel_authRead
#print axioms ozModel_short
#print axioms ozModel_canCallPayload
#print axioms ozModel_to_staticcall
#print axioms ozModel_branch_immediate
#print axioms ozModel_branch_unauth
#print axioms ozModel_delayedPrefix
#print axioms ozModel_delClear0
#print axioms worldRel_entryRuntime
#print axioms encodeRevertData_unauth
#print axioms ozCanCall_decode_rel
#print axioms ozModSlice_modAgrees
#print axioms directCertA_sound
#print axioms constString_sound
#print axioms cdDecode_sound
#print axioms stmtOKA_extCodeSizeZeroRevert
#print axioms stmtListOKA_staticUint256
#print axioms stmtEvals_noStateMutE
#print axioms stmtListEvals_noStateMutE
#print axioms chkStmtE_sound
#print axioms chkListE_sound
#print axioms directCertE_sound
#print axioms stmtOKA_selfCodeZeroAnd_at
#print axioms worldRel_of_stateEnvStep
#print axioms stmtOK_to_mutOKA
#print axioms stmtListOK_to_mutOKA
#print axioms stmtListOKA_staticWord_at
#print axioms stmtListOKA_emptyValueCall
#print axioms restricted_agrees_postE
#print axioms directCertAE_sound
#print axioms stmtEvals_stateEnvSafeE
#print axioms stmtListEvals_stateEnvSafeE
#print axioms stmtOK_to_mutOKAE
#print axioms stmtListOK_to_mutOKAE
#print axioms stmtListOK_callSlotPtr
#print axioms stmtEvals_checkInitializing
#print axioms VeritySolidCore.Direct.Bytes.execStmtList_safeERC20
#print axioms VeritySolidCore.Direct.Bytes.matchSafeERC20MStmts?_exec
#print axioms VeritySolidCore.Direct.Bytes.stmtOKA_safeERC20
