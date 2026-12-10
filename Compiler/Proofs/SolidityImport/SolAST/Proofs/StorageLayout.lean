import Compiler.Proofs.SolidityImport.SolAST.StateBridge

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (Address SolcoreExecState SolcoreFrameSnapshot)
open Compiler.Proofs.SolidityImport.SolAST

variable {errs : List ErrorDef}

/-!
# Stage 2 Proof Library: ERC-7201 Storage Layout, Mappings & Packed Bitfields (`WP-2B`)

Mechanizes the compositional refinement theorems connecting `SolAST` storage layout
expressions and statements to `Verity.Core.Model.Denote` (`Import.lean` lowering):

1. **ERC-7201 Namespace Roots & Struct Field Slot Offsets**:
   `erc7201Root_refines`, `topSlot_refines`, `structFieldSlot_zero_refines`,
   `structFieldSlot_add_refines`, and `rawStructMemberSlot`.
2. **Solidity Mapping Slot Lowering (`mstore 0; mstore 32; keccak256 0 64`)**:
   `exprIndependentOfMemory`, `exprIndependentOfBinding`, `mappingSlotStmts`,
   `mappingSlotStmts_exec`, `mapIndex_mstore_keccak_refines`,
   `mapIndex_captured_mstore_keccak_refines`, and `nestedMapIndex_refines`.
3. **Packed & Unpacked Storage Reads (`SolExpr.storageRead` ↔ `_verity_raw_storage`)**:
   `packedReadWord_val_eq`, `storageRead_unpacked_refines`,
   `storageRead_unpacked_clean_refines`, `storageRead_packed_uint_refines`
   (including `offset = 0`), `storageRead_packed_address_refines`,
   `storageRead_packed_bool_refines`, `storageRead_packed_int_refines`, and
   `storageRead_packed_udvt_refines`.
4. **Packed & Unpacked Storage Writes (`SolStmt.storageWrite` ↔ `_verity_raw_storage`)
   & Sibling Non-Interference**:
   `storageWrite_unpacked_refines`, `packedClearMask`, `packedWriteExpr`,
   `packedWriteExpr_eq_packedWriteWord`, `storageWrite_packed_refines`,
   `storageWrite_packed_direct_refines`, `testBit_packedWriteWord`,
   `packedWriteWord_disjoint_read`, `packedWriteWord_same_read`,
   `packedWriteWord_overwrite_same`, and `packedWriteWord_comm_disjoint`.
5. **Direct Named Storage Fields (`Expr.storage`, `Stmt.setStorage`,
   `Expr.mappingUint`, `Stmt.setMappingUint`, `Expr.mapping`, `Stmt.setMapping`)**:
   Bridges standard non-ERC-7201 named Verity storage and mapping operations to
   `SolAST` `topSlot` + `mapIndex` + `storageRead` / `storageWrite`.
-/

/-! ## 0. Internal Structural Helpers on `Denote.execStmtList` and `Uint256` -/

@[simp] private theorem uint256_ofNat_val (u : Verity.Core.Uint256) :
    Verity.Core.Uint256.ofNat u.val = u := by
  apply Verity.Core.Uint256.ext
  exact Nat.mod_eq_of_lt u.isLt

@[simp] theorem denote_execStmtList_nil
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState) :
    Denote.execStmtList oracle fields dState [] = .continue dState := by
  unfold Denote.execStmtList
  rfl

@[simp] theorem denote_execStmtList_cons
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (s : Stmt) (rest : List Stmt) :
    Denote.execStmtList oracle fields dState (s :: rest) =
      match Denote.execStmt oracle fields dState s with
      | .continue next => Denote.execStmtList oracle fields next rest
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := by
  conv => lhs; unfold Denote.execStmtList
  rfl

theorem denote_execStmtList_append_continue
    {oracle : DenoteOracle} {fields : List Field}
    {dState dMid : DenoteState} {s1 : List Stmt} (s2 : List Stmt)
    (h1 : Denote.execStmtList oracle fields dState s1 = .continue dMid) :
    Denote.execStmtList oracle fields dState (s1 ++ s2) =
      Denote.execStmtList oracle fields dMid s2 := by
  induction s1 generalizing dState with
  | nil =>
      rw [denote_execStmtList_nil] at h1
      injection h1 with hEq
      subst hEq
      rfl
  | cons s rest ih =>
      rw [List.cons_append, denote_execStmtList_cons]
      rw [denote_execStmtList_cons] at h1
      cases hStep : Denote.execStmt oracle fields dState s with
      | «continue» next =>
          rw [hStep] at h1
          exact ih h1
      | stop next => rw [hStep] at h1; cases h1
      | «return» val next => rw [hStep] at h1; cases h1
      | revert => rw [hStep] at h1; cases h1
      | revertWithData data => rw [hStep] at h1; cases h1

private theorem lookupValue_bindValue_same' (bindings : Env) (name : String) (val : Nat) :
    Denote.lookupValue (Denote.bindValue bindings name val) name = val := by
  simp [Denote.lookupValue, Denote.bindValue]

private theorem lookupValue_bindValue_other' (bindings : Env) {written query : String} (val : Nat)
    (hNe : query ≠ written) :
    Denote.lookupValue (Denote.bindValue bindings written val) query =
      Denote.lookupValue bindings query := by
  have hBeq : (written == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = written) && decide (a.1 = query))) =
      (fun a => a.1 == query) := by
    funext a
    by_cases h : a.1 = query <;> simp [h, hNe]
  simp [Denote.lookupValue, Denote.bindValue, hBeq, List.find?_filter, hPred]

private theorem packedBitsValid_iff (pb : PackedBits) :
    Denote.packedBitsValid pb = true ↔
      0 < pb.width ∧ pb.width ≤ 256 ∧ pb.offset < 256 ∧ pb.offset + pb.width ≤ 256 := by
  unfold Denote.packedBitsValid
  simp only [Bool.and_eq_true, gt_iff_lt, decide_eq_true_eq]
  omega

theorem packedMaskNat_eq_two_pow_sub_one {pb : PackedBits} (hLe : pb.width ≤ 256) :
    Denote.packedMaskNat pb = 2 ^ pb.width - 1 := by
  unfold Denote.packedMaskNat
  by_cases hGe : pb.width ≥ 256
  · have hEq : pb.width = 256 := by omega
    rw [if_pos hGe, hEq]
  · simp [hGe]

theorem packedMaskNat_lt_modulus (pb : PackedBits) :
    Denote.packedMaskNat pb < 2 ^ 256 := by
  unfold Denote.packedMaskNat
  split
  · decide
  · rename_i hNotGe
    have hLt256 : pb.width < 256 := by omega
    have hPowLt : 2 ^ pb.width < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hLt256
    omega

/-! ## 1. ERC-7201 Root & Struct Field Slot Refinement -/

/-- Mirror of `Import.lean`'s `rawStructMemberSlot`: omits `+ 0` when `wordOffset = 0`. -/
def rawStructMemberSlot (baseExpr : Compiler.CompilationModel.Expr) (wordOffset : Nat) :
    Compiler.CompilationModel.Expr :=
  if wordOffset == 0 then baseExpr else .add baseExpr (.literal wordOffset)

/-- `SolExpr.erc7201Root slotConst structName` evaluates to `slotConst` and matches
    `Compiler.CompilationModel.Expr.literal slotConst.val`. -/
theorem erc7201Root_refines
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (sState : SolState) (dState : DenoteState)
    (slotConst : Word) (structName : String) :
    evalExpr fuel c oracle assumed sState (.erc7201Root slotConst structName) =
      .ok [slotConst] sState ∧
    Denote.evalExpr oracle fields dState (.literal slotConst.val) = some slotConst.val := by
  refine ⟨evalExpr_erc7201Root fuel c oracle assumed sState slotConst structName, ?_⟩
  change some (Denote.wordNormalize slotConst.val) = some slotConst.val
  rw [SolcoreBridge.Word.wordNormalize_val]

/-- `SolExpr.topSlot slotConst ty` evaluates to `slotConst` and matches
    `Compiler.CompilationModel.Expr.literal slotConst.val`. -/
theorem topSlot_refines
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (sState : SolState) (dState : DenoteState)
    (slotConst : Word) (ty : SolType) :
    evalExpr fuel c oracle assumed sState (.topSlot slotConst ty) =
      .ok [slotConst] sState ∧
    Denote.evalExpr oracle fields dState (.literal slotConst.val) = some slotConst.val := by
  refine ⟨evalExpr_topSlot fuel c oracle assumed sState slotConst ty, ?_⟩
  change some (Denote.wordNormalize slotConst.val) = some slotConst.val
  rw [SolcoreBridge.Word.wordNormalize_val]

/-- When `wordOffset = 0`, `SolExpr.structFieldSlot baseExpr 0 ty` evaluates to the exact
    same `slotWord` as `baseExpr` and matches `vBaseExpr` directly (no `+ 0` needed). -/
theorem structFieldSlot_zero_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {sState sState1 : SolState} {dState1 : DenoteState}
    {baseExpr : SolExpr} {vBaseExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} (ty : SolType)
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseExpr).toOne = .ok slotWord sState1)
    (hBaseVer : Denote.evalExpr oracle fields dState1 vBaseExpr = some slotWord.val) :
    evalExpr fuel c oracle assumed sState (.structFieldSlot baseExpr 0 ty) =
      .ok [slotWord] sState1 ∧
    Denote.evalExpr oracle fields dState1 vBaseExpr =
      some (Word.ofNatModulo (slotWord.val + 0)).val := by
  refine ⟨?_, ?_⟩
  · rw [evalExpr_structFieldSlot, hBaseSol]
    simp [Word.ofNatModulo_val]
  · simp [Word.ofNatModulo_val, hBaseVer]

/-- For any `wordOffset`, `SolExpr.structFieldSlot baseExpr wordOffset ty` wraps modulo `2^256`
    and matches `Expr.add vBaseExpr (.literal wordOffset)`. -/
theorem structFieldSlot_add_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {sState sState1 : SolState} {dState1 : DenoteState}
    {baseExpr : SolExpr} {vBaseExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} (wordOffset : Nat) (ty : SolType)
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseExpr).toOne = .ok slotWord sState1)
    (hBaseVer : Denote.evalExpr oracle fields dState1 vBaseExpr = some slotWord.val) :
    evalExpr fuel c oracle assumed sState (.structFieldSlot baseExpr wordOffset ty) =
      .ok [Word.ofNatModulo (slotWord.val + wordOffset)] sState1 ∧
    Denote.evalExpr oracle fields dState1 (.add vBaseExpr (.literal wordOffset)) =
      some (Word.ofNatModulo (slotWord.val + wordOffset)).val := by
  refine ⟨by rw [evalExpr_structFieldSlot, hBaseSol], ?_⟩
  have hDef : Denote.evalExpr oracle fields dState1 (.add vBaseExpr (.literal wordOffset)) =
      ((Denote.evalExpr oracle fields dState1 vBaseExpr).bind fun a =>
        (Denote.evalExpr oracle fields dState1 (.literal wordOffset)).bind fun b =>
          some ((Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val)) := rfl
  have hLit : Denote.evalExpr oracle fields dState1 (.literal wordOffset) =
      some (Denote.wordNormalize wordOffset) := rfl
  rw [hDef, hBaseVer, hLit]
  dsimp only [Option.bind]
  congr 1
  change ((slotWord.val % 2 ^ 256 + (wordOffset % 2 ^ 256) % 2 ^ 256) % 2 ^ 256) =
    (slotWord.val + wordOffset) % 2 ^ 256
  rw [Nat.mod_mod, ← Nat.add_mod]

/-- Unified refinement for `Import.lean`'s `rawStructMemberSlot` across both `wordOffset = 0`
    and `wordOffset ≠ 0`. -/
theorem structFieldSlot_rawStructMemberSlot_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {sState sState1 : SolState} {dState1 : DenoteState}
    {baseExpr : SolExpr} {vBaseExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} (wordOffset : Nat) (ty : SolType)
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseExpr).toOne = .ok slotWord sState1)
    (hBaseVer : Denote.evalExpr oracle fields dState1 vBaseExpr = some slotWord.val) :
    evalExpr fuel c oracle assumed sState (.structFieldSlot baseExpr wordOffset ty) =
      .ok [Word.ofNatModulo (slotWord.val + wordOffset)] sState1 ∧
    Denote.evalExpr oracle fields dState1 (rawStructMemberSlot vBaseExpr wordOffset) =
      some (Word.ofNatModulo (slotWord.val + wordOffset)).val := by
  unfold rawStructMemberSlot
  by_cases hZero : wordOffset = 0
  · subst hZero
    simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, Word.ofNatModulo_val]
    exact ⟨(structFieldSlot_zero_refines ty hBaseSol hBaseVer).1, hBaseVer⟩
  · have hBeq : (wordOffset == 0) = false := beq_eq_false_iff_ne.mpr hZero
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact structFieldSlot_add_refines wordOffset ty hBaseSol hBaseVer

/-! ## 2. Mapping Slot Lowering (`mstore 0 key; mstore 32 base; letVar slot (keccak256 0 64)`) -/

/-- Computable syntactic check that a Verity `Expr` does not read EVM scratch/heap memory
    (`mload`, `keccak256`, `memoryArrayElement`, `returndataOptionalBoolAt`), so its
    evaluation is invariant across `mstore`. -/
def exprIndependentOfMemory : Compiler.CompilationModel.Expr → Bool
  | .literal _ | .param _ | .localVar _ | .immutable _ => true
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue
  | .selfBalance | .blockTimestamp | .blockNumber | .blobbasefee
  | .baseFee | .gasPrice | .calldatasize | .returndataSize => true
  | .storage _ | .storageAddr _ | .storageArrayLength _ | .constructorArg _ => true
  | .memoryArrayLength _ | .arrayLength _ | .dynamicBytesEq _ _ => true
  | .storageArrayElement _ idx | .arrayElement _ idx
  | .arrayElementDynamicDataOffset _ idx
  | .arrayElementDynamicMemberLength _ idx _
  | .arrayElementDynamicMemberDataOffset _ idx _
  | .arrayElementDynamicWord _ idx _ =>
      exprIndependentOfMemory idx
  | .arrayElementDynamicMemberElement _ idx _ innerIdx =>
      exprIndependentOfMemory idx && exprIndependentOfMemory innerIdx
  | .tload a | .calldataload a | .extcodesize a
  | .bitNot a | .logicalNot a =>
      exprIndependentOfMemory a
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .eq a b | .ge a b | .gt a b | .lt a b | .le a b
  | .logicalAnd a b | .logicalOr a b | .min a b | .max a b
  | .wMulDown a b | .wDivUp a b | .ceilDiv a b
  | .shl a b | .shr a b | .slt a b | .sgt a b | .sdiv a b | .smod a b
  | .sar a b | .byte a b | .signextend a b =>
      exprIndependentOfMemory a && exprIndependentOfMemory b
  | .mulDivDown a b c | .mulDivUp a b c | .ite a b c =>
      exprIndependentOfMemory a && exprIndependentOfMemory b && exprIndependentOfMemory c
  | .mapping _ k | .mappingWord _ k _ | .mappingUint _ k
  | .structMember _ k _ | .mappingPackedWord _ k _ _
  | .mappingChain _ [k] =>
      exprIndependentOfMemory k
  | .mapping2 _ k1 k2 | .mapping2Word _ k1 k2 _ | .structMember2 _ k1 k2 _
  | .mappingChain _ [k1, k2] =>
      exprIndependentOfMemory k1 && exprIndependentOfMemory k2
  | _ => false

@[simp] theorem exprIndependentOfMemory_rawStructMemberSlot
    (baseExpr : Compiler.CompilationModel.Expr) (wordOffset : Nat) :
    exprIndependentOfMemory (rawStructMemberSlot baseExpr wordOffset) =
      exprIndependentOfMemory baseExpr := by
  unfold rawStructMemberSlot
  by_cases h : wordOffset == 0 <;> simp [h, exprIndependentOfMemory]

/-- Any expression satisfying `exprIndependentOfMemory` evaluates identically across
    any `DenoteState` transition that only updates `memory` and `byteMemory` (such as
    `writePhysicalMemoryValue` from `Stmt.mstore`). -/
theorem evalExpr_eq_of_same_nonMemory
    (oracle : DenoteOracle) (fields : List Field)
    (s1 s2 : DenoteState)
    (hWords : s1.world.storageWords = s2.world.storageWords)
    (hArr : s1.world.storageArray = s2.world.storageArray)
    (hSender : s1.world.sender = s2.world.sender)
    (hThis : s1.world.thisAddress = s2.world.thisAddress)
    (hOrigin : s1.world.txOrigin = s2.world.txOrigin)
    (hVal : s1.world.msgValue = s2.world.msgValue)
    (hBal : s1.world.selfBalance = s2.world.selfBalance)
    (hTs : s1.world.blockTimestamp = s2.world.blockTimestamp)
    (hBn : s1.world.blockNumber = s2.world.blockNumber)
    (hChain : s1.world.chainId = s2.world.chainId)
    (hBlob : s1.world.blobBaseFee = s2.world.blobBaseFee)
    (hBase : s1.world.baseFee = s2.world.baseFee)
    (hGas : s1.world.gasPrice = s2.world.gasPrice)
    (hCdSz : s1.world.calldataSize = s2.world.calldataSize)
    (hCd : s1.world.calldata = s2.world.calldata)
    (hCodeSz : s1.world.codeSize = s2.world.codeSize)
    (hRd : s1.world.returndata = s2.world.returndata)
    (hRawRd : s1.world.rawReturndata = s2.world.rawReturndata)
    (hImm : s1.immutable = s2.immutable)
    (hBind : s1.bindings = s2.bindings)
    (hSel : s1.selector = s2.selector) :
    ∀ e : Compiler.CompilationModel.Expr,
      exprIndependentOfMemory e = true →
      Denote.evalExpr oracle fields s1 e = Denote.evalExpr oracle fields s2 e
  | .literal _, _ => rfl
  | .param _, _ => by simp [Denote.evalExpr, hBind]
  | .localVar _, _ => by simp [Denote.evalExpr, hBind]
  | .immutable _, _ => by simp [Denote.evalExpr, hImm]
  | .caller, _ => by simp [Denote.evalExpr, hSender]
  | .contractAddress, _ => by simp [Denote.evalExpr, hThis]
  | .txOrigin, _ => by simp [Denote.evalExpr, hOrigin]
  | .chainid, _ => by simp [Denote.evalExpr, hChain]
  | .msgValue, _ => by simp [Denote.evalExpr, hVal]
  | .selfBalance, _ => by simp [Denote.evalExpr, hBal]
  | .blockTimestamp, _ => by simp [Denote.evalExpr, hTs]
  | .blockNumber, _ => by simp [Denote.evalExpr, hBn]
  | .blobbasefee, _ => by simp [Denote.evalExpr, hBlob]
  | .baseFee, _ => by simp [Denote.evalExpr, hBase]
  | .gasPrice, _ => by simp [Denote.evalExpr, hGas]
  | .calldatasize, _ => by simp [Denote.evalExpr, hCdSz]
  | .returndataSize, _ => by simp [Denote.evalExpr, Verity.ContractState.returndataSize, hRd, hRawRd]
  | .constructorArg _, _ => by simp [Denote.evalExpr, hBind]
  | .memoryArrayLength _, _ => by simp [Denote.evalExpr, hBind]
  | .arrayLength _, _ => by simp [Denote.evalExpr, hBind]
  | .dynamicBytesEq _ _, _ => by simp [Denote.evalExpr, hBind, hSel, hCd]
  | .storage fieldName, _ => by
      simp only [Denote.evalExpr]
      cases findFieldWithResolvedSlot fields fieldName with
      | none => rfl
      | some fs =>
          simp [Denote.readFieldWord, Verity.ContractState.readTransient,
            Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
            Verity.ContractState.storage, hWords]
  | .storageAddr fieldName, _ => by
      simp only [Denote.evalExpr]
      cases findFieldWithResolvedSlot fields fieldName with
      | none => rfl
      | some fs =>
          by_cases ht : fs.1.isTransient <;>
            simp [ht, Verity.ContractState.readTransient, Verity.ContractState.transientStorage,
              Verity.ContractState.readAddrSlot, Verity.ContractState.storageAddr, hWords]
  | .storageArrayLength fieldName, _ => by
      simp only [Denote.evalExpr]
      cases findFieldWithResolvedSlot fields fieldName with
      | none => rfl
      | some fs =>
          rcases fs with ⟨f, sl⟩
          cases f.ty <;> simp [Verity.ContractState.readArray, hArr]
  | .storageArrayElement fieldName idx, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 idx with
      | none => rfl
      | some idxVal =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName with
          | none => rfl
          | some fs =>
              rcases fs with ⟨f, sl⟩
              cases hTy : f.ty <;>
                simp [Verity.ContractState.readArray, hArr,
                  Denote.readFixedUint128ArrayElement, Denote.readFieldWord,
                  Verity.ContractState.readTransient, Verity.ContractState.transientStorage,
                  Verity.ContractState.readSlot, Verity.ContractState.storage, hWords]
  | .arrayElement _ idx, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp [Denote.evalExpr, ih, hBind, hSel, hCd]
  | .arrayElementDynamicDataOffset _ idx, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp [Denote.evalExpr, ih, hBind, hSel, hCd]
  | .arrayElementDynamicMemberLength _ idx _, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp [Denote.evalExpr, ih, hBind, hSel, hCd]
  | .arrayElementDynamicMemberDataOffset _ idx _, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp [Denote.evalExpr, ih, hBind, hSel, hCd]
  | .arrayElementDynamicWord _ idx _, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep
      simp [Denote.evalExpr, ih, hBind, hSel, hCd]
  | .arrayElementDynamicMemberElement _ idx _ innerIdx, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have ih1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel idx hIndep.1
      have ih2 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel innerIdx hIndep.2
      simp [Denote.evalExpr, ih1, ih2, hBind, hSel, hCd]
  | .tload a, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 a <;>
        simp [Verity.ContractState.readTransient, Verity.ContractState.transientStorage, hWords]
  | .calldataload a, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hIndep
      simp [Denote.evalExpr, ih, hSel, hCd]
  | .extcodesize a, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hIndep
      simp [Denote.evalExpr, ih, hCodeSz]
  | .bitNot a, hIndep | .logicalNot a, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hIndep
      simp [Denote.evalExpr, ih]
  | .add a b, hIndep | .sub a b, hIndep | .mul a b, hIndep | .div a b, hIndep | .mod a b, hIndep
  | .bitAnd a b, hIndep | .bitOr a b, hIndep | .bitXor a b, hIndep
  | .eq a b, hIndep | .ge a b, hIndep | .gt a b, hIndep | .lt a b, hIndep | .le a b, hIndep
  | .logicalAnd a b, hIndep | .logicalOr a b, hIndep | .min a b, hIndep | .max a b, hIndep
  | .wMulDown a b, hIndep | .wDivUp a b, hIndep | .ceilDiv a b, hIndep
  | .shl a b, hIndep | .shr a b, hIndep | .slt a b, hIndep | .sgt a b, hIndep
  | .sdiv a b, hIndep | .smod a b, hIndep | .sar a b, hIndep
  | .byte a b, hIndep | .signextend a b, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have ihA := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hIndep.1
      have ihB := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel b hIndep.2
      simp [Denote.evalExpr, ihA, ihB]
  | .mulDivDown a b c, hIndep | .mulDivUp a b c, hIndep | .ite a b c, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      rcases hIndep with ⟨⟨hA, hB⟩, hC⟩
      have ihA := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel a hA
      have ihB := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel b hB
      have ihC := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel c hC
      simp only [Denote.evalExpr, ihA, ihB, ihC]
  | .mapping fieldName k, hIndep | .mappingUint fieldName k, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 k with
      | none => rfl
      | some kVal =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName <;>
            simp [Denote.readFieldWord, Verity.ContractState.readTransient,
              Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
              Verity.ContractState.storage, hWords]
  | .mappingWord fieldName k _, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 k with
      | none => rfl
      | some kVal =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName <;>
            simp [Denote.readFieldWord, Verity.ContractState.readTransient,
              Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
              Verity.ContractState.storage, hWords]
  | .mappingPackedWord fieldName k _ _, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 k with
      | none => rfl
      | some kVal =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName <;>
            simp [Denote.readFieldWord, Verity.ContractState.readTransient,
              Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
              Verity.ContractState.storage, hWords]
  | .structMember fieldName k memberName, hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have ih := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k hIndep
      simp only [Denote.evalExpr, ih]
      cases Denote.evalExpr oracle fields s2 k with
      | none => rfl
      | some kVal =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName with
          | none => rfl
          | some fs =>
              cases findStructMembers fields fieldName with
              | none => rfl
              | some members =>
                  cases findStructMember members memberName <;>
                    simp [Denote.readFieldWord, Verity.ContractState.readTransient,
                      Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
                      Verity.ContractState.storage, hWords]
  | .mapping2 fieldName k1 k2, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have ih1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k1 hIndep.1
      have ih2 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k2 hIndep.2
      simp only [Denote.evalExpr, ih1, ih2]
      cases Denote.evalExpr oracle fields s2 k1 with
      | none => rfl
      | some v1 =>
          dsimp only [Bind.bind, Option.bind]
          cases Denote.evalExpr oracle fields s2 k2 with
          | none => rfl
          | some v2 =>
              dsimp only [Bind.bind, Option.bind]
              cases findFieldWithResolvedSlot fields fieldName <;>
                simp [Denote.readFieldWord, Verity.ContractState.readTransient,
                  Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
                  Verity.ContractState.storage, hWords]
  | .mapping2Word fieldName k1 k2 _, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have ih1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k1 hIndep.1
      have ih2 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k2 hIndep.2
      simp only [Denote.evalExpr, ih1, ih2]
      cases Denote.evalExpr oracle fields s2 k1 with
      | none => rfl
      | some v1 =>
          dsimp only [Bind.bind, Option.bind]
          cases Denote.evalExpr oracle fields s2 k2 with
          | none => rfl
          | some v2 =>
              dsimp only [Bind.bind, Option.bind]
              cases findFieldWithResolvedSlot fields fieldName <;>
                simp [Denote.readFieldWord, Verity.ContractState.readTransient,
                  Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
                  Verity.ContractState.storage, hWords]
  | .structMember2 fieldName k1 k2 memberName, hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have ih1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k1 hIndep.1
      have ih2 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k2 hIndep.2
      simp only [Denote.evalExpr, ih1, ih2]
      cases Denote.evalExpr oracle fields s2 k1 with
      | none => rfl
      | some v1 =>
          dsimp only [Bind.bind, Option.bind]
          cases Denote.evalExpr oracle fields s2 k2 with
          | none => rfl
          | some v2 =>
              dsimp only [Bind.bind, Option.bind]
              cases findFieldWithResolvedSlot fields fieldName with
              | none => rfl
              | some fs =>
                  cases findStructMembers fields fieldName with
                  | none => rfl
                  | some members =>
                      cases findStructMember members memberName <;>
                        simp [Denote.readFieldWord, Verity.ContractState.readTransient,
                          Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
                          Verity.ContractState.storage, hWords]
  | .mappingChain fieldName [k1], hIndep => by
      simp only [exprIndependentOfMemory] at hIndep
      have hk1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k1 hIndep
      simp only [Denote.evalExpr, hk1]
      cases Denote.evalExpr oracle fields s2 k1 with
      | none => rfl
      | some v1 =>
          dsimp only [Bind.bind, Option.bind]
          cases findFieldWithResolvedSlot fields fieldName <;>
            simp [Denote.readFieldWord, Verity.ContractState.readTransient,
              Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
              Verity.ContractState.storage, hWords]
  | .mappingChain fieldName [k1, k2], hIndep => by
      simp only [exprIndependentOfMemory, Bool.and_eq_true] at hIndep
      have hk1 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k1 hIndep.1
      have hk2 := evalExpr_eq_of_same_nonMemory oracle fields s1 s2 hWords hArr hSender hThis
        hOrigin hVal hBal hTs hBn hChain hBlob hBase hGas hCdSz hCd hCodeSz hRd hRawRd
        hImm hBind hSel k2 hIndep.2
      simp only [Denote.evalExpr, hk1, hk2]
      cases Denote.evalExpr oracle fields s2 k1 with
      | none => rfl
      | some v1 =>
          dsimp only [Bind.bind, Option.bind]
          cases Denote.evalExpr oracle fields s2 k2 with
          | none => rfl
          | some v2 =>
              dsimp only [Bind.bind, Option.bind]
              cases findFieldWithResolvedSlot fields fieldName <;>
                simp [Denote.readFieldWord, Verity.ContractState.readTransient,
                  Verity.ContractState.transientStorage, Verity.ContractState.readSlot,
                  Verity.ContractState.storage, hWords]
  | .mappingChain _ [], hIndep => by simp [exprIndependentOfMemory] at hIndep
  | .mappingChain _ (_ :: _ :: _ :: _), hIndep => by simp [exprIndependentOfMemory] at hIndep
  | .memoryArrayElement _ _, hIndep
  | .paramDynamicHeadWord _ _, hIndep
  | .paramDynamicMemberLength _ _, hIndep
  | .paramDynamicMemberDataOffset _ _, hIndep
  | .paramDynamicMemberElement _ _ _, hIndep
  | .paramDynamicStaticComposite _ _, hIndep
  | .arrayElementWord _ _ _ _, hIndep
  | .abiLiteral _, hIndep
  | .intrinsic _ _ _ _, hIndep
  | .forkIfAtLeast _ _ _, hIndep
  | .mulDiv512Down _ _ _, hIndep
  | .mulDiv512Up _ _ _, hIndep
  | .mload _, hIndep
  | .call _ _ _ _ _ _ _, hIndep
  | .staticcall _ _ _ _ _ _, hIndep
  | .delegatecall _ _ _ _ _ _, hIndep
  | .returndataOptionalBoolAt _, hIndep
  | .externalCall _ _, hIndep
  | .internalCall _ _, hIndep
  | .keccak256 _ _, hIndep
  | .adtConstruct _ _ _, hIndep
  | .adtTag _ _, hIndep
  | .adtField _ _ _ _ _, hIndep => by simp [exprIndependentOfMemory] at hIndep

/-- `writePhysicalMemoryValue` (`Stmt.mstore`) preserves `Denote.evalExpr` on any
    memory-independent expression. -/
theorem evalExpr_writePhysicalMemoryValue_of_indep
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (off : Nat) (val : Verity.Core.Uint256)
    {e : Compiler.CompilationModel.Expr} (hIndep : exprIndependentOfMemory e = true) :
    Denote.evalExpr oracle fields
      ({ dState with world := dState.world.writePhysicalMemoryValue off val }) e =
    Denote.evalExpr oracle fields dState e :=
  evalExpr_eq_of_same_nonMemory oracle fields
    { dState with world := dState.world.writePhysicalMemoryValue off val } dState
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl e hIndep

/-- Computable syntactic check that a Verity `Expr` does not reference local binding `varName`
    (nor dynamic-array `<varName>_length` / `<varName>_data_offset` bindings). -/
def exprIndependentOfBinding (varName : String) : Compiler.CompilationModel.Expr → Bool
  | .literal _ | .immutable _ => true
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue
  | .selfBalance | .blockTimestamp | .blockNumber | .blobbasefee
  | .baseFee | .gasPrice | .calldatasize | .returndataSize => true
  | .storage _ | .storageAddr _ | .storageArrayLength _ => true
  | .param name | .localVar name => name != varName
  | .storageArrayElement _ idx | .tload idx | .calldataload idx
  | .extcodesize idx | .returndataOptionalBoolAt idx | .mload idx
  | .bitNot idx | .logicalNot idx =>
      exprIndependentOfBinding varName idx
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .eq a b | .ge a b | .gt a b | .lt a b | .le a b
  | .logicalAnd a b | .logicalOr a b | .min a b | .max a b
  | .wMulDown a b | .wDivUp a b | .ceilDiv a b
  | .shl a b | .shr a b | .slt a b | .sgt a b | .sdiv a b | .smod a b
  | .sar a b | .byte a b | .signextend a b | .keccak256 a b =>
      exprIndependentOfBinding varName a && exprIndependentOfBinding varName b
  | .mulDivDown a b c | .mulDivUp a b c | .ite a b c =>
      exprIndependentOfBinding varName a &&
      exprIndependentOfBinding varName b &&
      exprIndependentOfBinding varName c
  | .mapping _ k | .mappingWord _ k _ | .mappingUint _ k
  | .structMember _ k _ | .mappingPackedWord _ k _ _
  | .mappingChain _ [k] =>
      exprIndependentOfBinding varName k
  | .mapping2 _ k1 k2 | .mapping2Word _ k1 k2 _ | .structMember2 _ k1 k2 _
  | .mappingChain _ [k1, k2] =>
      exprIndependentOfBinding varName k1 && exprIndependentOfBinding varName k2
  | _ => false

@[simp] theorem exprIndependentOfBinding_rawStructMemberSlot
    (varName : String) (baseExpr : Compiler.CompilationModel.Expr) (wordOffset : Nat) :
    exprIndependentOfBinding varName (rawStructMemberSlot baseExpr wordOffset) =
      exprIndependentOfBinding varName baseExpr := by
  unfold rawStructMemberSlot
  by_cases h : wordOffset == 0 <;> simp [h, exprIndependentOfBinding]

/-- Binding a variable `varName` leaves `Denote.evalExpr` unchanged on any expression
    satisfying `exprIndependentOfBinding varName e = true`. -/
theorem evalExpr_bindValue_of_indep
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (varName : String) (val : Nat) :
    ∀ e : Compiler.CompilationModel.Expr,
      exprIndependentOfBinding varName e = true →
      Denote.evalExpr oracle fields
        ({ dState with bindings := Denote.bindValue dState.bindings varName val }) e =
      Denote.evalExpr oracle fields dState e
  | .literal _, _ | .immutable _, _ | .caller, _ | .contractAddress, _
  | .txOrigin, _ | .chainid, _ | .msgValue, _ | .selfBalance, _
  | .blockTimestamp, _ | .blockNumber, _ | .blobbasefee, _
  | .baseFee, _ | .gasPrice, _ | .calldatasize, _ | .returndataSize, _
  | .storage _, _ | .storageAddr _, _ | .storageArrayLength _, _ => rfl
  | .param name, hIndep | .localVar name, hIndep => by
      simp only [exprIndependentOfBinding, bne_iff_ne] at hIndep
      simp [Denote.evalExpr, lookupValue_bindValue_other' _ _ hIndep]
  | .storageArrayElement _ idx, hIndep | .tload idx, hIndep | .calldataload idx, hIndep
  | .extcodesize idx, hIndep | .returndataOptionalBoolAt idx, hIndep | .mload idx, hIndep
  | .bitNot idx, hIndep | .logicalNot idx, hIndep => by
      simp only [exprIndependentOfBinding] at hIndep
      have ih := evalExpr_bindValue_of_indep oracle fields dState varName val idx hIndep
      simp [Denote.evalExpr, ih]
  | .add a b, hIndep | .sub a b, hIndep | .mul a b, hIndep | .div a b, hIndep | .mod a b, hIndep
  | .bitAnd a b, hIndep | .bitOr a b, hIndep | .bitXor a b, hIndep
  | .eq a b, hIndep | .ge a b, hIndep | .gt a b, hIndep | .lt a b, hIndep | .le a b, hIndep
  | .logicalAnd a b, hIndep | .logicalOr a b, hIndep | .min a b, hIndep | .max a b, hIndep
  | .wMulDown a b, hIndep | .wDivUp a b, hIndep | .ceilDiv a b, hIndep
  | .shl a b, hIndep | .shr a b, hIndep | .slt a b, hIndep | .sgt a b, hIndep
  | .sdiv a b, hIndep | .smod a b, hIndep | .sar a b, hIndep
  | .byte a b, hIndep | .signextend a b, hIndep | .keccak256 a b, hIndep => by
      simp only [exprIndependentOfBinding, Bool.and_eq_true] at hIndep
      have ihA := evalExpr_bindValue_of_indep oracle fields dState varName val a hIndep.1
      have ihB := evalExpr_bindValue_of_indep oracle fields dState varName val b hIndep.2
      simp [Denote.evalExpr, ihA, ihB]
  | .mulDivDown a b c, hIndep | .mulDivUp a b c, hIndep | .ite a b c, hIndep => by
      simp only [exprIndependentOfBinding, Bool.and_eq_true] at hIndep
      rcases hIndep with ⟨⟨hA, hB⟩, hC⟩
      have ihA := evalExpr_bindValue_of_indep oracle fields dState varName val a hA
      have ihB := evalExpr_bindValue_of_indep oracle fields dState varName val b hB
      have ihC := evalExpr_bindValue_of_indep oracle fields dState varName val c hC
      simp only [Denote.evalExpr, ihA, ihB, ihC]
  | .mapping _ k, hIndep | .mappingWord _ k _, hIndep | .mappingUint _ k, hIndep
  | .structMember _ k _, hIndep | .mappingPackedWord _ k _ _, hIndep
  | .mappingChain _ [k], hIndep => by
      simp only [exprIndependentOfBinding] at hIndep
      have ih := evalExpr_bindValue_of_indep oracle fields dState varName val k hIndep
      simp [Denote.evalExpr, ih]
  | .mapping2 _ k1 k2, hIndep | .mapping2Word _ k1 k2 _, hIndep
  | .structMember2 _ k1 k2 _, hIndep | .mappingChain _ [k1, k2], hIndep => by
      simp only [exprIndependentOfBinding, Bool.and_eq_true] at hIndep
      have ih1 := evalExpr_bindValue_of_indep oracle fields dState varName val k1 hIndep.1
      have ih2 := evalExpr_bindValue_of_indep oracle fields dState varName val k2 hIndep.2
      simp [Denote.evalExpr, ih1, ih2]
  | .mappingChain _ [], hIndep => by simp [exprIndependentOfBinding] at hIndep
  | .mappingChain _ (_ :: _ :: _ :: _), hIndep => by simp [exprIndependentOfBinding] at hIndep
  | .memoryArrayLength _, hIndep | .memoryArrayElement _ _, hIndep
  | .arrayLength _, hIndep | .arrayElement _ _, hIndep
  | .arrayElementWord _ _ _ _, hIndep
  | .dynamicBytesEq _ _, hIndep
  | .arrayElementDynamicDataOffset _ _, hIndep
  | .arrayElementDynamicMemberLength _ _ _, hIndep
  | .arrayElementDynamicMemberDataOffset _ _ _, hIndep
  | .arrayElementDynamicMemberElement _ _ _ _, hIndep
  | .arrayElementDynamicWord _ _ _, hIndep
  | .paramDynamicHeadWord _ _, hIndep
  | .paramDynamicMemberLength _ _, hIndep
  | .paramDynamicMemberDataOffset _ _, hIndep
  | .paramDynamicMemberElement _ _ _, hIndep
  | .paramDynamicStaticComposite _ _, hIndep
  | .abiLiteral _, hIndep
  | .intrinsic _ _ _ _, hIndep
  | .forkIfAtLeast _ _ _, hIndep
  | .mulDiv512Down _ _ _, hIndep
  | .mulDiv512Up _ _ _, hIndep
  | .call _ _ _ _ _ _ _, hIndep
  | .staticcall _ _ _ _ _ _, hIndep
  | .delegatecall _ _ _ _ _ _, hIndep
  | .externalCall _ _, hIndep
  | .internalCall _ _, hIndep
  | .constructorArg _, hIndep
  | .adtConstruct _ _ _, hIndep
  | .adtTag _ _, hIndep
  | .adtField _ _ _ _ _, hIndep => by simp [exprIndependentOfBinding] at hIndep

/-- Canonical 3-statement lowering emitted by `Import.lean` for Solidity mapping slot derivation:
    `mstore(0, key); mstore(32, base); let slotVar := keccak256(0, 64)`. -/
def mappingSlotStmts (slotVar : String)
    (keyExpr baseExpr : Compiler.CompilationModel.Expr) : List Stmt :=
  [ Stmt.mstore (.literal 0) keyExpr,
    Stmt.mstore (.literal 32) baseExpr,
    Stmt.letVar slotVar (.keccak256 (.literal 0) (.literal 64)) ]

/-- General execution lemma for `mappingSlotStmts`: allows `baseExpr` to be evaluated in the
    post-`mstore 0` state (covering both memory-independent and custom expressions). -/
theorem mappingSlotStmts_exec_postMstore0
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {oracle : DenoteOracle} (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field) {slotVar : String}
    {keyExpr baseExpr : Compiler.CompilationModel.Expr}
    {keyWord baseWord : Word}
    (hDisj : localMap.disjointTarget slotVar)
    (hKey : Denote.evalExpr oracle fields dState keyExpr = some keyWord.val)
    (hBase : Denote.evalExpr oracle fields
      { dState with
          world := dState.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat keyWord.val) }
      baseExpr = some baseWord.val) :
    ∃ dState',
      Denote.execStmtList oracle fields dState (mappingSlotStmts slotVar keyExpr baseExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors sState dState' initialWorld ∧
      Denote.lookupValue dState'.bindings slotVar =
        (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val ∧
      dState'.bindings = Denote.bindValue dState.bindings slotVar
        (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val := by
  have hLit0 : Denote.evalExpr oracle fields dState (.literal 0) = some 0 := rfl
  rcases mstore_preserves_refines hRef hLit0 hKey with ⟨hExec0, hRef1⟩
  let dState1 : DenoteState :=
    { dState with world := dState.world.writePhysicalMemoryValue 0 (keyWord.val : Verity.Core.Uint256) }
  have hLit32 : Denote.evalExpr oracle fields dState1 (.literal 32) = some 32 := rfl
  rcases mstore_preserves_refines hRef1 hLit32 hBase with ⟨hExec32, hRef2⟩
  let dState2 : DenoteState :=
    { dState1 with world := dState1.world.writePhysicalMemoryValue 32 (baseWord.val : Verity.Core.Uint256) }
  have hKeccak : Denote.evalExpr oracle fields dState2 (.keccak256 (.literal 0) (.literal 64)) =
      some (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val := by
    have hKDef : Denote.evalExpr oracle fields dState2 (.keccak256 (.literal 0) (.literal 64)) =
        some (oracle.keccakMemorySlice dState2.world.memory 0 64) := rfl
    rw [hKDef]
    congr 1
    calc
      oracle.keccakMemorySlice dState2.world.memory 0 64
          = hashPair oracle keyWord.val baseWord.val :=
        keccakSlice_writePhysicalMemoryValue_0_then_32 hK dState.world keyWord.val baseWord.val
      _ = (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val :=
        (hM.val_ofNatModulo_eq_hashPair hK baseWord keyWord).symm
  let slotVal := (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val
  let dState3 : DenoteState :=
    { dState2 with bindings := Denote.bindValue dState2.bindings slotVar slotVal }
  have hExecLet : Denote.execStmt oracle fields dState2
      (.letVar slotVar (.keccak256 (.literal 0) (.literal 64))) = .continue dState3 := by
    unfold Denote.execStmt
    rw [hKeccak]
  refine ⟨dState3, ?_, bindTemp_preserves_refines hRef2 slotVal hDisj,
    lookupValue_bindValue_same' dState.bindings slotVar slotVal, rfl⟩
  unfold mappingSlotStmts
  rw [denote_execStmtList_cons, hExec0]
  dsimp only
  rw [denote_execStmtList_cons, hExec32]
  dsimp only
  rw [denote_execStmtList_cons, hExecLet]
  dsimp only
  rw [denote_execStmtList_nil]

/-- Standard execution lemma for `mappingSlotStmts`: evaluates both `keyExpr` and `baseExpr`
    in the pre-state `dState` whenever `exprIndependentOfMemory baseExpr = true`
    (automatic for literals, `localVar`, `rawStructMemberSlot`, arithmetic, etc.). -/
theorem mappingSlotStmts_exec
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {oracle : DenoteOracle} (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field) {slotVar : String}
    {keyExpr baseExpr : Compiler.CompilationModel.Expr}
    {keyWord baseWord : Word}
    (hDisj : localMap.disjointTarget slotVar)
    (hKey : Denote.evalExpr oracle fields dState keyExpr = some keyWord.val)
    (hBase : Denote.evalExpr oracle fields dState baseExpr = some baseWord.val)
    (hBaseIndep : exprIndependentOfMemory baseExpr = true) :
    ∃ dState',
      Denote.execStmtList oracle fields dState (mappingSlotStmts slotVar keyExpr baseExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors sState dState' initialWorld ∧
      Denote.lookupValue dState'.bindings slotVar =
        (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val ∧
      dState'.bindings = Denote.bindValue dState.bindings slotVar
        (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val := by
  apply mappingSlotStmts_exec_postMstore0 hRef hK hM fields hDisj hKey
  rw [evalExpr_writePhysicalMemoryValue_of_indep oracle fields dState 0 _ hBaseIndep]
  exact hBase

/-- Full compositional refinement for `SolExpr.mapIndex baseSol keySol keyTy valTy` with
    arbitrary left-to-right `basePre` and `keyPre` statement lists lowering `baseSol` and `keySol`
    into `baseExpr` (memory-independent) and `keyExpr`. -/
theorem mapIndex_mstore_keccak_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field)
    {localMap₂ : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState}
    {dState dState1 dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {baseSol keySol : SolExpr} (keyTy valTy : SolType)
    {basePre keyPre : List Stmt}
    {baseExpr keyExpr : Compiler.CompilationModel.Expr}
    {slotVar : String}
    {baseWord keyWord : Word}
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseSol).toOne = .ok baseWord sState1)
    (hBasePre : Denote.execStmtList oracle fields dState basePre = .continue dState1)
    (hKeySol : (evalExpr fuel c oracle assumed sState1 keySol).toOne = .ok keyWord sState2)
    (hKeyPre : Denote.execStmtList oracle fields dState1 keyPre = .continue dState2)
    (hRef2 : SolStateRefinesDenote localMap₂ errors sState2 dState2 initialWorld)
    (hBaseEval : Denote.evalExpr oracle fields dState2 baseExpr = some baseWord.val)
    (hBaseIndep : exprIndependentOfMemory baseExpr = true)
    (hKeyEval : Denote.evalExpr oracle fields dState2 keyExpr = some keyWord.val)
    (hDisj : localMap₂.disjointTarget slotVar) :
    evalExpr fuel c oracle assumed sState (.mapIndex baseSol keySol keyTy valTy) =
      .ok [Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)] sState2 ∧
    ∃ dState',
      Denote.execStmtList oracle fields dState
        (basePre ++ keyPre ++ mappingSlotStmts slotVar keyExpr baseExpr) = .continue dState' ∧
      SolStateRefinesDenote localMap₂ errors sState2 dState' initialWorld ∧
      Denote.evalExpr oracle fields dState' (.localVar slotVar) =
        some (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val := by
  refine ⟨by rw [evalExpr_mapIndex, hBaseSol]; dsimp only; rw [hKeySol], ?_⟩
  rcases mappingSlotStmts_exec hRef2 hK hM fields hDisj hKeyEval hBaseEval hBaseIndep with
    ⟨dState', hExecSlot, hRef', hLookup', _⟩
  refine ⟨dState', ?_, hRef', ?_⟩
  · rw [List.append_assoc,
      denote_execStmtList_append_continue _ hBasePre,
      denote_execStmtList_append_continue _ hKeyPre]
    exact hExecSlot
  · change some (Denote.lookupValue dState'.bindings slotVar) = _
    rw [hLookup']

/-- Stateful-index variant of `mapIndex` matching `Import.lean`'s `outerCapture` lowering
    (`basePre ++ [letVar baseTmp baseExpr] ++ keyPre ++ mappingSlotStmts slotVar keyExpr (.localVar baseTmp)`),
    where `keySol` may mutate storage or locals while `baseWord` is captured in `baseTmp` beforehand. -/
theorem mapIndex_captured_mstore_keccak_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field)
    {localMap₂ : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState}
    {dState dState1 dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {baseSol keySol : SolExpr} (keyTy valTy : SolType)
    {basePre keyPre : List Stmt}
    {baseExpr keyExpr : Compiler.CompilationModel.Expr}
    {baseTmp slotVar : String}
    {baseWord keyWord : Word}
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseSol).toOne = .ok baseWord sState1)
    (hBasePre : Denote.execStmtList oracle fields dState basePre = .continue dState1)
    (hBaseEval1 : Denote.evalExpr oracle fields dState1 baseExpr = some baseWord.val)
    (hKeySol : (evalExpr fuel c oracle assumed sState1 keySol).toOne = .ok keyWord sState2)
    (hKeyPre : Denote.execStmtList oracle fields
      ({ dState1 with bindings := Denote.bindValue dState1.bindings baseTmp baseWord.val })
      keyPre = .continue dState2)
    (hBasePreserved : Denote.lookupValue dState2.bindings baseTmp = baseWord.val)
    (hRef2 : SolStateRefinesDenote localMap₂ errors sState2 dState2 initialWorld)
    (hKeyEval : Denote.evalExpr oracle fields dState2 keyExpr = some keyWord.val)
    (hDisj : localMap₂.disjointTarget slotVar) :
    evalExpr fuel c oracle assumed sState (.mapIndex baseSol keySol keyTy valTy) =
      .ok [Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)] sState2 ∧
    ∃ dState',
      Denote.execStmtList oracle fields dState
        (basePre ++ [Stmt.letVar baseTmp baseExpr] ++ keyPre ++
          mappingSlotStmts slotVar keyExpr (.localVar baseTmp)) = .continue dState' ∧
      SolStateRefinesDenote localMap₂ errors sState2 dState' initialWorld ∧
      Denote.evalExpr oracle fields dState' (.localVar slotVar) =
        some (Word.ofNatModulo (oracle.mappingSlot baseWord.val keyWord.val)).val := by
  refine ⟨by rw [evalExpr_mapIndex, hBaseSol]; dsimp only; rw [hKeySol], ?_⟩
  have hLetCap : Denote.execStmtList oracle fields dState1 [Stmt.letVar baseTmp baseExpr] =
      .continue { dState1 with bindings := Denote.bindValue dState1.bindings baseTmp baseWord.val } := by
    rw [denote_execStmtList_cons]
    unfold Denote.execStmt
    rw [hBaseEval1]
    rfl
  have hBaseEval2 : Denote.evalExpr oracle fields dState2 (.localVar baseTmp) = some baseWord.val := by
    change some (Denote.lookupValue dState2.bindings baseTmp) = some baseWord.val
    rw [hBasePreserved]
  rcases mappingSlotStmts_exec hRef2 hK hM fields hDisj hKeyEval hBaseEval2 rfl with
    ⟨dState', hExecSlot, hRef', hLookup', _⟩
  refine ⟨dState', ?_, hRef', ?_⟩
  · rw [List.append_assoc, List.append_assoc,
      denote_execStmtList_append_continue _ hBasePre,
      denote_execStmtList_append_continue _ hLetCap,
      denote_execStmtList_append_continue _ hKeyPre]
    exact hExecSlot
  · change some (Denote.lookupValue dState'.bindings slotVar) = _
    rw [hLookup']

/-- Two-level nested mapping (`m[k1][k2]`) refinement composing two `mappingSlotStmts` steps:
    `basePre ++ k1Pre ++ mappingSlotStmts innerSlotVar k1Expr baseExpr ++ k2Pre ++ mappingSlotStmts outerSlotVar k2Expr (.localVar innerSlotVar)`. -/
theorem nestedMapIndex_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field)
    {localMap₁ localMap₂ : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 sState3 : SolState}
    {dState dState1 dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {baseSol k1Sol k2Sol : SolExpr} (k1Ty midTy k2Ty valTy : SolType)
    {basePre k1Pre k2Pre : List Stmt}
    {baseExpr k1Expr k2Expr : Compiler.CompilationModel.Expr}
    {innerSlotVar outerSlotVar : String}
    {baseWord k1Word k2Word : Word}
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseSol).toOne = .ok baseWord sState1)
    (hBasePre : Denote.execStmtList oracle fields dState basePre = .continue dState1)
    (hK1Sol : (evalExpr fuel c oracle assumed sState1 k1Sol).toOne = .ok k1Word sState2)
    (hK1Pre : Denote.execStmtList oracle fields dState1 k1Pre = .continue dState2)
    (hRef2 : SolStateRefinesDenote localMap₁ errors sState2 dState2 initialWorld)
    (hBaseEval : Denote.evalExpr oracle fields dState2 baseExpr = some baseWord.val)
    (hBaseIndep : exprIndependentOfMemory baseExpr = true)
    (hK1Eval : Denote.evalExpr oracle fields dState2 k1Expr = some k1Word.val)
    (hDisjInner : localMap₁.disjointTarget innerSlotVar)
    (hK2Sol : (evalExpr fuel c oracle assumed sState2 k2Sol).toOne = .ok k2Word sState3)
    (hStepK2 : ∀ dMid : DenoteState,
      SolStateRefinesDenote localMap₁ errors sState2 dMid initialWorld →
      Denote.lookupValue dMid.bindings innerSlotVar =
        (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)).val →
      ∃ dAfterK2,
        Denote.execStmtList oracle fields dMid k2Pre = .continue dAfterK2 ∧
        SolStateRefinesDenote localMap₂ errors sState3 dAfterK2 initialWorld ∧
        Denote.lookupValue dAfterK2.bindings innerSlotVar =
          (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)).val ∧
        Denote.evalExpr oracle fields dAfterK2 k2Expr = some k2Word.val)
    (hDisjOuter : localMap₂.disjointTarget outerSlotVar) :
    let innerWord := Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)
    let outerWord := Word.ofNatModulo (oracle.mappingSlot innerWord.val k2Word.val)
    evalExpr fuel c oracle assumed sState
      (.mapIndex (.mapIndex baseSol k1Sol k1Ty midTy) k2Sol k2Ty valTy) =
      .ok [outerWord] sState3 ∧
    ∃ dState',
      Denote.execStmtList oracle fields dState
        (basePre ++ k1Pre ++ mappingSlotStmts innerSlotVar k1Expr baseExpr ++
          k2Pre ++ mappingSlotStmts outerSlotVar k2Expr (.localVar innerSlotVar)) =
        .continue dState' ∧
      SolStateRefinesDenote localMap₂ errors sState3 dState' initialWorld ∧
      Denote.evalExpr oracle fields dState' (.localVar outerSlotVar) = some outerWord.val := by
  dsimp only
  have hInnerSol :
      (evalExpr fuel c oracle assumed sState (.mapIndex baseSol k1Sol k1Ty midTy)).toOne =
        .ok (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)) sState2 := by
    rw [evalExpr_mapIndex, hBaseSol]
    dsimp only
    rw [hK1Sol]
    rfl
  refine ⟨by rw [evalExpr_mapIndex, hInnerSol]; dsimp only; rw [hK2Sol], ?_⟩
  rcases mappingSlotStmts_exec hRef2 hK hM fields hDisjInner hK1Eval hBaseEval hBaseIndep with
    ⟨dMid, hExecInner, hRefMid, hLookupInner, _⟩
  rcases hStepK2 dMid hRefMid hLookupInner with
    ⟨dAfterK2, hExecK2, hRef3, hInnerPres, hK2Eval⟩
  have hInnerEval : Denote.evalExpr oracle fields dAfterK2 (.localVar innerSlotVar) =
      some (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)).val := by
    change some (Denote.lookupValue dAfterK2.bindings innerSlotVar) = _
    rw [hInnerPres]
  rcases mappingSlotStmts_exec hRef3 hK hM fields hDisjOuter hK2Eval hInnerEval rfl with
    ⟨dFinal, hExecOuter, hRefFinal, hLookupOuter, _⟩
  refine ⟨dFinal, ?_, hRefFinal, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.append_assoc,
      denote_execStmtList_append_continue _ hBasePre,
      denote_execStmtList_append_continue _ hK1Pre,
      denote_execStmtList_append_continue _ hExecInner,
      denote_execStmtList_append_continue _ hExecK2]
    exact hExecOuter
  · change some (Denote.lookupValue dFinal.bindings outerSlotVar) = _
    rw [hLookupOuter]

/-- Pure 2-level nested mapping (`m[k1][k2]`) specialization when `baseExpr`, `k1Expr`, `k2Expr`
    require no pre-statements and `k2Expr` does not reference `innerSlotVar`. -/
theorem nestedMapIndex_pure_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (fields : List Field)
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {baseSol k1Sol k2Sol : SolExpr} (k1Ty midTy k2Ty valTy : SolType)
    {baseExpr k1Expr k2Expr : Compiler.CompilationModel.Expr}
    {innerSlotVar outerSlotVar : String}
    {baseWord k1Word k2Word : Word}
    (hBaseSol : (evalExpr fuel c oracle assumed sState baseSol).toOne = .ok baseWord sState)
    (hK1Sol : (evalExpr fuel c oracle assumed sState k1Sol).toOne = .ok k1Word sState)
    (hK2Sol : (evalExpr fuel c oracle assumed sState k2Sol).toOne = .ok k2Word sState)
    (hBaseEval : Denote.evalExpr oracle fields dState baseExpr = some baseWord.val)
    (hBaseIndep : exprIndependentOfMemory baseExpr = true)
    (hK1Eval : Denote.evalExpr oracle fields dState k1Expr = some k1Word.val)
    (hK2Eval : Denote.evalExpr oracle fields dState k2Expr = some k2Word.val)
    (hK2MemIndep : exprIndependentOfMemory k2Expr = true)
    (hK2BindIndep : exprIndependentOfBinding innerSlotVar k2Expr = true)
    (hDisjInner : localMap.disjointTarget innerSlotVar)
    (hDisjOuter : localMap.disjointTarget outerSlotVar) :
    let innerWord := Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)
    let outerWord := Word.ofNatModulo (oracle.mappingSlot innerWord.val k2Word.val)
    evalExpr fuel c oracle assumed sState
      (.mapIndex (.mapIndex baseSol k1Sol k1Ty midTy) k2Sol k2Ty valTy) =
      .ok [outerWord] sState ∧
    ∃ dState',
      Denote.execStmtList oracle fields dState
        (mappingSlotStmts innerSlotVar k1Expr baseExpr ++
          mappingSlotStmts outerSlotVar k2Expr (.localVar innerSlotVar)) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors sState dState' initialWorld ∧
      Denote.evalExpr oracle fields dState' (.localVar outerSlotVar) = some outerWord.val := by
  dsimp only
  have hLit0 : Denote.evalExpr oracle fields dState (.literal 0) = some 0 := rfl
  let dSt1 : DenoteState :=
    { dState with world := dState.world.writePhysicalMemoryValue 0 (k1Word.val : Verity.Core.Uint256) }
  let dSt2 : DenoteState :=
    { dSt1 with world := dSt1.world.writePhysicalMemoryValue 32 (baseWord.val : Verity.Core.Uint256) }
  let innerVal := (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)).val
  let dMid : DenoteState :=
    { dSt2 with bindings := Denote.bindValue dState.bindings innerSlotVar innerVal }
  have hExecInner :
      Denote.execStmtList oracle fields dState (mappingSlotStmts innerSlotVar k1Expr baseExpr) =
        .continue dMid ∧
      SolStateRefinesDenote localMap errors sState dMid initialWorld ∧
      Denote.lookupValue dMid.bindings innerSlotVar = innerVal := by
    rcases mstore_preserves_refines hRef hLit0 hK1Eval with ⟨hE0, hR1⟩
    have hBase1 : Denote.evalExpr oracle fields dSt1 baseExpr = some baseWord.val := by
      rw [evalExpr_writePhysicalMemoryValue_of_indep oracle fields dState 0 _ hBaseIndep]
      exact hBaseEval
    have hLit32 : Denote.evalExpr oracle fields dSt1 (.literal 32) = some 32 := rfl
    rcases mstore_preserves_refines hR1 hLit32 hBase1 with ⟨hE32, hR2⟩
    have hKeccak : Denote.evalExpr oracle fields dSt2 (.keccak256 (.literal 0) (.literal 64)) =
        some innerVal := by
      have hKDef : Denote.evalExpr oracle fields dSt2 (.keccak256 (.literal 0) (.literal 64)) =
          some (oracle.keccakMemorySlice dSt2.world.memory 0 64) := rfl
      rw [hKDef]
      congr 1
      calc
        oracle.keccakMemorySlice dSt2.world.memory 0 64
            = hashPair oracle k1Word.val baseWord.val :=
          keccakSlice_writePhysicalMemoryValue_0_then_32 hK dState.world k1Word.val baseWord.val
        _ = innerVal := (hM.val_ofNatModulo_eq_hashPair hK baseWord k1Word).symm
    have hELet : Denote.execStmt oracle fields dSt2
        (.letVar innerSlotVar (.keccak256 (.literal 0) (.literal 64))) = .continue dMid := by
      unfold Denote.execStmt
      rw [hKeccak]
    refine ⟨?_, bindTemp_preserves_refines hR2 innerVal hDisjInner,
      lookupValue_bindValue_same' dState.bindings innerSlotVar innerVal⟩
    unfold mappingSlotStmts
    rw [denote_execStmtList_cons, hE0]
    dsimp only
    rw [denote_execStmtList_cons, hE32]
    dsimp only
    rw [denote_execStmtList_cons, hELet]
    dsimp only
    rw [denote_execStmtList_nil]
  rcases hExecInner with ⟨hExecIn, hRefMid, hLookupInner⟩
  have hK2Mid : Denote.evalExpr oracle fields dMid k2Expr = some k2Word.val := by
    have h1 : Denote.evalExpr oracle fields dMid k2Expr =
        Denote.evalExpr oracle fields ({ dState with bindings := dMid.bindings }) k2Expr :=
      evalExpr_eq_of_same_nonMemory oracle fields dMid { dState with bindings := dMid.bindings }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        k2Expr hK2MemIndep
    rw [h1]
    dsimp only [dMid]
    rw [evalExpr_bindValue_of_indep oracle fields dState innerSlotVar innerVal k2Expr hK2BindIndep]
    exact hK2Eval
  have hInnerMid : Denote.evalExpr oracle fields dMid (.localVar innerSlotVar) = some innerVal := by
    change some (Denote.lookupValue dMid.bindings innerSlotVar) = _
    rw [hLookupInner]
  rcases mappingSlotStmts_exec hRefMid hK hM fields hDisjOuter hK2Mid hInnerMid rfl with
    ⟨dFinal, hExecOuter, hRefFinal, hLookupOuter, _⟩
  have hInnerSol :
      (evalExpr fuel c oracle assumed sState (.mapIndex baseSol k1Sol k1Ty midTy)).toOne =
        .ok (Word.ofNatModulo (oracle.mappingSlot baseWord.val k1Word.val)) sState := by
    rw [evalExpr_mapIndex, hBaseSol]
    dsimp only
    rw [hK1Sol]
    rfl
  refine ⟨by rw [evalExpr_mapIndex, hInnerSol]; dsimp only; rw [hK2Sol],
    dFinal, ?_, hRefFinal, ?_⟩
  · rw [denote_execStmtList_append_continue _ hExecIn]
    exact hExecOuter
  · change some (Denote.lookupValue dFinal.bindings outerSlotVar) = _
    rw [hLookupOuter]

/-! ## 3. Packed & Unpacked Storage Reads (`SolExpr.storageRead` ↔ `_verity_raw_storage`) -/

/-- Exact Uint256 bitwise characterization of `packedReadWord raw (some pb)` for any
    `pb.offset < 2^256`. -/
theorem packedReadWord_val_eq_uint256
    (raw : Word) (pb : PackedBits) (hOff : pb.offset < 2 ^ 256) :
    (packedReadWord raw (some pb)).val =
      (Verity.Core.Uint256.and
        (Verity.Core.Uint256.shr pb.offset raw.val)
        (Denote.packedMaskNat pb)).val := by
  unfold packedReadWord
  rw [Word.word_bitAnd_val_eq]
  have hOffMod : (Word.ofNatModulo pb.offset).toUint256 = (pb.offset : Verity.Core.Uint256) := by
    apply Verity.Core.Uint256.ext
    simp [Word.val_ofNatModulo, Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, wordModulus, Nat.mod_eq_of_lt hOff]
  have hMaskLt : Denote.packedMaskNat pb < 2 ^ 256 := packedMaskNat_lt_modulus pb
  have hMaskMod : (Word.ofNatModulo (Denote.packedMaskNat pb)).toUint256 =
      (Denote.packedMaskNat pb : Verity.Core.Uint256) := by
    apply Verity.Core.Uint256.ext
    simp [Word.val_ofNatModulo, Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, wordModulus, Nat.mod_eq_of_lt hMaskLt]
  have hRawMod : raw.toUint256 = (raw.val : Verity.Core.Uint256) :=
    (SolcoreBridge.Word.toUint256_ofNat_val raw).symm
  have hShrEq :
      (raw.shiftRight (Word.ofNatModulo pb.offset)).toUint256 =
        Verity.Core.Uint256.shr pb.offset raw.val := by
    apply Verity.Core.Uint256.ext
    rw [Word.val_toUint256, Word.word_shiftRight_val_eq, hOffMod, hRawMod]
  rw [hShrEq, hMaskMod]

/-- Exact arithmetic `(raw / 2^offset) % 2^width` characterization of `packedReadWord raw (some pb)`. -/
theorem packedReadWord_val_eq_div_mod
    (raw : Word) (pb : PackedBits) (hValid : Denote.packedBitsValid pb = true) :
    (packedReadWord raw (some pb)).val = (raw.val / 2 ^ pb.offset) % 2 ^ pb.width := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, hOffLt256, _⟩
  have hOffLtMod : pb.offset < 2 ^ 256 := Nat.lt_trans hOffLt256 (by decide)
  have hRawLt : raw.val < 2 ^ 256 := raw.isLt
  rw [packedReadWord_val_eq_uint256 raw pb hOffLtMod]
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  have hMaskLt : 2 ^ pb.width - 1 < 2 ^ 256 := by
    rw [← hMaskEq]; exact packedMaskNat_lt_modulus pb
  have hDivLt : raw.val / 2 ^ pb.offset < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hRawLt
  have hShrVal : (Verity.Core.Uint256.shr pb.offset raw.val).val = raw.val / 2 ^ pb.offset := by
    unfold Verity.Core.Uint256.shr
    simp only [Verity.Core.Uint256.coe_ofNat,
      Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
    rw [Nat.mod_eq_of_lt hRawLt, Nat.mod_eq_of_lt hOffLtMod,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hDivLt]
  have hResLt : (raw.val / 2 ^ pb.offset) % 2 ^ pb.width < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos pb.width))
      (Nat.pow_le_pow_right (by decide) hWidthLe)
  unfold Verity.Core.Uint256.and
  rw [hShrVal, hMaskEq]
  simp only [Verity.Core.Uint256.coe_ofNat,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, Nat.mod_eq_of_lt hMaskLt]
  have hLand : Nat.land (raw.val / 2 ^ pb.offset) (2 ^ pb.width - 1) =
      (raw.val / 2 ^ pb.offset) % 2 ^ pb.width :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  rw [hLand, Nat.mod_eq_of_lt hResLt]

/-- Combined algebraic characterization of `packedReadWord raw (some pb)` connecting it both to
    `(raw.val / 2 ^ pb.offset) % 2 ^ pb.width` and to
    `Verity.Core.Uint256.and (Verity.Core.Uint256.shr pb.offset raw.val) (Denote.packedMaskNat pb)`. -/
theorem packedReadWord_val_eq
    (raw : Word) (pb : PackedBits) (hValid : Denote.packedBitsValid pb = true) :
    (packedReadWord raw (some pb)).val = (raw.val / 2 ^ pb.offset) % 2 ^ pb.width ∧
    (packedReadWord raw (some pb)).val =
      (Verity.Core.Uint256.and
        (Verity.Core.Uint256.shr pb.offset raw.val)
        (Denote.packedMaskNat pb)).val := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, _, hOffLt256, _⟩
  exact ⟨packedReadWord_val_eq_div_mod raw pb hValid,
    packedReadWord_val_eq_uint256 raw pb (Nat.lt_trans hOffLt256 (by decide))⟩

theorem packedReadWord_lt_two_pow
    (raw : Word) (pb : PackedBits) (hValid : Denote.packedBitsValid pb = true) :
    (packedReadWord raw (some pb)).val < 2 ^ pb.width := by
  rw [packedReadWord_val_eq_div_mod raw pb hValid]
  exact Nat.mod_lt _ (Nat.two_pow_pos pb.width)

/-- Canonical Verity cleanup expression for scalar `SolType` words (`Import.lean` lines 570–574). -/
def verityCleanExpr : SolType → Compiler.CompilationModel.Expr → Compiler.CompilationModel.Expr
  | .uintN bits, e =>
      if 256 ≤ bits then e else .bitAnd e (.literal (2 ^ bits - 1))
  | .intN bits, e =>
      if 0 < bits ∧ bits < 256 then .signextend (.literal (bits / 8 - 1)) e else e
  | .address, e =>
      .bitAnd e (.literal (2 ^ 160 - 1))
  | .bool, e =>
      .logicalNot (.logicalNot e)
  | .bytesN n, e =>
      .bitAnd e (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))
  | .enumTy _, e => e
  | .udvt _ u, e => verityCleanExpr u e
  | .storagePtr _, e => e
  | .opaqueDynamic _, e => e

theorem verityCleanExpr_eval_eq
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (ty : SolType) {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (verityCleanExpr ty e) = some (ty.clean w).val := by
  induction ty with
  | uintN bits =>
      unfold verityCleanExpr SolType.clean
      by_cases hGe : 256 ≤ bits
      · rw [if_pos hGe, if_pos hGe]; exact hEval
      · rw [if_neg hGe, if_neg hGe]
        have hBitsLt : bits < 256 := by omega
        have hMaskLt : 2 ^ bits - 1 < 2 ^ 256 := by
          have := Nat.pow_lt_pow_right (by decide : 1 < 2) hBitsLt; omega
        have hDef : Denote.evalExpr oracle fields dState (.bitAnd e (.literal (2 ^ bits - 1))) =
            some (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat w.val)
              (Verity.Core.Uint256.ofNat (Denote.wordNormalize (2 ^ bits - 1)))).val := by
          conv => lhs; unfold Denote.evalExpr
          rw [hEval]
          rfl
        rw [hDef, SolcoreBridge.Word.toUint256_ofNat_val, Word.word_bitAnd_val_eq]
        congr 1
        have hM : (Word.ofNatModulo (2 ^ bits - 1)).toUint256 =
            Verity.Core.Uint256.ofNat (Denote.wordNormalize (2 ^ bits - 1)) := by
          apply Verity.Core.Uint256.ext
          simp [Word.val_ofNatModulo, Denote.wordNormalize, Verity.Core.Uint256.val_ofNat,
            Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, wordModulus,
            Nat.mod_eq_of_lt hMaskLt]
        rw [hM]
  | intN bits =>
      unfold verityCleanExpr SolType.clean
      by_cases hSub : 0 < bits ∧ bits < 256
      · rw [if_pos hSub, if_pos hSub]
        have hIdxLt : bits / 8 - 1 < 2 ^ 256 := by omega
        have hDef : Denote.evalExpr oracle fields dState (.signextend (.literal (bits / 8 - 1)) e) =
            some (Verity.Core.Uint256.signextend
              (Verity.Core.Uint256.ofNat (Denote.wordNormalize (bits / 8 - 1)))
              (Verity.Core.Uint256.ofNat w.val)).val := by
          conv => lhs; unfold Denote.evalExpr
          rw [hEval]
          rfl
        rw [hDef, Word.word_signExtend_val_eq]
        congr 1
        have hIdx : (Word.ofNatModulo (bits / 8 - 1)).toUint256 =
            Verity.Core.Uint256.ofNat (Denote.wordNormalize (bits / 8 - 1)) := by
          apply Verity.Core.Uint256.ext
          simp [Word.val_ofNatModulo, Denote.wordNormalize, Verity.Core.Uint256.val_ofNat,
            Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, wordModulus,
            Nat.mod_eq_of_lt hIdxLt]
        rw [hIdx, SolcoreBridge.Word.toUint256_ofNat_val]
      · rw [if_neg hSub, if_neg hSub]; exact hEval
  | address =>
      unfold verityCleanExpr SolType.clean
      have hMaskLt : 2 ^ 160 - 1 < 2 ^ 256 := by decide
      have hDef : Denote.evalExpr oracle fields dState (.bitAnd e (.literal (2 ^ 160 - 1))) =
          some (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat w.val)
            (Verity.Core.Uint256.ofNat (Denote.wordNormalize (2 ^ 160 - 1)))).val := by
        conv => lhs; unfold Denote.evalExpr
        rw [hEval]
        rfl
      rw [hDef, SolcoreBridge.Word.toUint256_ofNat_val, Word.word_bitAnd_val_eq]
      congr 1
  | bool =>
      unfold verityCleanExpr SolType.clean
      have hDef : Denote.evalExpr oracle fields dState (.logicalNot (.logicalNot e)) =
          some (Denote.boolWord (decide (Denote.boolWord (decide (w.val = 0)) = 0))) := by
        conv => lhs; unfold Denote.evalExpr
        have hIn : Denote.evalExpr oracle fields dState (.logicalNot e) =
            some (Denote.boolWord (decide (w.val = 0))) := by
          conv => lhs; unfold Denote.evalExpr
          rw [hEval]
          rfl
        rw [hIn]
        rfl
      rw [hDef]
      congr 1
      by_cases hz : w.val = 0
      · simp [hz, Denote.boolWord]
      · simp [hz, Denote.boolWord]; decide
  | bytesN n =>
      unfold verityCleanExpr SolType.clean
      let mask := (2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))
      have hDef : Denote.evalExpr oracle fields dState (.bitAnd e (.literal mask)) =
          some (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat w.val)
            (Verity.Core.Uint256.ofNat (Denote.wordNormalize mask))).val := by
        conv => lhs; unfold Denote.evalExpr
        rw [hEval]
        rfl
      rw [hDef, SolcoreBridge.Word.toUint256_ofNat_val, Word.word_bitAnd_val_eq]
      congr 1
      have hM : (Word.ofNatModulo mask).toUint256 =
          Verity.Core.Uint256.ofNat (Denote.wordNormalize mask) := by
        apply Verity.Core.Uint256.ext
        simp [Word.val_ofNatModulo, Denote.wordNormalize, Verity.Core.Uint256.val_ofNat,
          Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, wordModulus]
      rw [hM]
  | enumTy _ => exact hEval
  | udvt _ _ ih => exact ih
  | storagePtr _ => exact hEval
  | opaqueDynamic _ => exact hEval

/-- Unpacked 256-bit storage read (`SolExpr.storageRead slotExpr none ty` where
    `ty.clean (sload slotWord) = sload slotWord`, e.g., `uint256`, `int256`, `bytes32`, `enumTy`,
    `storagePtr`, or any `inRange` slot word) refines `Expr.storageArrayElement rawFieldName vSlotExpr`. -/
theorem storageRead_unpacked_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} (ty : SolType)
    (hRaw : HasRawStorageField fields rawFieldName)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val)
    (hClean : ty.clean (sState1.exec.sload slotWord) = sState1.exec.sload slotWord := by simp) :
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr none ty) =
      .ok [sState1.exec.sload slotWord] sState1 ∧
    Denote.evalExpr oracle fields dState1 (.storageArrayElement rawFieldName vSlotExpr) =
      some (sState1.exec.sload slotWord).val := by
  refine ⟨?_, rawStorageRead_refines hRef hRaw hSlotVer⟩
  rw [evalExpr_storageRead, hSlotSol]
  dsimp only
  rw [packedReadWord_none, hClean]

/-- Unpacked storage read for arbitrary `ty : SolType` paired with `verityCleanExpr ty`. -/
theorem storageRead_unpacked_clean_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} (ty : SolType)
    (hRaw : HasRawStorageField fields rawFieldName)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let res := ty.clean (sState1.exec.sload slotWord)
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr none ty) = .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (verityCleanExpr ty (.storageArrayElement rawFieldName vSlotExpr)) = some res.val := by
  dsimp only
  refine ⟨by rw [evalExpr_storageRead, hSlotSol]; dsimp only; rw [packedReadWord_none], ?_⟩
  exact verityCleanExpr_eval_eq oracle fields dState1 ty
    (rawStorageRead_refines hRef hRaw hSlotVer)

private theorem eval_packed_extract_expr
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    {oracle : DenoteOracle} {fields : List Field} {rawFieldName : String}
    {vSlotExpr : Compiler.CompilationModel.Expr} {slotWord : Word}
    {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hWidthLt256 : pb.width < 256)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
        (.literal (2 ^ pb.width - 1))) =
      some (packedReadWord (sState1.exec.sload slotWord) (some pb)).val := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, hOffLt256, _⟩
  have hRawEval := rawStorageRead_refines hRef hRaw hSlotVer
  have hOffLtMod : pb.offset < 2 ^ 256 := Nat.lt_trans hOffLt256 (by decide)
  have hMaskLtMod : 2 ^ pb.width - 1 < 2 ^ 256 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hWidthLt256; omega
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  have hShrEval :
      Denote.evalExpr oracle fields dState1
        (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr)) =
      some (Verity.Core.Uint256.shr (Denote.wordNormalize pb.offset)
        (sState1.exec.sload slotWord).val).val := by
    conv => lhs; unfold Denote.evalExpr
    have hLitOff : Denote.evalExpr oracle fields dState1 (.literal pb.offset) =
        some (Denote.wordNormalize pb.offset) := rfl
    rw [hLitOff, hRawEval]
    rfl
  have hAndEval :
      Denote.evalExpr oracle fields dState1
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ pb.width - 1))) =
      some (Verity.Core.Uint256.and
        (Verity.Core.Uint256.shr (Denote.wordNormalize pb.offset)
          (sState1.exec.sload slotWord).val)
        (Denote.wordNormalize (2 ^ pb.width - 1))).val := by
    conv => lhs; unfold Denote.evalExpr
    have hLitMask : Denote.evalExpr oracle fields dState1 (.literal (2 ^ pb.width - 1)) =
        some (Denote.wordNormalize (2 ^ pb.width - 1)) := rfl
    rw [hShrEval, hLitMask]
    dsimp only [Bind.bind, Option.bind]
    rw [uint256_ofNat_val]
    rfl
  rw [hAndEval, wordNormalize_eq_of_lt hOffLtMod, wordNormalize_eq_of_lt hMaskLtMod, ← hMaskEq,
    ← packedReadWord_val_eq_uint256 (sState1.exec.sload slotWord) pb hOffLtMod]

private theorem eval_packed_extract_offset_zero_expr
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    {oracle : DenoteOracle} {fields : List Field} {rawFieldName : String}
    {vSlotExpr : Compiler.CompilationModel.Expr} {slotWord : Word}
    {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hWidthLt256 : pb.width < 256)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.storageArrayElement rawFieldName vSlotExpr)
        (.literal (2 ^ pb.width - 1))) =
      some (packedReadWord (sState1.exec.sload slotWord) (some pb)).val := by
  have hRawEval := rawStorageRead_refines hRef hRaw hSlotVer
  have hRawLt : (sState1.exec.sload slotWord).val < 2 ^ 256 := (sState1.exec.sload slotWord).isLt
  have hMaskLtMod : 2 ^ pb.width - 1 < 2 ^ 256 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hWidthLt256; omega
  have hResLt : (sState1.exec.sload slotWord).val % 2 ^ pb.width < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos pb.width))
      (Nat.pow_lt_pow_right (by decide) hWidthLt256)
  rw [packedReadWord_val_eq_div_mod _ pb hValid, hOffZero, Nat.pow_zero, Nat.div_one]
  have hDef :
      Denote.evalExpr oracle fields dState1
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ pb.width - 1))) =
      some (Verity.Core.Uint256.and (sState1.exec.sload slotWord).val
        (Denote.wordNormalize (2 ^ pb.width - 1))).val := by
    conv => lhs; unfold Denote.evalExpr
    have hLitMask : Denote.evalExpr oracle fields dState1 (.literal (2 ^ pb.width - 1)) =
        some (Denote.wordNormalize (2 ^ pb.width - 1)) := rfl
    rw [hRawEval, hLitMask]
    rfl
  rw [hDef, wordNormalize_eq_of_lt hMaskLtMod]
  congr 1
  unfold Verity.Core.Uint256.and
  simp only [Verity.Core.Uint256.coe_ofNat,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
    Nat.mod_eq_of_lt hRawLt, Nat.mod_eq_of_lt hMaskLtMod]
  have hLand : Nat.land (sState1.exec.sload slotWord).val (2 ^ pb.width - 1) =
      (sState1.exec.sload slotWord).val % 2 ^ pb.width :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  rw [hLand, Nat.mod_eq_of_lt hResLt]

/-- Packed unsigned integer read (`SolExpr.storageRead slotExpr (some pb) (.uintN bits)`
    with `pb.width = bits` and `0 < bits < 256`) refines
    `Expr.bitAnd (Expr.shr (.literal pb.offset) (Expr.storageArrayElement rawFieldName vSlotExpr)) (.literal (2 ^ bits - 1))`. -/
theorem storageRead_packed_uint_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits} {bits : Nat}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hWidth : pb.width = bits)
    (hBitsLt : bits < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let extracted := packedReadWord (sState1.exec.sload slotWord) (some pb)
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) (.uintN bits)) =
      .ok [extracted] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
        (.literal (2 ^ bits - 1))) =
      some extracted.val := by
  dsimp only
  rcases (packedBitsValid_iff pb).mp hValid with ⟨hPos, _, _, _⟩
  have hInRange : (SolType.uintN bits).inRange
      (packedReadWord (sState1.exec.sload slotWord) (some pb)) = true := by
    unfold SolType.inRange
    rw [decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    rw [← hWidth]
    exact packedReadWord_lt_two_pow _ pb hValid
  refine ⟨?_, ?_⟩
  · rw [evalExpr_storageRead, hSlotSol]
    dsimp only
    rw [SolType.clean_eq_self_of_inRange hInRange]
  · rw [← hWidth]
    exact eval_packed_extract_expr hRef hRaw hValid (hWidth ▸ hBitsLt) hSlotVer

/-- Simplified `pb.offset = 0` packed `uintN` read (`Import.lean` omits `shr 0`):
    refines `Expr.bitAnd (Expr.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ bits - 1))`. -/
theorem storageRead_packed_uint_offset_zero_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits} {bits : Nat}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hWidth : pb.width = bits)
    (hBitsLt : bits < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let extracted := packedReadWord (sState1.exec.sload slotWord) (some pb)
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) (.uintN bits)) =
      .ok [extracted] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ bits - 1))) =
      some extracted.val := by
  dsimp only
  refine ⟨(storageRead_packed_uint_refines hRaw hValid hWidth hBitsLt hSlotSol hRef hSlotVer).1, ?_⟩
  rw [← hWidth]
  exact eval_packed_extract_offset_zero_expr hRef hRaw hValid hOffZero (hWidth ▸ hBitsLt) hSlotVer

/-- Packed `address` read (`pb.width = 160`) refines
    `Expr.bitAnd (Expr.shr (.literal pb.offset) (Expr.storageArrayElement rawFieldName vSlotExpr)) (.literal (2 ^ 160 - 1))`. -/
theorem storageRead_packed_address_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hWidth : pb.width = 160)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let extracted := packedReadWord (sState1.exec.sload slotWord) (some pb)
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) .address) =
      .ok [extracted] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
        (.literal (2 ^ 160 - 1))) =
      some extracted.val := by
  dsimp only
  have hInRange : SolType.address.inRange
      (packedReadWord (sState1.exec.sload slotWord) (some pb)) = true := by
    unfold SolType.inRange
    rw [decide_eq_true_eq, ← hWidth]
    exact packedReadWord_lt_two_pow _ pb hValid
  refine ⟨?_, ?_⟩
  · rw [evalExpr_storageRead, hSlotSol]
    dsimp only
    rw [SolType.clean_eq_self_of_inRange hInRange]
  · rw [← hWidth]
    exact eval_packed_extract_expr hRef hRaw hValid (by omega) hSlotVer

/-- Simplified `pb.offset = 0` packed `address` read. -/
theorem storageRead_packed_address_offset_zero_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hWidth : pb.width = 160)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let extracted := packedReadWord (sState1.exec.sload slotWord) (some pb)
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) .address) =
      .ok [extracted] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ 160 - 1))) =
      some extracted.val := by
  dsimp only
  refine ⟨(storageRead_packed_address_refines hRaw hValid hWidth hSlotSol hRef hSlotVer).1, ?_⟩
  rw [← hWidth]
  exact eval_packed_extract_offset_zero_expr hRef hRaw hValid hOffZero (by omega) hSlotVer

/-- Packed `bool` read (`Import.lean` line 571: `Expr.logicalNot (.logicalNot masked)`). -/
theorem storageRead_packed_bool_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hWidthLt256 : pb.width < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let res := SolType.bool.clean (packedReadWord (sState1.exec.sload slotWord) (some pb))
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) .bool) =
      .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.logicalNot (.logicalNot
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ pb.width - 1))))) =
      some res.val := by
  dsimp only
  refine ⟨by rw [evalExpr_storageRead, hSlotSol], ?_⟩
  exact verityCleanExpr_eval_eq oracle fields dState1 .bool
    (eval_packed_extract_expr hRef hRaw hValid hWidthLt256 hSlotVer)

/-- Simplified `pb.offset = 0` packed `bool` read. -/
theorem storageRead_packed_bool_offset_zero_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hWidthLt256 : pb.width < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let res := SolType.bool.clean (packedReadWord (sState1.exec.sload slotWord) (some pb))
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) .bool) =
      .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.logicalNot (.logicalNot
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr)
          (.literal (2 ^ pb.width - 1))))) =
      some res.val := by
  dsimp only
  refine ⟨by rw [evalExpr_storageRead, hSlotSol], ?_⟩
  exact verityCleanExpr_eval_eq oracle fields dState1 .bool
    (eval_packed_extract_offset_zero_expr hRef hRaw hValid hOffZero hWidthLt256 hSlotVer)

/-- Packed two's-complement signed integer read (`SolExpr.storageRead slotExpr (some pb) (.intN bits)`
    with `pb.width = bits` and `0 < bits < 256`) refines `Import.lean`'s
    `Expr.signextend (.literal (bits / 8 - 1)) (Expr.bitAnd (Expr.shr ...) (.literal (2 ^ bits - 1)))`. -/
theorem storageRead_packed_int_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits} {bits : Nat}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hWidth : pb.width = bits)
    (hPos : 0 < bits)
    (hBitsLt : bits < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let res := (SolType.intN bits).clean (packedReadWord (sState1.exec.sload slotWord) (some pb))
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) (.intN bits)) =
      .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.signextend (.literal (bits / 8 - 1))
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ bits - 1)))) =
      some res.val := by
  dsimp only
  refine ⟨by rw [evalExpr_storageRead, hSlotSol], ?_⟩
  have hExt :
      Denote.evalExpr oracle fields dState1
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ bits - 1))) =
      some (packedReadWord (sState1.exec.sload slotWord) (some pb)).val := by
    rw [← hWidth]
    exact eval_packed_extract_expr hRef hRaw hValid (hWidth ▸ hBitsLt) hSlotVer
  have hCleanExpr :
      verityCleanExpr (.intN bits)
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ bits - 1))) =
      .signextend (.literal (bits / 8 - 1))
        (.bitAnd (.shr (.literal pb.offset) (.storageArrayElement rawFieldName vSlotExpr))
          (.literal (2 ^ bits - 1))) := by
    simp [verityCleanExpr, hPos, hBitsLt]
  rw [← hCleanExpr]
  exact verityCleanExpr_eval_eq oracle fields dState1 (.intN bits) hExt

/-- Simplified `pb.offset = 0` packed `intN` read. -/
theorem storageRead_packed_int_offset_zero_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr : SolExpr} {vSlotExpr : Compiler.CompilationModel.Expr}
    {slotWord : Word} {pb : PackedBits} {bits : Nat}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hWidth : pb.width = bits)
    (hPos : 0 < bits)
    (hBitsLt : bits < 256)
    (hSlotSol : (evalExpr fuel c oracle assumed sState slotExpr).toOne = .ok slotWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState1 vSlotExpr = some slotWord.val) :
    let res := (SolType.intN bits).clean (packedReadWord (sState1.exec.sload slotWord) (some pb))
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr (some pb) (.intN bits)) =
      .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1
      (.signextend (.literal (bits / 8 - 1))
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr)
          (.literal (2 ^ bits - 1)))) =
      some res.val := by
  dsimp only
  refine ⟨by rw [evalExpr_storageRead, hSlotSol], ?_⟩
  have hExt :
      Denote.evalExpr oracle fields dState1
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ bits - 1))) =
      some (packedReadWord (sState1.exec.sload slotWord) (some pb)).val := by
    rw [← hWidth]
    exact eval_packed_extract_offset_zero_expr hRef hRaw hValid hOffZero (hWidth ▸ hBitsLt) hSlotVer
  have hCleanExpr :
      verityCleanExpr (.intN bits)
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ bits - 1))) =
      .signextend (.literal (bits / 8 - 1))
        (.bitAnd (.storageArrayElement rawFieldName vSlotExpr) (.literal (2 ^ bits - 1))) := by
    simp [verityCleanExpr, hPos, hBitsLt]
  rw [← hCleanExpr]
  exact verityCleanExpr_eval_eq oracle fields dState1 (.intN bits) hExt

/-- User-defined value type (`udvt`) wrapper transparency on `SolExpr.storageRead`
    (both packed and unpacked). -/
@[simp] theorem evalExpr_storageRead_udvt
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (sState : SolState) (slotExpr : SolExpr) (packed : Option PackedBits)
    (udvtName : String) (underlying : SolType) :
    evalExpr fuel c oracle assumed sState (.storageRead slotExpr packed (.udvt udvtName underlying)) =
      evalExpr fuel c oracle assumed sState (.storageRead slotExpr packed underlying) := by
  rw [evalExpr_storageRead, evalExpr_storageRead]
  cases (evalExpr fuel c oracle assumed sState slotExpr).toOne <;> simp

/-- Lift any packed or unpacked `storageRead` refinement from `underlying` to `.udvt udvtName underlying`. -/
theorem storageRead_packed_udvt_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {sState sState1 : SolState} {dState1 : DenoteState}
    {slotExpr : SolExpr} {packed : Option PackedBits}
    (udvtName : String) {underlying : SolType}
    {vExpr : Compiler.CompilationModel.Expr} {res : Word}
    (hUnderlying :
      evalExpr fuel c oracle assumed sState (.storageRead slotExpr packed underlying) =
        .ok [res] sState1 ∧
      Denote.evalExpr oracle fields dState1 vExpr = some res.val) :
    evalExpr fuel c oracle assumed sState
      (.storageRead slotExpr packed (.udvt udvtName underlying)) = .ok [res] sState1 ∧
    Denote.evalExpr oracle fields dState1 vExpr = some res.val := by
  rw [evalExpr_storageRead_udvt]
  exact hUnderlying

/-! ## 4. Packed & Unpacked Storage Writes & Sibling Non-Interference -/

/-- Unpacked storage write (`SolStmt.storageWrite slotExpr none ty rhs`) refines
    `Stmt.setStorageArrayElement rawFieldName vSlotExpr vValExpr`, preserving `SolStateRefinesDenote`. -/
theorem storageWrite_unpacked_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState} {dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName : String}
    {slotExpr rhs : SolExpr} {ty : SolType}
    {vSlotExpr vValExpr : Compiler.CompilationModel.Expr}
    {slotWord valWord : Word}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hSlotSol : (evalExpr fuel c oracle assumed sState1 slotExpr).toOne = .ok slotWord sState2)
    (hRef : SolStateRefinesDenote localMap errors sState2 dState2 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState2 vSlotExpr = some slotWord.val)
    (hValVer : Denote.evalExpr oracle fields dState2 vValExpr = some (ty.clean valWord).val) :
    evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr none ty rhs) =
      .cont { sState2 with exec := sState2.exec.sstore slotWord (ty.clean valWord) } ∧
    (∃ dState',
      Denote.execStmt oracle fields dState2
        (.setStorageArrayElement rawFieldName vSlotExpr vValExpr) = .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore slotWord (ty.clean valWord) }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState2.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr none ty rhs))
      (Denote.execStmt oracle fields dState2
        (.setStorageArrayElement rawFieldName vSlotExpr vValExpr)) := by
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr none ty rhs) =
        .cont { sState2 with exec := sState2.exec.sstore slotWord (ty.clean valWord) } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [hSlotSol]
    rfl
  rcases rawStorageWrite_preserves_refines hRef hRaw hSlotVer hValVer with ⟨dState', hExec, hRef'⟩
  refine ⟨hSol, ⟨dState', hExec, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨dState', hExec, hRef'⟩

/-- Inverted shifted mask `(2^256 - 1) - (packedMaskNat pb * 2^pb.offset)` emitted by `Import.lean`
    to clear the target bitfield slice before splicing. -/
def packedClearMask (pb : PackedBits) : Nat :=
  (2 ^ 256 - 1) - (Denote.packedMaskNat pb * (2 ^ pb.offset))

theorem packedShiftedMask_lt_modulus {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) :
    Denote.packedMaskNat pb * (2 ^ pb.offset) < 2 ^ 256 := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, hSumLe⟩
  rw [packedMaskNat_eq_two_pow_sub_one hWidthLe, Nat.sub_mul, ← Nat.pow_add,
    Nat.add_comm pb.width pb.offset, Nat.one_mul]
  have hPowLe : 2 ^ (pb.offset + pb.width) ≤ 2 ^ 256 :=
    Nat.pow_le_pow_right (by decide) hSumLe
  have hPowOffPos : 0 < 2 ^ pb.offset := Nat.two_pow_pos pb.offset
  omega

theorem packedClearMask_lt_modulus (pb : PackedBits) :
    packedClearMask pb < 2 ^ 256 := by
  unfold packedClearMask
  omega

/-- Bitwise identity confirming `packedClearMask pb` equals `(2^256 - 1) ^^^ (packedMaskNat pb <<< pb.offset)`. -/
theorem packedClearMask_eq_xor {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) :
    packedClearMask pb = (2 ^ 256 - 1) ^^^ (Denote.packedMaskNat pb <<< pb.offset) := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, hSumLe⟩
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  let s := pb.offset
  let e := pb.offset + pb.width
  have hsLe : s ≤ e := by dsimp [s, e]; omega
  have heLe : e ≤ 256 := hSumLe
  have hShiftedEq : Denote.packedMaskNat pb * (2 ^ pb.offset) = 2 ^ e - 2 ^ s := by
    rw [hMaskEq, Nat.sub_mul, ← Nat.pow_add, Nat.add_comm pb.width pb.offset, Nat.one_mul]
  have hClearDecomp :
      packedClearMask pb = (2 ^ s - 1) + (2 ^ (256 - e) - 1) * 2 ^ e := by
    unfold packedClearMask
    rw [hShiftedEq]
    have h1 : (2 ^ (256 - e) - 1) * 2 ^ e = 2 ^ 256 - 2 ^ e := by
      rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel heLe, Nat.one_mul]
    rw [h1]
    have hPowS : 0 < 2 ^ s := Nat.two_pow_pos s
    have hPowSE : 2 ^ s ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hsLe
    have hPowE256 : 2 ^ e ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) heLe
    omega
  rw [Nat.shiftLeft_eq, hMaskEq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ← Nat.shiftLeft_eq,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hClearDecomp]
  have hLowLt : 2 ^ s - 1 < 2 ^ e := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hsLe
    have := Nat.two_pow_pos s
    omega
  by_cases hiE : i < e
  · have hMod : ((2 ^ s - 1) + (2 ^ (256 - e) - 1) * 2 ^ e) % 2 ^ e = 2 ^ s - 1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLowLt]
    have htb := Nat.testBit_mod_two_pow ((2 ^ s - 1) + (2 ^ (256 - e) - 1) * 2 ^ e) e i
    rw [hMod, decide_eq_true hiE, Bool.true_and, Nat.testBit_two_pow_sub_one] at htb
    rw [← htb]
    have hi256 : i < 256 := Nat.lt_of_lt_of_le hiE heLe
    by_cases hiS : i < s
    · have hNotGe : ¬ (pb.offset ≤ i) := by dsimp [s] at hiS; omega
      simp [hiS, hi256, hNotGe]
    · have hGe : pb.offset ≤ i := by dsimp [s] at hiS; omega
      have hSubLt : i - pb.offset < pb.width := by dsimp [e] at hiE; omega
      simp [hiS, hi256, hGe, hSubLt]
  · have hGeE : e ≤ i := Nat.le_of_not_lt hiE
    have hiSplit : i = (i - e) + e := (Nat.sub_add_cancel hGeE).symm
    have hDiv : ((2 ^ s - 1) + (2 ^ (256 - e) - 1) * 2 ^ e) / 2 ^ e = 2 ^ (256 - e) - 1 := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos e), Nat.div_eq_of_lt hLowLt, Nat.zero_add]
    rw [hiSplit, Nat.testBit_add, hDiv, Nat.testBit_two_pow_sub_one]
    rw [← hiSplit]
    have hGeOff : pb.offset ≤ i := by dsimp [e] at hGeE; omega
    have hNotSubLt : ¬ (i - pb.offset < pb.width) := by dsimp [e] at hGeE; omega
    by_cases hi256 : i < 256
    · have hSub256 : i - e < 256 - e := by omega
      simp [hi256, hSub256, hGeOff, hNotSubLt]
    · have hNotSub256 : ¬ (i - e < 256 - e) := by omega
      simp [hi256, hNotSub256, hGeOff, hNotSubLt]

/-- Canonical Verity bitwise splice expression for packed storage writes:
    `(cur & clearMask) | ((val & mask) << offset)`. -/
def packedWriteExpr (pb : PackedBits)
    (curExpr valExpr : Compiler.CompilationModel.Expr) : Compiler.CompilationModel.Expr :=
  .bitOr
    (.bitAnd curExpr (.literal (packedClearMask pb)))
    (.shl (.literal pb.offset) (.bitAnd valExpr (.literal (Denote.packedMaskNat pb))))

/-- Simplified `pb.offset = 0` Verity bitwise splice expression (omitting `shl 0`):
    `(cur & clearMask) | (val & mask)`. -/
def packedWriteExprOffsetZero (pb : PackedBits)
    (curExpr valExpr : Compiler.CompilationModel.Expr) : Compiler.CompilationModel.Expr :=
  .bitOr
    (.bitAnd curExpr (.literal (packedClearMask pb)))
    (.bitAnd valExpr (.literal (Denote.packedMaskNat pb)))

/-- Pre-cleaned Verity bitwise splice expression (`Import.lean` lines 592–595) when `cleanValExpr`
    already evaluates to a value `< 2 ^ pb.width`. -/
def packedWritePrecleanedExpr (pb : PackedBits)
    (curExpr cleanValExpr : Compiler.CompilationModel.Expr) : Compiler.CompilationModel.Expr :=
  .bitOr
    (.bitAnd curExpr (.literal (packedClearMask pb)))
    (if pb.offset == 0 then cleanValExpr else .shl (.literal pb.offset) cleanValExpr)

/-- `delete` specialization (`Import.lean` line 594): `cur & clearMask` equals writing `0` to `pb`. -/
def packedDeleteExpr (pb : PackedBits)
    (curExpr : Compiler.CompilationModel.Expr) : Compiler.CompilationModel.Expr :=
  .bitAnd curExpr (.literal (packedClearMask pb))

theorem packedWordWrite_lt_modulus (cur val : Nat) (pb : PackedBits) :
    Denote.packedWordWrite cur val pb < 2 ^ 256 := by
  unfold Denote.packedWordWrite
  exact (Verity.Core.Uint256.or _ _).isLt

@[simp] theorem packedWriteWord_some_val (cur val : Word) (pb : PackedBits) :
    (packedWriteWord cur val (some pb)).val = Denote.packedWordWrite cur.val val.val pb := by
  unfold packedWriteWord
  rw [Word.val_ofNatModulo]
  exact Nat.mod_eq_of_lt (packedWordWrite_lt_modulus cur.val val.val pb)

/-- `packedWriteExpr` evaluates in `Denote.evalExpr` to the exact word produced by
    `packedWriteWord cur val (some pb)` (`= Denote.packedWordWrite cur.val val.val pb % 2^256`). -/
theorem packedWriteExpr_eq_packedWriteWord
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    {pb : PackedBits} {curExpr valExpr : Compiler.CompilationModel.Expr}
    {cur val : Word}
    (hValid : Denote.packedBitsValid pb = true)
    (hCur : Denote.evalExpr oracle fields dState curExpr = some cur.val)
    (hVal : Denote.evalExpr oracle fields dState valExpr = some val.val) :
    Denote.evalExpr oracle fields dState (packedWriteExpr pb curExpr valExpr) =
      some (packedWriteWord cur val (some pb)).val ∧
    (packedWriteWord cur val (some pb)).val =
      Denote.packedWordWrite cur.val val.val pb % 2 ^ 256 := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, _, hOffLt256, _⟩
  have hOffLtMod : pb.offset < 2 ^ 256 := Nat.lt_trans hOffLt256 (by decide)
  have hMaskLtMod : Denote.packedMaskNat pb < 2 ^ 256 := packedMaskNat_lt_modulus pb
  have hClearLtMod : packedClearMask pb < 2 ^ 256 := packedClearMask_lt_modulus pb
  have hShiftedLtMod : Denote.packedMaskNat pb * (2 ^ pb.offset) < 2 ^ 256 :=
    packedShiftedMask_lt_modulus hValid
  have hNotEq :
      (Denote.wordNormalize (packedClearMask pb) : Verity.Core.Uint256) =
        Verity.Core.Uint256.not
          (Verity.Core.Uint256.ofNat (Denote.packedMaskNat pb * (2 ^ pb.offset))) := by
    apply Verity.Core.Uint256.ext
    rw [wordNormalize_eq_of_lt hClearLtMod]
    unfold Verity.Core.Uint256.not packedClearMask
    simp only [Verity.Core.Uint256.coe_ofNat,
      Verity.Core.MAX_UINT256, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
    rw [Nat.mod_eq_of_lt hShiftedLtMod]
  refine ⟨?_, ?_⟩
  · unfold packedWriteExpr
    have hDef :
        Denote.evalExpr oracle fields dState
          (.bitOr
            (.bitAnd curExpr (.literal (packedClearMask pb)))
            (.shl (.literal pb.offset) (.bitAnd valExpr (.literal (Denote.packedMaskNat pb))))) =
        some (Verity.Core.Uint256.or
          (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat cur.val)
            (Verity.Core.Uint256.ofNat (Denote.wordNormalize (packedClearMask pb))))
          (Verity.Core.Uint256.shl (Verity.Core.Uint256.ofNat (Denote.wordNormalize pb.offset))
            (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat val.val)
              (Verity.Core.Uint256.ofNat (Denote.wordNormalize (Denote.packedMaskNat pb)))))).val := by
      simp [Denote.evalExpr, hCur, hVal]
    rw [hDef, hNotEq, wordNormalize_eq_of_lt hOffLtMod, wordNormalize_eq_of_lt hMaskLtMod,
      packedWriteWord_some_val]
    rfl
  · rw [packedWriteWord_some_val, Nat.mod_eq_of_lt (packedWordWrite_lt_modulus cur.val val.val pb)]

/-- Offset-zero simplified splice `packedWriteExprOffsetZero` also equals `packedWriteWord`. -/
theorem packedWriteExprOffsetZero_eq_packedWriteWord
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    {pb : PackedBits} {curExpr valExpr : Compiler.CompilationModel.Expr}
    {cur val : Word}
    (hValid : Denote.packedBitsValid pb = true)
    (hOffZero : pb.offset = 0)
    (hCur : Denote.evalExpr oracle fields dState curExpr = some cur.val)
    (hVal : Denote.evalExpr oracle fields dState valExpr = some val.val) :
    Denote.evalExpr oracle fields dState (packedWriteExprOffsetZero pb curExpr valExpr) =
      some (packedWriteWord cur val (some pb)).val := by
  have hFull := (packedWriteExpr_eq_packedWriteWord oracle fields dState hValid hCur hVal).1
  rw [← hFull]
  unfold packedWriteExprOffsetZero packedWriteExpr
  rw [hOffZero]
  have hShlZero : ∀ u : Verity.Core.Uint256,
      Verity.Core.Uint256.shl (Denote.wordNormalize 0) u = u := by
    intro u
    apply Verity.Core.Uint256.ext
    change (u.val <<< 0) % Verity.Core.Uint256.modulus = u.val
    rw [Nat.shiftLeft_zero]
    exact Nat.mod_eq_of_lt u.isLt
  simp [Denote.evalExpr, hCur, hVal, hShlZero]

/-- Pre-cleaned splice `packedWritePrecleanedExpr` (when `val.val < 2 ^ pb.width`) equals
    `packedWriteWord cur val (some pb)`. -/
theorem packedWritePrecleanedExpr_eq_packedWriteWord
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    {pb : PackedBits} {curExpr cleanValExpr : Compiler.CompilationModel.Expr}
    {cur val : Word}
    (hValid : Denote.packedBitsValid pb = true)
    (hCleanLt : val.val < 2 ^ pb.width)
    (hCur : Denote.evalExpr oracle fields dState curExpr = some cur.val)
    (hVal : Denote.evalExpr oracle fields dState cleanValExpr = some val.val) :
    Denote.evalExpr oracle fields dState (packedWritePrecleanedExpr pb curExpr cleanValExpr) =
      some (packedWriteWord cur val (some pb)).val := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, _⟩
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  have hMaskLtMod : Denote.packedMaskNat pb < 2 ^ 256 := packedMaskNat_lt_modulus pb
  have hValLtMod : val.val < 2 ^ 256 := val.isLt
  have hAndSelf :
      Verity.Core.Uint256.and val.toUint256
        (Verity.Core.Uint256.ofNat (Denote.wordNormalize (Denote.packedMaskNat pb))) =
      val.toUint256 := by
    apply Verity.Core.Uint256.ext
    rw [wordNormalize_eq_of_lt hMaskLtMod]
    unfold Verity.Core.Uint256.and
    simp only [Word.val_toUint256, Verity.Core.Uint256.val_ofNat,
      Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
    rw [Nat.mod_eq_of_lt hMaskLtMod, hMaskEq]
    have hLand : Nat.land val.val (2 ^ pb.width - 1) = val.val := by
      change val.val &&& (2 ^ pb.width - 1) = val.val
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hCleanLt
    rw [hLand, Nat.mod_eq_of_lt hValLtMod]
  unfold packedWritePrecleanedExpr
  by_cases hOff : pb.offset = 0
  · rw [show (pb.offset == 0) = true from beq_iff_eq.mpr hOff, if_pos rfl]
    rw [← packedWriteExprOffsetZero_eq_packedWriteWord oracle fields dState hValid hOff hCur hVal]
    unfold packedWriteExprOffsetZero
    simp [Denote.evalExpr, hCur, hVal, hAndSelf]
  · rw [show (pb.offset == 0) = false from beq_eq_false_iff_ne.mpr hOff]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← (packedWriteExpr_eq_packedWriteWord oracle fields dState hValid hCur hVal).1]
    unfold packedWriteExpr
    simp [Denote.evalExpr, hCur, hVal, hAndSelf]

/-- `packedDeleteExpr pb curExpr` (`cur & clearMask`) equals `packedWriteWord cur Word.zero (some pb)`. -/
theorem packedDeleteExpr_eq_packedWriteWord_zero
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    {pb : PackedBits} {curExpr : Compiler.CompilationModel.Expr} {cur : Word}
    (hValid : Denote.packedBitsValid pb = true)
    (hCur : Denote.evalExpr oracle fields dState curExpr = some cur.val) :
    Denote.evalExpr oracle fields dState (packedDeleteExpr pb curExpr) =
      some (packedWriteWord cur Word.zero (some pb)).val := by
  have hLit0 : Denote.evalExpr oracle fields dState (.literal 0) = some Word.zero.val := rfl
  rw [← (packedWriteExpr_eq_packedWriteWord oracle fields dState hValid hCur hLit0).1]
  unfold packedDeleteExpr packedWriteExpr
  have hZeroRhs :
      Verity.Core.Uint256.shl (Verity.Core.Uint256.ofNat (Denote.wordNormalize pb.offset))
        (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat (Denote.wordNormalize 0))
          (Verity.Core.Uint256.ofNat (Denote.wordNormalize (Denote.packedMaskNat pb)))) = 0 := by
    apply Verity.Core.Uint256.ext
    simp [Verity.Core.Uint256.shl, Verity.Core.Uint256.and, Denote.wordNormalize,
      Verity.Core.Uint256.val_ofNat]
  have hOrZero : ∀ u : Verity.Core.Uint256, Verity.Core.Uint256.or u 0 = u := by
    intro u
    apply Verity.Core.Uint256.ext
    change Nat.lor u.val 0 % Verity.Core.Uint256.modulus = u.val
    rw [show Nat.lor u.val 0 = u.val ||| 0 from rfl, Nat.or_zero]
    exact Nat.mod_eq_of_lt u.isLt
  simp [Denote.evalExpr, hCur, hZeroRhs, hOrZero]
  exact (Nat.mod_eq_of_lt (Verity.Core.Uint256.and _ _).isLt).symm

/-- `packedWriteWord` ignores upper bits above `pb.width`, so `ty.clean valWord` can be omitted
    for `uintN pb.width`. -/
theorem packedWriteWord_uintN_clean_eq
    (cur val : Word) (pb : PackedBits) (hValid : Denote.packedBitsValid pb = true) :
    packedWriteWord cur ((SolType.uintN pb.width).clean val) (some pb) =
      packedWriteWord cur val (some pb) := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, _⟩
  unfold SolType.clean
  by_cases hGe : 256 ≤ pb.width
  · simp [hGe]
  · simp only [hGe, ↓reduceIte]
    apply Fin.ext
    simp only [packedWriteWord_some_val, Denote.packedWordWrite]
    have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
      packedMaskNat_eq_two_pow_sub_one hWidthLe
    have hMaskLt : 2 ^ pb.width - 1 < 2 ^ 256 := by
      rw [← hMaskEq]; exact packedMaskNat_lt_modulus pb
    have hValLt : val.val < 2 ^ 256 := val.isLt
    have hAndLt : val.val &&& (2 ^ pb.width - 1) < 2 ^ 256 :=
      Nat.lt_of_le_of_lt Nat.and_le_right hMaskLt
    have hCleanVal : (val.bitAnd (Word.ofNatModulo (2 ^ pb.width - 1))).val =
        val.val &&& (2 ^ pb.width - 1) := by
      change (val.val &&& ((2 ^ pb.width - 1) % wordModulus)) % wordModulus = _
      unfold wordModulus
      rw [Nat.mod_eq_of_lt hMaskLt, Nat.mod_eq_of_lt hAndLt]
    have hPvEq :
        Verity.Core.Uint256.and
          (Verity.Core.Uint256.ofNat (val.bitAnd (Word.ofNatModulo (2 ^ pb.width - 1))).val)
          (Verity.Core.Uint256.ofNat (Denote.packedMaskNat pb)) =
        Verity.Core.Uint256.and
          (Verity.Core.Uint256.ofNat val.val)
          (Verity.Core.Uint256.ofNat (Denote.packedMaskNat pb)) := by
      apply Verity.Core.Uint256.ext
      unfold Verity.Core.Uint256.and
      simp only [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus,
        Verity.Core.UINT256_MODULUS, hCleanVal, hMaskEq]
      rw [Nat.mod_eq_of_lt hAndLt, Nat.mod_eq_of_lt hMaskLt, Nat.mod_eq_of_lt hValLt]
      change ((val.val &&& (2 ^ pb.width - 1)) &&& (2 ^ pb.width - 1)) % 2 ^ 256 =
        (val.val &&& (2 ^ pb.width - 1)) % 2 ^ 256
      rw [Nat.and_assoc, Nat.and_self]
    rw [hPvEq]

/-- Canonical 3-statement read-modify-write lowering for packed storage writes
    (`let slotTmp := vSlot; let curTmp := rawStorage[slotTmp]; rawStorage[slotTmp] := packedWriteExpr pb curTmp vVal`). -/
def packedStorageWriteStmts (rawFieldName slotTmp curTmp : String) (pb : PackedBits)
    (vSlotExpr vValExpr : Compiler.CompilationModel.Expr) : List Stmt :=
  [ Stmt.letVar slotTmp vSlotExpr,
    Stmt.letVar curTmp (.storageArrayElement rawFieldName (.localVar slotTmp)),
    Stmt.setStorageArrayElement rawFieldName (.localVar slotTmp)
      (packedWriteExpr pb (.localVar curTmp) vValExpr) ]

/-- Direct 2-statement read-modify-write lowering (`Import.lean` lines 597–598) when `vSlotExpr`
    is already pure/duplicable (`let curTmp := rawStorage[vSlot]; rawStorage[vSlot] := splice`). -/
def packedStorageWriteDirectStmts (rawFieldName curTmp : String)
    (vSlotExpr spliceExpr : Compiler.CompilationModel.Expr) : List Stmt :=
  [ Stmt.letVar curTmp (.storageArrayElement rawFieldName vSlotExpr),
    Stmt.setStorageArrayElement rawFieldName vSlotExpr spliceExpr ]

/-- Packed storage write (`SolStmt.storageWrite slotExpr (some pb) ty rhs`) refines the 3-statement
    read-modify-write sequence `packedStorageWriteStmts`, preserving `SolStateRefinesDenote`
    and establishing `SolOutcomeRefinesStmtOutcome`. -/
theorem storageWrite_packed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState} {dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName slotTmp curTmp : String}
    {slotExpr rhs : SolExpr} {pb : PackedBits} {ty : SolType}
    {vSlotExpr vValExpr : Compiler.CompilationModel.Expr}
    {slotWord valWord : Word}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hValid : Denote.packedBitsValid pb = true)
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hSlotSol : (evalExpr fuel c oracle assumed sState1 slotExpr).toOne = .ok slotWord sState2)
    (hRef : SolStateRefinesDenote localMap errors sState2 dState2 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState2 vSlotExpr = some slotWord.val)
    (hValVer : Denote.evalExpr oracle fields dState2 vValExpr = some (ty.clean valWord).val)
    (hTmpNe : curTmp ≠ slotTmp)
    (hDisjSlot : localMap.disjointTarget slotTmp)
    (hDisjCur : localMap.disjointTarget curTmp)
    (hValIndepSlot : exprIndependentOfBinding slotTmp vValExpr = true)
    (hValIndepCur : exprIndependentOfBinding curTmp vValExpr = true) :
    let curWord := sState2.exec.sload slotWord
    let updatedWord := packedWriteWord curWord (ty.clean valWord) (some pb)
    evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs) =
      .cont { sState2 with exec := sState2.exec.sstore slotWord updatedWord } ∧
    (∃ dState',
      Denote.execStmtList oracle fields dState2
        (packedStorageWriteStmts rawFieldName slotTmp curTmp pb vSlotExpr vValExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore slotWord updatedWord }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState2.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs))
      (Denote.execStmtList oracle fields dState2
        (packedStorageWriteStmts rawFieldName slotTmp curTmp pb vSlotExpr vValExpr)) := by
  dsimp only
  let curWord := sState2.exec.sload slotWord
  let updatedWord := packedWriteWord curWord (ty.clean valWord) (some pb)
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs) =
        .cont { sState2 with exec := sState2.exec.sstore slotWord updatedWord } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [hSlotSol]
  let dStA : DenoteState :=
    { dState2 with bindings := Denote.bindValue dState2.bindings slotTmp slotWord.val }
  have hRefA : SolStateRefinesDenote localMap errors sState2 dStA initialWorld :=
    bindTemp_preserves_refines hRef slotWord.val hDisjSlot
  have hExec1 : Denote.execStmt oracle fields dState2 (.letVar slotTmp vSlotExpr) = .continue dStA := by
    unfold Denote.execStmt
    rw [hSlotVer]
  have hSlotLocalA : Denote.evalExpr oracle fields dStA (.localVar slotTmp) = some slotWord.val := by
    change some (Denote.lookupValue dStA.bindings slotTmp) = some slotWord.val
    exact congrArg some (lookupValue_bindValue_same' dState2.bindings slotTmp slotWord.val)
  have hReadA :
      Denote.evalExpr oracle fields dStA (.storageArrayElement rawFieldName (.localVar slotTmp)) =
        some curWord.val :=
    rawStorageRead_refines hRefA hRaw hSlotLocalA
  let dStB : DenoteState :=
    { dStA with bindings := Denote.bindValue dStA.bindings curTmp curWord.val }
  have hRefB : SolStateRefinesDenote localMap errors sState2 dStB initialWorld :=
    bindTemp_preserves_refines hRefA curWord.val hDisjCur
  have hExec2 : Denote.execStmt oracle fields dStA
      (.letVar curTmp (.storageArrayElement rawFieldName (.localVar slotTmp))) = .continue dStB := by
    unfold Denote.execStmt
    rw [hReadA]
  have hSlotLocalB : Denote.evalExpr oracle fields dStB (.localVar slotTmp) = some slotWord.val := by
    change some (Denote.lookupValue dStB.bindings slotTmp) = some slotWord.val
    rw [lookupValue_bindValue_other' dStA.bindings curWord.val (Ne.symm hTmpNe)]
    exact congrArg some (lookupValue_bindValue_same' dState2.bindings slotTmp slotWord.val)
  have hCurLocalB : Denote.evalExpr oracle fields dStB (.localVar curTmp) = some curWord.val := by
    change some (Denote.lookupValue dStB.bindings curTmp) = some curWord.val
    exact congrArg some (lookupValue_bindValue_same' dStA.bindings curTmp curWord.val)
  have hValB : Denote.evalExpr oracle fields dStB vValExpr = some (ty.clean valWord).val := by
    rw [evalExpr_bindValue_of_indep oracle fields dStA curTmp curWord.val vValExpr hValIndepCur,
      evalExpr_bindValue_of_indep oracle fields dState2 slotTmp slotWord.val vValExpr hValIndepSlot]
    exact hValVer
  have hSpliceB :
      Denote.evalExpr oracle fields dStB (packedWriteExpr pb (.localVar curTmp) vValExpr) =
        some updatedWord.val :=
    (packedWriteExpr_eq_packedWriteWord oracle fields dStB hValid hCurLocalB hValB).1
  rcases rawStorageWrite_preserves_refines hRefB hRaw hSlotLocalB hSpliceB with
    ⟨dState', hExec3, hRef'⟩
  have hExecAll :
      Denote.execStmtList oracle fields dState2
        (packedStorageWriteStmts rawFieldName slotTmp curTmp pb vSlotExpr vValExpr) =
        .continue dState' := by
    unfold packedStorageWriteStmts
    rw [denote_execStmtList_cons, hExec1]
    dsimp only
    rw [denote_execStmtList_cons, hExec2]
    dsimp only
    rw [denote_execStmtList_cons, hExec3]
    dsimp only
    rw [denote_execStmtList_nil]
  refine ⟨hSol, ⟨dState', hExecAll, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨dState', hExecAll, hRef'⟩

/-- Direct 2-statement RMW refinement matching `Import.lean` lines 597–598 over any `spliceExpr`
    (such as `packedWriteExpr`, `packedWritePrecleanedExpr`, `packedWriteExprOffsetZero`, or `packedDeleteExpr`). -/
theorem storageWrite_packed_direct_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState} {dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {fields : List Field} {rawFieldName curTmp : String}
    {slotExpr rhs : SolExpr} {pb : PackedBits} {ty : SolType}
    {vSlotExpr spliceExpr : Compiler.CompilationModel.Expr}
    {slotWord valWord : Word}
    (hRaw : HasRawStorageField fields rawFieldName)
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hSlotSol : (evalExpr fuel c oracle assumed sState1 slotExpr).toOne = .ok slotWord sState2)
    (hRef : SolStateRefinesDenote localMap errors sState2 dState2 initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dState2 vSlotExpr = some slotWord.val)
    (hSlotIndepCur : exprIndependentOfBinding curTmp vSlotExpr = true)
    (hDisjCur : localMap.disjointTarget curTmp)
    (hSpliceEval :
      Denote.evalExpr oracle fields
        { dState2 with
            bindings := Denote.bindValue dState2.bindings curTmp (sState2.exec.sload slotWord).val }
        spliceExpr =
      some (packedWriteWord (sState2.exec.sload slotWord) (ty.clean valWord) (some pb)).val) :
    let updatedWord := packedWriteWord (sState2.exec.sload slotWord) (ty.clean valWord) (some pb)
    evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs) =
      .cont { sState2 with exec := sState2.exec.sstore slotWord updatedWord } ∧
    (∃ dState',
      Denote.execStmtList oracle fields dState2
        (packedStorageWriteDirectStmts rawFieldName curTmp vSlotExpr spliceExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore slotWord updatedWord }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState2.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs))
      (Denote.execStmtList oracle fields dState2
        (packedStorageWriteDirectStmts rawFieldName curTmp vSlotExpr spliceExpr)) := by
  dsimp only
  let curWord := sState2.exec.sload slotWord
  let updatedWord := packedWriteWord curWord (ty.clean valWord) (some pb)
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotExpr (some pb) ty rhs) =
        .cont { sState2 with exec := sState2.exec.sstore slotWord updatedWord } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [hSlotSol]
  have hRead0 :
      Denote.evalExpr oracle fields dState2 (.storageArrayElement rawFieldName vSlotExpr) =
        some curWord.val :=
    rawStorageRead_refines hRef hRaw hSlotVer
  let dStB : DenoteState :=
    { dState2 with bindings := Denote.bindValue dState2.bindings curTmp curWord.val }
  have hRefB : SolStateRefinesDenote localMap errors sState2 dStB initialWorld :=
    bindTemp_preserves_refines hRef curWord.val hDisjCur
  have hExec1 : Denote.execStmt oracle fields dState2
      (.letVar curTmp (.storageArrayElement rawFieldName vSlotExpr)) = .continue dStB := by
    unfold Denote.execStmt
    rw [hRead0]
  have hSlotB : Denote.evalExpr oracle fields dStB vSlotExpr = some slotWord.val := by
    rw [evalExpr_bindValue_of_indep oracle fields dState2 curTmp curWord.val vSlotExpr hSlotIndepCur]
    exact hSlotVer
  rcases rawStorageWrite_preserves_refines hRefB hRaw hSlotB hSpliceEval with
    ⟨dState', hExec2, hRef'⟩
  have hExecAll :
      Denote.execStmtList oracle fields dState2
        (packedStorageWriteDirectStmts rawFieldName curTmp vSlotExpr spliceExpr) =
        .continue dState' := by
    unfold packedStorageWriteDirectStmts
    rw [denote_execStmtList_cons, hExec1]
    dsimp only
    rw [denote_execStmtList_cons, hExec2]
    dsimp only
    rw [denote_execStmtList_nil]
  refine ⟨hSol, ⟨dState', hExecAll, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨dState', hExecAll, hRef'⟩

/-! ### Bit-Level Algebra & Packed Sibling Non-Interference -/

private theorem testBit_packedClearMask {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) (i : Nat) :
    (packedClearMask pb).testBit i =
      (decide (i < 256) && !decide (pb.offset ≤ i ∧ i < pb.offset + pb.width)) := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, hSumLe⟩
  rw [packedClearMask_eq_xor hValid, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, packedMaskNat_eq_two_pow_sub_one hWidthLe,
    Nat.testBit_two_pow_sub_one]
  by_cases hi256 : i < 256
  · by_cases hOff : pb.offset ≤ i
    · by_cases hEnd : i < pb.offset + pb.width
      · have hSub : i - pb.offset < pb.width := by omega
        simp [hi256, hOff, hEnd, hSub]
      · have hNotSub : ¬ (i - pb.offset < pb.width) := by omega
        simp [hi256, hOff, hEnd, hNotSub]
    · simp [hi256, hOff]
  · by_cases hOff : pb.offset ≤ i
    · have hNotSub : ¬ (i - pb.offset < pb.width) := by omega
      simp [hi256, hOff, hNotSub]
    · simp [hi256, hOff]

/-- Exact bit-by-bit specification of `packedWriteWord cur val (some pb)`: bits inside
    `[pb.offset, pb.offset + pb.width)` come from `val` (shifted from `0..pb.width`), and all
    other bits come unchanged from `cur`. -/
theorem testBit_packedWriteWord
    (cur val : Word) {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) (i : Nat) :
    (packedWriteWord cur val (some pb)).val.testBit i =
      if pb.offset ≤ i ∧ i < pb.offset + pb.width then
        val.val.testBit (i - pb.offset)
      else
        cur.val.testBit i := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, hOffLt256, hSumLe⟩
  have hCurLtMod : cur.val < 2 ^ 256 := cur.isLt
  have hValLtMod : val.val < 2 ^ 256 := val.isLt
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  have hMaskLtMod : Denote.packedMaskNat pb < 2 ^ 256 := packedMaskNat_lt_modulus pb
  have hOffLtMod : pb.offset < 2 ^ 256 := Nat.lt_trans hOffLt256 (by decide)
  have hShiftedLtMod : Denote.packedMaskNat pb * (2 ^ pb.offset) < 2 ^ 256 :=
    packedShiftedMask_lt_modulus hValid
  have hClearLtMod : packedClearMask pb < 2 ^ 256 := packedClearMask_lt_modulus pb
  have hPvLtWidth : val.val &&& (2 ^ pb.width - 1) < 2 ^ pb.width := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos pb.width)
  have hPvLtMod : val.val &&& (2 ^ pb.width - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hPvLtWidth (Nat.pow_le_pow_right (by decide) hWidthLe)
  have hShlLtMod : (val.val &&& (2 ^ pb.width - 1)) <<< pb.offset < 2 ^ 256 := by
    rw [Nat.shiftLeft_eq]
    calc
      (val.val &&& (2 ^ pb.width - 1)) * 2 ^ pb.offset
          < 2 ^ pb.width * 2 ^ pb.offset :=
        Nat.mul_lt_mul_of_pos_right hPvLtWidth (Nat.two_pow_pos pb.offset)
      _ = 2 ^ (pb.width + pb.offset) := (Nat.pow_add 2 pb.width pb.offset).symm
      _ = 2 ^ (pb.offset + pb.width) := by rw [Nat.add_comm]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hSumLe
  have hClearedLtMod : cur.val &&& packedClearMask pb < 2 ^ 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hClearLtMod
  have hOrLtMod :
      (cur.val &&& packedClearMask pb) ||| ((val.val &&& (2 ^ pb.width - 1)) <<< pb.offset) <
        2 ^ 256 :=
    Nat.or_lt_two_pow hClearedLtMod hShlLtMod
  have hValEq :
      (packedWriteWord cur val (some pb)).val =
        (cur.val &&& packedClearMask pb) ||| ((val.val &&& (2 ^ pb.width - 1)) <<< pb.offset) := by
    rw [packedWriteWord_some_val]
    unfold Denote.packedWordWrite
    dsimp only
    have hClearedEq :
        (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat cur.val)
          (Verity.Core.Uint256.not
            (Verity.Core.Uint256.ofNat (Denote.packedMaskNat pb * 2 ^ pb.offset)))).val =
        cur.val &&& packedClearMask pb := by
      have hSubEq : 2 ^ 256 - 1 - Denote.packedMaskNat pb * 2 ^ pb.offset = packedClearMask pb := rfl
      unfold Verity.Core.Uint256.and Verity.Core.Uint256.not
      simp only [Verity.Core.Uint256.val_ofNat, Verity.Core.MAX_UINT256,
        Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
      rw [Nat.mod_eq_of_lt hCurLtMod, Nat.mod_eq_of_lt hShiftedLtMod,
        hSubEq, Nat.mod_eq_of_lt hClearLtMod]
      change (cur.val &&& packedClearMask pb) % 2 ^ 256 = cur.val &&& packedClearMask pb
      exact Nat.mod_eq_of_lt hClearedLtMod
    have hShlEq :
        (Verity.Core.Uint256.shl (Verity.Core.Uint256.ofNat pb.offset)
          (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat val.val)
            (Verity.Core.Uint256.ofNat (Denote.packedMaskNat pb)))).val =
        (val.val &&& (2 ^ pb.width - 1)) <<< pb.offset := by
      unfold Verity.Core.Uint256.shl Verity.Core.Uint256.and
      simp only [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus,
        Verity.Core.UINT256_MODULUS]
      rw [Nat.mod_eq_of_lt hOffLtMod, Nat.mod_eq_of_lt hValLtMod,
        Nat.mod_eq_of_lt hMaskLtMod, hMaskEq]
      have hLand : Nat.land val.val (2 ^ pb.width - 1) = val.val &&& (2 ^ pb.width - 1) := rfl
      rw [hLand, Nat.mod_eq_of_lt hPvLtMod, Nat.mod_eq_of_lt hShlLtMod]
    unfold Verity.Core.Uint256.or
    rw [hClearedEq, hShlEq]
    simp only [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS]
    exact Nat.mod_eq_of_lt hOrLtMod
  rw [hValEq, Nat.testBit_or, Nat.testBit_and, testBit_packedClearMask hValid i,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hIn : pb.offset ≤ i ∧ i < pb.offset + pb.width
  · have hi256 : i < 256 := Nat.lt_of_lt_of_le hIn.2 hSumLe
    have hSub : i - pb.offset < pb.width := by omega
    rw [if_pos hIn]
    simp [hIn, hi256, hSub]
  · rw [if_neg hIn]
    by_cases hi256 : i < 256
    · by_cases hOff : pb.offset ≤ i
      · have hNotEnd : ¬ (i < pb.offset + pb.width) := fun he => hIn ⟨hOff, he⟩
        have hNotSub : ¬ (i - pb.offset < pb.width) := by omega
        simp [hi256, hOff, hNotEnd, hNotSub]
      · simp [hi256, hOff]
    · have hCurZero : cur.val.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le hCurLtMod (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi256))
      by_cases hOff : pb.offset ≤ i
      · have hNotSub : ¬ (i - pb.offset < pb.width) := by omega
        simp [hi256, hOff, hNotSub, hCurZero]
      · simp [hi256, hOff, hCurZero]

private theorem testBit_packedReadWord
    (w : Word) {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) (j : Nat) :
    (packedReadWord w (some pb)).val.testBit j =
      (decide (j < pb.width) && w.val.testBit (pb.offset + j)) := by
  rw [packedReadWord_val_eq_div_mod w pb hValid, ← Nat.shiftRight_eq_div_pow,
    ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- **Packed sibling non-interference**: writing a packed bitfield `pb₁` leaves any disjoint
    packed bitfield `pb₂` (`PackedBits.disjoint pb₁ pb₂ = true`) in the same 256-bit storage
    word completely unchanged! -/
theorem packedWriteWord_disjoint_read
    (cur val : Word) {pb₁ pb₂ : PackedBits}
    (hValid₁ : Denote.packedBitsValid pb₁ = true)
    (hValid₂ : Denote.packedBitsValid pb₂ = true)
    (hDisj : PackedBits.disjoint pb₁ pb₂ = true) :
    packedReadWord (packedWriteWord cur val (some pb₁)) (some pb₂) =
      packedReadWord cur (some pb₂) := by
  unfold PackedBits.disjoint at hDisj
  rw [decide_eq_true_eq] at hDisj
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_packedReadWord (packedWriteWord cur val (some pb₁)) hValid₂ j,
    testBit_packedReadWord cur hValid₂ j]
  by_cases hj : j < pb₂.width
  · have hOut : ¬ (pb₁.offset ≤ pb₂.offset + j ∧ pb₂.offset + j < pb₁.offset + pb₁.width) := by
      omega
    rw [testBit_packedWriteWord cur val hValid₁ (pb₂.offset + j), if_neg hOut]
  · simp [hj]

/-- **Packed write-then-read roundtrip**: reading back the same packed bitfield `pb` after
    `packedWriteWord cur val (some pb)` yields `val` masked to `pb.width` bits. -/
theorem packedWriteWord_same_read
    (cur val : Word) {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) :
    packedReadWord (packedWriteWord cur val (some pb)) (some pb) =
      val.bitAnd (Word.ofNatModulo (Denote.packedMaskNat pb)) := by
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, hWidthLe, _, _⟩
  have hMaskEq : Denote.packedMaskNat pb = 2 ^ pb.width - 1 :=
    packedMaskNat_eq_two_pow_sub_one hWidthLe
  have hMaskLtMod : 2 ^ pb.width - 1 < wordModulus := by
    rw [← hMaskEq]; exact packedMaskNat_lt_modulus pb
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_packedReadWord (packedWriteWord cur val (some pb)) hValid j]
  have hRhsVal : (val.bitAnd (Word.ofNatModulo (Denote.packedMaskNat pb))).val =
      val.val &&& (2 ^ pb.width - 1) := by
    have hAndLt : val.val &&& (2 ^ pb.width - 1) < wordModulus :=
      Nat.lt_of_le_of_lt Nat.and_le_right hMaskLtMod
    change (val.val &&& (Denote.packedMaskNat pb % wordModulus)) % wordModulus = _
    rw [hMaskEq, Nat.mod_eq_of_lt hMaskLtMod, Nat.mod_eq_of_lt hAndLt]
  rw [hRhsVal, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < pb.width
  · have hIn : pb.offset ≤ pb.offset + j ∧ pb.offset + j < pb.offset + pb.width := by omega
    have hSub : pb.offset + j - pb.offset = j := by omega
    rw [decide_eq_true hj, Bool.true_and, Bool.and_true,
      testBit_packedWriteWord cur val hValid (pb.offset + j), if_pos hIn, hSub]
  · simp [hj]

/-- Overwriting the same packed bitfield `pb` twice discards the earlier write. -/
theorem packedWriteWord_overwrite_same
    (cur val₁ val₂ : Word) {pb : PackedBits}
    (hValid : Denote.packedBitsValid pb = true) :
    packedWriteWord (packedWriteWord cur val₁ (some pb)) val₂ (some pb) =
      packedWriteWord cur val₂ (some pb) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packedWriteWord (packedWriteWord cur val₁ (some pb)) val₂ hValid i,
    testBit_packedWriteWord cur val₂ hValid i]
  by_cases hIn : pb.offset ≤ i ∧ i < pb.offset + pb.width
  · simp [hIn]
  · rw [if_neg hIn, if_neg hIn, testBit_packedWriteWord cur val₁ hValid i, if_neg hIn]

/-- Writing two disjoint packed bitfields `pb₁` and `pb₂` in the same storage word commutes. -/
theorem packedWriteWord_comm_disjoint
    (cur val₁ val₂ : Word) {pb₁ pb₂ : PackedBits}
    (hValid₁ : Denote.packedBitsValid pb₁ = true)
    (hValid₂ : Denote.packedBitsValid pb₂ = true)
    (hDisj : PackedBits.disjoint pb₁ pb₂ = true) :
    packedWriteWord (packedWriteWord cur val₁ (some pb₁)) val₂ (some pb₂) =
      packedWriteWord (packedWriteWord cur val₂ (some pb₂)) val₁ (some pb₁) := by
  unfold PackedBits.disjoint at hDisj
  rw [decide_eq_true_eq] at hDisj
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packedWriteWord (packedWriteWord cur val₁ (some pb₁)) val₂ hValid₂ i,
    testBit_packedWriteWord (packedWriteWord cur val₂ (some pb₂)) val₁ hValid₁ i]
  by_cases hIn₁ : pb₁.offset ≤ i ∧ i < pb₁.offset + pb₁.width
  · have hNotIn₂ : ¬ (pb₂.offset ≤ i ∧ i < pb₂.offset + pb₂.width) := by omega
    rw [if_neg hNotIn₂, if_pos hIn₁, testBit_packedWriteWord cur val₁ hValid₁ i, if_pos hIn₁]
  · by_cases hIn₂ : pb₂.offset ≤ i ∧ i < pb₂.offset + pb₂.width
    · rw [if_pos hIn₂, if_neg hIn₁, testBit_packedWriteWord cur val₂ hValid₂ i, if_pos hIn₂]
    · rw [if_neg hIn₂, if_neg hIn₁,
        testBit_packedWriteWord cur val₁ hValid₁ i, if_neg hIn₁,
        testBit_packedWriteWord cur val₂ hValid₂ i, if_neg hIn₂]

/-! ## 5. Direct Named Storage Fields (`Expr.storage` / `Stmt.setStorage` / `Expr.mappingUint`) -/

theorem findFieldWriteSlots_of_findFieldWithResolvedSlot
    {fields : List Field} {fieldName : String} {field : Field} {slot : Nat}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slot)) :
    findFieldWriteSlots fields fieldName = some (slot :: field.aliasSlots) := by
  rw [findFieldWithResolvedSlot_eq_CopyFrom] at hFind
  rw [findFieldWriteSlots_eq_CopyFrom]
  suffices ∀ (flds : List Field) (idx : Nat),
      findFieldWithResolvedSlotCopyFrom flds idx fieldName = some (field, slot) →
      findFieldWriteSlotsCopyFrom flds idx fieldName = some (slot :: field.aliasSlots) from
    this fields 0 hFind
  intro flds idx h
  induction flds generalizing idx with
  | nil => simp [findFieldWithResolvedSlotCopyFrom] at h
  | cons hd tl ih =>
      simp only [findFieldWithResolvedSlotCopyFrom] at h
      simp only [findFieldWriteSlotsCopyFrom]
      by_cases hEq : hd.name == fieldName
      · rw [if_pos hEq] at h ⊢
        injection h with hPair
        injection hPair with hF hS
        subst hF hS
        rfl
      · rw [if_neg hEq] at h ⊢
        exact ih (idx + 1) h

/-- Top-level unpacked named storage read: `SolExpr.storageRead (.topSlot slotConst ty) none ty`
    refines `Expr.storage fieldName`. -/
theorem directStorageRead_unpacked_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst : Word} (ty : SolType)
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hUnpacked : field.packedBits = none)
    (hClean : ty.clean (sState.exec.sload slotConst) = sState.exec.sload slotConst := by simp) :
    evalExpr fuel c oracle assumed sState (.storageRead (.topSlot slotConst ty) none ty) =
      .ok [sState.exec.sload slotConst] sState ∧
    Denote.evalExpr oracle fields dState (.storage fieldName) =
      some (sState.exec.sload slotConst).val := by
  refine ⟨by rw [evalExpr_storageRead, evalExpr_topSlot]; simp [hClean], ?_⟩
  have hDef : Denote.evalExpr oracle fields dState (.storage fieldName) =
      (match findFieldWithResolvedSlot fields fieldName with
      | some (field, slot) =>
          let rawWord := (Denote.readFieldWord dState.world field slot).val
          match field.packedBits with
          | none => some rawWord
          | some packed =>
              some (Verity.Core.Uint256.and
                (Verity.Core.Uint256.shr packed.offset rawWord)
                (Denote.packedMaskNat packed)).val
      | none => none) := rfl
  rw [hDef, hFind]
  simp [Denote.readFieldWord, hPersistent, hUnpacked,
    SolcoreBridge.Word.wordNormalize_val, hRef.storage_eq slotConst]

/-- Top-level packed named storage read: `SolExpr.storageRead (.topSlot slotConst ty) (some pb) ty`
    refines `Expr.storage fieldName` when `field.packedBits = some pb`. -/
theorem directStorageRead_packed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst : Word} {pb : PackedBits} (ty : SolType)
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hPacked : field.packedBits = some pb)
    (hValid : Denote.packedBitsValid pb = true)
    (hClean : ty.clean (packedReadWord (sState.exec.sload slotConst) (some pb)) =
      packedReadWord (sState.exec.sload slotConst) (some pb)) :
    let extracted := packedReadWord (sState.exec.sload slotConst) (some pb)
    evalExpr fuel c oracle assumed sState (.storageRead (.topSlot slotConst ty) (some pb) ty) =
      .ok [extracted] sState ∧
    Denote.evalExpr oracle fields dState (.storage fieldName) = some extracted.val := by
  dsimp only
  rcases (packedBitsValid_iff pb).mp hValid with ⟨_, _, hOffLt256, _⟩
  refine ⟨by rw [evalExpr_storageRead, evalExpr_topSlot]; simp [hClean], ?_⟩
  have hDef : Denote.evalExpr oracle fields dState (.storage fieldName) =
      (match findFieldWithResolvedSlot fields fieldName with
      | some (field, slot) =>
          let rawWord := (Denote.readFieldWord dState.world field slot).val
          match field.packedBits with
          | none => some rawWord
          | some packed =>
              some (Verity.Core.Uint256.and
                (Verity.Core.Uint256.shr packed.offset rawWord)
                (Denote.packedMaskNat packed)).val
      | none => none) := rfl
  rw [hDef, hFind]
  simp only [Denote.readFieldWord, hPersistent, Bool.false_eq_true, ↓reduceIte,
    hPacked, SolcoreBridge.Word.wordNormalize_val, ← hRef.storage_eq slotConst]
  congr 1
  exact (packedReadWord_val_eq_uint256 (sState.exec.sload slotConst) pb
    (Nat.lt_trans hOffLt256 (by decide))).symm

/-- Top-level unpacked named storage write: `SolStmt.storageWrite (.topSlot slotConst ty) none ty rhs`
    refines `Stmt.setStorage fieldName vValExpr`, preserving `SolStateRefinesDenote`. -/
theorem directStorageWrite_unpacked_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst valWord : Word} {ty : SolType}
    {rhs : SolExpr} {vValExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hUnpacked : field.packedBits = none)
    (hNoAlias : field.aliasSlots = [])
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hValVer : Denote.evalExpr oracle fields dState1 vValExpr = some (ty.clean valWord).val) :
    evalStmt fuel c oracle assumed innerBody sState
      (.storageWrite (.topSlot slotConst ty) none ty rhs) =
      .cont { sState1 with exec := sState1.exec.sstore slotConst (ty.clean valWord) } ∧
    (∃ dState',
      Denote.execStmt oracle fields dState1 (.setStorage fieldName vValExpr) = .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState1 with exec := sState1.exec.sstore slotConst (ty.clean valWord) }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState1.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.topSlot slotConst ty) none ty rhs))
      (Denote.execStmt oracle fields dState1 (.setStorage fieldName vValExpr)) := by
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.topSlot slotConst ty) none ty rhs) =
      .cont { sState1 with exec := sState1.exec.sstore slotConst (ty.clean valWord) } := by
    rw [evalStmt_storageWrite, hRhsSol]; dsimp only
    rw [evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]; rfl
  have hWriteSlots := findFieldWriteSlots_of_findFieldWithResolvedSlot hFind
  rw [hNoAlias] at hWriteSlots
  have hExec :
      Denote.execStmt oracle fields dState1 (.setStorage fieldName vValExpr) =
        .continue { dState1 with
          world := Denote.writeUintSlots dState1.world [slotConst.val] (ty.clean valWord).val } := by
    unfold Denote.execStmt Denote.writeUintFieldSlots
    simp [hWriteSlots, hValVer, hFind, hUnpacked, hPersistent]
  have hRef' := sstore_preserves_refines hRef slotConst (ty.clean valWord)
  refine ⟨hSol, ⟨_, hExec, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨_, hExec, hRef'⟩

/-- Top-level packed named storage write: `SolStmt.storageWrite (.topSlot slotConst ty) (some pb) ty rhs`
    refines `Stmt.setStorage fieldName vValExpr` when `field.packedBits = some pb`,
    preserving `SolStateRefinesDenote`! -/
theorem directStorageWrite_packed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst valWord : Word} {pb : PackedBits} {ty : SolType}
    {rhs : SolExpr} {vValExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hPacked : field.packedBits = some pb)
    (hNoAlias : field.aliasSlots = [])
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hValVer : Denote.evalExpr oracle fields dState1 vValExpr = some (ty.clean valWord).val) :
    let updatedWord := packedWriteWord (sState1.exec.sload slotConst) (ty.clean valWord) (some pb)
    evalStmt fuel c oracle assumed innerBody sState
      (.storageWrite (.topSlot slotConst ty) (some pb) ty rhs) =
      .cont { sState1 with exec := sState1.exec.sstore slotConst updatedWord } ∧
    ∃ dState',
      Denote.execStmt oracle fields dState1 (.setStorage fieldName vValExpr) = .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState1 with exec := sState1.exec.sstore slotConst updatedWord }
        dState' initialWorld := by
  dsimp only
  let updatedWord := packedWriteWord (sState1.exec.sload slotConst) (ty.clean valWord) (some pb)
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.topSlot slotConst ty) (some pb) ty rhs) =
      .cont { sState1 with exec := sState1.exec.sstore slotConst updatedWord } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]
  have hWriteSlots := findFieldWriteSlots_of_findFieldWithResolvedSlot hFind
  rw [hNoAlias] at hWriteSlots
  let fMod : Verity.Core.Uint256 → Verity.Core.Uint256 :=
    fun current => Denote.packedWordWrite current.val (ty.clean valWord).val pb
  have hExec :
      Denote.execStmt oracle fields dState1 (.setStorage fieldName vValExpr) =
        .continue { dState1 with
          world := dState1.world.modifyPhysicalSlots [slotConst.val] fMod } := by
    unfold Denote.execStmt Denote.writeUintFieldSlots
    simp [hWriteSlots, hValVer, hFind, hPacked, hPersistent, SolcoreBridge.Word.wordNormalize_val, fMod]
  refine ⟨hSol, { dState1 with world := dState1.world.modifyPhysicalSlots [slotConst.val] fMod }, hExec, ?_⟩
  refine
    { storage_eq := fun candidate => ?_
      transient_eq := hRef.transient_eq
      locals_eq := hRef.locals_eq
      journal_len_eq := hRef.journal_len_eq
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  by_cases hEq : candidate = slotConst
  · subst hEq
    have hCurEq : (dState1.world.storageWords (.slot candidate.val)).val =
        (sState1.exec.sload candidate).val :=
      (hRef.storage_eq candidate).symm
    dsimp only [updatedWord]
    simp only [SolcoreExecState.sload_sstore_same, Verity.ContractState.readSlot,
      Verity.ContractState.storage, Verity.ContractState.modifyPhysicalSlots,
      List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, fMod, hCurEq,
      packedWriteWord_some_val, Verity.Core.Uint256.coe_ofNat,
      Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
      Nat.mod_eq_of_lt (packedWordWrite_lt_modulus _ _ pb)]
  · have hValNe : candidate.val ≠ slotConst.val := fun h => hEq (Fin.ext h)
    rw [SolcoreExecState.sload_sstore_other _ _ hEq]
    simpa [Verity.ContractState.readSlot, Verity.ContractState.storage,
      Verity.ContractState.modifyPhysicalSlots, hValNe, Ne.symm hValNe] using
      hRef.storage_eq candidate

/-- Top-level `Expr.mappingUint fieldName vKeyExpr` refines
    `SolExpr.storageRead (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy`. -/
theorem directMappingUintRead_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst keyWord : Word} (mapTy keyTy valTy : SolType)
    {keySol : SolExpr} {vKeyExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hKeySol : (evalExpr fuel c oracle assumed sState keySol).toOne = .ok keyWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hKeyVer : Denote.evalExpr oracle fields dState1 vKeyExpr = some keyWord.val)
    (hClean :
      valTy.clean (sState1.exec.sload (Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val))) =
        sState1.exec.sload (Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)) := by simp) :
    let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
    evalExpr fuel c oracle assumed sState
      (.storageRead (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy) =
      .ok [sState1.exec.sload hashedSlot] sState1 ∧
    Denote.evalExpr oracle fields dState1 (.mappingUint fieldName vKeyExpr) =
      some (sState1.exec.sload hashedSlot).val := by
  dsimp only
  let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
  have hMapSol :
      (evalExpr fuel c oracle assumed sState
        (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy)).toOne =
      .ok hashedSlot sState1 := by
    rw [evalExpr_mapIndex, evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]
    dsimp only
    rw [hKeySol]
    rfl
  refine ⟨by rw [evalExpr_storageRead, hMapSol]; dsimp only [packedReadWord, hashedSlot]; rw [hClean], ?_⟩
  have hDef : Denote.evalExpr oracle fields dState1 (.mappingUint fieldName vKeyExpr) =
      ((Denote.evalExpr oracle fields dState1 vKeyExpr).bind fun keyVal =>
        match findFieldWithResolvedSlot fields fieldName with
        | some (field, slot) =>
            some (Denote.readFieldWord dState1.world field (oracle.mappingSlot slot keyVal)).val
        | none => none) := rfl
  have hNormEq : Denote.wordNormalize (oracle.mappingSlot slotConst.val keyWord.val) =
      hashedSlot.val := rfl
  rw [hDef, hKeyVer]
  dsimp only [Option.bind]
  rw [hFind]
  dsimp only
  unfold Denote.readFieldWord
  rw [if_neg (by simp [hPersistent]), hNormEq, ← hRef.storage_eq hashedSlot]

/-- Top-level `Expr.mapping fieldName vKeyExpr` (address-keyed mapping) refines
    `SolExpr.storageRead (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy`. -/
theorem directMappingRead_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 : SolState} {dState1 : DenoteState} {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst keyWord : Word} (mapTy keyTy valTy : SolType)
    {keySol : SolExpr} {vKeyExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hKeySol : (evalExpr fuel c oracle assumed sState keySol).toOne = .ok keyWord sState1)
    (hRef : SolStateRefinesDenote localMap errors sState1 dState1 initialWorld)
    (hKeyVer : Denote.evalExpr oracle fields dState1 vKeyExpr = some keyWord.val)
    (hClean :
      valTy.clean (sState1.exec.sload (Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val))) =
        sState1.exec.sload (Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)) := by simp) :
    let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
    evalExpr fuel c oracle assumed sState
      (.storageRead (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy) =
      .ok [sState1.exec.sload hashedSlot] sState1 ∧
    Denote.evalExpr oracle fields dState1 (.mapping fieldName vKeyExpr) =
      some (sState1.exec.sload hashedSlot).val := by
  have hEq :
      Denote.evalExpr oracle fields dState1 (.mapping fieldName vKeyExpr) =
        Denote.evalExpr oracle fields dState1 (.mappingUint fieldName vKeyExpr) := rfl
  rw [hEq]
  exact directMappingUintRead_refines mapTy keyTy valTy hFind hPersistent hKeySol hRef hKeyVer hClean

/-- Top-level `Stmt.setMappingUint fieldName vKeyExpr vValExpr` refines
    `SolStmt.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs`,
    preserving `SolStateRefinesDenote`! -/
theorem directMappingUintWrite_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState} {dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst keyWord valWord : Word} (mapTy keyTy valTy : SolType)
    {keySol rhs : SolExpr} {vKeyExpr vValExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hNoAlias : field.aliasSlots = [])
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hKeySol : (evalExpr fuel c oracle assumed sState1 keySol).toOne = .ok keyWord sState2)
    (hRef : SolStateRefinesDenote localMap errors sState2 dState2 initialWorld)
    (hKeyVer : Denote.evalExpr oracle fields dState2 vKeyExpr = some keyWord.val)
    (hValVer : Denote.evalExpr oracle fields dState2 vValExpr = some (valTy.clean valWord).val) :
    let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
    evalStmt fuel c oracle assumed innerBody sState
      (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs) =
      .cont { sState2 with exec := sState2.exec.sstore hashedSlot (valTy.clean valWord) } ∧
    (∃ dState',
      Denote.execStmt oracle fields dState2 (.setMappingUint fieldName vKeyExpr vValExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore hashedSlot (valTy.clean valWord) }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState2.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs))
      (Denote.execStmt oracle fields dState2 (.setMappingUint fieldName vKeyExpr vValExpr)) := by
  dsimp only
  let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
  let cleanVal := valTy.clean valWord
  have hMapSol :
      (evalExpr fuel c oracle assumed sState1
        (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy)).toOne =
      .ok hashedSlot sState2 := by
    rw [evalExpr_mapIndex, evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]
    dsimp only
    rw [hKeySol]
    rfl
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs) =
      .cont { sState2 with exec := sState2.exec.sstore hashedSlot cleanVal } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [hMapSol]
    rfl
  have hWriteSlots := findFieldWriteSlots_of_findFieldWithResolvedSlot hFind
  rw [hNoAlias] at hWriteSlots
  let newWorld :=
    Denote.writeUintKeyedMappingSlots oracle dState2.world [slotConst.val] keyWord.val cleanVal.val
  have hExec :
      Denote.execStmt oracle fields dState2 (.setMappingUint fieldName vKeyExpr vValExpr) =
        .continue { dState2 with world := newWorld } := by
    unfold Denote.execStmt Denote.writeUintKeyedMappingFieldSlots Denote.fieldIsTransient
    simp [hWriteSlots, hKeyVer, hValVer, hFind, hPersistent, newWorld, cleanVal]
  have hRef' :
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore hashedSlot cleanVal }
        { dState2 with world := newWorld }
        initialWorld := by
    refine
      { storage_eq := fun candidate => ?_
        transient_eq := fun candidate => ?_
        locals_eq := hRef.locals_eq
        journal_len_eq := hRef.journal_len_eq
        checkpoint_storage_eq := hRef.checkpoint_storage_eq
        checkpoint_transient_eq := hRef.checkpoint_transient_eq
        checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
        txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        errors_eq := hRef.errors_eq }
    · have hReadNew :
          (newWorld.readSlot candidate.val).val =
            Denote.storeMappingEntryNat oracle (Denote.storageNatView dState2.world)
              slotConst.val keyWord.val cleanVal.val candidate.val := by
        dsimp [newWorld, Denote.writeUintKeyedMappingSlots]
        simp only [Verity.ContractState.readSlot, Verity.ContractState.storage_writeMapUint,
          Verity.ContractState.withStorageChannel, Verity.ContractState.storage_set_storageWords,
          Verity.ContractState.withStorageWords, SolcoreBridge.Word.wordNormalize_val]
        unfold Denote.storeMappingEntryNat Denote.storageNatView
        by_cases hHit : candidate.val = Denote.wordNormalize (oracle.mappingSlot slotConst.val keyWord.val)
        · simp [hHit, SolcoreBridge.Word.wordNormalize_val]
        · simp [hHit, SolcoreBridge.Word.wordNormalize_val]
      rw [hReadNew]
      unfold Denote.storeMappingEntryNat Denote.storageNatView
      have hTargetVal : Denote.wordNormalize (oracle.mappingSlot slotConst.val keyWord.val) =
          hashedSlot.val := rfl
      rw [hTargetVal]
      by_cases hEq : candidate = hashedSlot
      · subst hEq
        simp [SolcoreExecState.sload_sstore_same, SolcoreBridge.Word.wordNormalize_val]
      · have hValNe : candidate.val ≠ hashedSlot.val := fun h => hEq (Fin.ext h)
        rw [SolcoreExecState.sload_sstore_other _ _ hEq, if_neg hValNe,
          SolcoreBridge.Word.wordNormalize_val]
        exact hRef.storage_eq candidate
    · change (sState2.exec.tload candidate).val = (newWorld.readTransient candidate.val).val
      dsimp [newWorld, Denote.writeUintKeyedMappingSlots]
      simpa [Verity.ContractState.readTransient, Verity.ContractState.transientStorage,
        Verity.ContractState.writeMapUint, Verity.ContractState.withStorageChannel,
        Verity.ContractState.withStorageWords] using hRef.transient_eq candidate
  refine ⟨hSol, ⟨{ dState2 with world := newWorld }, hExec, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨{ dState2 with world := newWorld }, hExec, hRef'⟩

/-- Top-level `Stmt.setMapping fieldName vKeyExpr vValExpr` (address-keyed mapping) refines
    `SolStmt.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs`,
    preserving `SolStateRefinesDenote`. -/
theorem directMappingWrite_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (innerBody : Option (List SolStmt))
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState sState1 sState2 : SolState} {dState2 : DenoteState}
    {initialWorld : Verity.ContractState}
    {fields : List Field} {fieldName : String} {field : Field}
    {slotConst keyWord valWord : Word} (mapTy keyTy valTy : SolType)
    {keySol rhs : SolExpr} {vKeyExpr vValExpr : Compiler.CompilationModel.Expr}
    (hFind : findFieldWithResolvedSlot fields fieldName = some (field, slotConst.val))
    (hPersistent : field.isTransient = false)
    (hNoAlias : field.aliasSlots = [])
    (hRhsSol : (evalExpr fuel c oracle assumed sState rhs).toOne = .ok valWord sState1)
    (hKeySol : (evalExpr fuel c oracle assumed sState1 keySol).toOne = .ok keyWord sState2)
    (hRef : SolStateRefinesDenote localMap errors sState2 dState2 initialWorld)
    (hKeyVer : Denote.evalExpr oracle fields dState2 vKeyExpr = some keyWord.val)
    (hValVer : Denote.evalExpr oracle fields dState2 vValExpr = some (valTy.clean valWord).val) :
    let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
    evalStmt fuel c oracle assumed innerBody sState
      (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs) =
      .cont { sState2 with exec := sState2.exec.sstore hashedSlot (valTy.clean valWord) } ∧
    (∃ dState',
      Denote.execStmt oracle fields dState2 (.setMapping fieldName vKeyExpr vValExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore hashedSlot (valTy.clean valWord) }
        dState' initialWorld) ∧
    SolOutcomeRefinesStmtOutcome sState2.exec.contractAddress localMap errors initialWorld
      (evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs))
      (Denote.execStmt oracle fields dState2 (.setMapping fieldName vKeyExpr vValExpr)) := by
  dsimp only
  let hashedSlot := Word.ofNatModulo (oracle.mappingSlot slotConst.val keyWord.val)
  let cleanVal := valTy.clean valWord
  have hMapSol :
      (evalExpr fuel c oracle assumed sState1
        (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy)).toOne =
      .ok hashedSlot sState2 := by
    rw [evalExpr_mapIndex, evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]
    dsimp only
    rw [hKeySol]
    rfl
  have hSol :
      evalStmt fuel c oracle assumed innerBody sState
        (.storageWrite (.mapIndex (.topSlot slotConst mapTy) keySol keyTy valTy) none valTy rhs) =
      .cont { sState2 with exec := sState2.exec.sstore hashedSlot cleanVal } := by
    rw [evalStmt_storageWrite, hRhsSol]
    dsimp only
    rw [hMapSol]
    rfl
  have hWriteSlots := findFieldWriteSlots_of_findFieldWithResolvedSlot hFind
  rw [hNoAlias] at hWriteSlots
  let newWorld :=
    Denote.writeAddressKeyedMappingSlots oracle dState2.world [slotConst.val] keyWord.val cleanVal.val
  have hExec :
      Denote.execStmt oracle fields dState2 (.setMapping fieldName vKeyExpr vValExpr) =
        .continue { dState2 with world := newWorld } := by
    unfold Denote.execStmt Denote.writeAddressKeyedMappingFieldSlots Denote.fieldIsTransient
    simp [hWriteSlots, hKeyVer, hValVer, hFind, hPersistent, newWorld, cleanVal]
  have hRef' :
      SolStateRefinesDenote localMap errors
        { sState2 with exec := sState2.exec.sstore hashedSlot cleanVal }
        { dState2 with world := newWorld }
        initialWorld := by
    refine
      { storage_eq := fun candidate => ?_
        transient_eq := fun candidate => ?_
        locals_eq := hRef.locals_eq
        journal_len_eq := hRef.journal_len_eq
        checkpoint_storage_eq := hRef.checkpoint_storage_eq
        checkpoint_transient_eq := hRef.checkpoint_transient_eq
        checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
        txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        errors_eq := hRef.errors_eq }
    · have hReadNew :
          (newWorld.readSlot candidate.val).val =
            Denote.storeMappingEntryNat oracle (Denote.storageNatView dState2.world)
              slotConst.val keyWord.val cleanVal.val candidate.val := by
        dsimp [newWorld, Denote.writeAddressKeyedMappingSlots]
        simp only [Verity.ContractState.readSlot, Verity.ContractState.writeMap,
          Verity.ContractState.storage_set_storageWords,
          Verity.ContractState.withStorageChannel,
          Verity.ContractState.withStorageWords, SolcoreBridge.Word.wordNormalize_val,
          beq_eq_false_iff_ne.mpr (Verity.StorageKey.slot_ne_map _ _ _),
          Bool.false_eq_true, ↓reduceIte]
        unfold Denote.storeMappingEntryNat Denote.storageNatView
        by_cases hHit : candidate.val = Denote.wordNormalize (oracle.mappingSlot slotConst.val keyWord.val)
        · simp [hHit, SolcoreBridge.Word.wordNormalize_val]
        · simp [hHit, SolcoreBridge.Word.wordNormalize_val]
      rw [hReadNew]
      unfold Denote.storeMappingEntryNat Denote.storageNatView
      have hTargetVal : Denote.wordNormalize (oracle.mappingSlot slotConst.val keyWord.val) =
          hashedSlot.val := rfl
      rw [hTargetVal]
      by_cases hEq : candidate = hashedSlot
      · subst hEq
        simp [SolcoreExecState.sload_sstore_same, SolcoreBridge.Word.wordNormalize_val]
      · have hValNe : candidate.val ≠ hashedSlot.val := fun h => hEq (Fin.ext h)
        rw [SolcoreExecState.sload_sstore_other _ _ hEq, if_neg hValNe,
          SolcoreBridge.Word.wordNormalize_val]
        exact hRef.storage_eq candidate
    · change (sState2.exec.tload candidate).val = (newWorld.readTransient candidate.val).val
      dsimp [newWorld, Denote.writeAddressKeyedMappingSlots]
      simpa [Verity.ContractState.readTransient, Verity.ContractState.transientStorage,
        Verity.ContractState.writeMap, Verity.ContractState.withStorageChannel,
        Verity.ContractState.withStorageWords] using hRef.transient_eq candidate
  refine ⟨hSol, ⟨{ dState2 with world := newWorld }, hExec, hRef'⟩, ?_⟩
  rw [hSol]
  exact ⟨{ dState2 with world := newWorld }, hExec, hRef'⟩

end Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout
