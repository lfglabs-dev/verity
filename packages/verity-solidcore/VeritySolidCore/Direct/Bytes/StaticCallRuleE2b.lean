import VeritySolidCore.Direct.Bytes.StaticCallRuleE2

/-!
# Rule E2b: Bounded staticcall return variants (`StaticCallRuleE2b`)

Generalizes Rule E2 (`StaticCallRuleE2`) to bounded scalar return types:
- `bool`: model `ite (gt r 1) [revertEmpty] []` vs SolidCore `Ty.bool` + `AbiCleanup.none`
- `address`: model `ite (lt r 2^160) [] [revertEmpty]` vs SolidCore `Ty.address` + `AbiCleanup.none`
- `uintN n` (`0 < n < 256`, e.g. `uint8` for `oracle.decimals()`):
  model `ite (lt r 2^n) [] [revertEmpty]` vs SolidCore `Ty.uint256` + `AbiCleanup.uint n`
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld CallResponse)

set_option autoImplicit false

/-- Bounded staticcall return kind (for non-256-bit scalar returns). -/
inductive StaticRetKind where
  | bool
  | address
  | uintN (bits : Nat)
  deriving Repr, BEq

def StaticRetKind.bits : StaticRetKind → Nat
  | .bool => 1
  | .address => 160
  | .uintN n => n

def StaticRetKind.ok (k : StaticRetKind) : Bool :=
  match k with
  | .bool | .address => true
  | .uintN n => decide (0 < n ∧ n < 256)

def StaticRetKind.ty : StaticRetKind → Ty
  | .bool => .bool
  | .address => .address
  | .uintN _ => .uint256

def StaticRetKind.cleanup : StaticRetKind → AbiCleanup
  | .bool | .address => .none
  | .uintN n => .uint n

def StaticRetKind.hoistBody (hoistVar extVar : String) : StaticRetKind → CStmt
  | .bool | .address => .assign (.var hoistVar) (.var extVar)
  | .uintN n => .assign (.var hoistVar) (.castOp .uintCleanup n (.var extVar))

def StaticRetKind.mGuard (r : String) : StaticRetKind → MStmt
  | .bool => .ite (.gt (.localVar r) (.literal 1)) [.revertEmpty] []
  | .address => .ite (.lt (.localVar r) (.literal (2 ^ 160))) [] [.revertEmpty]
  | .uintN n => .ite (.lt (.localVar r) (.literal (2 ^ n))) [] [.revertEmpty]

def staticCallStmtK (k : StaticRetKind) (hoistVar extVar : String) (sel : Nat) (targetC : CExpr)
    (argTys : List Ty) (argCs : List CExpr) : CStmt :=
  .tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] argTys argCs)
    (.word 0) none false false [⟨extVar, k.ty, false⟩] [k.cleanup] (k.hoistBody hoistVar extVar) []

/-! ## Helper 1: Cleanup-failure rule for `tryExternalCall` -/

theorem stmtEvalsA_tryExternalCall_cleanupFail {ans : Answerer} {table : FunctionTable}
    {ctx : Context} {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : CExpr} {target : Word} {cv : Value} {cd : List Byte}
    {checkCode : Bool} {returns : List BindingDecl} {cleanups : List AbiCleanup}
    {successBody : CStmt} {catches : List TryCatchClause} {vals : List Value}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word 0, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true)
    (hsucc : (ans (scCallQuery ctx rt₃ kind target cd)).success = true)
    (hdec : abiDecodeValuesExcept? (returns.map BindingDecl.ty)
      ((byteArrayToBytes (ans (scCallQuery ctx rt₃ kind target cd)).returnData).map normByte) = .ok vals)
    (hclean : AbiCleanups.acceptOrUnspecified cleanups vals = false) :
    let resp := ans (scCallQuery ctx rt₃ kind target cd)
    let rt' := ({ rt₃ with state := adoptWorld resp.postWorld ctx rt₃.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp kind target cd 0 none)))
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false checkCode
        returns cleanups successBody catches)
      (.reverted rt' RevertData.empty) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  have hsd : (selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) = false := by
    rcases hns with h | h <;> simp [h]
  have hguard : ((selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) &&
      ctx.construction || !(selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) &&
      checkCode && !rt₃.state.envAccountHasCode ctx target) = false := by
    rw [hsd]; rcases hcode with h | h <;> simp [h]
  have hsdEmit : selfDispatchCall ctx rt₃.state kind target cd 0 none =
      emitLowLevelCall ctx rt₃.state kind target cd 0 none := by
    unfold selfDispatchCall; rcases hns with h | h <;> simp [h]
  have hnz : SolidCore.Solidity.Shared.norm 0 = 0 := by decide
  simp only [hT, hV, hC, hcd, Value.expectWord, htn, hnz, hguard, Bool.false_eq_true, if_false,
    hsdEmit, emitLowLevelCall]
  change runAns ans (EvmCompiler.Simulation.Interaction.request
    (scCallQuery ctx rt₃ kind target cd) _ >>= _) = _
  rw [runAns_bind]; simp only [runAns]
  simp only [decodeCallResponse_success, decodeCallResponse_output, hsucc, if_true, hdec, hclean,
    Bool.false_eq_true, if_false]
  rfl

/-! ## Helper 2: ABI decoding for `Ty.bool` and `Ty.address` -/

theorem abiDecode_bool_short (bs : List Byte) (h : bs.length < 32) :
    abiDecodeValuesExcept? [Ty.bool] bs = .error RevertData.empty := by
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeOpt, SolidCore.Solidity.Source.wordBytes, h, bind, Except.bind]

private theorem wordEq_bool_decide (x : Nat) (hx : x < 2 ^ 256) :
    (wordEq x 0 || wordEq x 1) = decide (x < 2) := by
  simp only [wordEq, norm_of_lt hx, norm_of_lt (show 0 < 2 ^ 256 by decide),
    norm_of_lt (show 1 < 2 ^ 256 by decide)]
  by_cases h2 : x < 2
  · have h01 : x = 0 ∨ x = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  · simp [h2, show x ≠ 0 by omega, show x ≠ 1 by omega]

theorem abiDecode_bool_eq (bs : List Byte) (h : 32 ≤ bs.length) :
    let w := bytesToWordBE ((bs.take 32).map normByte)
    abiDecodeValuesExcept? [Ty.bool] bs =
      if w < 2 then .ok [Value.word w] else .error RevertData.empty := by
  intro w
  have hn : ¬ bs.length < 32 := by omega
  have hEq := wordEq_bool_decide w (VeritySolidCore.Core.norm_lt _)
  have hiff : (wordEq w 0 = true ∨ wordEq w 1 = true) ↔ w < 2 := by
    rw [← Bool.or_eq_true, hEq]; exact decide_eq_true_iff
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeValuesAux?, abiDecodeValueAt?,
    abiDecodeValueAtWithFuel?, Ty.abiDecodeFuel, readWord?, readBytes?, abiDecodeOpt,
    SolidCore.Solidity.Source.wordBytes, h, hn, bind, Except.bind, pure, Except.pure]
  have hmt : List.take 32 (List.map normByte bs) = (bs.take 32).map normByte := (List.map_take ..).symm
  simp only [hmt]
  dsimp only [w] at hiff ⊢
  by_cases h2 : bytesToWordBE ((bs.take 32).map normByte) < 2
  · rw [if_pos (hiff.mpr h2), if_pos h2]
  · rw [if_neg (fun hc => h2 (hiff.mp hc)), if_neg h2]

theorem abiDecode_address_short (bs : List Byte) (h : bs.length < 32) :
    abiDecodeValuesExcept? [Ty.address] bs = .error RevertData.empty := by
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeOpt, SolidCore.Solidity.Source.wordBytes, h, bind, Except.bind]

theorem abiDecode_address_eq (bs : List Byte) (h : 32 ≤ bs.length) :
    let w := bytesToWordBE ((bs.take 32).map normByte)
    abiDecodeValuesExcept? [Ty.address] bs =
      if w < 2 ^ 160 then .ok [Value.word w] else .error RevertData.empty := by
  intro w
  have hn : ¬ bs.length < 32 := by omega
  have hmt : List.take 32 (List.map normByte bs) = (bs.take 32).map normByte := (List.map_take ..).symm
  have hlt : w < 2 ^ 256 := VeritySolidCore.Core.norm_lt _
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeValuesAux?, abiDecodeValueAt?, abiDecodeValueAtWithFuel?, Ty.abiDecodeFuel,
    readWord?, readBytes?, abiDecodeOpt, SolidCore.Solidity.Source.wordBytes, h, hn,
    bind, Except.bind, pure, Except.pure, abiAddressFits]
  simp only [hmt]
  dsimp only [w] at hlt ⊢
  rw [norm_of_lt hlt]
  by_cases h160 : bytesToWordBE (List.map normByte (List.take 32 bs)) < 2 ^ 160
  · simp_all
  · simp_all [Nat.not_lt.mpr]

/-! ## Helper 3: Hoisted assignment for `StaticRetKind` -/

private theorem hoistAssignK_eval {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {st' : State} {ev : ExternalInteraction} {k : StaticRetKind} {hoistVar extVar : String} {w : Nat}
    (hk : k.ok = true) (hne : hoistVar ≠ extVar) (hw : w < 2 ^ k.bits) (hfr : rt.locals ≠ []) :
    let rt0 := rt.declareLocal hoistVar (.word 0)
    let rt1 := ({ rt0 with state := st' }.recordExternalInteraction ev)
    let rt2 := rt1.withFrame [(extVar, .word w)]
    let rtOut := ({ rt.declareLocal hoistVar (.word w) with state := st' }.recordExternalInteraction ev)
    StmtEvals table ctx rt2 (k.hoistBody hoistVar extVar) (.normal (rtOut.withFrame [(extVar, .word w)])) := by
  intro rt0 rt1 rt2 rtOut
  cases hloc : rt.locals with
  | nil => exact absurd hloc hfr
  | cons f fs =>
    have hne' : extVar ≠ hoistVar := hne.symm
    have hext : rt2.lookupLocal? extVar = some (.word w) := by
      simp [rt2, Runtime.withFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
    have hhoist : rt2.lookupLocal? hoistVar = some (.word 0) := by
      simp [rt2, rt1, rt0, Runtime.withFrame, Runtime.recordExternalInteraction,
        Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.declare,
        Frame.lookup?, hloc, hne']
    have hass : LocalEnv.assign? rt2.locals hoistVar (.word w) =
        some ((rtOut.withFrame [(extVar, .word w)]).locals) := by
      simp [rt2, rt1, rt0, rtOut, Runtime.withFrame, Runtime.recordExternalInteraction,
        Runtime.declareLocal, LocalEnv.assign?, LocalEnv.declare, Frame.assign?, hloc, hne']
    have hwR : (ResolvedLValue.local hoistVar).write ctx rt2 (.word w) =
        .ok (rtOut.withFrame [(extVar, .word w)]) := by
      have h := write_local_word (ctx := ctx) (rt := rt2) (x := hoistVar) (w₀ := 0) (w := w) hhoist hass
      simpa [rt2, rt1, rt0, rtOut, Runtime.withFrame, Runtime.recordExternalInteraction, Runtime.declareLocal, hloc] using h
    cases k with
    | bool | address =>
        refine ⟨1, ?_⟩
        rw [Stmt.eval]
        have hev := (exprEvals_var_word (ctx := ctx) hext).eval
        have hres := resolve_var (ctx := ctx) (by simp [Runtime.lookupStorageBase?, hhoist]) hhoist
        simp [StaticRetKind.hoistBody, LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?,
          hhoist, Runtime.lookupStorageBase?, hext, hev, hres, hwR, solidcore_simps]
    | uintN n =>
        have hn : 0 < n ∧ n < 256 := of_decide_eq_true hk
        exact stmtEvals_assign (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
          (by simp [LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?, hhoist])
          (exprEvals_uintCleanup (exprEvals_var_word hext) (uintCleanup_word_of_lt hn.1 (by omega) hw))
          (resolve_var (by simp [Runtime.lookupStorageBase?, hhoist]) hhoist) hwR

/-! ## Helper 4: Model-side guard execution -/

private theorem exec_mGuard_ok {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {r : String} {k : StaticRetKind} (hk : k.ok = true)
    (hlt : lookupValue d.bindings r < 2 ^ k.bits) :
    execStmt oracle fields d (k.mGuard r) = .continue d := by
  have hlt256 : lookupValue d.bindings r < 2 ^ 256 := by
    cases k with
    | bool => exact lt_trans hlt (by decide)
    | address => exact lt_trans hlt (by decide)
    | uintN n =>
        have hn : 0 < n ∧ n < 256 := of_decide_eq_true hk
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hn.2))
  cases k with
  | bool =>
      unfold StaticRetKind.mGuard execStmt
      rw [eval_gt (eval_localVar r) (eval_literal 1), wordNormalize_eq_of_lt (by decide)]
      simp only [StaticRetKind.bits] at hlt
      have : ¬ 1 < lookupValue d.bindings r := by omega
      simp [this, Denote.boolWord, execStmtList]
  | address =>
      unfold StaticRetKind.mGuard execStmt
      rw [eval_lt (eval_localVar r) (eval_literal (2 ^ 160)), wordNormalize_eq_of_lt (show 2 ^ 160 < 2 ^ 256 by decide)]
      simp only [StaticRetKind.bits] at hlt
      have h160 : (2 ^ 160 : Nat) = 1461501637330902918203684832716283019655932542976 := by decide
      rw [h160] at hlt
      simp [hlt, Denote.boolWord, execStmtList]
  | uintN n =>
      have hn : 0 < n ∧ n < 256 := of_decide_eq_true hk
      have h2n : 2 ^ n < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hn.2
      unfold StaticRetKind.mGuard execStmt
      rw [eval_lt (eval_localVar r) (eval_literal (2 ^ n)), wordNormalize_eq_of_lt h2n]
      simp only [StaticRetKind.bits] at hlt
      simp [hlt, Denote.boolWord, execStmtList]

private theorem exec_mGuard_fail {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {r : String} {k : StaticRetKind} (hk : k.ok = true)
    (hge : ¬ lookupValue d.bindings r < 2 ^ k.bits) :
    execStmt oracle fields d (k.mGuard r) = .revertWithData [] := by
  cases k with
  | bool =>
      unfold StaticRetKind.mGuard execStmt
      rw [eval_gt (eval_localVar r) (eval_literal 1), wordNormalize_eq_of_lt (by decide)]
      simp only [StaticRetKind.bits] at hge
      have hgt : 1 < lookupValue d.bindings r := by omega
      simp [hgt, Denote.boolWord, execStmtList, execStmt]
  | address =>
      unfold StaticRetKind.mGuard execStmt
      rw [eval_lt (eval_localVar r) (eval_literal (2 ^ 160)), wordNormalize_eq_of_lt (show 2 ^ 160 < 2 ^ 256 by decide)]
      simp only [StaticRetKind.bits] at hge
      have h160 : (2 ^ 160 : Nat) = 1461501637330902918203684832716283019655932542976 := by decide
      rw [h160] at hge
      simp [hge, Denote.boolWord, execStmtList, execStmt]
  | uintN n =>
      have hn : 0 < n ∧ n < 256 := of_decide_eq_true hk
      have h2n : 2 ^ n < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hn.2
      unfold StaticRetKind.mGuard execStmt
      rw [eval_lt (eval_localVar r) (eval_literal (2 ^ n)), wordNormalize_eq_of_lt h2n]
      simp only [StaticRetKind.bits] at hge
      simp [hge, Denote.boolWord, execStmtList, execStmt]

/-! ## Helper 5: Post-call `SRelE` with bounded `k.bits` -/

private theorem postStaticK_sRelE {X : DCtx} {A : Adv} {gas cap bump : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} {k : StaticRetKind} {r hoistVar : String} {sel : Nat}
    {vals : List Nat} {W : Verity.ContractState} {req : ByteExternalCall.Request}
    {cr : CallResponse} {ev : ExternalInteraction}
    (hR : SRelE X A gas cap S d0 d rt) (hW : W = preparedWorld d.world (d.world.memory 64).val sel bump vals)
    (hbLo : 96 ≤ bump) (hbCap : bump ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32) (hbHi : bump < 2 ^ 256)
    (hS : (A.respond req W).succeeded = true) (hwr' : WorldRel X.ctx.self ((A.respond req W).commit W) cr.postWorld)
    (hfk : FrameKept W ((A.respond req W).commit W)) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hAcc : A.accepts req W = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hLen32 : 32 ≤ (A.respond req W).returndata.length) (hfmpNone : S.fmp = none)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hBound : (abiWordAt (A.respond req W).returndata 0).val < 2 ^ k.bits) :
    let p := (d.world.memory 64).val
    let obs := ByteExternalCall.execute A req W
    let world := obs.world.copyPhysicalMemory (Denote.rawPhysicalByte obs.returndata) p 0 32
    let d' : DenoteState := { d with
      world := { world with rawReturndata := some obs.returndata },
      bindings := bindValue (bindValue d.bindings r 0) r (world.memory p).val,
      byteCallAccesses := d.byteCallAccesses ++ obs.touched }
    let rt' := ({ rt.declareLocal hoistVar (.word (abiWordAt obs.returndata 0).val) with
      state := adoptWorld cr.postWorld X.ctx rt.state }.recordExternalInteraction ev)
    SRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0 d' rt' := by
  intro p obs world d' rt'
  have hBase := postStatic_sRelE (ev := ev) hR hW hbLo hbCap hbHi hS hwr' hfk hEvA hTxA hAcc
    hrFresh hcFresh hLen32 hfmpNone hcb hsa
  have hword : (world.memory p).val = (abiWordAt obs.returndata 0).val :=
    copied_word_eq_abiWordAt obs.world obs.returndata p hLen32
  have hSRel' : SRel X (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0 d' rt' := by
    have h0 := hBase.srel
    refine ⟨h0.storage, fun l hl => ?_, h0.ptrs, h0.consts, h0.envs, h0.env, h0.ctxEnv, h0.errors,
      h0.frames, h0.refs, h0.fb, h0.imm, h0.logs, h0.fmp, h0.cleanBool, h0.smallArr⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hhead := h0.locals ⟨r, hoistVar, 256, false⟩ (List.mem_cons_self)
      exact ⟨hhead.1, by simp only [d', lookupValue_bindValue_eq, hword]; exact hBound⟩
    · exact h0.locals l (List.mem_cons_of_mem _ hl')
  exact ⟨hSRel', hBase.wf, hBase.wr, hBase.seedCode, hBase.adv, hBase.gasEq, hBase.coh, hBase.fmp⟩

/-! ## Helper 6: 4-way dispatch for `StaticRetKind` -/

private theorem staticWord_ok_dec_cl_bind {k : StaticRetKind} {extVar : String} {bs : List Byte}
    {rd : List UInt8} (hk : k.ok = true) (hL32 : 32 ≤ rd.length)
    (hBound : (abiWordAt rd 0).val < 2 ^ k.bits) (hOutEq : bs = rd.map UInt8.toNat) :
    abiDecodeValuesExcept? [k.ty] bs = .ok [.word (abiWordAt rd 0).val] ∧
    AbiCleanups.acceptOrUnspecified [k.cleanup] [.word (abiWordAt rd 0).val] = true ∧
    BindingDecl.bindArgs? [⟨extVar, k.ty, false⟩] [.word (abiWordAt rd 0).val] =
      some [(extVar, .word (abiWordAt rd 0).val)] := by
  have hlen : 32 ≤ (rd.map UInt8.toNat).length := by simpa using hL32
  refine ⟨?_, ?_, ?_⟩
  · rw [hOutEq]; cases k with
    | bool =>
        have hB2 : (abiWordAt rd 0).val < 2 := by simpa [StaticRetKind.bits] using hBound
        simp only [StaticRetKind.ty]; rw [abiDecode_bool_eq _ hlen, bytesToWordBE_eq_abiWordAt rd hL32, if_pos hB2]
    | address =>
        simp only [StaticRetKind.ty, StaticRetKind.bits] at hBound ⊢
        rw [abiDecode_address_eq _ hlen, bytesToWordBE_eq_abiWordAt rd hL32, if_pos hBound]
    | uintN _ =>
        simp only [StaticRetKind.ty]; rw [abiDecode_uint256_ok _ hlen, bytesToWordBE_eq_abiWordAt rd hL32]
  · cases k with
    | bool | address => simp [StaticRetKind.cleanup, AbiCleanups.acceptOrUnspecified, AbiCleanups.accept, AbiCleanup.accepts]
    | uintN n =>
        have hn : 0 < n ∧ n < 256 := of_decide_eq_true hk
        have hBn : (abiWordAt rd 0).val < 2 ^ n := by simpa [StaticRetKind.bits] using hBound
        simp [StaticRetKind.cleanup, AbiCleanups.acceptOrUnspecified, AbiCleanups.accept, AbiCleanup.accepts,
          norm_of_lt (abiWordAt_lt _), hn.1, Nat.le_of_lt hn.2, hBn]
  · cases k with
    | bool =>
        rcases (by simp only [StaticRetKind.bits] at hBound; omega : (abiWordAt rd 0).val = 0 ∨ (abiWordAt rd 0).val = 1) with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
    | address | uintN _ => simp [BindingDecl.bindArgs?, BindingDecl.bindArg?, StaticRetKind.ty, Ty.coerceValue?]

private theorem staticWord_ok_case {X : DCtx} {A : Adv} {gas cap sel tv : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {k : StaticRetKind} {r hoistVar extVar : String} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {vals : List Nat}
    {d0 d : DenoteState} {rt : Runtime} {W : Verity.ContractState} {req : ByteExternalCall.Request}
    (hk : k.ok = true) (hR : SRelE X A gas cap S d0 d rt) (hne : hoistVar ≠ extVar)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hns : X.ctx.selfDispatch? = none) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hbHi : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hbCap : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word tv, rt.declareLocal hoistVar (.word 0)))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) =
      .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt.declareLocal hoistVar (.word 0)))
    (hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word 0, rt.declareLocal hoistVar (.word 0)))
    (htn : SolidCore.Solidity.Shared.norm tv = tv)
    (hW : W = preparedWorld d.world (d.world.memory 64).val sel ((d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32) vals)
    (hAcc : A.accepts req W = true) (hS : (A.respond req W).succeeded = true)
    (hL32 : 32 ≤ (A.respond req W).returndata.length) (hBound : (abiWordAt (A.respond req W).returndata 0).val < 2 ^ k.bits)
    (hS' : (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success = true)
    (hOutEq : (byteArrayToBytes (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData).map normByte = (A.respond req W).returndata.map UInt8.toNat)
    (hwr' : WorldRel X.ctx.self ((A.respond req W).commit W) (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).postWorld) (hfk : FrameKept W ((A.respond req W).commit W)) :
    let d1 := match staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W) with | .continue d' => execStmt X.oracle X.fields d' (k.mGuard r) | o => o
    ∃ res, StmtEvalsA ans X.table X.ctx (rt.declareLocal hoistVar (.word 0)) (staticCallStmtK k hoistVar extVar sel targetC argTys argCs) res ∧ OutRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0 [hoistVar] true false md rt d1 res ∧ StaticPost A req W d rt r hoistVar d1 res := by
  intro d1; set rt0 := rt.declareLocal hoistVar (.word 0); set resp := A.respond req W
  set cd := wordToBytesBE 4 sel ++ vals.flatMap w32; set cr := ans (scCallQuery X.ctx rt0 .staticcall tv cd)
  have hL : ¬ resp.returndata.length < 32 := Nat.not_lt.mpr hL32
  obtain ⟨hDec, hCl, hBind⟩ := staticWord_ok_dec_cl_bind (extVar := extVar) hk hL32 hBound hOutEq
  have hBody := stmtEvals_to_A ans (hoistAssignK_eval (table := X.table) (ctx := X.ctx) (st' := adoptWorld cr.postWorld X.ctx rt0.state)
    (ev := ExternalInteraction.lowLevelCall (decodeCallResponse cr .staticcall tv cd 0 none)) hk hne hBound hR.srel.frames)
  have hCall := stmtEvalsA_tryExternalCall_typed_ok (ans := ans) (table := X.table) (returns := [⟨extVar, k.ty, false⟩])
    (cleanups := [k.cleanup]) (catches := []) hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) hS' hDec hCl hBind hBody
  have hPost := postStaticK_sRelE (k := k) (ev := ExternalInteraction.lowLevelCall (decodeCallResponse cr .staticcall tv cd 0 none))
    hR hW (by have := hR.fmp.1; omega) hbCap hbHi hS hwr' hfk hEvA hTxA hAcc hrFresh hcFresh hL32 hfmpNone hcb hsa hBound
  have hword := copied_word_eq_abiWordAt ((A.respond req W).commit W) resp.returndata (d.world.memory 64).val hL32
  have hd1 : d1 = .continue { d with
      world := { (ByteExternalCall.execute A req W).world.copyPhysicalMemory (Denote.rawPhysicalByte (ByteExternalCall.execute A req W).returndata) (d.world.memory 64).val 0 32 with rawReturndata := some (ByteExternalCall.execute A req W).returndata },
      bindings := bindValue (bindValue d.bindings r 0) r (((ByteExternalCall.execute A req W).world.copyPhysicalMemory (Denote.rawPhysicalByte (ByteExternalCall.execute A req W).returndata) (d.world.memory 64).val 0 32).memory (d.world.memory 64).val).val,
      byteCallAccesses := d.byteCallAccesses ++ (ByteExternalCall.execute A req W).touched } := by
    simp only [d1, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact exec_mGuard_ok hk (by rw [lookupValue_bindValue_eq, hword]; exact hBound)
  refine ⟨_, hCall, ⟨?_, ?_⟩, ?_⟩
  · rw [hd1]; simp only [OutRel, Result.mapRuntime, Runtime.popScope, Runtime.withFrame]
    exact ⟨trivial, hPost.srel, shape_declareLocal _ hR.srel.frames⟩
  · intro _; rw [hd1]; simp only [Result.mapRuntime, Runtime.popScope, Runtime.withFrame]; exact hPost
  · rw [hd1]; simp only [StaticPost, Result.mapRuntime, Runtime.popScope, Runtime.withFrame]
    exact ⟨fun u hu => by rw [lookupValue_bindValue_ne _ _ hu, lookupValue_bindValue_ne _ _ hu], ⟨(abiWordAt resp.returndata 0).val, rfl⟩,
      by simpa [ByteExternalCall.execute, resp, hAcc] using hPost.srel.env.this.trans hR.srel.env.this.symm, rfl⟩

private theorem staticWord_badBound_call {X : DCtx} {ans : Answerer} {sel tv : Nat} {k : StaticRetKind}
    {hoistVar extVar : String} {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr} {vals : List Nat}
    {rt0 : Runtime} {rd : List UInt8} (hns : X.ctx.selfDispatch? = none)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx rt0 = .ok (.word tv, rt0))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx rt0 = .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt0))
    (hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx rt0 = .ok (.word 0, rt0)) (htn : SolidCore.Solidity.Shared.norm tv = tv)
    (hL32 : 32 ≤ rd.length) (hBad : ¬ (abiWordAt rd 0).val < 2 ^ k.bits)
    (hS' : (ans (scCallQuery X.ctx rt0 .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success = true)
    (hOutEq : (byteArrayToBytes (ans (scCallQuery X.ctx rt0 .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData).map normByte = rd.map UInt8.toNat) :
    ∃ rt', StmtEvalsA ans X.table X.ctx rt0 (staticCallStmtK k hoistVar extVar sel targetC argTys argCs) (.reverted rt' RevertData.empty) := by
  have hlenR : 32 ≤ (rd.map UInt8.toNat).length := by simpa using hL32
  set cr := ans (scCallQuery X.ctx rt0 .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))
  cases k with
  | bool =>
      have hBad2 : ¬ (abiWordAt rd 0).val < 2 := by simpa [StaticRetKind.bits] using hBad
      have hDec : abiDecodeValuesExcept? [Ty.bool] ((byteArrayToBytes cr.returnData).map normByte) = .error RevertData.empty := by
        rw [hOutEq, abiDecode_bool_eq _ hlenR, bytesToWordBE_eq_abiWordAt rd hL32, if_neg hBad2]
      exact ⟨_, stmtEvalsA_tryExternalCall_decodeFail hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) hS' hDec⟩
  | address =>
      simp only [StaticRetKind.bits] at hBad
      have hDec : abiDecodeValuesExcept? [Ty.address] ((byteArrayToBytes cr.returnData).map normByte) = .error RevertData.empty := by
        rw [hOutEq, abiDecode_address_eq _ hlenR, bytesToWordBE_eq_abiWordAt rd hL32, if_neg hBad]
      exact ⟨_, stmtEvalsA_tryExternalCall_decodeFail hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) hS' hDec⟩
  | uintN n =>
      simp only [StaticRetKind.bits] at hBad
      have hDec : abiDecodeValuesExcept? [Ty.uint256] ((byteArrayToBytes cr.returnData).map normByte) = .ok [.word (abiWordAt rd 0).val] := by
        rw [hOutEq, abiDecode_uint256_ok _ hlenR, bytesToWordBE_eq_abiWordAt rd hL32]
      have hCl : AbiCleanups.acceptOrUnspecified [.uint n] [.word (abiWordAt rd 0).val] = false := by
        simp [AbiCleanups.acceptOrUnspecified, AbiCleanups.accept, AbiCleanup.accepts, norm_of_lt (abiWordAt_lt rd), hBad]
      exact ⟨_, stmtEvalsA_tryExternalCall_cleanupFail hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) hS' hDec hCl⟩

private theorem staticWord_badBound_case {X : DCtx} {A : Adv} {gas cap sel tv : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {k : StaticRetKind} {r hoistVar extVar : String} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {vals : List Nat}
    {d0 d : DenoteState} {rt : Runtime} {W : Verity.ContractState} {req : ByteExternalCall.Request}
    (hk : k.ok = true) (hns : X.ctx.selfDispatch? = none)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word tv, rt.declareLocal hoistVar (.word 0)))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) =
      .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt.declareLocal hoistVar (.word 0)))
    (hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word 0, rt.declareLocal hoistVar (.word 0)))
    (htn : SolidCore.Solidity.Shared.norm tv = tv)
    (hS : (A.respond req W).succeeded = true) (hL32 : 32 ≤ (A.respond req W).returndata.length)
    (hBad : ¬ (abiWordAt (A.respond req W).returndata 0).val < 2 ^ k.bits)
    (hS' : (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success = true)
    (hOutEq : (byteArrayToBytes (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData).map normByte = (A.respond req W).returndata.map UInt8.toNat) :
    let d1 := match staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W) with
      | .continue d' => execStmt X.oracle X.fields d' (k.mGuard r) | o => o
    ∃ res, StmtEvalsA ans X.table X.ctx (rt.declareLocal hoistVar (.word 0)) (staticCallStmtK k hoistVar extVar sel targetC argTys argCs) res ∧
      OutRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0 [hoistVar] true false md rt d1 res ∧
      StaticPost A req W d rt r hoistVar d1 res := by
  intro d1; set resp := A.respond req W; have hL : ¬ resp.returndata.length < 32 := Nat.not_lt.mpr hL32
  have hword := copied_word_eq_abiWordAt ((A.respond req W).commit W) resp.returndata (d.world.memory 64).val hL32
  have hd1 : d1 = .revertWithData [] := by
    simp only [d1, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact exec_mGuard_fail hk (by rw [lookupValue_bindValue_eq, hword]; exact hBad)
  obtain ⟨rt', hC⟩ := staticWord_badBound_call hns hT0 hC0 hV0 htn hL32 hBad hS' hOutEq
  refine ⟨_, hC, ⟨?_, fun _ => by rw [hd1]; trivial⟩, by dsimp only [StaticPost]; rw [hd1]; trivial⟩
  rw [hd1]; simp [OutRel, RevertAgrees, VeritySolidCore.Bridge.RevertRel, RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?]

private theorem staticWord_dispatch {X : DCtx} {A : Adv} {gas cap sel tv : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {k : StaticRetKind} {r hoistVar extVar : String} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {vals : List Nat} {d0 d : DenoteState} {rt : Runtime}
    (hk : k.ok = true) (hR : SRelE X A gas cap S d0 d rt) (hne : hoistVar ≠ extVar)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames) (htv160 : tv < 2 ^ 160)
    (hns : X.ctx.selfDispatch? = none) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hbHi : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hbCap : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word tv, rt.declareLocal hoistVar (.word 0)))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) =
      .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt.declareLocal hoistVar (.word 0)))
    (W : Verity.ContractState) (hW : W = preparedWorld d.world (d.world.memory 64).val sel ((d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32) vals)
    (req : ByteExternalCall.Request) (hAcc : A.accepts req W = true)
    (hSuccEq : (A.respond req W).succeeded = (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success)
    (hRetEq : (A.respond req W).returndata.map UInt8.toNat = (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData.data.toList.map UInt8.toNat)
    (hOkPost : (A.respond req W).succeeded = true →
      WorldRel X.ctx.self ((A.respond req W).commit W) (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).postWorld ∧
      FrameKept W ((A.respond req W).commit W)) :
    let d1 := match staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W) with
      | .continue d' => execStmt X.oracle X.fields d' (k.mGuard r) | o => o
    ∃ res, StmtEvalsA ans X.table X.ctx (rt.declareLocal hoistVar (.word 0)) (staticCallStmtK k hoistVar extVar sel targetC argTys argCs) res ∧
      OutRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0 [hoistVar] true false md rt d1 res ∧
      StaticPost A req W d rt r hoistVar d1 res := by
  intro d1; set rt0 := rt.declareLocal hoistVar (.word 0); set resp := A.respond req W
  set cd := wordToBytesBE 4 sel ++ vals.flatMap w32; set cr := ans (scCallQuery X.ctx rt0 .staticcall tv cd)
  have hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx rt0 = .ok (.word 0, rt0) :=
    evalWithRuntime_of_exprEvals (by simpa [normWord, SolidCore.Solidity.Shared.norm] using exprEvals_word X.ctx rt0 0)
  have htn : SolidCore.Solidity.Shared.norm tv = tv := norm_of_lt (Nat.lt_trans htv160 (by decide))
  have hOutEq : (byteArrayToBytes cr.returnData).map normByte = resp.returndata.map UInt8.toNat := by rw [map_normByte_byteArrayToBytes, byteArrayToBytes_eq, hRetEq]
  by_cases hS : resp.succeeded = true
  · by_cases hL : resp.returndata.length < 32
    · have hDecShort : abiDecodeValuesExcept? [k.ty] ((byteArrayToBytes cr.returnData).map normByte) = .error RevertData.empty := by
        have hlen : ((byteArrayToBytes cr.returnData).map normByte).length < 32 := by rw [hOutEq]; simpa using hL
        cases k with | bool => exact abiDecode_bool_short _ hlen | address => exact abiDecode_address_short _ hlen | uintN _ => exact abiDecode_uint256_short _ hlen
      have hCall := stmtEvalsA_tryExternalCall_decodeFail (ans := ans) (table := X.table) (successBody := k.hoistBody hoistVar extVar) (catches := []) (returns := [⟨extVar, k.ty, false⟩]) (cleanups := [k.cleanup]) hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) (hSuccEq.symm.trans hS) hDecShort
      refine ⟨_, hCall, ⟨?_, fun _ => by simp [d1, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL]⟩, by simp [StaticPost, d1, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL]⟩
      simp only [d1, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OutRel, RevertAgrees, VeritySolidCore.Bridge.RevertRel, RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?, List.map_nil]
    · by_cases hB : (abiWordAt resp.returndata 0).val < 2 ^ k.bits
      · obtain ⟨hwr', hfk⟩ := hOkPost hS
        exact staticWord_ok_case hk hR hne hrFresh hcFresh hns hEvA hTxA hfmpNone hcb hsa hbHi hbCap hT0 hC0 hV0 htn hW hAcc hS (Nat.le_of_not_lt hL) hB (hSuccEq.symm.trans hS) hOutEq hwr' hfk
      · exact staticWord_badBound_case hk hns hT0 hC0 hV0 htn hS (Nat.le_of_not_lt hL) hB (hSuccEq.symm.trans hS) hOutEq
  · have hSf : resp.succeeded = false := Bool.eq_false_iff.mpr hS
    have hCall := stmtEvalsA_tryExternalCall_revert (ans := ans) (table := X.table) (returns := [⟨extVar, k.ty, false⟩]) (cleanups := [k.cleanup]) (successBody := k.hoistBody hoistVar extVar) hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) (hSuccEq.symm.trans hSf)
    refine ⟨_, hCall, ?_, by simp [StaticPost, d1, staticWordOutcome, ByteExternalCall.execute, resp, hSf]⟩
    simpa only [d1, staticWordOutcome, ByteExternalCall.execute, resp, hSf, Bool.not_false, ↓reduceIte] using
      revert_rawBytes_agrees (X := X) (A := A) (gas := gas) (cap := cap + ((4 + vals.length * 32 + 31) / 32) * 32) (S := S.addLocal ⟨r, hoistVar, k.bits, false⟩) (d0 := d0) (ds := [hoistVar]) (ft := true) (rv := false) (md := md) (rt := rt) hOutEq

/-! ## Main Rule E2b: `stmtListOKA_staticWord_at` -/

theorem stmtListOKA_staticWord_at {X : DCtx} {A : Adv} {gas cap sel : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {k : StaticRetKind} {mod : Compiler.ECM.ExternalCallModule}
    {r hoistVar extVar : String} {tE : MExpr} {aEs : List MExpr} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {d0 d : DenoteState} {rt : Runtime}
    (hk : k.ok = true) (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hSel : sel < 2 ^ 32) (hne : hoistVar ≠ extVar)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hCap : cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hns : X.ctx.selfDispatch? = none) (hCorr : EnvCorr X.ctx.self A ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) (hR : SRelE X A gas cap S d0 d rt)
    (hTarget : ∃ tv, Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧ ExprEvals X.ctx (rt.declareLocal hoistVar (.word 0)) targetC (.word tv) (rt.declareLocal hoistVar (.word 0)))
    (hArgs : ∃ vals, Denote.evalExprList X.oracle X.fields d aEs = some vals ∧ argCs.length = vals.length ∧ argTys.length = vals.length ∧
      (∀ p ∈ argCs.zip vals, ExprEvals X.ctx (rt.declareLocal hoistVar (.word 0)) p.1 (.word p.2) (rt.declareLocal hoistVar (.word 0))) ∧ (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)) :
    ∃ res, StmtListEvalsA ans X.table X.ctx rt [.varDecl k.ty hoistVar none, staticCallStmtK k hoistVar extVar sel targetC argTys argCs] res ∧
      OutRelE X A gas (cap + ((4 + aEs.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, k.bits, false⟩) d0
        (declsOfList [.varDecl k.ty hoistVar none, staticCallStmtK k hoistVar extVar sel targetC argTys argCs])
        true false md rt (execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs), k.mGuard r]) res ∧
      (match execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs), k.mGuard r], res with
       | .continue d', .normal rt' => (∀ u, u ≠ r → lookupValue d'.bindings u = lookupValue d.bindings u) ∧
           (∃ w, rt'.locals = (rt.declareLocal hoistVar (.word w)).locals) ∧ d'.world.thisAddress.val = d.world.thisAddress.val ∧
           (∃ req W, W.accountWorld = d.world.accountWorld ∧ d'.world.accountWorld = ((A.respond req W).commit W).accountWorld)
       | _, _ => True) := by
  set rt0 := rt.declareLocal hoistVar (.word 0); obtain ⟨tv, htvM, htv160, htvC⟩ := hTarget
  obtain ⟨vals, hvalsM, hlenC, hlenT, hvalsC, hfits⟩ := hArgs; have hlenA : aEs.length = vals.length := evalExprList_length hvalsM
  have hVals256 : ∀ v ∈ vals, v < 2 ^ 256 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact (hfits (argTys[i]'(hlenT ▸ hi), vals[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hlenT, hi], by simp⟩)).lt256
  set p := (d.world.memory 64).val; set bump := p + ((4 + aEs.length * 32 + 31) / 32) * 32; set W := preparedWorld d.world p sel bump vals
  set req : ByteExternalCall.Request := { kind := .staticcall, caller := W.thisAddress.val, target := tv % 2 ^ 160, value := 0, gas := gas, calldata := (List.range (4 + aEs.length * 32)).map fun i => UInt8.ofNat (W.physicalByte (p + i)).val }
  have hReqImg : ReqImage req (scCallQuery X.ctx rt0 .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32)) := by
    simpa only [req, hlenA] using staticCall_reqImage (ctx := X.ctx) (rt := rt0) hSel hR.fmp.1 (by have := hR.fmp.2; rw [← hlenA]; omega) hVals256 htv160 (hR.srel.env.this.trans hR.srel.ctxEnv.2.1.symm)
  obtain ⟨hAcc, hSuccEq, hRetEq, hOkPost, _⟩ := hCorr W (snapshotWorld X.ctx rt0.state) req _ (preparedWorld_worldRel p sel bump vals hR.wr) hReqImg
  have hxEcm := execStmt_staticUint256_atoms (oracle := X.oracle) (fields := X.fields) hBT hMod hR.adv hSel hR.gasEq hAtoms hAvoid (by simp [Denote.evalExprList, htvM, hvalsM]) W rfl req rfl hAcc
  have hxM : execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs), k.mGuard r] = match staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } p r (ByteExternalCall.execute A req W) with | .continue d' => execStmt X.oracle X.fields d' (k.mGuard r) | o => o := by
    rw [execStmtList_cons, hxEcm]
    cases staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } p r (ByteExternalCall.execute A req W) with
    | «continue» d' => exact execStmtList_singleton X.oracle X.fields d' (k.mGuard r)
    | «return» _ _ | revert | revertWithData _ | stop _ => rfl
  have hdef : k.ty.defaultValue = .word 0 := by cases k <;> simp [StaticRetKind.ty, Ty.defaultValue]
  obtain ⟨res, hCall, ⟨hOut, hEOut⟩, hPostNA⟩ := staticWord_dispatch (k := k) (X := X) (A := A) (gas := gas) (cap := cap) (ans := ans) (md := md) (r := r) (hoistVar := hoistVar) (extVar := extVar) hk hR hne hrFresh hcFresh htv160 hns hEvA hTxA hfmpNone hcb hsa (by have := hR.fmp.2; rw [← hlenA]; omega) (by have := hR.fmp.2; rw [← hlenA]; omega) (evalWithRuntime_of_exprEvals htvC) (evalWithRuntime_of_exprEvals (exprEvals_encode_withSelector_static hSel hlenC hlenT hvalsC hfits)) W (by rw [← hlenA]) req hAcc hSuccEq hRetEq hOkPost
  have hDeclEq : declsOfList [.varDecl k.ty hoistVar none, staticCallStmtK k hoistVar extVar sel targetC argTys argCs] = [hoistVar] := by cases k <;> simp [declsOfList, declsOf, staticCallStmtK, StaticRetKind.hoistBody]
  refine ⟨res, stmtListEvalsA_cons_normal (stmtEvalsA_varDecl_none ans X.table X.ctx rt k.ty hoistVar) (stmtListEvalsA_singleton (by simpa [hdef] using hCall)), ⟨by rw [hxM, hDeclEq]; exact hOut, fun hkE => by rw [hxM]; simpa [hlenA] using hEOut hkE⟩, ?_⟩
  rw [hxM]; cases hst : (match staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } p r (ByteExternalCall.execute A req W) with | .continue d' => execStmt X.oracle X.fields d' (k.mGuard r) | o => o) with
  | «continue» d' => cases res with
    | normal rt' => dsimp only [StaticPost] at hPostNA; rw [show (d.world.memory 64).val = p from rfl, hst] at hPostNA; exact ⟨hPostNA.1, hPostNA.2.1, hPostNA.2.2.1, ⟨req, W, by obtain ⟨m, hm⟩ := preparedWorld_eq_install d.world p sel bump vals; dsimp only [W]; rw [hm]; rfl, hPostNA.2.2.2⟩⟩
    | _ => trivial
  | _ => trivial

end VeritySolidCore.Direct.Bytes
