import VeritySolidCore.Direct.Bytes.ExtCodeRulesE
import VeritySolidCore.Direct.Bytes.AbiEncode
import VeritySolidCore.Direct.Bytes.ModSliceSound

/-!
# Static external-call & branch rules for `StmtOKA` (`StaticCallRulesE`)

Proves:
1. `stmtEvalsA_tryExternalCall_decodeFail`: `Stmt.tryExternalCall` reverts with `RevertData.empty`
   when `success = true` and ABI decoding of the return tuple fails with `RevertData.empty`.
2. `evalExpr_encode_withSelector_static`: pure `Expr.encode .withSelector` for static word args
   agrees with `wordToBytesBE 4 sel ++ vals.flatMap w32`.
3. `preparedWorld_worldRel`, `preparedWorld_coherent`, `preparedWorld_mem64`, `staticCall_reqImage`:
   transport lemmas bridging `execStmt_staticUint256_atoms` with `Stmt.tryExternalCall .staticcall`.
4. **Branch rule (`stmtOKA_ifElse`):** `Stmt.ite` / `Stmt.ifElse` for `StmtOKA`.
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

/-! ## `tryExternalCall` short-returndata decode failure -/

theorem stmtEvalsA_tryExternalCall_decodeFail {ans : Answerer} {table : FunctionTable}
    {ctx : Context} {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : CExpr} {target : Word} {cv : Value} {cd : List Byte}
    {checkCode : Bool} {returns : List BindingDecl} {cleanups : List AbiCleanup}
    {successBody : CStmt} {catches : List TryCatchClause} {rd : RevertData}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word 0, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true)
    (hsucc : (ans (scCallQuery ctx rt₃ kind target cd)).success = true)
    (hdec : abiDecodeValuesExcept? (returns.map BindingDecl.ty)
      ((byteArrayToBytes (ans (scCallQuery ctx rt₃ kind target cd)).returnData).map normByte) =
      .error rd) :
    let resp := ans (scCallQuery ctx rt₃ kind target cd)
    let rt' := ({ rt₃ with state := adoptWorld resp.postWorld ctx rt₃.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp kind target cd 0 none)))
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false checkCode
        returns cleanups successBody catches)
      (.reverted rt' rd) := by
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
  simp only [decodeCallResponse_success, decodeCallResponse_output, hsucc, if_true, hdec]
  rfl

/-! ## Static word ABI encoding & decoding helpers -/

/-- Bounds required for `abiEncodeStaticValue?` on scalar word types. -/
def StaticArgFits : Ty → Nat → Prop
  | .uint256, v => v < 2 ^ 256
  | .address, v => v < 2 ^ 160
  | .bool, v => v < 2
  | _, _ => False

theorem StaticArgFits.lt256 {t : Ty} {v : Nat} (h : StaticArgFits t v) : v < 2 ^ 256 := by
  cases t <;> simp only [StaticArgFits] at h <;> try exact False.elim h
  · exact Nat.lt_trans h (by decide)
  · exact Nat.lt_trans h (by decide)
  · exact h

theorem abiEncodeStaticValue?_of_fits {t : Ty} {v : Nat} (h : StaticArgFits t v) :
    abiEncodeStaticValue? t (.word v) = some (w32 v) ∧ t.isDynamicAbi = false ∧
      t.abiHeadWords? = some 1 := by
  cases t <;> simp only [StaticArgFits] at h <;> try exact False.elim h
  · exact ⟨abiStatic_bool v h, rfl, rfl⟩
  · exact ⟨abiStatic_address v h, rfl, rfl⟩
  · exact ⟨abiStatic_uint256 v, rfl, rfl⟩

theorem listAbiHeadWords?_of_fits : ∀ (tys : List Ty) (vals : List Nat),
    tys.length = vals.length → (∀ p ∈ tys.zip vals, StaticArgFits p.1 p.2) →
    Ty.listAbiHeadWords? tys = some tys.length
  | [], [], _, _ => rfl
  | t :: ts, v :: vs, hlen, hfits => by
      have hhw := (abiEncodeStaticValue?_of_fits (hfits (t, v) (by simp))).2.2
      have hrest := listAbiHeadWords?_of_fits ts vs (by simpa using hlen)
        (fun p hp => hfits p (List.mem_cons_of_mem _ hp))
      simp [Ty.listAbiHeadWords?, hhw, hrest, Nat.add_comm]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem abiEncodeValues?_static_words : ∀ (tys : List Ty) (vals : List Nat),
    tys.length = vals.length → (∀ p ∈ tys.zip vals, StaticArgFits p.1 p.2) →
    abiEncodeValues? tys (vals.map Value.word) = some (vals.flatMap w32)
  | [], [], _, _ => abiEncodeValues_nil
  | t :: ts, v :: vs, hlen, hfits => by
      have htv : StaticArgFits t v := hfits (t, v) (by simp)
      have ⟨henc, hnd, hhw⟩ := abiEncodeStaticValue?_of_fits htv
      have hlen' : ts.length = vs.length := by simpa using hlen
      have hrest := abiEncodeValues?_static_words ts vs hlen'
        (fun p hp => hfits p (List.mem_cons_of_mem _ hp))
      have hrestW := listAbiHeadWords?_of_fits ts vs hlen'
        (fun p hp => hfits p (List.mem_cons_of_mem _ hp))
      have hndAll : ∀ ty ∈ ts, ty.isDynamicAbi = false := fun ty hty => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hty
        have hi' : i < vs.length := hlen' ▸ hi
        have hmem : (ts[i], vs[i]'hi') ∈ (t :: ts).zip (v :: vs) :=
          List.mem_cons_of_mem _ (List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi'], by simp⟩)
        exact (abiEncodeStaticValue?_of_fits (hfits _ hmem)).2.1
      exact abiEncodeValues_static_cons hnd hndAll ⟨1, hhw⟩ ⟨ts.length, hrestW⟩ henc hrest
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private theorem evalListFuel_words {ctx : Context} {rt : Runtime} :
    ∀ (args : List CExpr) (vals : List Nat) (fuel : Nat),
      args.length = vals.length → Expr.listEvalFuel args < fuel →
      (∀ p ∈ args.zip vals, ExprEvals ctx rt p.1 (.word p.2) rt) →
      Expr.evalListFuel fuel ctx rt args = pure (vals.map Value.word, rt)
  | [], [], fuel, _, hfuel, _ => by
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp [Expr.evalListFuel]
  | e :: es, v :: vs, fuel, hlen, hfuel, hevs => by
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [Expr.listEvalFuel] at hfuel; omega⟩
      have he : ExprEvals ctx rt e (.word v) rt := hevs (e, v) (by simp)
      have hf1 : e.orderFuel < k := by simp [Expr.listEvalFuel] at hfuel; omega
      have hf2 : Expr.listEvalFuel es < k := by simp [Expr.listEvalFuel] at hfuel; omega
      have hrest := evalListFuel_words es vs k (by simpa using hlen) hf2
        (fun p hp => hevs p (List.mem_cons_of_mem _ hp))
      simp only [Expr.evalListFuel, he k hf1, hrest, solidcore_simps]; rfl
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

private theorem materialize_words (ctx : Context) (rt : Runtime) :
    ∀ vals : List Nat,
      rt.materializeForValueUseList ctx (vals.map Value.word) = .ok (vals.map Value.word)
  | [] => rfl
  | v :: vs => by
      simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
        Runtime.materializeForValueUseFuel, materialize_words ctx rt vs,
        bind, Except.bind, pure, Except.pure]

theorem exprEvals_encode_withSelector_static {ctx : Context} {rt : Runtime} {sel : Nat}
    {tys : List Ty} {args : List CExpr} {vals : List Nat}
    (hsel : sel < 2 ^ 32) (hlenA : args.length = vals.length) (hlenT : tys.length = vals.length)
    (hevs : ∀ p ∈ args.zip vals, ExprEvals ctx rt p.1 (.word p.2) rt)
    (hfits : ∀ p ∈ tys.zip vals, StaticArgFits p.1 p.2) :
    ExprEvals ctx rt (Expr.encode .withSelector (some (.word sel)) [] tys args)
      (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32)) rt := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp [Expr.orderFuel] at hfuel; omega⟩
  have hsel256 : sel < 2 ^ 256 := Nat.lt_trans hsel (by decide)
  have hk0 : Expr.listEvalFuel args < k := by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hselEv : Expr.evalFuel k' ctx rt (Expr.word sel) = pure (.word sel, rt) := by
    cases k' with
    | zero => simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega
    | succ k'' => simp [Expr.evalFuel, normWord, norm_of_lt hsel256]
  have hargs : Expr.evalListFuel k' ctx rt args = pure (vals.map Value.word, rt) :=
    evalListFuel_words args vals k' hlenA (by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega) hevs
  have hlist : Expr.evalListFuel (k' + 1) ctx rt (Expr.word sel :: args) =
      pure (Value.word sel :: vals.map Value.word, rt) := by
    simp only [Expr.evalListFuel, hselEv, hargs, solidcore_simps]
  rw [Expr.evalFuel]
  simp only [hlist, Value.expectWord, materialize_words,
    abiEncodeValues?_static_words tys vals hlenT hfits, norm_of_lt hsel256,
    SolidCore.Solidity.Source.selectorBytes, liftM, solidcore_simps]

theorem evalWithRuntime_of_exprEvals {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (h : ExprEvals ctx rt e v rt') :
    e.evalWithRuntimeByContext ctx rt = .ok (v, rt') := by
  simp [Expr.evalWithRuntimeByContext, h.eval, SolI.foldExpr, SolI.runFromContext,
    Pure.pure, EvmCompiler.Simulation.Interaction.pure]

theorem w32_eq_wordBytes_map (v : Nat) (hv : v < 2 ^ 256) :
    (Denote.wordBytes v).map UInt8.toNat = w32 v := by
  have hlen : ((Denote.wordBytes v).map UInt8.toNat).length = 32 := by simp [Denote.wordBytes]
  have hlen2 : (w32 v).length = 32 := by
    simp only [w32, SolidCore.Solidity.Source.wordBytes]; exact length_wordToBytesBE 32 _
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have hi : i < 32 := by omega
  simp only [Denote.wordBytes, w32, SolidCore.Solidity.Source.wordBytes, SolidCore.Solidity.Shared.norm,
    Nat.mod_eq_of_lt hv, List.getElem_map, List.getElem_range]
  rw [wordToBytesBE_getElem 32 v i hi]
  have hpow : 2 ^ (8 * (31 - i)) = 256 ^ (31 - i) := by rw [Nat.pow_mul]
  simp [hpow, UInt8.toNat_ofNat]

theorem flatMap_wordBytes_eq_w32 : ∀ (vals : List Nat), (∀ v ∈ vals, v < 2 ^ 256) →
    (vals.flatMap Denote.wordBytes).map UInt8.toNat = vals.flatMap w32
  | [], _ => rfl
  | v :: vs, hv => by
      simp only [List.flatMap_cons, List.map_append]
      rw [w32_eq_wordBytes_map v (hv v (by simp)),
        flatMap_wordBytes_eq_w32 vs (fun x hx => hv x (List.mem_cons_of_mem _ hx))]

theorem selectorBytes_model_eq (sel : Nat) (hsel : sel < 2 ^ 32) :
    (Compiler.Proofs.SolidityImport.SolAST.selectorBytes sel).map UInt8.toNat =
      wordToBytesBE 4 sel := by
  have hl1 : ((Compiler.Proofs.SolidityImport.SolAST.selectorBytes sel).map UInt8.toNat).length = 4 := by
    simp [Compiler.Proofs.SolidityImport.SolAST.selectorBytes]
  have hl2 : (wordToBytesBE 4 sel).length = 4 := length_wordToBytesBE 4 sel
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have hi : i < 4 := by omega
  rw [wordToBytesBE_getElem 4 sel i hi]
  have hlt : (sel / 256 ^ (3 - i)) % 256 < 256 := Nat.mod_lt _ (by decide)
  match i with
  | 0 | 1 | 2 | 3 =>
      simp [Compiler.Proofs.SolidityImport.SolAST.selectorBytes, UInt8.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  | _ + 4 => omega

theorem abiDecode_uint256_short (bs : List Byte) (h : bs.length < 32) :
    abiDecodeValuesExcept? [Ty.uint256] bs = .error RevertData.empty := by
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeOpt, SolidCore.Solidity.Source.wordBytes, h, bind, Except.bind, pure, Except.pure]

theorem abiDecode_uint256_ok (bs : List Byte) (h : 32 ≤ bs.length) :
    abiDecodeValuesExcept? [Ty.uint256] bs =
      .ok [Value.word (bytesToWordBE ((bs.take 32).map normByte))] := by
  have hn : ¬ bs.length < 32 := by omega
  simp [abiDecodeValuesExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiDecodeValuesAux?, abiCheckTopLevelAllocationAt?, abiDecodeValueAt?,
    abiDecodeValueAtWithFuel?, Ty.abiDecodeFuel, readWord?, readBytes?, abiDecodeOpt,
    SolidCore.Solidity.Source.wordBytes, h, hn, bind, Except.bind, pure, Except.pure]

private theorem foldl_normByte_eq_uint8 (xs : List UInt8) (a : Nat) :
    (xs.map UInt8.toNat).foldl (fun acc b => acc * 256 + normByte b) a =
      xs.foldl (fun acc b => acc * 256 + b.toNat) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, normByte, SolidCore.Solidity.Shared.Account.byte,
        Nat.mod_eq_of_lt x.toNat_lt]
      exact ih _

theorem bytesToWordBE_eq_abiWordAt (data : List UInt8) (h : 32 ≤ data.length) :
    bytesToWordBE (((data.map UInt8.toNat).take 32).map normByte) = (abiWordAt data 0).val := by
  have hmap : ((data.map UInt8.toNat).take 32).map normByte = (data.take 32).map UInt8.toNat := by
    rw [← List.map_take, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt b.toNat_lt]
  rw [hmap]
  simp only [bytesToWordBE, abiWordAt, Nat.mul_zero, List.drop_zero,
    foldl_normByte_eq_uint8]
  rfl

/-! ## Prepared world & `ReqImage` for `staticUint256` -/

theorem preparedWorld_worldRel {self : Nat} {w : Verity.ContractState} {ow : OpenWorld}
    (p sel bump : Nat) (vals : List Nat) (hwr : WorldRel self w ow) :
    WorldRel self (preparedWorld w p sel bump vals) ow := by
  obtain ⟨m, hm⟩ := preparedWorld_eq_install w p sel bump vals
  rw [hm]
  exact worldRel_of_eq_storage_code hwr rfl rfl

theorem preparedWorld_coherent (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat) :
    Compiler.CompilationModel.PhysicalMemory.Coherent (preparedWorld w p sel bump vals) := by
  simp only [preparedWorld]
  exact Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _

theorem preparedWorld_mem64 (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat)
    (hb : bump < 2 ^ 256) :
    ((preparedWorld w p sel bump vals).memory 64).val = bump := by
  simp only [preparedWorld]
  change (DenoteMemory.wordValue (((storeArgWords
    (w.writePhysicalMemoryValue p (Verity.Core.Uint256.ofNat (sel * 2 ^ 224))) p 0 vals).byteMemory.writeWord
    64 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat bump))).readWord 64)).val = bump
  rw [DenoteMemory.Memory.readWord_writeWord_at, DenoteMemory.wordValue_valueWord,
    Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
    Nat.mod_eq_of_lt hb]

theorem staticCall_reqImage {ctx : Context} {rt : Runtime} {w : Verity.ContractState}
    {p sel bump tv gas : Nat} {vals : List Nat}
    (hsel : sel < 2 ^ 32) (hP : 96 ≤ p) (hRoom : p + 4 + 32 * vals.length ≤ 2 ^ 256)
    (hVals : ∀ v ∈ vals, v < 2 ^ 256) (htv : tv < 2 ^ 160) (hself : w.thisAddress.val = ctx.self) :
    let W := preparedWorld w p sel bump vals
    let req : ByteExternalCall.Request := {
      kind := .staticcall, caller := W.thisAddress.val, target := tv % 2 ^ 160,
      value := 0, gas,
      calldata := (List.range (4 + vals.length * 32)).map fun i =>
        UInt8.ofNat (W.physicalByte (p + i)).val }
    ReqImage req (scCallQuery ctx rt .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32)) := by
  obtain ⟨m, hm⟩ := preparedWorld_eq_install w p sel bump vals
  have hcd := transport_calldata w p sel bump vals hsel hP hRoom hVals
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simp only [scCallQuery, buildCallRequest, Nat.mod_eq_of_lt htv]
  · simp only [scCallQuery, buildCallRequest, hm, Verity.ContractState.installPhysicalMemory, hself]
  · simp only [scCallQuery, buildCallRequest, List.toList_toArray, hcd]
    have hmap : ((Compiler.Proofs.SolidityImport.SolAST.selectorBytes sel ++ vals.flatMap Denote.wordBytes).map UInt8.toNat) =
        wordToBytesBE 4 sel ++ vals.flatMap w32 := by
      rw [List.map_append, selectorBytes_model_eq sel hsel, flatMap_wordBytes_eq_w32 vals hVals]
    rw [← hmap]; simp only [bytesToByteArray, ByteArray.data, List.toList_toArray, List.map_map]
    conv_rhs => rw [← List.map_id (Compiler.Proofs.SolidityImport.SolAST.selectorBytes sel ++ vals.flatMap Denote.wordBytes)]
    refine List.map_congr_left fun b _ => ?_
    simp [Function.comp, normByte, SolidCore.Solidity.Shared.Account.byte,
      Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat]

/-! ## Container rule: `Stmt.ite` / `Stmt.ifElse` for `StmtOKA` -/

theorem stmtOKA_ifElse {X : DCtx} {A : Adv} {gas cap cap1 cap2 : Nat} {ans : Answerer}
    {keepE : Bool} {S St Se S_out : DScope} {ft1 ft2 rv1 rv2 : Bool} {rets : List (Nat × Nat)}
    {mc : MExpr} {cc : CExpr} {mt me : List MStmt} {ct ce : CStmt}
    (hcond : ExprOK X S [] mc cc 1 false)
    (ht : StmtOKA X A gas ans keepE cap cap1 S St ft1 rv1 (.entry rets) mt ct)
    (he : StmtOKA X A gas ans keepE cap cap2 S Se ft2 rv2 (.entry rets) me ce)
    (hlet : S_out.Le St) (hlee : S_out.Le Se)
    (hdt : declsOf ct = []) (hde : declsOf ce = []) :
    StmtOKA X A gas ans keepE cap (max cap1 cap2) S S_out (ft1 || ft2) (rv1 || rv2) (.entry rets)
      [.ite mc mt me] (.ifElse cc ct ce) := by
  intro d0 d rt hR
  rcases hcond d0 d rt hR.srel with ⟨d1, hpre, _, v, hme, hv1, hce⟩ | ⟨_, _, _, hrev, _, _⟩
  · have hd1 : d1 = d := by simp [execStmtList] at hpre; exact hpre.symm
    subst d1
    have hx : execStmtList X.oracle X.fields d [.ite mc mt me] =
        if v != 0 then execStmtList X.oracle X.fields d mt else execStmtList X.oracle X.fields d me := by
      rw [execStmtList_singleton, exec_ite hme]
    by_cases hv : v = 0
    · subst hv
      obtain ⟨re, heve, hoe, hEe⟩ := he d0 d rt hR
      refine ⟨re, stmtEvalsA_ifElse_false (exprEvals_to_A ans hce) rfl rfl heve, ?_, ?_⟩
      · rw [hx]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases hxm : execStmtList X.oracle X.fields d me <;> cases re <;>
          rw [hxm] at hoe <;> simp only [OutRel] at hoe ⊢
        · exact ⟨by simp [hoe.1], hoe.2.1.mono hlee, by simpa [declsOf, hdt, hde] using hoe.2.2⟩
        · exact hoe
        · exact hoe
      · intro hk; rw [hx]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases hxm : execStmtList X.oracle X.fields d me <;> cases re <;>
          rw [hxm] at hoe hEe <;> simp only [OutRel] at hoe <;> try exact trivial
        exact ((hEe hk).mono hlee).widenCap (Nat.le_max_right cap1 cap2)
    · have hv1' : v = 1 := by omega
      subst hv1'
      obtain ⟨rt_, hevt, hot, hEt⟩ := ht d0 d rt hR
      refine ⟨rt_, stmtEvalsA_ifElse_true (exprEvals_to_A ans hce) rfl (by decide) hevt, ?_, ?_⟩
      · rw [hx]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
        cases hxm : execStmtList X.oracle X.fields d mt <;> cases rt_ <;>
          rw [hxm] at hot <;> simp only [OutRel] at hot ⊢
        · exact ⟨by simp [hot.1], hot.2.1.mono hlet, by simpa [declsOf, hdt, hde] using hot.2.2⟩
        · exact hot
        · exact hot
      · intro hk; rw [hx]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
        cases hxm : execStmtList X.oracle X.fields d mt <;> cases rt_ <;>
          rw [hxm] at hot hEt <;> simp only [OutRel] at hot <;> try exact trivial
        exact ((hEt hk).mono hlet).widenCap (Nat.le_max_left cap1 cap2)
  · simp [execStmtList] at hrev

end VeritySolidCore.Direct.Bytes
