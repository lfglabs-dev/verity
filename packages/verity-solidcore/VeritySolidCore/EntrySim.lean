import VeritySolidCore.Prelude
import VeritySolidCore.Core.EntrySteps

/-!
# Entry-point simulation: `evalEntry` (SolAST) vs `FunctionDef.call?` (SolidCore)

`entry_sim` is the main theorem of the bridge: for a function related by `FnCorr`
(`uint256`/`address` parameters, word-typed returns, ERC-7201 getter calls at the start
of the body), whenever SolAST's `evalEntry` produces a result (not `outOfFuel`),
SolidCore's real entry point `FunctionDef.call?` produces the corresponding result at
every sufficiently large fuel.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (SolcoreExecState)
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData Result FunctionTable
  FunctionDef BindingDecl Frame)
open VeritySolidCore.Core

/-! ## SolAST parameter binding -/

theorem getLocal_setLocal (sx : SolcoreExecState) (x y : String) (w : SWord) :
    (sx.setLocal x w).getLocal y = if y = x then w else sx.getLocal y := by
  by_cases h : y = x <;>
    simp [SolcoreExecState.setLocal, SolcoreExecState.getLocal, h]

theorem bindParams_getLocal_of_not_mem (sx : SolcoreExecState) (ps : List SolParam)
    (ws : List SWord) (x : String) (hx : x ∉ ps.map (·.name)) :
    (bindParams sx ps ws).getLocal x = sx.getLocal x := by
  induction ps generalizing sx ws with
  | nil => cases ws <;> rfl
  | cons p ps ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          rw [bindParams, ih _ _ hx.2]
          split
          · rfl
          · rw [getLocal_setLocal, if_neg hx.1]

theorem bindParams_getLocal_of_mem (sx : SolcoreExecState) (ps : List SolParam)
    (ws : List SWord) (hn : (ps.map (·.name)).Nodup) (hnamed : ∀ p ∈ ps, p.name ≠ "")
    {p : SolParam} {w : SWord} (hm : (p, w) ∈ ps.zip ws) :
    (bindParams sx ps ws).getLocal p.name = p.ty.clean w := by
  induction ps generalizing sx ws with
  | nil => simp at hm
  | cons q ps ih =>
      cases ws with
      | nil => simp at hm
      | cons v ws =>
          simp only [List.map_cons, List.nodup_cons] at hn
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          have hq : q.name.isEmpty = false := by
            simpa using hnamed q (by simp)
          rw [bindParams]
          simp only [hq, Bool.false_eq_true, ↓reduceIte]
          rcases hm with ⟨rfl, rfl⟩ | hm
          · rw [bindParams_getLocal_of_not_mem _ _ _ _ hn.1, getLocal_setLocal, if_pos rfl]
          · exact ih _ _ hn.2 (fun r hr => hnamed r (by simp [hr])) hm

theorem paramsInRange_uint256 (ps : List SolParam) (ws : List SWord)
    (hty : ∀ p ∈ ps, p.ty = .uintN 256) (hl : ws.length = ps.length) :
    paramsInRange ps ws = true := by
  induction ps generalizing ws with
  | nil => cases ws <;> simp_all
  | cons p ps ih =>
      cases ws with
      | nil => simp at hl
      | cons w ws =>
          simp only [paramsInRange_cons, hty p (by simp), SolType.inRange_uint256, Bool.true_and]
          exact ih ws (fun q hq => hty q (by simp [hq])) (by simpa using hl)

theorem paramsInRange_length : ∀ {ps : List SolParam} {ws : List SWord},
    paramsInRange ps ws = true → ws.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [paramsInRange] at h
  | _ :: _, [], h => by simp [paramsInRange] at h
  | _ :: _, _ :: _, h => by
      simp only [paramsInRange_cons, Bool.and_eq_true] at h
      simp [paramsInRange_length h.2]

theorem paramsInRange_mem : ∀ {ps : List SolParam} {ws : List SWord},
    paramsInRange ps ws = true → ∀ {p : SolParam} {w : SWord}, (p, w) ∈ ps.zip ws →
      p.ty.inRange w = true
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | q :: ps, v :: ws, h, p, w, hm => by
      simp only [paramsInRange_cons, Bool.and_eq_true] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact paramsInRange_mem h.2 hm

theorem exists_mem_zip {ps : List SolParam} {ws : List SWord} (hl : ws.length = ps.length)
    {p : SolParam} (hp : p ∈ ps) : ∃ w, (p, w) ∈ ps.zip ws := by
  induction ps generalizing ws with
  | nil => simp at hp
  | cons q ps ih =>
      cases ws with
      | nil => simp at hl
      | cons v ws =>
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨v, by simp⟩
          · obtain ⟨w, hw⟩ := ih (by simpa using hl) hp
            exact ⟨w, by simp [hw]⟩

theorem initNamedReturns_unnamed : ∀ (sx : SolcoreExecState) (rs : List SolParam),
    (∀ r ∈ rs, r.name = "") → initNamedReturns sx rs = sx
  | _, [], _ => rfl
  | sx, r :: rs, h => by
      have hr : r.name.isEmpty = true := by rw [h r (by simp)]; rfl
      rw [initNamedReturns]
      simp only [hr, ↓reduceIte]
      exact initNamedReturns_unnamed sx rs (fun q hq => h q (by simp [hq]))

theorem collectNamedReturnWords_unnamed (sx : SolcoreExecState) (rs : List SolParam)
    (h : ∀ r ∈ rs, r.name = "") :
    collectNamedReturnWords sx rs = rs.map (fun _ => Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero) := by
  unfold collectNamedReturnWords
  apply List.map_congr_left
  intro r hr
  have : r.name.isEmpty = true := by rw [h r hr]; rfl
  simp [this]

/-! ## SolidCore parameter binding -/

/-- The entry frame of a fragment function (every parameter value is a word). -/
def paramFrame (ps : List SolParam) (ws : List SWord) : Frame :=
  (ps.zip ws).map (fun pw => (pw.1.name, Value.word pw.2.val))

theorem bindArgs_params (ps : List SolParam) (ws : List SWord) (hl : ws.length = ps.length) :
    BindingDecl.bindArgs? (ps.map (fun p => { name := p.name, ty := paramCTy p.ty }))
      (ws.map (fun w => Value.word w.val)) = some (paramFrame ps ws) := by
  induction ps generalizing ws with
  | nil => cases ws <;> simp_all [BindingDecl.bindArgs?, paramFrame]
  | cons p ps ih =>
      cases ws with
      | nil => simp at hl
      | cons w ws =>
          have hc : (paramCTy p.ty).coerceValue? (Value.word w.val) = some (Value.word w.val) := by
            unfold paramCTy; split <;> rfl
          simp [BindingDecl.bindArgs?, BindingDecl.bindArg?, hc, ih ws (by simpa using hl),
            paramFrame]

theorem lookup_paramFrame_append {ps : List SolParam} {ws : List SWord} (rest : Frame)
    (hn : (ps.map (·.name)).Nodup) {p : SolParam} {w : SWord} (hm : (p, w) ∈ ps.zip ws) :
    Frame.lookup? (paramFrame ps ws ++ rest) p.name = some (Value.word w.val) := by
  induction ps generalizing ws with
  | nil => simp at hm
  | cons q ps ih =>
      cases ws with
      | nil => simp at hm
      | cons v ws =>
          simp only [List.map_cons, List.nodup_cons] at hn
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
          simp only [paramFrame, List.zip_cons_cons, List.map_cons, List.cons_append,
            Frame.lookup?]
          rcases hm with ⟨rfl, rfl⟩ | hm
          · simp
          · have hne : q.name ≠ p.name := by
              intro he; apply hn.1; rw [he]
              exact List.mem_map.mpr ⟨p, (List.of_mem_zip hm).1, rfl⟩
            simp only [hne, ↓reduceIte]
            exact ih hn.2 hm

theorem lookup_paramFrame_not_mem {ps : List SolParam} {ws : List SWord} (rest : Frame)
    {x : String} (hx : x ∉ ps.map (·.name)) :
    Frame.lookup? (paramFrame ps ws ++ rest) x = Frame.lookup? rest x := by
  induction ps generalizing ws with
  | nil => simp [paramFrame]
  | cons q ps ih =>
      cases ws with
      | nil => simp [paramFrame]
      | cons v ws =>
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          simp only [paramFrame, List.zip_cons_cons, List.map_cons, List.cons_append,
            Frame.lookup?, Ne.symm hx.1, ↓reduceIte]
          exact ih hx.2

/-! ## Frames of the SolAST entry state -/

theorem bindParams_frame (sx : SolcoreExecState) (ps : List SolParam) (ws : List SWord) :
    bindParams sx ps ws = { sx with locals := (bindParams sx ps ws).locals } := by
  induction ps generalizing sx ws with
  | nil => cases ws <;> rfl
  | cons p ps ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
          rw [bindParams]
          split
          · exact ih _ _
          · rw [ih]; rfl

/-- The SolAST state `evalEntry` runs a body in (no modifiers). -/
def entryState (st : SolState) (fn : SolFunction) (argWords : List SWord) : SolState :=
  { exec := bindParams (initNamedReturns { st.exec with locals := fun _ => none } fn.returns)
      fn.params argWords
    txEnv := st.txEnv
    inUnchecked := false }

theorem entryState_exec_frame (st : SolState) (fn : SolFunction) (argWords : List SWord)
    (hRet : ∀ r ∈ fn.returns, r.name = "") :
    (entryState st fn argWords).exec =
      { st.exec with locals := (entryState st fn argWords).exec.locals } := by
  simp only [entryState, initNamedReturns_unnamed _ _ hRet]
  rw [bindParams_frame]

/-- `evalEntry` on an accepted call of a modifier-free function. -/
theorem evalEntry_eq {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {fn : SolFunction} {argWords : List SWord} {st : SolState}
    (hpay : (!fn.isPayable && st.txEnv.msgValue != Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero) = false)
    (hRange : paramsInRange fn.params argWords = true) (hMods : fn.modifiers = []) :
    evalEntry fuel c oracle assumed fn argWords st =
      match evalStmtList fuel c oracle assumed none (entryState st fn argWords) fn.body with
      | .cont stEnd => .ret (List.zipWith SolType.clean (fn.returns.map (·.ty))
          (collectNamedReturnWords stEnd.exec fn.returns)) stEnd
      | .ret vals stEnd =>
          let rawWords :=
            if vals.isEmpty && !fn.returns.isEmpty then
              collectNamedReturnWords stEnd.exec fn.returns
            else vals
          if rawWords.length != (fn.returns.map (·.ty)).length then .rev [] stEnd.exec.checkpoint
          else .ret (List.zipWith SolType.clean (fn.returns.map (·.ty)) rawWords) stEnd
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  simp only [evalEntry, hpay, hRange, hMods, prepareModifiedBody, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## The SolidCore prologue -/

theorem stmtEvals_paramPrologue {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {p : SolParam} (hl : p.ty ≠ .address → ∃ w : SWord, rt.lookupLocal? p.name = some (Value.word w.val)) :
    StmtEvals table ctx rt (paramPrologueStmt p) (.normal rt) := by
  unfold paramPrologueStmt
  split
  · exact stmtEvals_skip table ctx rt
  · rename_i hne
    obtain ⟨w, hw⟩ := hl (fun h => hne h)
    exact stmtEvals_selfCleanup w.isLt hw

theorem prologue_evals {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {rest : List CStmt} {r : Result} (ps : List SolParam)
    (hl : ∀ p ∈ ps, p.ty ≠ .address → ∃ w : SWord, rt.lookupLocal? p.name = some (Value.word w.val))
    (h : StmtListEvals table ctx rt rest r) :
    StmtListEvals table ctx rt (ParamPrologue ps ++ rest) r := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
      exact stmtListEvals_cons_normal (stmtEvals_paramPrologue (hl p (by simp)))
        (ih (fun q hq => hl q (by simp [hq])))

/-! ## The state relation where the body proper starts -/

/-- The SolidCore runtime the body proper runs in: the entry frame, the two scopes the
    lowering opens, and the head frame the getter calls filled. -/
def bodyRuntime (ctx : Context) (cs : State) (frame : Frame) (bs : List PtrBinding)
    (ns : List String) : Runtime :=
  { (entryRuntime ctx cs frame) with
    locals := [preludeFrame bs ns [], [], frame] }

/-- The SolAST state the body proper runs in. -/
def bodyState (st : SolState) (fn : SolFunction) (argWords : List SWord)
    (bs : List PtrBinding) : SolState :=
  { entryState st fn argWords with exec := sPrelude bs (entryState st fn argWords).exec }

theorem bodyState_exec_frame (st : SolState) (fn : SolFunction) (argWords : List SWord)
    (bs : List PtrBinding) (hRet : ∀ r ∈ fn.returns, r.name = "") :
    (bodyState st fn argWords bs).exec =
      { st.exec with locals := (bodyState st fn argWords bs).exec.locals } := by
  simp only [bodyState, entryState, initNamedReturns_unnamed _ _ hRet]
  rw [sPrelude_frame, bindParams_frame]

theorem bodyRuntime_lookup_param {ctx : Context} {cs : State} {ps : List SolParam}
    {ws : List SWord} {rest : Frame} {table : FunctionTable} {bs : List PtrBinding}
    {ss : List SolStmt} {css : List CStmt} {ns : List String} (hp : PreludeCorr table bs ss css ns)
    (hn : (ps.map (·.name)).Nodup) {p : SolParam} {w : SWord} (hm : (p, w) ∈ ps.zip ws)
    (hx : p.name ∉ ns) :
    (bodyRuntime ctx cs (paramFrame ps ws ++ rest) bs ns).lookupLocal? p.name =
      some (Value.word w.val) := by
  simp [bodyRuntime, Runtime.lookupLocal?, SolidCore.Solidity.Source.LocalEnv.lookup?,
    preludeFrame_lookup_not_mem hp hx, Frame.lookup?, lookup_paramFrame_append _ hn hm]

theorem body_ptrRel {ctx : Context} {cs : State} {frame : Frame} {table : FunctionTable}
    {bs : List PtrBinding} {ss : List SolStmt} {css : List CStmt} {ns : List String}
    (hp : PreludeCorr table bs ss css ns) (hns : ns.Nodup) (hsn : (PtrBinding.snames bs).Nodup)
    (vars : List (String × SolType)) (m : Bool) (sx : SolcoreExecState) :
    PtrRel (TyEnv.mk vars bs m) (sPrelude bs sx) (bodyRuntime ctx cs frame bs ns) := by
  intro b hb
  refine ⟨?_, fun x hx => sPrelude_getLocal_of_mem bs sx hsn b hb x hx⟩
  simp [bodyRuntime, Runtime.lookupLocal?, SolidCore.Solidity.Source.LocalEnv.lookup?,
    preludeFrame_lookup_mem hp hns [] b hb]

theorem body_localsRel {ctx : Context} {cs : State} {st : SolState} {fn : SolFunction}
    {argWords : List SWord} {rest : Frame} {table : FunctionTable} {bs : List PtrBinding}
    {ss : List SolStmt} {css : List CStmt} {ns : List String} (hp : PreludeCorr table bs ss css ns)
    (hn : (fn.params.map (·.name)).Nodup) (hnamed : ∀ p ∈ fn.params, p.name ≠ "")
    (hty : ∀ p ∈ fn.params, isParamTy p.ty = true) (hRange : paramsInRange fn.params argWords = true)
    (hns : ∀ p ∈ fn.params, p.name ∉ ns) (hsn : ∀ p ∈ fn.params, p.name ∉ PtrBinding.snames bs)
    (m : Bool) :
    LocalsRel (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) bs m)
      (bodyState st fn argWords bs).exec
      (bodyRuntime ctx cs (paramFrame fn.params argWords ++ rest) bs ns) := by
  intro x ty hm
  obtain ⟨p, hpm, hpe⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨rfl, rfl⟩ := hpe
  obtain ⟨w, hw⟩ := exists_mem_zip (paramsInRange_length hRange) hpm
  have hwty : isWordTy p.ty = true := by
    have := hty p hpm; unfold isParamTy at this; split at this <;> simp_all [isWordTy]
  have hr := paramsInRange_mem hRange hw
  have hg := bindParams_getLocal_of_mem
    (initNamedReturns { st.exec with locals := fun _ => none } fn.returns)
    fn.params argWords hn hnamed hw
  have hget : (bodyState st fn argWords bs).exec.getLocal p.name = w := by
    simp only [bodyState, entryState]
    rw [sPrelude_getLocal_of_not_mem _ _ _ (hsn p hpm), hg, clean_of_inRange hwty hr]
  refine ⟨Value.word w.val, bodyRuntime_lookup_param hp hn hw (hns p hpm), ?_, ?_⟩
  · rw [hget]; exact (valRel_word hwty).mpr rfl
  · rw [hget]; exact hr

/-! ## From the body proper to the function body -/

theorem body_call {table : FunctionTable} {ctx : Context} {cs : State} {frame : Frame}
    {ps : List SolParam} {bs : List PtrBinding} {ss : List SolStmt} {cprel cbody : List CStmt}
    {ns : List String} {r : Result} (hp : PreludeCorr table bs ss cprel ns)
    (hl : ∀ p ∈ ps, p.ty ≠ .address → ∃ w : SWord,
      (entryRuntime ctx cs frame).pushScope.lookupLocal? p.name = some (Value.word w.val))
    (h : StmtListEvals table ctx (bodyRuntime ctx cs frame bs ns) cbody r) :
    StmtEvals table ctx (entryRuntime ctx cs frame)
      (.block (ParamPrologue ps ++ [.skip, .block (cprel ++ cbody)]))
      ((r.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope) := by
  have h2 : StmtListEvals table ctx (entryRuntime ctx cs frame).pushScope.pushScope
      (cprel ++ cbody) r :=
    stmtListEvals_prelude hp (f := []) (rest := [[], frame]) rfl h
  exact stmtEvals_block (prologue_evals ps hl (stmtListEvals_cons_normal
    (stmtEvals_skip table ctx _) (stmtListEvals_singleton (stmtEvals_block h2))))

/-! ## Returned values -/

theorem coerceValue_cTyD {ty : SolType} (hty : isWordTy ty = true) {w : SWord}
    (hr : ty.inRange w = true) :
    (cTyD ty).coerceValue? (Value.word w.val) = some (Value.word w.val) := by
  cases ty with
  | uintN n =>
      simp only [isWordTy, decide_eq_true_eq] at hty
      simp [cTyD, cTy?, hty, SolidCore.Solidity.Source.Ty.coerceValue?]
  | address => rfl
  | bool =>
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      have : w.val = 0 ∨ w.val = 1 := by omega
      rcases this with h | h <;>
        simp [cTyD, cTy?, SolidCore.Solidity.Source.Ty.coerceValue?, h,
          SolidCore.Solidity.Source.wordEq, norm_of_lt (show (1 : Nat) < 2 ^ 256 by decide),
          norm_of_lt (show (0 : Nat) < 2 ^ 256 by decide)]
  | _ => simp [isWordTy] at hty

theorem coerceReturnBindings_typed {rt : Runtime} :
    ∀ {bs : List BindingDecl} {tys : List SolType} {ws : List SWord} {vs : List Value},
      bs.map (·.ty) = tys.map cTyD → (∀ ty ∈ tys, isWordTy ty = true) → TypedVals tys ws vs →
      SolidCore.Solidity.Source.coerceReturnBindings bs rt vs = .ok vs
  | [], [], [], [], _, _, _ => rfl
  | b :: bs, ty :: tys, w :: ws, v :: vs, hb, hw, ⟨hv, hr, hs⟩ => by
      simp only [List.map_cons, List.cons.injEq] at hb
      have hwty := hw ty (by simp)
      rw [valRel_word hwty] at hv; subst hv
      have ih := coerceReturnBindings_typed (rt := rt) hb.2 (fun t ht => hw t (by simp [ht])) hs
      simp only [SolidCore.Solidity.Source.coerceReturnBindings] at ih ⊢
      simp [SolidCore.Solidity.Source.coerceReturnBindings.coerce, hb.1, coerceValue_cTyD hwty hr,
        Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, ih, solidcore_simps]
  | [], _ :: _, _, _, hb, _, _ => by simp at hb
  | _ :: _, [], _, _, hb, _, _ => by simp at hb
  | _, [], _ :: _, _, _, _, h => h.elim
  | _, [], [], _ :: _, _, _, h => h.elim
  | _, _ :: _, [], _, _, _, h => h.elim
  | _, _ :: _, _ :: _, [], _, _, h => h.elim

theorem valsRel_untag : ∀ {tys : List SolType} {ws : List SWord} {vs : List Value},
    (∀ ty ∈ tys, isWordTy ty = true) → TypedVals tys ws vs →
    TypedVals tys ws (vs.map Value.untagFixedBytes)
  | [], [], [], _, _ => trivial
  | ty :: tys, w :: ws, v :: vs, hw, ⟨hv, hr, hs⟩ => by
      have hwty := hw ty (by simp)
      rw [valRel_word hwty] at hv; subst hv
      exact ⟨(valRel_word hwty).mpr (by simp [Value.untagFixedBytes]), hr, valsRel_untag (fun t ht => hw t (by simp [ht])) hs⟩

theorem typedVals_clean : ∀ {tys : List SolType} {ws : List SWord} {vs : List Value},
    (∀ ty ∈ tys, isWordTy ty = true) → TypedVals tys ws vs → List.zipWith SolType.clean tys ws = ws
  | [], [], [], _, _ => rfl
  | ty :: tys, w :: ws, v :: vs, hw, ⟨_, hr, hs⟩ => by
      simp [clean_of_inRange (hw ty (by simp)) hr,
        typedVals_clean (fun t ht => hw t (by simp [ht])) hs]

theorem acceptsValue_eq {cfn : FunctionDef} {fn : SolFunction} {ctx : Context} {st : SolState}
    (hPay : cfn.payable = fn.isPayable) (hValue : ctx.value = st.txEnv.msgValue.val) :
    cfn.acceptsValue ctx.value =
      !(!fn.isPayable && st.txEnv.msgValue != Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero) := by
  have hv := st.txEnv.msgValue.isLt
  simp only [FunctionDef.acceptsValue, hPay, hValue, SolidCore.Solidity.Source.wordEq,
    norm_of_lt hv, norm_of_lt (by decide : (0 : Nat) < 2 ^ 256)]
  generalize st.txEnv.msgValue = m at *
  rcases m with ⟨v, hv'⟩
  have hne : ¬ v = 0 → (⟨v, hv'⟩ : SWord) ≠
      ⟨0, Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus_pos⟩ :=
    fun h0 he => h0 (congrArg Fin.val he)
  cases fn.isPayable <;> by_cases h0 : v = 0
  all_goals first
    | (simp [Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero, h0]; done)
    | (have h1 : ((⟨v, hv'⟩ : SWord) !=
          ⟨0, Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus_pos⟩) = true :=
          bne_iff_ne.mpr (hne h0)
       have h2 : (v == 0) = false := by simpa using h0
       simp [Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero, h1, h2])


/-! ## Default return values (fall-through) -/

theorem inRange_zero {ty : SolType} (h : isWordTy ty = true) :
    ty.inRange Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero = true := by
  cases ty <;> simp_all [isWordTy, SolType.inRange, Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero]

theorem lookup_defaults : ∀ {bs : List BindingDecl} {b : BindingDecl},
    (bs.map (·.name)).Nodup → b ∈ bs →
      Frame.lookup? (bs.map BindingDecl.defaultBinding) b.name = some (BindingDecl.defaultBinding b).2
  | [], _, _, hb => by simp at hb
  | b' :: bs, b, hn, hb => by
      have hn1 : ∀ d, (BindingDecl.defaultBinding d).1 = d.name := by
        intro d; unfold BindingDecl.defaultBinding; split <;> rfl
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp [Frame.lookup?, hn1]
      · have hne : b'.name ≠ b.name := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
        simp [Frame.lookup?, hn1, hne, lookup_defaults hn.2 hb]

theorem defaultValue_cTyD {ty : SolType} (h : isWordTy ty = true) :
    (cTyD ty).defaultValue = Value.word 0 := by
  cases ty <;> simp_all [isWordTy, cTyD, cTy?, SolidCore.Solidity.Source.Ty.defaultValue]

theorem collectReturnBindings_zero {rt : Runtime} :
    ∀ {bs : List BindingDecl} {tys : List SolType}, bs.map (·.ty) = tys.map cTyD →
      (∀ ty ∈ tys, isWordTy ty = true) →
      (∀ b ∈ bs, rt.lookupLocal? b.name = some (Value.word 0)) →
      SolidCore.Solidity.Source.collectReturnBindings bs rt = .ok (bs.map (fun _ => Value.word 0))
  | [], [], _, _, _ => rfl
  | b :: bs, ty :: tys, hb, hw, hl => by
      simp only [List.map_cons, List.cons.injEq] at hb
      have hwty := hw ty (by simp)
      have h0 := coerceValue_cTyD hwty (inRange_zero hwty)
      have ih := collectReturnBindings_zero (rt := rt) hb.2 (fun t ht => hw t (by simp [ht]))
        (fun d hd => hl d (by simp [hd]))
      simp only [SolidCore.Solidity.Source.collectReturnBindings] at ih ⊢
      simp [SolidCore.Solidity.Source.collectReturnBindings.collect, hl b (by simp), hb.1,
        Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, ih,
        Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero] at h0 ⊢
      simp [h0, solidcore_simps]
  | [], _ :: _, hb, _, _ => by simp at hb
  | _ :: _, [], hb, _, _ => by simp at hb

theorem valsRel_zeros : ∀ {tys : List SolType} {bs : List BindingDecl},
    bs.length = tys.length → (∀ ty ∈ tys, isWordTy ty = true) →
    TypedVals tys (List.zipWith SolType.clean tys
        (tys.map (fun _ => Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero)))
      ((bs.map (fun _ => Value.word 0)).map Value.untagFixedBytes)
  | [], [], _, _ => trivial
  | ty :: tys, b :: bs, hl, hw => by
      have hwty := hw ty (by simp)
      refine ⟨?_, ?_, valsRel_zeros (by simpa using hl) (fun t ht => hw t (by simp [ht]))⟩
      · rw [clean_of_inRange hwty (inRange_zero hwty), valRel_word hwty]
        simp [Value.untagFixedBytes, Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero]
      · rw [clean_of_inRange hwty (inRange_zero hwty)]; exact inRange_zero hwty
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-! ## The entry relation -/

theorem body_stateRel {L : Layout} {table : FunctionTable} {m : Bool}
    {errs : List Compiler.CompilationModel.ErrorDef} {fn : SolFunction} {cfn : FunctionDef}
    {ptrs : List PtrBinding} {sdecls : List SolStmt} {cprel : List CStmt} {ns : List String}
    (hFn : FnCorr L table m errs fn cfn) (hp : PreludeCorr table ptrs sdecls cprel ns)
    (hns : (ns ++ fn.params.map (·.name)).Nodup)
    (hsn : (PtrBinding.snames ptrs ++ fn.params.map (·.name)).Nodup)
    {ctx : Context} {st : SolState} {cs : State} {argWords : List SWord} {rest : Frame}
    (hChecked : ctx.checked = true) (hSender : ctx.sender = st.txEnv.msgSender.val)
    (hValue : ctx.value = st.txEnv.msgValue.val) (hSelf : ctx.self = st.txEnv.thisAddress.val)
    (hSto : StorageRel st.exec cs) (hTr : TransientRel st.exec cs)
    (hRange : paramsInRange fn.params argWords = true) :
    StateRel (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) ptrs m)
      (bodyState st fn argWords ptrs) ctx
      (bodyRuntime ctx cs (paramFrame fn.params argWords ++ rest) ptrs ns) := by
  have hx := bodyState_exec_frame st fn argWords ptrs hFn.retsUnnamed
  rw [List.nodup_append] at hns hsn
  refine ⟨?_, ?_, ?_, ?_, ⟨by simp [hChecked, bodyState, entryState], hSender, hValue, hSelf⟩⟩
  · intro q
    rw [show (bodyRuntime ctx cs (paramFrame fn.params argWords ++ rest) ptrs ns).state =
      (entryRuntime ctx cs (paramFrame fn.params argWords ++ rest)).state from rfl,
      entryRuntime_loadSlot, hSto q, hx]; rfl
  · intro q
    rw [show (bodyRuntime ctx cs (paramFrame fn.params argWords ++ rest) ptrs ns).state =
      (entryRuntime ctx cs (paramFrame fn.params argWords ++ rest)).state from rfl,
      entryRuntime_loadTransientSlot, hTr q, hx]; rfl
  · exact body_localsRel hp hFn.paramsNodup hFn.paramsNamed hFn.paramTys hRange
      (fun p hp' hm => hns.2.2 _ hm _ (List.mem_map.mpr ⟨p, hp', rfl⟩) rfl)
      (fun p hp' hm => hsn.2.2 _ hm _ (List.mem_map.mpr ⟨p, hp', rfl⟩) rfl) m
  · exact body_ptrRel hp hns.1 hsn.1 _ m _

theorem prologue_lookups {ctx : Context} {cs : State} {fn : SolFunction} {argWords : List SWord}
    {rest : Frame} (hn : (fn.params.map (·.name)).Nodup)
    (hLen : argWords.length = fn.params.length) :
    ∀ p ∈ fn.params, p.ty ≠ .address → ∃ w : SWord,
      (entryRuntime ctx cs (paramFrame fn.params argWords ++ rest)).pushScope.lookupLocal? p.name =
        some (Value.word w.val) := by
  intro p hp _
  obtain ⟨w, hw⟩ := exists_mem_zip hLen hp
  refine ⟨w, ?_⟩
  show SolidCore.Solidity.Source.LocalEnv.lookup? [[], paramFrame fn.params argWords ++ rest] p.name = _
  simp [SolidCore.Solidity.Source.LocalEnv.lookup?, Frame.lookup?, lookup_paramFrame_append _ hn hw]

theorem rawWords_eq {vals : List SWord} {rs : List SolParam} {other : List SWord}
    (h : vals.length = rs.length) :
    (if vals.isEmpty && !rs.isEmpty then other else vals) = vals := by
  cases vals <;> cases rs <;> simp_all

/-- The fall-through case: SolidCore collects the untouched default return bindings. -/
theorem entry_cont {fn : SolFunction} {cfn : FunctionDef} {ctx : Context} {cs : State}
    {argWords : List SWord} {bs : List PtrBinding} {ns : List String} {rt' : Runtime}
    {stEnd : SolState} {P : SolidCore.Solidity.Source.Contract}
    (hretTys : ∀ r ∈ fn.returns, isWordTy r.ty = true) (hun : ∀ r ∈ fn.returns, r.name = "")
    (hcr : cfn.returns.map (·.ty) = fn.returns.map (fun r => cTyD r.ty))
    (href : ∀ b ∈ cfn.returns, b.isStorageRef = false)
    (hfresh : (cfn.returns.map (·.name) ++ fn.params.map (·.name)).Nodup)
    (hloc : rt'.locals = (bodyRuntime ctx cs (paramFrame fn.params argWords ++
      cfn.returnDefaultBindings) bs ns).locals)
    (hsto : StorageRel stEnd.exec rt'.state) :
    EntryResultRel P (fn.returns.map (·.ty)) cs
      (.ret (List.zipWith SolType.clean (fn.returns.map (·.ty))
        (collectNamedReturnWords stEnd.exec fn.returns)) stEnd)
      (some (cfn.callBodyResult cs (((Result.normal rt').mapRuntime Runtime.popScope).mapRuntime
        Runtime.popScope))) := by
  have hw : ∀ ty ∈ fn.returns.map (·.ty), isWordTy ty = true := by
    intro ty hty; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hty; exact hretTys r hr
  have hcr' : cfn.returns.map (·.ty) = (fn.returns.map (·.ty)).map cTyD := by simp [hcr]
  rw [List.nodup_append] at hfresh
  have hl : ∀ b ∈ cfn.returns, rt'.popScope.popScope.lookupLocal? b.name = some (Value.word 0) := by
    intro b hb
    have hm : b.ty ∈ cfn.returns.map (·.ty) := List.mem_map_of_mem hb
    rw [hcr] at hm
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    have hnp : b.name ∉ fn.params.map (·.name) :=
      fun h => hfresh.2.2 _ (List.mem_map_of_mem hb) _ h rfl
    simp [Runtime.popScope, hloc, bodyRuntime, Runtime.lookupLocal?,
      SolidCore.Solidity.Source.LocalEnv.lookup?, lookup_paramFrame_not_mem _ hnp,
      FunctionDef.returnDefaultBindings, lookup_defaults hfresh.1 hb, BindingDecl.defaultBinding,
      href b hb, ← he, defaultValue_cTyD (hretTys r hr)]
  have hc := collectReturnBindings_zero hcr' hw hl
  have hlen : cfn.returns.length = (fn.returns.map (·.ty)).length := by
    rw [← List.length_map (f := (·.ty)), hcr', List.length_map]
  simp only [Result.mapRuntime, FunctionDef.callBodyResult, FunctionDef.collectReturns, hc,
    EntryResultRel, collectNamedReturnWords_unnamed _ _ hun]
  refine ⟨hsto, ?_⟩
  have := valsRel_zeros hlen hw (bs := cfn.returns)
  simp only [List.map_map, Function.comp_def] at this ⊢
  exact this

/-- An explicit `return`: both sides return the typed values. -/
theorem entry_ret {fn : SolFunction} {cfn : FunctionDef} {cs : State} {rt' : Runtime}
    {vals : List SWord} {vs : List Value} {stEnd : SolState} {P : SolidCore.Solidity.Source.Contract}
    (hretTys : ∀ r ∈ fn.returns, isWordTy r.ty = true)
    (hcr : cfn.returns.map (·.ty) = fn.returns.map (fun r => cTyD r.ty))
    (htv : TypedVals (fn.returns.map (·.ty)) vals vs) (hsto : StorageRel stEnd.exec rt'.state) :
    EntryResultRel P (fn.returns.map (·.ty)) cs
      (let rawWords :=
          if vals.isEmpty && !fn.returns.isEmpty then collectNamedReturnWords stEnd.exec fn.returns
          else vals
        if rawWords.length != (fn.returns.map (·.ty)).length then .rev [] stEnd.exec.checkpoint
        else .ret (List.zipWith SolType.clean (fn.returns.map (·.ty)) rawWords) stEnd)
      (some (cfn.callBodyResult cs (((Result.returned rt' vs).mapRuntime Runtime.popScope).mapRuntime
        Runtime.popScope))) := by
  have hw : ∀ ty ∈ fn.returns.map (·.ty), isWordTy ty = true := by
    intro ty hty; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hty; exact hretTys r hr
  have hcr' : cfn.returns.map (·.ty) = (fn.returns.map (·.ty)).map cTyD := by simp [hcr]
  obtain ⟨hl1, hl2⟩ := htv.length
  have hlr : vals.length = fn.returns.length := by simpa using hl1
  simp only [rawWords_eq hlr, hl1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    typedVals_clean hw htv, Result.mapRuntime, FunctionDef.callBodyResult]
  by_cases hv : vs.isEmpty
  · have hv0 : vs = [] := List.isEmpty_iff.mp hv
    subst hv0
    have hr0 : fn.returns = [] := List.eq_nil_of_length_eq_zero (by simpa using hl2.symm)
    have hc0 : cfn.returns = [] := by
      have := congrArg List.length hcr; simpa [hr0] using this
    have hvals : vals = [] := List.eq_nil_of_length_eq_zero (by simp [hlr, hr0])
    subst hvals
    simp [hc0, hr0, FunctionDef.collectReturns, SolidCore.Solidity.Source.collectReturnBindings,
      SolidCore.Solidity.Source.collectReturnBindings.collect, EntryResultRel]
    exact ⟨hsto, trivial⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, FunctionDef.coerceReturnValues,
      coerceReturnBindings_typed hcr' hw htv, EntryResultRel]
    exact ⟨hsto, valsRel_untag hw htv⟩

/-- The body proper and the SolAST state it starts in, once the call is accepted. -/
theorem evalStmtList_body {table : FunctionTable} {fn : SolFunction} {ptrs : List PtrBinding}
    {sdecls sbody : List SolStmt} {cprel : List CStmt} {ns : List String}
    (hp : PreludeCorr table ptrs sdecls cprel ns) (hsb : fn.body = sdecls ++ sbody)
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (st : SolState) (argWords : List SWord) :
    evalStmtList fuel c oracle assumed none (entryState st fn argWords) fn.body =
      evalStmtList fuel c oracle assumed none (bodyState st fn argWords ptrs) sbody := by
  rw [hsb, evalStmtList_append_cont _ _ _ _ _ _ (evalStmtList_prelude hp _)]; rfl

/-- **Entry-point simulation**: SolAST's `evalEntry` and SolidCore's `FunctionDef.call?`
    agree on status, typed return values, revert bytes and final storage, at every
    sufficiently large SolidCore fuel. -/
theorem entry_sim {P : SolidCore.Solidity.Source.Contract} {L : Layout} {table : FunctionTable}
    {m : Bool} {c : SolContract} {errs : List Compiler.CompilationModel.ErrorDef}
    {fn : SolFunction} {cfn : FunctionDef} {fuel : Nat}
    {oracle : DenoteOracle} {assumed : AssumedSemantics} {ctx : Context} {st : SolState}
    {cs : State} {argWords : List SWord}
    (hFn : FnCorr L table m errs fn cfn) (hL : ctx.storageFields = L)
    (hCE : CustomErrorsAgree oracle c errs ctx P) (hMap : m = true → MappingSlotAgrees oracle)
    (hChecked : ctx.checked = true)
    (hSender : ctx.sender = st.txEnv.msgSender.val) (hValue : ctx.value = st.txEnv.msgValue.val)
    (hSelf : ctx.self = st.txEnv.thisAddress.val)
    (hSto : StorageRel st.exec cs) (hTr : TransientRel st.exec cs)
    (hRange : paramsInRange fn.params argWords = true)
    (hNF : evalEntry fuel c oracle assumed fn argWords st ≠ .outOfFuel) :
    ∃ n, ∀ k, n ≤ k → EntryResultRel P (fn.returns.map (·.ty)) cs
      (evalEntry fuel c oracle assumed fn argWords st)
      (cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val))) := by
  obtain ⟨ptrs, sdecls, cprel, ns, sbody, cbody, hp, hns, hsn, hsb, hcb, hbody⟩ := hFn.body
  have hAccEq := acceptsValue_eq hFn.payable hValue (cfn := cfn) (ctx := ctx)
  cases hpay : (!fn.isPayable && st.txEnv.msgValue !=
      Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero) with
  | true =>
      rw [hpay] at hAccEq
      refine ⟨0, fun k _ => ?_⟩
      rw [call?_of_rejectValue hAccEq]
      simp [evalEntry, hpay, EntryResultRel,
        SolidCore.Solidity.Source.ABI.Contract.encodeRevertData?]
  | false =>
      rw [hpay] at hAccEq
      have hLen := paramsInRange_length hRange
      rw [evalEntry_eq hpay hRange hFn.noModifiers, evalStmtList_body hp hsb] at hNF ⊢
      have hFrame : cfn.initialFrame? (argWords.map (fun w => Value.word w.val)) =
          some (paramFrame fn.params argWords ++ cfn.returnDefaultBindings) := by
        simp [FunctionDef.initialFrame?, hFn.params, bindArgs_params _ _ hLen]
      have hInner := stmtList_sim (P := P) (table := table) (fuel := fuel) (oracle := oracle)
        (assumed := assumed) hbody hL hCE hMap (body_stateRel (rest :=
          cfn.returnDefaultBindings) hFn hp hns hsn hChecked hSender hValue hSelf hSto hTr hRange)
      have hCall := fun {r} (h : StmtListEvals table ctx (bodyRuntime ctx cs
          (paramFrame fn.params argWords ++ cfn.returnDefaultBindings) ptrs ns) cbody r) =>
        call?_of_bodyEvals hAccEq hFrame (hcb ▸ body_call hp
          (prologue_lookups hFn.paramsNodup hLen) h)
      revert hInner hNF
      cases evalStmtList fuel c oracle assumed none (bodyState st fn argWords ptrs) sbody with
      | cont stEnd =>
          rintro _ ⟨rt', hev, hc⟩
          obtain ⟨n, hn⟩ := hCall hev
          refine ⟨n, fun k hk => ?_⟩
          rw [hn k hk]
          exact entry_cont hFn.retTys hFn.retsUnnamed hFn.cReturns hFn.cRetsRef hFn.cRetsFresh
            hc.locals hc.rel.storage
      | ret vals stEnd =>
          rintro _ ⟨rt', vs, hev, hs, htv⟩
          obtain ⟨n, hn⟩ := hCall hev
          refine ⟨n, fun k hk => ?_⟩
          rw [hn k hk]
          exact entry_ret hFn.retTys hFn.cReturns htv hs
      | rev bytes cp =>
          rintro _ ⟨rt', rd, hev, hr, _⟩
          obtain ⟨n, hn⟩ := hCall hev
          refine ⟨n, fun k hk => ?_⟩
          rw [hn k hk]
          exact ⟨hr, rfl⟩
      | outOfFuel => intro h _; exact absurd rfl h

end VeritySolidCore.Bridge
