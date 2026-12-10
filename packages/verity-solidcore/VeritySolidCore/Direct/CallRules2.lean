import VeritySolidCore.Direct.PtrRules

/-!
# Calls returning an environment word

A callee that returns `msg.sender`, `address(this)` or a constant (`_msgSender()`, a
`pure` offset) is inlined by the model without a binding: the caller's later reads use the
environment word itself. SolidCore's target local then holds that word (an environment link).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- **A call returning an environment word** `w` into the target local `t`. -/
theorem stmtOK_callEnv {md : Mode} {g t : String} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {rvG : Bool}
    {w : EnvW} {bits : Nat} (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) (ht : S.holdsWord t = true) (hw : w.ok = true)
    (hbody : StmtOK X (calleeScope G.params srcs none S.smallArr S.consts) SG' false rvG (.callee [(w.mexpr, bits)])
      msG G.body) :
    StmtOK X S { (S.dropC t).addEnv (t, w) with
        fmp := if msG.isEmpty then S.fmp else none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ (hRG.mono (calleeScope_le_fmp_consts _ _ _ _ _))
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  obtain ⟨w0, hw0⟩ := hR.word_of_holds ht
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, -⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw' : ws = [w.val d0] := by
      simp only [List.map_cons, List.map_nil] at hws
      rw [denoteEvalExprList_cons, EnvW.eval hE hw, denoteEvalExprList_nil] at hws
      simp at hws
      exact hws.symm
    subst hw'; subst hvs
    obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (w.val d0)) hw0
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_one hG hb hw0 hL)) nofun, rfl, ?_, Shape.assign hL⟩
    have hR' := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb
      (if msG.isEmpty then S.fmp else none) (fun fp hfp => by
        cases hms : msG with
        | nil =>
            rw [hms] at hx hfp
            rw [execStmtList_nil] at hx; cases hx
            exact hR.fmp fp (by simpa using hfp)
        | cons _ _ => simp [hms] at hfp) SG'.smallArr hsa
    exact (hR'.assignC (rt := { rt' with locals := rt.locals }) hL hlk).addEnv
      (by simpa [Runtime.lookupLocal?] using hx')
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' => exact absurd ho.1 Bool.false_ne_true

/-- A callee returning one value its declared type keeps unchanged. -/
theorem finish_returned_coe {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    {L L' : LocalEnv} {r : Runtime} {t : String} {w0 w : Word}
    (hc : b.ty.coerceValue? (Value.word w) = some (Value.word w))
    (ht : LocalEnv.lookup? L t = some (Value.word w0))
    (hL : LocalEnv.assign? L t (Value.word w) = some L') :
    internalCallFinish G [t] L (.returned r [Value.word w]) =
      pure (.normal { r with locals := L' }) := by
  simp [internalCallFinish, hG, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_word, hc, internalCallAssign, Runtime.assignNamedValuesRef?,
    Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, ht, hL,
    Value.coerceLike?, Ty.coerceValue?, solidcore_simps]

/-- **A call returning one value** (a word, or a `bool`) into the target local `t`, which
    then holds the model binding `m` the inlined slice computed. -/
theorem stmtOK_callOneC {md : Mode} {g t m : String} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {rvG : Bool}
    {bits : Nat} (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b])
    (hb : ∀ w, w < 2 ^ bits → b.ty.coerceValue? (Value.word w) = some (Value.word w))
    (ht : S.holdsWord t = true)
    (hbody : StmtOK X (calleeScope G.params srcs none S.smallArr S.consts) SG' false rvG (.callee [(.localVar m, bits)])
      msG G.body) :
    StmtOK X S { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ (hRG.mono (calleeScope_le_fmp_consts _ _ _ _ _))
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  obtain ⟨w0, hw0⟩ := hR.word_of_holds ht
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [lookupValue d'.bindings m] := by
      simp only [List.map_cons, List.map_nil] at hws
      rw [denoteEvalExprList_cons, eval_localVar, denoteEvalExprList_nil] at hws
      simp at hws
      exact hws.symm
    subst hw; subst hvs
    obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m)) hw0
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_coe hG (hb _ hfit.1) hw0 hL)) nofun, rfl, ?_, Shape.assign hL⟩
    have hR' := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb none
      (by intro _ h; cases h) SG'.smallArr hsa
    exact (hR'.assignC (rt := { rt' with locals := rt.locals }) hL hlk).addLocal
      (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx') hfit.1
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' => exact absurd ho.1 Bool.false_ne_true

theorem coerce_bool_word {w : Nat} (hw : w < 2 ^ 1) :
    Ty.bool.coerceValue? (Value.word w) = some (Value.word w) := by
  have : w = 0 ∨ w = 1 := by omega
  rcases this with rfl | rfl <;> simp [Ty.coerceValue?, wordEq, solidcore_simps]

/-! ## A model-only binding of a linked value -/

theorem exprEvals_unique {ctx : Context} {rt rt1 rt2 : Runtime} {e : CExpr} {v1 v2 : Value}
    (h1 : ExprEvals ctx rt e v1 rt1) (h2 : ExprEvals ctx rt e v2 rt2) : v1 = v2 := by
  have h := (h1 _ (Nat.lt_succ_self _)).symm.trans (h2 _ (Nat.lt_succ_self _))
  simp only [pure, EvmCompiler.Simulation.Interaction.pure,
    EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1

/-- **A model `let t := e`** with no SolidCore counterpart, `e` evaluating to the word a
    SolidCore local `c` holds (a linked local: the importer evaluates a left operand before
    SolidCore's hoisted right operand; or an environment word: the importer initialises a named
    return `value := 0`, which SolidCore's frame holds by default): `t` is linked to `c`. -/
theorem stmtListOK_mlet {S2 : DScope} {ft rv : Bool} {md : Mode} {t c : String} {e : MExpr}
    {b : Nat} {ms : List MStmt} {ss : List CStmt}
    (hx : ExprOK X S [] e (.var c) b true) (hh : S.holdsWord c = true)
    (ht : t ∉ S.mnames) (h : StmtListOK X (S.addLocal ⟨t, c, b, false⟩) S2 ft rv md ms ss) :
    StmtListOK X S S2 ft rv md (.letVar t e :: ms) ss := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ := hx.cont hR
  rw [execStmtList_nil] at hx1; cases hx1
  obtain ⟨_, hlk⟩ := hR.word_of_holds hh
  have hvv := exprEvals_unique hce (exprEvals_var_word (ctx := X.ctx) hlk)
  simp only [Value.word.injEq] at hvv
  have hR2 := (hR.bind v ht).addLocal (l := ⟨t, c, b, false⟩)
    (by simp only [LocalLink.val, Bool.false_eq_true, ↓reduceIte, lookupValue_bindValue_eq]; rw [hlk, hvv])
    (by simpa using hvb)
  obtain ⟨r, hr, ho⟩ := h d0 _ rt hR2
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_cons, exec_letVar hv]
  exact ho

/-- A model expression that always evaluates: a literal or a binding read. -/
def totalE : MExpr → Bool
  | .literal _ | .localVar _ | .param _ => true
  | _ => false

theorem totalE_eval {e : MExpr} (h : totalE e = true) (d : DenoteState) :
    ∃ v, evalExpr X.oracle X.fields d e = some v := by
  unfold totalE at h
  split at h
  · exact ⟨_, eval_literal _⟩
  · exact ⟨_, eval_localVar _⟩
  · exact ⟨_, eval_param _⟩
  · cases h

/-- **A dead model `let t := e`** (a copy the importer binds and nothing related reads, such as
    the unused result of an inlined call): `t` is fresh, so the relation is unchanged. -/
theorem stmtListOK_deadLet {S2 : DScope} {ft rv : Bool} {md : Mode} {t : String} {e : MExpr}
    {ms : List MStmt} {ss : List CStmt} (he : totalE e = true) (ht : t ∉ S.mnames)
    (h : StmtListOK X S S2 ft rv md ms ss) :
    StmtListOK X S S2 ft rv md (.letVar t e :: ms) ss := by
  intro d0 d rt hR
  obtain ⟨v, hv⟩ := totalE_eval he d
  obtain ⟨r, hr, ho⟩ := h d0 _ rt (hR.bind v ht)
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_cons, exec_letVar hv]
  exact ho

end VeritySolidCore.Direct
