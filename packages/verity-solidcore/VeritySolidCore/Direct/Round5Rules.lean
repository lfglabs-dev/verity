import VeritySolidCore.Direct.FB32Rules
import VeritySolidCore.Direct.ControlRules
import VeritySolidCore.Direct.CallRules2
import VeritySolidCore.Direct.UncheckedRules

/-!
# Direct rules (Round 5): error-argument preludes and two-value callee returns

* `stmtOK_revertCustomArgs`: `revert E(cargs)` against `pa ++ [.requireError (.literal 0) E args]`
  with an argument prelude `pa` (`ExprsOK`).
* `stmtOK_requireCustomArgs`: `require(cc, E(cargs))` against `pc ++ pa ++ [.requireError ec E args]`
  where `ec` survives `pa`.
* `stmtOK_retCalleeMany`: `return (e₁, …, eₖ)` inside a callee, matching `.callee (es.zip bs)`.
* `stmtOK_callTwo`: internal call returning two values (word or `bool`) into distinct targets
  `[t₁, t₂]`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

theorem exprListEvals_of_forall2 {ctx : Context} {rt : Runtime} :
    ∀ {ces : List CExpr} {ws : List Nat},
      List.Forall₂ (fun ce w => ExprEvals ctx rt ce (Value.word w) rt) ces ws →
      ExprListEvals ctx rt ces (ws.map Value.word) rt
  | [], [], .nil => exprListEvals_nil ctx rt
  | _ :: _, _ :: _, .cons h1 hs => exprListEvals_cons h1 (exprListEvals_of_forall2 hs)

/-- **`revert E(args)`** with a non-reverting model prelude `pa` for the arguments. -/
theorem stmtOK_revertCustomArgs {S' : DScope} {md : Mode} {name : String}
    {pa : List MStmt} {args : List MExpr} {cargs : List CExpr} {bits : List Nat}
    {decl : ErrorDecl} (hargs : ExprsOK X S pa args cargs bits) (hE : ErrorAgrees X name bits)
    (hdecl : X.ctx.errorDecl? name = some decl) (hf : WordTys decl.fields)
    (hlen : decl.fields.length = bits.length) :
    StmtOK X S S' false false md (pa ++ [.requireError (.literal 0) name args])
      (.revert name cargs) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, ws, hws, hfit, hces⟩ := hargs d0 d rt hR
  obtain ⟨bytes, hb, hrel⟩ := hE ws hfit
  refine ⟨_, stmtEvals_revert_custom (exprListEvals_of_forall2 hces)
    (materializeForValueUseList_words _ _ ws) hdecl
    (coerceTuple_words hf (by rw [hlen, wordsFit_length hfit])), ?_⟩
  rw [execStmtList_append_continue _ hx, execStmtList_singleton,
    exec_requireError_false (by rw [eval_literal]; rfl) hws (by rw [hR1.errors]; exact hb)]
  exact hrel

theorem requireArgs_cont {md : Mode} {pc pa : List MStmt} {ec : MExpr} {cc : CExpr} {bc : Nat}
    {name : String} {args : List MExpr} {cargs : List CExpr} {bits : List Nat}
    (hbc : bc ≤ 256) (hargs : ExprsOK X S pa args cargs bits)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pa) ec = true)
    (hE : ErrorAgrees X name bits) {d0 d d1 : DenoteState} {rt : Runtime} {v : Nat}
    (hx : execStmtList X.oracle X.fields d pc = .continue d1) (hR1 : SRel X S d0 d1 rt)
    (hv : evalExpr X.oracle X.fields d1 ec = some v) (hvb : v < 2 ^ bc)
    (hcc : ExprEvals X.ctx rt cc (Value.word v) rt) :
    ∃ r, StmtEvals X.table X.ctx rt (.requireCustom cc name cargs) r ∧
      OutRel X S d0 [] true false md rt
        (execStmtList X.oracle X.fields d (pc ++ pa ++ [.requireError ec name args])) r := by
  have hv256 := pow_mono_lt hvb hbc
  obtain ⟨d2, hxa, hR2, ws, hws, hfit, hces⟩ := hargs d0 d1 rt hR1
  have hv2 : evalExpr X.oracle X.fields d2 ec = some v := (eval_stable hR1 hR2 hxa hst).trans hv
  have hces' := exprListEvals_of_forall2 hces
  rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx, hxa]),
    execStmtList_singleton]
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨bytes, hb, hrel⟩ := hE ws hfit
    refine ⟨_, stmtEvals_requireCustom_false hcc hces' (expectWord_of_lt hv256)
      (by rw [wordTruthy_of_lt hv256]; rfl) (materializeForValueUseList_words _ _ ws), ?_⟩
    rw [exec_requireError_false hv2 hws (by rw [hR2.errors]; exact hb)]
    exact hrel
  · refine ⟨_, stmtEvals_requireCustom_true hcc hces' (expectWord_of_lt hv256)
      (by rw [wordTruthy_of_lt hv256]; simp [h0]), ?_⟩
    rw [exec_requireError_true hv2 h0]
    exact ⟨rfl, hR2, Shape.refl _ _⟩

/-- **`require(c, E(args))`** with a non-reverting model prelude `pa` for the error arguments. -/
theorem stmtOK_requireCustomArgs {md : Mode} {pc pa : List MStmt} {ec : MExpr} {cc : CExpr}
    {bc : Nat} {nc : Bool} {name : String} {args : List MExpr} {cargs : List CExpr}
    {bits : List Nat} (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (hargs : ExprsOK X S pa args cargs bits)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pa) ec = true)
    (hE : ErrorAgrees X name bits) :
    StmtOK X S S true false md (pc ++ pa ++ [.requireError ec name args])
      (.requireCustom cc name cargs) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · exact requireArgs_cont hbc hargs hst hE hx hR1 hv hvb hcc
  · refine ⟨_, stmtEvals_requireCustom_cond_reverts hrev, ?_⟩
    rw [List.append_assoc, execStmtList_append_revertWithData _ hx]
    exact hrel

/-! ## Multi-value callee returns and two-value internal calls -/

/-- **`return (e₁, …, eₖ)`** inside a callee, matching `.callee (es.zip bs)`. -/
theorem stmtOK_retCalleeMany {pre : List MStmt} {es : List MExpr} {ces : List CExpr}
    {bs : List Nat} (h : ExprsOK X S pre es ces bs) (hlen : es.length = bs.length)
    (hvar : ∀ ce ∈ ces, ∀ x, ce = .var x → S.holdsWord x = true) :
    StmtOK X S S false true (.callee (es.zip bs)) pre (.returnValues ces) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, ws, hl, hfit, hces⟩ := h d0 d rt hR
  refine ⟨_, stmtEvals_returnValues (retList_of_forall2 hR1 hvar hces), ?_⟩
  rw [hx]
  have hf : (es.zip bs).map Prod.fst = es := List.map_fst_zip (by omega)
  have hs : (es.zip bs).map Prod.snd = bs := List.map_snd_zip (by omega)
  exact ⟨rfl, ⟨ws, by rw [hf]; exact hl, rfl, by rw [hs]; exact hfit⟩,
    hR1.storage, hR1.env, hR1.errors, hR1.imm.1, hR1.logs, hR1.cleanBool, hR1.smallArr⟩

theorem finish_returned_two {G : InternalFunction} {b1 b2 : BindingDecl}
    (hG : G.returns = [b1, b2]) {L L1 L2 : LocalEnv} {r : Runtime} {t1 t2 : String}
    {w01 w02 w1 w2 : Word}
    (hc1 : b1.ty.coerceValue? (Value.word w1) = some (Value.word w1))
    (hc2 : b2.ty.coerceValue? (Value.word w2) = some (Value.word w2))
    (ht1 : LocalEnv.lookup? L t1 = some (Value.word w01))
    (hL1 : LocalEnv.assign? L t1 (Value.word w1) = some L1)
    (ht2 : LocalEnv.lookup? L1 t2 = some (Value.word w02))
    (hL2 : LocalEnv.assign? L1 t2 (Value.word w2) = some L2) :
    internalCallFinish G [t1, t2] L (.returned r [Value.word w1, Value.word w2]) =
      pure (.normal { r with locals := L2 }) := by
  simp [internalCallFinish, hG, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_word, hc1, hc2, internalCallAssign, Runtime.assignNamedValuesRef?,
    Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, ht1, hL1, ht2, hL2,
    Value.coerceLike?, solidcore_simps]

theorem evalList_two {d : DenoteState} {m1 m2 : String} {ws : List Nat}
    (h : evalExprList X.oracle X.fields d [.localVar m1, .localVar m2] = some ws) :
    ws = [lookupValue d.bindings m1, lookupValue d.bindings m2] := by
  rw [denoteEvalExprList_cons, eval_localVar, denoteEvalExprList_cons, eval_localVar,
    denoteEvalExprList_nil] at h
  simp at h
  exact h.symm

/-- **A call returning two values** (words or `bool`s) into distinct targets `[t1, t2]`. -/
theorem stmtOK_callTwo {md : Mode} {g t1 t2 m1 m2 : String} {as : List String}
    {G : InternalFunction} {b1 b2 : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt}
    {SG' : DScope} {rvG : Bool} {k1 k2 : Nat}
    (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b1, b2]) (hne : t1 ≠ t2)
    (hb1 : ∀ w, w < 2 ^ k1 → b1.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hb2 : ∀ w, w < 2 ^ k2 → b2.ty.coerceValue? (Value.word w) = some (Value.word w))
    (ht1 : S.holdsWord t1 = true) (ht2 : S.holdsWord t2 = true)
    (hbody : StmtOK X (calleeScope G.params srcs none S.smallArr) SG' false rvG
      (.callee [(.localVar m1, k1), (.localVar m2, k2)]) msG G.body) :
    StmtOK X S { ((((S.dropC t1).dropC t2).addLocal ⟨m1, t1, k1, false⟩).addLocal ⟨m2, t2, k2, false⟩)
      with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t1, t2] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ (hRG.mono (calleeScope_le_fmp _ _ _ _ _))
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  obtain ⟨w01, hw01⟩ := hR.word_of_holds ht1
  obtain ⟨w02, hw02⟩ := hR.word_of_holds ht2
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    simp only [List.map_cons, List.map_nil] at hws hfit
    have hw := evalList_two hws
    subst hw; subst hvs
    obtain ⟨L1, hL1, hx1, hlk1⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m1)) hw01
    have hw02' : LocalEnv.lookup? L1 t2 = some (Value.word w02) := by
      rw [hlk1 t2 hne.symm]; exact hw02
    obtain ⟨L2, hL2, hx2, hlk2⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m2)) hw02'
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_two hG (hb1 _ hfit.1) (hb2 _ hfit.2.1) hw01 hL1 hw02' hL2)) nofun,
      rfl, ?_, (Shape.assign (D := []) hL1).trans (Shape.assign (D := []) hL2)⟩
    have hR' := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb none
      (by intro _ h; cases h) SG'.smallArr hsa
    have hR1 := hR'.assignC (rt := { rt' with locals := rt.locals }) hL1 hlk1
    have hR2 := hR1.assignC (rt := { rt' with locals := L1 }) hL2 hlk2
    exact (hR2.addLocal (by simp [Runtime.lookupLocal?, LocalLink.val, hlk2 t1 hne, hx1])
      hfit.1).addLocal (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx2) hfit.2.1
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' => exact absurd ho.1 Bool.false_ne_true

/-- **A call to a void callee** from either checked or unchecked mode: SolidCore resets the
    callee's mode to `checked := true`. -/
theorem stmtOK_callVoidAny {md : Mode} {g : String} {as : List String} {G : InternalFunction}
    {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {ftG rvG : Bool}
    (hlk : X.table.lookup? g = some G) (hps : ParamSrcs G.params srcs)
    (hnd : (G.params.map (·.name)).Nodup) (hlen : G.params.length = srcs.length)
    (hlinks : ArgsLinked S as srcs) (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hG : G.returns = [])
    (hbody : StmtOK X.chk (calleeScope G.params srcs S.fmp S.smallArr S.consts) SG' ftG rvG (.callee []) msG G.body) :
    StmtOK X S { S with fmp := if rvG then none else SG'.fmp, smallArr := SG'.smallArr } true false md msG
      (callStmt [] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hps hnd hlen hlinks
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG.chk
  dsimp only [DCtx.chk] at hr ho
  rw [declsOf_call]
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hlk hfr hr
      (finish_normal_void hG _ _)) nofun, rfl, ?_, Shape.refl _ _⟩
    exact hR.restore hx hfresh ho.2.1.storage ho.2.1.env ho.2.1.errors ho.2.1.imm.1 ho.2.1.logs
      ho.2.1.cleanBool (if rvG then none else SG'.fmp)
      (fun fp hfp => by cases rvG with | true => cases hfp | false => exact ho.2.1.fmp fp hfp)
      SG'.smallArr ho.2.1.smallArr
  case «continue».returned d' rt' vs =>
    obtain ⟨hrv, ⟨ws, hws, hvs, _⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [] := by
      simp only [List.map_nil, denoteEvalExprList_nil, Option.some.injEq] at hws; exact hws.symm
    subst hw; subst hvs; subst hrv
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hlk hfr hr
      (finish_returned_void hG _ _)) nofun, rfl,
      hR.restore hx hfresh hst hE herr himm hlog hcb none (by intro _ h; cases h) SG'.smallArr hsa,
      Shape.refl _ _⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hlk hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩

/-- **Non-returning `captureReturn ts body`** (e.g. an inlined modifier body that never returns to a
    caller). -/
theorem stmtOK_captureVoid {S' : DScope} {ft : Bool} {md : Mode} {ts : List String}
    {ms : List MStmt} {body : CStmt}
    (h : StmtOK X S S' ft false (.callee []) ms body) (hd : declsOf body = []) :
    StmtOK X S S' ft false md ms (.captureReturn ts body) := by
  intro d0 d rt hR
  obtain ⟨r, hr, ho⟩ := h d0 d rt hR
  have hdecls : declsOf (.captureReturn ts body) = [] := rfl
  rw [hdecls]; rw [hd] at ho
  revert ho
  cases hx : execStmtList X.oracle X.fields d ms <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    exact ⟨_, stmtEvals_captureReturn hr nofun, ho⟩
  case «continue».returned => exact absurd ho.1 Bool.false_ne_true
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn hr nofun, ho⟩

end VeritySolidCore.Direct
