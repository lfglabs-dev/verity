import VeritySolidCore.Direct.Round5Rules
import VeritySolidCore.Direct.CallRules3

/-!
# D15b: General multi-value internal calls (`stmtOK_callMany`)

Generalizes `stmtOK_callTwo` from 2-return callees to arbitrary `k ≥ 1`-return callees returning
word-typed (`uint*` / `address` / `bool`) values into distinct caller locals `t₁, …, tₖ`.
Also exposes `calleeScopeMany`, which puts all named non-storage-ref return bindings into `envs`
as `EnvW.lit 0` (matching SolidCore's `returnDefaultBindings`), so callees with named return
variables that exit via `return (e₁, …, eₖ)` can read or assign their named returns.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- Add a list of `(t, m, k)` return links to a scope, dropping shadowed `t`s. -/
def addRetLocals : DScope → List (String × String × Nat) → DScope
  | S, [] => S
  | S, (t, m, k) :: rest => addRetLocals ((S.dropC t).addLocal ⟨m, t, k, false⟩) rest

/-- Callee scope with all non-storage-ref return bindings initialized to `0` in `envs`. -/
def calleeScopeMany (ps : List BindingDecl) (srcs : List ArgSrc) (rets : List BindingDecl)
    (sa : List Nat := []) (consts : List (String × EnvW) := []) : DScope :=
  rets.foldl (fun s b => s.addEnv (b.name, .lit 0)) (calleeScope ps srcs none sa consts)

private theorem calleeScope_le_fmp_consts (ps : List BindingDecl) (srcs : List ArgSrc)
    (fmp : Option Nat) (sa : List Nat) (cs : List (String × EnvW)) :
    (calleeScope ps srcs none sa cs).Le (calleeScope ps srcs fmp sa cs) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   (fun _ h => by cases h), fun _ h => h⟩

theorem defaultValue_word_or_bool {ty : Ty}
    (h : ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool) :
    ty.defaultValue = Value.word 0 := by
  rcases h with rfl | rfl | rfl <;> simp [Ty.defaultValue]

private theorem frame_lookup_defaultBindings {rets : List BindingDecl} {b : BindingDecl}
    (hnd : (rets.map (·.name)).Nodup) (hb : b ∈ rets)
    (hsr : b.isStorageRef = false)
    (hty : b.ty = Ty.uint256 ∨ b.ty = Ty.address ∨ b.ty = Ty.bool) :
    Frame.lookup? (rets.map BindingDecl.defaultBinding) b.name = some (Value.word 0) := by
  induction rets with
  | nil => cases hb
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [BindingDecl.defaultBinding, hsr, Frame.lookup?, defaultValue_word_or_bool hty]
    · have hne : r.name ≠ b.name := fun heq => hnd.1 ⟨b, hb, heq.symm⟩
      simp only [List.map_cons, Frame.lookup?, BindingDecl.defaultBinding]
      have hfst : (if r.isStorageRef then (r.name, Value.storageRef uninitializedStorageReturnTarget)
        else (r.name, r.ty.defaultValue)).1 = r.name := by split <;> rfl
      rw [hfst, if_neg hne]
      exact ih hnd.2 hb

private theorem srel_foldl_addEnv {d0 d : DenoteState} {rt : Runtime} {S0 : DScope}
    {bs : List BindingDecl} (hR : SRel X S0 d0 d rt)
    (h : ∀ b ∈ bs, rt.lookupLocal? b.name = some (Value.word 0)) :
    SRel X (bs.foldl (fun s b => s.addEnv (b.name, .lit 0)) S0) d0 d rt := by
  induction bs generalizing S0 with
  | nil => exact hR
  | cons b bs ih =>
    exact ih (hR.addEnv (h b (by simp))) (fun b' hb' => h b' (by simp [hb']))

/-- Entering a callee with `calleeScopeMany`. -/
theorem call_enterMany {d0 d : DenoteState} {rt : Runtime} {g : String} {as : List String}
    {msG : List MStmt} {G : InternalFunction} {srcs : List ArgSrc}
    (hR : SRel X S d0 d rt) (hc : CallOK X S g as G srcs msG)
    (hndR : (G.returns.map (·.name)).Nodup)
    (hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name))
    (hsr : ∀ b ∈ G.returns, b.isStorageRef = false)
    (hty : ∀ b ∈ G.returns, b.ty = Ty.uint256 ∨ b.ty = Ty.address ∨ b.ty = Ty.bool) :
    ∃ frame, Expr.evalRefArgList X.ctx rt (as.map Expr.var) =
        pure (srcs.map (ArgSrc.cv d0 d), rt) ∧
      G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some frame ∧
      SRel X (calleeScopeMany G.params srcs G.returns S.smallArr S.consts) d0 d
        { rt with locals := [frame] } := by
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  refine ⟨frame, hargs, hfr, ?_⟩
  rw [calleeFrame hR hc.params hc.links, Option.some.injEq] at hfr
  subst hfr
  have hbase : SRel X (calleeScope G.params srcs none S.smallArr S.consts) d0 d
      { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++
        G.returnDefaultBindings] } := hRG.mono (calleeScope_le_fmp_consts _ _ _ _ _)
  exact srel_foldl_addEnv hbase fun b hb => by
    have hnone : Frame.lookup? ((G.params.zip srcs).map fun q =>
        (q.1.name, q.2.cv d0 d)) b.name = none :=
      frame_lookup_map_none (key := fun q : BindingDecl × ArgSrc => q.1.name) fun q hq he =>
        hdisj b hb (he ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)
    simp only [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_append_none hnone,
      InternalFunction.returnDefaultBindings]
    rw [frame_lookup_defaultBindings hndR hb (hsr b hb) (hty b hb)]

private theorem coerceReturnBindings_words {bs : List BindingDecl} {ws : List Word}
    {r : Runtime} (h : List.Forall₂ (fun b w => b.ty.coerceValue? (Value.word w) = some (Value.word w)) bs ws) :
    coerceReturnBindingsRef bs r (ws.map Value.word) = .ok (ws.map Value.word) := by
  induction h with
  | nil => simp [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce]
  | cons h1 _ ih =>
    simp only [coerceReturnBindingsRef] at ih
    simp [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce, derefDeep_word, h1, ih, solidcore_simps]

private theorem evalList_localVars {d : DenoteState} {ms : List String} {ws : List Nat}
    (h : evalExprList X.oracle X.fields d (ms.map Compiler.CompilationModel.Expr.localVar) = some ws) :
    ws = ms.map (lookupValue d.bindings) := by
  induction ms generalizing ws with
  | nil =>
    rw [List.map_nil, denoteEvalExprList_nil] at h
    exact (Option.some.inj h).symm
  | cons m ms ih =>
    rw [List.map_cons, denoteEvalExprList_cons, eval_localVar] at h
    cases hrest : evalExprList X.oracle X.fields d (ms.map Compiler.CompilationModel.Expr.localVar) with
    | none => simp [hrest] at h
    | some ws' =>
      simp only [hrest, Option.some.injEq] at h
      subst h
      rw [List.map_cons, ih hrest]

private theorem assignRets_srel {d0 d' : DenoteState} {rt' : Runtime}
    {rets : List (String × String × Nat)} {S0 : DScope} {L : LocalEnv}
    (hR : SRel X S0 d0 d' { rt' with locals := L })
    (hnd : (rets.map Prod.fst).Nodup)
    (hhold : ∀ r ∈ rets, ∃ w0, LocalEnv.lookup? L r.1 = some (Value.word w0))
    (hfit : WordsFit (rets.map fun r => r.2.2) (rets.map fun r => lookupValue d'.bindings r.2.1)) :
    ∃ L', Runtime.assignNamedValuesRef? { rt' with locals := L } (rets.map Prod.fst)
        ((rets.map (fun r => lookupValue d'.bindings r.2.1)).map Value.word) =
        some { rt' with locals := L' } ∧
      SRel X (addRetLocals S0 rets) d0 d' { rt' with locals := L' } ∧
      Shape [] L L' := by
  induction rets generalizing S0 L with
  | nil =>
    exact ⟨L, by simp [Runtime.assignNamedValuesRef?], hR, Shape.refl [] L⟩
  | cons r rs ih =>
    rcases r with ⟨t, m, k⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, WordsFit] at hfit
    obtain ⟨w0, hw0⟩ := hhold (t, m, k) (by simp)
    obtain ⟨L1, hL1, hlk_t, hlk_o⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m)) hw0
    have hR1 : SRel X ((S0.dropC t).addLocal ⟨m, t, k, false⟩) d0 d' { rt' with locals := L1 } :=
      (hR.assignC (rt := { rt' with locals := L }) hL1 hlk_o).addLocal
        (by simpa [Runtime.lookupLocal?, LocalLink.val] using hlk_t) hfit.1
    have hhold1 : ∀ r' ∈ rs, ∃ w0', LocalEnv.lookup? L1 r'.1 = some (Value.word w0') := fun r' hr' => by
      have hne' : r'.1 ≠ t := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hr')
      rw [hlk_o r'.1 hne']
      exact hhold r' (by simp [hr'])
    obtain ⟨L', hass', hR', hsh'⟩ := ih hR1 hnd.2 hhold1 hfit.2
    refine ⟨L', ?_, hR', (Shape.assign (D := []) hL1).trans hsh'⟩
    simp only [List.map_cons, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
      Runtime.assignLocal?, Runtime.lookupLocal?, hw0, hL1, Value.coerceLike?]
    exact hass'

private theorem addRetLocals_with_meta (S0 : DScope) (sa : List Nat)
    (rets : List (String × String × Nat)) :
    addRetLocals { S0 with fmp := none, smallArr := sa } rets =
      { addRetLocals S0 rets with fmp := none, smallArr := sa } := by
  induction rets generalizing S0 with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨t, m, k⟩
    exact ih ((S0.dropC t).addLocal ⟨m, t, k, false⟩)

private theorem forall2_coerce_words {d' : DenoteState} {bs : List BindingDecl}
    {rets : List (String × String × Nat)}
    (hcoe : List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
      b.ty.coerceValue? (Value.word w) = some (Value.word w)) bs rets)
    (hfit : WordsFit (rets.map fun r => r.2.2) (rets.map fun r => lookupValue d'.bindings r.2.1)) :
    List.Forall₂ (fun b w => b.ty.coerceValue? (Value.word w) = some (Value.word w))
      bs (rets.map fun r => lookupValue d'.bindings r.2.1) := by
  induction hcoe with
  | nil => exact .nil
  | cons hc1 _ ih =>
    simp only [List.map_cons, WordsFit] at hfit
    exact .cons (hc1 _ hfit.1) (ih hfit.2)

private theorem callMany_finish_ret {G : InternalFunction} {rets : List (String × String × Nat)}
    {d' : DenoteState} {rt rt' : Runtime} {L' : LocalEnv} (hne : rets ≠ [])
    (hcoe : List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
      b.ty.coerceValue? (Value.word w) = some (Value.word w)) G.returns rets)
    (hfit : WordsFit (rets.map fun r => r.2.2) (rets.map fun r => lookupValue d'.bindings r.2.1))
    (hass' : ({ rt' with locals := rt.locals }.assignNamedValuesRef? (rets.map Prod.fst)
      ((rets.map fun (r : String × String × Nat) => lookupValue d'.bindings r.2.1).map Value.word)) =
      some { rt' with locals := L' }) :
    internalCallFinish G (rets.map Prod.fst) rt.locals
      (.returned rt' ((rets.map fun r => lookupValue d'.bindings r.2.1).map Value.word)) =
      pure (.normal { rt' with locals := L' }) := by
  have hneW : ((rets.map fun r => lookupValue d'.bindings r.2.1).map Value.word).isEmpty = false := by
    cases rets with | nil => exact absurd rfl hne | cons _ _ => rfl
  have hneT : (rets.map Prod.fst).isEmpty = false := by
    cases rets with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [internalCallFinish, hneW, hneT, Bool.false_eq_true, ↓reduceIte,
    coerceReturnBindings_words (forall2_coerce_words hcoe hfit), internalCallAssign, hass']

/-- **A call returning `k ≥ 1` word/bool values** into distinct targets `rets.map Prod.fst`. -/
theorem stmtOK_callMany {md : Mode} {g : String} {as : List String}
    {G : InternalFunction} {srcs : List ArgSrc} {msG : List MStmt}
    {SG' : DScope} {rvG : Bool} {rets : List (String × String × Nat)}
    (hne : rets ≠ []) (hc : CallOK X S g as G srcs msG)
    (hndR : (G.returns.map (·.name)).Nodup)
    (hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name))
    (hsr : ∀ b ∈ G.returns, b.isStorageRef = false)
    (hty : ∀ b ∈ G.returns, b.ty = Ty.uint256 ∨ b.ty = Ty.address ∨ b.ty = Ty.bool)
    (hcoe : List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
      b.ty.coerceValue? (Value.word w) = some (Value.word w)) G.returns rets)
    (hndT : (rets.map Prod.fst).Nodup) (hhold : ∀ r ∈ rets, S.holdsWord r.1 = true)
    (hbody : StmtOK X (calleeScopeMany G.params srcs G.returns S.smallArr S.consts) SG' false rvG
      (.callee (rets.map fun r => (.localVar r.2.1, r.2.2))) msG G.body) :
    StmtOK X S { addRetLocals S rets with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt (rets.map Prod.fst) g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enterMany hR hc hndR hdisj hsr hty
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG
  rw [← ctx_checked_eq hc.checked] at hr; rw [declsOf_call]; revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    rw [show (rets.map fun r => (Compiler.CompilationModel.Expr.localVar r.2.1, r.2.2)).map Prod.fst =
      (rets.map fun r => r.2.1).map Compiler.CompilationModel.Expr.localVar by simp [List.map_map, Function.comp]] at hws
    rw [show (rets.map fun r => (Compiler.CompilationModel.Expr.localVar r.2.1, r.2.2)).map Prod.snd =
      rets.map fun r => r.2.2 by simp [List.map_map, Function.comp]] at hfit
    have hw' : ws = rets.map (fun r => lookupValue d'.bindings r.2.1) := by
      have hw := evalList_localVars (X := X) hws; rw [List.map_map] at hw; exact hw
    subst hw'; subst hvs
    have hR0 := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb none (fun _ h => by cases h) SG'.smallArr hsa
    obtain ⟨L', hass', hR', hsh'⟩ := assignRets_srel (S0 := { S with fmp := none, smallArr := SG'.smallArr })
      hR0 hndT (fun r hr => hR.word_of_holds (hhold r hr)) hfit
    rw [addRetLocals_with_meta] at hR'
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (callMany_finish_ret hne hcoe hfit hass')) nofun, rfl, hR', hsh'⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' => exact absurd ho.1 Bool.false_ne_true

/-- Evaluating a list of word-returning expressions for `returnValues ces`. -/
private theorem evalReturnList_words {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (hR : SRel X S d0 d rt) :
    ∀ {cr : List (MExpr × Nat)} {ces : List CExpr},
      List.Forall₂ (fun p ce =>
        ∃ b, b ≤ p.2 ∧ ExprOK X S [] p.1 ce b true ∧
          (∀ x, ce = .var x → S.holdsWord x)) cr ces →
      ∃ ws, Denote.evalExprList X.oracle X.fields d (cr.map Prod.fst) = some ws ∧
        WordsFit (cr.map Prod.snd) ws ∧
        ExprReturnListEvals X.ctx rt ces (ws.map Value.word) rt
  | [], [], .nil => ⟨[], rfl, trivial, fun f hf => by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Expr.evalReturnListFuel.eq_def]; rfl⟩
  | (me, k) :: cr, ce :: ces, .cons ⟨b, hbk, hE, hvar⟩ hrest => by
      rcases hE d0 d rt hR with ⟨d', hd', -, w, hmw, hwb, hcw⟩ | ⟨hfalse, _⟩
      · simp only [execStmtList, StmtOutcome.continue.injEq] at hd'
        subst hd'
        have hwk : w < 2 ^ k := Nat.lt_of_lt_of_le hwb (Nat.pow_le_pow_right (by omega) hbk)
        obtain ⟨ws, hmws, hfit, hsc⟩ := evalReturnList_words hR hrest
        have hrv : Expr.evalReturnValue X.ctx rt ce = pure (Value.word w, rt) := by
          cases ce with
          | var x =>
            obtain ⟨w', hw'⟩ := hR.word_of_holds (hvar x rfl)
            have hnm : rt.lookupMemoryRef? x = none := by simp [Runtime.lookupMemoryRef?, hw']
            simp [Expr.evalReturnValue, hnm, hcw.eval]
          | _ => simp [Expr.evalReturnValue, hcw.eval]
        refine ⟨w :: ws, by simp [Denote.evalExprList, hmw, hmws], ⟨hwk, hfit⟩, fun f hf => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        rw [Expr.evalReturnListFuel.eq_def]
        have hg : ces.length < g := by simp at hf; omega
        simp [hrv, hsc g hg, solidcore_simps]
      · cases hfalse

/-- Multi-value `returnValues ces` inside an internal callee (`Mode.callee cr`). -/
theorem stmtOK_retCalleeMany {cr : List (MExpr × Nat)} {ces : List CExpr}
    (h : List.Forall₂ (fun p ce =>
      ∃ b, b ≤ p.2 ∧ ExprOK X S [] p.1 ce b true ∧
        (∀ x, ce = .var x → S.holdsWord x)) cr ces) :
    StmtOK X S S false true (.callee cr) [] (.returnValues ces) := by
  intro d0 d rt hR
  obtain ⟨ws, hws, hfit, hret⟩ := evalReturnList_words hR h
  refine ⟨.returned rt (ws.map Value.word), stmtEvals_returnValues hret, ?_⟩
  simp only [execStmtList, OutRel]
  exact ⟨trivial, ⟨ws, hws, rfl, hfit⟩, hR.storage, hR.env, hR.errors, hR.imm.1,
    hR.logs, hR.cleanBool, hR.smallArr⟩

private theorem evalExprList_bindValue {X : DCtx} {d : DenoteState} {k : String} {w : Nat} :
    ∀ {es : List MExpr} {ws : List Nat},
      (∀ e ∈ es, evalExpr X.oracle X.fields { d with bindings := bindValue d.bindings k w } e =
        evalExpr X.oracle X.fields d e) →
      Denote.evalExprList X.oracle X.fields d es = some ws →
      Denote.evalExprList X.oracle X.fields { d with bindings := bindValue d.bindings k w } es = some ws
  | [], _, _, h => h
  | e :: es, ws, hst, h => by
    simp only [Denote.evalExprList] at h ⊢
    rw [hst e (List.mem_cons_self ..)]
    cases he : evalExpr X.oracle X.fields d e with
    | none => rw [he] at h; cases h
    | some v =>
      rw [he] at h
      cases htl : Denote.evalExprList X.oracle X.fields d es with
      | none => rw [htl] at h; cases h
      | some vs =>
        rw [htl] at h; cases h
        rw [evalExprList_bindValue (fun x hx => hst x (List.mem_cons_of_mem _ hx)) htl]; rfl

private theorem lookup_assignVars_eq {X : DCtx} {p : String} {w : Nat} :
    ∀ {ps : List (String × Nat × MExpr × CExpr)} {d d' : DenoteState},
      p ∉ ps.map Prod.fst →
      lookupValue d.bindings p = w →
      execStmtList X.oracle X.fields d (ps.map fun q => Compiler.CompilationModel.Stmt.assignVar q.1 q.2.2.1) = .continue d' →
      lookupValue d'.bindings p = w
  | [], _, _, _, hp, hx => by simp at hx; subst hx; exact hp
  | q :: qs, d, d', hnd, hp, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnd
    simp only [List.map_cons, execStmtList, execStmt] at hx
    cases he : evalExpr X.oracle X.fields d q.2.2.1 with
    | none => rw [he] at hx; cases hx
    | some v =>
      rw [he] at hx
      apply lookup_assignVars_eq hnd.2 _ hx
      dsimp only; rw [lookupValue_bindValue_ne (h := hnd.1), hp]

/-- Execute a sequence of `assignVar r_i e_i` whose RHS expressions depend only on `d` (not on any `r_j`),
    setting each `r_i` to `w_i` while leaving all non-binding fields of `d` unchanged. -/
private theorem exec_assignVars_ret {X : DCtx} :
    ∀ {ps : List (String × Nat × MExpr × CExpr)} {ws : List Nat} {d : DenoteState},
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, ∀ k ∈ ps.map Prod.fst, ∀ (d1 : DenoteState) (v : Nat),
        evalExpr X.oracle X.fields { d1 with bindings := bindValue d1.bindings k v } p.2.2.1 =
          evalExpr X.oracle X.fields d1 p.2.2.1) →
      Denote.evalExprList X.oracle X.fields d (ps.map fun p => p.2.2.1) = some ws →
      WordsFit (ps.map fun p => p.2.1) ws →
      (∀ p ∈ ps, p.2.1 ≤ 256) →
      ∃ b', execStmtList X.oracle X.fields d
          (ps.map fun p => Compiler.CompilationModel.Stmt.assignVar p.1 p.2.2.1) =
            .continue { d with bindings := b' } ∧
        Denote.evalExprList X.oracle X.fields { d with bindings := b' }
          (ps.map fun p => Compiler.CompilationModel.Expr.localVar p.1) = some ws := by
  intro ps; induction ps with
  | nil =>
    intro ws d _ _ hws _ _
    simp at hws; subst hws
    exact ⟨d.bindings, rfl, rfl⟩
  | cons p ps ih =>
    intro ws d hnd hfr hws hfit h256
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, Denote.evalExprList] at hws
    cases he : evalExpr X.oracle X.fields d p.2.2.1 with
    | none => rw [he] at hws; cases hws
    | some w =>
      rw [he] at hws
      cases htl : Denote.evalExprList X.oracle X.fields d (ps.map fun q => q.2.2.1) with
      | none => rw [htl] at hws; cases hws
      | some ws' =>
        rw [htl] at hws; cases hws
        simp only [List.map_cons, WordsFit] at hfit
        set d1 : DenoteState := { d with bindings := bindValue d.bindings p.1 w }
        have hstep : execStmt X.oracle X.fields d (.assignVar p.1 p.2.2.1) = .continue d1 :=
          exec_assignVar he
        have htl1 := evalExprList_bindValue (k := p.1) (w := w) (fun e he' => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he'
          exact hfr q (List.mem_cons_of_mem _ hq) p.1 (List.mem_cons_self ..) d w) htl
        have hfr' := fun q hq k hk => hfr q (List.mem_cons_of_mem _ hq) k (List.mem_cons_of_mem _ hk)
        obtain ⟨b', hx', hev'⟩ :=
          ih hnd.2 hfr' htl1 hfit.2 (fun q hq => h256 q (List.mem_cons_of_mem _ hq))
        have hp1 : lookupValue b' p.1 = w :=
          lookup_assignVars_eq hnd.1 (by rw [lookupValue_bindValue_eq]) hx'
        refine ⟨b', ?_, by simp [Denote.evalExprList, Denote.evalExpr, hp1, hev']⟩
        change execStmtList X.oracle X.fields d (.assignVar p.1 p.2.2.1 :: _) = _
        simp only [execStmtList, hstep]; exact hx'

/-- Multi-value `returnValues ces` inside an internal callee where the model assigns named return vars first. -/
theorem stmtOK_retCalleeManyAssign {ps : List (String × Nat × MExpr × CExpr)}
    (hnd : (ps.map Prod.fst).Nodup)
    (hfr : ∀ p ∈ ps, ∀ k ∈ ps.map Prod.fst, ∀ (d1 : DenoteState) (v : Nat),
      evalExpr X.oracle X.fields { d1 with bindings := bindValue d1.bindings k v } p.2.2.1 =
        evalExpr X.oracle X.fields d1 p.2.2.1)
    (h256 : ∀ p ∈ ps, p.2.1 ≤ 256)
    (h : List.Forall₂ (fun p ce =>
      ∃ b, b ≤ p.2 ∧ ExprOK X S [] p.1 ce b true ∧
        (∀ x, ce = .var x → S.holdsWord x))
      (ps.map fun p => (p.2.2.1, p.2.1)) (ps.map fun p => p.2.2.2)) :
    StmtOK X S S false true (.callee (ps.map fun p => (Compiler.CompilationModel.Expr.localVar p.1, p.2.1)))
      (ps.map fun p => Compiler.CompilationModel.Stmt.assignVar p.1 p.2.2.1)
      (.returnValues (ps.map fun p => p.2.2.2)) := by
  intro d0 d rt hR
  obtain ⟨ws, hws, hfit, hret⟩ := evalReturnList_words hR h
  simp only [List.map_map] at hws hfit
  obtain ⟨b', hx', hev'⟩ := exec_assignVars_ret hnd hfr hws hfit h256
  refine ⟨.returned rt (ws.map Value.word), stmtEvals_returnValues hret, ?_⟩
  rw [hx']; simp only [OutRel]
  refine ⟨trivial, ⟨ws, ?_, rfl, ?_⟩, hR.storage, ?_, hR.errors, hR.imm.1,
    hR.logs, hR.cleanBool, hR.smallArr⟩
  · simpa [List.map_map, Function.comp_def] using hev'
  · simpa [List.map_map, Function.comp_def] using hfit
  · rcases hR.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem namedLinks_collect {d0 d' : DenoteState} {rt' : Runtime} {SG' : DScope}
    (hR' : SRel X SG' d0 d' rt') :
    ∀ {bs : List BindingDecl} {rets : List (String × String × Nat)},
      List.Forall₂ (fun b r => NamedLink SG' b.name r.2.1 r.2.2) bs rets →
      List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
        b.ty.coerceValue? (Value.word w) = some (Value.word w)) bs rets →
      collectReturnBindingsRef bs rt' =
        .ok ((rets.map fun r => lookupValue d'.bindings r.2.1).map Value.word) ∧
      WordsFit (rets.map fun r => r.2.2) (rets.map fun r => lookupValue d'.bindings r.2.1)
  | [], [], .nil, .nil => ⟨by simp [collectReturnBindingsRef, collectReturnBindingsRef.collect], trivial⟩
  | b :: bs, r :: rets, .cons ⟨l, hl, hlc, hlm, hfb, hlb⟩ hrest, .cons hcoe1 hcoer => by
      have hlk := (hR'.locals l hl).1
      have hlt := pow_mono_lt (hR'.locals l hl).2 hlb
      simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hlk
      rw [hlc, hlm] at hlk; rw [hlm] at hlt
      obtain ⟨hrestC, hrestF⟩ := namedLinks_collect hR' hrest hcoer
      refine ⟨?_, ⟨hlt, hrestF⟩⟩
      simp only [collectReturnBindingsRef] at hrestC ⊢
      simp [collectReturnBindingsRef.collect, hlk, derefDeep_word, hcoe1 _ hlt, hrestC, solidcore_simps]

private theorem callMany_finish_norm {G : InternalFunction} {rets : List (String × String × Nat)}
    {d' : DenoteState} {rt rt' : Runtime} {L' : LocalEnv} (hne : rets ≠ [])
    (hcol : collectReturnBindingsRef G.returns rt' =
      .ok ((rets.map fun r => lookupValue d'.bindings r.2.1).map Value.word))
    (hass' : ({ rt' with locals := rt.locals }.assignNamedValuesRef? (rets.map Prod.fst)
      ((rets.map fun (r : String × String × Nat) => lookupValue d'.bindings r.2.1).map Value.word)) =
      some { rt' with locals := L' }) :
    internalCallFinish G (rets.map Prod.fst) rt.locals (.normal rt') =
      pure (.normal { rt' with locals := L' }) := by
  have hneT : (rets.map Prod.fst).isEmpty = false := by
    cases rets with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [internalCallFinish, hneT, Bool.false_eq_true, ↓reduceIte, hcol, internalCallAssign, hass']

/-- **A call returning `k ≥ 1` named word/bool values** that may fall through or return early. -/
theorem stmtOK_callManyNamed {md : Mode} {g : String} {as : List String}
    {G : InternalFunction} {srcs : List ArgSrc} {msG : List MStmt}
    {SG' : DScope} {ftG rvG : Bool} {rets : List (String × String × Nat)}
    (hne : rets ≠ []) (hc : CallOK X S g as G srcs msG)
    (hndR : (G.returns.map (·.name)).Nodup)
    (hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name))
    (hsr : ∀ b ∈ G.returns, b.isStorageRef = false)
    (hty : ∀ b ∈ G.returns, b.ty = Ty.uint256 ∨ b.ty = Ty.address ∨ b.ty = Ty.bool)
    (hcoe : List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
      b.ty.coerceValue? (Value.word w) = some (Value.word w)) G.returns rets)
    (hndT : (rets.map Prod.fst).Nodup) (hhold : ∀ r ∈ rets, S.holdsWord r.1 = true)
    (hbody : StmtOK X (calleeScopeMany G.params srcs G.returns S.smallArr S.consts) SG' ftG rvG
      (.callee (rets.map fun r => (.localVar r.2.1, r.2.2))) msG G.body)
    (hlinks : List.Forall₂ (fun b r => NamedLink SG' b.name r.2.1 r.2.2) G.returns rets) :
    StmtOK X S { addRetLocals S rets with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt (rets.map Prod.fst) g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enterMany hR hc hndR hdisj hsr hty
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG
  rw [← ctx_checked_eq hc.checked] at hr; rw [declsOf_call]; revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    obtain ⟨-, hR', -⟩ := ho
    obtain ⟨hcol, hfit⟩ := namedLinks_collect hR' hlinks hcoe
    have hR0 := hR.restore (rt' := rt') hx hc.fresh hR'.storage hR'.env hR'.errors hR'.imm.1
      hR'.logs hR'.cleanBool none (fun _ h => by cases h) SG'.smallArr hR'.smallArr
    obtain ⟨L', hass', hR1, hsh'⟩ := assignRets_srel (S0 := { S with fmp := none, smallArr := SG'.smallArr })
      hR0 hndT (fun r hr => hR.word_of_holds (hhold r hr)) hfit
    rw [addRetLocals_with_meta] at hR1
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (callMany_finish_norm hne hcol hass')) nofun, rfl, hR1, hsh'⟩
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    rw [show (rets.map fun r => (Compiler.CompilationModel.Expr.localVar r.2.1, r.2.2)).map Prod.fst =
      (rets.map fun r => r.2.1).map Compiler.CompilationModel.Expr.localVar by simp [List.map_map, Function.comp]] at hws
    rw [show (rets.map fun r => (Compiler.CompilationModel.Expr.localVar r.2.1, r.2.2)).map Prod.snd =
      rets.map fun r => r.2.2 by simp [List.map_map, Function.comp]] at hfit
    have hw' : ws = rets.map (fun r => lookupValue d'.bindings r.2.1) := by
      have hw := evalList_localVars (X := X) hws; rw [List.map_map] at hw; exact hw
    subst hw'; subst hvs
    have hR0 := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb none (fun _ h => by cases h) SG'.smallArr hsa
    obtain ⟨L', hass', hR', hsh'⟩ := assignRets_srel (S0 := { S with fmp := none, smallArr := SG'.smallArr })
      hR0 hndT (fun r hr => hR.word_of_holds (hhold r hr)) hfit
    rw [addRetLocals_with_meta] at hR'
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (callMany_finish_ret hne hcoe hfit hass')) nofun, rfl, hR', hsh'⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr (finish_reverted _ _ _ _ _)) nofun, ho⟩

end VeritySolidCore.Direct.D15b
