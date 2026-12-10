import VeritySolidCore.Direct.Round6Rules

/-!
# Direct rules for Round 7 (`shortCircuit`, `guardLt`, `iteHoist`)

* `exprOK_shortCircuit`: short-circuit `&&` / `||` (`BinaryOp.boolAnd` / `BinaryOp.boolOr`)
  against the model's `pa ++ [letVar c0 ea, letVar r (localVar c0), ite (localVar c0) mt me]`.
* `exprOK_guardLt`: redundant enum range guard `ite (lt e (literal k)) [] [panicCode 33]`
  when `e` already fits in `b` bits with `2 ^ b ≤ k < 2 ^ 256`.
* `stmtListOK_iteHoist`: hoisted short-circuit statement
  `bool h2 = h0; if ((!)? h2) { ... h2 = ...; }` against
  `letVar r (localVar m0); ite (localVar m0) mt me; post`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (stmtListAssignedVars)
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Short-circuit `&&` and `||` -/

/-- SolidCore's short-circuit operator (`boolOr` if `isOr`, else `boolAnd`). -/
def scOp (isOr : Bool) : BinaryOp := if isOr then .boolOr else .boolAnd

private theorem boolWord_bit {v : Nat} (hv : v < 2) :
    SolidCore.Solidity.Source.boolWord (wordTruthy v) = v := by
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

private theorem exprEvals_sc_short {ctx : Context} {rt : Runtime} {isOr : Bool} {ca cb : CExpr}
    (ha : ExprEvals ctx rt ca (Value.word (if isOr then 1 else 0)) rt) :
    ExprEvals ctx rt (.binary (scOp isOr) ca cb) (Value.word (if isOr then 1 else 0)) rt := by
  intro fuel hfuel
  cases fuel with
  | zero => simp [Expr.orderFuel] at hfuel
  | succ f =>
      have hf : Expr.orderFuel ca < f := by simp [Expr.orderFuel] at hfuel; omega
      cases isOr <;> simp [scOp, Expr.evalFuel, ha f hf, Value.expectWord, wordTruthy,
        SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps]

private theorem exprEvals_sc_eval {ctx : Context} {rt : Runtime} {isOr : Bool} {ca cb : CExpr}
    {vb : Nat} (ha : ExprEvals ctx rt ca (Value.word (if isOr then 0 else 1)) rt)
    (hb : ExprEvals ctx rt cb (Value.word vb) rt) (hvb : vb < 2) :
    ExprEvals ctx rt (.binary (scOp isOr) ca cb) (Value.word vb) rt := by
  intro fuel hfuel
  cases fuel with
  | zero => simp [Expr.orderFuel] at hfuel
  | succ f =>
      have hfa : Expr.orderFuel ca < f := by simp [Expr.orderFuel] at hfuel; omega
      have hfb : Expr.orderFuel cb < f := by simp [Expr.orderFuel] at hfuel; omega
      have hbw := boolWord_bit hvb
      cases isOr <;> simp [scOp, Expr.evalFuel, ha f hfa, hb f hfb, Value.expectWord,
        wordTruthy, SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps] at hbw ⊢ <;>
        rw [hbw]

private theorem exprReverts_sc_lhs {ctx : Context} {rt : Runtime} {isOr : Bool} {ca cb : CExpr}
    {rd : RevertData} (ha : ExprReverts ctx rt ca rd) :
    ExprReverts ctx rt (.binary (scOp isOr) ca cb) rd := by
  intro fuel hfuel
  cases fuel with
  | zero => simp [Expr.orderFuel] at hfuel
  | succ f =>
      have hf : Expr.orderFuel ca < f := by simp [Expr.orderFuel] at hfuel; omega
      cases isOr <;> simp [scOp, Expr.evalFuel, ha f hf, solidcore_simps]

private theorem exprReverts_sc_rhs {ctx : Context} {rt : Runtime} {isOr : Bool} {ca cb : CExpr}
    {rd : RevertData} (ha : ExprEvals ctx rt ca (Value.word (if isOr then 0 else 1)) rt)
    (hb : ExprReverts ctx rt cb rd) :
    ExprReverts ctx rt (.binary (scOp isOr) ca cb) rd := by
  intro fuel hfuel
  cases fuel with
  | zero => simp [Expr.orderFuel] at hfuel
  | succ f =>
      have hfa : Expr.orderFuel ca < f := by simp [Expr.orderFuel] at hfuel; omega
      have hfb : Expr.orderFuel cb < f := by simp [Expr.orderFuel] at hfuel; omega
      cases isOr <;> simp [scOp, Expr.evalFuel, ha f hfa, hb f hfb, Value.expectWord,
        wordTruthy, SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps]

/-- The model prelude for short-circuit `&&` (`isOr = false`) or `||` (`isOr = true`). -/
def scPre (isOr : Bool) (pa pb : List MStmt) (ea eb : MExpr) (c0 r : String) : List MStmt :=
  let br := pb ++ [.assignVar r eb]
  pa ++ [.letVar c0 ea, .letVar r (.localVar c0),
    .ite (.localVar c0) (if isOr then [] else br) (if isOr then br else [])]

private theorem lookup_bind2_same (env : Env) (c0 r : String) (v : Nat) :
    lookupValue (bindValue (bindValue env c0 v) r v) c0 = v := by
  by_cases h : r = c0
  · subst h; exact lookupValue_bindValue_eq _ _ _
  · rw [lookupValue_bindValue_ne _ _ (Ne.symm h), lookupValue_bindValue_eq]

private theorem exec_sc_short {d : DenoteState} {isOr : Bool} {pb : List MStmt}
    {ea eb : MExpr} {c0 r : String}
    (hea : evalExpr X.oracle X.fields d ea = some (if isOr then 1 else 0)) :
    let d1 := { d with bindings := bindValue d.bindings c0 (if isOr then 1 else 0) }
    let d2 := { d1 with bindings := bindValue d1.bindings r (if isOr then 1 else 0) }
    let br := pb ++ [.assignVar r eb]
    execStmtList X.oracle X.fields d
      [.letVar c0 ea, .letVar r (.localVar c0),
        .ite (.localVar c0) (if isOr then [] else br) (if isOr then br else [])] =
      .continue d2 := by
  cases isOr <;> simp [execStmtList_cons, execStmtList_nil, exec_letVar, hea, eval_localVar,
    lookupValue_bindValue_eq, lookup_bind2_same, exec_ite, wordNormalize]

private theorem exec_sc_eval {d : DenoteState} {isOr : Bool} {pb : List MStmt}
    {ea eb : MExpr} {c0 r : String}
    (hea : evalExpr X.oracle X.fields d ea = some (if isOr then 0 else 1)) :
    let d1 := { d with bindings := bindValue d.bindings c0 (if isOr then 0 else 1) }
    let d2 := { d1 with bindings := bindValue d1.bindings r (if isOr then 0 else 1) }
    let br := pb ++ [.assignVar r eb]
    execStmtList X.oracle X.fields d
      [.letVar c0 ea, .letVar r (.localVar c0),
        .ite (.localVar c0) (if isOr then [] else br) (if isOr then br else [])] =
      execStmtList X.oracle X.fields d2 br := by
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte] at hea ⊢
    rw [execStmtList_cons, exec_letVar hea]; dsimp only
    rw [execStmtList_cons, exec_letVar (eval_localVar c0)]; dsimp only
    rw [execStmtList_singleton, exec_ite (eval_localVar c0)]
    simp [wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, lookupValue_bindValue_eq, lookup_bind2_same]
  · simp only [↓reduceIte] at hea ⊢
    rw [execStmtList_cons, exec_letVar hea]; dsimp only
    rw [execStmtList_cons, exec_letVar (eval_localVar c0)]; dsimp only
    rw [execStmtList_singleton, exec_ite (eval_localVar c0)]
    simp [wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, lookupValue_bindValue_eq, lookup_bind2_same]

private theorem sc_taken_step {d0 d1 : DenoteState} {rt : Runtime} {isOr nrB : Bool}
    {pb : List MStmt} {ea eb : MExpr} {ca cb : CExpr} {c0 r : String}
    (hR1 : SRel X S d0 d1 rt) (hea : evalExpr X.oracle X.fields d1 ea = some (if isOr then 0 else 1))
    (hca : ExprEvals X.ctx rt ca (Value.word (if isOr then 0 else 1)) rt)
    (hb : ExprOK X S pb eb cb 1 nrB) (hc0 : c0 ∉ S.mnames) (hr : r ∉ S.mnames) :
    let v0 := if isOr then 0 else 1
    let d2 := { d1 with bindings := bindValue (bindValue d1.bindings c0 v0) r v0 }
    (∃ d', execStmtList X.oracle X.fields d2 (pb ++ [.assignVar r eb]) = .continue d' ∧
        SRel X S d0 d' rt ∧ ∃ v, evalExpr X.oracle X.fields d' (.localVar r) = some v ∧ v < 2 ^ 1 ∧
        ExprEvals X.ctx rt (.binary (scOp isOr) ca cb) (Value.word v) rt) ∨
      (nrB = false ∧ ∃ bytes rd,
        execStmtList X.oracle X.fields d2 (pb ++ [.assignVar r eb]) = .revertWithData bytes ∧
        ExprReverts X.ctx rt (.binary (scOp isOr) ca cb) rd ∧ RevertAgrees X.P bytes rd) := by
  let v0 := if isOr then 0 else 1
  let d2 : DenoteState := { d1 with bindings := bindValue (bindValue d1.bindings c0 v0) r v0 }
  have hR2 : SRel X S d0 d2 rt := (hR1.bind v0 hc0).bind v0 hr
  rcases hb d0 d2 rt hR2 with ⟨d3, hx3, hR3, vb, hvb, hvb1, hcb⟩ | ⟨hnr, bytes, rd, hx3, hrev, hrel⟩
  · refine Or.inl ⟨{ d3 with bindings := bindValue d3.bindings r vb }, ?_, hR3.bind vb hr, vb, ?_,
      hvb1, exprEvals_sc_eval hca hcb hvb1⟩
    · rw [execStmtList_append_continue _ hx3, execStmtList_singleton, exec_assignVar hvb]
    · simp [eval_localVar, lookupValue_bindValue_eq]
  · refine Or.inr ⟨hnr, bytes, rd, ?_, exprReverts_sc_rhs hca hrev, hrel⟩
    rw [execStmtList_append, hx3]

/-- **Short-circuit `&&` / `||`** (`isOr = false` / `isOr = true`). -/
theorem exprOK_shortCircuit {isOr nrA nrB : Bool} {pa pb : List MStmt} {ea eb : MExpr}
    {ca cb : CExpr} {c0 r : String}
    (ha : ExprOK X S pa ea ca 1 nrA) (hb : ExprOK X S pb eb cb 1 nrB)
    (hc0 : c0 ∉ S.mnames) (hr : r ∉ S.mnames) :
    ExprOK X S (scPre isOr pa pb ea eb c0 r) (.localVar r) (.binary (scOp isOr) ca cb)
      1 (nrA && nrB) := by
  intro d0 d rt hR
  rcases ha d0 d rt hR with ⟨d1, hx1, hR1, va, hva, hva1, hca⟩ | ⟨hnr, bytes, rd, hx1, hrev, hrel⟩
  · have hv01 : va = (if isOr then 1 else 0) ∨ va = (if isOr then 0 else 1) := by
      cases isOr <;> simp <;> omega
    rcases hv01 with rfl | rfl
    · refine Or.inl ⟨_, ?_, (hR1.bind (if isOr then 1 else 0) hc0).bind (if isOr then 1 else 0) hr,
        _, ?_, hva1, exprEvals_sc_short hca⟩
      · rw [scPre, execStmtList_append_continue _ hx1]; exact exec_sc_short hva
      · simp [eval_localVar, lookupValue_bindValue_eq]
    · rcases sc_taken_step hR1 hva hca hb hc0 hr with
        ⟨d', hx', hR', vb, hvb, hvb1, hce⟩ | ⟨hnr, bytes, rd, hx', hrev, hrel⟩
      · refine Or.inl ⟨d', ?_, hR', vb, hvb, hvb1, hce⟩
        rw [scPre, execStmtList_append_continue _ hx1, exec_sc_eval hva]; exact hx'
      · refine Or.inr ⟨by simp [hnr], bytes, rd, ?_, hrev, hrel⟩
        rw [scPre, execStmtList_append_continue _ hx1, exec_sc_eval hva]; exact hx'
  · refine Or.inr ⟨by simp [hnr], bytes, rd, ?_, exprReverts_sc_lhs hrev, hrel⟩
    rw [scPre, execStmtList_append, hx1]

/-! ## Redundant enum range guard -/

/-- **Redundant enum range guard:** `ite (lt e (literal k)) [] [panicCode 33]` is a no-op
    when `e` already fits in `b` bits and `2 ^ b ≤ k < 2 ^ 256`. -/
theorem exprOK_guardLt {pre : List MStmt} {e : MExpr} {ce : CExpr} {b k : Nat} {nr : Bool}
    (hc : ExprOK X S pre e ce b nr) (hb : 2 ^ b ≤ k) (hk : k < 2 ^ 256) :
    ExprOK X S (pre ++ [.ite (.lt e (.literal k)) [] [.panicCode (.literal 33)]]) e ce b nr := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx1, hrev, hrel⟩
  · have hlt : evalExpr X.oracle X.fields d1 (.lt e (.literal k)) = some 1 := by
      have hkm : wordNormalize k = k := by
        simp only [wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
          Verity.Core.UINT256_MODULUS]
        exact Nat.mod_eq_of_lt (by omega)
      rw [eval_lt hv (eval_literal k), hkm]
      simp [show v < k by omega, Denote.boolWord]
    refine Or.inl ⟨d1, ?_, hR1, v, hv, hvb, hce⟩
    rw [execStmtList_append_continue _ hx1, execStmtList_singleton, exec_ite hlt]
    simp [execStmtList_nil]
  · refine Or.inr ⟨hnr, bytes, rd, ?_, hrev, hrel⟩
    rw [execStmtList_append, hx1]

/-! ## Hoisted short-circuit statement (`bool h2 = h0; if ((!)? h2) { ... }`) -/

/-- The SolidCore condition of a hoisted short-circuit statement. -/
def hoistCond (neg : Bool) (h2 : String) : CExpr :=
  if neg then .unary .logicalNot (.var h2) else .var h2

private theorem exprEvals_hoistCond {ctx : Context} {rt : Runtime} (neg : Bool) {h2 : String}
    {v : Nat} (hl : rt.lookupLocal? h2 = some (Value.word v)) (hv : v < 2) :
    ExprEvals ctx rt (hoistCond neg h2) (Value.word (if neg then (if v = 0 then 1 else 0) else v))
      rt := by
  cases neg
  · exact exprEvals_var_word hl
  · intro fuel hfuel
    cases fuel with
    | zero => simp [hoistCond, Expr.orderFuel] at hfuel
    | succ f =>
        have hf : Expr.orderFuel (.var h2) < f := by
          simp [hoistCond, Expr.orderFuel] at hfuel ⊢; omega
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
          simp [hoistCond, Expr.evalFuel, exprEvals_var_word hl f hf, UnaryOp.apply,
            Value.forceAbiLazy, SolidCore.Solidity.Source.boolWord, wordTruthy,
            SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps]

private theorem dropC_mnames {S : DScope} {x m : String} (h : m ∈ (S.dropC x).mnames) :
    m ∈ S.mnames := by
  have hle := S.dropC_le x
  simp only [DScope.mnames, List.mem_append, List.mem_map, List.mem_filterMap] at h ⊢
  rcases h with (⟨l, hl, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨p, hp, hps⟩
  · exact Or.inl (Or.inl ⟨l, hle.locals l hl, rfl⟩)
  · exact Or.inl (Or.inr ⟨k, hle.consts k hk, rfl⟩)
  · exact Or.inr ⟨p, hle.ptrs p hp, hps⟩

private theorem outRel_scopeMono {S1 S2 : DScope} {d0 : DenoteState} {D : List String}
    {ft rv : Bool} {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (hle : S1.Le S2) (h : OutRel X S2 d0 D ft rv md rt o r) :
    OutRel X S1 d0 D ft rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · exact ⟨h.1, h.2.1.mono hle, h.2.2⟩
  · cases md <;> simp only at h ⊢ <;> try exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, fun s hs => h.2.2.2.2.2.2.2.2 s (hle.smallArr s hs)⟩
    · exact ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
        h.2.2.1.2.2.2.2.1, h.2.2.1.2.2.2.2.2.1, h.2.2.1.2.2.2.2.2.2.1,
        fun s hs => h.2.2.1.2.2.2.2.2.2.2 s (hle.smallArr s hs)⟩, h.2.2.2⟩

private theorem iteHoist_decl_ok {d0 d : DenoteState} {rt : Runtime} {l : LocalLink} {r h2 : String}
    (hR : SRel X S d0 d rt) (hl : l ∈ S.locals) (hfb : l.fb32 = false) (hb : l.bits ≤ 1)
    (hr : r ∉ S.mnames) :
    let v := lookupValue d.bindings l.m
    let d1 := { d with bindings := bindValue d.bindings r v }
    let rt1 := rt.declareLocal h2 (Value.word v)
    let S1 := (S.dropC h2).addLocal ⟨r, h2, 1, false⟩
    v < 2 ∧ StmtEvals X.table X.ctx rt (.varDecl .bool h2 (some (.var l.c))) (.normal rt1) ∧
      execStmtList X.oracle X.fields d [.letVar r (.localVar l.m)] = .continue d1 ∧
      SRel X S1 d0 d1 rt1 ∧ Shape [h2] rt.locals rt1.locals := by
  obtain ⟨hloc, hv⟩ := hR.locals l hl
  simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hloc
  have hv2 : lookupValue d.bindings l.m < 2 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hb; omega
  have hco : Ty.bool.coerceValue? (Value.word (lookupValue d.bindings l.m)) =
      some (Value.word (lookupValue d.bindings l.m)) :=
    tyFits_coerce (bits := 1) (by decide) hv2
  refine ⟨hv2, stmtEvals_varDecl_some (exprEvals_var_word hloc) hco, ?_, ?_,
    shape_declareLocal _ hR.frames⟩
  · rw [execStmtList_singleton, exec_letVar (eval_localVar l.m)]
  · exact declBind_cont (hR.mono (S.dropC_le h2))
      (fun hm => hr (dropC_mnames hm)) (S.not_mem_cnames_dropC h2) hv2

private theorem iteHoist_if_ok {S1 Sct S2 Sm : DScope} {neg : Bool} {md : Mode} {d0 d1 : DenoteState}
    {rt1 : Runtime} {m0 h2 : String} {v : Nat} {mt me : List MStmt} {ct : CStmt}
    (hR1 : SRel X S1 d0 d1 rt1)
    (hRct : v = (if neg then 0 else 1) → SRel X Sct d0 d1 rt1)
    (hv2 : v < 2) (hm0 : lookupValue d1.bindings m0 = v)
    (hh2 : rt1.lookupLocal? h2 = some (Value.word v))
    (hskip : (if neg then mt else me) = [])
    (hct : StmtOK X Sct S2 true false md (if neg then me else mt) ct)
    (hle1 : Sm.Le S1) (hle2 : Sm.Le S2) :
    ∃ r, StmtEvals X.table X.ctx rt1 (.ifElse (hoistCond neg h2) ct .skip) r ∧
      OutRel X Sm d0 (declsOf ct ++ []) true false md rt1
        (execStmtList X.oracle X.fields d1 [.ite (.localVar m0) mt me]) r := by
  have hev := exprEvals_hoistCond (ctx := X.ctx) neg hh2 hv2
  have hmc : evalExpr X.oracle X.fields d1 (.localVar m0) = some v := by rw [eval_localVar, hm0]
  rw [execStmtList_singleton, exec_ite hmc]
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> cases neg
  · refine ⟨.normal rt1, stmtEvals_ifElse_false hev rfl (by decide) (stmtEvals_skip _ _ _), ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hskip
    simp [hskip, execStmtList_nil, OutRel, hR1.mono hle1, Shape.refl]
  · obtain ⟨r, hr, ho⟩ := hct d0 d1 rt1 (hRct rfl)
    refine ⟨r, stmtEvals_ifElse_true hev rfl (by decide) hr, ?_⟩
    simp only [↓reduceIte] at ho
    simpa [List.append_nil] using outRel_scopeMono hle2 ho
  · obtain ⟨r, hr, ho⟩ := hct d0 d1 rt1 (hRct rfl)
    refine ⟨r, stmtEvals_ifElse_true hev rfl (by decide) hr, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at ho
    simpa [List.append_nil] using outRel_scopeMono hle2 ho
  · refine ⟨.normal rt1, stmtEvals_ifElse_false hev rfl (by decide) (stmtEvals_skip _ _ _), ?_⟩
    simp only [↓reduceIte] at hskip
    simp [hskip, execStmtList_nil, OutRel, hR1.mono hle1, Shape.refl]

private theorem iteHoist_seq {Sm S3 : DScope} {ft rv : Bool} {md : Mode}
    {d0 d1 : DenoteState} {rt rt1 : Runtime} {h2 : String} {s1 s2 : CStmt}
    {m1 : MStmt} {post : List MStmt} {rest : List CStmt} {r2 : Result}
    (hs1 : StmtEvals X.table X.ctx rt s1 (.normal rt1)) (hsh1 : Shape (declsOf s1) rt.locals rt1.locals)
    (hs2 : StmtEvals X.table X.ctx rt1 s2 r2)
    (ho2 : OutRel X Sm d0 (declsOf s2) true false md rt1 (execStmtList X.oracle X.fields d1 [m1]) r2)
    (hrest : StmtListOK X Sm S3 ft rv md post rest) :
    ∃ r, StmtListEvals X.table X.ctx rt (s1 :: s2 :: rest) r ∧
      OutRel X S3 d0 (declsOfList (s1 :: s2 :: rest)) ft rv md rt
        (execStmtList X.oracle X.fields d1 ([m1] ++ post)) r := by
  rw [declsOfList_cons, declsOfList_cons]
  by_cases hc : ∃ d2 rt2, execStmtList X.oracle X.fields d1 [m1] = .continue d2 ∧ r2 = .normal rt2
  · obtain ⟨d2, rt2, hx2, rfl⟩ := hc
    rw [hx2] at ho2
    obtain ⟨-, hR2, hsh2⟩ := ho2
    obtain ⟨r3, hs3, ho3⟩ := hrest d0 d2 rt2 hR2
    refine ⟨r3, stmtListEvals_cons_normal hs1 (stmtListEvals_cons_normal hs2 hs3), ?_⟩
    rw [execStmtList_append_continue _ hx2]
    exact OutRel.seq (d1 := d1) hsh1 (OutRel.seq (d1 := d2) hsh2 ho3)
  · have hnn : ∀ rt2, r2 ≠ .normal rt2 := by
      intro rt2 heq; subst heq; revert ho2 hc
      cases execStmtList X.oracle X.fields d1 [m1] <;> simp [OutRel]
    have hnc : ∀ d2, execStmtList X.oracle X.fields d1 [m1] ≠ .continue d2 := by
      intro d2 hx; rw [hx] at ho2
      cases r2 with
      | normal rt2 => exact hnn rt2 rfl
      | returned _ _ => exact OutRel.no_return ho2
      | _ => simp [OutRel] at ho2
    refine ⟨r2, stmtListEvals_cons_normal hs1 (stmtListEvals_cons_abrupt hs2 hnn), ?_⟩
    rw [execStmtList_append_abrupt hnc]
    exact OutRel.seq (d1 := d1) hsh1
      ((ho2.transfer (S2 := S3) (ft2 := ft) (D2 := declsOf s2 ++ declsOfList rest)
        (fun _ _ _ hr => hnn _ hr) (fun _ h => List.mem_append_left _ h)
        (fun h => absurd h Bool.false_ne_true)).mono_rv (rv' := rv)
        fun h => absurd h Bool.false_ne_true)

/-- **Hoisted short-circuit statement:** `bool h2 = h0; if ((!)? h2) ct; rest` against
    `letVar r (localVar m0); ite (localVar m0) mt me; post`. -/
theorem stmtListOK_iteHoist {S2 Sm S3 : DScope} {ft rv neg : Bool} {md : Mode}
    {l : LocalLink} {r h2 : String} {mt me post : List MStmt} {ct : CStmt} {rest : List CStmt}
    (hl : l ∈ S.locals) (hfb : l.fb32 = false) (hb : l.bits ≤ 1) (hr : r ∉ S.mnames)
    (hskip : (if neg then mt else me) = [])
    (hct : StmtOK X ((S.dropC h2).addEnv (h2, .lit (if neg then 0 else 1))) S2 true false md
      (if neg then me else mt) ct)
    (hle1 : Sm.Le ((S.dropC h2).addLocal ⟨r, h2, 1, false⟩)) (hle2 : Sm.Le S2)
    (hrest : StmtListOK X Sm S3 ft rv md post rest) :
    StmtListOK X S S3 ft rv md
      (.letVar r (.localVar l.m) :: .ite (.localVar l.m) mt me :: post)
      (.varDecl .bool h2 (some (.var l.c)) :: .ifElse (hoistCond neg h2) ct .skip :: rest) := by
  intro d0 d rt hR
  obtain ⟨hv2, hs1, hx1, hR1, hsh1⟩ := iteHoist_decl_ok hR hl hfb hb hr
  have hne : r ≠ l.m := fun h => hr (by
    simp only [DScope.mnames, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨l, hl, h.symm⟩))
  have hm0 : lookupValue (bindValue d.bindings r (lookupValue d.bindings l.m)) l.m =
      lookupValue d.bindings l.m := lookupValue_bindValue_ne d.bindings _ hne.symm
  have hRct : lookupValue d.bindings l.m = (if neg then 0 else 1) →
      SRel X ((S.dropC h2).addEnv (h2, .lit (if neg then 0 else 1))) d0
        { d with bindings := bindValue d.bindings r (lookupValue d.bindings l.m) }
        (rt.declareLocal h2 (Value.word (lookupValue d.bindings l.m))) := fun hv =>
    (((hR.mono (S.dropC_le h2)).bind _ (fun hm => hr (dropC_mnames hm))).declare _
      (S.not_mem_cnames_dropC h2)).addEnv (by rw [hv]; exact lookup_declareLocal _ _ _)
  obtain ⟨r2, hs2, ho2⟩ :=
    iteHoist_if_ok hR1 hRct hv2 hm0 (lookup_declareLocal _ _ _) hskip hct hle1 hle2
  have h1 : execStmtList X.oracle X.fields d (.letVar r (.localVar l.m) :: .ite (.localVar l.m) mt me :: post) =
      execStmtList X.oracle X.fields { d with bindings := bindValue d.bindings r (lookupValue d.bindings l.m) }
        ([.ite (.localVar l.m) mt me] ++ post) :=
    execStmtList_append_continue (v1 := [.letVar r (.localVar l.m)])
      ([.ite (.localVar l.m) mt me] ++ post) hx1
  rw [h1]
  exact iteHoist_seq (h2 := h2) hs1 hsh1 hs2 ho2 hrest

/-! ## Non-overflowing checked multiplication (`bl + br ≤ 256`) -/

/-- **Checked `*` when `bl + br ≤ 256` and both operands are pure:** the product cannot
    overflow, so the judgment has `nr = true`. -/
theorem exprOK_mul_safe {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr} {t : String}
    {bl br : Nat} (hsum : bl + br ≤ 256)
    (hl : ExprOK X S pl el cl bl true) (hr : ExprOK X S pr er cr br true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    (ht : t ∉ S.mnames) (htl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (htr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    ExprOK X S ((pl ++ pr) ++ mulTail t el er) (.localVar t) (.binary .mul cl cr) 256 true := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, va, hva, hba, hcl⟩ := hl.cont hR
  obtain ⟨d2, hx2, hR2, vb, hvb, hbb, hcr⟩ := hr.cont hR1
  have hva2 : evalExpr X.oracle X.fields d2 el = some va := by
    rw [eval_stable hR1 hR2 hx2 hst, hva]
  have hprod : va * vb < 2 ^ 256 := by
    calc va * vb < 2 ^ bl * 2 ^ br := Nat.mul_lt_mul_of_lt_of_lt hba hbb
      _ = 2 ^ (bl + br) := (Nat.pow_add 2 bl br).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hsum
  have hx := mulTail_exec hR2 htl htr hva2 hvb
    (pow_mono_lt hba (by omega)) (pow_mono_lt hbb (by omega))
  rw [if_neg (by omega : ¬ 2 ^ 256 ≤ va * vb)] at hx
  refine Or.inl ⟨bindTwice d2 t (va * vb), ?_, hR2.bindTwice _ ht, va * vb, ?_, hprod, ?_⟩
  · rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]), hx]
  · simp [bindTwice, eval_localVar, lookupValue_bindValue_eq]
  · exact exprEvals_binary nofun nofun hcr hcl
      (binaryApply_mul_ok (pow_mono_lt hba (by omega)) (pow_mono_lt hbb (by omega)) hprod)

end VeritySolidCore.Direct
