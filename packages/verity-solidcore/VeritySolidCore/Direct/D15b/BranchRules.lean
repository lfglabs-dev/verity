import VeritySolidCore.Direct.Round7Rules
import VeritySolidCore.Direct.CallRules2

/-!
# D15b: Branch, short-circuit, ternary-assign, and negated-bool-call rules

1. `stmtListOK_shortAnd`: hoisted short-circuit `&&` with an arbitrary `Expr` initializer
   `bool h = ce1; if (h) { ...; h = ce2; }` against
   `pre1 ++ [letVar m1 e1, letVar m2 (localVar m1), ite (localVar m1) mt []]`.
2. `stmtListOK_iteAssign`: hoisted ternary / conditional assignment
   `T h; if (cc) ct else ce` where both branches fall through with `h` linked to `m`, against
   `pc ++ [letVar m 0, ite ec mt me]`.
3. `stmtListOK_tailCallForward`: tail-call forwarding of any 1-word/bool `Mode.callee [(me, bits)]`
   through `T h; { setup; r = g(args); h = r; } return h;` (handles arbitrary wrapper depth).
4. `stmtListOK_iteNotCall`: negated-bool call guard
   `bool h; { setup; r = g(args); h = r; } if (!h) ct else ce` against
   `msS ++ msG ++ [letVar c (!(!(eq (localVar mPos) 0))), ite (localVar c) mt me]`.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (stmtListAssignedVars)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

private theorem le_dropFmp_sa {S1 S2 : DScope} {sa : List Nat}
    (hle : DScope.Le { S1 with fmp := none } S2) (hsa : S2.smallArr = sa) :
    DScope.Le { S1 with fmp := none, smallArr := sa } S2 :=
  ⟨hle.locals, hle.ptrs, hle.consts, hle.envs, hle.refs, hle.fb, by simp,
   fun s hs => by rw [hsa]; exact hs⟩

private theorem le_dropFmp_self {S0 : DScope} :
    DScope.Le { S0 with fmp := none } S0 :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   by simp, fun _ h => h⟩

private theorem le_dropC_of_not_mem {S1 S2 : DScope} {x : String}
    (hle : S1.Le S2) (hx : x ∉ S1.cnames) : S1.Le (S2.dropC x) := by
  have h1 : ∀ l ∈ S1.locals, l.c ≠ x := fun l hl he => hx (by simp [DScope.cnames]; exact Or.inl ⟨l, hl, he⟩)
  have h2 : ∀ p ∈ S1.ptrs, p.c ≠ x := fun p hp he => hx (by simp [DScope.cnames]; exact Or.inr (Or.inl ⟨p, hp, he⟩))
  have h3 : ∀ e ∈ S1.envs, e.1 ≠ x := fun e he heq => hx (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inl ⟨e.2, heq ▸ he⟩)))
  have h4 : ∀ r ∈ S1.refs, r ≠ x := fun r hr he => hx (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inl (he ▸ hr)))))
  have h5 : ∀ f ∈ S1.fb, f.1 ≠ x := fun f hf he => hx (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.2.1, f.2.2, he ▸ hf⟩))))
  refine ⟨fun l hl => List.mem_filter.mpr ⟨hle.locals l hl, bne_iff_ne.mpr (h1 l hl)⟩,
    fun p hp => List.mem_filter.mpr ⟨hle.ptrs p hp, bne_iff_ne.mpr (h2 p hp)⟩,
    hle.consts,
    fun e he => List.mem_filter.mpr ⟨hle.envs e he, bne_iff_ne.mpr (h3 e he)⟩,
    fun r hr => List.mem_filter.mpr ⟨hle.refs r hr, bne_iff_ne.mpr (h4 r hr)⟩,
    fun f hf => List.mem_filter.mpr ⟨hle.fb f hf, bne_iff_ne.mpr (h5 f hf)⟩,
    hle.fmp, hle.smallArr⟩

private theorem not_mem_dropC_mnames {S0 : DScope} {h m : String} (hm : m ∉ S0.mnames) :
    m ∉ (S0.dropC h).mnames := fun h' => by
  apply hm
  simp only [DScope.mnames, DScope.dropC, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_filterMap] at h' ⊢
  rcases h' with (⟨l, ⟨hl, _⟩, rfl⟩ | h2) | ⟨p, ⟨hp, _⟩, hs⟩
  · exact Or.inl (Or.inl ⟨l, hl, rfl⟩)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr ⟨p, hp, hs⟩

private theorem defaultVal_word {ty : Ty} (h : ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool) :
    ty.defaultValue = Value.word 0 := by
  rcases h with rfl | rfl | rfl <;> simp [Ty.defaultValue]

private theorem shape_weaken {D1 D2 : List String} {L L' : LocalEnv}
    (h : Shape D1 L L') (hsub : ∀ x ∈ D1, x ∈ D2) : Shape D2 L L' :=
  ⟨h.1, fun i c hnc => h.2 i c (fun hi hm => hnc hi (hsub c hm))⟩

private theorem evalList_append_of_normal (fuel : Nat) (table : FunctionTable) (ctx : Context)
    {s1 s2 : List CStmt} {rt rt1 : Runtime}
    (h1 : Stmt.evalList fuel table ctx rt s1 = pure (.normal rt1)) :
    Stmt.evalList fuel table ctx rt (s1 ++ s2) = Stmt.evalList fuel table ctx rt1 s2 := by
  induction s1 generalizing rt with
  | nil =>
    simp only [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure,
      EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at h1
    subst h1; rfl
  | cons s ss ih =>
    simp only [List.cons_append, Stmt.evalList] at h1 ⊢
    cases hs : Stmt.eval fuel table ctx rt s with
    | request req => rw [hs] at h1; cases h1
    | done res =>
      rw [hs] at h1
      cases res with
      | error e => cases h1
      | ok r =>
        cases r with
        | normal rtMid => exact ih (by simpa [solidcore_simps] using h1)
        | returned _ _ | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
          simp only [solidcore_simps] at h1; cases h1

private theorem evalList_append_of_abrupt (fuel : Nat) (table : FunctionTable) (ctx : Context)
    {s1 s2 : List CStmt} {rt : Runtime} {r : Result}
    (h1 : Stmt.evalList fuel table ctx rt s1 = pure r) (hnot : ∀ rt', r ≠ .normal rt') :
    Stmt.evalList fuel table ctx rt (s1 ++ s2) = pure r := by
  induction s1 generalizing rt with
  | nil =>
    simp only [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure,
      EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq] at h1
    exact absurd h1.symm (hnot rt)
  | cons s ss ih =>
    simp only [List.cons_append, Stmt.evalList] at h1 ⊢
    cases hs : Stmt.eval fuel table ctx rt s with
    | request req => rw [hs] at h1; cases h1
    | done res =>
      rw [hs] at h1
      cases res with
      | error e => cases h1
      | ok r0 =>
        cases r0 with
        | normal rtMid => exact ih (by simpa [solidcore_simps] using h1)
        | returned _ _ | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
          simpa [solidcore_simps] using h1

private theorem stmtListEvals_append_normal {table : FunctionTable} {ctx : Context}
    {s1 s2 : List CStmt} {rt rt1 : Runtime} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 (.normal rt1))
    (h2 : StmtListEvals table ctx rt1 s2 r) :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨n1, hn1⟩ := h1.mono
  obtain ⟨n2, hn2⟩ := h2.mono
  refine ⟨max n1 n2, ?_⟩
  rw [evalList_append_of_normal _ _ _ (hn1 _ (Nat.le_max_left _ _))]
  exact hn2 _ (Nat.le_max_right _ _)

private theorem stmtListEvals_append_abrupt {table : FunctionTable} {ctx : Context}
    {s1 s2 : List CStmt} {rt : Runtime} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 r) (hnot : ∀ rt', r ≠ .normal rt') :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨n, hn⟩ := h1
  exact ⟨n, evalList_append_of_abrupt _ _ _ hn hnot⟩

private theorem outRel_mono_srel {S1 S2 : DScope} {D1 D2 : List String} {ft rv : Bool}
    {md : Mode} {d0 : DenoteState} {rt0 rt1 : Runtime} {o : StmtOutcome} {r : Result}
    (ho : OutRel X S2 d0 D1 ft rv md rt1 o r)
    (hS : ∀ d rt, SRel X S2 d0 d rt → SRel X S1 d0 d rt)
    (hsa : ∀ s ∈ S1.smallArr, s ∈ S2.smallArr)
    (hD : ∀ L', Shape D1 rt1.locals L' → Shape D2 rt0.locals L')
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    OutRel X S1 d0 D2 ft rv md rt0 o r := by
  cases o <;> cases r <;> simp only [OutRel] at ho ⊢ <;> try exact ho
  · exact ⟨ho.1, hS _ _ ho.2.1, hD _ ho.2.2⟩
  · cases md with
    | entry _ => exact ho
    | callee _ =>
      obtain ⟨hrv, hc, hst, hE, herr, himm, hlog, hcb, hs⟩ := ho
      exact ⟨hrv, hc, hst, hE, herr, himm, hlog, hcb, fun s hm => hs s (hsa s hm)⟩
    | calleePtr a b c => exact absurd rfl (hptr a b c)

private theorem outRel_mono_shape {S1 S2 : DScope} {D1 D2 : List String} {ft rv : Bool}
    {md : Mode} {d0 : DenoteState} {rt0 rt1 : Runtime} {o : StmtOutcome} {r : Result}
    (ho : OutRel X S2 d0 D1 ft rv md rt1 o r)
    (hle : S1.Le S2)
    (hD : ∀ L', Shape D1 rt1.locals L' → Shape D2 rt0.locals L')
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    OutRel X S1 d0 D2 ft rv md rt0 o r :=
  outRel_mono_srel ho (fun _ _ hR => hR.mono hle) hle.smallArr hD hptr

private theorem srel_addLocal_widen {S0 S1 : DScope} {m h : String} {bits : Nat}
    {d0 d : DenoteState} {rt : Runtime}
    (hR : SRel X S1 d0 d rt)
    (hle : DScope.Le { S0 with fmp := none } S1)
    (hsa : S1.smallArr = S0.smallArr)
    (hl : ∃ l ∈ S1.locals, l.m = m ∧ l.c = h ∧ l.fb32 = false ∧ l.bits ≤ bits) :
    SRel X { S0.addLocal ⟨m, h, bits, false⟩ with fmp := none, smallArr := S0.smallArr } d0 d rt := by
  obtain ⟨l, hmem, rfl, rfl, hfb, hbits⟩ := hl
  have h0 : SRel X { S0 with fmp := none, smallArr := S0.smallArr } d0 d rt :=
    hR.mono (le_dropFmp_sa hle hsa)
  have ⟨hlk, hbd⟩ := hR.locals l hmem
  exact h0.addLocal (by simpa [LocalLink.val, hfb] using hlk) (pow_mono_lt hbd hbits)

/-! ## 1. Hoisted short-circuit `&&` (`stmtListOK_shortAnd`) -/

private theorem exec_shortAnd_init {d0 d1 : DenoteState} {rt1 : Runtime}
    {e1 : MExpr} {ce1 : CExpr} {h m1 m2 : String} {v1 : Nat}
    (hR1 : SRel X S d0 d1 rt1)
    (he1 : evalExpr X.oracle X.fields d1 e1 = some v1) (hv1 : v1 < 2)
    (hce1 : ExprEvals X.ctx rt1 ce1 (Value.word v1) rt1)
    (hm1 : m1 ∉ S.mnames) (hm2 : m2 ∉ S.mnames) :
    let rt2 := rt1.declareLocal h (Value.word v1)
    let d1' := { d1 with bindings := bindValue d1.bindings m1 v1 }
    let d2 := { d1' with bindings := bindValue d1'.bindings m2 v1 }
    StmtEvals X.table X.ctx rt1 (.varDecl .bool h (some ce1)) (.normal rt2) ∧
    execStmtList X.oracle X.fields d1 [.letVar m1 e1, .letVar m2 (.localVar m1)] = .continue d2 ∧
    SRel X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) d0 d2 rt2 ∧
    Shape [h] rt1.locals rt2.locals := by
  intro rt2 d1' d2
  have hco : Ty.bool.coerceValue? (Value.word v1) = some (Value.word v1) :=
    tyFits_coerce (bits := 1) (by decide) hv1
  have hdecl := stmtEvals_varDecl_some (table := X.table) (x := h) hce1 hco
  have hx1 : execStmtList X.oracle X.fields d1 [.letVar m1 e1, .letVar m2 (.localVar m1)] = .continue d2 := by
    rw [execStmtList_cons, exec_letVar he1]
    have hlk : evalExpr X.oracle X.fields d1' (.localVar m1) = some v1 := by
      simp [d1', eval_localVar]
    change execStmtList X.oracle X.fields d1' [.letVar m2 (.localVar m1)] = .continue d2
    rw [execStmtList_singleton, exec_letVar hlk]
  have hR1' : SRel X (S.dropC h) d0 d1' rt1 :=
    (hR1.mono (S.dropC_le h)).bind v1 (not_mem_dropC_mnames hm1)
  have hR2 : SRel X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) d0 d2 rt2 :=
    declBind_cont hR1' (not_mem_dropC_mnames hm2) (S.not_mem_cnames_dropC h) hv1
  exact ⟨hdecl, hx1, hR2, shape_declareLocal _ hR1.frames⟩

/-- **Hoisted short-circuit `&&`**: `bool h = ce1; if (h) ct` against
    `pre1 ++ [letVar m1 e1, letVar m2 (localVar m1), ite (localVar m1) mt []]`. -/
theorem stmtListOK_shortAnd {S2 : DScope} {md : Mode} {pre1 mt : List MStmt}
    {e1 : MExpr} {ce1 : CExpr} {ct : CStmt} {h m1 m2 : String} {b1 : Nat} {nr1 : Bool}
    (he : ExprOK X S pre1 e1 ce1 b1 nr1) (hb1 : b1 ≤ 1)
    (hm1 : m1 ∉ S.mnames) (hm2 : m2 ∉ S.mnames) (hne : m1 ≠ m2)
    (hct : StmtOK X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) S2 true false md mt ct)
    (hle : { S.dropC h with fmp := none }.Le S2)
    (hl2 : ∃ l ∈ S2.locals, l.m = m2 ∧ l.c = h ∧ l.fb32 = false ∧ l.bits ≤ 1)
    (hsa : S2.smallArr = S.smallArr)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    StmtListOK X S { ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) with fmp := none, smallArr := S.smallArr }
      true false md (pre1 ++ [.letVar m1 e1, .letVar m2 (.localVar m1), .ite (.localVar m1) mt []])
      [.varDecl .bool h (some ce1), .ifElse (.var h) ct .skip] := by
  intro d0 d rt hR
  rcases he d0 d rt hR with ⟨d1, hx1, hR1, v1, hv1, hvb, hce1⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · have hv2 : v1 < 2 := pow_mono_lt hvb hb1
    obtain ⟨hdecl, hx2, hR2, hsh1⟩ := exec_shortAnd_init hR1 hv1 hv2 hce1 hm1 hm2
    set rt2 := rt.declareLocal h (Value.word v1)
    set d1' := { d1 with bindings := bindValue d1.bindings m1 v1 }
    set d2 := { d1' with bindings := bindValue d1'.bindings m2 v1 }
    have hlk_m1 : evalExpr X.oracle X.fields d2 (.localVar m1) = some v1 := by
      simp [d2, d1', eval_localVar, lookupValue_bindValue_ne _ _ hne]
    have hev_h : ExprEvals X.ctx rt2 (.var h) (Value.word v1) rt2 :=
      exprEvals_var_word (lookup_declareLocal _ _ _)
    have hxpre : execStmtList X.oracle X.fields d
        (pre1 ++ [.letVar m1 e1, .letVar m2 (.localVar m1), .ite (.localVar m1) mt []]) =
        execStmtList X.oracle X.fields d2 [.ite (.localVar m1) mt []] := by
      rw [execStmtList_append, hx1]
      change execStmtList X.oracle X.fields d1
        ([.letVar m1 e1, .letVar m2 (.localVar m1)] ++ [.ite (.localVar m1) mt []]) = _
      rw [execStmtList_append, hx2]
    rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl
    · refine ⟨_, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton
        (stmtEvals_ifElse_false hev_h rfl (by decide) (stmtEvals_skip _ _ _))), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hlk_m1, if_neg (by decide), execStmtList_nil]
      exact ⟨rfl, hR2.mono le_dropFmp_self,
        hsh1.trans (shape_weaken (Shape.refl (declsOf ct) rt2.locals) (fun x hx => by simp [declsOf, hx]))⟩
    · obtain ⟨r, hr, ho⟩ := hct d0 d2 rt2 hR2
      refine ⟨r, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton
        (stmtEvals_ifElse_true hev_h rfl (by decide) hr)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hlk_m1, if_pos (by decide)]
      exact outRel_mono_srel ho (fun _ _ hR => srel_addLocal_widen hR hle hsa hl2)
        (fun s hs => by rw [hsa]; exact hs)
        (fun _ hsh => hsh1.trans (shape_weaken hsh (fun x hx => by simp [declsOf, hx]))) hptr
  · refine ⟨_, stmtListEvals_cons_abrupt (stmtEvals_varDecl_reverts hrev) nofun, ?_⟩
    rw [execStmtList_append, hx1]; exact hrel

/-! ## 2. Hoisted conditional assignment (`stmtListOK_iteAssign`) -/

private theorem exec_iteAssign_let {S : DScope} {d0 d1 : DenoteState} {rt : Runtime}
    {h m : String} {bits vc : Nat} {ec : MExpr}
    (hR1 : SRel X (S.dropC h) d0 d1 (rt.declareLocal h (Value.word 0)))
    (hm : m ∉ (S.dropC h).mnames) (hmec : exprOnlyEnvAndUnwrittenLocals [m] ec = true)
    (hvc : evalExpr X.oracle X.fields d1 ec = some vc) :
    let d2 := { d1 with bindings := bindValue d1.bindings m 0 }
    execStmtList X.oracle X.fields d1 [.letVar m (.literal 0)] = .continue d2 ∧
    SRel X ((S.dropC h).addLocal ⟨m, h, bits, false⟩) d0 d2 (rt.declareLocal h (Value.word 0)) ∧
    evalExpr X.oracle X.fields d2 ec = some vc := by
  have hlet : execStmtList X.oracle X.fields d1 [.letVar m (.literal 0)] =
      .continue { d1 with bindings := bindValue d1.bindings m 0 } := by
    rw [execStmtList_singleton, exec_letVar (eval_literal 0)]; rfl
  refine ⟨hlet, (hR1.bind 0 hm).addLocal
      (by simpa [Runtime.lookupLocal?, LocalLink.val] using lookup_declareLocal rt h (Value.word 0))
      (by rw [lookupValue_bindValue_eq]; exact Nat.pow_pos (by decide)),
    (eval_stable hR1 (hR1.bind 0 hm) hlet (by simpa [stmtListAssignedVars] using hmec)).trans hvc⟩

/-- **Hoisted ternary / conditional assignment**: `T h; if (cc) ct else ce` where both branches
    fall through with `h` linked to `m` (width `≤ bits`), against `pc ++ [letVar m 0, ite ec mt me]`. -/
theorem stmtListOK_iteAssign {S1 S2 : DScope} {md : Mode} {ty : Ty}
    {pc mt me : List MStmt} {ec : MExpr} {cc : CExpr} {ct ce : CStmt}
    {h m : String} {bc bits : Nat} {nrc : Bool}
    (hty : ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool)
    (hc : ExprOK X (S.dropC h) pc ec cc bc nrc) (hbc : bc ≤ 256)
    (hm : m ∉ (S.dropC h).mnames) (hmec : exprOnlyEnvAndUnwrittenLocals [m] ec = true)
    (ht : StmtOK X ((S.dropC h).addLocal ⟨m, h, bits, false⟩) S1 true false md mt ct)
    (he : StmtOK X ((S.dropC h).addLocal ⟨m, h, bits, false⟩) S2 true false md me ce)
    (h1 : { S.dropC h with fmp := none }.Le S1) (h2 : { S.dropC h with fmp := none }.Le S2)
    (hl1 : ∃ l ∈ S1.locals, l.m = m ∧ l.c = h ∧ l.fb32 = false ∧ l.bits ≤ bits)
    (hl2 : ∃ l ∈ S2.locals, l.m = m ∧ l.c = h ∧ l.fb32 = false ∧ l.bits ≤ bits)
    (hsa1 : S1.smallArr = S.smallArr) (hsa2 : S2.smallArr = S.smallArr)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    StmtListOK X S { ((S.dropC h).addLocal ⟨m, h, bits, false⟩) with fmp := none, smallArr := S.smallArr }
      true false md (pc ++ [.letVar m (.literal 0), .ite ec mt me])
      [.varDecl ty h none, .ifElse cc ct ce] := by
  intro d0 d rt hR
  have hdecl : StmtEvals X.table X.ctx rt (.varDecl ty h none) (.normal (rt.declareLocal h (Value.word 0))) := by
    simpa [defaultVal_word hty] using stmtEvals_varDecl_none (table := X.table) (ctx := X.ctx) (rt := rt) (ty := ty) (x := h)
  set rt0 := rt.declareLocal h (Value.word 0)
  have hsh0 : Shape [h] rt.locals rt0.locals := shape_declareLocal _ hR.frames
  have hR0 : SRel X (S.dropC h) d0 d rt0 := (hR.mono (S.dropC_le h)).declare _ (S.not_mem_cnames_dropC h)
  rcases hc d0 d rt0 hR0 with ⟨d1, hx1, hR1, vc, hvc, hvcb, hcc⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨hlet, hR2, hvc2⟩ := exec_iteAssign_let (bits := bits) hR1 hm hmec hvc
    set d2 := { d1 with bindings := bindValue d1.bindings m 0 }
    have hxpre : execStmtList X.oracle X.fields d (pc ++ [.letVar m (.literal 0), .ite ec mt me]) =
        execStmtList X.oracle X.fields d2 [.ite ec mt me] := by
      rw [execStmtList_append, hx1]; exact execStmtList_append_continue _ hlet
    by_cases h0 : vc = 0
    · subst h0; obtain ⟨r, hr, ho⟩ := he d0 d2 rt0 hR2
      refine ⟨r, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton (stmtEvals_ifElse_false hcc rfl (by decide) hr)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hvc2, if_neg (by decide)]
      exact outRel_mono_srel ho (fun _ _ hR => srel_addLocal_widen hR h2 hsa2 hl2) (fun s hs => by rw [hsa2]; exact hs)
        (fun _ hsh => hsh0.trans (shape_weaken hsh (fun x hx => by simp [declsOf, hx]))) hptr
    · obtain ⟨r, hr, ho⟩ := ht d0 d2 rt0 hR2
      have hwt : wordTruthy (SolidCore.Solidity.Shared.norm vc) = true := by
        have hvc256 := pow_mono_lt hvcb hbc; rw [norm_of_lt hvc256]; simp [wordTruthy, norm_of_lt hvc256, h0]
      refine ⟨r, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton (stmtEvals_ifElse_true hcc rfl hwt hr)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hvc2, if_pos (bne_iff_ne.mpr h0)]
      exact outRel_mono_srel ho (fun _ _ hR => srel_addLocal_widen hR h1 hsa1 hl1) (fun s hs => by rw [hsa1]; exact hs)
        (fun _ hsh => hsh0.trans (shape_weaken hsh (fun x hx => by simp [declsOf, hx]))) hptr
  · refine ⟨_, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton (stmtEvals_ifElse_cond_reverts hrev)), ?_⟩
    rw [execStmtList_append, hx1]; exact hrel

/-! ## 3. Hoisted 1-return call block, tail-call forwarding, and negated-bool guard -/

private theorem lookup_popScope_of_none {L : LocalEnv} {h : String} {v : Value}
    (h0 : frameLookup L 0 h = none) (hl : LocalEnv.lookup? L h = some v) :
    LocalEnv.lookup? L.tail h = some v := by
  cases L with
  | nil => simp [LocalEnv.lookup?] at hl
  | cons f rest =>
    simp only [frameLookup, List.getElem?_cons_zero, Option.bind_some] at h0
    simp only [LocalEnv.lookup?] at hl
    rw [h0] at hl; exact hl

private theorem finish_hoist_call {G : InternalFunction} {b0 : BindingDecl} {r : String}
    {rtS rt1 : Runtime} {Lcall : LocalEnv} {w0 v : Word}
    (hGret : G.returns = [b0]) (hcoe : b0.ty.coerceValue? (Value.word v) = some (Value.word v))
    (hw0 : LocalEnv.lookup? rtS.locals r = some (Value.word w0))
    (hLcall : LocalEnv.assign? rtS.locals r (Value.word v) = some Lcall) :
    internalCallFinish G [r] rtS.locals (.returned rt1 [Value.word v]) =
      pure (.normal { rt1 with locals := Lcall }) := by
  simp [internalCallFinish, hGret, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_word, hcoe, internalCallAssign, Runtime.assignNamedValuesRef?,
    Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, hw0, hLcall,
    Value.coerceLike?, solidcore_simps]

private theorem hoistCall_assign_pop {Ssetup : DScope} {setup : List CStmt} {g h r : String}
    {as : List String} {msG : List MStmt} {sa' : List Nat}
    {d0 dS d1 : DenoteState} {rt0 rtS rt1 : Runtime} {v w0 wh0 : Word}
    (hRS : SRel X Ssetup d0 dS rtS) (hshS : Shape (declsOfList setup) rt0.pushScope.locals rtS.locals)
    (hfr0 : rt0.locals ≠ []) (hleS : (S.dropC h).Le Ssetup)
    (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hw0 : LocalEnv.lookup? rtS.locals r = some (Value.word w0))
    (hwh0 : LocalEnv.lookup? rtS.locals h = some (Value.word wh0))
    (hxG : execStmtList X.oracle X.fields dS msG = .continue d1)
    (hfresh : ∀ n ∈ Ssetup.mnames, n ∉ stmtListAssignedVars msG)
    (hst : StorageAgrees d1.world rt1.state) (hE : EnvFixed d0 d1) (herr : d1.errors = X.errs)
    (himm : rt1.state.immutables = X.imm0) (hlog : LogsRel X d1 rt1)
    (hcb : X.cleanBoolSlots = true → CleanBoolSlots d1.world)
    (hsa : ∀ s ∈ sa', SmallArraySlot d1.world s)
    (hrS_ev : StmtListEvals X.table X.ctx rt0.pushScope setup (.normal rtS))
    (hcall_fn : ∀ Lcall, LocalEnv.assign? rtS.locals r (Value.word v) = some Lcall →
      StmtEvals X.table X.ctx rtS (callStmt [r] g as) (.normal { rt1 with locals := Lcall })) :
    ∃ rtP, StmtEvals X.table X.ctx rt0 (.block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])) (.normal rtP) ∧
      rtP.lookupLocal? h = some (Value.word v) ∧
      SRel X { S.dropC h with fmp := none, smallArr := sa' } d0 d1 rtP ∧
      Shape [] rt0.locals rtP.locals := by
  obtain ⟨Lcall, hLcall, hlk_r, hlk_o⟩ := localEnv_assign (v := Value.word v) hw0
  have hwh1 : LocalEnv.lookup? Lcall h = some (Value.word wh0) := by rw [hlk_o h hrh.symm]; exact hwh0
  obtain ⟨L3, hL3, hlk_h3, hlk_o3⟩ := localEnv_assign (v := Value.word v) hwh1
  have hblk := stmtEvals_block (stmtListEvals_append_normal hrS_ev
    (stmtListEvals_cons_normal (hcall_fn Lcall hLcall)
      (stmtListEvals_singleton (stmtEvals_assign_var_var (rt := { rt1 with locals := Lcall }) hwh1 hlk_r hL3))))
  have hsh3 : Shape (declsOfList setup) rt0.pushScope.locals L3 := by
    have h1 := (hshS.trans (Shape.assign (D := []) hLcall)).trans (Shape.assign (D := []) hL3)
    simpa [List.append_nil] using h1
  have hR1 := hRS.restore (rt' := rt1) hxG hfresh hst hE herr himm hlog hcb none (by intro _ h; cases h) sa' hsa
  have hR3 := ((hR1.assignC (rt := { rt1 with locals := rtS.locals }) hLcall hlk_o).assignC
    (rt := { rt1 with locals := Lcall }) hL3 hlk_o3)
  have hleBase : DScope.Le { S.dropC h with fmp := none, smallArr := sa' }
      { Ssetup with fmp := none, smallArr := sa' } :=
    ⟨hleS.locals, hleS.ptrs, hleS.consts, hleS.envs, hleS.refs, hleS.fb, by simp, fun _ hs => hs⟩
  have hle3 : DScope.Le { S.dropC h with fmp := none, smallArr := sa' }
      (({ Ssetup with fmp := none, smallArr := sa' }.dropC r).dropC h) :=
    le_dropC_of_not_mem (le_dropC_of_not_mem hleBase hrS) (S.not_mem_cnames_dropC h)
  have hpop := SRel.popBlock hR3 hsh3 hle3 hfrS hfr0
  refine ⟨({ rt1 with locals := L3 }).popScope, by simpa [Result.mapRuntime] using hblk, ?_, hpop.1, hpop.2⟩
  simpa [Runtime.popScope, Runtime.lookupLocal?] using
    lookup_popScope_of_none (hsh3.2 0 h (fun _ => hhs) rfl) hlk_h3

private theorem exec_hoistCall_after_setup {Ssetup SG' : DScope} {setup : List CStmt}
    {g h r : String} {as : List String} {G : InternalFunction} {b0 : BindingDecl}
    {srcs : List ArgSrc} {msS msG : List MStmt} {me : MExpr} {bits : Nat} {ty : Ty} {rvG : Bool}
    (hleS : (S.dropC h).Le Ssetup) (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0])
    (hcoe : ∀ w, w < 2 ^ bits → b0.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG (.callee [(me, bits)]) msG G.body)
    {d0 d dS : DenoteState} {rt rtS : Runtime}
    (hdeclH : StmtEvals X.table X.ctx rt (.varDecl ty h none) (.normal (rt.declareLocal h (Value.word 0))))
    (hsh0 : Shape [h] rt.locals (rt.declareLocal h (Value.word 0)).locals)
    (hfr0 : (rt.declareLocal h (Value.word 0)).locals ≠ [])
    (hxS : execStmtList X.oracle X.fields d msS = .continue dS)
    (hrS_ev : StmtListEvals X.table X.ctx (rt.declareLocal h (Value.word 0)).pushScope setup (.normal rtS))
    (hRS : SRel X Ssetup d0 dS rtS) (hshS : Shape (declsOfList setup) (rt.declareLocal h (Value.word 0)).pushScope.locals rtS.locals) :
    (∃ d1 rt1 v, execStmtList X.oracle X.fields d (msS ++ msG) = .continue d1 ∧
      evalExpr X.oracle X.fields d1 me = some v ∧ v < 2 ^ bits ∧
      StmtListEvals X.table X.ctx rt [.varDecl ty h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])] (.normal rt1) ∧
      rt1.lookupLocal? h = some (Value.word v) ∧
      SRel X { S.dropC h with fmp := none, smallArr := SG'.smallArr } d0 d1 rt1 ∧ Shape [h] rt.locals rt1.locals) ∨
    (∃ bytes rt1 rd, execStmtList X.oracle X.fields d (msS ++ msG) = .revertWithData bytes ∧
      StmtListEvals X.table X.ctx rt [.varDecl ty h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])] (.reverted rt1 rd) ∧
      RevertAgrees X.P bytes rd) := by
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hRS hc.params hc.nodup hc.len hc.links
  have hleFmp : (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts).Le
      (calleeScope G.params srcs Ssetup.fmp Ssetup.smallArr Ssetup.consts) :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, (fun _ h => by cases h), fun _ h => h⟩
  obtain ⟨rc, hrc, hoc⟩ := hbody d0 dS _ (hRG.mono hleFmp)
  rw [← ctx_checked_eq hc.checked] at hrc; revert hoc
  cases hxG : execStmtList X.oracle X.fields dS msG <;> cases rc <;> intro hoc <;> simp only [OutRel] at hoc <;> try contradiction
  case «continue».returned d1 rt1 vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := hoc
    rw [List.map_singleton, denoteEvalExprList_cons, denoteEvalExprList_nil] at hws
    cases hval : evalExpr X.oracle X.fields d1 me with
    | none => simp [hval] at hws
    | some v =>
      simp only [hval, Option.some.injEq] at hws; subst hws; subst hvs; simp only [List.map_singleton, WordsFit] at hfit
      obtain ⟨w0, hw0⟩ := hRS.word_of_holds hrhold; obtain ⟨wh0, hwh0⟩ := hRS.word_of_holds hhhold
      obtain ⟨rtP, hblk, hlkh, hRP, hshP⟩ := hoistCall_assign_pop hRS hshS hfr0 hleS hfrS hrS hhs hrh hw0 hwh0
        hxG hc.fresh hst hE herr himm hlog hcb hsa hrS_ev (fun Lcall hLcall =>
          stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hrc (finish_hoist_call hGret (hcoe v hfit.1) hw0 hLcall)) nofun)
      exact Or.inl ⟨d1, rtP, v, by rw [execStmtList_append, hxS]; exact hxG, hval, hfit.1,
        stmtListEvals_cons_normal hdeclH (stmtListEvals_singleton hblk), hlkh, hRP, by simpa [List.append_nil] using hsh0.trans hshP⟩
  case revertWithData.reverted bytes rt1 rd =>
    exact Or.inr ⟨bytes, rt1.popScope, rd, by rw [execStmtList_append, hxS]; exact hxG,
      stmtListEvals_cons_normal hdeclH (stmtListEvals_singleton (by
        simpa [Result.mapRuntime, callStmt] using stmtEvals_block (stmtListEvals_append_normal hrS_ev
          (stmtListEvals_cons_abrupt (stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hrc (finish_reverted _ _ _ _ _)) nofun) nofun)))), hoc⟩
  case «continue».normal d1 rt1 => exact absurd hoc.1 Bool.false_ne_true

/-- Execute `T h; { setup; r = g(args); h = r; }` when `g` returns a single word `v` matching `me`. -/
private theorem exec_hoistCallBlock {Ssetup SG' : DScope} {setup : List CStmt} {g h r : String}
    {as : List String} {G : InternalFunction} {b0 : BindingDecl} {srcs : List ArgSrc}
    {msS msG : List MStmt} {me : MExpr} {bits : Nat} {ty : Ty} {rvG : Bool}
    (hty : ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool)
    (hsetup : StmtListOK X ((S.dropC h).addEnv (h, .lit 0)) Ssetup true false (.callee [(me, bits)]) msS setup)
    (hleS : (S.dropC h).Le Ssetup) (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0])
    (hcoe : ∀ w, w < 2 ^ bits → b0.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG (.callee [(me, bits)]) msG G.body)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    (∃ d1 rt1 v, execStmtList X.oracle X.fields d (msS ++ msG) = .continue d1 ∧
      evalExpr X.oracle X.fields d1 me = some v ∧ v < 2 ^ bits ∧
      StmtListEvals X.table X.ctx rt [.varDecl ty h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])] (.normal rt1) ∧
      rt1.lookupLocal? h = some (Value.word v) ∧
      SRel X { S.dropC h with fmp := none, smallArr := SG'.smallArr } d0 d1 rt1 ∧ Shape [h] rt.locals rt1.locals) ∨
    (∃ bytes rt1 rd, execStmtList X.oracle X.fields d (msS ++ msG) = .revertWithData bytes ∧
      StmtListEvals X.table X.ctx rt [.varDecl ty h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])] (.reverted rt1 rd) ∧
      RevertAgrees X.P bytes rd) := by
  have hdeclH : StmtEvals X.table X.ctx rt (.varDecl ty h none) (.normal (rt.declareLocal h (Value.word 0))) := by
    simpa [defaultVal_word hty] using stmtEvals_varDecl_none (table := X.table) (ctx := X.ctx) (rt := rt) (ty := ty) (x := h)
  set rt0 := rt.declareLocal h (Value.word 0)
  have hsh0 : Shape [h] rt.locals rt0.locals := shape_declareLocal _ hR.frames
  have hfr0 : rt0.locals ≠ [] := by
    cases hrl : rt.locals with | nil => exact absurd hrl hR.frames | cons _ _ => simp [rt0, Runtime.declareLocal, LocalEnv.declare, hrl]
  have hR0 : SRel X ((S.dropC h).addEnv (h, .lit 0)) d0 d rt0.pushScope :=
    (((hR.mono (S.dropC_le h)).declare _ (S.not_mem_cnames_dropC h)).addEnv
      (by simpa [Runtime.lookupLocal?, EnvW.val] using lookup_declareLocal rt h (Value.word 0))).pushScope
  obtain ⟨rS, hrS_ev, hoS⟩ := hsetup d0 d rt0.pushScope hR0; revert hoS
  cases hxS : execStmtList X.oracle X.fields d msS <;> cases rS <;> intro hoS <;> simp only [OutRel] at hoS <;> try contradiction
  case «continue».returned => exact absurd hoS.1 Bool.false_ne_true
  case «continue».normal dS rtS =>
    exact exec_hoistCall_after_setup hleS hfrS hrS hhs hrh hc hGret hcoe hrhold hhhold hbody hdeclH hsh0 hfr0 hxS hrS_ev hoS.2.1 hoS.2.2
  case revertWithData.reverted bytes rtS rd =>
    exact Or.inr ⟨bytes, rtS.popScope, rd, by rw [execStmtList_append, hxS],
      stmtListEvals_cons_normal hdeclH (stmtListEvals_singleton (by
        simpa [Result.mapRuntime] using stmtEvals_block (stmtListEvals_append_abrupt hrS_ev nofun))), hoS⟩

private theorem returnListEvals_var_word {rt : Runtime} {h : String} {v : Word}
    (hlk : rt.lookupLocal? h = some (Value.word v)) :
    ExprReturnListEvals X.ctx rt [.var h] [Value.word v] rt := by
  have hnm : rt.lookupMemoryRef? h = none := by simp [Runtime.lookupMemoryRef?, hlk]
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hf; omega⟩
  rw [Expr.evalReturnListFuel.eq_def]
  simp only [Expr.evalReturnValue, hnm, (exprEvals_var_word (ctx := X.ctx) hlk).eval,
    Expr.evalReturnListFuel.eq_def, solidcore_simps]

/-- **Tail-call forwarding**: forwards any 1-word/bool `Mode.callee [(me, bits)]` through
    `T h; { setup; r = g(args); h = r; } return h;`. -/
theorem stmtListOK_tailCallForward {Ssetup SG' : DScope} {setup : List CStmt} {g h r : String}
    {as : List String} {G : InternalFunction} {b0 : BindingDecl} {srcs : List ArgSrc}
    {msS msG : List MStmt} {me : MExpr} {bits : Nat} {ty : Ty} {rvG : Bool}
    (hty : ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool)
    (hsetup : StmtListOK X ((S.dropC h).addEnv (h, .lit 0)) Ssetup true false (.callee [(me, bits)]) msS setup)
    (hleS : (S.dropC h).Le Ssetup)
    (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0])
    (hcoe : ∀ w, w < 2 ^ bits → b0.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG
      (.callee [(me, bits)]) msG G.body)
    {clean256 : Bool} (hbits : clean256 = true → bits ≤ 256) :
    StmtListOK X S { S with smallArr := SG'.smallArr } false true (.callee [(me, bits)]) (msS ++ msG)
      [.varDecl ty h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)]),
       .returnValues [if clean256 then .castOp .uintCleanup 256 (.var h) else .var h]] := by
  intro d0 d rt hR
  rcases exec_hoistCallBlock hty hsetup hleS hfrS hrS hhs hrh hc hGret hcoe hrhold hhhold hbody hR with
    ⟨d1, rt1, v, hx, hval, hv, hev, hlkh, hR1, _⟩ | ⟨bytes, rt1, rd, hx, hev, hrel⟩
  · have hret : StmtEvals X.table X.ctx rt1
        (.returnValues [if clean256 then .castOp .uintCleanup 256 (.var h) else .var h])
        (.returned rt1 [Value.word v]) := by
      cases clean256 with
      | false => exact stmtEvals_returnValues (returnListEvals_var_word hlkh)
      | true =>
        have hv256 : v < 2 ^ 256 := pow_mono_lt hv (hbits rfl)
        exact stmtEvals_returnValues (exprReturnListEvals_cons (fun _ h => by cases h)
          (exprEvals_uintCleanup (exprEvals_var_word hlkh) (uintCleanup_word_of_lt (by omega) (by omega) hv256))
          (exprReturnListEvals_nil _ _))
    refine ⟨_, stmtListEvals_append_normal (s1 := [.varDecl ty h none,
      .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
      (s2 := [.returnValues [if clean256 then .castOp .uintCleanup 256 (.var h) else .var h]])
      hev (stmtListEvals_singleton hret), ?_⟩
    rw [hx]
    exact ⟨rfl, ⟨[v], by simp [denoteEvalExprList_cons, denoteEvalExprList_nil, hval], rfl, ⟨hv, trivial⟩⟩,
      hR1.storage, hR1.env, hR1.errors, hR1.imm.1, hR1.logs, hR1.cleanBool, hR1.smallArr⟩
  · refine ⟨_, stmtListEvals_append_abrupt (s1 := [.varDecl ty h none,
      .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
      (s2 := [.returnValues [if clean256 then .castOp .uintCleanup 256 (.var h) else .var h]])
      hev nofun, ?_⟩
    rw [hx]; exact hrel

private theorem exprEvals_not_bool {rt : Runtime} {h : String} {v : Nat}
    (hlk : rt.lookupLocal? h = some (Value.word v)) (hv : v < 2) :
    ExprEvals X.ctx rt (.unary .logicalNot (.var h)) (Value.word (if v = 0 then 1 else 0)) rt := by
  have hvE : ExprEvals X.ctx rt (.var h) (Value.word v) rt := exprEvals_var_word hlk
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have hvh := hvE g (by simp [Expr.orderFuel] at hf ⊢; omega)
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
    simp [hvh, UnaryOp.apply, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]

private theorem iteNotCall_eval_c {d1 : DenoteState} {mPos : String} {v : Nat}
    (hval : evalExpr X.oracle X.fields d1 (.logicalNot (.eq (.localVar mPos) (.literal 0))) = some v) :
    evalExpr X.oracle X.fields d1 (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) =
      some (if v = 0 then 1 else 0) := by
  have hpos : v = if lookupValue d1.bindings mPos = 0 then 0 else 1 := by
    simp only [eval_logicalNot, eval_eq, eval_localVar, eval_literal, Option.some.injEq] at hval
    by_cases hz : lookupValue d1.bindings mPos = 0 <;> simp [hz, Denote.boolWord, wordNormalize] at hval ⊢ <;> omega
  have hnot_v : (if v = 0 then 1 else 0) = if lookupValue d1.bindings mPos = 0 then 1 else 0 := by
    rw [hpos]; split <;> rfl
  rw [hnot_v]
  have heq0 : evalExpr X.oracle X.fields d1 (.eq (.localVar mPos) (.literal 0)) =
      some (Denote.boolWord (decide (lookupValue d1.bindings mPos = 0))) := by
    simpa [wordNormalize] using eval_eq (oracle := X.oracle) (fields := X.fields) (d := d1)
      (eval_localVar mPos) (eval_literal 0)
  rw [eval_logicalNot (eval_logicalNot heq0)]
  by_cases hz : lookupValue d1.bindings mPos = 0 <;> simp [hz, Denote.boolWord]

private theorem iteNotCall_out {S' : DScope} {d0 : DenoteState} {h : String} {ct ce : CStmt}
    {ft ft' rv rv' : Bool} {md : Mode} {rt rt1 : Runtime} {mo : StmtOutcome} {r : Result}
    (hsh1 : Shape [h] rt.locals rt1.locals)
    (ho : OutRel X S' d0 (declsOf ct) ft rv md rt1 mo r)
    (hsub : ∀ x ∈ declsOf ct, x ∈ declsOf ct ++ declsOf ce)
    (hft : ft = true → ft' = true) (hrv : rv = true → rv' = true)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    OutRel X S' d0 ([h] ++ (declsOf ct ++ declsOf ce)) ft' rv' md rt mo r := by
  have h1 := outRel_mono_shape ho (DScope.Le.refl _)
    (fun _ hsh => hsh1.trans (shape_weaken hsh hsub)) hptr
  cases mo <;> cases r <;> simp only [OutRel] at h1 ⊢ <;> try exact h1
  · exact ⟨hft h1.1, h1.2.1, h1.2.2⟩
  · cases md with
    | entry _ => exact h1
    | callee _ => exact ⟨hrv h1.1, h1.2⟩
    | calleePtr a b c => exact absurd rfl (hptr a b c)

/-- **Negated-bool call guard**: `bool h; { setup; r = g(args); h = r; } if (!h) ct else ce`
    against `msS ++ msG ++ [letVar c (!(!(eq (localVar mPos) 0)))] ++ ds ++ [ite (localVar c) mt me]`. -/
theorem stmtListOK_iteNotCall {Ssetup SG' S' : DScope} {setup : List CStmt} {g h r c mPos : String}
    {as : List String} {G : InternalFunction} {b0 : BindingDecl} {srcs : List ArgSrc}
    {msS msG ds mt me : List MStmt} {ct ce : CStmt} {md : Mode} {rvG ft1 ft2 rv1 rv2 : Bool}
    (hsetup : StmtListOK X ((S.dropC h).addEnv (h, .lit 0)) Ssetup true false (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msS setup)
    (hleS : (S.dropC h).Le Ssetup) (hfrS : ∀ x ∈ (S.dropC h).cnames, x ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0]) (hb0 : b0.ty = .bool)
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msG G.body)
    (hcF : c ∉ (S.dropC h).mnames) (hds : deadLetsB ds = true)
    (hdsF : ∀ x ∈ (S.dropC h).mnames, x ∉ stmtListAssignedVars ds)
    (hdsC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) (.localVar c) = true)
    (ht : StmtOK X { S.dropC h with fmp := none, smallArr := SG'.smallArr } S' ft1 rv1 md mt ct)
    (he : StmtOK X { S.dropC h with fmp := none, smallArr := SG'.smallArr } S' ft2 rv2 md me ce)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    StmtListOK X S S' (ft1 || ft2) (rv1 || rv2) md
      (msS ++ msG ++ [.letVar c (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0))))] ++ ds ++ [.ite (.localVar c) mt me])
      [.varDecl .bool h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)]), .ifElse (.unary .logicalNot (.var h)) ct ce] := by
  intro d0 d rt hR
  have hcoe : ∀ w, w < 2 ^ 1 → b0.ty.coerceValue? (Value.word w) = some (Value.word w) := fun w hw => by rw [hb0]; exact tyFits_coerce (bits := 1) (by decide) hw
  rcases exec_hoistCallBlock (Or.inr (Or.inr rfl)) hsetup hleS hfrS hrS hhs hrh hc hGret hcoe hrhold hhhold hbody hR with
    ⟨d1, rt1, v, hx, hval, hv, hev, hlkh, hR1, hsh1⟩ | ⟨bytes, rt1, rd, hx, hev, hrel⟩
  · set d2' := { d1 with bindings := bindValue d1.bindings c (if v = 0 then 1 else 0) }
    have hlet : execStmtList X.oracle X.fields d1 [.letVar c (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0))))] = .continue d2' := by
      rw [execStmtList_singleton, exec_letVar (iteNotCall_eval_c hval)]
    have hR2' : SRel X { S.dropC h with fmp := none, smallArr := SG'.smallArr } d0 d2' rt1 := hR1.bind _ hcF
    obtain ⟨d2, hxds, hwds, herds, hids⟩ := exec_deadLets (X := X) (d := d2') hds
    have hR2 := hR2'.deadLets hxds hwds herds hids hdsF; have hcc := exprEvals_not_bool (X := X) hlkh hv
    have hmc : evalExpr X.oracle X.fields d2 (.localVar c) = some (if v = 0 then 1 else 0) :=
      (eval_stable hR2' hR2 hxds hdsC).trans (by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _))
    have hxpre : execStmtList X.oracle X.fields d (msS ++ msG ++ [.letVar c (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0))))] ++ ds ++ [.ite (.localVar c) mt me]) =
        execStmtList X.oracle X.fields d2 [.ite (.localVar c) mt me] := by
      rw [List.append_assoc, List.append_assoc, execStmtList_append_continue _ hx, execStmtList_append_continue _ hlet, execStmtList_append_continue _ hxds]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · obtain ⟨rT, hrT, hoT⟩ := ht d0 d2 rt1 hR2
      refine ⟨rT, stmtListEvals_append_normal hev (stmtListEvals_singleton (stmtEvals_ifElse_true hcc rfl (by decide) hrT)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hmc, if_pos (by decide)]
      simpa [declsOfList, declsOf, List.append_assoc] using iteNotCall_out (ft' := ft1 || ft2) (rv' := rv1 || rv2) hsh1 hoT (fun _ => List.mem_append_left _) (by intro h; simp [h]) (by intro h; simp [h]) hptr
    · obtain ⟨rE, hrE, hoE⟩ := he d0 d2 rt1 hR2
      refine ⟨rE, stmtListEvals_append_normal hev (stmtListEvals_singleton (stmtEvals_ifElse_false hcc rfl (by decide) hrE)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hmc, if_neg (by decide)]
      have hE := iteNotCall_out (ft' := ft1 || ft2) (rv' := rv1 || rv2) hsh1 hoE (ce := ct) (fun _ => List.mem_append_left _) (by intro h; simp [h]) (by intro h; simp [h]) hptr
      exact outRel_mono_shape hE (DScope.Le.refl _) (fun _ hsh => shape_weaken hsh (fun x hx => by
        simp [declsOfList, declsOf] at hx ⊢; tauto)) hptr
  · refine ⟨_, stmtListEvals_append_abrupt hev nofun, ?_⟩
    rw [execStmtList_append, execStmtList_append, execStmtList_append, hx]; exact hrel

/-! ## 4. Model-side alias assignment and early-exit `if` merge -/

/-- A model `assignVar dst (localVar l.m)` (no SolidCore statement) where `dst ∉ S.mnames`
    links `dst` to the same SolidCore local `l.c` with the same bit-width and `fb32` flag. -/
theorem stmtListOK_mAssign {X : DCtx} {S : DScope} {md : Mode} {dst : String} {l : LocalLink}
    (hl : l ∈ S.locals) (hdst : dst ∉ S.mnames) :
    StmtListOK X S (S.addLocal ⟨dst, l.c, l.bits, l.fb32⟩) true false md
      [.assignVar dst (.localVar l.m)] [] := by
  intro d0 d rt hR
  have hstep : execStmtList X.oracle X.fields d [.assignVar dst (.localVar l.m)] =
      .continue { d with bindings := bindValue d.bindings dst (lookupValue d.bindings l.m) } := by
    rw [execStmtList_singleton, exec_assignVar (eval_localVar l.m)]
  have hR' : SRel X (S.addLocal ⟨dst, l.c, l.bits, l.fb32⟩) d0
      { d with bindings := bindValue d.bindings dst (lookupValue d.bindings l.m) } rt := by
    refine (hR.bind (lookupValue d.bindings l.m) hdst).addLocal ?_ ?_
    · rw [lookupValue_bindValue_eq]; exact (hR.locals l hl).1
    · rw [lookupValue_bindValue_eq]; exact (hR.locals l hl).2
  refine ⟨.normal rt, stmtListEvals_nil _ _ _, ?_⟩
  rw [hstep]; exact ⟨rfl, hR', Shape.refl _ _⟩

private theorem outRel_weaken_rv {X : DCtx} {S : DScope} {d0 : DenoteState} {D : List String}
    {ft rv1 rv2 : Bool} {md : Mode} {rt : Runtime} {mo : StmtOutcome} {r : Result}
    (h : OutRel X S d0 D ft rv1 md rt mo r) (hrv : rv1 = true → rv2 = true)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    OutRel X S d0 D ft rv2 md rt mo r := by
  cases mo <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  cases md with
  | entry _ => exact h
  | callee _ => exact ⟨hrv h.1, h.2⟩
  | calleePtr a b c => exact absurd rfl (hptr a b c)

private theorem outRel_of_no_ft {X : DCtx} {S1 S2 : DScope} {d0 : DenoteState} {D1 D2 : List String}
    {ft2 rv1 rv2 : Bool} {md : Mode} {rt : Runtime} {mo : StmtOutcome} {r : Result}
    (h : OutRel X S1 d0 D1 false rv1 md rt mo r) (hrv : rv1 = true → rv2 = true)
    (hsa : S1.smallArr = S2.smallArr)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    OutRel X S2 d0 D2 ft2 rv2 md rt mo r := by
  cases mo <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · cases h.1
  · cases md with
    | entry _ => exact h
    | callee _ => exact ⟨hrv h.1, hsa ▸ h.2⟩
    | calleePtr a b c => exact absurd rfl (hptr a b c)

/-- Early-exit `if (cc) ct; rest` (where `ct` never falls through, `ftT = false`, and may either
    revert or return, `rvT : Bool`) against `pc ++ ds ++ [.ite ec mt me]`. -/
theorem stmtListOK_iteEarly {X : DCtx} {S St Sr : DScope} {ftR rvT rvR : Bool} {md : Mode}
    {pc ds mt me : List MStmt} {ec : MExpr} {cc : CExpr} {ct : CStmt} {rest : List CStmt}
    {bc : Nat} {nc : Bool}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (hds : deadLetsB ds = true)
    (hfr : ∀ x ∈ S.mnames, x ∉ stmtListAssignedVars ds)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) ec = true)
    (ht : StmtOK X S St false rvT md mt ct)
    (hrest : StmtListOK X S Sr ftR rvR md me rest)
    (hsa : St.smallArr = Sr.smallArr)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    StmtListOK X S Sr ftR (rvT || rvR) md (pc ++ ds ++ [.ite ec mt me])
      (.ifElse cc ct .skip :: rest) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx1, hR1, vc, hvc, hvcb, hcc⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · have hvc256 : vc < 2 ^ 256 := pow_mono_lt hvcb hbc
    obtain ⟨d2, hx2, hw, herr, hi⟩ := exec_deadLets (X := X) (d := d1) hds
    have hR2 := hR1.deadLets hx2 hw herr hi hfr
    have hvc2 : evalExpr X.oracle X.fields d2 ec = some vc :=
      (eval_stable hR1 hR2 hx2 hst).trans hvc
    have hxpre : execStmtList X.oracle X.fields d (pc ++ ds ++ [.ite ec mt me]) =
        execStmtList X.oracle X.fields d2 [.ite ec mt me] := by
      rw [List.append_assoc, execStmtList_append_continue _ hx1, execStmtList_append_continue _ hx2]
    by_cases h0 : vc = 0
    · subst h0
      obtain ⟨r, hr, ho⟩ := hrest d0 d2 rt hR2
      refine ⟨r, stmtListEvals_cons_normal (stmtEvals_ifElse_false hcc rfl (by decide) (stmtEvals_skip _ _ _)) hr, ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hvc2, if_neg (by decide)]
      exact outRel_weaken_rv (outRel_mono_shape ho (DScope.Le.refl _)
        (fun _ hsh => shape_weaken hsh (fun _ hx => List.mem_append_right _ hx)) hptr)
        (fun h => by simp [h]) hptr
    · obtain ⟨r, hr, ho⟩ := ht d0 d2 rt hR2
      have hwt : wordTruthy (SolidCore.Solidity.Shared.norm vc) = true := by
        rw [norm_of_lt hvc256]; simp [wordTruthy, norm_of_lt hvc256, h0]
      have hnotN : ∀ rt', r ≠ .normal rt' := by
        intro rt' hne; subst hne
        cases hxmt : execStmtList X.oracle X.fields d2 mt <;> rw [hxmt] at ho <;> simp [OutRel] at ho
      refine ⟨r, stmtListEvals_cons_abrupt (stmtEvals_ifElse_true hcc rfl hwt hr) hnotN, ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite hvc2, if_pos (bne_iff_ne.mpr h0)]
      exact outRel_of_no_ft ho (fun h => by simp [h]) hsa hptr
  · refine ⟨_, stmtListEvals_cons_abrupt (stmtEvals_ifElse_cond_reverts hrev) nofun, ?_⟩
    rw [List.append_assoc, execStmtList_append, hx1]; exact hrel

/-! ## Hoisted negated bool-call `require`: `bool h; { setup; r = g(as); h = r; } require(!h, Err())` -/

private theorem exprEvals_logicalNot_var {ctx : Context} {rt : Runtime} {h : String} {v : Nat}
    (hlk : rt.lookupLocal? h = some (Value.word v)) (hv256 : v < 2 ^ 256) :
    ExprEvals ctx rt (.unary .logicalNot (.var h)) (Value.word (if v = 0 then 1 else 0)) rt := by
  intro f hf
  cases f with
  | zero => simp [Expr.orderFuel] at hf
  | succ k =>
    have hk : Expr.orderFuel (.var h) < k := by simp [Expr.orderFuel] at hf ⊢; omega
    simp only [Expr.evalFuel, exprEvals_var_word hlk k hk, solidcore_simps]
    by_cases h0 : v = 0 <;>
      simp [UnaryOp.apply, h0, norm_of_lt hv256, wordTruthy,
        SolidCore.Solidity.Source.boolWord, solidcore_simps]

private theorem exec_reqNotCall_step {d1 : DenoteState} {rt1 : Runtime}
    {mPos mNeg err h : String} {v : Nat} {S' : DScope} {d0 : DenoteState}
    (hR1 : SRel X S' d0 d1 rt1) (hfrN : mNeg ∉ S'.mnames)
    (hv : evalExpr X.oracle X.fields d1 (.logicalNot (.eq (.localVar mPos) (.literal 0))) = some v)
    (hvb : v < 2) (hlkh : rt1.lookupLocal? h = some (Value.word v))
    (hE : ErrorAgrees X err []) :
    let mTail : List MStmt :=
      [.letVar mNeg (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))),
       .requireError (.localVar mNeg) err []]
    (∃ d2, execStmtList X.oracle X.fields d1 mTail = .continue d2 ∧
      StmtEvals X.table X.ctx rt1 (.requireCustom (.unary .logicalNot (.var h)) err []) (.normal rt1) ∧
      SRel X S' d0 d2 rt1) ∨
    (∃ bytes rd, execStmtList X.oracle X.fields d1 mTail = .revertWithData bytes ∧
      StmtEvals X.table X.ctx rt1 (.requireCustom (.unary .logicalNot (.var h)) err []) (.reverted rt1 rd) ∧
      RevertAgrees X.P bytes rd) := by
  intro mTail
  have hv256 : v < 2 ^ 256 := Nat.lt_trans hvb (by decide)
  have hneg : evalExpr X.oracle X.fields d1
      (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) =
      some (if v = 0 then 1 else 0) := by
    simp only [Denote.evalExpr, Denote.boolWord] at hv ⊢
    by_cases hp : lookupValue d1.bindings mPos = 0 <;> simp [hp, wordNormalize] at hv ⊢ <;> subst hv <;> simp
  have hcc := exprEvals_logicalNot_var (ctx := X.ctx) hlkh hv256
  have hces : ExprListEvals X.ctx rt1 [] [] rt1 :=
    fun f hf => by cases f with | zero => simp [Expr.listEvalFuel] at hf | succ _ => rfl
  set u := if v = 0 then 1 else 0
  have hu256 : u < 2 ^ 256 := by dsimp [u]; split <;> decide
  set d2 : DenoteState := { d1 with bindings := bindValue d1.bindings mNeg u }
  have hl2 : evalExpr X.oracle X.fields d2 (.localVar mNeg) = some u := by simp [Denote.evalExpr, d2]
  by_cases h0 : v = 0
  · subst h0
    refine Or.inl ⟨d2, ?_, ?_, hR1.bind u hfrN⟩
    · rw [execStmtList_cons, exec_letVar hneg]; dsimp only; rw [execStmtList_singleton]
      have hl2' : evalExpr X.oracle X.fields { d1 with bindings := bindValue d1.bindings mNeg 1 } (.localVar mNeg) = some 1 := by simpa [d2, u] using hl2
      simpa [d2, u, wordNormalize] using exec_requireError_true hl2' (by decide)
    · exact stmtEvals_requireCustom_true hcc hces (expectWord_of_lt hu256) (by rw [wordTruthy_of_lt hu256]; simp [u])
  · obtain ⟨bytes, hb, hrel⟩ := hE [] trivial
    refine Or.inr ⟨bytes, _, ?_, ?_, hrel⟩
    · rw [execStmtList_cons, exec_letVar hneg]; dsimp only; rw [execStmtList_singleton]
      have hl2' : evalExpr X.oracle X.fields { d1 with bindings := bindValue d1.bindings mNeg 0 } (.localVar mNeg) = some 0 := by simpa [d2, u, h0] using hl2
      simpa [d2, u, h0, wordNormalize] using exec_requireError_false hl2' (by rfl) (by rw [hR1.errors]; exact hb)
    · exact stmtEvals_requireCustom_false hcc hces (expectWord_of_lt hu256)
        (by rw [wordTruthy_of_lt hu256]; simp [u, h0]) (materializeForValueUseList_words _ _ [])

/-- **Hoisted negated bool-call `require`**: `bool h; { setup; r = g(as); h = r; } require(!h, Err())`
against `msS ++ msG ++ [letVar mNeg (!!(mPos == 0)), requireError mNeg Err []]`. -/
theorem stmtListOK_reqNotCall {Ssetup SG' : DScope} {md : Mode} {setup : List CStmt}
    {g h r err mPos mNeg : String} {as : List String} {G : InternalFunction} {b0 : BindingDecl}
    {srcs : List ArgSrc} {msS msG : List MStmt} {rvG : Bool}
    (hsetup : StmtListOK X ((S.dropC h).addEnv (h, .lit 0)) Ssetup true false
      (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msS setup)
    (hleS : (S.dropC h).Le Ssetup) (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0])
    (hcoe : ∀ w, w < 2 ^ 1 → b0.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG
      (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msG G.body)
    (hfrN : mNeg ∉ (S.dropC h).mnames) (hE : ErrorAgrees X err []) :
    StmtListOK X S { S.dropC h with fmp := none, smallArr := SG'.smallArr } true false md
      (msS ++ msG ++
        [.letVar mNeg (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))),
         .requireError (.localVar mNeg) err []])
      [.varDecl .bool h none,
       .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)]),
       .requireCustom (.unary .logicalNot (.var h)) err []] := by
  intro d0 d rt hR
  rcases exec_hoistCallBlock (Or.inr (Or.inr rfl)) hsetup hleS hfrS hrS hhs hrh hc hGret hcoe
      hrhold hhhold hbody hR with
    ⟨d1, rt1, v, hx1, hv, hvb, hpre, hlkh, hR1, hsh1⟩ | ⟨bytes, rt1, rd, hx1, hpre, hrel⟩
  · have hfrN1 : mNeg ∉ ({ S.dropC h with fmp := none, smallArr := SG'.smallArr } : DScope).mnames := hfrN
    rcases exec_reqNotCall_step hR1 hfrN1 hv hvb hlkh hE with
      ⟨d2, hx2, hreq, hR2⟩ | ⟨bytes, rd, hx2, hreq, hrel⟩
    · refine ⟨_, stmtListEvals_append_normal (s1 := [.varDecl .bool h none,
        .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
        (s2 := [.requireCustom (.unary .logicalNot (.var h)) err []])
        hpre (stmtListEvals_singleton hreq), ?_⟩
      rw [execStmtList_append_continue _ hx1, hx2]
      exact ⟨rfl, hR2, by simpa [declsOfList, declsOf] using hsh1⟩
    · refine ⟨_, stmtListEvals_append_normal (s1 := [.varDecl .bool h none,
        .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
        (s2 := [.requireCustom (.unary .logicalNot (.var h)) err []])
        hpre (stmtListEvals_singleton hreq), ?_⟩
      rw [execStmtList_append_continue _ hx1, hx2]; exact hrel
  · refine ⟨_, stmtListEvals_append_abrupt (s1 := [.varDecl .bool h none,
      .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
      (s2 := [.requireCustom (.unary .logicalNot (.var h)) err []]) hpre nofun, ?_⟩
    rw [execStmtList_append_revertWithData _ hx1]; exact hrel

/-- **Hoisted negated bool-call assignment**: `bool h; { setup; r = g(as); h = r; } dst = !h`
against `msS ++ msG ++ [assignVar mdst (!!(mPos == 0))]`. -/
theorem stmtListOK_assignNotCall {Ssetup SG' : DScope} {md : Mode} {setup : List CStmt}
    {g h r dst mdst mPos : String} {as : List String} {G : InternalFunction} {b0 : BindingDecl}
    {srcs : List ArgSrc} {msS msG : List MStmt} {rvG : Bool}
    (hsetup : StmtListOK X ((S.dropC h).addEnv (h, .lit 0)) Ssetup true false
      (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msS setup)
    (hleS : (S.dropC h).Le Ssetup) (hfrS : ∀ c ∈ (S.dropC h).cnames, c ∉ declsOfList setup)
    (hrS : r ∉ (S.dropC h).cnames) (hhs : h ∉ declsOfList setup) (hrh : r ≠ h)
    (hc : CallOK X Ssetup g as G srcs msG) (hGret : G.returns = [b0])
    (hcoe : ∀ w, w < 2 ^ 1 → b0.ty.coerceValue? (Value.word w) = some (Value.word w))
    (hrhold : Ssetup.holdsWord r = true) (hhhold : Ssetup.holdsWord h = true)
    (hbody : StmtOK X (calleeScope G.params srcs none Ssetup.smallArr Ssetup.consts) SG' false rvG
      (.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]) msG G.body)
    (hdst : (S.dropC h).holdsWord dst = true) (hfrM : mdst ∉ ((S.dropC h).dropC dst).mnames) :
    StmtListOK X S (({ S.dropC h with fmp := none, smallArr := SG'.smallArr }).dropC dst |>.addLocal ⟨mdst, dst, 1, false⟩)
      true false md (msS ++ msG ++ [.assignVar mdst (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0))))])
      [.varDecl .bool h none, .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)]),
       .assign (.var dst) (.unary .logicalNot (.var h))] := by
  intro d0 d rt hR
  rcases exec_hoistCallBlock (Or.inr (Or.inr rfl)) hsetup hleS hfrS hrS hhs hrh hc hGret hcoe
      hrhold hhhold hbody hR with
    ⟨d1, rt1, v, hx1, hv, hvb, hpre, hlkh, hR1, hsh1⟩ | ⟨bytes, rt1, rd, hx1, hpre, hrel⟩
  · have hv256 : v < 2 ^ 256 := Nat.lt_trans hvb (by decide)
    set u := if v = 0 then 1 else 0
    have hu2 : u < 2 := by dsimp [u]; split <;> decide
    have hneg : evalExpr X.oracle X.fields d1 (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) = some u := by
      simp only [Denote.evalExpr, Denote.boolWord] at hv ⊢
      by_cases hp : lookupValue d1.bindings mPos = 0 <;> simp [hp, wordNormalize] at hv ⊢ <;> subst hv <;> simp [u]
    obtain ⟨w0, hw0⟩ := hR1.word_of_holds hdst
    obtain ⟨L', hL, hlk', hoth⟩ := localEnv_assign (v := Value.word u) hw0
    have hasn := stmtEvals_assign_local (table := X.table) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
      hw0 (exprEvals_logicalNot_var (ctx := X.ctx) hlkh hv256) hL
    have hR2 := ((hR1.assignC hL hoth).bind u hfrM).addLocal (l := ⟨mdst, dst, 1, false⟩)
      (by simp [Runtime.lookupLocal?, hlk', LocalLink.val]) (by simpa using hu2)
    refine ⟨_, stmtListEvals_append_normal (s1 := [.varDecl .bool h none,
        .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
        (s2 := [.assign (.var dst) (.unary .logicalNot (.var h))]) hpre (stmtListEvals_singleton hasn), ?_⟩
    rw [execStmtList_append_continue _ hx1, execStmtList_singleton, exec_assignVar hneg]
    exact ⟨rfl, hR2, by simpa [declsOfList, declsOf] using hsh1.trans (Shape.assign hL)⟩
  · refine ⟨_, stmtListEvals_append_abrupt (s1 := [.varDecl .bool h none,
      .block (setup ++ [callStmt [r] g as, .assign (.var h) (.var r)])])
      (s2 := [.assign (.var dst) (.unary .logicalNot (.var h))]) hpre nofun, ?_⟩
    rw [execStmtList_append_revertWithData _ hx1]; exact hrel

/-! ## 6. Hoisted short-circuit `||` (`stmtListOK_shortOr`) -/

private theorem exec_shortOr_init {d0 d1 : DenoteState} {rt1 : Runtime}
    {e1 : MExpr} {ce1 : CExpr} {h m2 : String} {v1 : Nat}
    (hR1 : SRel X S d0 d1 rt1) (he1 : evalExpr X.oracle X.fields d1 e1 = some v1) (hv1 : v1 < 2)
    (hce1 : ExprEvals X.ctx rt1 ce1 (Value.word v1) rt1)
    (hm2 : m2 ∉ S.mnames) (he1_m2 : exprOnlyEnvAndUnwrittenLocals [m2] e1 = true) :
    let rt2 := rt1.declareLocal h (Value.word v1)
    let d2 := { d1 with bindings := bindValue d1.bindings m2 v1 }
    StmtEvals X.table X.ctx rt1 (.varDecl .bool h (some ce1)) (.normal rt2) ∧
    execStmtList X.oracle X.fields d1 [.letVar m2 e1] = .continue d2 ∧
    evalExpr X.oracle X.fields d2 e1 = some v1 ∧
    ExprEvals X.ctx rt2 (.unary .logicalNot (.var h)) (Value.word (if v1 = 0 then 1 else 0)) rt2 ∧
    SRel X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) d0 d2 rt2 ∧
    Shape [h] rt1.locals rt2.locals := by
  intro rt2 d2
  have hco : Ty.bool.coerceValue? (Value.word v1) = some (Value.word v1) :=
    tyFits_coerce (bits := 1) (by decide) hv1
  have hdecl := stmtEvals_varDecl_some (table := X.table) (x := h) hce1 hco
  have hx2 : execStmtList X.oracle X.fields d1 [.letVar m2 e1] = .continue d2 := by
    rw [execStmtList_singleton, exec_letVar he1]
  have he1_d2 : evalExpr X.oracle X.fields d2 e1 = some v1 :=
    (eval_stable hR1 (hR1.bind v1 hm2) hx2 (by simpa [stmtListAssignedVars] using he1_m2)).trans he1
  have hnot : ExprEvals X.ctx rt2 (.unary .logicalNot (.var h)) (Value.word (if v1 = 0 then 1 else 0)) rt2 := by
    intro f hf
    cases f with
    | zero => simp [Expr.orderFuel] at hf
    | succ k =>
      have hk : Expr.orderFuel (.var h) < k := by simp [Expr.orderFuel] at hf ⊢; omega
      have hv256 : v1 < 2 ^ 256 := by omega
      have hlkh : rt2.lookupLocal? h = some (Value.word v1) := lookup_declareLocal _ _ _
      simp only [Expr.evalFuel, exprEvals_var_word hlkh k hk, solidcore_simps]
      by_cases h0 : v1 = 0 <;>
        simp [UnaryOp.apply, h0, norm_of_lt hv256, wordTruthy,
          SolidCore.Solidity.Source.boolWord, solidcore_simps]
  have hR2 : SRel X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) d0 d2 rt2 :=
    declBind_cont (hR1.mono (S.dropC_le h)) (not_mem_dropC_mnames hm2)
      (S.not_mem_cnames_dropC h) hv1
  exact ⟨hdecl, hx2, he1_d2, hnot, hR2, shape_declareLocal _ hR1.frames⟩

/-- **Hoisted short-circuit `||`**: `bool h = ce1; if (!h) ct` against
    `pre1 ++ [letVar m2 e1, ite e1 [] mt]`. -/
theorem stmtListOK_shortOr {S2 : DScope} {md : Mode} {pre1 mt : List MStmt}
    {e1 : MExpr} {ce1 : CExpr} {ct : CStmt} {h m2 : String} {b1 : Nat} {nr1 : Bool}
    (he : ExprOK X S pre1 e1 ce1 b1 nr1) (hb1 : b1 ≤ 1)
    (hm2 : m2 ∉ S.mnames) (he1_m2 : exprOnlyEnvAndUnwrittenLocals [m2] e1 = true)
    (hct : StmtOK X ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) S2 true false md mt ct)
    (hle : { S.dropC h with fmp := none }.Le S2)
    (hl2 : ∃ l ∈ S2.locals, l.m = m2 ∧ l.c = h ∧ l.fb32 = false ∧ l.bits ≤ 1)
    (hsa : S2.smallArr = S.smallArr)
    (hptr : ∀ a b c, md ≠ .calleePtr a b c) :
    StmtListOK X S { ((S.dropC h).addLocal ⟨m2, h, 1, false⟩) with fmp := none, smallArr := S.smallArr }
      true false md (pre1 ++ [.letVar m2 e1, .ite e1 [] mt])
      [.varDecl .bool h (some ce1), .ifElse (.unary .logicalNot (.var h)) ct .skip] := by
  intro d0 d rt hR
  rcases he d0 d rt hR with ⟨d1, hx1, hR1, v1, hv1, hvb, hce1⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · have hv2 : v1 < 2 := pow_mono_lt hvb hb1
    obtain ⟨hdecl, hx2, he1_d2, hnot, hR2, hsh1⟩ := exec_shortOr_init hR1 hv1 hv2 hce1 hm2 he1_m2
    set rt2 := rt.declareLocal h (Value.word v1)
    set d2 := { d1 with bindings := bindValue d1.bindings m2 v1 }
    have hxpre : execStmtList X.oracle X.fields d (pre1 ++ [.letVar m2 e1, .ite e1 [] mt]) =
        execStmtList X.oracle X.fields d2 [.ite e1 [] mt] := by
      rw [execStmtList_append, hx1]
      change execStmtList X.oracle X.fields d1 ([.letVar m2 e1] ++ [.ite e1 [] mt]) = _
      rw [execStmtList_append, hx2]
    rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl
    · obtain ⟨r, hr, ho⟩ := hct d0 d2 rt2 hR2
      refine ⟨r, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton
        (stmtEvals_ifElse_true hnot rfl (by decide) hr)), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite he1_d2, if_neg (by decide)]
      exact outRel_mono_srel ho (fun _ _ hR => srel_addLocal_widen hR hle hsa hl2)
        (fun s hs => by rw [hsa]; exact hs)
        (fun _ hsh => hsh1.trans (shape_weaken hsh (fun x hx => by simp [declsOf, hx]))) hptr
    · refine ⟨_, stmtListEvals_cons_normal hdecl (stmtListEvals_singleton
        (stmtEvals_ifElse_false hnot rfl (by decide) (stmtEvals_skip _ _ _))), ?_⟩
      rw [hxpre, execStmtList_singleton, exec_ite he1_d2, if_pos (by decide), execStmtList_nil]
      exact ⟨rfl, hR2.mono le_dropFmp_self,
        hsh1.trans (shape_weaken (Shape.refl (declsOf ct) rt2.locals) (fun x hx => by simp [declsOf, hx]))⟩
  · refine ⟨_, stmtListEvals_cons_abrupt (stmtEvals_varDecl_reverts hrev) nofun, ?_⟩
    rw [execStmtList_append, hx1]; exact hrel

/-! ## 7. Named `captureReturn` rules (for non-void OZ-restricted modifiers) -/

/-- Non-returning `.captureReturn ts (.block cs)` (any `ts`) simply forwards the block outcome. -/
theorem stmtOK_captureRetPass {S S' : DScope} {md : Mode} {ts : List String}
    {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' true false (.callee []) ms cs) :
    StmtOK X S (S'.filterC (declsOfList cs)) true false md ms (.captureReturn ts (.block cs)) := by
  intro d0 d rt hR
  obtain ⟨r, hr, ho⟩ := stmtOK_block h (DScope.filterC_le _ _) (DScope.filterC_fresh _ _)
    trivial d0 d rt hR
  cases hx : execStmtList X.oracle X.fields d ms <;> cases r <;>
    rw [hx] at ho <;> simp only [OutRel] at ho <;> try contradiction
  case «continue».returned => exact absurd ho.1 Bool.false_ne_true
  case «continue».normal d' rt' =>
    refine ⟨.normal rt', stmtEvals_captureReturn hr nofun, ?_⟩
    exact ⟨rfl, ho.2.1, by simpa [declsOf] using ho.2.2⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨.reverted rt' rd, stmtEvals_captureReturn hr nofun, ho⟩

private theorem stmtEvals_captureReturn_assign1 {table : FunctionTable} {ctx : Context}
    {rt r : Runtime} {t : String} {body : CStmt} {w0 v : Word} {L' : LocalEnv}
    (hb : StmtEvals table ctx rt body (.returned r [Value.word v]))
    (hlk : r.lookupLocal? t = some (Value.word w0))
    (hL : LocalEnv.assign? r.locals t (Value.word v) = some L') :
    StmtEvals table ctx rt (.captureReturn [t] body) (.normal { r with locals := L' }) := by
  obtain ⟨n, hn⟩ := hb.mono
  refine ⟨n + 1, ?_⟩
  rw [Stmt.eval]
  have ha : r.assignNamedValues? [t] [Value.word v] = some { r with locals := L' } := by
    simp only [Runtime.assignNamedValues?, Runtime.assignLocal?, hlk, Value.coerceLike?, hL]
  simp only [hn n (Nat.le_refl _), List.isEmpty_cons, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, ha, solidcore_simps]

private theorem stmtEvals_return1_expr {rt : Runtime} {ce : CExpr} {v : Word}
    (he : ExprEvals X.ctx rt ce (Value.word v) rt)
    (hVar : ∀ x, ce = .var x → ∃ w, rt.lookupLocal? x = some (Value.word w)) :
    StmtEvals X.table X.ctx rt (.returnValues [ce]) (.returned rt [Value.word v]) := by
  cases ce with
  | var x =>
    obtain ⟨w, hw⟩ := hVar x rfl
    have heq : w = v := by
      have h1 := exprEvals_var_word (ctx := X.ctx) hw
      have hk : Expr.orderFuel (.var x) < Expr.orderFuel (.var x) + 1 := Nat.lt_succ_self _
      have ha := he _ hk; have hb := h1 _ hk; rw [ha] at hb; cases hb; rfl
    subst heq; exact stmtEvals_returnValues (returnListEvals_var_word (X := X) hw)
  | _ =>
    exact stmtEvals_returnValues (exprReturnListEvals_cons (fun _ h => by cases h)
      he (exprReturnListEvals_nil _ _))

/-- 1-word `.captureReturn [t] (.block (ss ++ [.returnValues [ce]]))` against `ms1 ++ ms2`,
    assigning the returned word to `t` and linking `(mret, t, b)`. -/
theorem stmtOK_captureRet1 {S S1 : DScope} {md : Mode} {t mret : String}
    {ms1 ms2 : List MStmt} {ss : List CStmt} {ce : CExpr} {b : Nat} {nr : Bool}
    (h1 : StmtListOK X S S1 true false (.callee []) ms1 ss)
    (he : ExprOK X S1 ms2 (.localVar mret) ce b nr)
    (ht : (S1.filterC (declsOfList ss)).holdsWord t = true)
    (hVar : ∀ x, ce = .var x → S1.holdsWord x = true) :
    StmtOK X S (((S1.filterC (declsOfList ss)).dropC t).addLocal ⟨mret, t, b, false⟩)
      true false md (ms1 ++ ms2) (.captureReturn [t] (.block (ss ++ [.returnValues [ce]]))) := by
  intro d0 d rt hR
  obtain ⟨r1, hr1, ho1⟩ := h1 d0 d rt.pushScope (hR.pushScope)
  cases hx1 : execStmtList X.oracle X.fields d ms1 <;> cases r1 <;>
    rw [hx1] at ho1 <;> simp only [OutRel] at ho1 <;> try contradiction
  case «continue».returned => exact absurd ho1.1 Bool.false_ne_true
  case «continue».normal d1 rt1 =>
    obtain ⟨-, hR1, hsh1⟩ := ho1
    rcases he d0 d1 rt1 hR1 with ⟨d2, hx2, hR2, v, hvm, hvlt, hce⟩ | ⟨_, bytes, rd, hx2, hrev, hrel⟩
    · have hret := stmtEvals_return1_expr (X := X) hce (fun x hx => hR1.word_of_holds (hVar x hx))
      have hblk : StmtEvals X.table X.ctx rt (.block (ss ++ [.returnValues [ce]])) (.returned rt1.popScope [Value.word v]) :=
        stmtEvals_block (stmtListEvals_append_normal hr1 (stmtListEvals_singleton hret))
      obtain ⟨hRpop, hshPop⟩ := hR2.popBlock hsh1 (DScope.filterC_le _ _) (DScope.filterC_fresh _ _) hR.frames
      obtain ⟨w0, hw0⟩ := hRpop.word_of_holds ht
      obtain ⟨L', hL, hlk', hoth⟩ := localEnv_assign (v := Value.word v) hw0
      have hvm' : lookupValue d2.bindings mret = v := by simpa [Denote.evalExpr] using hvm
      have hRfin : SRel X (((S1.filterC (declsOfList ss)).dropC t).addLocal ⟨mret, t, b, false⟩)
          d0 d2 { rt1.popScope with locals := L' } :=
        (hRpop.assignC hL hoth).addLocal (l := ⟨mret, t, b, false⟩)
          (by simp [Runtime.lookupLocal?, hlk', hvm', LocalLink.val]) (by simpa [hvm'] using hvlt)
      refine ⟨_, stmtEvals_captureReturn_assign1 hblk hw0 hL, ?_⟩
      rw [execStmtList_append_continue _ hx1, hx2]
      exact ⟨rfl, hRfin, by simpa [declsOf] using hshPop.trans (Shape.assign hL)⟩
    · have hrevS : StmtEvals X.table X.ctx rt1 (.returnValues [ce]) (.reverted rt1 rd) :=
        stmtEvals_returnValues_reverts (fun x hx => by
          obtain ⟨w, hw⟩ := hR1.word_of_holds (hVar x hx)
          have h1 := exprEvals_var_word (ctx := X.ctx) hw (Expr.orderFuel (.var x) + 1) (Nat.lt_succ_self _)
          have h2 := (hx ▸ hrev) (Expr.orderFuel (.var x) + 1) (Nat.lt_succ_self _)
          rw [h1] at h2; cases h2) hrev
      have hblk : StmtEvals X.table X.ctx rt (.block (ss ++ [.returnValues [ce]])) (.reverted rt1.popScope rd) :=
        stmtEvals_block (stmtListEvals_append_normal hr1 (stmtListEvals_singleton hrevS))
      refine ⟨_, stmtEvals_captureReturn hblk nofun, ?_⟩
      rw [execStmtList_append_continue _ hx1, hx2]; exact hrel
  case revertWithData.reverted bytes rt1 rd =>
    have hblk : StmtEvals X.table X.ctx rt (.block (ss ++ [.returnValues [ce]])) (.reverted rt1.popScope rd) :=
      stmtEvals_block (stmtListEvals_append_abrupt hr1 nofun)
    refine ⟨_, stmtEvals_captureReturn hblk nofun, ?_⟩
    rw [execStmtList_append_revertWithData _ hx1]; exact ho1

/-- **Return-variable rename**: if `ms` agrees with `cs` in callee mode returning `(localVar mIn, rk)`
    without falling through, appending `assignVar mOut (localVar mIn)` agrees in callee mode returning `(localVar mOut, rk)`. -/
theorem stmtListOK_retRename {S' : DScope} {mIn mOut : String} {rk : Nat} {ms : List MStmt} {cs : List CStmt}
    (_hrk : rk ≤ 256) (h : StmtListOK X S S' false true (.callee [(.localVar mIn, rk)]) ms cs) :
    StmtListOK X S S' false true (.callee [(.localVar mOut, rk)])
      (ms ++ [.assignVar mOut (.localVar mIn)]) cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR
  refine ⟨r, hev, ?_⟩
  cases hxm : execStmtList X.oracle X.fields d ms <;>
    cases r <;> simp only [hxm, OutRel] at ho <;>
    try (rw [execStmtList_append, hxm]; exact ho)
  · exact False.elim (Bool.false_ne_true ho.1)
  · rename_i d' rt' vals
    rw [execStmtList_append, hxm]; dsimp only
    rw [execStmtList_singleton, exec_assignVar (eval_localVar mIn)]
    obtain ⟨_, ⟨ws, hws, hvals, hfits⟩, hst, henv, herr, himm, hlog, hcb, hsa⟩ := ho
    simp only [List.map, denoteEvalExprList_cons, denoteEvalExprList_nil, eval_localVar, Option.some.injEq] at hws
    subst hws
    exact ⟨rfl, ⟨[lookupValue d'.bindings mIn], by simp [List.map, denoteEvalExprList_cons, denoteEvalExprList_nil,
      eval_localVar], hvals, hfits⟩,
      hst, by rcases henv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
      herr, himm, hlog, hcb, hsa⟩

/-- **Constant-true `if (1) ct else cf`**: reduces directly to `ct` (when `declsOf cf = []`). -/
theorem stmtOK_constIfTrue {S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {ct cf : CStmt}
    (hcf : declsOf cf = []) (ht : StmtOK X S S' ft rv md ms ct) :
    StmtOK X S S' ft rv md ms (.ifElse (.word 1) ct cf) := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := ht d0 d rt hR
  have hc : ExprEvals X.ctx rt (.word 1) (.word 1) rt := fun f hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    have h1 : normWord 1 = 1 := by decide
    simp [Expr.evalFuel, h1, solidcore_simps]
  refine ⟨r, stmtEvals_ifElse_true (w := 1) hc rfl (by decide) hev, ?_⟩
  simpa [declsOf, hcf] using ho

end VeritySolidCore.Direct.D15b
