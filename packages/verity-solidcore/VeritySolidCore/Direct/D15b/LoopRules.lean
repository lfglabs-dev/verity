import VeritySolidCore.Direct.D15b.BranchRules

/-!
# D16b: Bounded `forEach` and early-return `forEachWhile` loop rules (`LoopRules`)

1. `stmtListOK_forEachConst`: constant-bound `for (uint256 ci = 0; ci < N; ++ci) cbody`
   against `[letVar mbound N, forEach mi (localVar mbound) mbody]`.
2. `stmtListOK_forEachWhileRet`: constant-bound early-return loop
   `for (uint256 ci = 0; ci < N; ++ci) { cPre; if (ccond) return hitVal; } return defVal;`
   against `[letVar flag 0, letVar retv 0, letVar mbound N,
             forEachWhile mi (localVar mbound) (eq (localVar flag) 0)
               (mPre ++ [ite cond [assignVar retv hitVal, assignVar flag 1] []]),
             ite (eq (localVar flag) 0) [assignVar retv defVal] [],
             assignVar mOut (localVar retv)]`.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
  (stmtListAssignedVars lookupValue_bindValue_same lookupValue_bindValue_other)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- Recognized constant loop bound expression: `word N` or `1 ? N : N`. -/
def isConstBoundExpr (N : Nat) (e : CExpr) : Prop :=
  e = .word N ∨ e = .ternary (.word 1) (.word N) (.word N)

/-- Bool checker for `isConstBoundExpr`. -/
def isConstBoundExprB (N : Nat) : CExpr → Bool
  | .word N' => N' == N
  | .ternary (.word 1) (.word N1) (.word N2) => N1 == N && N2 == N
  | _ => false

theorem isConstBoundExprB_sound {N : Nat} {e : CExpr} (h : isConstBoundExprB N e = true) :
    isConstBoundExpr N e := by
  unfold isConstBoundExprB at h
  split at h
  · left; simp only [beq_iff_eq] at h; rw [h]
  · right; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

private theorem wordNormalize_of_lt {k : Nat} (hk : k < 2 ^ 256) : wordNormalize k = k := by
  show k % Verity.Core.UINT256_MODULUS = k
  exact Nat.mod_eq_of_lt (by simpa [Verity.Core.UINT256_MODULUS] using hk)

private theorem uintCleanup256_word (chk : Bool) {k : Nat} (hk : k < 2 ^ 256) :
    uintCleanup? chk 256 (.word k) = .ok (.word k) := by
  have hm : k % SolidCore.Solidity.Shared.wordModulus = k := by
    rw [wordModulus_eq]; exact Nat.mod_eq_of_lt hk
  have hlt : ¬(115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤ k) := by omega
  have hmod : k % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = k :=
    Nat.mod_eq_of_lt (by omega)
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, uintCast?,
    SolidCore.Solidity.Shared.norm, hm, hlt, hmod, solidcore_simps]

/-- Evaluate `uintCleanup 256 (var ci) < cbound` when `ci` holds `k` and `k, N < 2^256`. -/
private theorem eval_loopCond (ctx : Context) (rt : Runtime) {ci : String} {k N : Nat}
    {cbound : CExpr} (hlk : rt.lookupLocal? ci = some (.word k))
    (hb : isConstBoundExpr N cbound) (hk : k < 2 ^ 256) (hN : N < 2 ^ 256) :
    Expr.eval ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound) =
      pure (.word (if k < N then 1 else 0), rt) := by
  have hsb := lookupStorageBase_word hlk
  have hcl := uintCleanup256_word ctx.checked hk
  have hlt : BinaryOp.apply ctx.checked .lt (.word k) (.word N) =
      .ok (.word (if k < N then 1 else 0)) := by
    have hkm : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hk
    have hNm : N % 2 ^ 256 = N := Nat.mod_eq_of_lt hN
    simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      BinaryOp.applyWord, SolidCore.Solidity.Shared.ltWord,
      SolidCore.Solidity.Shared.liftEvmBinary, EvmYul.UInt256.lt,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
      SolidCore.Solidity.Shared.norm, wordModulus_eq, hkm, hNm,
      EvmYul.UInt256.fromBool, solidcore_simps]
    have hlt_iff : EvmYul.UInt256.ofNat k < EvmYul.UInt256.ofNat N ↔ k < N := by
      show (BitVec.ofNat 256 k).toNat < (BitVec.ofNat 256 N).toNat ↔ k < N
      simp only [BitVec.toNat_ofNat]; omega
    by_cases h : k < N <;> simp [h, Bool.toUInt256, EvmYul.UInt256.toNat, hlt_iff] <;> decide
  have h1 : normWord 1 = 1 := by decide
  have hnormN : normWord N = N := Nat.mod_eq_of_lt hN
  rcases hb with rfl | rfl
  · simp [Expr.eval, Expr.evalFuel, Expr.orderFuel, hlk, hsb, Runtime.derefMemoryValue,
      hcl, hnormN, hlt, solidcore_simps]
  · simp [Expr.eval, Expr.evalFuel, Expr.orderFuel, hlk, hsb, Runtime.derefMemoryValue,
      Value.expectWord, hcl, wordTruthy, h1, hnormN, hlt, solidcore_simps]

private theorem shape_weaken_l {D1 D2 : List String} {L L' : LocalEnv}
    (h : Shape D1 L L') (hsub : ∀ x ∈ D1, x ∈ D2) : Shape D2 L L' :=
  ⟨h.1, fun i c hnc => h.2 i c (fun hi hm => hnc hi (hsub c hm))⟩

/-- `Shape [] L L'` for `LocalEnv.assign? L x v = some L'` (assign never creates a new binding). -/
private theorem shape_of_localEnv_assign {L L' : LocalEnv} {x : String} {v : Value}
    (h : LocalEnv.assign? L x v = some L') : Shape [] L L' := by
  induction L generalizing L' with
  | nil => simp [LocalEnv.assign?] at h
  | cons fr rest ih =>
    simp only [LocalEnv.assign?] at h
    cases hf : Frame.assign? fr x v with
    | some fr' =>
      rw [hf] at h; cases h
      obtain ⟨_, hother⟩ := frame_lookup_assign hf
      have hne_none : ∀ c, Frame.lookup? fr c = none → Frame.lookup? fr' c = none := fun c h0 => by
        by_cases he : c = x
        · subst he; rw [frame_assign_none_of_lookup h0] at hf; cases hf
        · rw [hother c he, h0]
      refine ⟨rfl, fun i c _ => ?_⟩
      cases i with
      | zero => exact hne_none c
      | succ i => exact id
    | none =>
      rw [hf] at h
      cases hr : LocalEnv.assign? rest x v with
      | none => rw [hr] at h; cases h
      | some rest' =>
        rw [hr] at h; cases h
        obtain ⟨hlen, hfr⟩ := ih hr
        refine ⟨by simp [hlen], fun i c _ => ?_⟩
        cases i with
        | zero => exact id
        | succ i => exact hfr i c (fun _ => by simp)

/-- Evaluate `++ci` (`incDec .add false (some (.uint 256)) (.var ci)`) when `ci` holds `k` with `k + 1 < 2^256`. -/
private theorem exec_loopInc (table : FunctionTable) (ctx : Context) (rt : Runtime)
    {ci : String} {k : Nat} (hlk : rt.lookupLocal? ci = some (.word k)) (hk : k + 1 < 2 ^ 256) :
    ∃ L', LocalEnv.assign? rt.locals ci (.word (k + 1)) = some L' ∧
      LocalEnv.lookup? L' ci = some (.word (k + 1)) ∧
      (∀ c, c ≠ ci → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c) ∧
      ∀ fuel ≥ 1, Stmt.eval fuel table ctx rt
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) =
        pure (.normal { rt with locals := L' }) := by
  obtain ⟨L', hL', hlk', hoth⟩ := localEnv_assign (v := .word (k + 1)) hlk
  refine ⟨L', hL', hlk', hoth, fun fuel hfuel => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hsb := lookupStorageBase_word hlk
  have hba : BinaryOp.apply ctx.checked .add (.word k) (.word 1) = .ok (.word (k + 1)) := by
    have hadd : SolidCore.Solidity.Shared.addWord k 1 = k + 1 := by
      simp [SolidCore.Solidity.Shared.addWord, SolidCore.Solidity.Shared.liftEvmBinary,
        SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
        SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.add,
        EvmYul.UInt256.toNat, EvmYul.UInt256.ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      exact hk
    have hca : SolidCore.Solidity.Source.checkedAdd ctx.checked k 1 = .ok (k + 1) := by
      cases ctx.checked
      · simp [SolidCore.Solidity.Source.checkedAdd, hadd]
      · have hwm : SolidCore.Solidity.Source.wordModulus = 2 ^ 256 := rfl
        simp [SolidCore.Solidity.Source.checkedAdd, SolidCore.Solidity.Shared.norm,
          wordModulus_eq, hadd, hwm]
        omega
    simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      BinaryOp.applyWord, hca, solidcore_simps]
  have hcl : ValueCleanup.apply ctx.checked (.uint 256) (.word (k + 1)) = .ok (.word (k + 1)) := by
    simpa [ValueCleanup.apply] using uintCleanup256_word ctx.checked hk
  have hread : ResolvedLValue.read ctx rt (.local ci) = .ok (.word k) := by
    simp [ResolvedLValue.read, ResolvedLValue.readRaw, Runtime.derefMemoryValue, hlk, solidcore_simps]
  have hw := write_local_word (ctx := ctx) hlk hL'
  simp [Stmt.eval, Expr.eval, Expr.evalFuel, Expr.orderFuel, Expr.resolveLValueFuel,
    ResolvedLValue.applyIncDecCleanup, Value.oneLike?, hlk, hsb, hread, hba, hcl, hw, solidcore_simps]

/-- Fuel-abstract `Stmt.evalFor` convergence predicate. -/
private def ForEvals (table : FunctionTable) (ctx : Context) (rt : Runtime)
    (cond : CExpr) (post body : CStmt) (r : Result) : Prop :=
  ∃ F, ∀ fuel ≥ F, Stmt.evalFor fuel table ctx rt cond post body = pure r

private theorem not_mem_dropC_mnames_l {S0 : DScope} {h m : String} (hm : m ∉ S0.mnames) :
    m ∉ (S0.dropC h).mnames := fun h' => by
  apply hm
  simp only [DScope.mnames, DScope.dropC, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_filterMap] at h' ⊢
  rcases h' with (⟨l, ⟨hl, _⟩, rfl⟩ | h2) | ⟨p, ⟨hp, _⟩, hs⟩
  · exact Or.inl (Or.inl ⟨l, hl, rfl⟩)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr ⟨p, hp, hs⟩

private theorem le_self_dropC_addLocal {Sinv : DScope} {ci : String} {l : LocalLink}
    (hci : ci ∉ Sinv.cnames) :
    DScope.Le Sinv ((Sinv.dropC ci).addLocal l) := by
  have h1 : ∀ a ∈ Sinv.locals, a.c ≠ ci := fun a ha he => hci (by simp [DScope.cnames]; exact Or.inl ⟨a, ha, he⟩)
  have h2 : ∀ p ∈ Sinv.ptrs, p.c ≠ ci := fun p hp he => hci (by simp [DScope.cnames]; exact Or.inr (Or.inl ⟨p, hp, he⟩))
  have h3 : ∀ e ∈ Sinv.envs, e.1 ≠ ci := fun e he heq => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inl ⟨e.2, heq ▸ he⟩)))
  have h4 : ∀ r ∈ Sinv.refs, r ≠ ci := fun r hr he => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inl (he ▸ hr)))))
  have h5 : ∀ f ∈ Sinv.fb, f.1 ≠ ci := fun f hf he => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f.2.1, f.2.2, he ▸ hf⟩))))
  refine ⟨fun a ha => List.Mem.tail _ (List.mem_filter.mpr ⟨ha, bne_iff_ne.mpr (h1 a ha)⟩),
    fun p hp => List.mem_filter.mpr ⟨hp, bne_iff_ne.mpr (h2 p hp)⟩,
    fun c hc => hc,
    fun e he => List.mem_filter.mpr ⟨he, bne_iff_ne.mpr (h3 e he)⟩,
    fun r hr => List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr (h4 r hr)⟩,
    fun f hf => List.mem_filter.mpr ⟨hf, bne_iff_ne.mpr (h5 f hf)⟩,
    by simp [DScope.dropC, DScope.addLocal], fun _ hs => hs⟩

/-- `SRel` preserved when entering a loop iteration with `mi` bound to `k < 2^256`. -/
private theorem srel_enterIter {Sinv : DScope} {mi ci : String} {k : Nat}
    {d0 d : DenoteState} {rt : Runtime}
    (hR : SRel X Sinv d0 d rt) (hmi : mi ∉ Sinv.mnames)
    (hlk : rt.lookupLocal? ci = some (.word k)) (hk : k < 2 ^ 256) :
    SRel X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) d0
      { d with bindings := bindValue d.bindings mi (wordNormalize k) } rt := by
  have hR' : SRel X (Sinv.dropC ci) d0
      { d with bindings := bindValue d.bindings mi (wordNormalize k) } rt :=
    (hR.mono (Sinv.dropC_le ci)).bind (wordNormalize k) (not_mem_dropC_mnames_l hmi)
  have hnorm := wordNormalize_of_lt hk
  exact hR'.addLocal (by
    show rt.lookupLocal? ci = some (LocalLink.val ⟨mi, ci, 256, false⟩
      (lookupValue (bindValue d.bindings mi (wordNormalize k)) mi))
    rw [lookupValue_bindValue_same, hnorm]; exact hlk)
    (by rw [lookupValue_bindValue_same, hnorm]; exact hk)

/-- Lift `StmtEvals` to all `f ≥ F`. -/
private theorem stmtEvals_ge {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s : CStmt} {r : Result} (h : StmtEvals table ctx rt s r) :
    ∃ F, ∀ f ≥ F, Stmt.eval f table ctx rt s = pure r := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun f hf => by rw [Stmt.eval_fuel_mono hf (by rw [hF]; exact noFuelStop_pure r), hF]⟩

/-- Updating `rt.locals` via `LocalEnv.assign?` on `ci ∉ Sinv.cnames` preserves `SRel X Sinv`. -/
private theorem srel_assign_other {Sinv : DScope} {d0 d : DenoteState} {rt : Runtime}
    {ci : String} {v : Value} {L' : LocalEnv}
    (hR : SRel X Sinv d0 d rt) (hci : ci ∉ Sinv.cnames)
    (hL : LocalEnv.assign? rt.locals ci v = some L')
    (hoth : ∀ c, c ≠ ci → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c) :
    SRel X Sinv d0 d { rt with locals := L' } := by
  have hsh := shape_of_localEnv_assign hL
  refine { hR with
    locals := fun l hl => by
      have hne : l.c ≠ ci := fun h => hci (by simp [DScope.cnames]; exact Or.inl ⟨l, hl, h⟩)
      simpa [Runtime.lookupLocal?, hoth l.c hne] using hR.locals l hl
    ptrs := fun p hp => by
      have hne : p.c ≠ ci := fun h => hci (by simp [DScope.cnames]; exact Or.inr (Or.inl ⟨p, hp, h⟩))
      simpa [Runtime.lookupLocal?, hoth p.c hne] using hR.ptrs p hp
    envs := fun e he => by
      have hne : e.1 ≠ ci := fun h => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inl ⟨e.2, h ▸ he⟩)))
      simpa [Runtime.lookupLocal?, hoth e.1 hne] using hR.envs e he
    refs := fun r hr => by
      have hne : r ≠ ci := fun h => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inl (h ▸ hr)))))
      simpa [Runtime.lookupLocal?, hoth r hne] using hR.refs r hr
    fb := fun x hx => by
      have hne : x.1 ≠ ci := fun h => hci (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x.2.1, x.2.2, h ▸ hx⟩))))
      simpa [Runtime.lookupLocal?, hoth x.1 hne] using hR.fb x hx
    frames := fun hnil => hR.frames (by
      have := hsh.1; simp only at hnil; rw [hnil] at this; exact List.eq_nil_of_length_eq_zero this.symm) }

private theorem shape_loopStep {ci : String} {D : List String} {L0 L1 L2 L3 : LocalEnv}
    (h1 : Shape D L0 L1) (h2 : Shape [] L1 L2) (h3 : Shape (ci :: D) L2 L3) :
    Shape (ci :: D) L0 L3 :=
  shape_weaken_l ((h1.trans h2).trans h3) (fun _ hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | (rfl | h) <;> [exact Or.inr h; exact Or.inl rfl; exact Or.inr h])

private theorem forEvals_step_abrupt {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {cond : CExpr} {post body : CStmt} {rb : Result} {Fb : Nat}
    (hc : Expr.eval ctx rt cond = pure (.word 1, rt))
    (hFb : ∀ f ≥ Fb, Stmt.eval f table ctx rt body = pure rb)
    (habr : (∃ rtv rd, rb = .reverted rtv rd) ∨ (∃ rt' vs, rb = .returned rt' vs)) :
    ForEvals table ctx rt cond post body rb :=
  ⟨Fb + 1, fun fuel hfuel => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases habr with ⟨rtv, rd, rfl⟩ | ⟨rt', vs, rfl⟩ <;>
      simp [Stmt.evalFor, hc, Value.expectWord, wordTruthy, SolidCore.Solidity.Shared.norm,
        wordModulus_eq, hFb f (by omega), solidcore_simps]⟩

private theorem forEvals_step_normal {table : FunctionTable} {ctx : Context} {rt rt1 rt2 : Runtime}
    {cond : CExpr} {post body : CStmt} {rEnd : Result} {Fb Fend : Nat}
    (hc : Expr.eval ctx rt cond = pure (.word 1, rt))
    (hFb : ∀ f ≥ Fb, Stmt.eval f table ctx rt body = pure (.normal rt1))
    (hinc : ∀ f ≥ 1, Stmt.eval f table ctx rt1 post = pure (.normal rt2))
    (hFend : ∀ f ≥ Fend, Stmt.evalFor f table ctx rt2 cond post body = pure rEnd) :
    ForEvals table ctx rt cond post body rEnd :=
  ⟨max Fb (max 1 Fend) + 1, fun fuel hfuel => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [Stmt.evalFor, hc, Value.expectWord, wordTruthy, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, hFb f (by omega), hinc f (by omega), hFend f (by omega), solidcore_simps]⟩

private theorem stmtEvals_forBlock {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ci : String} {cond : CExpr} {post body : CStmt} {rEnd : Result}
    (hf : ForEvals table ctx ((rt.pushScope.declareLocal ci (.word 0)).pushScope) cond post body rEnd) :
    StmtEvals table ctx rt
      (.block [.varDecl .uint256 ci (some (.word 0)), .forLoop .skip cond post body])
      (Result.mapRuntime Runtime.popScope (Result.mapRuntime Runtime.popScope rEnd)) := by
  obtain ⟨Fend, hFend⟩ := hf
  refine ⟨Fend + 3, ?_⟩
  have h0 : normWord 0 = 0 := by decide
  have hF := hFend (Fend + 1) (by omega)
  simp only [Stmt.eval, Stmt.evalList, Expr.eval, Expr.evalFuel, Ty.coerceValue?, h0, solidcore_simps]
  have hs : Stmt.evalFor (Fend + 1) table ctx ((rt.pushScope.declareLocal ci (.word 0)).pushScope)
      cond post body = pure rEnd := hF
  rw [hs]; cases rEnd <;> simp [Result.mapRuntime, solidcore_simps]

private theorem forEachConst_step {Sinv SbodyOut : DScope} {mi ci : String} {k rem N : Nat}
    {cbound : CExpr} {mbody : List MStmt} {cbody : CStmt} {d0 d : DenoteState} {rt : Runtime}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256) (hkN : k + (rem + 1) = N)
    (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mbody) (.localVar mi) = true)
    (hle : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut)
    (hbody : StmtOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut true false (.callee []) mbody cbody)
    (hR : SRel X Sinv d0 d rt) (hlk : rt.lookupLocal? ci = some (.word k))
    (ih : ∀ d1 rt2, SRel X Sinv d0 d1 rt2 → rt2.lookupLocal? ci = some (.word (k + 1)) →
      ∃ r, ForEvals X.table X.ctx rt2 (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
        OutRel X Sinv d0 (ci :: declsOf cbody) true false (.callee []) rt2
          (execForEachLoop mi (fun ls => execStmtList X.oracle X.fields ls mbody) d1 (k + 1) rem) r) :
    ∃ r, ForEvals X.table X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
      OutRel X Sinv d0 (ci :: declsOf cbody) true false (.callee []) rt
        (execForEachLoop mi (fun ls => execStmtList X.oracle X.fields ls mbody) d k (rem + 1)) r := by
  have hc := eval_loopCond X.ctx rt hlk hb (by omega) hN; rw [if_pos (by omega)] at hc
  let ls : DenoteState := { d with bindings := bindValue d.bindings mi (wordNormalize k) }
  have hRls := srel_enterIter hR hmi hlk (by omega)
  obtain ⟨rb, hbe, hoB⟩ := hbody d0 ls rt hRls; obtain ⟨Fb, hFb⟩ := stmtEvals_ge hbe
  cases hxo : execStmtList X.oracle X.fields ls mbody with
  | revert | stop _ | «return» _ _ => cases rb <;> simp only [hxo, OutRel] at hoB
  | revertWithData _ =>
    cases rb with
    | reverted rtv rd => simp only [hxo, OutRel] at hoB; exact ⟨.reverted rtv rd, forEvals_step_abrupt hc hFb (.inl ⟨_, _, rfl⟩), by rw [execForEachLoop]; dsimp only; rw [hxo]; exact hoB⟩
    | _ => simp only [hxo, OutRel] at hoB
  | «continue» d1 =>
    cases rb with
    | normal rt1 =>
      simp only [hxo, OutRel] at hoB; obtain ⟨_, hR1, hsh1⟩ := hoB; have hR1' := hR1.mono hle
      have hlk1 : rt1.lookupLocal? ci = some (.word k) := by
        have ⟨h1, _⟩ := hR1'.locals ⟨mi, ci, 256, false⟩ (List.Mem.head _)
        have h0 : evalExpr X.oracle X.fields ls (.localVar mi) = some k := by
          rw [eval_localVar, lookupValue_bindValue_same, wordNormalize_of_lt (by omega : k < 2 ^ 256)]
        have hev1 : lookupValue d1.bindings mi = k :=
          Option.some.inj (by simpa [eval_localVar] using (eval_stable hRls hR1' hxo hmiW).trans h0)
        simpa [LocalLink.val, hev1] using h1
      obtain ⟨L2, hL2, hlk2, hoth2, hinc⟩ := exec_loopInc X.table X.ctx rt1 hlk1 (by omega)
      obtain ⟨rEnd, ⟨Fend, hFend⟩, hoEnd⟩ := ih d1 { rt1 with locals := L2 }
        (srel_assign_other (hR1'.mono (le_self_dropC_addLocal hci)) hci hL2 hoth2) hlk2
      refine ⟨rEnd, forEvals_step_normal hc hFb hinc hFend, ?_⟩; rw [execForEachLoop]; dsimp only; rw [hxo]
      cases hxe : execForEachLoop mi (fun ls => execStmtList X.oracle X.fields ls mbody) d1 (k + 1) rem <;>
        cases rEnd <;> simp only [hxe, OutRel] at hoEnd ⊢ <;> try exact hoEnd
      exact ⟨hoEnd.1, hoEnd.2.1, shape_loopStep hsh1 (shape_of_localEnv_assign hL2) hoEnd.2.2⟩
    | returned _ _ => simp only [hxo, OutRel] at hoB; exact False.elim (Bool.false_ne_true hoB.1)
    | _ => simp only [hxo, OutRel] at hoB

/-- Induction on `rem` remaining iterations of constant-bound `forEach` vs `Stmt.evalFor`. -/
private theorem forEachConst_iter {Sinv SbodyOut : DScope} {mi ci : String} {N : Nat}
    {cbound : CExpr} {mbody : List MStmt} {cbody : CStmt}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256)
    (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mbody) (.localVar mi) = true)
    (hle : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut)
    (hbody : StmtOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut true false (.callee [])
      mbody cbody) :
    ∀ rem k (d0 d : DenoteState) (rt : Runtime), k + rem = N →
      SRel X Sinv d0 d rt → rt.lookupLocal? ci = some (.word k) →
      ∃ r, ForEvals X.table X.ctx rt
          (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
        OutRel X Sinv d0 (ci :: declsOf cbody) true false (.callee []) rt
          (execForEachLoop mi (fun ls => execStmtList X.oracle X.fields ls mbody) d k rem) r := by
  intro rem; induction rem with
  | zero =>
    intro k d0 d rt hkN hR hlk
    refine ⟨.normal rt, ⟨1, fun fuel hfuel => ?_⟩, ⟨rfl, hR, Shape.refl _ _⟩⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc := eval_loopCond X.ctx rt hlk hb (by omega) hN
    rw [if_neg (by omega)] at hc
    simp [Stmt.evalFor, hc, Value.expectWord, wordTruthy, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, solidcore_simps]
  | succ rem ih =>
    intro k d0 d rt hkN hR hlk
    exact forEachConst_step hb hN hkN hmi hci hmiW hle hbody hR hlk
      (fun d1 rt2 hR2 hlk2 => ih (k + 1) d0 d1 rt2 (by omega) hR2 hlk2)

private theorem forEachConst_popOut {Sinv : DScope} {md : Mode} {ci : String} {cbody : CStmt}
    {d0 : DenoteState} {rt : Runtime} {o : StmtOutcome} {rEnd : Result}
    (hci : ci ∉ Sinv.cnames) (hnoDecl : ∀ c ∈ Sinv.cnames, c ∉ declsOf cbody)
    (hfr : rt.locals ≠ [])
    (hoEnd : OutRel X Sinv d0 (ci :: declsOf cbody) true false (.callee [])
      ((rt.pushScope.declareLocal ci (.word 0)).pushScope) o rEnd) :
    OutRel X Sinv d0 [] true false md rt o
      (Result.mapRuntime Runtime.popScope (Result.mapRuntime Runtime.popScope rEnd)) := by
  cases o <;> cases rEnd <;> simp only [OutRel, Result.mapRuntime] at hoEnd ⊢ <;> try exact hoEnd
  · obtain ⟨_, hREnd, hshEnd⟩ := hoEnd
    have hno1 : ∀ c ∈ Sinv.cnames, c ∉ ci :: declsOf cbody := fun c hc hmem => by
      rcases List.mem_cons.mp hmem with rfl | h2; exact hci hc; exact hnoDecl c hc h2
    have ⟨hR1, hsh1⟩ := hREnd.popBlock hshEnd (DScope.Le.refl Sinv) hno1
      (by simp [Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare])
    have hshDecl : Shape [ci] rt.pushScope.locals _ :=
      (shape_declareLocal (.word 0) (by simp [Runtime.pushScope])).trans hsh1
    have ⟨hR2, hsh2⟩ := hR1.popBlock hshDecl (DScope.Le.refl Sinv)
      (fun c hc hm => by simp at hm; exact hci (hm ▸ hc)) hfr
    exact ⟨trivial, hR2, hsh2⟩
  · exact False.elim (Bool.false_ne_true hoEnd.1)

/-- Widen bit-widths of specified non-`fb32` locals (capped at 256) and drop `fmp`/`consts`. -/
def widenScope (ws : List (String × Nat)) (S : DScope) : DScope :=
  { S with
    locals := S.locals.map fun l =>
      match ws.find? (fun p => p.1 == l.m) with
      | some (_, w) => if !l.fb32 && decide (w ≤ 256) then { l with bits := max l.bits w } else l
      | none => l
    fmp := none
    consts := [] }

theorem srel_widenScope {ws : List (String × Nat)} {d0 d : DenoteState} {rt : Runtime}
    (hR : SRel X S d0 d rt) : SRel X (widenScope ws S) d0 d rt := by
  refine { hR with locals := fun l hl => ?_, consts := (fun _ h => by cases h), fmp := (fun _ h => by cases h) }
  simp only [widenScope, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  have ⟨hv, hb⟩ := hR.locals l0 hl0
  cases h : ws.find? (fun p => p.1 == l0.m) with
  | none => exact ⟨hv, hb⟩
  | some p =>
    dsimp only
    split
    · exact ⟨hv, lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))⟩
    · exact ⟨hv, hb⟩

/-- **Constant-bound `forEach` rule**: `[letVar mbound N, forEach mi (localVar mbound) mbody]`
    against `[block [varDecl uint256 ci (some (word 0)), forLoop skip (ci < cbound) (++ci) cbody]]`. -/
theorem stmtListOK_forEachConst {Sinv SbodyOut : DScope} {md : Mode}
    {mbound mi ci : String} {N : Nat} {cbound : CExpr} {mbody : List MStmt} {cbody : CStmt}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256)
    (hSinv : ∀ d0 d rt, SRel X S d0 d rt → SRel X Sinv d0 d rt)
    (hmbound : mbound ∉ Sinv.mnames) (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hnoDecl : ∀ c ∈ Sinv.cnames, c ∉ declsOf cbody)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mbody) (.localVar mi) = true)
    (hle : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut)
    (hbody : StmtOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) SbodyOut true false (.callee [])
      mbody cbody) :
    StmtListOK X S Sinv true false md [.letVar mbound (.literal N), .forEach mi (.localVar mbound) mbody]
      [.block [.varDecl .uint256 ci (some (.word 0)),
        .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody]] := by
  intro d0 d rt hR
  let d1 : DenoteState := { d with bindings := bindValue d.bindings mbound N }
  let d1i : DenoteState := { d1 with bindings := bindValue d1.bindings mi (wordNormalize 0) }
  have hRinv : SRel X Sinv d0 d1i rt := ((hSinv d0 d rt hR).bind N hmbound).bind (wordNormalize 0) hmi
  let rtFor := (rt.pushScope.declareLocal ci (.word 0)).pushScope
  have hRfor : SRel X Sinv d0 d1i rtFor := ((hRinv.pushScope).declare (.word 0) hci).pushScope
  have hlk0 : rtFor.lookupLocal? ci = some (.word 0) := by
    show LocalEnv.lookup? ([] :: (rt.pushScope.declareLocal ci (.word 0)).locals) ci = some (.word 0)
    simp only [LocalEnv.lookup?, Frame.lookup?]; exact lookup_declareLocal rt.pushScope ci (.word 0)
  obtain ⟨rEnd, hfEnd, hoEnd⟩ :=
    forEachConst_iter hb hN hmi hci hmiW hle hbody N 0 d0 d1i rtFor (by omega) hRfor hlk0
  have hforEq : execStmtList X.oracle X.fields d
      [.letVar mbound (.literal N), .forEach mi (.localVar mbound) mbody] =
      execForEachLoop mi (fun ls => execStmtList X.oracle X.fields ls mbody) d1i 0 N := by
    rw [execStmtList_cons, exec_letVar (eval_literal N), wordNormalize_of_lt hN]
    show execStmtList X.oracle X.fields d1 [.forEach mi (.localVar mbound) mbody] = _
    rw [execStmtList_singleton]; unfold execStmt
    rw [show evalExpr X.oracle X.fields d1 (.localVar mbound) = some N by rw [eval_localVar, lookupValue_bindValue_same]]
  refine ⟨_, stmtListEvals_singleton (stmtEvals_forBlock hfEnd), ?_⟩
  rw [hforEq]; exact forEachConst_popOut hci hnoDecl hR.frames hoEnd

/-! ## 2. Constant-bound early-return `forEachWhile` (`stmtListOK_forEachWhileRet`) -/

/-- When `flag = 1`, `execForEachWhileLoop` with guard `eq (localVar flag) 0` stops immediately. -/
private theorem execForEachWhileLoop_stopped {mi flag : String}
    {runBody : DenoteState → StmtOutcome} {d : DenoteState}
    (hflag : lookupValue d.bindings flag = 1) :
    ∀ rem k, execForEachWhileLoop mi
      (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
      runBody d k rem = .continue d := by
  have hg : Denote.evalExpr X.oracle X.fields d (.eq (.localVar flag) (.literal 0)) = some 0 := by
    have h1 : Denote.evalExpr X.oracle X.fields d (.localVar flag) = some 1 := by rw [eval_localVar, hflag]
    have h0 : Denote.evalExpr X.oracle X.fields d (.literal 0) = some 0 := eval_literal 0
    unfold Denote.evalExpr; rw [h1, h0]; rfl
  intro rem k; cases rem <;> simp [execForEachWhileLoop, hg]

private theorem stmtListEvals_append_abrupt_l {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s1 s2 : List CStmt} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 r) (hnot : ∀ rt', r ≠ .normal rt') :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨F, hF⟩ := h1
  refine ⟨F, ?_⟩
  induction s1 generalizing rt with
  | nil =>
    simp only [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure,
      EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq] at hF
    exact absurd hF.symm (hnot rt)
  | cons s ss ih =>
    simp only [List.cons_append, Stmt.evalList] at hF ⊢
    cases hs : Stmt.eval F table ctx rt s with
    | request _ => rw [hs] at hF; cases hF
    | done res =>
      rw [hs] at hF; cases res with
      | error _ => cases hF
      | ok r0 =>
        cases r0 with
        | normal rtMid => exact ih (by simpa [solidcore_simps] using hF)
        | _ => simpa [solidcore_simps] using hF

private theorem stmtListEvals_append_normal_l {table : FunctionTable} {ctx : Context}
    {rt rt1 : Runtime} {s1 s2 : List CStmt} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 (.normal rt1)) (h2 : StmtListEvals table ctx rt1 s2 r) :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨F1, hF1⟩ := h1; obtain ⟨F2, hF2⟩ := h2
  have h1' : Stmt.evalList (max F1 F2) table ctx rt s1 = pure (.normal rt1) := by
    rw [Stmt.evalList_fuel_mono (Nat.le_max_left F1 F2) (by rw [hF1]; exact noFuelStop_pure _), hF1]
  have h2' : Stmt.evalList (max F1 F2) table ctx rt1 s2 = pure r := by
    rw [Stmt.evalList_fuel_mono (Nat.le_max_right F1 F2) (by rw [hF2]; exact noFuelStop_pure _), hF2]
  refine ⟨max F1 F2, ?_⟩
  generalize max F1 F2 = F at h1' h2' ⊢
  clear hF1 hF2 F1 F2
  induction s1 generalizing rt with
  | nil =>
    simp only [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure,
      EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at h1'
    subst h1'; exact h2'
  | cons s ss ih =>
    simp only [List.cons_append, Stmt.evalList] at h1' ⊢
    cases hs : Stmt.eval F table ctx rt s with
    | request _ => rw [hs] at h1'; cases h1'
    | done res =>
      rw [hs] at h1'; cases res with
      | error _ => cases h1'
      | ok r0 =>
        cases r0 with
        | normal rtMid => exact ih (by simpa [solidcore_simps] using h1')
        | _ => simp only [solidcore_simps] at h1'; cases h1'

private theorem stmtEvals_retWord (table : FunctionTable) (ctx : Context) (rt : Runtime)
    {w : Nat} (hw : w < 2 ^ 256) :
    StmtEvals table ctx rt (.returnValues [.word w]) (.returned rt [.word w]) :=
  ⟨1, by
    have hnorm : normWord w = w := Nat.mod_eq_of_lt hw
    simp [Stmt.eval, Expr.evalReturnList, Expr.evalReturnListFuel, Expr.listEvalFuel,
      Expr.evalReturnValue, Expr.eval, Expr.evalFuel, Expr.orderFuel, hnorm, solidcore_simps]⟩

/-- Outcome of `forEachWhileRet_iter`: either revert, early return `hitVal`, or fall-through with `flag = 0`. -/
private def WhileRetOut (X : DCtx) (Sinv : DScope) (d0 : DenoteState) (flag retv ci : String)
    (hitVal : Nat) (D : List String) (rt0 : Runtime) (o : StmtOutcome) (r : Result) : Prop :=
  match o, r with
  | .revertWithData data, .reverted _ rd => RevertAgrees X.P data rd
  | .continue d', .returned rt' [.word w] =>
      w = hitVal ∧ lookupValue d'.bindings flag = 1 ∧ lookupValue d'.bindings retv = hitVal ∧
      SRel X Sinv d0 d' rt'
  | .continue d', .normal rt' =>
      lookupValue d'.bindings flag = 0 ∧ SRel X Sinv d0 d' rt' ∧ Shape (ci :: D) rt0.locals rt'.locals
  | _, _ => False

/-- Outcome relation for a single iteration of `forEachWhileRet`. -/
private def WhileRetStepOut (X : DCtx) (Sinv : DScope) (d0 ls : DenoteState) (mi ci flag retv : String)
    (hitVal : Nat) (rt : Runtime) (o : StmtOutcome) (rb : Result) : Prop :=
  match o, rb with
  | .revertWithData data, .reverted _ rd => RevertAgrees X.P data rd
  | .continue d', .returned rt' [.word w] =>
      w = hitVal ∧ lookupValue d'.bindings flag = 1 ∧ lookupValue d'.bindings retv = hitVal ∧
      SRel X Sinv d0 d' rt'
  | .continue d', .normal rt' =>
      lookupValue d'.bindings flag = 0 ∧ lookupValue d'.bindings mi = lookupValue ls.bindings mi ∧
      SRel X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) d0 d' rt' ∧ Shape [] rt.locals rt'.locals
  | _, _ => False

private theorem whileRet_condBranch {Sinv Spre : DScope} {mi ci flag retv : String}
    {bc hitVal : Nat} {nrc : Bool} {mPre mCondPre : List MStmt} {cPre : List CStmt}
    {cond : MExpr} {ccond : CExpr} {d0 ls d1 : DenoteState} {rt rt1 : Runtime}
    (hci : ci ∉ Sinv.cnames) (hflagM : flag ∉ Sinv.mnames) (hretvM : retv ∉ Sinv.mnames) (hfrNe : flag ≠ retv)
    (hflag1 : lookupValue d1.bindings flag = 0) (hmi1 : lookupValue d1.bindings mi = lookupValue ls.bindings mi)
    (hflagWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) = true)
    (hmiWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) = true)
    (hR1 : SRel X Spre d0 d1 rt1) (hsh1 : Shape (declsOfList cPre) rt.pushScope.locals rt1.locals)
    (hnoDecl : ∀ c ∈ ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩).cnames, c ∉ declsOfList cPre)
    (hlePre : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre) (hfr : rt.locals ≠ [])
    (h1e : StmtListEvals X.table X.ctx rt.pushScope cPre (.normal rt1))
    (hxp : execStmtList X.oracle X.fields ls mPre = .continue d1)
    (hcond : ExprOK X Spre mCondPre cond ccond bc nrc) (hbc : bc ≤ 256) (hhit : hitVal < 2 ^ 256) :
    ∃ rb, StmtEvals X.table X.ctx rt (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip])) rb ∧
      WhileRetStepOut X Sinv d0 ls mi ci flag retv hitVal rt
        (execStmtList X.oracle X.fields ls ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []])) rb := by
  rcases hcond d0 d1 rt1 hR1 with ⟨d1', hx1', hR1', vc, hvc, hvcb, hcc⟩ | ⟨_, data, rd, hx1', hrev, hagr⟩
  · have hflag1' : lookupValue d1'.bindings flag = 0 := by
      simpa [eval_localVar, hflag1] using eval_stable hR1 hR1' hx1' hflagWC
    have hmi1' : lookupValue d1'.bindings mi = lookupValue ls.bindings mi := by
      simpa [eval_localVar, hmi1] using eval_stable hR1 hR1' hx1' hmiWC
    have ⟨hRpop, hshpop⟩ := hR1'.popBlock hsh1 hlePre hnoDecl hfr
    by_cases h0 : vc = 0
    · subst h0
      have hif := stmtEvals_ifElse_false (t := .returnValues [.word hitVal]) hcc rfl (by decide)
        (stmtEvals_skip (table := X.table) X.ctx rt1)
      refine ⟨_, stmtEvals_block (stmtListEvals_append_normal_l h1e (stmtListEvals_singleton hif)), ?_⟩
      simp only [execStmtList_append, hxp, hx1', execStmtList_singleton, exec_ite hvc, execStmtList_nil,
        Result.mapRuntime, WhileRetStepOut]; exact ⟨hflag1', hmi1', hRpop, hshpop⟩
    · have hret := stmtEvals_retWord X.table X.ctx rt1 hhit
      have hif := stmtEvals_ifElse_true (e := .skip) hcc rfl (by simp [wordTruthy, SolidCore.Solidity.Shared.norm,
        wordModulus_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le hvcb (Nat.pow_le_pow_right (by decide) hbc)), h0]) hret
      refine ⟨_, stmtEvals_block (stmtListEvals_append_normal_l h1e (stmtListEvals_singleton hif)), ?_⟩
      simp only [execStmtList_append, hxp, hx1', exec_ite hvc, if_pos (bne_iff_ne.mpr h0), execStmtList_cons,
        exec_assignVar (eval_literal hitVal), exec_assignVar (eval_literal 1), execStmtList_nil,
        wordNormalize_of_lt hhit, wordNormalize_of_lt (by decide : 1 < 2 ^ 256), Result.mapRuntime, WhileRetStepOut]
      refine ⟨trivial, lookupValue_bindValue_same _ _ _,
        by rw [lookupValue_bindValue_other _ _ hfrNe.symm, lookupValue_bindValue_same], ?_⟩
      exact ((hRpop.mono (le_self_dropC_addLocal hci)).bind hitVal hretvM).bind 1 hflagM
  · have hif : StmtEvals X.table X.ctx rt1 (.ifElse ccond (.returnValues [.word hitVal]) .skip) (.reverted rt1 rd) :=
      ⟨1, by have hre : Expr.eval X.ctx rt1 ccond = .done (.error (.revert rd)) := by
               unfold Expr.eval; exact hrev _ (Nat.lt_succ_self _)
             simp [Stmt.eval, hre, solidcore_simps]⟩
    refine ⟨_, stmtEvals_block (stmtListEvals_append_normal_l h1e (stmtListEvals_singleton hif)), ?_⟩
    simp only [execStmtList_append, hxp, hx1', Result.mapRuntime, WhileRetStepOut]; exact hagr

/-- Single iteration body of `forEachWhileRet`: `cPre ++ [ifElse ccond (return hitVal) skip]`. -/
private theorem whileRet_bodyStep {Sinv Spre : DScope} {mi ci flag retv : String}
    {bc hitVal : Nat} {nrc : Bool} {mPre mCondPre : List MStmt} {cPre : List CStmt}
    {cond : MExpr} {ccond : CExpr} {d0 ls : DenoteState} {rt : Runtime}
    (hRls : SRel X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) d0 ls rt)
    (hci : ci ∉ Sinv.cnames) (hflag0 : lookupValue ls.bindings flag = 0)
    (hflagM : flag ∉ Sinv.mnames) (hretvM : retv ∉ Sinv.mnames) (hfrNe : flag ≠ retv)
    (hflagW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar flag) = true)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar mi) = true)
    (hflagWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) = true)
    (hmiWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) = true)
    (hnoDecl : ∀ c ∈ ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩).cnames, c ∉ declsOfList cPre)
    (hlePre : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre)
    (hpre : StmtListOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre true false (.callee []) mPre cPre)
    (hcond : ExprOK X Spre mCondPre cond ccond bc nrc) (hbc : bc ≤ 256) (hhit : hitVal < 2 ^ 256) :
    ∃ rb, StmtEvals X.table X.ctx rt (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip])) rb ∧
      WhileRetStepOut X Sinv d0 ls mi ci flag retv hitVal rt
        (execStmtList X.oracle X.fields ls ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []])) rb := by
  have hRpush := hRls.pushScope
  obtain ⟨r1, h1e, ho1⟩ := hpre d0 ls rt.pushScope hRpush
  cases hxp : execStmtList X.oracle X.fields ls mPre with
  | revert | stop _ | «return» _ _ => cases r1 <;> simp only [hxp, OutRel] at ho1
  | revertWithData data =>
    cases r1 with
    | reverted rt1 rd =>
      simp only [hxp, OutRel] at ho1
      exact ⟨_, stmtEvals_block (stmtListEvals_append_abrupt_l h1e nofun),
        by simp only [execStmtList_append, hxp]; exact ho1⟩
    | _ => simp only [hxp, OutRel] at ho1
  | «continue» d1 =>
    cases r1 with
    | normal rt1 =>
      simp only [hxp, OutRel] at ho1; obtain ⟨_, hR1, hsh1⟩ := ho1
      have hflag1 : lookupValue d1.bindings flag = 0 := by
        simpa [eval_localVar, hflag0] using eval_stable hRpush (hR1.mono hlePre) hxp hflagW
      have hmi1 : lookupValue d1.bindings mi = lookupValue ls.bindings mi := by
        simpa [eval_localVar] using eval_stable hRpush (hR1.mono hlePre) hxp hmiW
      exact whileRet_condBranch hci hflagM hretvM hfrNe hflag1 hmi1 hflagWC hmiWC hR1 hsh1 hnoDecl hlePre
        hRls.frames h1e hxp hcond hbc hhit
    | returned _ _ => simp only [hxp, OutRel] at ho1; exact False.elim (Bool.false_ne_true ho1.1)
    | _ => simp only [hxp, OutRel] at ho1

private theorem forEachWhileRet_normal {Sinv : DScope} {mi ci flag retv : String}
    {N hitVal k rem Fb : Nat} {cbound : CExpr} {mbody : List MStmt} {cbody : CStmt}
    {d0 d d1 : DenoteState} {rt rt1 : Runtime}
    (hkN : k + (rem + 1) = N) (hN : N < 2 ^ 256) (hci : ci ∉ Sinv.cnames)
    (hc : Expr.eval X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound) = pure (.word 1, rt))
    (hguard : Denote.evalExpr X.oracle X.fields d (.eq (.localVar flag) (.literal 0)) = some 1)
    (hxo : execStmtList X.oracle X.fields { d with bindings := bindValue d.bindings mi (wordNormalize k) } mbody = .continue d1)
    (hFb : ∀ f ≥ Fb, Stmt.eval f X.table X.ctx rt cbody = pure (.normal rt1))
    (hfl1 : lookupValue d1.bindings flag = 0)
    (hmi1 : lookupValue d1.bindings mi = lookupValue (bindValue d.bindings mi (wordNormalize k)) mi)
    (hR1 : SRel X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) d0 d1 rt1)
    (hsh1 : Shape [] rt.locals rt1.locals)
    (ih : ∀ d1 rt2, lookupValue d1.bindings flag = 0 → SRel X Sinv d0 d1 rt2 →
      rt2.lookupLocal? ci = some (.word (k + 1)) →
      ∃ r, ForEvals X.table X.ctx rt2
          (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
        WhileRetOut X Sinv d0 flag retv ci hitVal [] rt2
          (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
            (fun ls => execStmtList X.oracle X.fields ls mbody) d1 (k + 1) rem) r) :
    ∃ r, ForEvals X.table X.ctx rt
        (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
      WhileRetOut X Sinv d0 flag retv ci hitVal [] rt
        (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
          (fun ls => execStmtList X.oracle X.fields ls mbody) d k (rem + 1)) r := by
  have hlk1 : rt1.lookupLocal? ci = some (.word k) := by
    have ⟨h1, _⟩ := hR1.locals ⟨mi, ci, 256, false⟩ (List.Mem.head _)
    simpa [LocalLink.val, hmi1, lookupValue_bindValue_same, wordNormalize_of_lt (by omega : k < 2 ^ 256)] using h1
  obtain ⟨L2, hL2, hlk2, hoth2, hinc⟩ := exec_loopInc X.table X.ctx rt1 hlk1 (by omega)
  obtain ⟨rEnd, ⟨Fend, hFend⟩, hoEnd⟩ := ih d1 { rt1 with locals := L2 } hfl1
    (srel_assign_other (hR1.mono (le_self_dropC_addLocal hci)) hci hL2 hoth2) hlk2
  refine ⟨rEnd, forEvals_step_normal hc hFb hinc hFend, ?_⟩
  rw [execForEachWhileLoop, hguard]; simp only [if_neg (by decide : ¬(1 : Nat) = 0), hxo]
  cases hxe : execForEachWhileLoop mi _ _ d1 (k + 1) rem with
  | «continue» d' =>
    rw [hxe] at hoEnd
    cases rEnd with
    | normal rtEnd =>
      simp only [WhileRetOut] at hoEnd ⊢
      exact ⟨hoEnd.1, hoEnd.2.1, shape_loopStep hsh1 (shape_of_localEnv_assign hL2) hoEnd.2.2⟩
    | returned rt2 vals =>
      cases vals with
      | nil => exact hoEnd
      | cons v vs => cases v <;> cases vs <;> exact hoEnd
    | _ => exact hoEnd
  | _ => cases rEnd <;> simp only [hxe, WhileRetOut] at hoEnd ⊢ <;> exact hoEnd

private theorem forEachWhileRet_dispatch {Sinv : DScope} {mi ci flag retv : String}
    {N hitVal k rem : Nat} {cbound : CExpr} {mbody : List MStmt} {cbody : CStmt}
    {d0 d : DenoteState} {rt : Runtime} {rb : Result}
    (hkN : k + (rem + 1) = N) (hN : N < 2 ^ 256) (hci : ci ∉ Sinv.cnames)
    (hc : Expr.eval X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound) = pure (.word 1, rt))
    (hguard : Denote.evalExpr X.oracle X.fields d (.eq (.localVar flag) (.literal 0)) = some 1)
    (hbe : StmtEvals X.table X.ctx rt cbody rb)
    (hoB : WhileRetStepOut X Sinv d0 { d with bindings := bindValue d.bindings mi (wordNormalize k) } mi ci flag retv hitVal rt
      (execStmtList X.oracle X.fields { d with bindings := bindValue d.bindings mi (wordNormalize k) } mbody) rb)
    (ih : ∀ d1 rt2, lookupValue d1.bindings flag = 0 → SRel X Sinv d0 d1 rt2 → rt2.lookupLocal? ci = some (.word (k + 1)) →
      ∃ r, ForEvals X.table X.ctx rt2 (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
        WhileRetOut X Sinv d0 flag retv ci hitVal [] rt2
          (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
            (fun ls => execStmtList X.oracle X.fields ls mbody) d1 (k + 1) rem) r) :
    ∃ r, ForEvals X.table X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci))) cbody r ∧
      WhileRetOut X Sinv d0 flag retv ci hitVal [] rt
        (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
          (fun ls => execStmtList X.oracle X.fields ls mbody) d k (rem + 1)) r := by
  obtain ⟨Fb, hFb⟩ := stmtEvals_ge hbe
  cases hxo : execStmtList X.oracle X.fields { d with bindings := bindValue d.bindings mi (wordNormalize k) } mbody with
  | revert | stop _ | «return» _ _ => rw [hxo] at hoB; cases rb <;> exact False.elim hoB
  | revertWithData data =>
    rw [hxo] at hoB
    cases rb with
    | reverted rtv rd => exact ⟨.reverted rtv rd, forEvals_step_abrupt hc hFb (.inl ⟨_, _, rfl⟩),
        by rw [execForEachWhileLoop, hguard]; simp only [if_neg (by decide : ¬(1 : Nat) = 0), hxo]; exact hoB⟩
    | _ => exact False.elim hoB
  | «continue» d1 =>
    rw [hxo] at hoB
    cases rb with
    | returned rt1 vals =>
      cases vals with
      | nil => exact False.elim hoB
      | cons v vs =>
        cases v with
        | word w =>
          cases vs with
          | nil =>
            obtain ⟨rfl, hfl1, hrv1, hR1⟩ := hoB
            refine ⟨.returned rt1 [.word w], forEvals_step_abrupt hc hFb (.inr ⟨_, _, rfl⟩), ?_⟩
            rw [execForEachWhileLoop, hguard]; simp only [if_neg (by decide : ¬(1 : Nat) = 0), hxo]
            rw [execForEachWhileLoop_stopped hfl1 rem (k + 1)]; exact ⟨rfl, hfl1, hrv1, hR1⟩
          | cons _ _ => exact False.elim hoB
        | _ => exact False.elim hoB
    | normal rt1 => obtain ⟨hfl1, hmi1, hR1, hsh1⟩ := hoB; exact forEachWhileRet_normal hkN hN hci hc hguard hxo hFb hfl1 hmi1 hR1 hsh1 ih
    | _ => exact False.elim hoB

private theorem forEachWhileRet_step {Sinv Spre : DScope} {mi ci flag retv : String}
    {N bc hitVal k rem : Nat} {nrc : Bool} {cbound : CExpr} {mPre mCondPre : List MStmt} {cPre : List CStmt}
    {cond : MExpr} {ccond : CExpr} {d0 d : DenoteState} {rt : Runtime}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256) (hkN : k + (rem + 1) = N)
    (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hflagM : flag ∉ Sinv.mnames) (hretvM : retv ∉ Sinv.mnames) (hfrNe : flag ≠ retv) (hfmi : flag ≠ mi)
    (hflagW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar flag) = true)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar mi) = true)
    (hflagWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) = true)
    (hmiWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) = true)
    (hnoDecl : ∀ c ∈ ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩).cnames, c ∉ declsOfList cPre)
    (hlePre : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre)
    (hpre : StmtListOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre true false (.callee []) mPre cPre)
    (hcond : ExprOK X Spre mCondPre cond ccond bc nrc) (hbc : bc ≤ 256) (hhit : hitVal < 2 ^ 256)
    (hfl : lookupValue d.bindings flag = 0) (hR : SRel X Sinv d0 d rt) (hlk : rt.lookupLocal? ci = some (.word k))
    (ih : ∀ d1 rt2, lookupValue d1.bindings flag = 0 → SRel X Sinv d0 d1 rt2 → rt2.lookupLocal? ci = some (.word (k + 1)) →
      ∃ r, ForEvals X.table X.ctx rt2 (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci)))
          (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip])) r ∧
        WhileRetOut X Sinv d0 flag retv ci hitVal [] rt2
          (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
            (fun ls => execStmtList X.oracle X.fields ls
              ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []])) d1 (k + 1) rem) r) :
    ∃ r, ForEvals X.table X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci)))
        (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip])) r ∧
      WhileRetOut X Sinv d0 flag retv ci hitVal [] rt
        (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
          (fun ls => execStmtList X.oracle X.fields ls
            ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []])) d k (rem + 1)) r := by
  have hc := eval_loopCond X.ctx rt hlk hb (by omega) hN; rw [if_pos (by omega)] at hc
  have hguard : Denote.evalExpr X.oracle X.fields d (.eq (.localVar flag) (.literal 0)) = some 1 := by
    unfold Denote.evalExpr; rw [eval_localVar, hfl, eval_literal 0]; rfl
  have hfls : lookupValue (bindValue d.bindings mi (wordNormalize k)) flag = 0 := by
    rw [lookupValue_bindValue_other _ _ hfmi, hfl]
  obtain ⟨rb, hbe, hoB⟩ := whileRet_bodyStep (srel_enterIter hR hmi hlk (by omega)) hci hfls
    hflagM hretvM hfrNe hflagW hmiW hflagWC hmiWC hnoDecl hlePre hpre hcond hbc hhit
  exact forEachWhileRet_dispatch hkN hN hci hc hguard hbe hoB ih

/-- Induction on `rem` remaining iterations of constant-bound early-return `forEachWhile`. -/
private theorem forEachWhileRet_iter {Sinv Spre : DScope} {mi ci flag retv : String}
    {N bc hitVal : Nat} {nrc : Bool} {cbound : CExpr} {mPre mCondPre : List MStmt} {cPre : List CStmt}
    {cond : MExpr} {ccond : CExpr}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256)
    (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hflagM : flag ∉ Sinv.mnames) (hretvM : retv ∉ Sinv.mnames) (hfrNe : flag ≠ retv) (hfmi : flag ≠ mi)
    (hflagW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar flag) = true)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar mi) = true)
    (hflagWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) = true)
    (hmiWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) = true)
    (hnoDecl : ∀ c ∈ ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩).cnames, c ∉ declsOfList cPre)
    (hlePre : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre)
    (hpre : StmtListOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre true false (.callee []) mPre cPre)
    (hcond : ExprOK X Spre mCondPre cond ccond bc nrc) (hbc : bc ≤ 256) (hhit : hitVal < 2 ^ 256) :
    ∀ rem k (d0 d : DenoteState) (rt : Runtime), k + rem = N →
      lookupValue d.bindings flag = 0 → SRel X Sinv d0 d rt → rt.lookupLocal? ci = some (.word k) →
      ∃ r, ForEvals X.table X.ctx rt (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci)))
          (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip])) r ∧
        WhileRetOut X Sinv d0 flag retv ci hitVal [] rt
          (execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
            (fun ls => execStmtList X.oracle X.fields ls
              ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []])) d k rem) r := by
  intro rem; induction rem with
  | zero =>
    intro k d0 d rt hkN hfl hR hlk
    refine ⟨.normal rt, ⟨1, fun fuel hfuel => ?_⟩, ⟨hfl, hR, Shape.refl _ _⟩⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hc := eval_loopCond X.ctx rt hlk hb (by omega) hN; rw [if_neg (by omega)] at hc
    simp [Stmt.evalFor, hc, Value.expectWord, wordTruthy, SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps]
  | succ rem ih =>
    intro k d0 d rt hkN hfl hR hlk
    exact forEachWhileRet_step hb hN hkN hmi hci hflagM hretvM hfrNe hfmi hflagW hmiW hflagWC hmiWC
      hnoDecl hlePre hpre hcond hbc hhit hfl hR hlk (fun d1 rt2 hfl1 hR2 hlk2 => ih (k + 1) d0 d1 rt2 (by omega) hfl1 hR2 hlk2)

private def bindOutcome (o : StmtOutcome) (f : DenoteState → StmtOutcome) : StmtOutcome :=
  match o with
  | .continue d' => f d'
  | other => other

/-- Finish `stmtListOK_forEachWhileRet` after `forEachWhile` yields `WhileRetOut`. -/
private theorem whileRet_finish {Sinv : DScope} {flag retv mOut ci : String}
    {hitVal defVal rk : Nat} {d0 : DenoteState} {rt rtFor : Runtime}
    {o : StmtOutcome} {rEnd : Result}
    (hoEnd : WhileRetOut X Sinv d0 flag retv ci hitVal [] rtFor o rEnd)
    (hhit : hitVal < 2 ^ rk) (hdef : defVal < 2 ^ rk)
    (hdef256 : defVal < 2 ^ 256) (hsa : Sinv.smallArr = S.smallArr)
    (hpost : ∀ d',
      execStmtList X.oracle X.fields d' [.ite (.eq (.localVar flag) (.literal 0)) [.assignVar retv (.literal defVal)] [],
        .assignVar mOut (.localVar retv)] =
      .continue (let d2 := if lookupValue d'.bindings flag = 0 then { d' with bindings := bindValue d'.bindings retv defVal } else d'
        { d2 with bindings := bindValue d2.bindings mOut (lookupValue d2.bindings retv) })) :
    ∃ r, (match rEnd with
      | .normal rtEnd => StmtEvals X.table X.ctx rtEnd.popScope.popScope (.returnValues [.word defVal]) r
      | _ => r = Result.mapRuntime Runtime.popScope (Result.mapRuntime Runtime.popScope rEnd)) ∧
      OutRel X S d0 [] false true (.callee [(.localVar mOut, rk)]) rt
        (bindOutcome o fun d' => execStmtList X.oracle X.fields d'
          [.ite (.eq (.localVar flag) (.literal 0)) [.assignVar retv (.literal defVal)] [],
           .assignVar mOut (.localVar retv)]) r := by
  cases o with
  | revert | stop _ | «return» _ _ => cases rEnd <;> simp only [WhileRetOut] at hoEnd
  | revertWithData data => cases rEnd with | reverted rt1 rd => exact ⟨_, rfl, hoEnd⟩ | _ => simp only [WhileRetOut] at hoEnd
  | «continue» d' =>
    cases rEnd with
    | returned rt1 vals =>
      cases vals with
      | nil => exact False.elim hoEnd
      | cons v vs =>
        cases v with
        | word w =>
          cases vs with
          | nil =>
            obtain ⟨rfl, hfl1, hrv1, hR1⟩ := hoEnd
            refine ⟨.returned rt1.popScope.popScope [.word w], rfl, ?_⟩
            simp only [bindOutcome, hpost d', if_neg (by omega : ¬lookupValue d'.bindings flag = 0), OutRel]
            exact ⟨trivial, ⟨[w], by simp [denoteEvalExprList_cons, denoteEvalExprList_nil, eval_localVar, hrv1],
              rfl, ⟨hhit, trivial⟩⟩, hR1.storage, by rcases hR1.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
              hR1.errors, hR1.imm.1, hR1.logs, hR1.cleanBool, fun s hs => hR1.smallArr s (hsa ▸ hs)⟩
          | cons _ _ => exact False.elim hoEnd
        | _ => exact False.elim hoEnd
    | normal rtEnd =>
      simp only [WhileRetOut] at hoEnd; obtain ⟨hfl0, hREnd, _⟩ := hoEnd
      refine ⟨.returned rtEnd.popScope.popScope [.word defVal], stmtEvals_retWord X.table X.ctx rtEnd.popScope.popScope hdef256, ?_⟩
      simp only [bindOutcome, hpost d', if_pos hfl0, OutRel]
      exact ⟨trivial, ⟨[defVal], by simp [denoteEvalExprList_cons, denoteEvalExprList_nil, eval_localVar],
        rfl, ⟨hdef, trivial⟩⟩, hREnd.storage, by rcases hREnd.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
        hREnd.errors, hREnd.imm.1, hREnd.logs, hREnd.cleanBool, fun s hs => hREnd.smallArr s (hsa ▸ hs)⟩
    | _ => simp only [WhileRetOut] at hoEnd

private theorem whileRet_postEval {flag retv mOut : String} {defVal : Nat} (hdef256 : defVal < 2 ^ 256)
    (d' : DenoteState) :
    execStmtList X.oracle X.fields d' [.ite (.eq (.localVar flag) (.literal 0)) [.assignVar retv (.literal defVal)] [],
      .assignVar mOut (.localVar retv)] =
    .continue (let d2 := if lookupValue d'.bindings flag = 0 then { d' with bindings := bindValue d'.bindings retv defVal } else d'
      { d2 with bindings := bindValue d2.bindings mOut (lookupValue d2.bindings retv) }) := by
  by_cases hf0 : lookupValue d'.bindings flag = 0
  · have hg : Denote.evalExpr X.oracle X.fields d' (.eq (.localVar flag) (.literal 0)) = some 1 := by
      unfold Denote.evalExpr; rw [eval_localVar, hf0, eval_literal 0]; rfl
    simp only [execStmtList_cons, exec_ite hg, exec_assignVar (eval_literal defVal),
      wordNormalize_of_lt hdef256, exec_assignVar (eval_localVar _), if_pos hf0]; rfl
  · have hg : Denote.evalExpr X.oracle X.fields d' (.eq (.localVar flag) (.literal 0)) = some 0 := by
      unfold Denote.evalExpr; rw [eval_localVar, eval_literal 0]
      simp [Denote.boolWord, wordNormalize_of_lt (by decide : 0 < 2 ^ 256), hf0]
    simp only [execStmtList_cons, exec_ite hg, execStmtList_nil,
      exec_assignVar (eval_localVar _), if_neg hf0]; rfl

private theorem whileRet_pre4Eq {flag retv mbound mi : String} {N : Nat} {mbody : List MStmt}
    (hN : N < 2 ^ 256) (d : DenoteState) :
    execStmtList X.oracle X.fields d
      [.letVar flag (.literal 0), .letVar retv (.literal 0), .letVar mbound (.literal N),
       .forEachWhile mi (.localVar mbound) (.eq (.localVar flag) (.literal 0)) mbody] =
    execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
      (fun ls => execStmtList X.oracle X.fields ls mbody)
      { d with bindings := bindValue (bindValue (bindValue (bindValue d.bindings flag 0) retv 0) mbound N) mi (wordNormalize 0) } 0 N := by
  have h0n : wordNormalize 0 = 0 := wordNormalize_of_lt (by decide)
  conv_lhs => simp only [execStmtList_cons, exec_letVar (eval_literal 0), h0n, exec_letVar (eval_literal N), wordNormalize_of_lt hN]
  let d3 : DenoteState := { d with bindings := bindValue (bindValue (bindValue d.bindings flag 0) retv 0) mbound N }
  have hfw : execStmt X.oracle X.fields d3 (.forEachWhile mi (.localVar mbound) (.eq (.localVar flag) (.literal 0)) mbody) =
      execForEachWhileLoop mi (fun st => Denote.evalExpr X.oracle X.fields st (.eq (.localVar flag) (.literal 0)))
        (fun ls => execStmtList X.oracle X.fields ls mbody)
        { d with bindings := bindValue d3.bindings mi (wordNormalize 0) } 0 N := by
    unfold execStmt; rw [show Denote.evalExpr X.oracle X.fields d3 (.localVar mbound) = some N from
      by rw [eval_localVar, lookupValue_bindValue_same]]
  change (match execStmt X.oracle X.fields d3 (.forEachWhile mi (.localVar mbound) (.eq (.localVar flag) (.literal 0)) mbody) with
    | .continue next => execStmtList X.oracle X.fields next []
    | .stop next => .stop next | .return v next => .return v next
    | .revert => .revert | .revertWithData data => .revertWithData data) = _
  rw [hfw]; cases execForEachWhileLoop mi _ _ { d with bindings := bindValue d3.bindings mi (wordNormalize 0) } 0 N <;> rfl

/-- **Constant-bound early-return `forEachWhile` rule**. -/
theorem stmtListOK_forEachWhileRet {Sinv Spre : DScope} {flag retv mbound mi ci mOut : String}
    {N bc hitVal defVal rk : Nat} {nrc : Bool} {cbound : CExpr} {mPre mCondPre : List MStmt} {cPre : List CStmt}
    {cond : MExpr} {ccond : CExpr}
    (hb : isConstBoundExpr N cbound) (hN : N < 2 ^ 256)
    (hSinv : DScope.Le Sinv S) (hsa : Sinv.smallArr = S.smallArr)
    (hflagM : flag ∉ Sinv.mnames) (hretvM : retv ∉ Sinv.mnames) (hmbound : mbound ∉ Sinv.mnames)
    (hmi : mi ∉ Sinv.mnames) (hci : ci ∉ Sinv.cnames)
    (hfrNe : flag ≠ retv) (hfbNe : flag ≠ mbound) (hfmi : flag ≠ mi)
    (hflagW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar flag) = true)
    (hmiW : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar mi) = true)
    (hflagWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) = true)
    (hmiWC : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) = true)
    (hnoDecl : ∀ c ∈ ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩).cnames, c ∉ declsOfList cPre)
    (hlePre : DScope.Le ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre)
    (hpre : StmtListOK X ((Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩) Spre true false (.callee []) mPre cPre)
    (hcond : ExprOK X Spre mCondPre cond ccond bc nrc) (hbc : bc ≤ 256)
    (hhit : hitVal < 2 ^ rk) (hdef : defVal < 2 ^ rk) (hrk : rk ≤ 256) :
    StmtListOK X S S false true (.callee [(.localVar mOut, rk)])
      [.letVar flag (.literal 0), .letVar retv (.literal 0), .letVar mbound (.literal N),
       .forEachWhile mi (.localVar mbound) (.eq (.localVar flag) (.literal 0))
         ((mPre ++ mCondPre) ++ [.ite cond [.assignVar retv (.literal hitVal), .assignVar flag (.literal 1)] []]),
       .ite (.eq (.localVar flag) (.literal 0)) [.assignVar retv (.literal defVal)] [],
       .assignVar mOut (.localVar retv)]
      [.block [.varDecl .uint256 ci (some (.word 0)),
         .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var ci)) cbound)
           (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci)))
           (.block (cPre ++ [.ifElse ccond (.returnValues [.word hitVal]) .skip]))],
       .returnValues [.word defVal]] := by
  intro d0 d rt hR
  have hhit256 : hitVal < 2 ^ 256 := lt_of_lt_of_le hhit (Nat.pow_le_pow_right (by decide) hrk)
  have hdef256 : defVal < 2 ^ 256 := lt_of_lt_of_le hdef (Nat.pow_le_pow_right (by decide) hrk)
  let d3i : DenoteState := { d with bindings := bindValue (bindValue (bindValue (bindValue d.bindings flag 0) retv 0) mbound N) mi (wordNormalize 0) }
  have hRinv : SRel X Sinv d0 d3i rt := ((((hR.mono hSinv).bind 0 hflagM).bind 0 hretvM).bind N hmbound).bind (wordNormalize 0) hmi
  have hfl0 : lookupValue d3i.bindings flag = 0 := by
    rw [lookupValue_bindValue_other _ _ hfmi, lookupValue_bindValue_other _ _ hfbNe, lookupValue_bindValue_other _ _ hfrNe, lookupValue_bindValue_same]
  have hlk0 : ((rt.pushScope.declareLocal ci (.word 0)).pushScope).lookupLocal? ci = some (.word 0) := by
    show LocalEnv.lookup? ([] :: (rt.pushScope.declareLocal ci (.word 0)).locals) ci = some (.word 0)
    simp only [LocalEnv.lookup?, Frame.lookup?]; exact lookup_declareLocal rt.pushScope ci (.word 0)
  obtain ⟨rEnd, hfEnd, hoEnd⟩ := forEachWhileRet_iter hb hN hmi hci hflagM hretvM hfrNe hfmi hflagW hmiW hflagWC hmiWC hnoDecl hlePre hpre hcond hbc hhit256 N 0 d0 d3i _ (by omega) hfl0 (((hRinv.pushScope).declare (.word 0) hci).pushScope) hlk0
  obtain ⟨rFin, hrFin, hoFin⟩ := whileRet_finish (S := S) (mOut := mOut) (rt := rt) hoEnd hhit hdef hdef256 hsa (whileRet_postEval hdef256)
  refine ⟨rFin, ?_, ?_⟩
  · cases rEnd with
    | normal rtEnd => exact stmtListEvals_cons_normal (stmtEvals_forBlock hfEnd) (stmtListEvals_singleton hrFin)
    | _ => rw [hrFin]; exact stmtListEvals_cons_abrupt (stmtEvals_forBlock hfEnd) (by simp [Result.mapRuntime])
  · change OutRel X S d0 [] false true (.callee [(.localVar mOut, rk)]) rt (execStmtList X.oracle X.fields d ([_, _, _, _] ++ [_, _])) rFin
    rw [execStmtList_append, whileRet_pre4Eq hN d]
    cases hxe : execForEachWhileLoop mi _ _ d3i 0 N <;> simp only [hxe, bindOutcome] at hoFin ⊢ <;> exact hoFin

end VeritySolidCore.Direct.D15b
