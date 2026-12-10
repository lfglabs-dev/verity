import VeritySolidCore.Direct.Bytes.ExtCodeRulesE

/-!
# Rule E1b: `bool v = cond && (address(this).code.length == 0);` (`InitCodeRuleE`)

Certifies the short-circuiting self-codesize check used by OpenZeppelin's `Initializable`
`initializer` modifier (`construction = (initialized == 1) && (address(this).code.length == 0)`),
preserving `SRelE` and binding `LocalLink ⟨vM, vC, 1, false⟩`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- SolidCore expression `uint256(address(this).code.length) == 0`. -/
def selfCodeZeroCExpr : CExpr :=
  .binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode .self))) (.word 0)

/-- SolidCore statement `bool vC = cC && (address(this).code.length == 0);`. -/
def selfCodeZeroAndCStmt (vC : String) (cC : CExpr) : CStmt :=
  .varDecl .bool vC (some (.binary .boolAnd cC selfCodeZeroCExpr))

/-- Model statements for `bool vM = cM && (address(this).code.length == 0);`. -/
def selfCodeZeroAndMStmts (mod : Compiler.ECM.ExternalCallModule)
    (r t1 t2 vM : String) (cM : MExpr) : List MStmt :=
  [ .letVar t1 cM,
    .letVar t2 (.localVar t1),
    .ite (.localVar t1)
      [ .ecm mod [.contractAddress],
        .assignVar t2 (.eq (.localVar r) (.literal 0)) ] [],
    .letVar vM (.localVar t2) ]

private theorem eval_selfCodeZeroCExpr {ctx : Context} {rt : Runtime}
    (hself256 : ctx.self < 2 ^ 256)
    (hlen256 : (rt.state.envAccountCode ctx ctx.self).length < 2 ^ 256) :
    ExprEvals ctx rt selfCodeZeroCExpr
      (Value.word (if (rt.state.envAccountCode ctx ctx.self).length = 0 then 1 else 0)) rt := by
  have hself : ExprEvals ctx rt .self (Value.word ctx.self) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]
  have henv : ExprEvals ctx rt (.envBytesLookup .accountCode .self)
      (Value.bytes (rt.state.envAccountCode ctx ctx.self)) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]; simp [hself g (by simp [Expr.orderFuel] at hf ⊢; omega),
      Value.expectWord, norm_of_lt hself256, solidcore_simps]
  have hlen : ExprEvals ctx rt (.length (.envBytesLookup .accountCode .self))
      (Value.word (rt.state.envAccountCode ctx ctx.self).length) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]; simp [Expr.hasStorageRefRoot, Expr.hasStorageRoot, Value.length?,
      henv g (by simp [Expr.orderFuel] at hf ⊢; omega), solidcore_simps]
  have hcl := exprEvals_uintCleanup hlen (uintCleanup_word_of_lt (by decide) (by decide) hlen256)
  intro f hf; unfold selfCodeZeroCExpr at hf ⊢
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have h1 := hcl g (by simp [Expr.orderFuel] at hf ⊢; omega)
  have h2 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel] at hf ⊢; omega)
  by_cases h0 : (rt.state.envAccountCode ctx ctx.self).length = 0
  · simp [h1, h2, h0, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, normWord, solidcore_simps]
  · simp [h1, h2, h0, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, norm_of_lt hlen256, normWord, solidcore_simps]

private theorem eval_boolAnd_selfCodeZero {ctx : Context} {rt : Runtime} {cC : CExpr} {cv : Nat}
    (hc : ExprEvals ctx rt cC (Value.word cv) rt) (hcv : cv < 2)
    (hself256 : ctx.self < 2 ^ 256)
    (hlen256 : (rt.state.envAccountCode ctx ctx.self).length < 2 ^ 256) :
    ExprEvals ctx rt (.binary .boolAnd cC selfCodeZeroCExpr)
      (Value.word (if cv = 0 then 0 else if (rt.state.envAccountCode ctx ctx.self).length = 0 then 1 else 0)) rt := by
  have hsc := eval_selfCodeZeroCExpr (ctx := ctx) (rt := rt) hself256 hlen256
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have h1 := hc g (by simp [Expr.orderFuel] at hf ⊢; omega)
  have h2 := hsc g (by simp [Expr.orderFuel] at hf ⊢; omega)
  rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl
  · simp [h1, Value.expectWord, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]
  · by_cases h0 : (rt.state.envAccountCode ctx ctx.self).length = 0
    · simp [h1, h2, h0, Value.expectWord, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]
    · simp [h1, h2, h0, Value.expectWord, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]

theorem exec_selfCodeZeroAnd_zero {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {mod : Compiler.ECM.ExternalCallModule} {r t1 t2 vM : String} {cM : MExpr}
    (hc : evalExpr oracle fields d cM = some 0) :
    let d1 := { d with bindings := bindValue d.bindings t1 0 }
    let d2 := { d1 with bindings := bindValue d1.bindings t2 0 }
    execStmtList oracle fields d (selfCodeZeroAndMStmts mod r t1 t2 vM cM) =
      .continue { d2 with bindings := bindValue d2.bindings vM 0 } := by
  intro d1 d2
  have h1 : execStmt oracle fields d (.letVar t1 cM) = .continue d1 := exec_letVar hc
  have h2 : execStmt oracle fields d1 (.letVar t2 (.localVar t1)) = .continue d2 :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  have h3 : execStmt oracle fields d2 (.ite (.localVar t1)
      [.ecm mod [.contractAddress], .assignVar t2 (.eq (.localVar r) (.literal 0))] []) = .continue d2 := by
    by_cases hne : t1 = t2
    · subst hne; unfold execStmt
      rw [eval_localVar, lookupValue_bindValue_eq]; simp [execStmtList]
    · unfold execStmt
      rw [eval_localVar, lookupValue_bindValue_ne _ _ hne, lookupValue_bindValue_eq]; simp [execStmtList]
  have h4 : execStmt oracle fields d2 (.letVar vM (.localVar t2)) =
      .continue { d2 with bindings := bindValue d2.bindings vM 0 } :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  simp only [selfCodeZeroAndMStmts, execStmtList_cons, execStmtList_nil, h1, h2, h3, h4]

theorem exec_selfCodeZeroAnd_one {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {mod : Compiler.ECM.ExternalCallModule} {r t1 t2 vM : String} {cM : MExpr}
    (hc : evalExpr oracle fields d cM = some 1) (hne12 : t1 ≠ t2)
    (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true) :
    let len := (d.world.accountWorld (Verity.Core.Address.ofNat d.world.thisAddress.val)).code.length
    let bv := if len = 0 then 1 else 0
    let d1 := { d with bindings := bindValue d.bindings t1 1 }
    let d2 := { d1 with bindings := bindValue d1.bindings t2 1 }
    let d3 := { d2 with bindings := bindValue d2.bindings r len }
    let d4 := { d3 with bindings := bindValue d3.bindings t2 bv }
    execStmtList oracle fields d (selfCodeZeroAndMStmts mod r t1 t2 vM cM) =
      .continue { d4 with bindings := bindValue d4.bindings vM bv } := by
  intro len bv d1 d2 d3 d4
  have h1 : execStmt oracle fields d (.letVar t1 cM) = .continue d1 := exec_letVar hc
  have h2 : execStmt oracle fields d1 (.letVar t2 (.localVar t1)) = .continue d2 :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  have hEcm : execStmt oracle fields d2 (.ecm mod [.contractAddress]) = .continue d3 := by
    have hca : Denote.evalExpr oracle fields d2 .contractAddress = some d.world.thisAddress.val := rfl
    have hlist : Denote.evalExprList oracle fields d2 [.contractAddress] = some [d.world.thisAddress.val] := by
      simp [Denote.evalExprList, hca]
    unfold execStmt; rw [hBT]; dsimp only
    simp [executeByteExtCodeSize, hMod, hlist, DenoteExternalCode.extCodeSize,
      bind, Except.bind, pure, Except.pure, d3, d2, d1, len]
  have hEq : evalExpr oracle fields d3 (.eq (.localVar r) (.literal 0)) = some bv := by
    rw [eval_eq (eval_localVar r) (eval_literal 0), lookupValue_bindValue_eq, wordNormalize_eq_of_lt (by decide)]
    by_cases h0 : len = 0 <;> simp [h0, Denote.boolWord, bv]
  have hAsgn : execStmt oracle fields d3 (.assignVar t2 (.eq (.localVar r) (.literal 0))) = .continue d4 := by
    unfold execStmt; rw [hEq]
  have h3 : execStmt oracle fields d2 (.ite (.localVar t1)
      [.ecm mod [.contractAddress], .assignVar t2 (.eq (.localVar r) (.literal 0))] []) = .continue d4 := by
    unfold execStmt; rw [eval_localVar, lookupValue_bindValue_ne _ _ hne12, lookupValue_bindValue_eq]
    simp [execStmtList_cons, execStmtList_nil, hEcm, hAsgn]
  have h4 : execStmt oracle fields d4 (.letVar vM (.localVar t2)) =
      .continue { d4 with bindings := bindValue d4.bindings vM bv } :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  simp only [selfCodeZeroAndMStmts, execStmtList_cons, execStmtList_nil, h1, h2, h3, h4]

private theorem stmtOKA_selfCodeZeroAnd_step {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 vM vC : String} {cM : MExpr} {cC : CExpr} {d0 d : DenoteState} {rt : Runtime}
    {cv : Nat} (hR : SRelE X A gas cap S d0 d rt)
    (hne12 : t1 ≠ t2) (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true)
    (hfrM : ∀ n ∈ S.mnames, n ≠ r ∧ n ≠ t1 ∧ n ≠ t2 ∧ n ≠ vM) (hfrC : vC ∉ S.cnames)
    (hcode : (d.world.accountWorld (Verity.Core.Address.ofNat X.ctx.self)).code.length < 2 ^ 256)
    (hcv : cv < 2) (hcM : evalExpr X.oracle X.fields d cM = some cv)
    (hcC : ExprEvals X.ctx rt cC (Value.word cv) rt) :
    ∃ rOut, StmtEvalsA ans X.table X.ctx rt (selfCodeZeroAndCStmt vC cC) rOut ∧
      OutRelE X A gas cap true (S.addLocal ⟨vM, vC, 1, false⟩) d0 [vC] true false md rt
        (execStmtList X.oracle X.fields d (selfCodeZeroAndMStmts mod r t1 t2 vM cM)) rOut ∧
      ∃ w, rOut = .normal (rt.declareLocal vC (.word w)) := by
  have hself160 : X.ctx.self < 2 ^ 160 := hR.srel.ctxEnv.2.1 ▸ d0.world.thisAddress.isLt
  have hthis : d.world.thisAddress.val = X.ctx.self := hR.srel.env.this.trans hR.srel.ctxEnv.2.1.symm
  have hlenEq := envAccountCode_of_sRelE hR hself160
  set res := if cv = 0 then 0 else if (rt.state.envAccountCode X.ctx X.ctx.self).length = 0 then 1 else 0
  have hEvC : StmtEvalsA ans X.table X.ctx rt (selfCodeZeroAndCStmt vC cC) (.normal (rt.declareLocal vC (.word res))) :=
    stmtEvals_to_A ans (stmtEvals_varDecl_some (table := X.table) (ty := .bool) (x := vC)
      (eval_boolAnd_selfCodeZero hcC hcv (lt_trans hself160 (by decide)) (hlenEq ▸ hcode)) (by dsimp [res]; split_ifs <;> rfl))
  have hSDecl := hR.srel.declare (.word res) hfrC
  have hlkV : (rt.declareLocal vC (.word res)).lookupLocal? vC = some (.word res) := by
    cases hl : rt.locals with | nil => exact absurd hl hR.srel.frames | cons f fs => simp [Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hl]
  rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl
  · rw [exec_selfCodeZeroAnd_zero hcM]
    have hS' : SRel X (S.addLocal ⟨vM, vC, 1, false⟩) d0 _ (rt.declareLocal vC (.word 0)) :=
      (((hSDecl.bind 0 (fun hm => (hfrM t1 hm).2.1 rfl)).bind 0 (fun hm => (hfrM t2 hm).2.2.1 rfl)).bind 0 (fun hm => (hfrM vM hm).2.2.2 rfl)).addLocal
        (by dsimp only [LocalLink.val]; rw [if_neg (by decide), lookupValue_bindValue_eq]; simpa [res] using hlkV)
        (by dsimp only; rw [lookupValue_bindValue_eq]; omega)
    exact ⟨.normal (rt.declareLocal vC (.word 0)), hEvC, ⟨⟨rfl, hS', shape_declareLocal _ hR.srel.frames⟩,
      fun _ => ⟨hS', hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩⟩, 0, rfl⟩
  · rw [exec_selfCodeZeroAnd_one hcM hne12 hBT hMod]
    set len := (d.world.accountWorld (Verity.Core.Address.ofNat d.world.thisAddress.val)).code.length
    have hbv : (if len = 0 then 1 else 0) = res := by simp [res, len, hthis, hlenEq]
    have hS' : SRel X (S.addLocal ⟨vM, vC, 1, false⟩) d0
        { d with bindings := bindValue (bindValue (bindValue (bindValue (bindValue d.bindings t1 1) t2 1) r len) t2 (if len = 0 then 1 else 0)) vM (if len = 0 then 1 else 0) }
        (rt.declareLocal vC (.word res)) :=
      (((((hSDecl.bind 1 (fun hm => (hfrM t1 hm).2.1 rfl)).bind 1 (fun hm => (hfrM t2 hm).2.2.1 rfl)).bind len
        (fun hm => (hfrM r hm).1 rfl)).bind (if len = 0 then 1 else 0) (fun hm => (hfrM t2 hm).2.2.1 rfl)).bind (if len = 0 then 1 else 0)
        (fun hm => (hfrM vM hm).2.2.2 rfl)).addLocal
        (by dsimp only [LocalLink.val]; rw [if_neg (by decide), lookupValue_bindValue_eq, hbv]; exact hlkV)
        (by dsimp only; rw [lookupValue_bindValue_eq, hbv]; dsimp [res]; split_ifs <;> omega)
    exact ⟨.normal (rt.declareLocal vC (.word res)), hEvC, ⟨⟨rfl, hS', shape_declareLocal _ hR.srel.frames⟩,
      fun _ => ⟨hS', hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩⟩, res, rfl⟩

/-- Rule E1b: `bool v = cond && (address(this).code.length == 0);` at a fixed state with `code256`. -/
theorem stmtOKA_selfCodeZeroAnd_at {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 vM vC : String} {cM : MExpr} {cC : CExpr} {d0 d : DenoteState} {rt : Runtime}
    (hR : SRelE X A gas cap S d0 d rt)
    (hcOK : ExprOK X S [] cM cC 1 true)
    (hne12 : t1 ≠ t2) (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true)
    (hfrM : ∀ n ∈ S.mnames, n ≠ r ∧ n ≠ t1 ∧ n ≠ t2 ∧ n ≠ vM) (hfrC : vC ∉ S.cnames)
    (hcode : (d.world.accountWorld (Verity.Core.Address.ofNat X.ctx.self)).code.length < 2 ^ 256) :
    ∃ rOut, StmtEvalsA ans X.table X.ctx rt (selfCodeZeroAndCStmt vC cC) rOut ∧
      OutRelE X A gas cap true (S.addLocal ⟨vM, vC, 1, false⟩) d0 [vC] true false md rt
        (execStmtList X.oracle X.fields d (selfCodeZeroAndMStmts mod r t1 t2 vM cM)) rOut ∧
      ∃ w, rOut = .normal (rt.declareLocal vC (.word w)) := by
  rcases hcOK d0 d rt hR.srel with ⟨d', hpre, _, cv, hcM, hcv, hcC⟩ | ⟨hf, _⟩
  · simp [execStmtList_nil] at hpre; subst hpre
    exact stmtOKA_selfCodeZeroAnd_step hR hne12 hBT hMod hfrM hfrC hcode hcv hcM hcC
  · cases hf

end VeritySolidCore.Direct.Bytes
