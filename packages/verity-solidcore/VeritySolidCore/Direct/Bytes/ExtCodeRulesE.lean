import VeritySolidCore.Direct.Bytes.DirectEJudgments

/-!
# Read-only lift and `extcodesize == 0` revert rule (`ExtCodeRulesE`)

Provides:
- `stmtOK_to_readOKA`: lifts any request-free `StmtOK` whose model and SolidCore sides are
  state-preserving (`noStateMutMStmts` + `stateUnchanged`) into `StmtOKA (keepE := true)`.
- `stmtOKA_extCodeSizeZeroRevert`: certifies `if (target.code.length == 0) revert Err(target);`
  against `ecm solidityExtCodeSize [targetE]; let t1 = r; let t2 = (t1 == 0); if t2 revert Err(target & mask160)`
  under `WorldRel`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

set_option autoImplicit false

/-! ## `WorldRel` preserves `envAccountCode` -/

private theorem default_openAccount_codeSize :
    (default : EvmCompiler.Simulation.OpenAccount).codeBytes.size = 0 := rfl

private theorem envAccountCode_of_worldRel_some {w : Verity.ContractState} {ctx : Context}
    {cs : State} {ow : OpenWorld} {a : Nat} (henv : cs.envWorld? = some ow)
    (hrel : WorldRel ctx.self w (snapshotWorld ctx cs)) (ha : a < 2 ^ 160) :
    (cs.envAccountCode ctx a).length = (w.accountWorld (Verity.Core.Address.ofNat a)).code.length := by
  obtain ⟨_, hcodeFn⟩ := hrel
  have hc := hcodeFn a ha
  simp only [State.envAccountCode, State.envAccount?, henv, Option.bind_some]
  simp only [snapshotWorld, henv] at hc
  by_cases hm : cs.worldMutatedSinceAdoption = true
  · simp only [hm, ↓reduceIte] at hc
    by_cases heq : wordToAddress a = wordToAddress ctx.self
    · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hc
      simp only [Option.getD_some, snapshotSelfAccount, henv, heq] at hc
      cases hg : ow.accounts.get? (wordToAddress ctx.self) with
      | none => rw [heq, hg]; simp only [hg] at hc; simpa [default_openAccount_codeSize] using congrArg List.length hc
      | some acct => rw [heq, hg]; simp only [hg] at hc; simpa [byteArrayToBytes_eq] using congrArg List.length hc
    · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun h =>
        heq (Std.LawfulEqCmp.eq_of_compare h).symm
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hc
      simp only [hne, ↓reduceIte, ← Std.TreeMap.get?_eq_getElem?] at hc
      cases hg : ow.accounts.get? (wordToAddress a) with
      | none => simp only [hg, Option.getD_none] at hc ⊢; simpa [default_openAccount_codeSize] using congrArg List.length hc
      | some acct => simp only [hg, Option.getD_some] at hc ⊢; simpa [byteArrayToBytes_eq] using congrArg List.length hc
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc
    cases hg : ow.accounts.get? (wordToAddress a) with
    | none => simp only [hg, Option.getD_none] at hc ⊢; simpa [default_openAccount_codeSize] using congrArg List.length hc
    | some acct => simp only [hg, Option.getD_some] at hc ⊢; simpa [byteArrayToBytes_eq] using congrArg List.length hc

/-- Under `SRelE`, SolidCore's `rt.state.envAccountCode ctx a` agrees with the model's
    `d.world.accountWorld (Address.ofNat a).code` for any `a < 2^160`, both pre- and post-adoption. -/
theorem envAccountCode_of_sRelE {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} {a : Nat}
    (hR : SRelE X A gas cap S d0 d rt) (ha : a < 2 ^ 160) :
    (rt.state.envAccountCode X.ctx a).length = (d.world.accountWorld (Verity.Core.Address.ofNat a)).code.length := by
  cases henv : rt.state.envWorld? with
  | none =>
      simp only [State.envAccountCode, State.envAccount?, henv]
      simpa using congrArg List.length (hR.seedCode henv a ha)
  | some ow => exact envAccountCode_of_worldRel_some henv hR.wr ha

/-! ## `WorldRel` preservation under `noStateMut` -/

theorem worldRel_of_eq_storage_code {self : Nat} {w w' : Verity.ContractState} {ow : OpenWorld}
    (hwr : WorldRel self w ow)
    (hs : w'.storageWords = w.storageWords) (hc : w'.accountWorld = w.accountWorld) :
    WorldRel self w' ow := by
  obtain ⟨hself, hcode⟩ := hwr
  exact ⟨fun s hs256 => by rw [hs]; exact hself s hs256,
         fun a ha160 => by rw [hc]; exact hcode a ha160⟩

/-- Lift any request-free `StmtOK` whose model side is `noStateMutMStmts` and whose SolidCore
    side leaves `rt.state` unchanged on normal exit into `StmtOKA (keepE := true)`. -/
theorem stmtOK_to_readOKA {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S' ft rv md ms cs) (hm : noStateMutMStmts ms = true)
    (hcs : ∀ rt rt', StmtEvals X.table X.ctx rt cs (.normal rt') → rt'.state = rt.state)
    (hcsRet : ∀ rt rt' vs, StmtEvals X.table X.ctx rt cs (.returned rt' vs) → rt'.state = rt.state) :
    StmtOKA X A gas ans true cap cap S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR.srel
  refine ⟨r, stmtEvals_to_A ans hev, ho, fun _ => ?_⟩
  cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
    rw [hxm] at ho <;> simp only [OutRel] at ho <;> try exact trivial
  · rename_i d' rt'
    obtain ⟨hs, hc, ha, hg, hcoh, hfmp⟩ := execStmtList_noStateMut ms hm hR.coh hxm
    have hst := hcs rt rt' hev
    exact ⟨ho.2.1, hst ▸ hR.wf, hst ▸ worldRel_of_eq_storage_code hR.wr hs hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst ▸ henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩
  · rename_i d' rt' vs
    obtain ⟨hs, hc, ha, hg, hcoh, hfmp⟩ := execStmtList_noStateMut ms hm hR.coh hxm
    have hst := hcsRet rt rt' vs hev
    exact ⟨hst ▸ hR.wf, hst ▸ worldRel_of_eq_storage_code hR.wr hs hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst ▸ henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩

/-- `Stmt.skip` preserves `SRelE`. -/
theorem stmtOKA_skip {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S : DScope} {md : Mode} :
    StmtOKA X A gas ans true cap cap S S true false md [] .skip := by
  intro d0 d rt hR
  exact ⟨.normal rt, stmtEvalsA_skip ans X.table X.ctx rt,
    ⟨rfl, hR.srel, Shape.refl _ _⟩, fun _ => hR⟩

/-- `Stmt.varDecl ty x none` (word default 0) preserves `SRelE`. -/
theorem stmtOKA_declNone {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S : DScope}
    {md : Mode} {ty : Ty} {x : String} (hx : x ∉ S.cnames) :
    StmtOKA X A gas ans true cap cap S S true false md [] (.varDecl ty x none) := by
  intro d0 d rt hR
  exact ⟨.normal (rt.declareLocal x ty.defaultValue),
    stmtEvalsA_varDecl_none ans X.table X.ctx rt ty x,
    ⟨rfl, hR.srel.declare ty.defaultValue hx, shape_declareLocal ty.defaultValue hR.srel.frames⟩,
    fun _ => ⟨hR.srel.declare ty.defaultValue hx, hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩⟩

/-! ## Rule E1: `if (target.code.length == 0) revert Err(target);` -/

/-- SolidCore expression `uint256(target.code.length) == 0`. -/
def extCodeZeroCExpr (cvar : String) : CExpr :=
  .binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var cvar)))) (.word 0)

/-- SolidCore statement `if (uint256(target.code.length) == 0) { revert Err(target); }`. -/
def extCodeZeroRevertCStmt (cvar errName : String) : CStmt :=
  .ifElse (extCodeZeroCExpr cvar) (.block [.revert errName [.var cvar]]) .skip

private theorem eval_extCodeZeroCExpr {ctx : Context} {rt : Runtime} {cvar : String} {a : Nat}
    (hlk : rt.lookupLocal? cvar = some (Value.word a)) (ha256 : a < 2 ^ 256)
    (hlen256 : (rt.state.envAccountCode ctx a).length < 2 ^ 256) :
    ExprEvals ctx rt (extCodeZeroCExpr cvar)
      (Value.word (if (rt.state.envAccountCode ctx a).length = 0 then 1 else 0)) rt := by
  have hnb : rt.lookupStorageBase? cvar = none := by simp [Runtime.lookupStorageBase?, hlk]
  have hvar := exprEvals_var (ctx := ctx) hnb hlk rfl
  have henv : ExprEvals ctx rt (.envBytesLookup .accountCode (.var cvar))
      (Value.bytes (rt.state.envAccountCode ctx a)) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]; simp [hvar g (by simp [Expr.orderFuel] at hf ⊢; omega),
      Value.forceAbiLazy, Value.expectWord, norm_of_lt ha256, solidcore_simps]
  have hlen : ExprEvals ctx rt (.length (.envBytesLookup .accountCode (.var cvar)))
      (Value.word (rt.state.envAccountCode ctx a).length) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]; simp [Expr.hasStorageRefRoot, Expr.hasStorageRoot, Value.length?,
      henv g (by simp [Expr.orderFuel] at hf ⊢; omega), Value.forceAbiLazy, normWord_of_lt hlen256, solidcore_simps]
  have hcl := exprEvals_uintCleanup hlen (uintCleanup_word_of_lt (by decide) (by decide) hlen256)
  intro f hf; unfold extCodeZeroCExpr at hf ⊢
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have h1 := hcl g (by simp [Expr.orderFuel] at hf ⊢; omega)
  have h2 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel] at hf ⊢; omega)
  by_cases h0 : (rt.state.envAccountCode ctx a).length = 0
  · simp [h1, h2, h0, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, normWord, solidcore_simps]
  · simp [h1, h2, h0, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, norm_of_lt hlen256, normWord, solidcore_simps]

/-- Model statements for `if (target.code.length == 0) revert Err(target);`. -/
def extCodeZeroRevertMStmts (mod : Compiler.ECM.ExternalCallModule) (t1 t2 t3 errName : String)
    (targetE : MExpr) (r : String) : List MStmt :=
  [ .ecm mod [targetE],
    .letVar t1 (.localVar r),
    .letVar t2 (.eq (.localVar t1) (.literal 0)),
    .ite (.localVar t2)
      [ .letVar t3 (.bitAnd targetE (.literal (2 ^ 160 - 1))),
        .requireError (.literal 0) errName [.localVar t3] ] [] ]

private theorem exec_extCodeZero_pre {X : DCtx} {d : DenoteState} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 : String} {targetE : MExpr} {a : Nat}
    (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true)
    (htEv : evalExpr X.oracle X.fields d targetE = some a) :
    let len := (d.world.accountWorld (Verity.Core.Address.ofNat a)).code.length
    let d3 := { d with bindings := bindValue (bindValue (bindValue d.bindings r len) t1 len) t2 (if len = 0 then 1 else 0) }
    execStmtList X.oracle X.fields d
      [.ecm mod [targetE],
       .letVar t1 (.localVar r), .letVar t2 (.eq (.localVar t1) (.literal 0))] = .continue d3 := by
  intro len d3
  have hmx1 : execStmt X.oracle X.fields d (.ecm mod [targetE]) =
      .continue { d with bindings := bindValue d.bindings r len } := by
    have hlist : Denote.evalExprList X.oracle X.fields d [targetE] = some [a] := by simp [Denote.evalExprList, htEv]
    unfold execStmt; rw [hBT]; dsimp only
    simp [executeByteExtCodeSize, hMod, hlist, DenoteExternalCode.extCodeSize,
      bind, Except.bind, pure, Except.pure, len]
  set d1 := { d with bindings := bindValue d.bindings r len }
  set d2 := { d1 with bindings := bindValue d1.bindings t1 len }
  have h2 : evalExpr X.oracle X.fields d1 (.localVar r) = some len := by rw [eval_localVar, lookupValue_bindValue_eq]
  have hlet2 : execStmt X.oracle X.fields d1 (.letVar t1 (.localVar r)) = .continue d2 := exec_letVar h2
  have h3 : evalExpr X.oracle X.fields d2 (.eq (.localVar t1) (.literal 0)) = some (if len = 0 then 1 else 0) := by
    rw [eval_eq (eval_localVar t1) (eval_literal 0), lookupValue_bindValue_eq, wordNormalize_eq_of_lt (by decide)]
    by_cases h0 : len = 0 <;> simp [h0, Denote.boolWord]
  simp only [execStmtList_cons, execStmtList_nil, hmx1, hlet2, exec_letVar h3]; rfl

private theorem exec_extCodeZero_rev {X : DCtx} {d3 : DenoteState} {t3 errName : String}
    {targetE : MExpr} {a : Nat} {bytes : List UInt8}
    (herr : d3.errors = X.errs) (ha160 : a < 2 ^ 160)
    (hlm3 : evalExpr X.oracle X.fields d3 targetE = some a)
    (hcb : customErrorBytes X.oracle X.errs errName [a] = some bytes) :
    execStmtList X.oracle X.fields d3
      [.letVar t3 (.bitAnd targetE (.literal (2 ^ 160 - 1))), .requireError (.literal 0) errName [.localVar t3]] =
      .revertWithData bytes := by
  have hbit : evalExpr X.oracle X.fields d3 (.bitAnd targetE (.literal (2 ^ 160 - 1))) = some a := by
    rw [eval_bitAnd hlm3 (eval_literal _), wordNormalize_eq_of_lt (by decide),
      uint256_and_val (Nat.lt_trans ha160 (by decide)) (by decide), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ha160]
  rw [execStmtList_cons, exec_letVar hbit]; dsimp only; rw [execStmtList_singleton]; unfold execStmt
  have h0e : evalExpr X.oracle X.fields { d3 with bindings := bindValue d3.bindings t3 a } (.literal 0) = some 0 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have hae : Denote.evalExprList X.oracle X.fields { d3 with bindings := bindValue d3.bindings t3 a } [.localVar t3] = some [a] := by
    simp [Denote.evalExprList, eval_localVar, lookupValue_bindValue_eq]
  rw [h0e, hae]; simp [herr, hcb]

private theorem core_revert_addr1 {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {cvar errName : String} {a : Nat} {decl : ErrorDecl}
    (hlk : rt.lookupLocal? cvar = some (Value.word a)) (ha160 : a < 2 ^ 160)
    (hdecl : ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.address]) :
    StmtEvalsA ans table ctx rt (.block [.revert errName [.var cvar]])
      (.reverted rt (.custom errName [Value.word a])) := by
  have hlkP : rt.pushScope.lookupLocal? cvar = some (Value.word a) := by
    simpa [Runtime.lookupLocal?, Runtime.pushScope, LocalEnv.lookup?, Frame.lookup?] using hlk
  have hnb : rt.pushScope.lookupStorageBase? cvar = none := by simp [Runtime.lookupStorageBase?, hlkP]
  have hev : Expr.evalList ctx rt.pushScope [.var cvar] = pure ([Value.word a], rt.pushScope) :=
    (exprListEvals_cons (exprEvals_var hnb hlkP rfl) (exprListEvals_nil ctx rt.pushScope)) _ (Nat.lt_succ_self _)
  have hmat : rt.pushScope.materializeForValueUseList ctx [Value.word a] = .ok [Value.word a] := by
    simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
      Runtime.materializeForValueUseFuel, solidcore_simps]
  have hcoe : Ty.coerceTupleValues? decl.fields [Value.word a] = some [Value.word a] := by
    rw [hfields]; simp [Ty.coerceTupleValues?, tyFits_coerce (ty := .address) (bits := 160) (by decide) ha160]
  have hr := stmtEvalsA_revert_custom (ans := ans) (table := table)
    (he := by rw [hev]; rfl) hmat hdecl hcoe
  simpa [Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using
    stmtEvalsA_block (stmtListEvalsA_cons_abrupt hr (fun _ h => by cases h))

private theorem exec_extCodeZero_ite_rev {X : DCtx} {d d3 : DenoteState} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 t3 errName : String} {targetE : MExpr} {a : Nat} {bytes : List UInt8}
    (hpre : execStmtList X.oracle X.fields d [.ecm mod [targetE], .letVar t1 (.localVar r),
      .letVar t2 (.eq (.localVar t1) (.literal 0))] = .continue d3)
    (ht2 : lookupValue d3.bindings t2 = 1) (herr : d3.errors = X.errs) (ha160 : a < 2 ^ 160)
    (hlm3 : evalExpr X.oracle X.fields d3 targetE = some a)
    (hcb : customErrorBytes X.oracle X.errs errName [a] = some bytes) :
    execStmtList X.oracle X.fields d (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r) =
      .revertWithData bytes := by
  change execStmtList X.oracle X.fields d ([.ecm _ _, .letVar _ _, .letVar _ _] ++ [.ite _ _ _]) = _
  rw [execStmtList_append_continue _ hpre, execStmtList_singleton,
    exec_ite (by rw [eval_localVar, ht2])]
  simpa using exec_extCodeZero_rev herr ha160 hlm3 hcb

private theorem exec_extCodeZero_ite_ok {X : DCtx} {d d3 : DenoteState} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 t3 errName : String} {targetE : MExpr}
    (hpre : execStmtList X.oracle X.fields d [.ecm mod [targetE], .letVar t1 (.localVar r),
      .letVar t2 (.eq (.localVar t1) (.literal 0))] = .continue d3)
    (ht2 : lookupValue d3.bindings t2 = 0) :
    execStmtList X.oracle X.fields d (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r) =
      .continue d3 := by
  change execStmtList X.oracle X.fields d ([.ecm _ _, .letVar _ _, .letVar _ _] ++ [.ite _ _ _]) = _
  rw [execStmtList_append_continue _ hpre, execStmtList_singleton,
    exec_ite (by rw [eval_localVar, ht2])]
  simp [execStmtList_nil]

/-- Pointwise form of `stmtOKA_extCodeSizeZeroRevert`, also exposing that `.normal` keeps `rt`
    and only binds `r`, `t1`, `t2` on the model side. -/
theorem stmtOKA_extCodeSizeZeroRevert_at {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {l : LocalLink} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 t3 errName : String} {targetE : MExpr}
    {decl : ErrorDecl} {d0 d : DenoteState} {rt : Runtime}
    (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true)
    (hl : l ∈ S.locals) (hlfb : l.fb32 = false) (hl160 : l.bits = 160)
    (htE : targetE = .param l.m ∨ targetE = .localVar l.m)
    (hfr : ∀ n ∈ S.mnames, n ∉ [r, t1, t2, t3]) (hErr : ErrorAgrees X errName [160])
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.address])
    (hlen256 : ∀ a, (d.world.accountWorld a).code.length < 2 ^ 256) (hR : SRelE X A gas cap S d0 d rt) :
    ∃ res, StmtEvalsA ans X.table X.ctx rt (extCodeZeroRevertCStmt l.c errName) res ∧
      OutRelE X A gas cap true S d0 (declsOf (extCodeZeroRevertCStmt l.c errName)) true false md rt
        (execStmtList X.oracle X.fields d (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r)) res ∧
      (match execStmtList X.oracle X.fields d (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r), res with
       | .continue d', .normal rt' =>
           rt' = rt ∧ d'.world = d.world ∧
           ∀ u, u ∉ [r, t1, t2] → lookupValue d'.bindings u = lookupValue d.bindings u
       | _, _ => True) := by
  obtain ⟨hlk, ha160⟩ := hR.srel.locals l hl; simp only [LocalLink.val, hlfb, Bool.false_eq_true, ↓reduceIte] at hlk
  rw [hl160] at ha160; set a := lookupValue d.bindings l.m
  have htEv : evalExpr X.oracle X.fields d targetE = some a := by rcases htE with rfl | rfl <;> simp [Denote.evalExpr, a]
  have hcodeLen := envAccountCode_of_sRelE hR ha160
  set len := (d.world.accountWorld (Verity.Core.Address.ofNat a)).code.length
  have hce := eval_extCodeZeroCExpr (ctx := X.ctx) hlk (Nat.lt_trans ha160 (by decide)) (hcodeLen.symm ▸ hlen256 _)
  rw [hcodeLen] at hce
  have hpre := exec_extCodeZero_pre (X := X) (mod := mod) (r := r) (t1 := t1) (t2 := t2) hBT hMod htEv
  set d3 := { d with bindings := bindValue (bindValue (bindValue d.bindings r len) t1 len) t2 (if len = 0 then 1 else 0) }
  by_cases h0 : len = 0
  · have hiteC := stmtEvalsA_ifElse_true (e := .skip) (exprEvals_to_A ans (by simpa [h0] using hce)) rfl (by decide)
      (core_revert_addr1 (table := X.table) hlk ha160 hdecl hfields)
    have hlm3 : evalExpr X.oracle X.fields d3 targetE = some a := by
      have hm := hfr l.m (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      rcases htE with rfl | rfl <;> simp [Denote.evalExpr, d3, lookupValue_bindValue_ne, hm.1, hm.2.1, hm.2.2.1, a]
    obtain ⟨bytes, hcb, hceB⟩ := hErr [a] ⟨ha160, trivial⟩
    have hxAll := exec_extCodeZero_ite_rev (t3 := t3) hpre
      (by simp only [d3, lookupValue_bindValue_eq]; simp [len, h0]) hR.srel.errors ha160 hlm3 hcb
    exact ⟨_, hiteC, ⟨by rw [hxAll]; exact hceB, fun _ => by simp [hxAll]⟩, by simp [hxAll]⟩
  · have hiteC := stmtEvalsA_ifElse_false (t := .block [.revert errName [.var l.c]])
      (exprEvals_to_A ans (by simpa [h0] using hce)) rfl rfl (stmtEvalsA_skip ans X.table X.ctx rt)
    have hxAll := exec_extCodeZero_ite_ok (t3 := t3) (errName := errName) hpre
      (by simp only [d3, lookupValue_bindValue_eq]; simp [len, h0])
    have hR3 : SRel X S d0 d3 rt := ((hR.srel.bind len (fun hm => (hfr r hm) (by simp))).bind len
      (fun hm => (hfr t1 hm) (by simp))).bind _ (fun hm => (hfr t2 hm) (by simp))
    refine ⟨.normal rt, hiteC, ⟨by rw [hxAll]; exact ⟨rfl, hR3, Shape.refl _ _⟩,
      fun _ => by rw [hxAll]; exact ⟨hR3, hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩⟩, ?_⟩
    rw [hxAll]; refine ⟨rfl, rfl, fun u hu => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    simp [d3, lookupValue_bindValue_ne, hu.1, hu.2.1, hu.2.2]

/-- **Rule E1:** `if (target.code.length == 0) revert Err(target);` under `WorldRel` and `ErrorAgrees`. -/
theorem stmtOKA_extCodeSizeZeroRevert {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {l : LocalLink} {mod : Compiler.ECM.ExternalCallModule}
    {r t1 t2 t3 errName : String} {targetE : MExpr}
    {decl : ErrorDecl}
    (hBT : mod.byteTransport = some (.extCodeSize r))
    (hMod : (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true)
    (hl : l ∈ S.locals) (hlfb : l.fb32 = false) (hl160 : l.bits = 160)
    (htE : targetE = .param l.m ∨ targetE = .localVar l.m)
    (hfr : ∀ n ∈ S.mnames, n ∉ [r, t1, t2, t3])
    (hErr : ErrorAgrees X errName [160])
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.address])
    (hlen256 : ∀ (d : DenoteState) a, (d.world.accountWorld a).code.length < 2 ^ 256) :
    StmtOKA X A gas ans true cap cap S S true false md
      (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r)
      (extCodeZeroRevertCStmt l.c errName) := fun _ d _ hR =>
  let ⟨res, hc, ho, _⟩ := stmtOKA_extCodeSizeZeroRevert_at hBT hMod hl hlfb hl160 htE hfr hErr hdecl hfields (hlen256 d) hR
  ⟨res, hc, ho⟩

end VeritySolidCore.Direct.Bytes
