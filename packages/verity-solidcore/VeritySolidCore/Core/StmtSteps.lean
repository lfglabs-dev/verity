import VeritySolidCore.Core.ExprSteps
import SolidCore.Solidity.FuelMonotonicity

/-!
# Statement step lemmas for SolidCore's interpreter

`Stmt.eval` is the only fuel-indexed evaluator of SolidCore (one unit per
statement nesting level and per internal call). A statement fact is stated as
"there is a fuel at which the tree is the leaf `pure r`" (`StmtEvals`); SolidCore's
own `Stmt.eval_fuel_mono` (`FuelMonotonicity.lean`) then lifts it to every larger
fuel, because a `pure` leaf has no reachable `outOfFuel`. That lift is what makes
sequencing compositional: the two halves of a sequence are proved at their own
fuels and combined at the maximum.

Every lemma here is an introduction rule for `StmtEvals`/`StmtListEvals`, with
the sub-computations it needs as hypotheses (expression results as `ExprEvals`,
lvalue resolution and storage writes as explicit equations), so downstream
proofs never unfold `Stmt.eval`.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-- Statement `s` terminates (no external request on the path) with result `r`
    at some fuel. -/
def StmtEvals (table : FunctionTable) (ctx : Context) (rt : Runtime) (s : Stmt)
    (r : Result) : Prop :=
  ∃ n, Stmt.eval n table ctx rt s = pure r

/-- List version of `StmtEvals`. -/
def StmtListEvals (table : FunctionTable) (ctx : Context) (rt : Runtime) (ss : List Stmt)
    (r : Result) : Prop :=
  ∃ n, Stmt.evalList n table ctx rt ss = pure r

theorem noFuelStop_pure {α : Type} (x : α) : SolI.NoFuelStop (pure x : SolI α) :=
  Interaction.AllDone.done (by simp)

/-- Fuel monotonicity, specialised to a terminal leaf (uses `Stmt.eval_fuel_mono`). -/
theorem StmtEvals.mono {table : FunctionTable} {ctx : Context} {rt : Runtime} {s : Stmt}
    {r : Result} (h : StmtEvals table ctx rt s r) :
    ∃ n, ∀ m, n ≤ m → Stmt.eval m table ctx rt s = pure r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun m hm => ?_⟩
  rw [Stmt.eval_fuel_mono hm (by rw [hn]; exact noFuelStop_pure r), hn]

/-- Fuel monotonicity for lists (uses `Stmt.evalList_fuel_mono`). -/
theorem StmtListEvals.mono {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ss : List Stmt} {r : Result} (h : StmtListEvals table ctx rt ss r) :
    ∃ n, ∀ m, n ≤ m → Stmt.evalList m table ctx rt ss = pure r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun m hm => ?_⟩
  rw [Stmt.evalList_fuel_mono hm (by rw [hn]; exact noFuelStop_pure r), hn]

/-! ## Sequencing -/

theorem stmtListEvals_nil (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtListEvals table ctx rt [] (.normal rt) :=
  ⟨0, by rw [Stmt.evalList]⟩

theorem stmtListEvals_cons_normal {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {s : Stmt} {ss : List Stmt} {r : Result}
    (h : StmtEvals table ctx rt s (.normal rt₁)) (hs : StmtListEvals table ctx rt₁ ss r) :
    StmtListEvals table ctx rt (s :: ss) r := by
  obtain ⟨n₁, h₁⟩ := h.mono
  obtain ⟨n₂, h₂⟩ := hs.mono
  refine ⟨max n₁ n₂, ?_⟩
  rw [Stmt.evalList, h₁ _ (Nat.le_max_left _ _)]
  exact h₂ _ (Nat.le_max_right _ _)

/-- An abrupt (non-`normal`) result of the head statement ends the list. -/
theorem stmtListEvals_cons_abrupt {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s : Stmt} {ss : List Stmt} {r : Result}
    (h : StmtEvals table ctx rt s r) (hr : ∀ rt', r ≠ .normal rt') :
    StmtListEvals table ctx rt (s :: ss) r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [Stmt.evalList, hn]
  cases r with
  | normal rt' => exact absurd rfl (hr rt')
  | _ => rfl

theorem stmtEvals_skip (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtEvals table ctx rt Stmt.skip (.normal rt) :=
  ⟨1, by rw [Stmt.eval]⟩

theorem stmtEvals_block {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {body : List Stmt} {r : Result}
    (h : StmtListEvals table ctx rt.pushScope body r) :
    StmtEvals table ctx rt (Stmt.block body) (r.mapRuntime Runtime.popScope) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Stmt.eval]; simp [hn, solidcore_simps]⟩

/-! ## Branching -/

theorem stmtEvals_ifElse_true {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : Expr} {v : Value} {w : Word} {t e : Stmt} {r : Result}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = true)
    (hb : StmtEvals table ctx rt₁ t r) :
    StmtEvals table ctx rt (Stmt.ifElse c t e) r := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨n + 1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, hn, solidcore_simps]⟩

theorem stmtEvals_ifElse_false {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : Expr} {v : Value} {w : Word} {t e : Stmt} {r : Result}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = false)
    (hb : StmtEvals table ctx rt₁ e r) :
    StmtEvals table ctx rt (Stmt.ifElse c t e) r := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨n + 1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, hn, solidcore_simps]⟩

theorem stmtEvals_ifElse_cond_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {c : Expr} {t e : Stmt} {rd : RevertData}
    (hc : ExprReverts ctx rt c rd) :
    StmtEvals table ctx rt (Stmt.ifElse c t e) (.reverted rt rd) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, solidcore_simps]⟩

/-! ## Custom-error revert -/

theorem stmtEvals_revert_custom {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {name : String} {args : List Expr} {vs vs' vs'' : List Value} {decl : ErrorDecl}
    (hArgs : ExprListEvals ctx rt args vs rt₁)
    (hMat : rt₁.materializeForValueUseList ctx vs = .ok vs')
    (hDecl : ctx.errorDecl? name = some decl)
    (hCoerce : Ty.coerceTupleValues? decl.fields vs' = some vs'') :
    StmtEvals table ctx rt (Stmt.revert name args)
      (.reverted rt₁ (RevertData.custom name vs'')) :=
  ⟨1, by rw [Stmt.eval]; simp [hArgs.evalList, hMat, hDecl, hCoerce, solidcore_simps]⟩

/-! ## `require(cond, E(args))` and `assert(cond)`

SolidCore's `requireCustom` evaluates `cond`, then the arguments, then tests
`cond` (solc 0.8.35's order, legacy and via-IR). -/

theorem stmtEvals_requireCustom_true {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ : Runtime} {c : Expr} {v : Value} {w : Word} {name : String}
    {args : List Expr} {vs : List Value}
    (hc : ExprEvals ctx rt c v rt₁) (hArgs : ExprListEvals ctx rt₁ args vs rt₂)
    (hw : v.expectWord = .ok w) (ht : wordTruthy w = true) :
    StmtEvals table ctx rt (Stmt.requireCustom c name args) (.normal rt₂) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hArgs.evalList, hw, ht, solidcore_simps]⟩

theorem stmtEvals_requireCustom_false {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ : Runtime} {c : Expr} {v : Value} {w : Word} {name : String}
    {args : List Expr} {vs vs' : List Value}
    (hc : ExprEvals ctx rt c v rt₁) (hArgs : ExprListEvals ctx rt₁ args vs rt₂)
    (hw : v.expectWord = .ok w) (ht : wordTruthy w = false)
    (hMat : rt₂.materializeForValueUseList ctx vs = .ok vs') :
    StmtEvals table ctx rt (Stmt.requireCustom c name args)
      (.reverted rt₂ (RevertData.custom name vs')) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hArgs.evalList, hw, ht, hMat, solidcore_simps]⟩

theorem stmtEvals_requireCustom_cond_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {c : Expr} {name : String} {args : List Expr} {rd : RevertData}
    (hc : ExprReverts ctx rt c rd) :
    StmtEvals table ctx rt (Stmt.requireCustom c name args) (.reverted rt rd) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, solidcore_simps]⟩

/-- An argument that reverts makes the whole `require` revert, even when the
    condition holds. -/
theorem stmtEvals_requireCustom_args_revert {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {c : Expr} {v : Value} {name : String} {args : List Expr}
    {rd : RevertData}
    (hc : ExprEvals ctx rt c v rt₁) (hArgs : ExprListReverts ctx rt₁ args rd) :
    StmtEvals table ctx rt (Stmt.requireCustom c name args) (.reverted rt₁ rd) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hArgs.evalList, solidcore_simps]⟩

theorem stmtEvals_assert_true {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : Expr} {v : Value} {w : Word}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = true) :
    StmtEvals table ctx rt (Stmt.assertStmt c) (.normal rt₁) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, solidcore_simps]⟩

theorem stmtEvals_assert_false {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : Expr} {v : Value} {w : Word}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = false) :
    StmtEvals table ctx rt (Stmt.assertStmt c) (.reverted rt₁ RevertData.assertFailure) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, solidcore_simps]⟩

theorem stmtEvals_assert_cond_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {c : Expr} {rd : RevertData}
    (hc : ExprReverts ctx rt c rd) :
    StmtEvals table ctx rt (Stmt.assertStmt c) (.reverted rt rd) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, solidcore_simps]⟩

/-- Value-use materialisation leaves plain words unchanged. -/
theorem materializeForValueUseList_words (ctx : Context) (rt : Runtime) (ws : List Word) :
    rt.materializeForValueUseList ctx (ws.map Value.word) = .ok (ws.map Value.word) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse,
        Runtime.materializeForValueUseFuel, ih, solidcore_simps]

/-! ## Return -/

/-- `ExprReturnListEvals`: `Expr.evalReturnListFuel` at every fuel above the list length. -/
def ExprReturnListEvals (ctx : Context) (rt : Runtime) (es : List Expr) (vs : List Value)
    (rt' : Runtime) : Prop :=
  ∀ f, es.length < f → Expr.evalReturnListFuel f ctx rt es = pure (vs, rt')

theorem exprReturnListEvals_nil (ctx : Context) (rt : Runtime) :
    ExprReturnListEvals ctx rt [] [] rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
  rw [Expr.evalReturnListFuel]

/-- A returned expression that is not a bare memory-reference local is evaluated
    by `Expr.eval`. -/
theorem exprReturnListEvals_cons {ctx : Context} {rt rt₁ rt₂ : Runtime} {e : Expr}
    {es : List Expr} {v : Value} {vs : List Value}
    (hVar : ∀ x, e = Expr.var x → rt.lookupMemoryRef? x = none)
    (h : ExprEvals ctx rt e v rt₁) (hs : ExprReturnListEvals ctx rt₁ es vs rt₂) :
    ExprReturnListEvals ctx rt (e :: es) (v :: vs) rt₂ := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
  have hg : es.length < g := by simp at hf; omega
  have hRet : Expr.evalReturnValue ctx rt e = pure (v, rt₁) := by
    cases e with
    | var x => simp [Expr.evalReturnValue, hVar x rfl, h.eval]
    | _ => exact h.eval
  rw [Expr.evalReturnListFuel]
  simp [hRet, hs g hg, solidcore_simps]

theorem length_lt_listEvalFuel (es : List Expr) : es.length < Expr.listEvalFuel es := by
  induction es with
  | nil => simp [Expr.listEvalFuel]
  | cons e es ih => simp [Expr.listEvalFuel]; omega

theorem stmtEvals_returnValues {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {es : List Expr} {vs : List Value} (h : ExprReturnListEvals ctx rt es vs rt₁) :
    StmtEvals table ctx rt (Stmt.returnValues es) (.returned rt₁ vs) := by
  have hl : Expr.evalReturnList ctx rt es = pure (vs, rt₁) :=
    h _ (length_lt_listEvalFuel es)
  exact ⟨1, by rw [Stmt.eval]; simp [hl, solidcore_simps]⟩

/-! ## Assignment -/

/-- Plain assignment whose right-hand side is neither a bare local nor a storage
    read (so neither the local-alias fast path nor the storage deep-copy path
    applies), to a target that does not want a memory reference. -/
theorem stmtEvals_assign {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {target : LValue} {e : Expr} {v : Value}
    {res : ResolvedLValue}
    (hVar : ∀ x, e ≠ Expr.var x) (hStor : ∀ m n i, e ≠ Expr.storageRead m n i)
    (hRef : target.wantsMemoryRefRhs rt = false)
    (hRhs : ExprEvals ctx rt e v rt₁)
    (hRes : target.resolveWithRuntime ctx rt₁ = pure (res, rt₂))
    (hW : res.write ctx rt₂ v = .ok rt₃) :
    StmtEvals table ctx rt (Stmt.assign target e) (.normal rt₃) := by
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  cases target <;> cases e <;>
    first
    | exact absurd rfl (hVar _)
    | exact absurd rfl (hStor _ _ _)
    | simp [hRef, hRhs.eval, hRes, hW, solidcore_simps]

/-- `x := e` where `e` reverts: the statement reverts with the same data. -/
theorem stmtEvals_assign_rhs_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {target : LValue} {e : Expr} {rd : RevertData}
    (hVar : ∀ x, e ≠ Expr.var x) (hStor : ∀ m n i, e ≠ Expr.storageRead m n i)
    (hRef : target.wantsMemoryRefRhs rt = false)
    (hRhs : ExprReverts ctx rt e rd) :
    StmtEvals table ctx rt (Stmt.assign target e) (.reverted rt rd) := by
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  cases target <;> cases e <;>
    first
    | exact absurd rfl (hVar _)
    | exact absurd rfl (hStor _ _ _)
    | simp [hRef, hRhs.eval, solidcore_simps]

theorem resolve_var {ctx : Context} {rt : Runtime} {x : String} {v : Value}
    (hBase : rt.lookupStorageBase? x = none) (hLocal : rt.lookupLocal? x = some v) :
    (LValue.var x).resolveWithRuntime ctx rt = pure (ResolvedLValue.local x, rt) := by
  simp only [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.orderFuel]
  rw [Expr.resolveLValueFuel]
  simp [hBase, hLocal, solidcore_simps]

theorem resolve_storage (ctx : Context) (rt : Runtime) (name : String) :
    (LValue.storage name).resolveWithRuntime ctx rt =
      pure (ResolvedLValue.storageField name, rt) := by
  simp only [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.storage,
    Expr.orderFuel, Expr.listEvalFuel]
  rw [Expr.resolveLValueFuel]

/-- Writing a word into a word-valued local. -/
theorem write_local_word {ctx : Context} {rt : Runtime} {x : String} {w₀ w : Word}
    {locals' : LocalEnv}
    (hLocal : rt.lookupLocal? x = some (Value.word w₀))
    (hAssign : LocalEnv.assign? rt.locals x (Value.word w) = some locals') :
    (ResolvedLValue.local x).write ctx rt (Value.word w) = .ok { rt with locals := locals' } := by
  simp [ResolvedLValue.write, Runtime.assignLocal?, hLocal, Value.coerceLike?, hAssign]

/-- A word is stored as it is. -/
@[simp] theorem storageMaterializedValue_word (rt : Runtime) (w : Word) :
    rt.storageMaterializedValue (Value.word w) = .ok (Value.word w) := by
  simp [Runtime.storageMaterializedValue, Value.abiLazyCount, Runtime.derefMemoryValueWithFuel]

/-- Writing a word into an unpacked, non-transient `uint256` scalar state variable. -/
theorem write_storage_scalar_uint256 {ctx : Context} {rt : Runtime} {name : String}
    {field : StorageField} {w : Word}
    (hField : ctx.storageField? name = some field)
    (hLayout : field.layout? = some (StorageLayout.scalar Ty.uint256))
    (hw : w < 2 ^ 256) :
    (ResolvedLValue.storageField name).write ctx rt (Value.word w) =
      .ok { rt with state := rt.state.storeFieldWord field w } := by
  simp [ResolvedLValue.write, Runtime.storeStorageFieldWithDeepClear, hField, hLayout,
    Runtime.storeStorageField, storageMaterializedValue_word, coerceStorageWordAs, Value.forceAbiLazy,
    Value.asStorageWord?, Runtime.derefMemoryValueWithFuel, Ty.coerceValue?,
    solidcore_simps]
  simp [norm_of_lt hw]

end VeritySolidCore.Core
