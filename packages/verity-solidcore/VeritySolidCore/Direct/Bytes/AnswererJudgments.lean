import VeritySolidCore.Direct.Bytes.ScMemory
import VeritySolidCore.Direct.Relations

/-!
# Answerer-relative SolidCore judgments (`AnswererJudgments`)

Extends SolidCore's pure `ExprEvals`/`StmtEvals`/`StmtListEvals` judgments to answerer-relative
judgments `ExprEvalsA`/`StmtEvalsA`/`StmtListEvalsA` folded against an `Answerer`:
- Pure-to-answerer lifts (`exprEvals_to_A`, `stmtEvals_to_A`, `stmtListEvals_to_A`).
- Container rules (`skip`, `nil`, `cons_normal`, `cons_abrupt`, `block`, `ifElse`, `varDecl`,
  `assignTuple`).
- Low-level call expression rules (`exprEvalsA_lowLevel_staticcall`, `exprEvalsA_lowLevel_call`).
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (Query ExternalRequest)

/-! ## Answerer-relative judgments -/

/-- Answerer-relative expression evaluation: for all sufficient expression fuel, folding the
    interaction tree with `ans` yields `.ok (v, rt')`. -/
def ExprEvalsA (ans : Answerer) (ctx : Context) (rt : Runtime) (e : Expr)
    (v : Value) (rt' : Runtime) : Prop :=
  ∀ f, Expr.orderFuel e < f → runAns ans (Expr.evalFuel f ctx rt e) = .ok (v, rt')

/-- Answerer-relative statement evaluation with built-in fuel stability. -/
def StmtEvalsA (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime)
    (s : Stmt) (r : Result) : Prop :=
  ∃ n, ∀ m, n ≤ m → runAns ans (Stmt.eval m table ctx rt s) = .ok r

/-- Answerer-relative statement-list evaluation with built-in fuel stability. -/
def StmtListEvalsA (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime)
    (ss : List Stmt) (r : Result) : Prop :=
  ∃ n, ∀ m, n ≤ m → runAns ans (Stmt.evalList m table ctx rt ss) = .ok r

/-- Evaluating `Expr.eval` under `ans` from `ExprEvalsA`. -/
theorem ExprEvalsA.eval {ans : Answerer} {ctx : Context} {rt rt' : Runtime} {e : Expr} {v : Value}
    (h : ExprEvalsA ans ctx rt e v rt') :
    runAns ans (Expr.eval ctx rt e) = .ok (v, rt') :=
  h (Expr.orderFuel e + 1) (Nat.lt_succ_self _)

/-- `runAns` on `SolI.caught` when the inner tree succeeds under `ans`. -/
theorem runAns_caught_ok {α : Type} (ans : Answerer) (t : SolI α) (a : α)
    (h : runAns ans t = .ok a) :
    runAns ans t.caught = .ok (.ok a) := by
  induction t with
  | done r =>
      cases r with
      | ok x => simp [runAns] at h; subst h; rfl
      | error e => simp [runAns] at h
  | request q k ih =>
      simp only [runAns] at h
      exact ih (ans q) h

/-- `runAns` on `SolI.caught` when the inner tree reverts under `ans`. -/
theorem runAns_caught_revert {α : Type} (ans : Answerer) (t : SolI α) (rd : RevertData)
    (h : runAns ans t = .error (.revert rd)) :
    runAns ans t.caught = .ok (.error rd) := by
  induction t with
  | done r =>
      cases r with
      | ok x => simp [runAns] at h
      | error e =>
          simp [runAns] at h
          subst h; rfl
  | request q k ih =>
      simp only [runAns] at h
      exact ih (ans q) h

/-! ## Lifts from pure judgments -/

/-- Every pure `ExprEvals` lifts to `ExprEvalsA` for any answerer `ans`. -/
theorem exprEvals_to_A (ans : Answerer) {ctx : Context} {rt rt' : Runtime} {e : Expr} {v : Value}
    (h : ExprEvals ctx rt e v rt') : ExprEvalsA ans ctx rt e v rt' := by
  intro f hf
  rw [h f hf]; rfl

/-- Every pure `StmtEvals` lifts to `StmtEvalsA` for any answerer `ans`. -/
theorem stmtEvals_to_A (ans : Answerer) {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s : Stmt} {r : Result} (h : StmtEvals table ctx rt s r) :
    StmtEvalsA ans table ctx rt s r := by
  obtain ⟨n, hn⟩ := h.mono
  exact ⟨n, fun m hm => by rw [hn m hm]; rfl⟩

/-- Every pure `StmtListEvals` lifts to `StmtListEvalsA` for any answerer `ans`. -/
theorem stmtListEvals_to_A (ans : Answerer) {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ss : List Stmt} {r : Result} (h : StmtListEvals table ctx rt ss r) :
    StmtListEvalsA ans table ctx rt ss r := by
  obtain ⟨n, hn⟩ := h.mono
  exact ⟨n, fun m hm => by rw [hn m hm]; rfl⟩

/-! ## Container rules -/

/-- `Stmt.skip` evaluates normally under any answerer. -/
theorem stmtEvalsA_skip (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtEvalsA ans table ctx rt Stmt.skip (.normal rt) :=
  stmtEvals_to_A ans (stmtEvals_skip table ctx rt)

/-- Empty statement list evaluates normally under any answerer. -/
theorem stmtListEvalsA_nil (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtListEvalsA ans table ctx rt [] (.normal rt) :=
  stmtListEvals_to_A ans (stmtListEvals_nil table ctx rt)

/-- Sequencing a normal head statement with a tail list under `ans`. -/
theorem stmtListEvalsA_cons_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {s : Stmt} {ss : List Stmt} {r : Result}
    (h : StmtEvalsA ans table ctx rt s (.normal rt₁))
    (hs : StmtListEvalsA ans table ctx rt₁ ss r) :
    StmtListEvalsA ans table ctx rt (s :: ss) r := by
  obtain ⟨n₁, h₁⟩ := h
  obtain ⟨n₂, h₂⟩ := hs
  refine ⟨max n₁ n₂, fun m hm => ?_⟩
  rw [Stmt.evalList, runAns_bind, h₁ m (le_trans (Nat.le_max_left _ _) hm)]
  exact h₂ m (le_trans (Nat.le_max_right _ _) hm)

/-- An abrupt (non-`normal`) head statement ends the statement list under `ans`. -/
theorem stmtListEvalsA_cons_abrupt {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {s : Stmt} {ss : List Stmt} {r : Result}
    (h : StmtEvalsA ans table ctx rt s r) (hr : ∀ rt', r ≠ .normal rt') :
    StmtListEvalsA ans table ctx rt (s :: ss) r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun m hm => ?_⟩
  rw [Stmt.evalList, runAns_bind, hn m hm]
  cases r with
  | normal rt' => exact absurd rfl (hr rt')
  | _ => rfl

/-- Block container rule under `ans` (handles both normal and abrupt results). -/
theorem stmtEvalsA_block {ans : Answerer} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {body : List Stmt} {r : Result}
    (h : StmtListEvalsA ans table ctx rt.pushScope body r) :
    StmtEvalsA ans table ctx rt (Stmt.block body) (r.mapRuntime Runtime.popScope) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans (Stmt.evalList k table ctx rt.pushScope body >>= fun res =>
    pure (res.mapRuntime Runtime.popScope)) = _
  rw [runAns_bind, hn k (by omega)]
  rfl

/-- Conditional true branch under `ans` (allows effectful/call condition via `ExprEvalsA`). -/
theorem stmtEvalsA_ifElse_true {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {c : Expr} {v : Value} {w : Word} {t e : Stmt} {r : Result}
    (hc : ExprEvalsA ans ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = true)
    (hb : StmtEvalsA ans table ctx rt₁ t r) :
    StmtEvalsA ans table ctx rt (Stmt.ifElse c t e) r := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.eval ctx rt c).caught >>= fun res => _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ hc.eval]
  simp only [hw, ht, ite_true]
  exact hn k (by omega)

/-- Conditional false branch under `ans` (allows effectful/call condition via `ExprEvalsA`). -/
theorem stmtEvalsA_ifElse_false {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {c : Expr} {v : Value} {w : Word} {t e : Stmt} {r : Result}
    (hc : ExprEvalsA ans ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = false)
    (hb : StmtEvalsA ans table ctx rt₁ e r) :
    StmtEvalsA ans table ctx rt (Stmt.ifElse c t e) r := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.eval ctx rt c).caught >>= fun res => _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ hc.eval]
  simp only [hw, ht, Bool.false_eq_true, ite_false]
  exact hn k (by omega)

/-- `Stmt.varDecl` without initializer under `ans`. -/
theorem stmtEvalsA_varDecl_none (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (rt : Runtime) (ty : Ty) (name : String) :
    StmtEvalsA ans table ctx rt (Stmt.varDecl ty name none)
      (.normal (rt.declareLocal name ty.defaultValue)) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; rfl

/-- `Stmt.varDecl` with an `ExprEvalsA` initializer (covers both pure and call expressions). -/
theorem stmtEvalsA_varDecl_some {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {ty : Ty} {name : String} {e : Expr} {v coerced : Value}
    (he : ExprEvalsA ans ctx rt e v rt₁) (hc : ty.coerceValue? v = some coerced) :
    StmtEvalsA ans table ctx rt (Stmt.varDecl ty name (some e))
      (.normal (rt₁.declareLocal name coerced)) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.eval ctx rt e).caught >>= fun res => _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ he.eval]
  simp only [hc]; rfl

/-- `Stmt.assignTuple` for a non-`Expr.tuple` RHS (e.g., `lowLevelCall` or `abiDecode`)
    evaluating to `Value.tuple vs` under `ans`. -/
theorem stmtEvalsA_assignTuple {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ : Runtime} {targets : List (Option LValue)} {e : Expr} {vs : List Value}
    (hnot : ∀ cs, e ≠ Expr.tuple cs)
    (he : ExprEvalsA ans ctx rt e (Value.tuple vs) rt₁)
    (hw : runAns ans (LValues.writeTupleWithRuntime ctx rt₁ targets vs) = .ok rt₂) :
    StmtEvalsA ans table ctx rt (Stmt.assignTuple targets e) (.normal rt₂) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  cases e with
  | tuple cs => exact absurd rfl (hnot cs)
  | _ =>
      change runAns ans ((Expr.eval ctx rt _).caught >>= fun res => _) = _
      rw [runAns_bind, runAns_caught_ok ans _ _ he.eval]
      change runAns ans ((LValues.writeTupleWithRuntime ctx rt₁ targets vs).caught >>= fun res => _) = _
      rw [runAns_bind, runAns_caught_ok ans _ _ hw]
      rfl

/-! ## Low-level call expression rules under `ans` -/

/-- The SolidCore query emitted by a value-less `staticcall` or `call` without a gas option. -/
def scCallQuery (ctx : Context) (rt : Runtime)
    (kind : SolidCore.Solidity.Shared.Call.ExternalCallKind) (a : Word) (cd : List Byte) : Query :=
  Query.external (snapshotWorld ctx rt.state)
    (ExternalRequest.call (buildCallRequest ctx kind a cd 0 none))

/-- Answerer-relative expression rule for `Expr.lowLevelCall .staticcall` (value 0, no gas). -/
theorem exprEvalsA_lowLevel_staticcall (ans : Answerer) (ctx : Context) (rt : Runtime)
    {tE cE : Expr} {a : Word} {cv : Value} {cd : List Byte}
    (hT : ExprEvals ctx rt tE (Value.word a) rt) (hC : ExprEvals ctx rt cE cv rt)
    (hcd : cv.asBytes? = some cd) :
    let resp := ans (scCallQuery ctx rt .staticcall (normWord a) cd)
    ExprEvalsA ans ctx rt
      (Expr.lowLevelCall .staticcall tE cE (Expr.word 0) none false)
      (Value.tuple [Value.word (boolWord resp.success),
        Value.bytes (byteArrayToBytes resp.returnData)])
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall
          (normWord a) cd 0 none))) := by
  dsimp only
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  have ht := hT g (by omega)
  have hc := hC g (by omega)
  have h0 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel]; omega)
  rw [Expr.evalFuel]
  simp only [ht, solidcore_simps]
  have hk : (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall ==
      SolidCore.Solidity.Shared.Call.ExternalCallKind.call) = false := by decide
  rw [show Expr.evalFuel g ctx rt (Expr.word 0) = _ from h0]
  simp only [Value.expectWord, liftM]
  change runAns ans (Expr.evalFuel g ctx rt cE >>= fun d => _) = _
  rw [hc]
  change runAns ans (match cv.asBytes? with | some y => _ | none => _) = _
  rw [hcd]
  simp only [hk, Bool.not_false, Bool.or_true, if_true, emitLowLevelCall]
  rfl

/-- Answerer-relative expression rule for `Expr.lowLevelCall .call` (value 0, no gas,
    non-self-dispatched). -/
theorem exprEvalsA_lowLevel_call (ans : Answerer) (ctx : Context) (rt : Runtime)
    {tE cE : Expr} {a : Word} {cv : Value} {cd : List Byte}
    (hT : ExprEvals ctx rt tE (Value.word a) rt) (hC : ExprEvals ctx rt cE cv rt)
    (hcd : cv.asBytes? = some cd)
    (hns : ctx.selfDispatch? = none ∨ wordEq (normWord a) ctx.self = false) :
    let resp := ans (scCallQuery ctx rt .call (normWord a) cd)
    ExprEvalsA ans ctx rt
      (Expr.lowLevelCall .call tE cE (Expr.word 0) none false)
      (Value.tuple [Value.word (boolWord resp.success),
        Value.bytes (byteArrayToBytes resp.returnData)])
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (ExternalInteraction.lowLevelCall (decodeCallResponse resp .call
          (normWord a) cd 0 none))) := by
  dsimp only
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  have ht := hT g (by omega)
  have hc := hC g (by omega)
  have h0 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel]; omega)
  rw [Expr.evalFuel]
  simp only [ht, solidcore_simps]
  rw [show Expr.evalFuel g ctx rt (Expr.word 0) = _ from h0]
  simp only [Value.expectWord, liftM]
  change runAns ans (Expr.evalFuel g ctx rt cE >>= fun d => _) = _
  rw [hc]
  change runAns ans (match cv.asBytes? with | some y => _ | none => _) = _
  rw [hcd]
  have hsd : selfDispatchCall ctx rt.state .call (normWord a) cd 0 none =
      emitLowLevelCall ctx rt.state .call (normWord a) cd 0 none := by
    unfold selfDispatchCall
    rcases hns with h | h <;> simp [h]
  have hk : (LowLevelCallKind.call ==
      SolidCore.Solidity.Shared.Call.ExternalCallKind.call) = true := by decide
  have h0n : SolidCore.Solidity.Shared.norm (normWord 0) = 0 := by decide
  by_cases hcstr : ctx.construction = true
  · simp only [hcstr, Bool.true_or, ite_true, emitLowLevelCall, h0n]; rfl
  · simp only [hcstr, Bool.false_or, hk, Bool.not_true, Bool.false_eq_true, ite_false, h0n]
    rw [show selfDispatchCall ctx rt.state .call (SolidCore.Solidity.Shared.norm a) cd 0 none =
        emitLowLevelCall ctx rt.state .call (SolidCore.Solidity.Shared.norm a) cd 0 none from hsd]
    simp only [emitLowLevelCall]; rfl

end VeritySolidCore.Direct.Bytes
