import VeritySolidCore.Core.StmtSteps

/-!
# Entry-point step lemmas for SolidCore (`FunctionDef.call?`)

`FunctionDef.call?` builds the entry runtime, evaluates the body tree and folds
it with the empty fail-closed responder `SolI.runWith []`. On a request-free
body (`StmtEvals`) the fold is the identity, and SolidCore's own
`Stmt.eval_fuel_mono` makes the result fuel-stable.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-- The runtime `FunctionDef.evalBodyEntry` runs a body in. -/
def entryRuntime (ctx : Context) (cs : State) (frame : Frame) : Runtime :=
  { state :=
      { cs with
        selfBalance :=
          SolidCore.Solidity.Shared.addWord
            (SolidCore.Solidity.Shared.Account.balanceAt ctx.accountBalances ctx.self)
            ctx.value
        worldMutatedSinceAdoption := true }
    locals := [frame] }

@[simp] theorem entryRuntime_loadSlot (ctx : Context) (cs : State) (frame : Frame) (q : Word) :
    (entryRuntime ctx cs frame).state.loadSlot q = cs.loadSlot q := rfl

@[simp] theorem entryRuntime_loadTransientSlot (ctx : Context) (cs : State) (frame : Frame)
    (q : Word) :
    (entryRuntime ctx cs frame).state.loadTransientSlot q = cs.loadTransientSlot q := rfl

/-- A terminating body gives the call result `callBodyResult`, at every large fuel. -/
theorem call?_of_bodyEvals {table : FunctionTable} {ctx : Context} {fn : FunctionDef}
    {cs : State} {args : List Value} {frame : Frame} {r : Result}
    (hAcc : fn.acceptsValue ctx.value = true) (hFrame : fn.initialFrame? args = some frame)
    (hBody : StmtEvals table ctx (entryRuntime ctx cs frame) fn.body r) :
    ∃ n, ∀ m, n ≤ m → fn.call? m table ctx cs args = some (fn.callBodyResult cs r) := by
  obtain ⟨n, hn⟩ := hBody.mono
  refine ⟨n, fun m hm => ?_⟩
  have h := hn m hm
  simp only [entryRuntime] at h
  simp [FunctionDef.call?, FunctionDef.call, FunctionDef.evalBodyEntry, SolI.runWith,
    Functor.map, Pure.pure, Interaction.pure, Interaction.map, Interaction.bind, hAcc, hFrame, h]

/-- A rejected `msg.value` reverts with empty data, at every fuel. -/
theorem call?_of_rejectValue {table : FunctionTable} {ctx : Context} {fn : FunctionDef}
    {cs : State} {args : List Value} (hAcc : fn.acceptsValue ctx.value = false) (m : Nat) :
    fn.call? m table ctx cs args = some (.reverted cs RevertData.empty) := by
  simp [FunctionDef.call?, FunctionDef.call, FunctionDef.evalBodyEntry, SolI.runWith,
    Functor.map, Pure.pure, Interaction.pure, Interaction.map, Interaction.bind, hAcc,
    FunctionDef.callBodyResult, RevertData.untagFixedBytes]

/-! ## Locals -/

theorem frame_assign_same {f : Frame} {x : String} {v : Value}
    (h : Frame.lookup? f x = some v) : Frame.assign? f x v = some f := by
  induction f with
  | nil => simp [Frame.lookup?] at h
  | cons hd tl ih =>
      obtain ⟨n, v₀⟩ := hd
      by_cases hn : n = x
      · subst hn; simp [Frame.lookup?] at h; subst h; simp [Frame.assign?]
      · simp [Frame.lookup?, hn] at h; simp [Frame.assign?, hn, ih h]

theorem localEnv_assign_same {e : LocalEnv} {x : String} {v : Value}
    (h : LocalEnv.lookup? e x = some v) : LocalEnv.assign? e x v = some e := by
  induction e with
  | nil => simp [LocalEnv.lookup?] at h
  | cons f rest ih =>
      cases hf : Frame.lookup? f x with
      | some v₀ =>
          simp [LocalEnv.lookup?, hf] at h; subst h
          simp [LocalEnv.assign?, frame_assign_same hf]
      | none =>
          simp [LocalEnv.lookup?, hf] at h
          have hfa : Frame.assign? f x v = none := by
            induction f with
            | nil => rfl
            | cons hd tl ihf =>
                obtain ⟨n, v₀⟩ := hd
                by_cases hn : n = x
                · simp [Frame.lookup?, hn] at hf
                · simp [Frame.lookup?, hn] at hf; simp [Frame.assign?, hn, ihf hf]
          simp [LocalEnv.assign?, hfa, ih h]

/-- `x := uintCleanup 256 x` on a word-valued local is a no-op. -/
theorem stmtEvals_selfCleanup {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x : String} {w : Word} (hw : w < 2 ^ 256)
    (hl : rt.lookupLocal? x = some (Value.word w)) :
    StmtEvals table ctx rt
      (Stmt.assign (LValue.var x) (Expr.castOp CastKind.uintCleanup 256 (Expr.var x)))
      (.normal rt) := by
  have h := stmtEvals_assign (table := table) (ctx := ctx) (target := LValue.var x)
    (e := Expr.castOp CastKind.uintCleanup 256 (Expr.var x))
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
    (by simp [LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?, hl])
    (exprEvals_uintCleanup (exprEvals_var_word hl) (uintCleanup_word_of_lt (by decide)
      (by decide) hw))
    (resolve_var (by simp [Runtime.lookupStorageBase?, hl]) hl)
    (write_local_word hl (localEnv_assign_same hl))
  exact h

/-- A one-statement list. -/
theorem stmtListEvals_singleton {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s : Stmt} {r : Result} (h : StmtEvals table ctx rt s r) :
    StmtListEvals table ctx rt [s] r := by
  cases r with
  | normal rt' => exact stmtListEvals_cons_normal h (stmtListEvals_nil table ctx rt')
  | _ => exact stmtListEvals_cons_abrupt h (fun _ h => nomatch h)

/-- Bound `uint256` return values come back unchanged through `callBodyResult`. -/
theorem coerceReturnBindings_word {rt : Runtime} {b : BindingDecl} {w : Word}
    (hb : b.ty = Ty.uint256) :
    coerceReturnBindings [b] rt [Value.word w] = .ok [Value.word w] := by
  simp [coerceReturnBindings, coerceReturnBindings.coerce, hb, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Ty.coerceValue?, solidcore_simps]

theorem collectReturnBindings_word {rt : Runtime} {b : BindingDecl} {w : Word}
    (hb : b.ty = Ty.uint256) (hl : rt.lookupLocal? b.name = some (Value.word w)) :
    collectReturnBindings [b] rt = .ok [Value.word w] := by
  simp [collectReturnBindings, collectReturnBindings.collect, hb, hl,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, Ty.coerceValue?,
    solidcore_simps]

end VeritySolidCore.Core
