import VeritySolidCore.Direct.Bytes.StmtCallRulesA

/-!
# Answerer-relative internal-call rules (`InternalCallBytesA`)

`StmtEvalsA` rules for SolidCore's framed internal calls (`Stmt.internalCall`) and the
`Stmt.captureReturn` wrapper, so internal helpers compose modularly, one lemma per callee:
- Parameter binding: value parameters coerce (`bindArgRef?_word`), `bytes memory` parameters are
  passed by pointer (`bindArgRef?_memoryRef`), and the callee frame is
  `params ++ returnDefaultBindings` (`initialFrame?_of_bindArgsRef`).
- `stmtEvalsA_internalCall`: the general rule (arguments, table lookup, frame, callee body under
  `ans` with `checked := true`, and the result epilogue `internalCallFinish`).
- Epilogue rules for 0, 1, and 2 returned word values (`internalCallFinish_*`,
  `coerceReturnBindingsRef_one`/`_two`, `internalCallAssign_*`), and the reverted/propagated case.
- Convenience per-arity wrappers: `stmtEvalsA_internalCall_void`,
  `stmtEvalsA_internalCall_ret1`, `stmtEvalsA_internalCall_ret2`, and
  `stmtEvalsA_internalCall_revert`.
- `Stmt.captureReturn` rules (`stmtEvalsA_captureReturn_assign`, `_empty`, `_passthrough`).
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-! ## Parameter binding and frame construction -/

/-- A `bytes memory` (or any memory-reference) argument is bound by pointer. -/
theorem bindArgRef?_memoryRef (d : BindingDecl) (id : Nat) :
    d.bindArgRef? (Value.memoryRef id) = some (d.name, Value.memoryRef id) := rfl

/-- A word argument is bound by coercion at the declared type. -/
theorem bindArgRef?_word {d : BindingDecl} {w : Word} {v : Value}
    (hc : d.ty.coerceValue? (Value.word w) = some v) :
    d.bindArgRef? (Value.word w) = some (d.name, v) := by
  simp [BindingDecl.bindArgRef?, BindingDecl.bindArg?, hc]

/-- `bindArgsRef?` on an empty parameter list. -/
theorem bindArgsRef?_nil : BindingDecl.bindArgsRef? [] [] = some [] := rfl

/-- `bindArgsRef?` cons rule. -/
theorem bindArgsRef?_cons {d : BindingDecl} {ds : List BindingDecl} {v : Value}
    {vs : List Value} {b : String × Value} {bs : Frame}
    (hd : d.bindArgRef? v = some b) (hds : BindingDecl.bindArgsRef? ds vs = some bs) :
    BindingDecl.bindArgsRef? (d :: ds) (v :: vs) = some (b :: bs) := by
  simp [BindingDecl.bindArgsRef?, hd, hds]

/-- The callee frame: bound parameters followed by defaulted named returns. -/
theorem initialFrame?_of_bindArgsRef {fn : InternalFunction} {args : List Value} {ps : Frame}
    (h : BindingDecl.bindArgsRef? fn.params args = some ps) :
    fn.initialFrame? args = some (ps ++ fn.returnDefaultBindings) := by
  simp [InternalFunction.initialFrame?, h]

/-- `internalCallEnter?` replaces the caller's locals by the callee frame. -/
theorem internalCallEnter?_of_frame {fn : InternalFunction} {args : List Value} {rt : Runtime}
    {frame : Frame} (h : fn.initialFrame? args = some frame) :
    internalCallEnter? fn args rt = some ({ rt with locals := [frame] }, rt.locals) := by
  simp [internalCallEnter?, h]

/-! ## The general internal-call rule -/

/-- **General `Stmt.internalCall` rule under `ans`**: arguments evaluate (reference-preserving),
    the callee resolves in `table`, its frame builds, its body runs (checked) to `r`, and the
    epilogue `internalCallFinish` maps `r` to the caller's result `res`. -/
theorem stmtEvalsA_internalCall {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {targets : List String} {callee : String} {args : List Expr}
    {argValues : List Value} {fn : InternalFunction} {frame : Frame} {r res : Result}
    (hargs : runAns ans (Expr.evalRefArgList ctx rt args) = .ok (argValues, rt'))
    (hlook : table.lookup? callee = some fn)
    (hframe : fn.initialFrame? argValues = some frame)
    (hbody : StmtEvalsA ans table { ctx with checked := true } { rt' with locals := [frame] }
      fn.body r)
    (hfin : runAns ans (internalCallFinish fn targets rt'.locals r) = .ok res) :
    StmtEvalsA ans table ctx rt (Stmt.internalCall targets callee args) res := by
  obtain ⟨n, hn⟩ := hbody
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.evalRefArgList ctx rt args).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ hargs]
  simp only [hlook, internalCallEnter?_of_frame hframe]
  rw [runAns_bind, hn k (by omega)]
  exact hfin

/-! ## Epilogue: assignment of returned values -/

/-- Statement-position call (no targets): returned values are discarded. -/
theorem internalCallAssign_nil (ans : Answerer) (rt : Runtime) (vs : List Value) :
    runAns ans (internalCallAssign rt [] vs) = .ok (.normal rt) := rfl

/-- Assigning returned values to declared targets. -/
theorem internalCallAssign_ok {ans : Answerer} {rt rt' : Runtime} {targets : List String}
    {vs : List Value} (hne : targets ≠ [])
    (ha : rt.assignNamedValuesRef? targets vs = some rt') :
    runAns ans (internalCallAssign rt targets vs) = .ok (.normal rt') := by
  cases targets with
  | nil => exact absurd rfl hne
  | cons t ts => simp only [internalCallAssign, List.isEmpty_cons, Bool.false_eq_true,
      if_false, ha]; rfl

/-- `coerceReturnBindingsRef` on one word return value. -/
theorem coerceReturnBindingsRef_one {d : BindingDecl} {rt : Runtime} {w : Word} {v : Value}
    (hc : d.ty.coerceValue? (Value.word w) = some v) :
    coerceReturnBindingsRef [d] rt [Value.word w] = .ok [v] := by
  simp only [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefMemoryValueDeep_word]
  simp only [bind, Except.bind, hc]

/-- `coerceReturnBindingsRef` on two word return values. -/
theorem coerceReturnBindingsRef_two {d₁ d₂ : BindingDecl} {rt : Runtime} {w₁ w₂ : Word}
    {v₁ v₂ : Value}
    (hc₁ : d₁.ty.coerceValue? (Value.word w₁) = some v₁)
    (hc₂ : d₂.ty.coerceValue? (Value.word w₂) = some v₂) :
    coerceReturnBindingsRef [d₁, d₂] rt [Value.word w₁, Value.word w₂] = .ok [v₁, v₂] := by
  simp only [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefMemoryValueDeep_word]
  simp only [bind, Except.bind, hc₁, hc₂]

/-- Epilogue for a callee that returns explicit values (`returnValues`, non-empty). -/
theorem internalCallFinish_returned {ans : Answerer} {fn : InternalFunction}
    {targets : List String} {saved : LocalEnv} {r : Runtime} {vs cvs : List Value} {res : Result}
    (hne : vs ≠ [])
    (hc : coerceReturnBindingsRef fn.returns r vs = .ok cvs)
    (ha : runAns ans (internalCallAssign { r with locals := saved } targets cvs) = .ok res) :
    runAns ans (internalCallFinish fn targets saved (.returned r vs)) = .ok res := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v vs' =>
      simp only [internalCallFinish, List.isEmpty_cons, Bool.false_eq_true, if_false, hc]
      exact ha

/-- Epilogue for a callee that falls through (`normal`): named returns are collected. -/
theorem internalCallFinish_normal {ans : Answerer} {fn : InternalFunction}
    {targets : List String} {saved : LocalEnv} {r : Runtime} {cvs : List Value} {res : Result}
    (hc : collectReturnBindingsRef fn.returns r = .ok cvs)
    (ha : runAns ans (internalCallAssign { r with locals := saved } targets cvs) = .ok res) :
    runAns ans (internalCallFinish fn targets saved (.normal r)) = .ok res := by
  simp only [internalCallFinish, hc]
  exact ha

/-- Void callee falling through: with no declared returns nothing is collected. -/
theorem collectReturnBindingsRef_nil (rt : Runtime) :
    collectReturnBindingsRef [] rt = .ok [] := rfl

/-- Epilogue for a reverting callee: the revert propagates unchanged. -/
theorem internalCallFinish_reverted (ans : Answerer) (fn : InternalFunction)
    (targets : List String) (saved : LocalEnv) (r : Runtime) (rd : RevertData) :
    runAns ans (internalCallFinish fn targets saved (.reverted r rd)) = .ok (.reverted r rd) :=
  rfl

/-! ## Per-arity wrappers -/

/-- Void callee (no returns) that falls through, called in statement position. -/
theorem stmtEvalsA_internalCall_void {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' r : Runtime} {callee : String} {args : List Expr} {argValues : List Value}
    {fn : InternalFunction} {frame : Frame}
    (hargs : runAns ans (Expr.evalRefArgList ctx rt args) = .ok (argValues, rt'))
    (hlook : table.lookup? callee = some fn) (hret : fn.returns = [])
    (hframe : fn.initialFrame? argValues = some frame)
    (hbody : StmtEvalsA ans table { ctx with checked := true } { rt' with locals := [frame] }
      fn.body (.normal r)) :
    StmtEvalsA ans table ctx rt (Stmt.internalCall [] callee args)
      (.normal { r with locals := rt'.locals }) := by
  refine stmtEvalsA_internalCall hargs hlook hframe hbody ?_
  apply internalCallFinish_normal (cvs := [])
  · rw [hret]; rfl
  · rfl

/-- Callee returning one word value via `returnValues`, assigned to one target. -/
theorem stmtEvalsA_internalCall_ret1 {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' r rt'' : Runtime} {t callee : String} {args : List Expr} {argValues : List Value}
    {fn : InternalFunction} {frame : Frame} {d : BindingDecl} {w : Word} {v : Value}
    (hargs : runAns ans (Expr.evalRefArgList ctx rt args) = .ok (argValues, rt'))
    (hlook : table.lookup? callee = some fn) (hret : fn.returns = [d])
    (hframe : fn.initialFrame? argValues = some frame)
    (hbody : StmtEvalsA ans table { ctx with checked := true } { rt' with locals := [frame] }
      fn.body (.returned r [Value.word w]))
    (hc : d.ty.coerceValue? (Value.word w) = some v)
    (ha : ({ r with locals := rt'.locals } : Runtime).assignNamedValuesRef? [t] [v] = some rt'') :
    StmtEvalsA ans table ctx rt (Stmt.internalCall [t] callee args) (.normal rt'') := by
  refine stmtEvalsA_internalCall hargs hlook hframe hbody ?_
  refine internalCallFinish_returned (cvs := [v]) (List.cons_ne_nil _ _) ?_ ?_
  · rw [hret]; exact coerceReturnBindingsRef_one hc
  · exact internalCallAssign_ok (List.cons_ne_nil _ _) ha

/-- Callee returning two word values (e.g. `(bool, address)`), assigned to two targets. -/
theorem stmtEvalsA_internalCall_ret2 {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' r rt'' : Runtime} {t₁ t₂ callee : String} {args : List Expr}
    {argValues : List Value} {fn : InternalFunction} {frame : Frame} {d₁ d₂ : BindingDecl}
    {w₁ w₂ : Word} {v₁ v₂ : Value}
    (hargs : runAns ans (Expr.evalRefArgList ctx rt args) = .ok (argValues, rt'))
    (hlook : table.lookup? callee = some fn) (hret : fn.returns = [d₁, d₂])
    (hframe : fn.initialFrame? argValues = some frame)
    (hbody : StmtEvalsA ans table { ctx with checked := true } { rt' with locals := [frame] }
      fn.body (.returned r [Value.word w₁, Value.word w₂]))
    (hc₁ : d₁.ty.coerceValue? (Value.word w₁) = some v₁)
    (hc₂ : d₂.ty.coerceValue? (Value.word w₂) = some v₂)
    (ha : ({ r with locals := rt'.locals } : Runtime).assignNamedValuesRef? [t₁, t₂] [v₁, v₂] =
      some rt'') :
    StmtEvalsA ans table ctx rt (Stmt.internalCall [t₁, t₂] callee args) (.normal rt'') := by
  refine stmtEvalsA_internalCall hargs hlook hframe hbody ?_
  refine internalCallFinish_returned (cvs := [v₁, v₂]) (List.cons_ne_nil _ _) ?_ ?_
  · rw [hret]; exact coerceReturnBindingsRef_two hc₁ hc₂
  · exact internalCallAssign_ok (List.cons_ne_nil _ _) ha

/-- A reverting callee (e.g. an access check raising a custom error) reverts the caller. -/
theorem stmtEvalsA_internalCall_revert {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' r : Runtime} {targets : List String} {callee : String} {args : List Expr}
    {argValues : List Value} {fn : InternalFunction} {frame : Frame} {rd : RevertData}
    (hargs : runAns ans (Expr.evalRefArgList ctx rt args) = .ok (argValues, rt'))
    (hlook : table.lookup? callee = some fn)
    (hframe : fn.initialFrame? argValues = some frame)
    (hbody : StmtEvalsA ans table { ctx with checked := true } { rt' with locals := [frame] }
      fn.body (.reverted r rd)) :
    StmtEvalsA ans table ctx rt (Stmt.internalCall targets callee args) (.reverted r rd) :=
  stmtEvalsA_internalCall hargs hlook hframe hbody (internalCallFinish_reverted _ _ _ _ _ _)

/-! ## `Stmt.captureReturn` -/

/-- `captureReturn` assigning non-empty returned values to non-empty names. -/
theorem stmtEvalsA_captureReturn_assign {ans : Answerer} {table : FunctionTable}
    {ctx : Context} {rt r rt' : Runtime} {names : List String} {body : Stmt} {vs : List Value}
    (hb : StmtEvalsA ans table ctx rt body (.returned r vs))
    (hvs : vs ≠ []) (hns : names ≠ [])
    (ha : r.assignNamedValues? names vs = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn names body) (.normal rt') := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans (Stmt.eval k table ctx rt body >>= _) = _
  rw [runAns_bind, hn k (by omega)]
  have hv : vs.isEmpty = false := by cases vs <;> simp_all
  have hn' : names.isEmpty = false := by cases names <;> simp_all
  simp only [hv, hn', Bool.or_false, Bool.false_eq_true, if_false, ha]
  rfl

/-- `captureReturn` of an empty return (`return;`) continues normally. -/
theorem stmtEvalsA_captureReturn_empty {ans : Answerer} {table : FunctionTable}
    {ctx : Context} {rt r : Runtime} {names : List String} {body : Stmt}
    (hb : StmtEvalsA ans table ctx rt body (.returned r [])) :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn names body) (.normal r) := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans (Stmt.eval k table ctx rt body >>= _) = _
  rw [runAns_bind, hn k (by omega)]
  rfl

/-- `captureReturn` passes through every non-`returned` result (normal, revert, ...). -/
theorem stmtEvalsA_captureReturn_passthrough {ans : Answerer} {table : FunctionTable}
    {ctx : Context} {rt : Runtime} {names : List String} {body : Stmt} {res : Result}
    (hb : StmtEvalsA ans table ctx rt body res) (hres : ∀ r vs, res ≠ .returned r vs) :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn names body) res := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans (Stmt.eval k table ctx rt body >>= _) = _
  rw [runAns_bind, hn k (by omega)]
  cases res with
  | returned r vs => exact absurd rfl (hres r vs)
  | _ => rfl

end VeritySolidCore.Direct.Bytes
