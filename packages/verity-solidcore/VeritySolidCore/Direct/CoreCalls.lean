import VeritySolidCore.Direct.CoreLocals

/-!
# SolidCore facts about internal calls

`captureReturn ts (internalCall ts g [var a₁, …])`: the arguments are word locals, the callee
`g` is looked up in the function table, its frame binds the parameters (word types) and
defaults the returns, its body runs in a fresh local environment with checked arithmetic,
and `internalCallFinish` restores the caller's locals and writes the returned words into the
targets.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

/-- The arguments are word locals. -/
def ArgWords (rt : Runtime) : List String → List Word → Prop
  | [], [] => True
  | x :: xs, w :: ws => rt.lookupLocal? x = some (Value.word w) ∧ ArgWords rt xs ws
  | _, _ => False

theorem evalRefArg_word {ctx : Context} {rt : Runtime} {x : String} {w : Word}
    (h : rt.lookupLocal? x = some (Value.word w)) :
    Expr.evalRefArg ctx rt (Expr.var x) = pure (Value.word w, rt) := by
  simp only [Expr.evalRefArg, lookupStorageBase_word h, lookupMemoryRef_word h]
  exact (exprEvals_var_word h).eval

theorem evalRefArg_fb {ctx : Context} {rt : Runtime} {x : String} {n : Nat} {w : Word}
    (h : rt.lookupLocal? x = some (Value.fixedBytes n w)) :
    Expr.evalRefArg ctx rt (Expr.var x) = pure (Value.fixedBytes n w, rt) := by
  simp only [Expr.evalRefArg, show rt.lookupStorageBase? x = none by simp [Runtime.lookupStorageBase?, h],
    show rt.lookupMemoryRef? x = none by simp [Runtime.lookupMemoryRef?, h]]
  exact (exprEvals_var_fb h).eval

theorem evalRefArgListFuel_words {ctx : Context} {rt : Runtime} :
    ∀ {xs : List String} {ws : List Word} (f : Nat), xs.length < f → ArgWords rt xs ws →
      Expr.evalRefArgListFuel f ctx rt (xs.map Expr.var) = pure (ws.map Value.word, rt)
  | [], [], f + 1, _, _ => by simp [Expr.evalRefArgListFuel]
  | x :: xs, w :: ws, f + 1, hf, ⟨hx, hs⟩ => by
      have ih := evalRefArgListFuel_words (ctx := ctx) (xs := xs) (ws := ws) f (by simp at hf; omega) hs
      rw [List.map_cons, Expr.evalRefArgListFuel, evalRefArg_word hx]
      simp [ih, solidcore_simps]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

theorem listEvalFuel_map_var (xs : List String) :
    xs.length < Expr.listEvalFuel (xs.map Expr.var) := by
  have := length_lt_listEvalFuel (xs.map Expr.var)
  simpa using this

theorem evalRefArgList_words {ctx : Context} {rt : Runtime} {xs : List String} {ws : List Word}
    (h : ArgWords rt xs ws) :
    Expr.evalRefArgList ctx rt (xs.map Expr.var) = pure (ws.map Value.word, rt) :=
  evalRefArgListFuel_words _ (listEvalFuel_map_var xs) h

/-- The argument locals evaluate, reference-preserving, to these values (words, or the
    storage pointers locals hold). -/
def ArgVals (ctx : Context) (rt : Runtime) : List String → List Value → Prop
  | [], [] => True
  | x :: xs, v :: vs => Expr.evalRefArg ctx rt (Expr.var x) = pure (v, rt) ∧ ArgVals ctx rt xs vs
  | _, _ => False

theorem evalRefArgListFuel_vals {ctx : Context} {rt : Runtime} :
    ∀ {xs : List String} {vs : List Value} (f : Nat), xs.length < f → ArgVals ctx rt xs vs →
      Expr.evalRefArgListFuel f ctx rt (xs.map Expr.var) = pure (vs, rt)
  | [], [], f + 1, _, _ => by simp [Expr.evalRefArgListFuel]
  | x :: xs, v :: vs, f + 1, hf, ⟨hx, hs⟩ => by
      have ih := evalRefArgListFuel_vals (ctx := ctx) (xs := xs) (vs := vs) f
        (by simp at hf; omega) hs
      rw [List.map_cons, Expr.evalRefArgListFuel, hx]
      simp [ih, solidcore_simps]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

theorem evalRefArgList_vals {ctx : Context} {rt : Runtime} {xs : List String} {vs : List Value}
    (h : ArgVals ctx rt xs vs) :
    Expr.evalRefArgList ctx rt (xs.map Expr.var) = pure (vs, rt) :=
  evalRefArgListFuel_vals _ (listEvalFuel_map_var xs) h

/-- A local holding a storage pointer passes the pointer itself. -/
theorem evalRefArg_slot {ctx : Context} {rt : Runtime} {x : String} {s : Word}
    {lay : StorageLayout} (h : rt.lookupStorageBase? x = some (StorageBase.slot s lay)) :
    Expr.evalRefArg ctx rt (Expr.var x) = pure (Value.storageSlotRef s lay, rt) := by
  simp [Expr.evalRefArg, h, StorageBase.toRefValue]

/-- Word parameters bind to their words. -/
def WordDecls : List BindingDecl → Prop
  | [] => True
  | b :: bs => (b.ty = Ty.uint256 ∨ b.ty = Ty.address) ∧ WordDecls bs

theorem coerce_word_of {ty : Ty} (h : ty = Ty.uint256 ∨ ty = Ty.address) (w : Word) :
    ty.coerceValue? (Value.word w) = some (Value.word w) := by
  rcases h with rfl | rfl <;> rfl

theorem bindArgsRef_words : ∀ {ps : List BindingDecl} {ws : List Word}, WordDecls ps →
    ps.length = ws.length →
    BindingDecl.bindArgsRef? ps (ws.map Value.word) = some ((ps.zip ws).map fun p => (p.1.name, Value.word p.2))
  | [], [], _, _ => rfl
  | p :: ps, w :: ws, ⟨hp, hps⟩, hl => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
        coerce_word_of hp, bindArgsRef_words hps hl]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- Parameters whose types keep the argument words: word types, and `bool` at a word below 2
    (SolidCore's `bool` coercion keeps `0`/`1`). -/
def ParamsFit : List BindingDecl → List Word → Prop
  | [], [] => True
  | p :: ps, w :: ws => ((p.ty = Ty.uint256 ∨ p.ty = Ty.address) ∨ (p.ty = Ty.bool ∧ w < 2)) ∧
      ParamsFit ps ws
  | _, _ => False

theorem coerce_fit {ty : Ty} {w : Nat}
    (h : (ty = Ty.uint256 ∨ ty = Ty.address) ∨ (ty = Ty.bool ∧ w < 2)) :
    ty.coerceValue? (Value.word w) = some (Value.word w) := by
  rcases h with h | ⟨rfl, hw⟩
  · exact coerce_word_of h w
  · have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl <;> rfl

theorem bindArgsRef_fit : ∀ {ps : List BindingDecl} {ws : List Word}, ParamsFit ps ws →
    BindingDecl.bindArgsRef? ps (ws.map Value.word) =
      some ((ps.zip ws).map fun p => (p.1.name, Value.word p.2))
  | [], [], _ => rfl
  | p :: ps, w :: ws, ⟨hp, hps⟩ => by
      simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
        coerce_fit hp, bindArgsRef_fit hps]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **A framed internal call** at the statement level. -/
theorem stmtEvals_internalCall {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ts : List String} {g : String} {as : List Expr} {vals : List Value} {G : InternalFunction}
    {frame : Frame} {r res : Result}
    (hargs : Expr.evalRefArgList ctx rt as = pure (vals, rt)) (hg : table.lookup? g = some G)
    (hframe : G.initialFrame? vals = some frame)
    (hbody : StmtEvals table { ctx with checked := true } { rt with locals := [frame] } G.body r)
    (hfin : internalCallFinish G ts rt.locals r = pure res) :
    StmtEvals table ctx rt (Stmt.internalCall ts g as) res := by
  obtain ⟨n, hn⟩ := hbody.mono
  refine ⟨n + 1, ?_⟩
  rw [Stmt.eval]
  simp [hargs, hg, internalCallEnter?, hframe, hn n (Nat.le_refl _), hfin, solidcore_simps]

/-- `captureReturn` around a call that does not `return` at the caller's level. -/
theorem stmtEvals_captureReturn {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {ts : List String} {s : Stmt} {r : Result} (h : StmtEvals table ctx rt s r)
    (hr : ∀ rt' vs, r ≠ .returned rt' vs) :
    StmtEvals table ctx rt (Stmt.captureReturn ts s) r := by
  obtain ⟨n, hn⟩ := h.mono
  refine ⟨n + 1, ?_⟩
  rw [Stmt.eval]
  simp only [hn n (Nat.le_refl _)]
  cases r with
  | returned rt' vs => exact absurd rfl (hr rt' vs)
  | _ => simp [solidcore_simps]

/-! ## Finishing a call -/

theorem finish_reverted (G : InternalFunction) (ts : List String) (L : LocalEnv) (r : Runtime)
    (rd : RevertData) :
    internalCallFinish G ts L (.reverted r rd) = pure (.reverted r rd) := rfl

/-- A void callee that falls through, its result discarded. -/
theorem finish_normal_void {G : InternalFunction} (hG : G.returns = []) (L : LocalEnv)
    (r : Runtime) : internalCallFinish G [] L (.normal r) = pure (.normal { r with locals := L }) := by
  simp [internalCallFinish, hG, collectReturnBindingsRef, collectReturnBindingsRef.collect,
    internalCallAssign]

/-- A void callee that returns (`return;`), its result discarded. -/
theorem finish_returned_void {G : InternalFunction} (hG : G.returns = []) (L : LocalEnv)
    (r : Runtime) :
    internalCallFinish G [] L (.returned r []) = pure (.normal { r with locals := L }) := by
  simp [internalCallFinish, hG, collectReturnBindingsRef, collectReturnBindingsRef.collect,
    internalCallAssign]

theorem derefDeep_word (r : Runtime) (w : Word) :
    r.derefMemoryValueDeep (Value.word w) = .ok (Value.word w) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

/-- A callee returning one word into the target local `t`. -/
theorem finish_returned_one {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) {L L' : LocalEnv} {r : Runtime} {t : String}
    {w0 w : Word} (ht : LocalEnv.lookup? L t = some (Value.word w0))
    (hL : LocalEnv.assign? L t (Value.word w) = some L') :
    internalCallFinish G [t] L (.returned r [Value.word w]) =
      pure (.normal { r with locals := L' }) := by
  rcases hb with hb | hb <;>
  simp [internalCallFinish, hG, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_word, hb, internalCallAssign, Runtime.assignNamedValuesRef?,
    Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, ht, hL,
    Value.coerceLike?, Ty.coerceValue?, solidcore_simps]

/-- A word-returning callee whose value the caller discards. -/
theorem finish_returned_discard {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) (L : LocalEnv) (r : Runtime) (w : Word) :
    internalCallFinish G [] L (.returned r [Value.word w]) =
      pure (.normal { r with locals := L }) := by
  rcases hb with hb | hb <;>
  simp [internalCallFinish, hG, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    derefDeep_word, hb, internalCallAssign, Ty.coerceValue?, solidcore_simps]

/-- The callee runs with checked arithmetic; at a checked call site that is the caller's
    context. -/
theorem ctx_checked_eq {ctx : Context} (h : ctx.checked = true) : { ctx with checked := true } = ctx := by
  cases ctx; simp_all

end VeritySolidCore.Core
