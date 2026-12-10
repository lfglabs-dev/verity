import VeritySolidCore.Direct.CoreExtra

/-!
# SolidCore facts about local variables

Declarations (`varDecl`), assignments to locals, and lookups after them.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

theorem frame_lookup_assign {f f' : Frame} {x : String} {v : Value}
    (h : Frame.assign? f x v = some f') :
    Frame.lookup? f' x = some v ∧ ∀ c, c ≠ x → Frame.lookup? f' c = Frame.lookup? f c := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at h
  | cons p f ih =>
      obtain ⟨n, w⟩ := p
      simp only [Frame.assign?] at h
      split at h
      · rename_i hn
        cases h
        subst hn
        exact ⟨by simp [Frame.lookup?], fun c hc => by simp [Frame.lookup?, Ne.symm hc]⟩
      · rename_i hn
        split at h
        · rename_i g hg
          cases h
          obtain ⟨h1, h2⟩ := ih hg
          refine ⟨by simp [Frame.lookup?, hn, h1], fun c hc => ?_⟩
          simp only [Frame.lookup?]
          split
          · rfl
          · exact h2 c hc
        · cases h

theorem frame_assign_none_of_lookup {f : Frame} {x : String} {v : Value}
    (h : Frame.lookup? f x = none) : Frame.assign? f x v = none := by
  induction f with
  | nil => rfl
  | cons p f ih =>
      obtain ⟨n, w⟩ := p
      simp only [Frame.lookup?] at h
      split at h
      · cases h
      · rename_i hn
        simp [Frame.assign?, hn, ih h]

theorem frame_assign_some_of_lookup {f : Frame} {x : String} {v w : Value}
    (h : Frame.lookup? f x = some w) : ∃ f', Frame.assign? f x v = some f' := by
  induction f with
  | nil => simp [Frame.lookup?] at h
  | cons p f ih =>
      obtain ⟨n, u⟩ := p
      simp only [Frame.lookup?] at h
      by_cases hn : n = x
      · exact ⟨(n, v) :: f, by simp [Frame.assign?, hn]⟩
      · rw [if_neg hn] at h
        obtain ⟨f', hf⟩ := ih h
        exact ⟨(n, u) :: f', by simp [Frame.assign?, hn, hf]⟩

/-- Assigning a declared local: it exists, and only that name changes. -/
theorem localEnv_assign {L : LocalEnv} {x : String} {v w : Value}
    (h : LocalEnv.lookup? L x = some w) :
    ∃ L', LocalEnv.assign? L x v = some L' ∧ LocalEnv.lookup? L' x = some v ∧
      ∀ c, c ≠ x → LocalEnv.lookup? L' c = LocalEnv.lookup? L c := by
  induction L with
  | nil => simp [LocalEnv.lookup?] at h
  | cons f L ih =>
      cases hf : Frame.lookup? f x with
      | some u =>
          obtain ⟨f', hf'⟩ := frame_assign_some_of_lookup (v := v) hf
          obtain ⟨h1, h2⟩ := frame_lookup_assign hf'
          refine ⟨f' :: L, by simp [LocalEnv.assign?, hf'], by simp [LocalEnv.lookup?, h1],
            fun c hc => ?_⟩
          simp only [LocalEnv.lookup?, h2 c hc]
      | none =>
          simp only [LocalEnv.lookup?, hf] at h
          obtain ⟨L', hL, h1, h2⟩ := ih h
          refine ⟨f :: L', by simp [LocalEnv.assign?, frame_assign_none_of_lookup hf, hL],
            by simp [LocalEnv.lookup?, hf, h1], fun c hc => ?_⟩
          simp only [LocalEnv.lookup?]
          split
          · rfl
          · exact h2 c hc

theorem lookup_declare_ne {L : LocalEnv} {x c : String} {v : Value} (hc : c ≠ x) :
    LocalEnv.lookup? (LocalEnv.declare L x v) c = LocalEnv.lookup? L c := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, Ne.symm hc]

theorem lookup_declare_eq (L : LocalEnv) (x : String) (v : Value) :
    LocalEnv.lookup? (LocalEnv.declare L x v) x = some v := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]

/-- `T x;` (no initialiser). -/
theorem stmtEvals_varDecl_none (table : FunctionTable) (ctx : Context) (rt : Runtime) (ty : Ty)
    (x : String) :
    StmtEvals table ctx rt (Stmt.varDecl ty x none) (.normal (rt.declareLocal x ty.defaultValue)) :=
  ⟨1, by simp [Stmt.eval, solidcore_simps]⟩

/-- `T x = e;` -/
theorem stmtEvals_varDecl_some {table : FunctionTable} {ctx : Context} {rt : Runtime} {ty : Ty}
    {x : String} {e : Expr} {v v' : Value} (he : ExprEvals ctx rt e v rt)
    (hc : ty.coerceValue? v = some v') :
    StmtEvals table ctx rt (Stmt.varDecl ty x (some e)) (.normal (rt.declareLocal x v')) :=
  ⟨1, by simp [Stmt.eval, he.eval, hc, solidcore_simps]⟩

theorem stmtEvals_varDecl_reverts {table : FunctionTable} {ctx : Context} {rt : Runtime} {ty : Ty}
    {x : String} {e : Expr} {rd : RevertData} (he : ExprReverts ctx rt e rd) :
    StmtEvals table ctx rt (Stmt.varDecl ty x (some e)) (.reverted rt rd) :=
  ⟨1, by simp [Stmt.eval, he.eval, solidcore_simps]⟩

theorem lookupStorageBase_word {rt : Runtime} {x : String} {w : Word}
    (h : rt.lookupLocal? x = some (Value.word w)) : rt.lookupStorageBase? x = none := by
  simp [Runtime.lookupStorageBase?, h]

theorem lookupMemoryRef_word {rt : Runtime} {x : String} {w : Word}
    (h : rt.lookupLocal? x = some (Value.word w)) : rt.lookupMemoryRef? x = none := by
  simp [Runtime.lookupMemoryRef?, h]

/-- `x = y;` between word locals. -/
theorem stmtEvals_assign_var_var {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x y : String} {w0 w : Word} {L' : LocalEnv} (hx : rt.lookupLocal? x = some (Value.word w0))
    (hy : rt.lookupLocal? y = some (Value.word w))
    (hL : LocalEnv.assign? rt.locals x (Value.word w) = some L') :
    StmtEvals table ctx rt (Stmt.assign (LValue.var x) (Expr.var y))
      (.normal { rt with locals := L' }) := by
  have hev := (exprEvals_var_word (ctx := ctx) hy).eval
  have hres := resolve_var (ctx := ctx) (lookupStorageBase_word hx) hx
  have hw := write_local_word (ctx := ctx) hx hL
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  simp [lookupMemoryRef_word hx, lookupMemoryRef_word hy, LValue.wantsMemoryRefRhs,
    lookupStorageBase_word hy, hev, hres, hw, solidcore_simps]

/-- `x = e;` for a word local and a non-variable, non-storage right-hand side. -/
theorem stmtEvals_assign_local {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x : String} {e : Expr} {w0 w : Word} {L' : LocalEnv}
    (hVar : ∀ y, e ≠ Expr.var y) (hStor : ∀ m n i, e ≠ Expr.storageRead m n i)
    (hx : rt.lookupLocal? x = some (Value.word w0)) (he : ExprEvals ctx rt e (Value.word w) rt)
    (hL : LocalEnv.assign? rt.locals x (Value.word w) = some L') :
    StmtEvals table ctx rt (Stmt.assign (LValue.var x) e) (.normal { rt with locals := L' }) :=
  stmtEvals_assign hVar hStor (by simp [LValue.wantsMemoryRefRhs, lookupMemoryRef_word hx]) he
    (resolve_var (lookupStorageBase_word hx) hx) (write_local_word hx hL)

theorem stmtEvals_assign_local_reverts {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x : String} {e : Expr} {w0 : Word} {rd : RevertData}
    (hVar : ∀ y, e ≠ Expr.var y) (hStor : ∀ m n i, e ≠ Expr.storageRead m n i)
    (hx : rt.lookupLocal? x = some (Value.word w0)) (he : ExprReverts ctx rt e rd) :
    StmtEvals table ctx rt (Stmt.assign (LValue.var x) e) (.reverted rt rd) :=
  stmtEvals_assign_rhs_reverts hVar hStor
    (by simp [LValue.wantsMemoryRefRhs, lookupMemoryRef_word hx]) he

/-- `msg.sender`. -/
theorem exprEvals_caller (ctx : Context) (rt : Runtime) :
    ExprEvals ctx rt Expr.caller (Value.word ctx.sender) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]

theorem exprEvals_self (ctx : Context) (rt : Runtime) :
    ExprEvals ctx rt Expr.self (Value.word ctx.self) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]

theorem exprEvals_blockTimestamp (ctx : Context) (rt : Runtime)
    (hlt : ctx.blockEnv.timestamp < 2 ^ 256) :
    ExprEvals ctx rt (Expr.env EnvWord.blockTimestamp) (Value.word ctx.blockEnv.timestamp) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hm : ctx.blockEnv.timestamp % SolidCore.Solidity.Shared.wordModulus = ctx.blockEnv.timestamp := by
    rw [wordModulus_eq]; exact Nat.mod_eq_of_lt hlt
  simp [EnvWord.eval, SolidCore.Solidity.Shared.Block.BlockEnv.evalWord,
    SolidCore.Solidity.Shared.norm, hm, solidcore_simps]
  intro h; cases h

end VeritySolidCore.Core
