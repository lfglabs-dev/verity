import VeritySolidCore.Core.SimpSet

/-!
# Expression step lemmas for SolidCore's interpreter

SolidCore's expression evaluator `Expr.evalFuel` runs on its own structural fuel
(`Expr.orderFuel e + 1` at the `Expr.eval` entry); running out of it is a
`Panic(0)` revert, not `outOfFuel`, and every sub-expression is evaluated with
the decremented fuel. A compositional statement therefore has to hold for every
fuel above the structural need. The two predicates below say exactly that, and
every lemma in this file is a constructor-wise introduction rule for them:
downstream proofs combine these lemmas and never unfold `Expr.evalFuel`.

Conventions: `ctx` is the SolidCore `Context`, `rt` the `Runtime`. Pure
expressions leave the runtime unchanged; the predicates still carry the output
runtime so that effectful constructs (assignment expressions, calls) fit the
same shape later.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-- `e` evaluates to `(v, rt')` at every expression fuel above its structural need. -/
def ExprEvals (ctx : Context) (rt : Runtime) (e : Expr) (v : Value) (rt' : Runtime) : Prop :=
  ∀ f, Expr.orderFuel e < f → Expr.evalFuel f ctx rt e = pure (v, rt')

/-- `e` reverts with `rd` at every expression fuel above its structural need. -/
def ExprReverts (ctx : Context) (rt : Runtime) (e : Expr) (rd : RevertData) : Prop :=
  ∀ f, Expr.orderFuel e < f →
    Expr.evalFuel f ctx rt e = Interaction.done (.error (.revert rd))

/-- List version of `ExprEvals`, against `Expr.evalListFuel`. -/
def ExprListEvals (ctx : Context) (rt : Runtime) (es : List Expr) (vs : List Value)
    (rt' : Runtime) : Prop :=
  ∀ f, Expr.listEvalFuel es ≤ f → Expr.evalListFuel f ctx rt es = pure (vs, rt')

/-- List version of `ExprReverts`, against `Expr.evalListFuel`. -/
def ExprListReverts (ctx : Context) (rt : Runtime) (es : List Expr) (rd : RevertData) : Prop :=
  ∀ f, Expr.listEvalFuel es ≤ f →
    Expr.evalListFuel f ctx rt es = Interaction.done (.error (.revert rd))

/-! ## Entry points -/

theorem ExprEvals.eval {ctx : Context} {rt rt' : Runtime} {e : Expr} {v : Value}
    (h : ExprEvals ctx rt e v rt') : Expr.eval ctx rt e = pure (v, rt') :=
  h _ (Nat.lt_succ_self _)

theorem ExprReverts.eval {ctx : Context} {rt : Runtime} {e : Expr} {rd : RevertData}
    (h : ExprReverts ctx rt e rd) :
    Expr.eval ctx rt e = Interaction.done (.error (.revert rd)) :=
  h _ (Nat.lt_succ_self _)

theorem ExprListEvals.evalList {ctx : Context} {rt rt' : Runtime} {es : List Expr}
    {vs : List Value} (h : ExprListEvals ctx rt es vs rt') :
    Expr.evalList ctx rt es = pure (vs, rt') :=
  h _ (Nat.le_refl _)

theorem ExprListReverts.evalList {ctx : Context} {rt : Runtime} {es : List Expr}
    {rd : RevertData} (h : ExprListReverts ctx rt es rd) :
    Expr.evalList ctx rt es = Interaction.done (.error (.revert rd)) :=
  h _ (Nat.le_refl _)

/-! ## Leaves -/

theorem exprEvals_word (ctx : Context) (rt : Runtime) (w : Word) :
    ExprEvals ctx rt (Expr.word w) (Value.word (normWord w)) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]

/-- A plain (non-storage-pointer, non-memory) local read. -/
theorem exprEvals_var {ctx : Context} {rt : Runtime} {x : String} {v : Value}
    (hBase : rt.lookupStorageBase? x = none) (hLocal : rt.lookupLocal? x = some v)
    (hDeref : rt.derefMemoryValue v = .ok v) :
    ExprEvals ctx rt (Expr.var x) v rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  simp [hBase, hLocal, hDeref, solidcore_simps]

/-- A word-valued local is not a storage pointer and dereferences to itself. -/
theorem exprEvals_var_word {ctx : Context} {rt : Runtime} {x : String} {w : Word}
    (hLocal : rt.lookupLocal? x = some (Value.word w)) :
    ExprEvals ctx rt (Expr.var x) (Value.word w) rt :=
  exprEvals_var (by simp [Runtime.lookupStorageBase?, hLocal]) hLocal
    (by simp [Runtime.derefMemoryValue])

/-- A `fixedBytes`-valued local is not a storage pointer and dereferences to itself. -/
theorem exprEvals_var_fb {ctx : Context} {rt : Runtime} {x : String} {n : Nat} {w : Word}
    (hLocal : rt.lookupLocal? x = some (Value.fixedBytes n w)) :
    ExprEvals ctx rt (Expr.var x) (Value.fixedBytes n w) rt :=
  exprEvals_var (by simp [Runtime.lookupStorageBase?, hLocal]) hLocal
    (by simp [Runtime.derefMemoryValue])

/-- Whole-field read of a top-level state variable (`StorageReadMode.ref`). -/
theorem exprEvals_storageRef {ctx : Context} {rt : Runtime} {name : String} {v : Value}
    (h : rt.loadStorageField ctx name = .ok v) :
    ExprEvals ctx rt (Expr.storageRead StorageReadMode.ref name []) v rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 :=
    ⟨f - 1, by simp [Expr.orderFuel, Expr.listEvalFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  simp [h, solidcore_simps]

/-! ## Casts and cleanups -/

theorem exprEvals_uintCleanup {ctx : Context} {rt rt' : Runtime} {e : Expr}
    {v v' : Value} {n : Nat}
    (h : ExprEvals ctx rt e v rt') (hc : uintCleanup? ctx.checked n v = .ok v') :
    ExprEvals ctx rt (Expr.castOp CastKind.uintCleanup n e) v' rt' := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, hc, solidcore_simps]

theorem exprReverts_uintCleanup {ctx : Context} {rt rt' : Runtime} {e : Expr}
    {v : Value} {n : Nat} {rd : RevertData}
    (h : ExprEvals ctx rt e v rt') (hc : uintCleanup? ctx.checked n v = .error rd) :
    ExprReverts ctx rt (Expr.castOp CastKind.uintCleanup n e) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, hc, solidcore_simps]

/-- A revert of the operand propagates through any cast. -/
theorem exprReverts_castOp {ctx : Context} {rt : Runtime} {e : Expr} {k : CastKind}
    {n : Nat} {rd : RevertData} (h : ExprReverts ctx rt e rd) :
    ExprReverts ctx rt (Expr.castOp k n e) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, solidcore_simps]

/-- `uintCleanup` is the identity on an in-range word, checked or not. -/
theorem uintCleanup_word_of_lt {checked : Bool} {n w : Nat} (h0 : 0 < n) (hn : n ≤ 256)
    (hw : w < 2 ^ n) :
    uintCleanup? checked n (Value.word w) = .ok (Value.word w) := by
  have hw256 : w < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hn)
  simp [uintCleanup?, uintCast?, Value.forceAbiLazy, Value.asStorageWord?, h0, hn,
    norm_of_lt hw256, hw, Nat.mod_eq_of_lt hw, solidcore_simps]

/-! ## Binary operators (right operand first, then left: SolidCore follows solc) -/

theorem exprEvals_binary {ctx : Context} {rt rt₁ rt₂ : Runtime} {op : BinaryOp}
    {lhs rhs : Expr} {vl vr v : Value}
    (hAnd : ∀ h : op = BinaryOp.boolAnd, False) (hOr : ∀ h : op = BinaryOp.boolOr, False)
    (hr : ExprEvals ctx rt rhs vr rt₁) (hl : ExprEvals ctx rt₁ lhs vl rt₂)
    (ha : BinaryOp.apply ctx.checked op vl vr = .ok v) :
    ExprEvals ctx rt (Expr.binary op lhs rhs) v rt₂ := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hgl : Expr.orderFuel lhs < g := by simp [Expr.orderFuel] at hf; omega
  have hgr : Expr.orderFuel rhs < g := by simp [Expr.orderFuel] at hf; omega
  cases op <;> first
    | exact absurd rfl hAnd
    | exact absurd rfl hOr
    | (rw [Expr.evalFuel] <;> simp [hr g hgr, hl g hgl, ha, solidcore_simps])

theorem exprReverts_binary {ctx : Context} {rt rt₁ rt₂ : Runtime} {op : BinaryOp}
    {lhs rhs : Expr} {vl vr : Value} {rd : RevertData}
    (hAnd : ∀ h : op = BinaryOp.boolAnd, False) (hOr : ∀ h : op = BinaryOp.boolOr, False)
    (hr : ExprEvals ctx rt rhs vr rt₁) (hl : ExprEvals ctx rt₁ lhs vl rt₂)
    (ha : BinaryOp.apply ctx.checked op vl vr = .error rd) :
    ExprReverts ctx rt (Expr.binary op lhs rhs) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hgl : Expr.orderFuel lhs < g := by simp [Expr.orderFuel] at hf; omega
  have hgr : Expr.orderFuel rhs < g := by simp [Expr.orderFuel] at hf; omega
  cases op <;> first
    | exact absurd rfl hAnd
    | exact absurd rfl hOr
    | (rw [Expr.evalFuel] <;> simp [hr g hgr, hl g hgl, ha, solidcore_simps])

/-- 256-bit addition of two in-range words that does not overflow (checked or not). -/
theorem binaryApply_add_word {checked : Bool} {a b : Nat} (hab : a + b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.add (Value.word a) (Value.word b) =
      .ok (Value.word (a + b)) := by
  have ha : a < 2 ^ 256 := by omega
  have hb : b < 2 ^ 256 := by omega
  rw [pow256_eq] at ha hb hab
  have hn : ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936
      ≤ a + b) := by omega
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedAdd,
    norm_of_lt ha, norm_of_lt hb, wordModulus, wordModulus_eq, hn, addWord_eq,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, solidcore_simps]

/-- Unchecked 256-bit addition of two in-range words wraps. -/
theorem binaryApply_add_word_unchecked {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply false BinaryOp.add (Value.word a) (Value.word b) =
      .ok (Value.word ((a + b) % 2 ^ 256)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedAdd,
    norm_of_lt ha, norm_of_lt hb, addWord_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    solidcore_simps]

/-- Checked 256-bit addition that overflows reverts with `Panic(0x11)`. -/
theorem binaryApply_add_word_overflow {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hab : 2 ^ 256 ≤ a + b) :
    BinaryOp.apply true BinaryOp.add (Value.word a) (Value.word b) =
      .error RevertData.overflow := by
  have ha' := ha; have hb' := hb
  rw [pow256_eq] at ha' hb' hab
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedAdd,
    norm_of_lt ha, norm_of_lt hb, wordModulus, wordModulus_eq, hab, solidcore_simps]

/-- Unsigned 256-bit `>` of two in-range words. -/
theorem binaryApply_gt_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.gt (Value.word a) (Value.word b) =
      .ok (Value.word (if b < a then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, gtWord_eq ha hb,
    norm_of_lt ha, norm_of_lt hb, solidcore_simps]

/-! ## Lists -/

theorem exprListEvals_nil (ctx : Context) (rt : Runtime) :
    ExprListEvals ctx rt [] [] rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
  rw [Expr.evalListFuel]

theorem listEvalFuel_pos (es : List Expr) : 1 ≤ Expr.listEvalFuel es := by
  cases es <;> simp [Expr.listEvalFuel]

theorem exprListEvals_cons {ctx : Context} {rt rt₁ rt₂ : Runtime} {e : Expr}
    {es : List Expr} {v : Value} {vs : List Value}
    (h : ExprEvals ctx rt e v rt₁) (hs : ExprListEvals ctx rt₁ es vs rt₂) :
    ExprListEvals ctx rt (e :: es) (v :: vs) rt₂ := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
  have hpos := listEvalFuel_pos es
  have hg : Expr.orderFuel e < g := by simp [Expr.listEvalFuel] at hf; omega
  have hgs : Expr.listEvalFuel es ≤ g := by simp [Expr.listEvalFuel] at hf; omega
  rw [Expr.evalListFuel]
  simp [h g hg, hs g hgs, solidcore_simps]

/-- A list whose head reverts reverts (lists evaluate left to right). -/
theorem exprListReverts_head {ctx : Context} {rt : Runtime} {e : Expr} {es : List Expr}
    {rd : RevertData} (h : ExprReverts ctx rt e rd) :
    ExprListReverts ctx rt (e :: es) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
  have hpos := listEvalFuel_pos es
  have hg : Expr.orderFuel e < g := by simp [Expr.listEvalFuel] at hf; omega
  rw [Expr.evalListFuel]
  simp [h g hg, solidcore_simps]

/-- A list whose head evaluates and whose tail reverts reverts. -/
theorem exprListReverts_cons {ctx : Context} {rt rt₁ : Runtime} {e : Expr} {es : List Expr}
    {v : Value} {rd : RevertData}
    (h : ExprEvals ctx rt e v rt₁) (hs : ExprListReverts ctx rt₁ es rd) :
    ExprListReverts ctx rt (e :: es) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
  have hpos := listEvalFuel_pos es
  have hg : Expr.orderFuel e < g := by simp [Expr.listEvalFuel] at hf; omega
  have hgs : Expr.listEvalFuel es ≤ g := by simp [Expr.listEvalFuel] at hf; omega
  rw [Expr.evalListFuel]
  simp [h g hg, hs g hgs, solidcore_simps]

end VeritySolidCore.Core
