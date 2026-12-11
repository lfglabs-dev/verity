import VeritySolidCore.Direct.StorageRules

/-!
# SolidCore facts about writes through storage pointers

`$.m[k] = v` resolves the l-value to the pointer's slot path (`PathResolves`, the same
relation a read uses), then stores the word at the resolved slot. A compound assignment
`$.m[k] += v` evaluates the right-hand side, resolves the l-value, reads it, applies the
operator, cleans up and writes (solc's order).
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

theorem resolveWithRuntime_path {ctx : Context} {rt : Runtime} {lv : LValue} {cp : Expr}
    {root : Word} {rl : StorageLayout} {idxs : List Value} (hlv : lv.toExpr = cp)
    (hp : PathResolves ctx rt cp root rl idxs) :
    lv.resolveWithRuntime ctx rt = pure (ResolvedLValue.storageSlotPath root rl idxs, rt) := by
  rw [LValue.resolveWithRuntime, hlv, Expr.resolveLValue]
  exact hp _ (Nat.le_succ _)

/-- A whole-word `uint256` layout: a top-level scalar, or a full-slot struct member. -/
def WholeWord (l : StorageLayout) : Prop :=
  l = .scalar .uint256 ∨ l = .packedScalar 0 32 false .uint256

theorem wordReplace_full {c v : Nat} (hc : c < 2 ^ 256) (hv : v < 2 ^ 256) :
    wordReplaceBitRange 0 256 c v = v := by
  simp [wordReplaceBitRange, SolidCore.Solidity.Shared.norm, wordModulus_eq]
  exact hv

theorem write_path_scalar {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v : Word} {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hv : v < 2 ^ 256) (hcur : rt.state.loadSlot s < 2 ^ 256) :
    (ResolvedLValue.storageSlotPath root rl idxs).write ctx rt (Value.word v) =
      .ok { rt with state := rt.state.storeSlot s v } := by
  rcases hw with rfl | rfl
  all_goals simp [ResolvedLValue.write, Runtime.storeStorageBasePathWithDeepClear,
    storageMaterializedValue_word, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
    norm_of_lt hv, wordReplace_full hcur hv, solidcore_simps]

theorem write_path_scalar_nosign {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v : Word} {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hv : v < 2 ^ 256) (hcur : rt.state.loadSlot s < 2 ^ 256) :
    rt.storeStorageBasePathWithDeepClear ctx (.slot root rl) idxs (Value.word v) false =
      .ok { rt with state := rt.state.storeSlot s v } := by
  rcases hw with rfl | rfl
  all_goals simp [Runtime.storeStorageBasePathWithDeepClear,
    storageMaterializedValue_word, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
    norm_of_lt hv, wordReplace_full hcur hv, solidcore_simps]

theorem load_wholeWord {st : State} {s : Word} {lay : StorageLayout} (hw : WholeWord lay)
    (hraw : st.loadSlot s < 2 ^ 256) :
    st.loadStorageLayoutAt s lay = .ok (Value.word (st.loadSlot s)) := by
  rcases hw with rfl | rfl
  · have h := VeritySolidCore.Direct.loadStorageLayoutAt_scalar_lane (cty := Ty.uint256)
      (bytes := 32) (Or.inl ⟨rfl, rfl⟩) hraw
    simp only [laneOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, Nat.mod_eq_of_lt hraw]
  · rw [loadStorageLayoutAt_packed (by decide) (by decide) hraw]
    simp [laneOf, Ty.storageValueFromWord?]
    exact hraw

theorem read_path_scalar {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s : Word} {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hraw : rt.state.loadSlot s < 2 ^ 256) :
    (ResolvedLValue.storageSlotPath root rl idxs).read ctx rt =
      .ok (Value.word (rt.state.loadSlot s)) := by
  have h := load_wholeWord (st := rt.state) hw hraw
  simp [ResolvedLValue.read, ResolvedLValue.readRaw, loadStorageBasePath_slot hres, h,
    Runtime.derefMemoryValue, solidcore_simps]

/-- A path rooted at a storage pointer does not want a memory reference. -/
theorem wantsMemoryRef_index {rt : Runtime} {lb : LValue} {i : Expr} {h : String}
    {base : StorageBase} (hp : PtrPath h lb.toExpr) (hb : rt.lookupStorageBase? h = some base) :
    (LValue.index lb i).wantsMemoryRefRhs rt = false := by
  simp [LValue.wantsMemoryRefRhs, hp.hasStorageRoot_false, hp.hasStorageRefRoot hb]

/-- `lb[i] = e` when `lb[i]` resolves to a storage slot path: works for any RHS `e`
    (including `Expr.var x`), given both `write` and `storeStorageBasePathWithDeepClear (signExtend := false)`. -/
theorem stmtEvals_assign_slotPath {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {lb : LValue} {i e : Expr} {v : Value}
    {root : Word} {rl : StorageLayout} {idxs : List Value}
    (hRef : (LValue.index lb i).wantsMemoryRefRhs rt = false)
    (hRhs : ExprEvals ctx rt e v rt₁)
    (hRes : (LValue.index lb i).resolveWithRuntime ctx rt₁ =
      pure (ResolvedLValue.storageSlotPath root rl idxs, rt₂))
    (hW : (ResolvedLValue.storageSlotPath root rl idxs).write ctx rt₂ v = .ok rt₃)
    (hW' : rt₂.storeStorageBasePathWithDeepClear ctx (.slot root rl) idxs v false = .ok rt₃) :
    StmtEvals table ctx rt (Stmt.assign (.index lb i) e) (.normal rt₃) := by
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  cases e <;>
    simp [hRef, hRhs.eval, hRes, hW, hW', ResolvedLValue.asStoragePath?, solidcore_simps]

/-- `lb[i] = e` where `e` reverts: works for any RHS `e`. -/
theorem stmtEvals_assign_slotPath_rhs_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {lb : LValue} {i e : Expr} {rd : RevertData}
    (hRef : (LValue.index lb i).wantsMemoryRefRhs rt = false)
    (hRhs : ExprReverts ctx rt e rd) :
    StmtEvals table ctx rt (Stmt.assign (.index lb i) e) (.reverted rt rd) := by
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  cases e <;> simp [hRef, hRhs.eval, solidcore_simps]

/-- The compound `+=` of a word at a storage path, as an expression statement. -/
def compoundAdd (target rhs : Expr) : Stmt :=
  .exprStmt (.assignment (some .add) (some (ValueCleanup.uint 256)) target rhs)

theorem uintCleanup_256 {checked : Bool} {w : Nat} (hw : w < 2 ^ 256) :
    (ValueCleanup.uint 256).apply checked (Value.word w) = .ok (Value.word w) := by
  simp only [ValueCleanup.apply]; exact uintCleanup_word_of_lt (by decide) (le_refl _) hw

theorem eval_assignment_eq (ctx : Context) (rt : Runtime) (target rhs : Expr) :
    Expr.eval ctx rt (.assignment (some .add) (some (ValueCleanup.uint 256)) target rhs) =
      Expr.evalFuel (Expr.orderFuel target + Expr.orderFuel rhs + 1 + 1) ctx rt
        (.assignment (some .add) (some (ValueCleanup.uint 256)) target rhs) := by
  simp [Expr.eval, Expr.orderFuel]

/-- **`path += v`**, no overflow. -/
theorem stmtEvals_compoundAdd {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {target rhs : Expr} {root : Word} {rl : StorageLayout} {idxs : List Value} {s v : Word}
    (hr : ExprEvals ctx rt rhs (Value.word v) rt) (hp : PathResolves ctx rt target root rl idxs)
    {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hraw : rt.state.loadSlot s < 2 ^ 256) (hsum : rt.state.loadSlot s + v < 2 ^ 256) :
    StmtEvals table ctx rt (compoundAdd target rhs)
      (.normal { rt with state := rt.state.storeSlot s (rt.state.loadSlot s + v) }) := by
  refine ⟨1, ?_⟩
  simp only [compoundAdd, Stmt.eval]
  rw [eval_assignment_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
    hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), read_path_scalar hw hres hraw,
    binaryApply_add_word hsum, uintCleanup_256 hsum, write_path_scalar hw hres hsum hraw,
    solidcore_simps]

/-- **`path += v`** overflowing: `Panic(0x11)`. -/
theorem stmtEvals_compoundAdd_overflow {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {target rhs : Expr} {root : Word} {rl : StorageLayout} {idxs : List Value} {s v : Word}
    (hr : ExprEvals ctx rt rhs (Value.word v) rt) (hp : PathResolves ctx rt target root rl idxs)
    {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hraw : rt.state.loadSlot s < 2 ^ 256) (hv : v < 2 ^ 256) (hchk : ctx.checked = true)
    (hov : 2 ^ 256 ≤ rt.state.loadSlot s + v) :
    StmtEvals table ctx rt (compoundAdd target rhs) (.reverted rt RevertData.overflow) := by
  refine ⟨1, ?_⟩
  simp only [compoundAdd, Stmt.eval]
  rw [eval_assignment_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
    hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), read_path_scalar hw hres hraw,
    hchk,
    binaryApply_add_word_overflow hraw hv hov, solidcore_simps]

/-- `path += v` whose right-hand side reverts. -/
theorem stmtEvals_compoundAdd_rhs_reverts {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {target rhs : Expr} {rd : RevertData} (hr : ExprReverts ctx rt rhs rd) :
    StmtEvals table ctx rt (compoundAdd target rhs) (.reverted rt rd) := by
  refine ⟨1, ?_⟩
  simp only [compoundAdd, Stmt.eval]
  rw [eval_assignment_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), solidcore_simps]

end VeritySolidCore.Core
