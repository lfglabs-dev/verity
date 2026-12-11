import VeritySolidCore.Core.StmtSteps

/-!
# Storage-pointer step lemmas for SolidCore's interpreter

A storage pointer bound to a constant slot (the ERC-7201 idiom, `docs/assembly-idioms.md`
of `solidity-lean`) is the runtime value `Value.storageSlotRef slot layout`. Reads through
it are `Expr.index` chains rooted at the pointer local: struct members are `Expr.word k`
ordinals, mapping keys are value expressions. SolidCore evaluates such a chain by resolving
it to `ResolvedLValue.storageSlotPath slot layout indexes` (`Expr.resolveLValueFuel`) and
then walking `State.resolveStoragePathSlot` from the captured slot.

* `PtrPath h e`: `e` is an index chain rooted at the local `h`.
* `PathResolves`: the resolution of a chain at every fuel above its structural need.
* `exprEvals_ptrPathRead`: a chain with at least one index reads the value the layout
  walk ends at.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-- `e` is an index chain rooted at the local `h`. -/
inductive PtrPath (h : String) : Expr → Prop
  | var : PtrPath h (Expr.var h)
  | index {b i : Expr} (hb : PtrPath h b) : PtrPath h (Expr.index b i)

theorem PtrPath.hasStorageRoot_false {h : String} {e : Expr} (p : PtrPath h e) :
    e.hasStorageRoot = false := by
  induction p with
  | var => rfl
  | index _ ih => simpa [Expr.hasStorageRoot] using ih

theorem PtrPath.hasStorageRefRoot {h : String} {e : Expr} (p : PtrPath h e) {rt : Runtime}
    {base : StorageBase} (hb : rt.lookupStorageBase? h = some base) :
    e.hasStorageRefRoot rt = true := by
  induction p with
  | var => simp [Expr.hasStorageRefRoot, hb]
  | index _ ih => simpa [Expr.hasStorageRefRoot] using ih

/-- Resolution of a pointer chain, at every fuel above its structural need, without
    runtime change. -/
def PathResolves (ctx : Context) (rt : Runtime) (e : Expr) (slot : Word)
    (layout : StorageLayout) (idxs : List Value) : Prop :=
  ∀ f, Expr.orderFuel e ≤ f →
    Expr.resolveLValueFuel f ctx rt e = pure (ResolvedLValue.storageSlotPath slot layout idxs, rt)

theorem pathResolves_var {ctx : Context} {rt : Runtime} {h : String} {slot : Word}
    {layout : StorageLayout} (hb : rt.lookupStorageBase? h = some (StorageBase.slot slot layout)) :
    PathResolves ctx rt (Expr.var h) slot layout [] := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.resolveLValueFuel]
  simp [hb, solidcore_simps]

theorem orderFuel_pos (e : Expr) : 1 ≤ Expr.orderFuel e := by
  unfold Expr.orderFuel; split <;> omega

theorem pathResolves_index {ctx : Context} {rt : Runtime} {b i : Expr} {slot : Word}
    {layout : StorageLayout} {idxs : List Value} {v : Value}
    (hb : PathResolves ctx rt b slot layout idxs) (hi : ExprEvals ctx rt i v rt) :
    PathResolves ctx rt (Expr.index b i) slot layout (idxs ++ [v]) := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hpos := orderFuel_pos b
  have hgb : Expr.orderFuel b ≤ g := by simp [Expr.orderFuel] at hf; omega
  have hgi : Expr.orderFuel i < g := by simp [Expr.orderFuel] at hf; omega
  rw [Expr.resolveLValueFuel]
  simp [hb g hgb, hi g hgi, solidcore_simps]

/-- A pointer chain with at least one index reads the value at the end of the layout
    walk (`ResolvedLValue.read` of the resolved `storageSlotPath`). -/
theorem exprEvals_ptrPathRead {ctx : Context} {rt : Runtime} {h : String} {b i : Expr}
    {slot : Word} {layout : StorageLayout} {idxs : List Value} {v : Value}
    (hp : PtrPath h (Expr.index b i))
    (hb : rt.lookupStorageBase? h = some (StorageBase.slot slot layout))
    (hr : PathResolves ctx rt (Expr.index b i) slot layout idxs)
    (hl : rt.loadStorageBasePath ctx (StorageBase.slot slot layout) idxs = .ok v)
    (hd : rt.derefMemoryValue v = .ok v) :
    ExprEvals ctx rt (Expr.index b i) v rt := by
  have hpb : PtrPath h b := by cases hp with | index hb' => exact hb'
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hg : Expr.orderFuel (Expr.index b i) ≤ g := by omega
  have h1 := hpb.hasStorageRoot_false
  have h2 := hpb.hasStorageRefRoot hb
  cases hpb with
  | var =>
      rw [Expr.evalFuel]
      simp [h1, h2, hr g hg, ResolvedLValue.read, ResolvedLValue.readRaw, hl, hd, solidcore_simps]
  | index =>
      rw [Expr.evalFuel]
      simp [h1, h2, hr g hg, ResolvedLValue.read, ResolvedLValue.readRaw, hl, hd, solidcore_simps]
      intro _ he; cases he

/-! ## The layout walk (`State.resolveStoragePathSlot`) -/

/-- The walk is a fold of single steps. -/
theorem resolveStoragePathSlot_cons (st : State) (slot : Word) (layout : StorageLayout)
    (k : Value) (rest : List Value) :
    State.resolveStoragePathSlot st slot layout (k :: rest) =
      (State.resolveStoragePathSlot st slot layout [k]) >>= fun p =>
        State.resolveStoragePathSlot st p.1 p.2 rest := by
  cases layout with
  | mapping kty vl =>
      simp only [State.resolveStoragePathSlot]
      cases mappingStorageSlotForKey slot kty k <;> rfl
  | bytes | string =>
      simp only [State.resolveStoragePathSlot]
      cases k.expectWord with
      | error => rfl
      | ok key =>
          simp only [except_ok_bind]
          cases State.storageBytesElementSlotAndOffset st slot key <;> rfl
  | struct ls =>
      simp only [State.resolveStoragePathSlot]
      cases k.expectWord with
      | error => rfl
      | ok key => simp only [except_ok_bind]; split <;> rfl
  | fixedArray n el =>
      simp only [State.resolveStoragePathSlot]
      cases k.expectWord with
      | error => rfl
      | ok key => simp only [except_ok_bind]; split <;> (try split) <;> rfl
  | dynamicArray el =>
      simp only [State.resolveStoragePathSlot]
      cases k.expectWord with
      | error => rfl
      | ok key => simp only [except_ok_bind]; split <;> (try split) <;> rfl
  | _ => rfl

/-- Walking one more index continues from where the walk of the prefix ended. -/
theorem resolveStoragePathSlot_snoc (st : State) :
    ∀ {slot : Word} {layout : StorageLayout} {idxs : List Value} {slot' : Word}
      {layout' : StorageLayout} (v : Value),
      State.resolveStoragePathSlot st slot layout idxs = .ok (slot', layout') →
      State.resolveStoragePathSlot st slot layout (idxs ++ [v]) =
        State.resolveStoragePathSlot st slot' layout' [v]
  | slot, layout, [], slot', layout', v, h => by
      simp [State.resolveStoragePathSlot] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | slot, layout, k :: rest, slot', layout', v, h => by
      rw [resolveStoragePathSlot_cons] at h
      rw [List.cons_append, resolveStoragePathSlot_cons]
      cases hk : State.resolveStoragePathSlot st slot layout [k] with
      | error e => rw [hk] at h; cases h
      | ok p =>
          rw [hk] at h
          exact resolveStoragePathSlot_snoc st v h

/-- A struct member ordinal moves to the member's slot (cursor offset from the base)
    and layout. -/
theorem resolveStoragePathSlot_struct (st : State) {slot : Word} {ls : List StorageLayout}
    {ord off : Nat} {lay : StorageLayout} (hord : ord < 2 ^ 256)
    (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, lay)) :
    State.resolveStoragePathSlot st slot (StorageLayout.struct ls) [Value.word ord] =
      .ok (normWord (SolidCore.Solidity.Shared.norm slot + off), lay) := by
  simp [State.resolveStoragePathSlot, Value.expectWord, structFieldStorageSlot?, norm_of_lt hord,
    hf, solidcore_simps]

/-- A mapping key moves to `keccak256(key ‖ slot)` (SolidCore's pure Keccak). -/
theorem resolveStoragePathSlot_mapping (st : State) {slot k : Word} {kty : Ty}
    {lay : StorageLayout} (hk : k < 2 ^ 256)
    (hkty : kty = Ty.uint256 ∨ kty = Ty.address ∨ (kty = Ty.bool ∧ k ≤ 1)) :
    State.resolveStoragePathSlot st slot (StorageLayout.mapping kty lay) [Value.word k] =
      .ok (mappingStorageSlot slot k, lay) := by
  rcases hkty with rfl | rfl | ⟨rfl, hk1⟩
  · simp [State.resolveStoragePathSlot, mappingStorageSlotForKey, coerceMappingKeyWordAs,
      Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_of_lt hk, solidcore_simps]
  · simp [State.resolveStoragePathSlot, mappingStorageSlotForKey, coerceMappingKeyWordAs,
      Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_of_lt hk, solidcore_simps]
  · have hb : (wordEq k 0 || wordEq k 1) = true := by
      have : k = 0 ∨ k = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hk1
      rcases this with rfl | rfl <;> decide
    simp [State.resolveStoragePathSlot, mappingStorageSlotForKey, coerceMappingKeyWordAs,
      Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?, norm_of_lt hk, hb,
      solidcore_simps]

/-! ## Loads -/

/-- A read through a bound pointer is the layout walk followed by the load at its end. -/
theorem loadStorageBasePath_slot {ctx : Context} {rt : Runtime} {slot : Word}
    {layout : StorageLayout} {idxs : List Value} {slot' : Word} {layout' : StorageLayout}
    (h : State.resolveStoragePathSlot rt.state slot layout idxs = .ok (slot', layout')) :
    rt.loadStorageBasePath ctx (StorageBase.slot slot layout) idxs =
      rt.state.loadStorageLayoutAt slot' layout' := by
  simp [Runtime.loadStorageBasePath, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, h,
    solidcore_simps]

/-- The `8 * bytes`-bit lane at byte offset `offset` of a word, as a number. -/
def laneOf (raw offset bytes : Nat) : Nat := raw / 2 ^ (8 * offset) % 2 ^ (8 * bytes)

theorem laneOf_lt (raw offset bytes : Nat) : laneOf raw offset bytes < 2 ^ (8 * bytes) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem wordBitRange_eq {offset bytes : Nat} {raw : Word} (h0 : 0 < bytes) (h32 : bytes ≤ 32)
    (hraw : raw < 2 ^ 256) :
    wordBitRange (offset * 8) (bytes * 8) raw = laneOf raw offset bytes := by
  have hlt : laneOf raw offset bytes < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (laneOf_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : (bytes * 8 == 0) = false := by simp; omega
  simp only [wordBitRange, hb, Bool.false_eq_true, ↓reduceIte, norm_of_lt hraw]
  rw [← norm_of_lt hlt]
  simp only [laneOf, Nat.mul_comm 8]

/-- An unsigned packed member: the lane as a word (`uint256`), masked to 160 bits
    (`address`, a no-op on a lane of at most 20 bytes), or canonicalised (`bool`). -/
theorem loadStorageLayoutAt_packed {st : State} {slot : Word} {offset bytes : Nat} {ty : Ty}
    (h0 : 0 < bytes) (h32 : bytes ≤ 32) (hraw : st.loadSlot slot < 2 ^ 256) :
    st.loadStorageLayoutAt slot (StorageLayout.packedScalar offset bytes false ty) =
      match ty.storageValueFromWord? (laneOf (st.loadSlot slot) offset bytes) with
      | some v => .ok v
      | none => .error RevertData.typeMismatch := by
  simp only [State.loadStorageLayoutAt, StorageLayout.depth, State.loadStorageLayoutAtFuel,
    wordBitRange_eq h0 h32 hraw]
  cases ty <;> rfl

/-! ## Calling an ERC-7201 getter

SolidCore's lowering does not inline a getter `function _s() returns (S storage $) {
assembly { $.slot := C } }`: it keeps it as an internal function whose body re-points
its storage-pointer return to the constant slot, and at a use site emits

```
storageAlias R "__solidcore_uninitialized_storage_return"
captureReturn [R] (internalCall [R] G [])
storageAliasFrom H R
```

after which `H` (and `R`) hold `Value.storageSlotRef C layout`. -/

/-- `g` is an ERC-7201 getter for `slot` with the layout `layout`. -/
structure IsSlotGetter (g : InternalFunction) (slot : Word) (layout : StorageLayout) : Prop where
  params : g.params = []
  shape : ∃ n t, g.returns = [{ name := n, ty := t, isStorageRef := true }] ∧
    g.body = Stmt.block [Stmt.skip, Stmt.block [Stmt.storageAliasAssignSlot n slot layout]]

/-- The three statements of a getter call binding the pointer to `h` (through `r`). -/
def getterPrelude (g r h : String) : List Stmt :=
  [Stmt.storageAlias r uninitializedStorageReturnTarget,
   Stmt.captureReturn [r] (Stmt.internalCall [r] g []),
   Stmt.storageAliasFrom h r]

/-- The runtime after a getter call: the head frame gains `h` and `r`, both bound to the
    pointer; nothing else changes. -/
def afterGetter (rt : Runtime) (r h : String) (slot : Word) (layout : StorageLayout)
    (f : Frame) (rest : LocalEnv) : Runtime :=
  { rt with locals := ((h, Value.storageSlotRef slot layout) ::
      (r, Value.storageSlotRef slot layout) :: f) :: rest }

theorem stmtEvals_getterCall {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {g r : String} {G : InternalFunction} {slot : Word} {layout : StorageLayout}
    {f : Frame} {rest : LocalEnv}
    (hg : table.lookup? g = some G) (hG : IsSlotGetter G slot layout) :
    StmtEvals table ctx { rt with locals := ((r, Value.storageRef
        uninitializedStorageReturnTarget) :: f) :: rest }
      (Stmt.captureReturn [r] (Stmt.internalCall [r] g []))
      (.normal { rt with locals := ((r, Value.storageSlotRef slot layout) :: f) :: rest }) := by
  obtain ⟨n, t, hret, hbody⟩ := hG.shape
  refine ⟨6, ?_⟩
  simp [Stmt.eval, Stmt.evalList, Expr.evalRefArgList, Expr.listEvalFuel, Expr.evalRefArgListFuel,
    hg, internalCallEnter?, InternalFunction.initialFrame?, hG.params, BindingDecl.bindArgsRef?,
    InternalFunction.returnDefaultBindings, hret, BindingDecl.defaultBinding, hbody,
    Runtime.pushScope, Runtime.popScope, Runtime.assignStorageRefValue?, Runtime.lookupLocal?,
    LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?, internalCallFinish,
    collectReturnBindingsRef, collectReturnBindingsRef.collect, internalCallAssign,
    Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Result.mapRuntime,
    solidcore_simps]

/-- **Getter prelude**: the three statements bind the pointer and continue. -/
theorem stmtListEvals_getterPrelude {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {g r h : String} {G : InternalFunction} {slot : Word} {layout : StorageLayout}
    {f : Frame} {rest : LocalEnv} {ss : List Stmt} {res : Result}
    (hloc : rt.locals = f :: rest) (hg : table.lookup? g = some G)
    (hG : IsSlotGetter G slot layout)
    (hs : StmtListEvals table ctx (afterGetter rt r h slot layout f rest) ss res) :
    StmtListEvals table ctx rt (getterPrelude g r h ++ ss) res := by
  have h1 : StmtEvals table ctx rt (Stmt.storageAlias r uninitializedStorageReturnTarget)
      (.normal { rt with locals := ((r, Value.storageRef
        uninitializedStorageReturnTarget) :: f) :: rest }) :=
    ⟨1, by simp [Stmt.eval, Runtime.declareLocal, LocalEnv.declare, hloc, solidcore_simps]⟩
  have h3 : StmtEvals table ctx { rt with locals := ((r, Value.storageSlotRef slot layout) :: f) ::
      rest } (Stmt.storageAliasFrom h r) (.normal (afterGetter rt r h slot layout f rest)) :=
    ⟨1, by simp [Stmt.eval, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?,
      Frame.lookup?, StorageBase.toRefValue, Runtime.declareLocal, LocalEnv.declare, afterGetter,
      solidcore_simps]⟩
  exact stmtListEvals_cons_normal h1 (stmtListEvals_cons_normal
    (stmtEvals_getterCall (f := f) (rest := rest) hg hG) (stmtListEvals_cons_normal h3 hs))

end VeritySolidCore.Core
