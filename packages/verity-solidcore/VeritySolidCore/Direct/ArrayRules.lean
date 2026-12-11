import VeritySolidCore.Direct.StoreRules
import VeritySolidCore.Direct.FB32Rules
import VeritySolidCore.Direct.KeccakEncodeRules

/-!
# Dynamic storage array rules (`ArrayRules`)

Direct certification rules for Solidity dynamic storage arrays (`bytes32[]`, as used by
`EnumerableSet.add` / `remove`):

* `ptrConstSlot?` / `ptrConstSlot?_eq`: recover a pointer's constant base slot from `S.consts`.
* `exprOK_arrayLen`: `Expr.length cp` against `storageArrayElement raw es`.
* `stmtOK_deletePath`: `delete $.path;` on a whole-word scalar slot.
* `exec_arrayPush_ok` / `stmtOK_arrayPushFB32`: `arr.push(v);` (`bytes32`) under `s ∈ S.smallArr`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Constant pointer slot and dynamic-array slot helpers -/

/-- Static constant slot of a pointer `p` under `S.consts`. -/
def ptrConstSlot? (S : DScope) (p : PtrLink) : Option Nat :=
  match p.src with
  | none => some p.slot
  | some m => (S.consts.find? (·.1 == m)).bind fun c => match c.2 with
      | .lit k => some (if p.slot == 0 then k else (k + p.slot) % 2 ^ 256)
      | _ => none

theorem ptrConstSlot?_eq {d0 d : DenoteState} {rt : Runtime} {p : PtrLink} {s : Nat}
    (hR : SRel X S d0 d rt) (h : ptrConstSlot? S p = some s) : p.slotAt d = s := by
  unfold ptrConstSlot? at h
  cases hsrc : p.src with
  | none => simp only [hsrc, Option.some.injEq] at h; simp [PtrLink.slotAt, hsrc, h]
  | some m =>
      simp only [hsrc, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, hlit⟩ := h
      have hmem := List.mem_of_find?_eq_some hc
      have hbeq : (c.1 == m) = true := List.find?_some (p := fun x : String × EnvW => x.1 == m) hc
      rw [beq_iff_eq] at hbeq
      cases hw : c.2 with
      | lit k =>
          simp only [hw, Option.some.injEq] at hlit
          have hval : lookupValue d.bindings m = k := by
            have := hR.consts c hmem; rw [hbeq, hw] at this; exact this
          unfold PtrLink.slotAt; simp [hsrc, hval, ← hlit]
      | _ => simp [hw] at hlit

theorem dynData_lt (s : Nat) : dynamicArrayDataSlot s < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem dynSlot_lt (s idx : Nat) : dynamicArrayStorageSlot s idx < 2 ^ 256 := by
  unfold dynamicArrayStorageSlot normWord
  exact Nat.mod_lt _ (by decide)

theorem dynArray_layout_fb32 (s idx : Nat) :
    dynamicArrayLayoutStorageSlotAndLayout? s idx (.scalar (.fixedBytes 32)) =
      some (dynamicArrayStorageSlot s idx, .scalar (.fixedBytes 32)) := by
  simp [dynamicArrayLayoutStorageSlotAndLayout?, StorageLayout.arrayElementOffsetAndLayout?,
    StorageLayout.slotSpan, dynamicArrayStorageSlot]

theorem dynArrayStorageSlot_eq_add {s idx : Nat} (hidx : idx < 2 ^ 256) :
    dynamicArrayStorageSlot s idx = (dynamicArrayDataSlot s + idx) % 2 ^ 256 := by
  simp [dynamicArrayStorageSlot, normWord, SolidCore.Solidity.Shared.wordModulus,
    EvmYul.UInt256.size, SolidCore.Solidity.Shared.norm,
    Nat.mod_eq_of_lt (dynData_lt s), Nat.mod_eq_of_lt hidx]

theorem store_fb32_at {st : State} {s v : Nat} (hv : v < 2 ^ 256) :
    State.storeStorageLayoutAtWithDeepClear st s (.scalar (.fixedBytes 32)) (Value.fixedBytes 32 v) =
      Except.ok (st.storeSlot s v) := by
  simp [State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Ty.coerceValue?, fixedBytesCast?, Value.forceAbiLazy,
    Value.asStorageWord?, normWord, norm_of_lt hv, solidcore_simps]

theorem clear_fb32_at (st : State) (s : Nat) :
    State.clearStorageLayoutAtDeep st s (.scalar (.fixedBytes 32)) =
      Except.ok (st.storeSlot s 0) := by
  simp [State.clearStorageLayoutAtDeep, StorageLayout.clearDepth,
    State.clearStorageLayoutAtFuel, State.storeStorageLayoutAt, coerceStorageWordAs,
    Ty.defaultValue, Ty.coerceValue?, fixedBytesCast?, Value.forceAbiLazy,
    Value.asStorageWord?, normWord, solidcore_simps]

theorem eval_rawRead_word {d : DenoteState} {raw : String} {es : MExpr} {s : Nat}
    (hraw : RawField X.fields raw) (hes : Denote.evalExpr X.oracle X.fields d es = some s)
    (hs : s < 2 ^ 256) :
    Denote.evalExpr X.oracle X.fields d (.storageArrayElement raw es) =
      some (d.world.storageWords (.slot s)).val := by
  obtain ⟨f, slot, hf, hty, ht⟩ := hraw
  rw [eval_rawRead hes hf hty]
  simp [readFieldWord, Verity.ContractState.readSlot, Verity.ContractState.storage, ht,
    wordNormalize_eq_of_lt hs]

theorem exec_keccak32_step {d : DenoteState} {es : MExpr} {tBase : String} {s : Nat}
    (hAK : ArrayKeccakAgrees X.oracle) (hes : Denote.evalExpr X.oracle X.fields d es = some s)
    (hs : s < 2 ^ 256) :
    let d1 := { d with world := d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s) }
    execStmt X.oracle X.fields d (.mstore (.literal 0) es) = .continue d1 ∧
    execStmt X.oracle X.fields d1 (.letVar tBase (.keccak256 (.literal 0) (.literal 32))) =
      .continue { d1 with bindings := bindValue d1.bindings tBase (dynamicArrayDataSlot s) } := by
  intro d1
  have h0 : Denote.evalExpr X.oracle X.fields d (.literal 0) = some 0 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have h0' : Denote.evalExpr X.oracle X.fields d1 (.literal 0) = some 0 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have h32 : Denote.evalExpr X.oracle X.fields d1 (.literal 32) = some 32 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have hmem0 : (d1.world.memory 0).val = s := by
    change ((d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).memory 0).val = s
    rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt hs
  exact ⟨exec_mstore h0 hes, exec_letVar (by rw [eval_keccak h0' h32, hAK d1.world.memory s hs hmem0])⟩

theorem storageAgrees_comm_write {w : Verity.ContractState} {st : State} {s1 s2 v1 v2 : Nat}
    (hS : StorageAgrees w st) (hs1 : s1 < 2 ^ 256) (hs2 : s2 < 2 ^ 256)
    (hv1 : v1 < 2 ^ 256) (hv2 : v2 < 2 ^ 256) (hne : s1 ≠ s2) :
    StorageAgrees
      ((w.writePhysicalSlots [s1] (Verity.Core.Uint256.ofNat v1)).writePhysicalSlots [s2]
        (Verity.Core.Uint256.ofNat v2))
      ((st.storeSlot s2 v2).storeSlot s1 v1) := by
  have h2 := storageAgrees_write hS hs2 hv2
  have h1 := storageAgrees_write h2 hs1 hv1
  intro k hk
  rw [h1 k hk]
  by_cases hk1 : k = s1
  · subst hk1
    simp [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, hne]
  · by_cases hk2 : k = s2
    · subst hk2
      simp [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, hk1]
    · simp [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, hk1, hk2]

/-! ## 1. Dynamic array length (`Expr.length cp`) -/

theorem ptrPath_hasStorageRefRoot {rt : Runtime} {base : String} {cp : CExpr}
    (hp : PtrPath base cp) (hl : ∃ b, rt.lookupStorageBase? base = some b) :
    cp.hasStorageRefRoot rt = true := by
  induction hp with
  | var => obtain ⟨b, hb⟩ := hl; simp [Expr.hasStorageRefRoot, hb]
  | index _ ih => simpa [Expr.hasStorageRefRoot] using ih

theorem exprEvals_arrayLen {ctx : Context} {rt : Runtime} {cp : CExpr} {p : PtrLink}
    {d : DenoteState} {s : Nat} {idxs : List Value} {elemLay : StorageLayout}
    (hp : PtrPath p.c cp) (hslot : rt.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout))
    (hpr : PathResolves ctx rt cp (p.slotAt d) p.layout idxs)
    (hres : State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout idxs =
      Except.ok (s, .dynamicArray elemLay)) :
    ExprEvals ctx rt (.length cp) (Value.word (rt.state.loadSlot s)) rt := by
  have hres' : rt.resolveStorageBasePath ctx (.slot (p.slotAt d) p.layout) idxs =
      Except.ok (s, .dynamicArray elemLay) := by
    simp [Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres, solidcore_simps]
  cases hp with
  | var =>
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel]
      have hid : idxs = [] := by
        have := hpr 1 (by simp [Expr.orderFuel])
        simp [Expr.resolveLValueFuel, hslot, solidcore_simps] at this
        cases this; rfl
      subst hid
      simp [hslot, Runtime.loadStorageBaseLength, hres', solidcore_simps]
  | index hpb =>
      rename_i b i
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel]
      have hroot : (Expr.index b i).hasStorageRefRoot rt = true :=
        ptrPath_hasStorageRefRoot (PtrPath.index (i := i) hpb) ⟨_, hslot⟩
      have hg : (Expr.index b i).orderFuel ≤ g := by
        have : (Expr.length (Expr.index b i)).orderFuel = (Expr.index b i).orderFuel + 1 := rfl
        omega
      have hrf := hpr g hg
      simp only [hroot, Bool.or_true, ↓reduceIte, hrf, ResolvedLValue.asStoragePath?,
        Runtime.loadStorageBaseLength, hres', solidcore_simps]
      all_goals try (intro _ _ h; cases h)
      all_goals try (intro _ h; cases h)

/-- **`arr.length`** for a dynamic storage array against `storageArrayElement raw es`. -/
theorem exprOK_arrayLen {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw : String} {elemLay : StorageLayout}
    (hs : SlotOK X S ps es cp p (.dynamicArray elemLay)) (hp : p ∈ S.ptrs)
    (hraw : RawField X.fields raw) :
    ExprOK X S ps (.storageArrayElement raw es) (.length cp) 256 false := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hslot : rt.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout) := by
    simp [Runtime.lookupStorageBase?, (hR.ptrs p hp).1]
  have hst := hR1.storage s hs256
  refine Or.inl ⟨d1, hx, hR1, (d1.world.storageWords (.slot s)).val, eval_rawRead_word hraw hes hs256,
    (d1.world.storageWords (.slot s)).isLt, ?_⟩
  rw [← hst]; exact exprEvals_arrayLen hs.1 hslot hpr hres

/-! ## 2. `delete $.path;` on a whole-word scalar slot -/

theorem delete_slotPath_scalar {ctx : Context} {rt : Runtime} {baseSlot : Word}
    {baseLay : StorageLayout} {idxs : List Value} {s : Word} {lay : StorageLayout}
    (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state baseSlot baseLay idxs = Except.ok (s, lay)) :
    (ResolvedLValue.storageSlotPath baseSlot baseLay idxs).delete ctx rt =
      Except.ok { rt with state := rt.state.storeSlot s 0 } := by
  rcases hw with rfl | rfl
  · simp [ResolvedLValue.delete, Runtime.deleteStorageBasePath,
      Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres,
      State.clearStorageLayoutAtDeep, StorageLayout.clearDepth, State.clearStorageLayoutAtFuel,
      State.storeStorageLayoutAt, coerceStorageWordAs, Ty.defaultValue, Ty.coerceValue?,
      Value.forceAbiLazy, Value.asStorageWord?, normWord, solidcore_simps]
  · have hlt : SolidCore.Solidity.Shared.norm (rt.state.loadSlot s) < 2 ^ 256 := Nat.mod_lt _ (by decide)
    have hm : SolidCore.Solidity.Shared.norm (rt.state.loadSlot s) % 2 ^ 256 =
        SolidCore.Solidity.Shared.norm (rt.state.loadSlot s) := Nat.mod_eq_of_lt hlt
    simp [ResolvedLValue.delete, Runtime.deleteStorageBasePath,
      Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres,
      State.clearStorageLayoutAtDeep, StorageLayout.clearDepth, State.clearStorageLayoutAtFuel,
      State.storeStorageLayoutAt, coerceStorageWordAs, Ty.defaultValue, Ty.coerceValue?,
      Value.forceAbiLazy, Value.asStorageWord?, normWord, wordReplaceBitRange, solidcore_simps]
    rw [show SolidCore.Solidity.Shared.norm (rt.state.loadSlot s) %
        115792089237316195423570985008687907853269984665640564039457584007913129639936 =
        SolidCore.Solidity.Shared.norm (rt.state.loadSlot s) from hm, Nat.sub_self]; rfl

/-- **`delete $.path;`** on a whole-word scalar slot against `setRaw raw es 0`. -/
theorem stmtOK_deletePath {md : Mode} {ps : List MStmt} {es : MExpr} {lb : LValue} {i : CExpr}
    {p : PtrLink} {raw : String} {lay : StorageLayout}
    (hw : WholeWord lay) (hs : SlotOK X S ps es (Expr.index lb.toExpr i) p lay)
    (hraw : RawField X.fields raw) (hcb : X.cleanBoolSlots = false)
    (hsa : ∀ d0 d rt, SRel X S d0 d rt →
      ∀ d1 s idxs, execStmtList X.oracle X.fields d ps = .continue d1 →
        Denote.evalExpr X.oracle X.fields d1 es = some s →
        State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout idxs = Except.ok (s, lay) →
        ∀ s' ∈ S.smallArr, s' ≠ s) :
    StmtOK X S S true false md (ps ++ [.setStorageArrayElement raw es (.literal 0)])
      (.deleteValue (.index lb i)) := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hdisj := hsa d0 d rt hR d1 s idxs hx hes hres
  have hresL : (LValue.index lb i).resolveWithRuntime X.ctx rt =
      pure (.storageSlotPath (p.slotAt d) p.layout idxs, rt) := by
    simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr]
    exact hpr ((Expr.index lb.toExpr i).orderFuel + 1) (Nat.le_succ _)
  have hst : StmtEvals X.table X.ctx rt (.deleteValue (.index lb i))
      (.normal { rt with state := rt.state.storeSlot s 0 }) :=
    ⟨1, by rw [Stmt.eval]; simp [hresL, delete_slotPath_scalar hw hres, solidcore_simps]⟩
  have hx2 : execStmtList X.oracle X.fields d (ps ++ [.setStorageArrayElement raw es (.literal 0)]) =
      .continue { d1 with world := d1.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat 0) } := by
    rw [execStmtList_append_continue _ hx, execStmtList_singleton,
      exec_setRaw hraw hes (eval_literal _), wordNormalize_eq_of_lt hs256,
      wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide)]
  exact ⟨_, hst, by rw [hx2]; exact ⟨rfl, hR1.storeSlot hs256 (by decide) hcb hdisj, Shape.refl _ _⟩⟩

/-! ## 3. `arr.push(v)` (`bytes32` dynamic array push under `s ∈ S.smallArr`) -/

/-- The model tail of `arr.push(v)` (`8` statements). -/
def arrayPushTail (raw tLen tNew tBase tSlot : String) (es ev : MExpr) : List MStmt :=
  [.letVar tLen (.storageArrayElement raw es),
   .ite (.lt (.localVar tLen) (.literal (2 ^ 64))) [] [.panicCode (.literal 65)],
   .letVar tNew (.add (.localVar tLen) (.literal 1)),
   .setStorageArrayElement raw es (.localVar tNew),
   .mstore (.literal 0) es,
   .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
   .letVar tSlot (.add (.localVar tBase) (.localVar tLen)),
   .setStorageArrayElement raw (.localVar tSlot) ev]

theorem eval_castFB32_or_var {ctx : Context} {rt : Runtime} {y : String} {v : Nat}
    (castFB32 : Bool) (hl : rt.lookupLocal? y = some (Value.fixedBytes 32 v)) (hv : v < 2 ^ 256) :
    ExprEvals ctx rt (if castFB32 then .castOp (.fixedBytes 32) 32 (.var y) else .var y)
      (Value.fixedBytes 32 v) rt := by
  have hnb : rt.lookupStorageBase? y = none := by simp [Runtime.lookupStorageBase?, hl]
  cases castFB32 with
  | false => exact exprEvals_var hnb hl rfl
  | true =>
      intro f hf
      simp only [↓reduceIte] at hf ⊢
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel.eq_def]
      have hvar := exprEvals_var (ctx := ctx) hnb hl rfl g (by simp only [Expr.orderFuel] at hf ⊢; omega)
      simp [hvar, Value.expectWord, Value.forceAbiLazy, norm_of_lt hv,
        fixedBytesCast32_word hv, solidcore_simps]

theorem evalExpr_bind2 {d : DenoteState} {w' : Verity.ContractState} {x1 x2 : String}
    {v1 v2 : Nat} {e : MExpr} (he : exprOnlyEnvAndUnwrittenLocals [x1, x2] e = true)
    (hE : EnvFixed d { d with world := w' }) :
    Denote.evalExpr X.oracle X.fields
      { d with world := w', bindings := bindValue (bindValue d.bindings x1 v1) x2 v2 } e =
    Denote.evalExpr X.oracle X.fields d e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hE
  exact evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals
    (d1 := d)
    (d2 := { d with world := w', bindings := bindValue (bindValue d.bindings x1 v1) x2 v2 })
    (writtenVars := [x1, x2]) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    (fun v hv => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.contains_nil, and_true] at hv
      rw [lookupValue_bindValue_ne _ _ hv.2, lookupValue_bindValue_ne _ _ hv.1])
    e he

theorem exec_arrayPush_ok {d : DenoteState} {raw tLen tNew tBase tSlot m : String}
    {es : MExpr} {s v : Nat} (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (hlen64 : (d.world.storageWords (.slot s)).val < 2 ^ 64) (hmv : lookupValue d.bindings m = v)
    (heso : exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es = true)
    (hne1 : tBase ≠ tLen) (hne2 : tNew ≠ tLen)
    (hm1 : m ≠ tLen) (hm2 : m ≠ tNew) (hm3 : m ≠ tBase) (hm4 : m ≠ tSlot) :
    let len := (d.world.storageWords (.slot s)).val
    let w1 := d.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat (len + 1))
    let w2 := (w1.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots
      [dynamicArrayStorageSlot s len] (Verity.Core.Uint256.ofNat v)
    ∃ bs', execStmtList X.oracle X.fields d (arrayPushTail raw tLen tNew tBase tSlot es (.localVar m)) =
      .continue { d with bindings := bs', world := w2 } := by
  intro len w1 w2
  have hlen256 : len < 2 ^ 256 := lt_trans hlen64 (by decide)
  have hnew256 : len + 1 < 2 ^ 256 := by omega
  set d1 := { d with bindings := bindValue d.bindings tLen len }
  have hcond : Denote.evalExpr X.oracle X.fields d1 (.lt (.localVar tLen) (.literal (2 ^ 64))) = some 1 := by
    rw [eval_lt (eval_localVar _) (eval_literal _), lookupValue_bindValue_eq,
      wordNormalize_eq_of_lt (show 2 ^ 64 < 2 ^ 256 by decide)]; simpa [Denote.boolWord] using hlen64
  have hadd1 : Denote.evalExpr X.oracle X.fields d1 (.add (.localVar tLen) (.literal 1)) = some (len + 1) := by
    rw [eval_add (eval_localVar _) (eval_literal _), lookupValue_bindValue_eq,
      wordNormalize_eq_of_lt (by decide), uint256_add_val hlen256 (by decide), Nat.mod_eq_of_lt hnew256]
  set d2 := { d1 with bindings := bindValue d1.bindings tNew (len + 1) }
  have hes2 : Denote.evalExpr X.oracle X.fields d2 es = some s := (evalExpr_bind2 heso (EnvFixed.refl d)).trans hes
  set d3 := { d2 with world := w1 }
  have hes3 : Denote.evalExpr X.oracle X.fields d3 es = some s :=
    (evalExpr_bind2 (w' := w1) heso ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩).trans hes
  obtain ⟨hmst, hkek⟩ := exec_keccak32_step (d := d3) (tBase := tBase) hAK hes3 hs
  set d4 := { d3 with world := w1.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s) }
  set d5 := { d4 with bindings := bindValue d4.bindings tBase (dynamicArrayDataSlot s) }
  have hslotE : Denote.evalExpr X.oracle X.fields d5 (.add (.localVar tBase) (.localVar tLen)) = some (dynamicArrayStorageSlot s len) := by
    have htl : lookupValue d5.bindings tLen = len := by
      simp only [d5, d4, d3, d2, d1]; rw [lookupValue_bindValue_ne _ _ (Ne.symm hne1), lookupValue_bindValue_ne _ _ (Ne.symm hne2), lookupValue_bindValue_eq]
    rw [eval_add (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, htl, uint256_add_val (dynData_lt s) hlen256, dynArrayStorageSlot_eq_add hlen256]
  set d6 := { d5 with bindings := bindValue d5.bindings tSlot (dynamicArrayStorageSlot s len) }
  have hmv6 : Denote.evalExpr X.oracle X.fields d6 (.localVar m) = some v := by
    rw [eval_localVar]; simp only [d6, d5, d4, d3, d2, d1]
    rw [lookupValue_bindValue_ne _ _ hm4, lookupValue_bindValue_ne _ _ hm3, lookupValue_bindValue_ne _ _ hm2, lookupValue_bindValue_ne _ _ hm1, hmv]
  have hsr1 := exec_setRaw (d := d2) hraw hes2 (by rw [eval_localVar, lookupValue_bindValue_eq]); rw [wordNormalize_eq_of_lt hs] at hsr1
  have hsr2 := exec_setRaw (d := d6) hraw (by rw [eval_localVar, lookupValue_bindValue_eq]) hmv6; rw [wordNormalize_eq_of_lt (dynSlot_lt s len)] at hsr2
  refine ⟨d6.bindings, ?_⟩
  rw [arrayPushTail, execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, exec_letVar hadd1]; dsimp only; rw [execStmtList_cons, hsr1]; dsimp only
  rw [execStmtList_cons, hmst]; dsimp only; rw [execStmtList_cons, hkek]; dsimp only
  rw [execStmtList_cons, exec_letVar hslotE]; dsimp only; rw [execStmtList_singleton, hsr2]

theorem struct0_slot_eq {st : State} {baseSlot s0 : Nat} {elemLay : StorageLayout}
    {rest : List StorageLayout} {lay : StorageLayout} (hb : baseSlot < 2 ^ 256)
    (hres : State.resolveStoragePathSlot st baseSlot (.struct (.dynamicArray elemLay :: rest)) [Value.word 0] =
      Except.ok (s0, lay)) : s0 = baseSlot := by
  simp [State.resolveStoragePathSlot, Value.expectWord, structFieldStorageSlot?,
    StorageLayouts.fieldOffsetAndLayout?, StorageLayouts.fieldOffsetAndLayoutFrom?,
    StorageLayout.cursorStep, StorageLayoutCursor.align, StorageLayout.slotSpan,
    normWord, norm_of_lt hb, solidcore_simps] at hres
  exact hres.1.symm

end VeritySolidCore.Direct
