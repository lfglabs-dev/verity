import VeritySolidCore.Direct.ArithRules
import VeritySolidCore.ExprSim
import Verity.Core.Model.PhysicalMemory

/-!
# Direct rules for storage reads

* `exprOK_storageField`: a top-level unpacked `uint256` state variable, read by name on both
  sides (`Expr.storage f` against `storageRead ref f []`).
* Reads through an ERC-7201 root. The model keeps all such state behind a raw-storage carrier
  field (`storageArrayElement raw slot` reads the word at `slot`), computes slots explicitly
  (the root is a let-bound constant, struct members add their word offset, a mapping hashes
  `key ‖ base` in scratch memory) and extracts packed members with a shift and a mask.
  SolidCore holds an early-bound storage pointer and reads `index` chains through it.
  `SlotOK` relates the slot computations (`slotOK_root`, `slotOK_member0`, `slotOK_member`,
  `slotOK_mapping`); `exprOK_packedRead` relates the final read.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Top-level state variables -/

theorem readFieldWord_persistent {w : Verity.ContractState} {f : Field} {s : Nat}
    (ht : f.isTransient = false) (hs : s < 2 ^ 256) :
    (readFieldWord w f s).val = (w.storageWords (.slot s)).val := by
  simp only [readFieldWord, ht, Bool.false_eq_true, ↓reduceIte, wordNormalize_eq_of_lt hs]; rfl

/-- **Top-level `uint256` state variable**, read by name. -/
theorem exprOK_storageField {name : String} {f : Field} {slot : Nat} {cf : StorageField}
    (hf : findFieldWithResolvedSlot X.fields name = some (f, slot)) (hp : f.packedBits = none)
    (ht : f.isTransient = false) (hslot : slot < 2 ^ 256)
    (hF : X.ctx.storageField? name = some cf) (hs : VeritySolidCore.Bridge.ScalarU256At cf ⟨slot, hslot⟩) :
    ExprOK X S [] (.storage name) (Expr.storageRead StorageReadMode.ref name []) 256 true := by
  intro d0 d rt h
  have hv : rt.state.loadSlot slot = (readFieldWord d.world f slot).val := by
    rw [readFieldWord_persistent ht hslot]; exact h.storage slot hslot
  refine Or.inl ⟨d, execStmtList_nil _ _ _, h, _, eval_storage hf hp, (readFieldWord _ _ _).isLt, ?_⟩
  rw [← hv]
  exact exprEvals_storageRef (VeritySolidCore.Bridge.loadStorageField_scalarU256 hF hs)

/-! ## Raw-storage reads -/

/-- The model's raw-storage carrier: a persistent `uint256` field read at any slot. -/
def RawField (fields : List Field) (raw : String) : Prop :=
  ∃ f slot, findFieldWithResolvedSlot fields raw = some (f, slot) ∧ f.ty = .uint256 ∧
    f.isTransient = false

theorem eval_raw {raw : String} (hraw : RawField X.fields raw) {d0 d : DenoteState}
    {rt : Runtime} (h : SRel X S d0 d rt) {i : MExpr} {s : Nat}
    (hi : evalExpr X.oracle X.fields d i = some s) (hs : s < 2 ^ 256) :
    evalExpr X.oracle X.fields d (.storageArrayElement raw i) = some (rt.state.loadSlot s) := by
  obtain ⟨f, slot, hf, hty, ht⟩ := hraw
  rw [eval_rawRead hi hf hty, readFieldWord_persistent ht hs, h.storage s hs]

/-! ## Slots -/

theorem resolve_nil (st : State) (slot : Word) (lay : StorageLayout) :
    State.resolveStoragePathSlot st slot lay [] = .ok (slot, lay) := by
  simp [State.resolveStoragePathSlot]

/-- The root: a model expression denoting the slot of the pointer. -/
theorem slotOK_rootE {e : MExpr} {p : PtrLink} (hp : p ∈ S.ptrs)
    (he : ∀ d0 d rt, SRel X S d0 d rt → evalExpr X.oracle X.fields d e = some (p.slotAt d)) :
    SlotOK X S [] e (Expr.var p.c) p p.layout :=
  ⟨PtrPath.var, fun d0 d rt h => ⟨d, p.slotAt d, [], execStmtList_nil _ _ _, h,
    he d0 d rt h, (h.ptrs p hp).2, pathResolves_var (h.ptr_base hp), resolve_nil _ _ _⟩⟩

/-- The root: a model constant against the pointer bound to the same slot. -/
theorem slotOK_root {x : String} {p : PtrLink} (hp : p ∈ S.ptrs)
    (hx : ∀ d0 d rt, SRel X S d0 d rt → lookupValue d.bindings x = p.slotAt d) :
    SlotOK X S [] (.localVar x) (Expr.var p.c) p p.layout :=
  slotOK_rootE hp fun d0 d rt h => by rw [eval_localVar, hx d0 d rt h]

/-- The model's `add`, without bounds on the operands. -/
theorem uint256_add_val_mod (a b : Nat) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = (a + b) % 2 ^ 256 := by
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  show (_ % Verity.Core.Uint256.modulus) = _
  simp only [Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hM]
  exact (Nat.add_mod a b _).symm

/-- The root of a pointer at word offset `k > 0` from the model binding `m`: `m + k`. -/
theorem rootOff_eval {m : String} {k : Nat} {p : PtrLink} (hsrc : p.src = some m)
    (hk : p.slot = k) (hk0 : k ≠ 0) (hk256 : k < 2 ^ 256) :
    ∀ d0 d rt, SRel X S d0 d rt →
      evalExpr X.oracle X.fields d (.add (.localVar m) (.literal k)) = some (p.slotAt d) := by
  intro _ d _ _
  rw [eval_add (eval_localVar m) (eval_literal k), wordNormalize_eq_of_lt hk256,
    uint256_add_val_mod]
  simp [PtrLink.slotAt, hsrc, hk, hk0]

/-- The root of a constant pointer at offset `k` from a model constant `x = b`. -/
theorem rootConstOff_eval {x : String} {b k : Nat} {p : PtrLink} (hx : (x, EnvW.lit b) ∈ S.consts)
    (hsrc : p.src = none) (hk256 : k < 2 ^ 256) (hb : (b + k) % 2 ^ 256 = p.slot) :
    ∀ d0 d rt, SRel X S d0 d rt →
      evalExpr X.oracle X.fields d (.add (.localVar x) (.literal k)) = some (p.slotAt d) := by
  intro d0 d _ h
  rw [eval_add (eval_localVar x) (eval_literal k), wordNormalize_eq_of_lt hk256,
    uint256_add_val_mod, h.consts _ hx]
  simp only [PtrLink.slotAt, hsrc, EnvW.val]
  exact congrArg some hb

/-- The root of a constant pointer: the model constant bound to its slot. -/
theorem rootConst_eval {x : String} {p : PtrLink} (hx : (x, EnvW.lit p.slot) ∈ S.consts)
    (hsrc : p.src = none) : ∀ d0 d rt, SRel X S d0 d rt → lookupValue d.bindings x = p.slotAt d :=
  fun _ _ _ h => by rw [h.consts _ hx]; simp [PtrLink.slotAt, hsrc, EnvW.val]

/-- The root of a pointer returned by a call: the model binding holding its slot. -/
theorem rootSrc_eval {x : String} {p : PtrLink} (hsrc : p.src = some x) (hz : p.slot = 0) :
    ∀ d0 d rt, SRel X S d0 d rt → lookupValue d.bindings x = p.slotAt d :=
  fun _ _ _ _ => by simp [PtrLink.slotAt, hsrc, hz]

/-- A struct member at word offset 0 (the model reuses the base slot). -/
theorem slotOK_member0 {pre : List MStmt} {e : MExpr} {cp : CExpr} {p : PtrLink} {ls : List StorageLayout} {ord : Nat} {lay : StorageLayout}
    (hb : SlotOK X S pre e cp p (.struct ls)) (hord : ord < 2 ^ 256)
    (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (0, lay)) :
    SlotOK X S pre e (Expr.index cp (Expr.word ord)) p lay := by
  refine ⟨PtrPath.index hb.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', he, hs, hpr, hres⟩ := hb.2 d0 d rt hR
  have hw := exprEvals_word X.ctx rt ord
  rw [normWord_of_lt hord] at hw
  refine ⟨d', s, idxs ++ [Value.word ord], hx, hR', he, hs, pathResolves_index hpr hw, ?_⟩
  rw [resolveStoragePathSlot_snoc _ _ hres, resolveStoragePathSlot_struct _ hord hf]
  simp only [SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hs, Nat.add_zero,
    normWord_of_lt hs]

/-- A struct member at word offset `off > 0`: the model adds the offset to the base slot. -/
theorem slotOK_member {pre : List MStmt} {e : MExpr} {cp : CExpr} {p : PtrLink} {ls : List StorageLayout} {ord off : Nat} {lay : StorageLayout}
    (hb : SlotOK X S pre e cp p (.struct ls)) (hord : ord < 2 ^ 256)
    (hoff : off < 2 ^ 256)
    (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, lay)) :
    SlotOK X S pre (.add e (.literal off)) (Expr.index cp (Expr.word ord)) p lay := by
  refine ⟨PtrPath.index hb.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', he, hs, hpr, hres⟩ := hb.2 d0 d rt hR
  have hw := exprEvals_word X.ctx rt ord
  rw [normWord_of_lt hord] at hw
  have hv := eval_add (oracle := X.oracle) (fields := X.fields) (d := d') he (eval_literal off)
  rw [wordNormalize_eq_of_lt hoff, uint256_add_val hs hoff] at hv
  refine ⟨d', (s + off) % 2 ^ 256, idxs ++ [Value.word ord], hx, hR', hv, Nat.mod_lt _ (by decide),
    pathResolves_index hpr hw, ?_⟩
  rw [resolveStoragePathSlot_snoc _ _ hres, resolveStoragePathSlot_struct _ hord hf]
  simp only [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hs]

/-- The model's scratch memory after `mstore(0, k); mstore(32, b)`. -/
theorem scratch_mem0 (w : Verity.ContractState) (k b : Verity.Core.Uint256) :
    ((w.writePhysicalMemoryValue 0 k).writePhysicalMemoryValue 32 b).memory 0 = k := by
  unfold Verity.ContractState.writePhysicalMemoryValue
  rw [Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryWord_outside _ _ _ _
    (Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryWord_coherent _ _ _) (by omega)]
  exact Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_at w 0 k

theorem scratch_mem32 (w : Verity.ContractState) (k b : Verity.Core.Uint256) :
    ((w.writePhysicalMemoryValue 0 k).writePhysicalMemoryValue 32 b).memory 32 = b :=
  Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_at _ 32 b

/-- The model's mapping-slot prelude: `mstore(0, key); mstore(32, base); t := keccak(0, 64)`. -/
def mappingSlotTail (t : String) (ek eb : MExpr) : List MStmt :=
  [.mstore (.literal 0) ek, .mstore (.literal 32) eb,
   .letVar t (.keccak256 (.literal 0) (.literal 64))]

theorem eval_after_mstore {d : DenoteState} {e : MExpr} (o v : Nat)
    (he : exprOnlyEnvAndUnwrittenLocals [] e = true) :
    evalExpr X.oracle X.fields { d with world := d.world.writePhysicalMemoryValue o v } e =
      evalExpr X.oracle X.fields d e := by
  have h0 := EnvFixed.refl d
  have h1 : EnvFixed d { d with world := d.world.writePhysicalMemoryValue o v } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  exact eval_stable_of_bindings h0 h1 he fun _ _ => rfl

theorem mappingSlotTail_exec {d : DenoteState} {t : String} {ek eb : MExpr} {vk vb : Nat}
    (hek : evalExpr X.oracle X.fields d ek = some vk) (heb : evalExpr X.oracle X.fields d eb = some vb)
    (hsb : exprOnlyEnvAndUnwrittenLocals [] eb = true) (hk : vk < 2 ^ 256) (hb : vb < 2 ^ 256)
    (hK : MappingKeccakAgrees X.oracle) :
    execStmtList X.oracle X.fields d (mappingSlotTail t ek eb) = .continue
      { d with world := (d.world.writePhysicalMemoryValue 0 vk).writePhysicalMemoryValue 32 vb,
               bindings := bindValue d.bindings t (mappingStorageSlot vb vk) } := by
  have heb' := (eval_after_mstore (d := d) 0 vk hsb).trans heb
  have w0 := wordNormalize_eq_of_lt (show (0 : Nat) < 2 ^ 256 by decide)
  have w32 := wordNormalize_eq_of_lt (show (32 : Nat) < 2 ^ 256 by decide)
  have w64 := wordNormalize_eq_of_lt (show (64 : Nat) < 2 ^ 256 by decide)
  let d1 : DenoteState := { d with world := d.world.writePhysicalMemoryValue 0 vk }
  let d2 : DenoteState := { d1 with world := d1.world.writePhysicalMemoryValue 32 vb }
  have e1 : execStmt X.oracle X.fields d (.mstore (.literal 0) ek) = .continue d1 := by
    rw [exec_mstore (eval_literal 0) hek, w0]
  have e2 : execStmt X.oracle X.fields d1 (.mstore (.literal 32) eb) = .continue d2 := by
    rw [exec_mstore (eval_literal 32) heb', w32]
  have hm := hK d2.world.memory vk vb hk hb
    (by rw [scratch_mem0]; exact wordNormalize_eq_of_lt hk)
    (by rw [scratch_mem32]; exact wordNormalize_eq_of_lt hb)
  have e3 : execStmt X.oracle X.fields d2 (.letVar t (.keccak256 (.literal 0) (.literal 64))) =
      .continue { d2 with bindings := bindValue d2.bindings t (mappingStorageSlot vb vk) } := by
    rw [exec_letVar (eval_keccak (eval_literal 0) (eval_literal 64)), w0, w64, hm]
  rw [mappingSlotTail, execStmtList_cons, e1]
  simp only
  rw [execStmtList_cons, e2]
  simp only
  rw [execStmtList_singleton, e3]

/-- A mapping entry: the model hashes `key ‖ base` in scratch memory, SolidCore indexes the
    mapping with the key. The key may have its own prelude `kpre` (the importer often
    let-binds it), run after the base's; the base's value must survive it. -/
theorem slotOK_mapping {pre kpre : List MStmt} {eb ek : MExpr} {cp ck : CExpr} {p : PtrLink}
    {kty : Ty} {lay : StorageLayout} {bk : Nat} {t : String}
    (hb : SlotOK X S pre eb cp p (.mapping kty lay)) (hk : ExprOK X S kpre ek ck bk true)
    (hbk : bk ≤ 256) (hkty : kty = Ty.uint256 ∨ kty = Ty.address ∨ (kty = Ty.bool ∧ bk ≤ 1))
    (hsb : exprOnlyEnvAndUnwrittenLocals [] eb = true)
    (hsk : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars kpre) eb = true)
    (ht : t ∉ S.mnames) (hK : MappingKeccakAgrees X.oracle) :
    SlotOK X S (pre ++ kpre ++ mappingSlotTail t ek eb) (.localVar t) (Expr.index cp ck) p lay := by
  refine ⟨PtrPath.index hb.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', he, hs, hpr, hres⟩ := hb.2 d0 d rt hR
  obtain ⟨d'', hx0, hR'', vk, hek, hvk, hck⟩ := hk.cont hR'
  have he' : evalExpr X.oracle X.fields d'' eb = some s :=
    (eval_stable hR' hR'' hx0 hsk).trans he
  have hvk' := pow_mono_lt hvk hbk
  refine ⟨_, mappingStorageSlot s vk, idxs ++ [Value.word vk],
    by rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx, hx0]),
      mappingSlotTail_exec hek he' hsb hvk' hs hK],
    ((hR''.mstore 0 vk (by omega)).mstore 32 s (by omega)).bind _ ht, by rw [eval_localVar, lookupValue_bindValue_eq],
    mappingStorageSlot_lt _ _, pathResolves_index hpr hck, ?_⟩
  rw [resolveStoragePathSlot_snoc _ _ hres]
  refine resolveStoragePathSlot_mapping _ hvk' ?_
  rcases hkty with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · have h4 : 2 ^ bk ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) h2
    exact Or.inr (Or.inr ⟨h1, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hvk h4)⟩)

/-- The model's read of a packed member at byte offset `o`, `bytes` wide, at slot `slot`. -/
def packedRead (raw : String) (o bytes : Nat) (slot : MExpr) : MExpr :=
  let x := Compiler.CompilationModel.Expr.storageArrayElement raw slot
  let y := if o = 0 then x else .shr (.literal (8 * o)) x
  if bytes = 32 then y else .bitAnd y (.literal (2 ^ (8 * bytes) - 1))

theorem eval_packedRead {d : DenoteState} {raw : String} {o bytes r : Nat} {slot : MExpr}
    (hr : evalExpr X.oracle X.fields d (.storageArrayElement raw slot) = some r)
    (hr256 : r < 2 ^ 256) (h0 : 0 < bytes) (hfit : o + bytes ≤ 32) :
    evalExpr X.oracle X.fields d (packedRead raw o bytes slot) = some (laneOf r o bytes) := by
  have hy : Denote.evalExpr X.oracle X.fields d (if o = 0 then Compiler.CompilationModel.Expr.storageArrayElement raw slot
      else .shr (.literal (8 * o)) (.storageArrayElement raw slot)) = some (r / 2 ^ (8 * o)) := by
    by_cases ho : o = 0
    · simp [ho, hr]
    · have h8 : 8 * o < 2 ^ 256 := by omega
      rw [if_neg ho, eval_shr (eval_literal _) hr, wordNormalize_eq_of_lt h8]
      simp only [Verity.Core.Uint256.shr, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
      have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
      have hq' : r / 2 ^ (8 * o) < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr256
      rw [hM, Nat.mod_eq_of_lt hr256, Nat.mod_eq_of_lt h8, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt hq']
  have hq : r / 2 ^ (8 * o) < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr256
  by_cases hb : bytes = 32
  · subst hb
    have ho : o = 0 := by omega
    subst ho
    simp only [packedRead, if_true]
    rw [hr, laneOf]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_comm 8 32]
    exact congrArg some (Nat.mod_eq_of_lt hr256).symm
  · have hm : 2 ^ (8 * bytes) - 1 < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [packedRead, if_neg hb]
    rw [eval_bitAnd hy (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hq hm,
      Nat.and_two_pow_sub_one_eq_mod, laneOf]

/-- **Packed (or whole-word) member read** at the end of a pointer path. -/
theorem exprOK_packedRead {pre : List MStmt} {e : MExpr} {b i : CExpr} {p : PtrLink}
    {o bytes : Nat} {cty : Ty} {raw : String}
    (hs : SlotOK X S pre e (Expr.index b i) p (.packedScalar o bytes false cty))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw) (h0 : 0 < bytes) (hfit : o + bytes ≤ 32)
    (hty : ∀ w, w < 2 ^ (8 * bytes) → cty.storageValueFromWord? w = some (Value.word w)) :
    ExprOK X S pre (packedRead raw o bytes e) (Expr.index b i) (8 * bytes) true := by
  intro d0 d rt hR
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hr := eval_raw hraw hR' he hs256
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR'.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  refine Or.inl ⟨d', hx, hR', _, eval_packedRead hr hr256 h0 hfit, laneOf_lt _ _ _,
    exprEvals_ptrPathRead hs.1 (hR.ptr_base hp) hpr ?_ (by simp [Runtime.derefMemoryValue])⟩
  rw [loadStorageBasePath_slot hres, loadStorageLayoutAt_packed h0 (by omega) hr256,
    hty _ (laneOf_lt _ _ _)]

/-- A whole-word member (`uint256`, or an `address` masked to 160 bits). -/
theorem loadStorageLayoutAt_scalar_lane {st : State} {slot : Word} {cty : Ty} {bytes : Nat}
    (hty : (cty = Ty.uint256 ∧ bytes = 32) ∨ (cty = Ty.address ∧ bytes = 20))
    (hraw : st.loadSlot slot < 2 ^ 256) :
    st.loadStorageLayoutAt slot (StorageLayout.scalar cty) =
      .ok (Value.word (laneOf (st.loadSlot slot) 0 bytes)) := by
  rcases hty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [State.loadStorageLayoutAt, StorageLayout.depth, State.loadStorageLayoutAtFuel,
      loadStorageWordAs, Ty.storageValueFromWord?, laneOf]
    exact (Nat.mod_eq_of_lt hraw).symm
  · simp [State.loadStorageLayoutAt, StorageLayout.depth, State.loadStorageLayoutAtFuel,
      loadStorageWordAs, Ty.storageValueFromWord?, laneOf,
      SolidCore.Solidity.Shared.Account.addressWord, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, Nat.mod_eq_of_lt hraw, SolidCore.Solidity.Shared.Account.addressModulus]

/-- **Whole-word member read** (layout `scalar`): `uint256` read raw, `address` masked. -/
theorem exprOK_scalarRead {pre : List MStmt} {e : MExpr} {b i : CExpr} {p : PtrLink}
    {bytes : Nat} {cty : Ty} {raw : String}
    (hs : SlotOK X S pre e (Expr.index b i) p (.scalar cty))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw)
    (hty : (cty = Ty.uint256 ∧ bytes = 32) ∨ (cty = Ty.address ∧ bytes = 20)) :
    ExprOK X S pre (packedRead raw 0 bytes e) (Expr.index b i) (8 * bytes) true := by
  intro d0 d rt hR
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hr := eval_raw hraw hR' he hs256
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR'.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have h0 : 0 < bytes := by rcases hty with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hfit : 0 + bytes ≤ 32 := by rcases hty with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  refine Or.inl ⟨d', hx, hR', _, eval_packedRead hr hr256 h0 hfit, laneOf_lt _ _ _,
    exprEvals_ptrPathRead hs.1 (hR.ptr_base hp) hpr ?_ (by simp [Runtime.derefMemoryValue])⟩
  rw [loadStorageBasePath_slot hres, loadStorageLayoutAt_scalar_lane hty hr256]

/-! ## Booleans -/

theorem notnot_val (v : Nat) :
    Denote.boolWord (decide (Denote.boolWord (decide (v = 0)) = 0)) = if v = 0 then 0 else 1 := by
  by_cases h : v = 0 <;> simp [Denote.boolWord, h]

/-- The model's `!!x` of a bit is the identity. -/
theorem exprOK_notnot {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) (hb : bits ≤ 1) :
    ExprOK X S pre (.logicalNot (.logicalNot e)) ce bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | hrev
  · refine Or.inl ⟨d', hx, hR', v, ?_, hvb, hce⟩
    have h2 : v < 2 := Nat.lt_of_lt_of_le hvb (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hb; simpa using this)
    rw [eval_logicalNot (eval_logicalNot hv), notnot_val]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  · exact Or.inr hrev

/-- **Packed `bool` member**: the model's `!!(lane)` against SolidCore's canonicalising load. -/
theorem exprOK_packedBool {pre : List MStmt} {e : MExpr} {b i : CExpr} {p : PtrLink}
    {o : Nat} {raw : String}
    (hs : SlotOK X S pre e (Expr.index b i) p (.packedScalar o 1 false .bool))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw) (hfit : o + 1 ≤ 32) :
    ExprOK X S pre (.logicalNot (.logicalNot (packedRead raw o 1 e))) (Expr.index b i) 1 true := by
  intro d0 d rt hR
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hr := eval_raw hraw hR' he hs256
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR'.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have hl : laneOf (rt.state.loadSlot s) o 1 < 256 := by simpa using laneOf_lt (rt.state.loadSlot s) o 1
  refine Or.inl ⟨d', hx, hR', _, by rw [eval_logicalNot (eval_logicalNot
    (eval_packedRead hr hr256 (by decide) hfit)), notnot_val], by split <;> decide,
    exprEvals_ptrPathRead hs.1 (hR.ptr_base hp) hpr ?_ (by simp [Runtime.derefMemoryValue])⟩
  rw [loadStorageBasePath_slot hres, loadStorageLayoutAt_packed (by decide) (by decide) hr256]
  simp [Ty.storageValueFromWord?, norm_of_lt (Nat.lt_trans hl (by decide)), Nat.mod_eq_of_lt hl]

/-- **Let-bound slot temporary**: the model binds a slot expression to a fresh name and reads it back. -/
theorem slotOK_letT {pre : List MStmt} {t : String} {e : MExpr} {cp : CExpr} {p : PtrLink}
    {lay : StorageLayout} (hs : SlotOK X S pre e cp p lay) (ht : t ∉ S.mnames) :
    SlotOK X S (pre ++ [.letVar t e]) (.localVar t) cp p lay := by
  refine ⟨hs.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  refine ⟨_, s, idxs, ?_, hR'.bind s ht, ?_, hs256, hpr, hres⟩
  · rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_letVar he]
  · rw [eval_localVar, lookupValue_bindValue_eq]

end VeritySolidCore.Direct
