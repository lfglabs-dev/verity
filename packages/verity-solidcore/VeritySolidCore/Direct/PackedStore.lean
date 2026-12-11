import VeritySolidCore.Direct.StoreRules
import VeritySolidCore.Direct.CertExpr

/-!
# Direct rule for writes to packed storage lanes

`$.m.x = v` for a member packed at byte offset `o` with `b` bytes. The model reads the slot,
clears the lane and or-s the masked value shifted into it:
`old := raw[slot]; raw[slot] := (old & clear) | shl(8o, v & (2^(8b) - 1))` (no shift at `o = 0`).
SolidCore stores `wordReplaceBitRange (8o) (8b) old v`. `replace_bits` proves the bitwise form
equal to the arithmetic one.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Bits -/

theorem testBit_clear (s w K i : Nat) :
    (2 ^ s * (2 ^ w * (2 ^ K - 1)) + (2 ^ s - 1)).testBit i =
      (decide (i < s) || (decide (s + w ≤ i) && decide (i < s + w + K))) := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos)]
  by_cases h1 : i < s
  · simp [h1]
  · rw [← Nat.add_zero (2 ^ w * (2 ^ K - 1)), Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos w)]
    by_cases h2 : i - s < w
    · simp [h1, h2]; omega
    · have h3 : s + w ≤ i := by omega
      have h4 : i - s - w < K ↔ i < s + w + K := by omega
      simp [h1, h2, h3, h4]

theorem lane_decomp (old s w : Nat) :
    old = 2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + old / 2 ^ s % 2 ^ w) + old % 2 ^ s := by
  rw [Nat.div_add_mod (old / 2 ^ s), Nat.div_add_mod]

/-- Clearing a lane and or-ing a value into it is arithmetic replacement. -/
theorem replace_bits (old v s w K : Nat) (hold : old < 2 ^ (s + w + K)) (hv : v < 2 ^ w) :
    (old &&& (2 ^ s * (2 ^ w * (2 ^ K - 1)) + (2 ^ s - 1))) ||| (v * 2 ^ s) =
      2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + v) + old % 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  conv => lhs; rw [lane_decomp old s w]
  rw [Nat.testBit_or, Nat.testBit_and, testBit_clear, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s)),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s))]
  by_cases h1 : i < s
  · simp [h1]
  · rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos w)),
      Nat.testBit_two_pow_mul_add _ hv]
    by_cases h2 : i - s < w
    · have h3 : ¬ s + w ≤ i := by omega
      have h4 : s ≤ i := by omega
      simp [h1, h2, h3, h4]
    · have hc : old / 2 ^ s / 2 ^ w < 2 ^ K := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; simpa [Nat.add_assoc] using hold)
      have hb : decide (i < s + w + K) = true ∨
          (old / 2 ^ s / 2 ^ w).testBit (i - s - w) = false := by
        by_cases h3 : i < s + w + K
        · simp [h3]
        · exact Or.inr (Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))))
      have h4 : s ≤ i := by omega
      have h5 : s + w ≤ i := by omega
      have hvf : v.testBit (i - s) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [h1, h2, h4, h5, hvf, decide_false, decide_true, Bool.true_and, Bool.false_or,
        Bool.and_false, Bool.or_false, if_false]
      rcases hb with hb | hb <;> simp [hb]

/-- The model's clear mask of a `w`-bit lane at bit `s` of a word. -/
def laneClear (s w : Nat) : Nat := 2 ^ s * (2 ^ w * (2 ^ (256 - s - w) - 1)) + (2 ^ s - 1)

/-- The model's lane value: the masked value, shifted unless the lane starts at bit 0. -/
def laneVal (s w : Nat) (ev : MExpr) : MExpr :=
  if s = 0 then .bitAnd ev (.literal (2 ^ w - 1))
  else .shl (.literal s) (.bitAnd ev (.literal (2 ^ w - 1)))

theorem lane_result_lt {old v s w : Nat} (hsw : s + w ≤ 256) (hold : old < 2 ^ 256)
    (hv : v < 2 ^ w) :
    2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + v) + old % 2 ^ s < 2 ^ 256 := by
  have hK : s + w + (256 - s - w) = 256 := by omega
  rw [← replace_bits old v s w (256 - s - w) (by rw [hK]; exact hold) hv]
  refine Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left hold) ?_
  calc v * 2 ^ s < 2 ^ w * 2 ^ s := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos s)
    _ = 2 ^ (w + s) := (Nat.pow_add 2 w s).symm
    _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)

/-- SolidCore's lane replacement, arithmetically. -/
theorem wordReplace_lane {old v s w : Nat} (hsw : s + w ≤ 256) (hw : 0 < w)
    (hold : old < 2 ^ 256) (hv : v < 2 ^ w) :
    wordReplaceBitRange s w old v = 2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + v) + old % 2 ^ s := by
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hd := lane_decomp old s w
  have hlt := lane_result_lt hsw hold hv
  have hw0 : (w == 0) = false := by simp; omega
  simp only [wordReplaceBitRange, hw0, Bool.false_eq_true, ↓reduceIte, norm_of_lt hold,
    norm_of_lt hv256, Nat.mod_eq_of_lt hv]
  have e1 : 2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + v) =
      2 ^ s * 2 ^ w * (old / 2 ^ s / 2 ^ w) + v * 2 ^ s := by ring
  have e2 : 2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + old / 2 ^ s % 2 ^ w) =
      2 ^ s * 2 ^ w * (old / 2 ^ s / 2 ^ w) + old / 2 ^ s % 2 ^ w * 2 ^ s := by ring
  have hd' := hd
  rw [e2] at hd'
  have hs : old - old / 2 ^ s % 2 ^ w * 2 ^ s + v * 2 ^ s =
      2 ^ s * (2 ^ w * (old / 2 ^ s / 2 ^ w) + v) + old % 2 ^ s := by rw [e1]; omega
  rw [hs, norm_of_lt hlt]

/-- The model's lane value for `bool`: `!!ev`, shifted unless the lane starts at bit 0. -/
def laneValBool (s : Nat) (ev : MExpr) : MExpr :=
  if s = 0 then .logicalNot (.logicalNot ev)
  else .shl (.literal s) (.logicalNot (.logicalNot ev))

/-- The model's lane value, parameterized by SolidCore packed scalar type (`bool` uses `!!ev`). -/
def laneValTy (ty : Ty) (s w : Nat) (ev : MExpr) : MExpr :=
  match ty with
  | .bool => laneValBool s ev
  | _ => laneVal s w ev

/-- Allowed packed scalar write types and their value width bound (`bits` ≤ `packedMaxBits ty b`). -/
def packedMaxBits (ty : Ty) (b : Nat) : Nat :=
  match ty with
  | .bool => 1
  | .address => 160
  | .enumStorage maxVal => if maxVal < 256 then Nat.log2 (maxVal + 1) else 0
  | _ => 8 * b

/-- Supported packed scalar layouts for lane writes: `uintN`, `address` (20 B), `bool` (1 B),
    and 1-byte `enum` (`maxVal < 256`). -/
def PackedTyOK (ty : Ty) (b : Nat) : Prop :=
  ty = .uint256 ∨ (ty = .address ∧ b = 20) ∨ (ty = .bool ∧ b = 1) ∨
    (∃ maxVal, ty = .enumStorage maxVal ∧ b = 1 ∧ maxVal < 256)

def packedW? : StorageLayout → Option (Nat × Nat × Ty)
  | .packedScalar o b false .uint256 => some (o, b, .uint256)
  | .packedScalar o 20 false .address => some (o, 20, .address)
  | .packedScalar o 1 false .bool => some (o, 1, .bool)
  | .packedScalar o 1 false (.enumStorage maxVal) =>
      if maxVal < 256 then some (o, 1, .enumStorage maxVal) else none
  | _ => none

theorem packedW?_eq {lay : StorageLayout} {o b : Nat} {ty : Ty}
    (h : packedW? lay = some (o, b, ty)) :
    lay = .packedScalar o b false ty ∧ PackedTyOK ty b := by
  unfold packedW? at h; split at h <;> try (cases h; exact ⟨rfl, by simp [PackedTyOK]⟩)
  · split at h
    · cases h; exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl, ‹_›⟩))⟩
    · cases h
  · cases h

private theorem packedMaxBits_le_8b {ty : Ty} {b v : Nat} (hty : PackedTyOK ty b)
    (hv : v < 2 ^ packedMaxBits ty b) : v < 2 ^ (8 * b) := by
  rcases hty with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl, hm⟩ <;>
    simp [packedMaxBits] at hv ⊢
  · exact hv
  · exact hv
  · omega
  · rw [if_pos hm] at hv
    have hlog : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (Nat.succ_ne_zero m)
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hv hlog)) hm

theorem coerce_packedTy {ty : Ty} {b v : Nat} (hty : PackedTyOK ty b)
    (_hb : b ≤ 32) (hv : v < 2 ^ packedMaxBits ty b) :
    ty.coerceValue? (Value.word v) = some (Value.word v) := by
  rcases hty with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl, hm⟩
  · simp [Ty.coerceValue?]
  · simp [Ty.coerceValue?]
  · have hv1 : v < 2 := by simpa [packedMaxBits] using hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  · simp only [packedMaxBits, if_pos hm] at hv
    have hlog : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (Nat.succ_ne_zero m)
    have hvm : v ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hv hlog)
    have hv256 : v < 2 ^ 256 := Nat.lt_trans (Nat.lt_of_le_of_lt hvm hm) (by decide)
    have hm256 : m < 2 ^ 256 := Nat.lt_trans hm (by decide)
    simp [Ty.coerceValue?, norm_of_lt hv256, norm_of_lt hm256, hvm]

/-! ## SolidCore's write of a lane -/

theorem write_path_packedTy {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v : Word} {o b : Nat} {ty : Ty}
    (hty : PackedTyOK ty b) (hb : b ≤ 32)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false ty))
    (hv : v < 2 ^ packedMaxBits ty b) :
    (ResolvedLValue.storageSlotPath root rl idxs).write ctx rt (Value.word v) =
      .ok { rt with
        state := rt.state.storeSlot s
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) v) } := by
  have hv256 : v < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (packedMaxBits_le_8b hty hv) (Nat.pow_le_pow_right (by decide) (by omega))
  have hco := coerce_packedTy hty hb hv
  rcases hty with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl, _⟩ <;>
    simp [ResolvedLValue.write, Runtime.storeStorageBasePathWithDeepClear,
      storageMaterializedValue_word, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
      hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
      State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
      coerceStorageWordAs, Value.forceAbiLazy, hco, Value.asStorageWord?,
      norm_of_lt hv256, solidcore_simps]

theorem write_path_packed {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v : Word} {o b : Nat}
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false .uint256))
    (hv : v < 2 ^ 256) :
    (ResolvedLValue.storageSlotPath root rl idxs).write ctx rt (Value.word v) =
      .ok { rt with
        state := rt.state.storeSlot s
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) v) } := by
  simp [ResolvedLValue.write, Runtime.storeStorageBasePathWithDeepClear,
    storageMaterializedValue_word, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
    norm_of_lt hv, solidcore_simps]

theorem write_path_packed_nosign {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v : Word} {o b : Nat} {ty : Ty}
    (hty : PackedTyOK ty b) (hb : b ≤ 32)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false ty))
    (hv : v < 2 ^ packedMaxBits ty b) :
    rt.storeStorageBasePathWithDeepClear ctx (.slot root rl) idxs (Value.word v) false =
      .ok { rt with
        state := rt.state.storeSlot s
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) v) } := by
  have hv256 : v < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (packedMaxBits_le_8b hty hv) (Nat.pow_le_pow_right (by decide) (by omega))
  have hco := coerce_packedTy hty hb hv
  rcases hty with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl, _⟩ <;>
    simp [Runtime.storeStorageBasePathWithDeepClear,
      storageMaterializedValue_word, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
      hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
      State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
      coerceStorageWordAs, Value.forceAbiLazy, hco, Value.asStorageWord?,
      norm_of_lt hv256, solidcore_simps]

/-! ## The model's lane update -/

theorem laneClear_lt (s w : Nat) (hsw : s + w ≤ 256) : laneClear s w < 2 ^ 256 := by
  have h := testBit_clear s w (256 - s - w)
  have hK : s + w + (256 - s - w) = 256 := by omega
  unfold laneClear
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [h]; simp; omega

theorem eval_laneVal {d : DenoteState} {ev : MExpr} {v s w : Nat} (hsw : s + w ≤ 256)
    (hv : Denote.evalExpr X.oracle X.fields d ev = some v) (hvw : v < 2 ^ w) :
    Denote.evalExpr X.oracle X.fields d (laneVal s w ev) = some (v * 2 ^ s) := by
  have hm : 2 ^ w - 1 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hvw (Nat.pow_le_pow_right (by decide) (by omega))
  have hand : Denote.evalExpr X.oracle X.fields d (.bitAnd ev (.literal (2 ^ w - 1))) = some v := by
    rw [eval_bitAnd hv (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hv256 hm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hvw]
  unfold laneVal
  split
  · rename_i h0; rw [hand, h0, Nat.pow_zero, Nat.mul_one]
  · have hvs : v * 2 ^ s < 2 ^ 256 :=
      calc v * 2 ^ s < 2 ^ w * 2 ^ s := Nat.mul_lt_mul_of_pos_right hvw (Nat.two_pow_pos s)
        _ = 2 ^ (w + s) := (Nat.pow_add 2 w s).symm
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
    have hs256 : s < 2 ^ 256 := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
      (by decide) (by omega))
    unfold Denote.evalExpr
    rw [eval_literal, hand]
    simp only [Verity.Core.Uint256.shl, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      wordNormalize_eq_of_lt hs256]
    have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
    simp only [hM, Nat.shiftLeft_eq]
    show some (v % 2 ^ 256 * 2 ^ (s % 2 ^ 256) % 2 ^ 256) = some (v * 2 ^ s)
    rw [Nat.mod_eq_of_lt hv256, Nat.mod_eq_of_lt hs256, Nat.mod_eq_of_lt hvs]

theorem eval_laneValBool {d : DenoteState} {ev : MExpr} {v s : Nat} (hs : s + 8 ≤ 256)
    (hv : Denote.evalExpr X.oracle X.fields d ev = some v) (hv1 : v < 2) :
    Denote.evalExpr X.oracle X.fields d (laneValBool s ev) = some (v * 2 ^ s) := by
  have hnn : Denote.evalExpr X.oracle X.fields d (.logicalNot (.logicalNot ev)) = some v := by
    rw [eval_logicalNot (eval_logicalNot hv), notnot_val]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  unfold laneValBool
  split
  · rename_i h0; rw [hnn, h0, Nat.pow_zero, Nat.mul_one]
  · have hv256 : v < 2 ^ 256 := by omega
    have hs256 : s < 2 ^ 256 := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hvs : v * 2 ^ s < 2 ^ 256 :=
      calc v * 2 ^ s < 2 ^ 8 * 2 ^ s := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos s)
        _ = 2 ^ (8 + s) := (Nat.pow_add 2 8 s).symm
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold Denote.evalExpr; rw [eval_literal, hnn]
    simp only [Verity.Core.Uint256.shl, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      wordNormalize_eq_of_lt hs256]
    have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
    simp only [hM, Nat.shiftLeft_eq]
    show some (v % 2 ^ 256 * 2 ^ (s % 2 ^ 256) % 2 ^ 256) = some (v * 2 ^ s)
    rw [Nat.mod_eq_of_lt hv256, Nat.mod_eq_of_lt hs256, Nat.mod_eq_of_lt hvs]

theorem eval_laneValTy {d : DenoteState} {ev : MExpr} {v s b : Nat} {ty : Ty}
    (hty : PackedTyOK ty b)
    (hsb : s + 8 * b ≤ 256) (hv : Denote.evalExpr X.oracle X.fields d ev = some v)
    (hvb : v < 2 ^ packedMaxBits ty b) :
    Denote.evalExpr X.oracle X.fields d (laneValTy ty s (8 * b) ev) = some (v * 2 ^ s) := by
  have h8 := packedMaxBits_le_8b hty hvb
  rcases hty with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl, _⟩
  · exact eval_laneVal hsb hv h8
  · exact eval_laneVal hsb hv h8
  · exact eval_laneValBool hsb hv (by simpa [packedMaxBits] using hvb)
  · exact eval_laneVal hsb hv h8

theorem eval_laneWrite {d : DenoteState} {ev : MExpr} {old : String} {r v s b : Nat} {ty : Ty}
    (hty : PackedTyOK ty b)
    (hsw : s + 8 * b ≤ 256) (hr : lookupValue d.bindings old = r) (hr256 : r < 2 ^ 256)
    (hv : Denote.evalExpr X.oracle X.fields d ev = some v) (hvw : v < 2 ^ packedMaxBits ty b) :
    Denote.evalExpr X.oracle X.fields d
      (.bitOr (.bitAnd (.localVar old) (.literal (laneClear s (8 * b)))) (laneValTy ty s (8 * b) ev)) =
      some (2 ^ s * (2 ^ (8 * b) * (r / 2 ^ s / 2 ^ (8 * b)) + v) + r % 2 ^ s) := by
  have hvw' : v < 2 ^ (8 * b) := packedMaxBits_le_8b hty hvw
  have hc := laneClear_lt s (8 * b) hsw
  have hK : s + 8 * b + (256 - s - 8 * b) = 256 := by omega
  have hvs : v * 2 ^ s < 2 ^ 256 :=
    calc v * 2 ^ s < 2 ^ (8 * b) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hvw' (Nat.two_pow_pos s)
      _ = 2 ^ (8 * b + s) := (Nat.pow_add 2 (8 * b) s).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have ha := eval_bitAnd (oracle := X.oracle) (fields := X.fields) (d := d)
    (a := .localVar old) (b := .literal (laneClear s (8 * b))) (eval_localVar _) (eval_literal _)
  rw [hr, wordNormalize_eq_of_lt hc, uint256_and_val hr256 hc] at ha
  unfold Denote.evalExpr
  rw [ha, eval_laneValTy hty hsw hv hvw]
  rw [← replace_bits r v s (8 * b) (256 - s - 8 * b) (by rw [hK]; exact hr256) hvw']
  exact congrArg some (uint256_or_val (Nat.lt_of_le_of_lt Nat.and_le_left hr256) hvs)

/-! ## The rule -/

/-- The model's read-clear-or-write tail of a lane store. -/
def laneTail (raw old : String) (es ev : MExpr) (o b : Nat) (ty : Ty := .uint256) : List MStmt :=
  [.letVar old (.storageArrayElement raw es),
   .setStorageArrayElement raw es
     (.bitOr (.bitAnd (.localVar old) (.literal (laneClear (8 * o) (8 * b))))
       (laneValTy ty (8 * o) (8 * b) ev))]

/-- The tail on the model side: the lane replaced in the slot. -/
theorem laneTail_exec {d0 d : DenoteState} {rt : Runtime} {raw old : String} {es ev : MExpr}
    {o b s v : Nat} {ty : Ty}
    (hty : PackedTyOK ty b)
    (hR : SRel X S d0 d rt) (hraw : RawField X.fields raw) (hb0 : 0 < b)
    (hob : o + b ≤ 32)
    (hes : evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (hev : evalExpr X.oracle X.fields d ev = some v) (hvb : v < 2 ^ packedMaxBits ty b)
    (hold : old ∉ S.mnames) (heso : exprOnlyEnvAndUnwrittenLocals [old] es = true)
    (hevo : exprOnlyEnvAndUnwrittenLocals [old] ev = true) :
    ∃ d', execStmtList X.oracle X.fields d (laneTail raw old es ev o b ty) = .continue
        { d' with world := d'.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) v)) } ∧
      SRel X S d0 d' rt := by
  have hvb' : v < 2 ^ (8 * b) := packedMaxBits_le_8b hty hvb
  have hr := eval_raw hraw hR hes hs
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR.storage s hs]; exact (Verity.ContractState.storageWords _ _).isLt
  have hR3 := hR.bind (rt.state.loadSlot s) hold
  have hx : execStmtList X.oracle X.fields d [.letVar old (.storageArrayElement raw es)] =
      .continue { d with bindings := bindValue d.bindings old (rt.state.loadSlot s) } := by
    rw [execStmtList_singleton, exec_letVar hr]
  have hes3 := (eval_stable hR hR3 hx (by simpa [stmtListAssignedVars, stmtAssignedVars]
    using heso)).trans hes
  have hev3 := (eval_stable hR hR3 hx (by simpa [stmtListAssignedVars, stmtAssignedVars]
    using hevo)).trans hev
  refine ⟨_, ?_, hR3⟩
  rw [laneTail, execStmtList_cons, exec_letVar hr]
  dsimp only
  rw [execStmtList_singleton, exec_setRaw hraw hes3
    (eval_laneWrite hty (by omega) (lookupValue_bindValue_eq _ _ _) hr256
      hev3 hvb), wordNormalize_eq_of_lt hs, Nat.mul_comm o 8, Nat.mul_comm b 8,
    wordReplace_lane (by omega) (by omega) hr256 hvb']

/-- **`$.path = v`** for a packed `uintN`, `address`, or `bool` lane: the model's
    read-clear-or-write against SolidCore's lane replacement (allowing `Expr.var x` RHS). -/
theorem stmtOK_storePacked {md : Mode} {pv ps : List MStmt} {ev es : MExpr} {cv i : CExpr}
    {lb : LValue} {p : PtrLink} {raw old : String} {bv : Nat} {nr : Bool} {o b : Nat} {ty : Ty}
    (hty : PackedTyOK ty b)
    (hv : ExprOK X S pv ev cv bv nr) (hbv : bv ≤ packedMaxBits ty b) (hb0 : 0 < b) (hob : o + b ≤ 32)
    (hs : SlotOK X S ps es (Expr.index lb.toExpr i) p (.packedScalar o b false ty))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) ev = true)
    (hold : old ∉ S.mnames) (heso : exprOnlyEnvAndUnwrittenLocals [old] es = true)
    (hevo : exprOnlyEnvAndUnwrittenLocals [old] ev = true)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    StmtOK X S S true false md (pv ++ ps ++ laneTail raw old es ev o b ty)
      (.assign (.index lb i) cv) := by
  have hpb : PtrPath p.c lb.toExpr := by cases hs.1 with | index hb => exact hb
  intro d0 d rt hR
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hst).trans hev
    have hvb' : v < 2 ^ packedMaxBits ty b := pow_mono_lt hvb hbv
    have hvb8 : v < 2 ^ (8 * b) := packedMaxBits_le_8b hty hvb'
    obtain ⟨d3, hx3, hR3⟩ := laneTail_exec hty hR2 hraw hb0 hob hes hs256 hev2 hvb' hold heso hevo
    have hcur : rt.state.loadSlot s < 2 ^ 256 := by
      rw [hR2.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
    refine ⟨_, stmtEvals_assign_slotPath (wantsMemoryRef_index hpb (hR.ptr_base hp)) hce
      (resolveWithRuntime_path rfl hpr) (write_path_packedTy hty (by omega) hres hvb')
      (write_path_packed_nosign hty (by omega) hres hvb'), ?_⟩
    rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]), hx3]
    refine ⟨rfl, hR3.storeSlot hs256 ?_ hcb (fun s' hs' => by rw [hsa] at hs'; cases hs'), Shape.refl _ _⟩
    rw [Nat.mul_comm o 8, Nat.mul_comm b 8, wordReplace_lane (by omega) (by omega) hcur hvb8]
    exact lane_result_lt (by omega) hcur hvb8
  · refine ⟨_, stmtEvals_assign_slotPath_rhs_reverts
      (wantsMemoryRef_index hpb (hR.ptr_base hp)) hrev, ?_⟩
    rw [List.append_assoc, execStmtList_append_revertWithData _ hx1]
    exact hrel

/-! ## Reading the model's lane store back -/

def shlM? : MExpr → Option (MExpr × MExpr) | .shl a b => some (a, b) | _ => none
def bitOrM? : MExpr → Option (MExpr × MExpr) | .bitOr a b => some (a, b) | _ => none

theorem shlM?_eq {e a b : MExpr} (h : shlM? e = some (a, b)) : e = .shl a b := by
  unfold shlM? at h; split at h <;> simp_all
theorem bitOrM?_eq {e a b : MExpr} (h : bitOrM? e = some (a, b)) : e = .bitOr a b := by
  unfold bitOrM? at h; split at h <;> simp_all

/-- The masked value of a lane store, read backwards. -/
def unLaneVal (s w : Nat) (val : MExpr) : Option MExpr :=
  if s = 0 then
    match MV.bitAnd? val with
    | some (ev, m) => if MV.lit? m == some (2 ^ w - 1) then some ev else none
    | none => none
  else
    match shlM? val with
    | some (sh, inner) => match MV.bitAnd? inner with
      | some (ev, m) =>
          if MV.lit? sh == some s && MV.lit? m == some (2 ^ w - 1) then some ev else none
      | none => none
    | none => none

theorem unLaneVal_eq {s w : Nat} {val ev : MExpr} (h : unLaneVal s w val = some ev) :
    val = laneVal s w ev := by
  unfold unLaneVal at h
  unfold laneVal
  split at h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    split at h
    · rename_i e m hb
      split at h
      · rename_i hm; cases h
        simp only [beq_iff_eq] at hm
        rw [MV.bitAnd?_eq hb, MV.lit?_eq hm]
      · cases h
    · cases h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    split at h
    · rename_i sh inner hs
      split at h
      · rename_i e m hb
        split at h
        · rename_i hc; cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [shlM?_eq hs, MV.bitAnd?_eq hb, MV.lit?_eq hc.1, MV.lit?_eq hc.2]
        · cases h
      · cases h
    · cases h

/-- The `!!ev` value of a packed `bool` lane store, read backwards. -/
def unLaneValBool (s : Nat) (val : MExpr) : Option MExpr :=
  if s = 0 then MV.notnot? val
  else match shlM? val with
    | some (sh, inner) => if MV.lit? sh == some s then MV.notnot? inner else none
    | none => none

theorem unLaneValBool_eq {s : Nat} {val ev : MExpr} (h : unLaneValBool s val = some ev) :
    val = laneValBool s ev := by
  unfold unLaneValBool at h; unfold laneValBool
  split at h
  · rename_i h0; simp only [h0, ↓reduceIte]; exact MV.notnot?_eq h
  · rename_i h0; simp only [h0, ↓reduceIte]
    split at h
    · rename_i sh inner hs
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc
        rw [shlM?_eq hs, MV.lit?_eq hc, MV.notnot?_eq h]
      · cases h
    · cases h

def unLaneValTy (ty : Ty) (s w : Nat) (val : MExpr) : Option MExpr :=
  match ty with
  | .bool => unLaneValBool s val
  | _ => unLaneVal s w val

theorem unLaneValTy_eq {ty : Ty} {s w : Nat} {val ev : MExpr}
    (h : unLaneValTy ty s w val = some ev) : val = laneValTy ty s w ev := by
  cases ty <;> first | exact unLaneValBool_eq h | exact unLaneVal_eq h

/-- The model's lane-store tail, read backwards against the lane `(o, b, ty)`. -/
def unLaneTail (o b : Nat) (s1 s2 : MStmt) (ty : Ty := .uint256) :
    Option (String × String × MExpr × MExpr) := do
  let (old, rd) ← MSV.letVar? s1
  let (raw, es) ← MV.rawRead? rd
  let (raw', es', w) ← MSV.setRaw? s2
  let (x1, val) ← bitOrM? w
  let (lo, cl) ← MV.bitAnd? x1
  let ev ← unLaneValTy ty (8 * o) (8 * b) val
  if raw' == raw && MV.mexprEq es' es && MV.lvar? lo == some old &&
      MV.lit? cl == some (laneClear (8 * o) (8 * b)) then some (raw, old, es, ev) else none

theorem unLaneTail_eq {o b : Nat} {ty : Ty} {s1 s2 : MStmt} {raw old : String} {es ev : MExpr}
    (h : unLaneTail o b s1 s2 ty = some (raw, old, es, ev)) :
    [s1, s2] = laneTail raw old es ev o b ty := by
  simp only [unLaneTail, obind_eq_some] at h
  obtain ⟨⟨old', rd⟩, h1, ⟨raw', es'⟩, h2, ⟨raw'', es'', w⟩, h3, ⟨x1, val⟩, h4, ⟨lo, cl⟩, h5,
    ev', h6, h7⟩ := h
  dsimp only at *
  split at h7
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h7
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, he⟩, hl⟩, hcl⟩ := hc
    rw [MSV.letVar?_eq h1, MV.rawRead?_eq h2, MSV.setRaw?_eq h3, bitOrM?_eq h4, MV.bitAnd?_eq h5,
      unLaneValTy_eq h6, MV.mexprEq_sound he, MV.lvar?_eq hl, MV.lit?_eq hcl]
    rfl
  · cases h7

/-- The last two statements of a slice. -/
def splitLast2 (ms : List MStmt) : Option (List MStmt × MStmt × MStmt) :=
  match ms.reverse with
  | b :: a :: r => some (r.reverse, a, b)
  | _ => none

theorem splitLast2_eq {ms body : List MStmt} {a b : MStmt}
    (h : splitLast2 ms = some (body, a, b)) : ms = body ++ [a, b] := by
  unfold splitLast2 at h
  split at h
  · rename_i b' a' r hr
    cases h
    rw [← List.reverse_reverse ms, hr]; simp
  · cases h

/-- A packed `uint256`-typed lane. -/
def packedU? : StorageLayout → Option (Nat × Nat)
  | .packedScalar o b false .uint256 => some (o, b)
  | _ => none

theorem packedU?_eq {lay : StorageLayout} {o b : Nat} (h : packedU? lay = some (o, b)) :
    lay = .packedScalar o b false .uint256 := by
  unfold packedU? at h; split at h <;> simp_all

end VeritySolidCore.Direct
