import VeritySolidCore.Translation

/-!
# Simulation of reads through bound storage pointers

* `packedReadWord_val`, `leafRead_sim`: SolAST's packed read `(raw >> off) & mask` plus
  the type's cleanup is SolidCore's byte-lane load plus `storageValueFromWord?`, for
  every `LeafRead` (unsigned lanes read at `uintN`/`address`/`bool`, whole `uint256`
  words).
* `slot_sim`: a `SlotCorr` path evaluates (SolAST) to the slot word that SolidCore's
  resolution plus layout walk reaches. The mapping step is where `MappingSlotAgrees`
  enters; the struct step uses the layout side condition of `SlotCorr.field`.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel (PackedBits)
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State StorageLayout StorageBase)
open VeritySolidCore.Core

/-! ## Leaves -/

theorem packedReadWord_val {raw : SWord} {offB wB : Nat} (ho : offB < 32) (hw : wB < 32) :
    (packedReadWord raw (some { offset := 8 * offB, width := 8 * wB })).val =
      laneOf raw.val offB wB := by
  have hs : 8 * offB < 256 := by omega
  have hm : Compiler.CompilationModel.Denote.packedMaskNat { offset := 8 * offB, width := 8 * wB }
      = 2 ^ (8 * wB) - 1 := by
    simp [Compiler.CompilationModel.Denote.packedMaskNat]; omega
  have hlt : raw.val >>> (8 * offB) < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) raw.isLt
  simp only [packedReadWord, hm, Compiler.Proofs.SolidityImport.Solcore.Core.Word.bitAnd,
    Compiler.Proofs.SolidityImport.Solcore.Core.Word.shiftRight,
    Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo, sWordModulus_eq,
    Nat.mod_eq_of_lt (show 8 * offB < 2 ^ 256 by omega), hs, ↓reduceIte]
  have hm2 : (2 ^ (8 * wB) - 1) % 2 ^ 256 = 2 ^ (8 * wB) - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  change (((raw.val >>> (8 * offB)) % 2 ^ 256) &&& ((2 ^ (8 * wB) - 1) % 2 ^ 256)) % 2 ^ 256 = _
  rw [Nat.mod_eq_of_lt hlt, hm2, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hlt),
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rfl

/-- A one-byte lane read as `bool`: both sides canonicalise to `0`/`1`. -/
theorem leafRead_packed_bool {st : State} {slot : Nat} {raw : SWord} {offB : Nat}
    (hraw : st.loadSlot slot = raw.val) (hfit : offB + 1 ≤ 32) :
    let w := SolType.bool.clean (packedReadWord raw (some { offset := 8 * offB, width := 8 * 1 }))
    SolType.bool.inRange w = true ∧
      st.loadStorageLayoutAt slot (.packedScalar offB 1 false .bool) = .ok (Value.word w.val) := by
  intro w
  have hv := packedReadWord_val (raw := raw) (offB := offB) (wB := 1) (by omega) (by omega)
  have hl := laneOf_lt raw.val offB 1
  refine ⟨by simp only [w, SolType.clean]; split <;> rfl, ?_⟩
  rw [loadStorageLayoutAt_packed (by omega) (by omega) (hraw ▸ raw.isLt), hraw]
  have h8 : laneOf raw.val offB 1 < 256 := by simpa using hl
  have h8' : laneOf raw.val offB 1 < 2 ^ 256 := by omega
  simp only [w, SolType.clean, hv]
  by_cases h0 : laneOf raw.val offB 1 = 0
  · simp [h0, SolidCore.Solidity.Source.Ty.storageValueFromWord?,
      Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero,
      norm_of_lt (show (0 : Nat) < 2 ^ 256 by decide)]
  · have hm : laneOf raw.val offB 1 % 256 ≠ 0 := by rw [Nat.mod_eq_of_lt h8]; exact h0
    simp [h0, SolidCore.Solidity.Source.Ty.storageValueFromWord?, norm_of_lt h8', hm,
      Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo, sWordModulus_eq]

/-- A packed lane read at an unsigned type with exactly its width. -/
theorem leafRead_packed_unsigned {st : State} {slot : Nat} {raw : SWord} {offB wB : Nat}
    {ty : SolType} {cty : SolidCore.Solidity.Source.Ty} (hraw : st.loadSlot slot = raw.val)
    (hty : cTy? ty = some cty) (hw : laneFits ty wB = true) (hfit : offB + wB ≤ 32)
    (hn : wB < 32) :
    let w := ty.clean (packedReadWord raw (some { offset := 8 * offB, width := 8 * wB }))
    ty.inRange w = true ∧
      st.loadStorageLayoutAt slot (.packedScalar offB wB false cty) = .ok (Value.word w.val) := by
  intro w
  have hpos : 0 < wB := by
    cases ty <;> simp_all [laneFits, cTy?]
  have hv := packedReadWord_val (raw := raw) (offB := offB) (wB := wB) (by omega) hn
  have hl := laneOf_lt raw.val offB wB
  have hraw' : st.loadSlot slot < 2 ^ 256 := hraw ▸ raw.isLt
  cases ty with
  | uintN n =>
      simp only [laneFits, beq_iff_eq] at hw; subst hw
      simp only [cTy?] at hty
      split at hty
      · cases hty
        have hr : (SolType.uintN (8 * wB)).inRange
            (packedReadWord raw (some { offset := 8 * offB, width := 8 * wB })) = true := by
          simp only [SolType.inRange, decide_eq_true_eq]; omega
        refine ⟨by rw [show w = _ from clean_of_inRange (by simp [isWordTy]; omega) hr]; exact hr, ?_⟩
        rw [loadStorageLayoutAt_packed (by omega) (by omega) hraw', hraw]
        simp [w, clean_of_inRange (ty := .uintN (8 * wB)) (by simp [isWordTy]; omega) hr, hv,
          SolidCore.Solidity.Source.Ty.storageValueFromWord?]
      · cases hty
  | address =>
      simp only [laneFits, beq_iff_eq] at hw; subst hw
      simp only [cTy?, Option.some.injEq] at hty; subst hty
      have hr : SolType.address.inRange
          (packedReadWord raw (some { offset := 8 * offB, width := 8 * 20 })) = true := by
        simp only [SolType.inRange, decide_eq_true_eq]; omega
      refine ⟨by rw [show w = _ from clean_of_inRange (by rfl) hr]; exact hr, ?_⟩
      rw [loadStorageLayoutAt_packed (by omega) (by omega) hraw', hraw]
      have h160 : laneOf raw.val offB 20 < 2 ^ 256 := by omega
      simp [w, clean_of_inRange (ty := .address) rfl hr, hv,
        SolidCore.Solidity.Source.Ty.storageValueFromWord?,
        SolidCore.Solidity.Shared.Account.addressWord, norm_of_lt h160,
        SolidCore.Solidity.Shared.Account.addressModulus]
      simpa using hl
  | bool =>
      simp only [laneFits, beq_iff_eq] at hw; subst hw
      simp only [cTy?, Option.some.injEq] at hty; subst hty
      exact leafRead_packed_bool hraw hfit
  | _ => simp [laneFits] at hw

/-- **Leaf reads**: SolAST's cleaned packed read is SolidCore's load at the end of the
    path, and is in range of its type. -/
theorem leafRead_sim {lay : StorageLayout} {pb : Option PackedBits} {ty : SolType}
    (h : LeafRead lay pb ty) {st : State} {slot : Nat} {raw : SWord}
    (hraw : st.loadSlot slot = raw.val) :
    ty.inRange (ty.clean (packedReadWord raw pb)) = true ∧
      st.loadStorageLayoutAt slot lay = .ok (Value.word (ty.clean (packedReadWord raw pb)).val) := by
  cases h with
  | packed hty hw hfit hn hpb => subst hpb; exact leafRead_packed_unsigned hraw hty hw hfit hn
  | word =>
      have hr : raw.val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
        pow256_eq ▸ raw.isLt
      refine ⟨by simp [SolType.inRange, hr], ?_⟩
      rw [loadStorageLayoutAt_packed (by decide) (by decide) (hraw ▸ raw.isLt), hraw]
      simp [SolidCore.Solidity.Source.Ty.storageValueFromWord?, laneOf, Nat.mod_eq_of_lt hr]

/-! ## Paths -/

/-- The SolidCore key type of a word type is one `resolveStoragePathSlot_mapping` accepts. -/
theorem cTy?_key {kty : SolType} {ckty : SolidCore.Solidity.Source.Ty} {k : SWord}
    (h : cTy? kty = some ckty) (hr : kty.inRange k = true) :
    ckty = .uint256 ∨ ckty = .address ∨ (ckty = .bool ∧ k.val ≤ 1) := by
  cases kty with
  | uintN n => simp only [cTy?] at h; split at h <;> simp_all
  | address => simp_all [cTy?]
  | bool => simp_all [cTy?, SolType.inRange]
  | _ => simp [cTy?] at h

theorem SlotCorr.ptrPath {Γ : TyEnv} {p : SolExpr} {cp : CExpr} {b : PtrBinding}
    {lay : StorageLayout} (h : SlotCorr Γ p cp b lay) : b ∈ Γ.ptrs ∧ PtrPath b.cname cp := by
  induction h with
  | root hb => exact ⟨hb, .var⟩
  | rootVar hb => exact ⟨hb, .var⟩
  | field _ _ _ ih => exact ⟨ih.1, .index ih.2⟩
  | map _ _ _ _ ih => exact ⟨ih.1, .index ih.2⟩

theorem lookupStorageBase_of_ptrRel {Γ : TyEnv} {sx : _} {rt : Runtime} (h : PtrRel Γ sx rt)
    {b : PtrBinding} (hb : b ∈ Γ.ptrs) :
    rt.lookupStorageBase? b.cname = some (StorageBase.slot b.slot.val b.layout) := by
  simp [Runtime.lookupStorageBase?, (h b hb).1]

/-- A mapping key evaluates on both sides to the same in-range word. -/
theorem keyCorr_sim {Γ : TyEnv} {key : SolExpr} {ckey : CExpr} {kty : SolType}
    (h : KeyCorr Γ key ckey kty) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) :
    ∃ k : SWord, (evalExpr fuel c oracle assumed st key).toOne = .ok k st ∧
      kty.inRange k = true ∧ ExprEvals ctx rt ckey (Value.word k.val) rt := by
  cases h with
  | var hx hty =>
      obtain ⟨v, hv, hrel, hr⟩ := hR.locals _ _ hx
      rw [valRel_word hty] at hrel; subst hrel
      exact ⟨_, by simp [clean_of_inRange hty hr], hr, exprEvals_var_word hv⟩

/-- **Path simulation**: SolAST's slot arithmetic computes the slot SolidCore's pointer
    resolution and layout walk reach. -/
theorem slot_sim {Γ : TyEnv} {p : SolExpr} {cp : CExpr} {b : PtrBinding} {lay : StorageLayout}
    (h : SlotCorr Γ p cp b lay) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) (hR : StateRel Γ st ctx rt) :
    ∃ s : SWord, (evalExpr fuel c oracle assumed st p).toOne = .ok s st ∧
      ∃ idxs, PathResolves ctx rt cp b.slot.val b.layout idxs ∧
        State.resolveStoragePathSlot rt.state b.slot.val b.layout idxs = .ok (s.val, lay) := by
  induction h with
  | @root b hb sn =>
      exact ⟨b.slot, by simp, [], pathResolves_var (lookupStorageBase_of_ptrRel hR.ptrs hb),
        by simp [State.resolveStoragePathSlot]⟩
  | @rootVar b x hb hx sn =>
      refine ⟨b.slot, ?_, [], pathResolves_var (lookupStorageBase_of_ptrRel hR.ptrs hb),
        by simp [State.resolveStoragePathSlot]⟩
      simp [(hR.ptrs _ hb).2 _ hx]
  | @field p cp b ls ord off lay ty _ hord hf ih =>
      obtain ⟨s, hs, idxs, hres, hwalk⟩ := ih
      refine ⟨Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo (s.val + off),
        by simp [hs], idxs ++ [Value.word ord], ?_, ?_⟩
      · have := exprEvals_word ctx rt ord
        rw [normWord_of_lt hord] at this
        exact pathResolves_index hres this
      · rw [resolveStoragePathSlot_snoc _ _ hwalk, resolveStoragePathSlot_struct _ hord hf]
        simp [SolidCore.Solidity.Source.normWord, Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo,
          sWordModulus_eq, SolidCore.Solidity.Shared.norm, wordModulus_eq]
  | @map p key cp ckey b kty vty ckty lay _ hk hkty hm ih =>
      obtain ⟨s, hs, idxs, hres, hwalk⟩ := ih
      obtain ⟨k, hkev, hkr, hkc⟩ := keyCorr_sim hk (fuel := fuel) (c := c) (oracle := oracle)
        (assumed := assumed) hR
      refine ⟨Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo
        (oracle.mappingSlot s.val k.val), by simp [hs, hkev], idxs ++ [Value.word k.val],
        pathResolves_index hres hkc, ?_⟩
      rw [resolveStoragePathSlot_snoc _ _ hwalk, resolveStoragePathSlot_mapping _ k.isLt
        (cTy?_key hkty hkr)]
      have := hMap hm s k
      rw [pow256_eq] at this
      simp [Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo, sWordModulus_eq, this]

theorem isWordTy_of_cTy {ty : SolType} {cty : SolidCore.Solidity.Source.Ty}
    (h : cTy? ty = some cty) : isWordTy ty = true := by
  cases ty <;> simp_all [cTy?, isWordTy]

theorem LeafRead.isWordTy {lay : StorageLayout} {pb : Option PackedBits} {ty : SolType}
    (h : LeafRead lay pb ty) : isWordTy ty = true := by
  cases h with
  | packed hty => exact isWordTy_of_cTy hty
  | word => rfl

/-- **Read through a bound pointer**: the SolAST storage read and SolidCore's index-chain
    read produce corresponding, in-range values, without state change. -/
theorem pathRead_sim {Γ : TyEnv} {p : SolExpr} {cb ci : CExpr} {b : PtrBinding}
    {lay : StorageLayout} {pb : Option PackedBits} {ty : SolType}
    (h : SlotCorr Γ p (.index cb ci) b lay) (hl : LeafRead lay pb ty) {fuel : Nat}
    {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} {st : SolState}
    {ctx : Context} {rt : Runtime}
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) (hR : StateRel Γ st ctx rt) :
    ∃ w, (evalExpr fuel c oracle assumed st (.storageRead p pb ty)).toOne = .ok w st ∧
      ty.inRange w = true ∧ ∃ v, ExprEvals ctx rt (.index cb ci) v rt ∧ ValRel ty w v := by
  obtain ⟨s, hs, idxs, hres, hwalk⟩ := slot_sim h (fuel := fuel) (c := c) (assumed := assumed)
    hMap hR
  obtain ⟨hb, hpath⟩ := h.ptrPath
  have hraw : rt.state.loadSlot s.val = (st.exec.sload s).val := hR.storage s
  obtain ⟨hr, hload⟩ := leafRead_sim hl hraw
  refine ⟨_, by simp [hs], hr, _, exprEvals_ptrPathRead hpath
    (lookupStorageBase_of_ptrRel hR.ptrs hb) hres
    ((loadStorageBasePath_slot hwalk).trans hload) (by simp [Runtime.derefMemoryValue]), ?_⟩
  exact (valRel_word hl.isWordTy).mpr rfl

end VeritySolidCore.Bridge
