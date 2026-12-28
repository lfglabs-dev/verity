import VeritySolidCore.Direct.Bytes.Selector

/-!
# SolidCore ABI encoding and decoding lemmas (`AbiEncode`)

General value-type list lemmas for SolidCore's `abiEncodeValues?`, `abiEncodePackedValues?`,
and `abiDecodeValuesWithCleanupsAtExcept?`:
- Single static-value encoders for `uint256`, `int256`, `address`, `bool`, and `bytesN` (`1 ≤ k ≤ 32`).
- Inductive `nil`, `cons`, and `append` laws for static value-type lists (`abiEncodeValues_static_*`).
- Concrete tuple encoders (`encode_addr_addr_b4`, `encode_addr_bytes`) and packed concatenation
  (`packed_concat`).
- Static word tuple decoders (`decode_one_word`, `decode_two_words`, `decode_three_words`).
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source

/-! ## Single static-value encoders -/

/-- Encoding a `uint256` word produces `w32 v`. -/
theorem abiStatic_uint256 (v : Nat) :
    abiEncodeStaticValue? Ty.uint256 (Value.word v) = some (w32 v) := by
  simp [abiEncodeStaticValue?, abiStaticBytes?, w32]

/-- Encoding an `int256` word produces `w32 v`. -/
theorem abiStatic_int256 (v : Nat) :
    abiEncodeStaticValue? Ty.int256 (Value.word v) = some (w32 v) := by
  simp [abiEncodeStaticValue?, abiStaticBytes?, w32]

/-- Encoding an `address` (`a < 2^160`) produces `w32 a`. -/
theorem abiStatic_address (a : Nat) (ha : a < 2 ^ 160) :
    abiEncodeStaticValue? Ty.address (Value.word a) = some (w32 a) := by
  have ha' : SolidCore.Solidity.Shared.norm a <
      1461501637330902918203684832716283019655932542976 := by
    rw [VeritySolidCore.Core.norm_of_lt (by omega)]; omega
  simp [abiEncodeStaticValue?, abiStaticBytes?, abiAddressFits, ha', w32]

/-- Encoding a `bool` (`b < 2`) produces `w32 b`. -/
theorem abiStatic_bool (b : Nat) (hb : b < 2) :
    abiEncodeStaticValue? Ty.bool (Value.word b) = some (w32 b) := by
  have hcase : b = 0 ∨ b = 1 := by omega
  rcases hcase with rfl | rfl <;>
    simp [abiEncodeStaticValue?, abiStaticBytes?, wordEq, SolidCore.Solidity.Shared.norm,
      VeritySolidCore.Core.wordModulus_eq, w32]

/-- Encoding a `bytes k` (`1 ≤ k ≤ 32`, `s < 2^(8*k)`) produces its right-padded 32 bytes,
    which equals `w32 (s * 2^(8*(32 - k)))`. -/
theorem abiStatic_fixedBytes (k s : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 32) (hs : s < 2 ^ (8 * k)) :
    abiEncodeStaticValue? (Ty.fixedBytes k) (Value.fixedBytes k s) =
      some (wordToBytesBE k s ++ List.replicate (32 - k) 0) := by
  have hlt256 : s < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
  have hfits : abiFixedBytesFits k s = true := by
    simp only [abiFixedBytesFits, SolidCore.Solidity.Source.wordBytes,
      VeritySolidCore.Core.norm_of_lt hlt256, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, decide_eq_true hk2⟩, hs⟩
  simp [abiEncodeStaticValue?, abiStaticBytes?, hfits, SolidCore.Solidity.Source.wordBytes]

/-! ## Inductive static-tuple encoding -/

/-- For a list of non-dynamic types, `abiEncodeValuesAux?` produces an empty tail and is
    independent of the starting dynamic offset. -/
theorem abiEncodeValuesAux_static_offset_irrel :
    ∀ {tys : List Ty} {vs : List Value} {o₁ o₂ : Nat} {heads : List Byte},
      (∀ t ∈ tys, Ty.isDynamicAbi t = false) →
      abiEncodeValuesAux? tys vs o₁ = some (heads, [], o₁) →
      abiEncodeValuesAux? tys vs o₂ = some (heads, [], o₂)
  | [], [], _, _, _, _, h => by simp [abiEncodeValuesAux?] at h ⊢; exact h
  | t :: tys, v :: vs, o₁, o₂, heads, hdyn, h => by
      have ht : Ty.isDynamicAbi t = false := hdyn t (List.mem_cons_self ..)
      have hrest : ∀ u ∈ tys, Ty.isDynamicAbi u = false :=
        fun u hu => hdyn u (List.mem_cons_of_mem _ hu)
      simp only [abiEncodeValuesAux?, ht, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : abiEncodeStaticValue? t v with
      | none => simp [h1] at h
      | some hd =>
          cases h2 : abiEncodeValuesAux? tys vs o₁ with
          | none => simp [h1, h2] at h
          | some p =>
              rcases p with ⟨hds, tls, fo⟩
              simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [abiEncodeValuesAux_static_offset_irrel hrest h2]
  | [], _ :: _, _, _, _, _, h => by simp [abiEncodeValuesAux?] at h
  | _ :: _, [], _, _, _, _, h => by simp [abiEncodeValuesAux?] at h

/-- Empty list encodes to `[]`. -/
theorem abiEncodeValues_nil : abiEncodeValues? [] [] = some [] := by
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, abiEncodeValuesAux?]

/-- Helper: for a static type list, `abiEncodeValuesAux?` always returns an empty tail and
    leaves `offset` unchanged. -/
private theorem abiEncodeValuesAux_static_tail :
    ∀ {tys : List Ty} {vs : List Value} {o fo : Nat} {hds tls : List Byte},
      (∀ t ∈ tys, Ty.isDynamicAbi t = false) →
      abiEncodeValuesAux? tys vs o = some (hds, tls, fo) → tls = [] ∧ fo = o
  | [], [], _, _, _, _, _, h => by simp [abiEncodeValuesAux?] at h; exact ⟨h.2.1, h.2.2.symm⟩
  | [], _ :: _, _, _, _, _, _, h => by simp [abiEncodeValuesAux?] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [abiEncodeValuesAux?] at h
  | t :: ts, v :: vs', o, fo, hds, tls, hdyn, h => by
      have ht := hdyn t (List.mem_cons_self ..)
      simp only [abiEncodeValuesAux?, ht, Bool.false_eq_true, ite_false] at h
      cases hs : abiEncodeStaticValue? t v with
      | none => simp [hs] at h
      | some hd =>
          cases ha : abiEncodeValuesAux? ts vs' o with
          | none => simp [hs, ha] at h
          | some q =>
              rcases q with ⟨qh, qt, qf⟩
              simp only [hs, ha, Option.some.injEq, Prod.mk.injEq] at h
              have ih := abiEncodeValuesAux_static_tail
                (fun u hu => hdyn u (List.mem_cons_of_mem _ hu)) ha
              exact ⟨h.2.1 ▸ ih.1, h.2.2 ▸ ih.2⟩

/-- Helper: `Ty.listAbiHeadWords?` commutes with list append. -/
private theorem listAbiHeadWords_append :
    ∀ {ts₁ ts₂ : List Ty} {w₁ w₂ : Nat},
      Ty.listAbiHeadWords? ts₁ = some w₁ → Ty.listAbiHeadWords? ts₂ = some w₂ →
      Ty.listAbiHeadWords? (ts₁ ++ ts₂) = some (w₁ + w₂)
  | [], _, _, _, h1, h2 => by
      simp only [Ty.listAbiHeadWords?, Option.some.injEq] at h1
      subst h1; simpa using h2
  | a :: as, ts₂, w₁, w₂, h1, h2 => by
      simp only [Ty.listAbiHeadWords?, bind, Option.bind] at h1
      cases ha : Ty.abiHeadWords? a with
      | none => simp [ha] at h1
      | some wa =>
          cases has : Ty.listAbiHeadWords? as with
          | none => simp [ha, has] at h1
          | some was =>
              simp only [ha, has, Option.some.injEq] at h1
              subst h1
              simp [Ty.listAbiHeadWords?, ha, listAbiHeadWords_append has h2, Nat.add_assoc]

/-- Helper: when every type is static, `abiEncodeValues?` succeeds iff `listAbiHeadWords?`
    and `abiEncodeValuesAux?` (at offset 0) succeed with empty tail. -/
theorem abiEncodeValues_static_iff {tys : List Ty} {vs : List Value} {bs : List Byte}
    (hdyn : ∀ t ∈ tys, Ty.isDynamicAbi t = false)
    (hhw : ∃ w, Ty.listAbiHeadWords? tys = some w) :
    abiEncodeValues? tys vs = some bs ↔ abiEncodeValuesAux? tys vs 0 = some (bs, [], 0) := by
  obtain ⟨w, hw⟩ := hhw
  constructor
  · intro h
    simp only [abiEncodeValues?, hw, bind, Option.bind] at h
    cases haux : abiEncodeValuesAux? tys vs (wordBytes * w) with
    | none => simp [haux] at h
    | some p =>
        rcases p with ⟨hds, tls, fo⟩
        obtain ⟨rfl, rfl⟩ := abiEncodeValuesAux_static_tail hdyn haux
        simp only [haux, List.append_nil, Option.some.injEq] at h
        subst h
        exact abiEncodeValuesAux_static_offset_irrel hdyn haux
  · intro h
    simp only [abiEncodeValues?, hw, bind, Option.bind,
      abiEncodeValuesAux_static_offset_irrel hdyn h, List.append_nil]

/-- Cons rule for static `abiEncodeValues?`. -/
theorem abiEncodeValues_static_cons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    {hb bs : List Byte}
    (ht : Ty.isDynamicAbi t = false) (hts : ∀ u ∈ ts, Ty.isDynamicAbi u = false)
    (htw : ∃ w, Ty.abiHeadWords? t = some w) (htsw : ∃ w, Ty.listAbiHeadWords? ts = some w)
    (hv : abiEncodeStaticValue? t v = some hb) (hvs : abiEncodeValues? ts vs = some bs) :
    abiEncodeValues? (t :: ts) (v :: vs) = some (hb ++ bs) := by
  obtain ⟨w1, hw1⟩ := htw
  obtain ⟨w2, hw2⟩ := htsw
  have hdyn : ∀ u ∈ t :: ts, Ty.isDynamicAbi u = false := by
    intro u hu; rcases List.mem_cons.mp hu with rfl | hu'; exact ht; exact hts u hu'
  have hhw : Ty.listAbiHeadWords? (t :: ts) = some (w1 + w2) := by
    simp [Ty.listAbiHeadWords?, hw1, hw2]
  rw [abiEncodeValues_static_iff hdyn ⟨w1 + w2, hhw⟩]
  rw [abiEncodeValues_static_iff hts ⟨w2, hw2⟩] at hvs
  simp [abiEncodeValuesAux?, ht, hv, hvs]

/-- Append rule for two static `abiEncodeValues?` lists. -/
theorem abiEncodeValues_static_append :
    ∀ {ts₁ ts₂ : List Ty} {vs₁ vs₂ : List Value} {bs₁ bs₂ : List Byte},
      (∀ u ∈ ts₁, Ty.isDynamicAbi u = false) → (∀ u ∈ ts₂, Ty.isDynamicAbi u = false) →
      (∃ w, Ty.listAbiHeadWords? ts₁ = some w) → (∃ w, Ty.listAbiHeadWords? ts₂ = some w) →
      abiEncodeValues? ts₁ vs₁ = some bs₁ → abiEncodeValues? ts₂ vs₂ = some bs₂ →
      abiEncodeValues? (ts₁ ++ ts₂) (vs₁ ++ vs₂) = some (bs₁ ++ bs₂)
  | [], _, [], _, _, _, _, _, _, _, h1, h2 => by
      simp only [abiEncodeValues_nil, Option.some.injEq] at h1
      subst h1; simpa using h2
  | [], _, _ :: _, _, _, _, _, _, _, _, h1, _ => by
      simp [abiEncodeValues?, Ty.listAbiHeadWords?, abiEncodeValuesAux?] at h1
  | _ :: _, _, [], _, _, _, _, _, ⟨w, hw⟩, _, h1, _ => by
      simp [abiEncodeValues?, hw, abiEncodeValuesAux?] at h1
  | t :: ts₁, ts₂, v :: vs₁, vs₂, bs₁, bs₂, hd1, hd2, ⟨w1, hw1⟩, ⟨w2, hw2⟩, h1, h2 => by
      have ht := hd1 t (List.mem_cons_self ..)
      have hts1 : ∀ u ∈ ts₁, Ty.isDynamicAbi u = false :=
        fun u hu => hd1 u (List.mem_cons_of_mem _ hu)
      simp only [Ty.listAbiHeadWords?, bind, Option.bind] at hw1
      cases htw : Ty.abiHeadWords? t with
      | none => simp [htw] at hw1
      | some wt =>
          cases htsw : Ty.listAbiHeadWords? ts₁ with
          | none => simp [htw, htsw] at hw1
          | some wts =>
              simp only [htw, htsw, Option.some.injEq] at hw1
              subst hw1
              have h1' := (abiEncodeValues_static_iff hd1
                ⟨wt + wts, by simp [Ty.listAbiHeadWords?, htw, htsw]⟩).mp h1
              simp only [abiEncodeValuesAux?, ht, Bool.false_eq_true, ite_false] at h1'
              cases hsv : abiEncodeStaticValue? t v with
              | none => simp [hsv] at h1'
              | some hb =>
                  cases haux : abiEncodeValuesAux? ts₁ vs₁ 0 with
                  | none => simp [hsv, haux] at h1'
                  | some p =>
                      rcases p with ⟨hds, tls, fo⟩
                      simp only [hsv, haux, Option.some.injEq, Prod.mk.injEq] at h1'
                      obtain ⟨rfl, rfl, rfl⟩ := h1'
                      have hvs1 := (abiEncodeValues_static_iff hts1 ⟨wts, htsw⟩).mpr haux
                      have ih := abiEncodeValues_static_append hts1 hd2 ⟨wts, htsw⟩ ⟨w2, hw2⟩ hvs1 h2
                      have hd_app : ∀ u ∈ ts₁ ++ ts₂, Ty.isDynamicAbi u = false := by
                        intro u hu; rcases List.mem_append.mp hu with h | h
                        exact hts1 u h; exact hd2 u h
                      simpa [List.append_assoc] using
                        abiEncodeValues_static_cons ht hd_app ⟨wt, htw⟩
                          ⟨wts + w2, listAbiHeadWords_append htsw hw2⟩ hsv ih

/-! ## Concrete ABI encoding and decoding lemmas -/

/-- `abi.encode(address, address, bytes4)` (3-word static tuple). -/
theorem encode_addr_addr_b4 (c t s : Nat) (hc : c < 2 ^ 160) (ht : t < 2 ^ 160)
    (hs : s < 2 ^ 32) :
    abiEncodeValues? [Ty.address, Ty.address, Ty.fixedBytes 4]
        [Value.word c, Value.word t, Value.fixedBytes 4 s] =
      some (w32 c ++ w32 t ++ (wordToBytesBE 4 s ++ List.replicate 28 0)) := by
  have h1 := abiStatic_address c hc
  have h2 := abiStatic_address t ht
  have h3 := abiStatic_fixedBytes 4 s (by omega) (by omega) hs
  have hs3 := abiEncodeValues_static_cons (t := Ty.fixedBytes 4) (ts := [])
    (by decide) (by simp) ⟨1, by decide⟩ ⟨0, rfl⟩ h3 abiEncodeValues_nil
  have hs2 := abiEncodeValues_static_cons (t := Ty.address) (ts := [Ty.fixedBytes 4])
    (by decide) (by simp [Ty.isDynamicAbi]) ⟨1, by decide⟩ ⟨1, by decide⟩ h2 hs3
  have hs1 := abiEncodeValues_static_cons (t := Ty.address) (ts := [Ty.address, Ty.fixedBytes 4])
    (by decide) (by simp [Ty.isDynamicAbi]) ⟨1, by decide⟩ ⟨2, by decide⟩ h1 hs2
  simpa [List.append_assoc] using hs1

/-- `abi.encode(address, bytes)` (head word + offset 64 + length + right-padded bytes). -/
theorem encode_addr_bytes (c : Nat) (d : List Nat) (hc : c < 2 ^ 160) :
    abiEncodeValues? [Ty.address, Ty.bytesCalldata] [Value.word c, Value.bytes d] =
      some (w32 c ++ w32 64 ++ (w32 d.length ++ abiPadRightWord d)) := by
  have hc' : SolidCore.Solidity.Shared.norm c <
      1461501637330902918203684832716283019655932542976 := by
    rw [VeritySolidCore.Core.norm_of_lt (by omega)]; omega
  simp [abiEncodeValues?, Ty.listAbiHeadWords?, Ty.abiHeadWords?, Ty.staticAbiHeadWords?,
    abiEncodeValuesAux?, Ty.isDynamicAbi, abiEncodeStaticValue?, abiStaticBytes?,
    abiAddressFits, abiEncodeDynamicPayload?, hc', SolidCore.Solidity.Source.wordBytes, w32]

/-- `abi.encodePacked(ret, new bytes(n))` concatenates `ret` with `n` zero bytes. -/
theorem packed_concat (r : List Nat) (n : Nat) :
    abiEncodePackedValues? [0, 0] [Ty.bytesCalldata, Ty.bytesCalldata]
      [Value.bytes r, Value.bytes (List.replicate n 0)] =
      some (r.map normByte ++ List.replicate n 0) := by
  simp [abiEncodePackedValues?, abiEncodePackedValue?, normByte,
    SolidCore.Solidity.Shared.Account.byte]

/-- Helper: `AbiCleanup.accepts (.uint 256)` accepts any normalized `bytesToWordBE`. -/
private theorem cleanup_uint256_accepts (v : List Byte) :
    ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      SolidCore.Solidity.Shared.norm (bytesToWordBE v)) :=
  Nat.not_le.mpr (lt_of_lt_of_eq (VeritySolidCore.Core.norm_lt (bytesToWordBE v)) (by norm_num))

/-- Decoding a 1-word `(uint256)` tuple from a byte list of length ≥ 32. -/
theorem decode_one_word (p : Nat) (bs : List Nat) (h : 32 ≤ bs.length) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.uint256] [AbiCleanup.uint 256] bs =
      .ok [Value.word (bytesToWordBE ((bs.take 32).map normByte))] := by
  have hn : ¬ bs.length < 32 := by omega
  simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
    Ty.staticAbiHeadWords?, abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
    abiDecodeValueAt?, abiDecodeValueAtWithFuel?, Ty.abiDecodeFuel, readWord?, readBytes?,
    abiDecodeOpt, AbiCleanup.accepts, SolidCore.Solidity.Source.wordBytes, h, hn,
    cleanup_uint256_accepts, bind, Except.bind, pure, Except.pure]

/-- Decoding a 2-word `(uint256, uint256)` tuple from a byte list of length ≥ 64. -/
theorem decode_two_words (p : Nat) (bs : List Nat) (h : 64 ≤ bs.length) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.uint256, Ty.uint256]
      [AbiCleanup.uint 256, AbiCleanup.uint 256] bs =
      .ok [Value.word (bytesToWordBE ((bs.take 32).map normByte)),
           Value.word (bytesToWordBE (((bs.drop 32).take 32).map normByte))] := by
  have h1 : 32 ≤ bs.length := by omega
  have h3 : 32 ≤ bs.length - 32 := by omega
  have h4 : ¬ bs.length < 64 := by omega
  simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
    Ty.staticAbiHeadWords?, abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
    abiDecodeValueAt?, abiDecodeValueAtWithFuel?, Ty.abiDecodeFuel, readWord?, readBytes?,
    abiDecodeOpt, AbiCleanup.accepts, SolidCore.Solidity.Source.wordBytes, h1, h3, h4,
    cleanup_uint256_accepts, bind, Except.bind, pure, Except.pure, List.map_drop]

end VeritySolidCore.Direct.Bytes
