import VeritySolidCore.Direct.EventRules

/-!
# The event encoding agreement: discharging `EventOK`

`eventOK_of_decl`: if the model declares `E` with value-typed parameters, SolidCore's event
declaration has the same parameters (type and `indexed` flag, position by position) and its
topic is the model oracle's Keccak of the model's signature (`EventTopicAgrees`, the Keccak
fact, like `ErrorSelectorAgrees` for errors), then `EventOK X E bits` holds with the
parameters' widths. Topics: the indexed words; data: the non-indexed words, 32 bytes each,
on both sides.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- The Keccak fact for an event signature: the model oracle's hash of the signature is
    SolidCore's topic. Checked by evaluation for the real Keccak oracle. -/
def EventTopicAgrees (oracle : DenoteOracle) (sig : String) (topic : Nat) : Prop :=
  oracleBytesHash oracle sig.toUTF8.data.toList = topic

/-- A model event parameter against a SolidCore event field: same kind, word types; its
    width. -/
def evParamBits (p : EventParam) (f : EventField) : Option Nat :=
  if (p.kind == .indexed) = f.indexed then
    match p.ty, f.ty with
    | .uint256, .uint256 => some 256
    | .uint8, .uint256 => some 8
    | .uint16, .uint256 => some 16
    | .uintN n, .uint256 => if 0 < n ∧ n ≤ 256 then some n else none
    | .address, .address => some 160
    | .bool, .bool => some 1
    | _, _ => none
  else none

/-- `evParamBits`, position by position. -/
def evFieldsBits : List EventParam → List EventField → Option (List Nat)
  | [], [] => some []
  | p :: ps, f :: fs => do
      let b ← evParamBits p f
      let bs ← evFieldsBits ps fs
      some (b :: bs)
  | _, _ => none

/-! ## Bytes of a word -/

theorem foldl_wordToBytesBE (acc : Nat) : ∀ (n v : Nat),
    (wordToBytesBE n v).foldl (fun a b => a * 256 + normByte b) acc =
      acc * 256 ^ n + v % 256 ^ n
  | 0, v => by simp [wordToBytesBE, Nat.mod_one]
  | n + 1, v => by
      rw [wordToBytesBE, List.foldl_append, foldl_wordToBytesBE acc n (v / 256)]
      simp only [List.foldl_cons, List.foldl_nil, normByte, SolidCore.Solidity.Shared.Account.byte,
        Nat.mod_mod]
      rw [Nat.pow_succ, show 256 ^ n * 256 = 256 * 256 ^ n by ring, Nat.mod_mul]
      ring

theorem bytesToWordBE_wordToBytesBE {v : Nat} (hv : v < 2 ^ 256) :
    bytesToWordBE (wordToBytesBE SolidCore.Solidity.Source.wordBytes v) = v := by
  rw [bytesToWordBE, foldl_wordToBytesBE, SolidCore.Solidity.Source.wordBytes]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [Nat.mod_eq_of_lt (by simpa using hv), norm_of_lt hv]

theorem wordToBytesBE_eq_wordBytes (v : Nat) :
    wordToBytesBE SolidCore.Solidity.Source.wordBytes v =
      (Compiler.CompilationModel.Denote.wordBytes v).map UInt8.toNat := by
  have h := wordToBytesBE_eq 32 v
  rw [wordBytes_toNat]
  rw [← h]
  rfl

/-! ## One parameter -/

theorem and_mask_of_lt {w b : Nat} (h : w < 2 ^ b) : w &&& (2 ^ b - 1) = w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- What the declarations' agreement gives for one parameter. -/
structure ParamOK (p : EventParam) (f : EventField) (b : Nat) : Prop where
  kind : (p.kind == .indexed) = f.indexed
  le : b ≤ 256
  word : ∀ w, w < 2 ^ b → eventWord? p.ty w = some w
  bytes : ∀ w, w < 2 ^ b →
    abiStaticBytes? f.ty (Value.word w) = some (wordToBytesBE SolidCore.Solidity.Source.wordBytes w)
  notHashed : Ty.isHashedEventIndexed f.ty = false
  static : Ty.isDynamicAbi f.ty = false
  head : Ty.abiHeadWords? f.ty = some 1
  wordTy : f.ty = .uint256 ∨ f.ty = .address ∨ f.ty = .bool

theorem paramOK_uint {p : EventParam} {f : EventField} {b : Nat}
    (hk : (p.kind == .indexed) = f.indexed)
    (hf : f.ty = .uint256) (hb : b ≤ 256) (hw : ∀ w, w < 2 ^ b → eventWord? p.ty w = some w) :
    ParamOK p f b := by
  refine ⟨hk, hb, hw, fun w _ => ?_, ?_, ?_, ?_, Or.inl hf⟩ <;> rw [hf] <;> rfl

theorem lt256_of {w b : Nat} (h : w < 2 ^ b) (hb : b ≤ 256) : w < 2 ^ 256 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb)

theorem evParamBits_ok {p : EventParam} {f : EventField} {b : Nat}
    (h : evParamBits p f = some b) : ParamOK p f b := by
  unfold evParamBits at h
  split at h
  · rename_i hk
    rcases p with ⟨pn, pt, pk⟩
    rcases f with ⟨ft, fi⟩
    simp only at hk h ⊢
    split at h
    case h_1 =>
      cases h
      exact paramOK_uint hk rfl le_rfl fun w hw => by
        simp [eventWord?, wordNormalize_eq_of_lt hw]
    case h_2 =>
      cases h
      exact paramOK_uint hk rfl (by decide) fun w hw => by
        simp only [eventWord?]
        rw [wordNormalize_eq_of_lt (lt256_of hw (by decide)), and_mask_of_lt hw]
    case h_3 =>
      cases h
      exact paramOK_uint hk rfl (by decide) fun w hw => by
        simp only [eventWord?]
        rw [wordNormalize_eq_of_lt (lt256_of hw (by decide)), and_mask_of_lt hw]
    case h_4 n _ _ =>
      split at h
      · rename_i hn
        cases h
        exact paramOK_uint hk rfl hn.2 fun w hw => by
          simp [eventWord?, hn, wordNormalize_eq_of_lt (lt256_of hw hn.2), and_mask_of_lt hw]
      · cases h
    case h_5 =>
      cases h
      refine ⟨hk, by decide, fun w hw => ?_, fun w hw => ?_, rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
      · simp only [eventWord?]
        rw [wordNormalize_eq_of_lt (lt256_of hw (by decide)), and_mask_of_lt hw]
      · have h160 : w < 2 ^ 160 := hw
        simp only [abiStaticBytes?, abiAddressFits, norm_of_lt (lt256_of hw (by decide)), h160,
          decide_true, if_true]
    case h_6 =>
      cases h
      refine ⟨hk, by decide, fun w hw => ?_, fun (w : Nat) hw => ?_, rfl, rfl, rfl,
        Or.inr (Or.inr rfl)⟩
      · have hw' : (w : Nat) < 2 := hw
        have : w = 0 ∨ w = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · have hw' : (w : Nat) < 2 := hw
        have : w = 0 ∨ w = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    all_goals cases h
  · cases h

/-! ## The data words -/

/-- A non-indexed field type and its word: a word type, encoded as its 32 bytes. -/
def DataOK (ty : Ty) (w : Nat) : Prop :=
  (ty = .uint256 ∨ ty = .address ∨ ty = .bool) ∧
    abiStaticBytes? ty (Value.word w) = some (wordToBytesBE SolidCore.Solidity.Source.wordBytes w)

theorem encodeStatic_word {ty : Ty} (h : ty = .uint256 ∨ ty = .address ∨ ty = .bool) (v : Value) :
    abiEncodeStaticValue? ty v = abiStaticBytes? ty v := by
  rcases h with rfl | rfl | rfl <;> simp [abiEncodeStaticValue?]

theorem encodeAux_words : ∀ {dtys : List Ty} {ds : List Nat} (off : Nat),
    List.Forall₂ DataOK dtys ds →
    abiEncodeValuesAux? dtys (ds.map Value.word) off =
      some (ds.flatMap (wordToBytesBE SolidCore.Solidity.Source.wordBytes), [], off)
  | [], [], _, .nil => by simp [abiEncodeValuesAux?]
  | ty :: tys, w :: ws, off, .cons ⟨hty, hb⟩ t => by
      have hd : Ty.isDynamicAbi ty = false := by rcases hty with rfl | rfl | rfl <;> rfl
      simp only [List.map_cons, abiEncodeValuesAux?, hd, Bool.false_eq_true, if_false,
        encodeStatic_word hty, hb, encodeAux_words off t, List.flatMap_cons]

theorem headWords_words : ∀ {dtys : List Ty} {ds : List Nat}, List.Forall₂ DataOK dtys ds →
    Ty.listAbiHeadWords? dtys = some ds.length
  | [], [], .nil => rfl
  | ty :: tys, _ :: ws, .cons ⟨hty, _⟩ t => by
      have hh : Ty.abiHeadWords? ty = some 1 := by rcases hty with rfl | rfl | rfl <;> rfl
      simp only [Ty.listAbiHeadWords?, hh, headWords_words t, List.length_cons]
      simp [Nat.add_comm]

theorem abiEncodeValues_words {dtys : List Ty} {ds : List Nat} (h : List.Forall₂ DataOK dtys ds) :
    abiEncodeValues? dtys (ds.map Value.word) =
      some (ds.flatMap (wordToBytesBE SolidCore.Solidity.Source.wordBytes)) := by
  simp [abiEncodeValues?, headWords_words h, encodeAux_words _ h]

/-! ## Both sides split the words alike -/

theorem abiEventTopic_word {p : EventParam} {f : EventField} {b w : Nat} (h : ParamOK p f b)
    (hw : w < 2 ^ b) : abiEventTopic? f.ty (Value.word w) = some w := by
  simp only [abiEventTopic?, h.notHashed, Bool.false_eq_true, if_false, h.bytes w hw]
  rw [bytesToWordBE_wordToBytesBE (lt256_of hw h.le)]

theorem encode_split : ∀ {ps : List EventParam} {fs : List EventField} {bits ws : List Nat},
    evFieldsBits ps fs = some bits → WordsFit bits ws →
    ∃ ts ds dtys ivs, splitLog? ps ws = some (ts, ds) ∧
      EventDecl.encodeFields?.encode fs (ws.map Value.word) =
        some (ts, dtys, ds.map Value.word, ivs, ds.map Value.word) ∧ List.Forall₂ DataOK dtys ds
  | [], [], [], [], _, _ => ⟨[], [], [], [], rfl, rfl, .nil⟩
  | p :: ps, f :: fs, bits, w :: ws, h, hfit => by
      simp only [evFieldsBits, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      have hp := evParamBits_ok hb
      obtain ⟨hw, hfit'⟩ := hfit
      obtain ⟨ts, ds, dtys, ivs, h1, h2, h3⟩ := encode_split hbs hfit'
      have hk := hp.kind
      cases hi : f.indexed
      · refine ⟨ts, w :: ds, f.ty :: dtys, ivs, ?_, ?_, .cons ⟨hp.wordTy, hp.bytes w hw⟩ h3⟩
        · rw [hi] at hk
          simp [splitLog?, hp.word w hw, h1, hk]
        · rw [List.map_cons, EventDecl.encodeFields?.encode, h2]
          simp [hi]
      · refine ⟨w :: ts, ds, dtys, Value.word w :: ivs, ?_, ?_, h3⟩
        · rw [hi] at hk
          simp [splitLog?, hp.word w hw, h1, hk]
        · rw [List.map_cons, EventDecl.encodeFields?.encode, h2]
          simp [hi, abiEventTopic_word hp hw]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [evFieldsBits] at h
  | [], [], _ :: _, _, h, _ => by simp [evFieldsBits] at h
  | [], [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _, [], h, hfit => by
      simp only [evFieldsBits, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨b, -, bs, -, rfl⟩ := h
      exact hfit.elim

/-! ## `EventOK` from the declarations -/

theorem evFieldsBits_spec : ∀ {ps : List EventParam} {fs : List EventField} {bits : List Nat},
    evFieldsBits ps fs = some bits → fs.length = bits.length ∧ ∀ b ∈ bits, b ≤ 256
  | [], [], _, h => by simp [evFieldsBits] at h; subst h; exact ⟨rfl, nofun⟩
  | p :: ps, f :: fs, bits, h => by
      simp only [evFieldsBits, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      obtain ⟨h1, h2⟩ := evFieldsBits_spec hbs
      refine ⟨by simp [h1], fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact (evParamBits_ok hb).le
      · exact h2 b' hb'
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [evFieldsBits] at h

theorem untag_words' (ws : List Nat) :
    (ws.map Value.word).map Value.untagFixedBytes = ws.map Value.word := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Value.untagFixedBytes]

theorem eventArgs_val : ∀ {bits ws : List Nat}, WordsFit bits ws → (∀ b ∈ bits, b ≤ 256) →
    (valuesAsEventArgs ws).map (·.val) = ws
  | [], [], _, _ => rfl
  | b :: bs, w :: ws, ⟨hw, hfit⟩, hle => by
      have h256 := lt256_of hw (hle b (List.mem_cons_self ..))
      have ih := eventArgs_val hfit (fun b' h => hle b' (List.mem_cons_of_mem _ h))
      unfold valuesAsEventArgs at ih ⊢
      rw [List.map_cons, List.map_cons, ih]
      simp only [Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
      rw [show Verity.Core.UINT256_MODULUS = 2 ^ 256 from rfl, Nat.mod_eq_of_lt h256]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- **`EventOK` from the two declarations and the signature's Keccak fact.** -/
theorem eventOK_of_decl {X : DCtx} {name : String} {decl : EventDecl} {ed : EventDef}
    {bits : List Nat} {t : Nat} (hd : X.ctx.eventDecl? name = some decl)
    (hm : X.evs.find? (·.name == name) = some ed)
    (hb : evFieldsBits ed.params decl.fields = some bits) (htop : decl.topic? = some t)
    (ht : EventTopicAgrees X.oracle (eventSignature ed) t) : EventOK X name bits := by
  obtain ⟨hlen, hle⟩ := evFieldsBits_spec hb
  refine ⟨decl, hd, hlen, fun rt ws hfit => ?_⟩
  obtain ⟨ts, ds, dtys, ivs, h1, h2, h3⟩ := encode_split hb hfit
  refine ⟨Event.mk name ivs (ds.map Value.word) (t :: ts)
    (ds.flatMap (wordToBytesBE SolidCore.Solidity.Source.wordBytes)), ?_, ?_⟩
  · unfold Runtime.emitEvent
    rw [untag_words', hd]
    simp [htop, EventDecl.encodeFields?, h2, abiEncodeValues_words h3, withLog]
  · simp only [LogAgrees, modelLog?, modelEvent, hm, eventArgs_val hfit hle, h1]
    simp only [EventTopicAgrees] at ht
    rw [ht]
    have hf : (fun w => List.map UInt8.toNat (Denote.wordBytes w)) =
        wordToBytesBE SolidCore.Solidity.Source.wordBytes :=
      funext fun w => (wordToBytesBE_eq_wordBytes w).symm
    simp [hf]

end VeritySolidCore.Direct
