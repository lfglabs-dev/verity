import VeritySolidCore.Direct.CertExpr
import VeritySolidCore.Direct.Round7Rules

/-!
# Soundness of the expression checker

`chkExpr_sound`: an accepted expression certificate proves `ExprOK` for the slices it
checked, by recursion on the certificate, one rule lemma per constructor.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}

/-! ## Inversions of the shape readers -/

theorem unCheckedAddTail_eq {t : String} {tail : List MStmt} {a b : MExpr}
    (h : unCheckedAddTail t tail = some (a, b)) : tail = checkedAddTail t a b := by
  unfold unCheckedAddTail at h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨⟨t1, z⟩, h1, ⟨c, th, el⟩, h2, h⟩ := h
    dsimp only at h
    split at h
    · simp only [obind_eq_some] at h
      obtain ⟨⟨t2, sum⟩, h3, ⟨a', b'⟩, h4, ⟨sum2, a2⟩, h5, u, h6, h7⟩ := h
      cases h7
      dsimp only at *
      have h6' := ensure_eq h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h6'
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hz⟩, hp⟩, hs⟩, ha⟩ := h6'
      rw [MSV.letVar?_eq h1, MSV.ite?_eq h2, MSV.assignVar?_eq h3, MV.lit?_eq hz,
        MSV.isPanicOverflow_eq hp, MV.lt?_eq h5, MV.mexprEq_sound hs, MV.mexprEq_sound ha,
        MV.add?_eq h4]
      rfl
    · cases h
  · cases h

theorem unMask_eq {bytes : Nat} {e y : MExpr} (h : unMask bytes e = some y) :
    e = (if bytes = 32 then y else .bitAnd y (.literal (2 ^ (8 * bytes) - 1))) := by
  unfold unMask at h
  split at h
  · rename_i hb; rw [if_pos hb]; cases h; rfl
  · rename_i hb
    rw [if_neg hb]
    split at h
    · rename_i y' m hm
      split at h
      · rename_i hl; cases h
        simp only [beq_iff_eq] at hl
        rw [MV.bitAnd?_eq hm, MV.lit?_eq hl]
      · cases h
    · cases h

theorem unShift_eq {o : Nat} {y x : MExpr} (h : unShift o y = some x) :
    y = (if o = 0 then x else .shr (.literal (8 * o)) x) := by
  unfold unShift at h
  split at h
  · rename_i ho; rw [if_pos ho]; cases h; rfl
  · rename_i ho
    rw [if_neg ho]
    split at h
    · rename_i a x' hm
      split at h
      · rename_i hl; cases h
        simp only [beq_iff_eq] at hl
        rw [MV.shr?_eq hm, MV.lit?_eq hl]
      · cases h
    · cases h

theorem unRaw_eq {raw : String} {x i : MExpr} (h : unRaw raw x = some i) :
    x = .storageArrayElement raw i := by
  unfold unRaw at h
  split at h
  · rename_i f i' hr
    split at h
    · rename_i hf; cases h
      simp only [beq_iff_eq] at hf
      rw [MV.rawRead?_eq hr, hf]
    · cases h
  · cases h

theorem unPackedRead_eq {raw : String} {o bytes : Nat} {e i : MExpr}
    (h : unPackedRead raw o bytes e = some i) : e = packedRead raw o bytes i := by
  unfold unPackedRead at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, x, hx, hi⟩ := h
  rw [unMask_eq hy, unShift_eq hx, unRaw_eq hi]
  rfl

theorem packedOf_eq {lay : StorageLayout} {o b : Nat} {ty : Ty}
    (h : packedOf lay = some (o, b, ty)) : lay = .packedScalar o b false ty := by
  unfold packedOf at h; split at h
  · cases h; rfl
  · cases h

theorem tyLaneOK_sound {cty : Ty} {bytes : Nat} (h : tyLaneOK cty bytes = true)
    (hb : bytes ≤ 32) :
    ∀ w, w < 2 ^ (8 * bytes) → cty.storageValueFromWord? w = some (Value.word w) := by
  intro w hw
  unfold tyLaneOK at h
  split at h
  · rfl
  · simp only [decide_eq_true_eq] at h
    have h160 : w < 2 ^ 160 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
    have h256 : w < 2 ^ 256 := Nat.lt_trans h160 (by decide)
    have h160' : w < 1461501637330902918203684832716283019655932542976 := by simpa using h160
    simp [Ty.storageValueFromWord?, SolidCore.Solidity.Shared.Account.addressWord,
      SolidCore.Solidity.Shared.Account.addressModulus, norm_of_lt h256, Nat.mod_eq_of_lt h160']
  · cases h

theorem rawFieldOk_sound {fields : List Field} {raw : String} (h : rawFieldOk fields raw = true) :
    RawField fields raw := by
  unfold rawFieldOk at h
  split at h
  · rename_i f slot hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨f, slot, hf, ?_, h.2⟩
    have := h.1
    unfold isU256 at this; split at this <;> simp_all
  · cases h

theorem scalarFieldOK_sound {name : String} {slot : Nat} (h : scalarFieldOK st name = some slot) :
    ∃ f cf, ∃ hs : slot < 2 ^ 256, findFieldWithResolvedSlot st.fields name = some (f, slot) ∧
      f.packedBits = none ∧ f.isTransient = false ∧
      VeritySolidCore.Bridge.FieldFor st.P.storageFields name cf ∧
      VeritySolidCore.Bridge.ScalarU256At cf ⟨slot, hs⟩ := by
  unfold scalarFieldOK at h
  simp only [obind_eq_some] at h
  obtain ⟨⟨f, slot'⟩, hf, cf, hcf, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, ht⟩, hs⟩, hsl⟩, hl⟩, htr⟩, ho⟩, hw⟩ := he'
  refine ⟨f, cf, hs, hf, hp, ht, hcf, ⟨hsl, ?_, htr, ho, hw⟩⟩
  unfold isScalarU256 at hl; split at hl <;> simp_all

/-! ## The recursion -/

theorem split_last {α : Type} : ∀ {l : List α} {a : α}, l.getLast? = some a →
    l = l.dropLast ++ [a]
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; simp [h]
  | x :: y :: l, a, h => by
      have ih := split_last (l := y :: l) (a := a) (by simpa using h)
      rw [List.dropLast_cons_cons, List.cons_append, ← ih]

theorem ord_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  simpa using h

/-- The soundness statement of the expression checker, for one certificate. -/
def ExprSoundFor (X : DCtx) (st : DStatic) (A : DAssume) (S : DScope) (c : ECert) : Prop :=
  ∀ {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool},
    chkExpr st A S c pre e ce = some (b, nr) → ExprOK X S pre e ce b nr

theorem chkExpr_lit_sound {bits : Nat}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.lit bits) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨n, hn, w, hw, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨rfl, rfl⟩, h256⟩, hbits⟩ := he'
  rw [MV.lit?_eq hn, CV.word?_eq hw]
  exact exprOK_lit h256 hbits

theorem chkExpr_local_sound {i : Nat}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.local i) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨l, hl, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨rfl, hfb⟩, hm⟩, hc⟩ := he'
  exact exprOK_read (List.mem_of_getElem? hl) hfb hm hc

theorem chkExpr_cleanup_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.cleanup c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨n, ce'⟩, hc, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  rw [CV.cleanup?_eq hc]
  exact exprOK_cleanup (ih_c hs) he'.1.1 he'.1.2 he'.2

theorem chkExpr_mask_sound {k : Nat} {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.mask k c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨e', m⟩, hb, n, hn, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨rfl, hk⟩, hbk⟩ := he'
  rw [MV.bitAnd?_eq hb, MV.lit?_eq hn]
  exact exprOK_mask (ih_c hs) hk hbk

theorem chkExpr_letT_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.letT c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, last, hlast, ⟨t', e'⟩, hl, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨rfl, hfresh⟩ := he'
  have hpre := split_last hlast
  rw [hpre, MSV.letVar?_eq hl, MV.lvar?_eq ht]
  exact exprOK_let (ih_c hs) (not_mem_of_contains hfresh)

theorem chkExpr_asgT_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.asgT c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, last, hlast, ⟨t', e'⟩, hl, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨rfl, hfresh⟩ := he'
  have hpre := split_last hlast
  rw [hpre, MSV.assignVar?_eq hl, MV.lvar?_eq ht]
  exact exprOK_asg (ih_c hs) (not_mem_of_contains hfresh)

theorem chkExpr_lt_sound {nl : Nat} {cl : ECert} {cr : ECert} (ih_cl : ExprSoundFor X st A S cl)
    (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.lt nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨el, er⟩, hm, ⟨op, a, b'⟩, hc, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩ := he'
  rw [← List.take_append_drop nl pre, MV.lt?_eq hm, CV.binary?_eq hc, isLt_eq hop]
  exact exprOK_binary (binSpec_lt hbl hbr) (ih_cl h1) (ih_cr h2)
    (ord_cases hord) (asgL_eq _ ▸ hst)

theorem chkExpr_gt_sound {nl : Nat} {cl : ECert} {cr : ECert} (ih_cl : ExprSoundFor X st A S cl)
    (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.gt nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨el, er⟩, hm, ⟨op, a, b'⟩, hc, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩ := he'
  rw [← List.take_append_drop nl pre, MV.gt?_eq hm, CV.binary?_eq hc, isGt_eq hop]
  exact exprOK_binary (binSpec_gt hbl hbr) (ih_cl h1) (ih_cr h2)
    (ord_cases hord) (asgL_eq _ ▸ hst)

theorem chkExpr_checkedAdd_sound (hX : Conforms X st A) {nl : Nat} {cl : ECert} {cr : ECert}
    (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.checkedAdd nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, ⟨op, a, b'⟩, hc, ⟨el, er⟩, htail, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he,
    hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩, hfresh⟩, hsl⟩, hsr⟩, hck⟩ := he'
  have hpre : pre = ((pre.take (pre.length - 2)).take nl ++
      (pre.take (pre.length - 2)).drop nl) ++ checkedAddTail t el er := by
    rw [List.take_append_drop, ← unCheckedAddTail_eq htail, List.take_append_drop]
  rw [hpre, MV.lvar?_eq ht, CV.binary?_eq hc, isAdd_eq hop]
  exact exprOK_checkedAdd (ih_cl h1) (ih_cr h2) (ord_cases hord)
    (asgL_eq _ ▸ hst) hbl hbr (not_mem_of_contains hfresh) hsl hsr (hX.chkT hck)

theorem chkExpr_storageField_sound (hX : Conforms X st A)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.storageField) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨f, hf, n, hn, slot, hsl, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨fld, cf, hs, hfind, hp, ht, hcf, hsc⟩ := scalarFieldOK_sound hsl
  rw [MV.storage?_eq hf, CV.storageRef?_eq hn]
  exact exprOK_storageField (hX.fields ▸ hfind) hp ht hs
    (VeritySolidCore.Bridge.storageField?_of_fieldFor hX.layout hcf) hsc

theorem chkExpr_packed_sound (hX : Conforms X st A) {raw : String} {o : Nat} {bytes : Nat}
    {sc : SCert}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.packed raw o bytes sc) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨i, hi, ⟨bb, ix⟩, hix, ⟨p, lay⟩, hs, ⟨o', bytes', cty⟩, hpk, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hty⟩, hraw⟩, h0⟩, hfit⟩ := he'
  obtain ⟨hp, hslot⟩ := chkSlot_sound hX sc hs
  rw [packedOf_eq hpk] at hslot
  rw [CV.index?_eq hix] at hslot ⊢
  rw [unPackedRead_eq hi]
  exact exprOK_packedRead hslot hp (hX.fields ▸ rawFieldOk_sound hraw) h0 hfit
    (tyLaneOK_sound hty (by omega))

theorem chkExpr_widen_sound {bits : Nat} {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.widen bits c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [decide_eq_true_eq] at he'
  exact (ih_c hs).widen he'

theorem isBoolLane_eq {lay : StorageLayout} {o : Nat} (h : isBoolLane lay o = true) :
    lay = .packedScalar o 1 false .bool ∨ (lay = .scalar .bool ∧ o = 0) := by
  unfold isBoolLane at h; split at h
  · simp only [beq_iff_eq] at h; subst h; exact Or.inl rfl
  · simp only [beq_iff_eq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
  · cases h

theorem chkExpr_notnot_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.notnot c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨a, ha, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [decide_eq_true_eq] at he'
  rw [MV.notnot?_eq ha]
  exact exprOK_notnot (ih_c hs) he'

theorem chkExpr_packedBool_sound (hX : Conforms X st A) {raw : String} {o : Nat} {sc : SCert}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.packedBool raw o sc) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨a, ha, i, hi, ⟨bb, ix⟩, hix, ⟨p, lay⟩, hs, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨hb, hraw⟩, hfit⟩ := he'
  obtain ⟨hp, hslot⟩ := chkSlot_sound hX sc hs
  rw [CV.index?_eq hix] at hslot ⊢
  rw [MV.notnot?_eq ha, unPackedRead_eq hi]
  rcases isBoolLane_eq hb with rfl | ⟨rfl, rfl⟩
  · exact exprOK_packedBool hslot hp (hX.fields ▸ rawFieldOk_sound hraw) hfit
  · exact exprOK_scalarBool hslot hp (hX.fields ▸ rawFieldOk_sound hraw)

theorem chkExpr_bit_sound {k : BitK} {nl : Nat} {cl : ECert} {cr : ECert}
    (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.bit k nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨el, er⟩, hm, ⟨op, a, b'⟩, hc, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩ := he'
  rw [← List.take_append_drop nl pre, bitM?_eq hm, CV.binary?_eq hc, BitK.isOp_eq hop]
  exact exprOK_binary (k.spec hbl hbr) (ih_cl h1) (ih_cr h2) (ord_cases hord) (asgL_eq _ ▸ hst)

theorem chkExpr_castFit_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.castFit c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨n, ce'⟩, hc, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  rw [CV.uintCast?_eq hc]
  exact exprOK_castFit (ih_c hs) he'.1.1 he'.1.2 he'.2

theorem chkExpr_castMask_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.castMask c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨n, ce'⟩, hc, ⟨e', m⟩, hb, k, hk, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨rfl, h0⟩, hn⟩, hb'⟩ := he'
  rw [CV.uintCast?_eq hc, MV.bitAnd?_eq hb, MV.lit?_eq hk]
  exact exprOK_castMask (ih_c hs) h0 hn hb'

theorem chkExpr_enumFit_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.enumFit c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨k, ce'⟩, hc, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  rw [CV.enumConv?_eq hc]
  exact exprOK_enumFit (ih_c hs) he'.1 he'.2

theorem chkExpr_ternaryConst_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.ternaryConst c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨k, a, b'⟩, hc, r, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [decide_eq_true_eq] at he'
  rw [CV.ternaryW?_eq hc]
  exact exprOK_ternaryConst he' (ih_c hs)

theorem chkExpr_immutable_sound (hX : Conforms X st A)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S .immutable pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨n, hn, n', hn', ib, hib, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  have hm := List.mem_of_find?_eq_some hib
  have h1 : ib.1 = n := by simpa using List.find?_some hib
  rw [MV.immutable?_eq hn, CV.immutable?_eq hn', ← h1]
  exact exprOK_immutable (hX.imms _ hm)

theorem chkExpr_blockTimestamp_sound (hX : Conforms X st A)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S .blockTimestamp pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨u, hu, hr⟩ := h
  cases hr
  have h' := ensure_eq hu
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
  obtain ⟨⟨⟨rfl, he⟩, hce⟩, ht⟩ := h'
  have he' : e = .blockTimestamp := by cases e <;> simp_all
  have hce' : ce = .env .blockTimestamp := by
    cases ce <;> simp_all
    rename_i w; cases w <;> simp_all
  rw [he', hce']
  exact exprOK_blockTimestamp (hX.usesTime ht)

/-- **Soundness of the expression checker.** -/
theorem unCheckedSubTail_eq {t : String} {tail : List MStmt} {a b : MExpr}
    (h : unCheckedSubTail t tail = some (a, b)) : tail = checkedSubTail t a b := by
  unfold unCheckedSubTail at h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨⟨t1, z⟩, h1, ⟨c, th, el⟩, h2, h⟩ := h
    dsimp only at h
    split at h
    · simp only [obind_eq_some] at h
      obtain ⟨⟨t2, dif⟩, h3, ⟨a', b'⟩, h4, ⟨a2, b2⟩, h5, u, h6, h7⟩ := h
      cases h7
      dsimp only at *
      have h6' := ensure_eq h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h6'
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hz⟩, hp⟩, ha⟩, hb⟩ := h6'
      rw [MSV.letVar?_eq h1, MSV.ite?_eq h2, MSV.assignVar?_eq h3, MV.lit?_eq hz,
        MSV.isPanicOverflow_eq hp, MV.lt?_eq h5, MV.mexprEq_sound ha, MV.mexprEq_sound hb,
        MV.sub?_eq h4]
      rfl
    · cases h
  · cases h

theorem chkExpr_cmp_sound {k : CmpK} {nl : Nat} {cl : ECert} {cr : ECert}
    (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.cmp k nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨el, er⟩, hm, ⟨op, a, b'⟩, hc, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩ := he'
  rw [← List.take_append_drop nl pre, cmpM?_eq hm, CV.binary?_eq hc, CmpK.isOp_eq hop]
  obtain ⟨f, hB⟩ := k.spec (X := X) hbl hbr
  exact exprOK_binary hB (ih_cl h1) (ih_cr h2) (ord_cases hord) (asgL_eq _ ▸ hst)

theorem chkExpr_checkedSub_sound (hX : Conforms X st A) {nl : Nat} {cl : ECert} {cr : ECert}
    (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.checkedSub nl cl cr) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, ⟨op, a, b'⟩, hc, ⟨el, er⟩, htail, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he,
    hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hop, hord⟩, hbl⟩, hbr⟩, hst⟩, hfresh⟩, hsl⟩, hsr⟩, hck⟩ := he'
  have hpre : pre = ((pre.take (pre.length - 2)).take nl ++
      (pre.take (pre.length - 2)).drop nl) ++ checkedSubTail t el er := by
    rw [List.take_append_drop, ← unCheckedSubTail_eq htail, List.take_append_drop]
  rw [hpre, MV.lvar?_eq ht, CV.binary?_eq hc, isSub_eq hop]
  exact exprOK_checkedSub (ih_cl h1) (ih_cr h2) (ord_cases hord)
    (asgL_eq _ ▸ hst) hbl hbr (not_mem_of_contains hfresh) hsl hsr (hX.chkT hck)

theorem chkExpr_scalarRead_sound (hX : Conforms X st A) {raw : String} {bytes : Nat}
    {sc : SCert} {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.scalarRead raw bytes sc) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨i, hi, ⟨bb, ix⟩, hix, ⟨p, lay⟩, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true] at he'
  obtain ⟨hlane, hraw⟩ := he'
  obtain ⟨hp, hslot⟩ := chkSlot_sound hX sc hs
  obtain ⟨cty, rfl, hty⟩ := scalarLaneOK_sound hlane
  rw [CV.index?_eq hix] at hslot ⊢
  rw [unPackedRead_eq hi]
  exact exprOK_scalarRead hslot hp (hX.fields ▸ rawFieldOk_sound hraw) hty

theorem chkExpr_env_sound {w : EnvW}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.env w) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨⟨rfl, hm⟩, hc⟩ := he'
  have hw := envOf?_ok hm
  have hni := envOf?_nonImm hm
  rw [envOf?_eq hm, cenvOf?_eq hc]
  exact exprOK_env hw hni

theorem chkExpr_envLocal_sound {i : Nat}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.envLocal i) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨c, w⟩, hl, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨⟨⟨rfl, hm⟩, hc⟩, hw⟩ := he'
  rw [envMatch_eq hm, CV.var?_eq hc]
  exact exprOK_envLocal (List.mem_of_getElem? hl) hw

/-! ## The arithmetic family -/

theorem chkExpr_arith_sound (hX : Conforms X st A) {k : ArK} {nl : Nat} {cl : ECert}
    {cr : ECert} (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.arith k nl cl cr) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨el, er⟩, hm, ⟨op, a, b'⟩, hc, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨hop, hmode⟩, hord⟩, hbl⟩, hbr⟩, hst⟩ := he'
  have hc' : k.wraps = true → X.ctx.checked = false := fun hw => by
    rw [hX.checked]; simpa [hw] using hmode
  rw [← List.take_append_drop nl pre, arM?_eq hm, CV.binary?_eq hc, ArK.isOp_eq hop]
  exact exprOK_binary (k.spec hbl hbr hc') (ih_cl h1) (ih_cr h2) (ord_cases hord)
    (asgL_eq _ ▸ hst)

theorem chkExpr_cleanupWrap_sound (hX : Conforms X st A) {c : ECert}
    (ih_c : ExprSoundFor X st A S c) {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat}
    {nr : Bool} (h : chkExpr st A S (.cleanupWrap c) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨n, ce'⟩, hc, ⟨e', m⟩, hb, k, hk, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨rfl, h0⟩, hn⟩, hb'⟩, hck⟩ := he'
  rw [CV.cleanup?_eq hc, MV.bitAnd?_eq hb, MV.lit?_eq hk]
  exact exprOK_cleanupWrap (ih_c hs) h0 hn hb' (hX.checked.trans hck)

/-- SolidCore's node of a checked tail. -/
def TK.ce : TK → Nat → CExpr → CExpr → CExpr
  | .mul, _, a, b => .binary .mul a b
  | .div, _, a, b => .binary .div a b
  | .mod, _, a, b => .binary .mod a b
  | .addN, n, a, b => .castOp .uintCleanup n (.binary .add a b)
  | .exp, _, a, b => .binary .exp a b

theorem TK.node?_eq {k : TK} {p : Nat} {ce a b : CExpr} (h : k.node? p ce = some (a, b)) :
    ce = k.ce p a b := by
  cases k <;> simp only [TK.node?] at h <;> split at h <;> try cases h
  all_goals first
    | (rename_i hb; rw [CV.binary?_eq hb]; rfl)
    | skip
  · rename_i n' inner hcl
    split at h
    · rename_i hn; split at h
      · rename_i hb; cases h; simp only [beq_iff_eq] at hn; subst hn
        rw [CV.cleanup?_eq hcl, CV.binary?_eq hb]; rfl
      · cases h
    · cases h

theorem TK.cnode (k : TK) (p : Nat) (a b : CExpr) : CNode X a b (k.ce p a b) := by
  cases k
  · exact cnode_binary nofun nofun
  · exact cnode_binary nofun nofun
  · exact cnode_binary nofun nofun
  · exact CNode.cleanup (cnode_binary (op := .add) nofun nofun)
  · exact cnode_binary nofun nofun

theorem unTail_eq {k : TK} {t : String} {tail : List MStmt} {el er : MExpr} {p : Nat}
    (h : unTail k t tail = some (el, er, p)) :
    tail = k.tail p t el er ∧ (k = .addN → p < 256) := by
  cases k <;> simp only [unTail, Option.map_eq_some_iff] at h
  · obtain ⟨⟨a, b⟩, h1, h2⟩ := h; cases h2; exact ⟨unMulTail_eq h1, nofun⟩
  · obtain ⟨⟨a, b⟩, h1, h2⟩ := h; cases h2; exact ⟨unDivTail_eq h1, nofun⟩
  · obtain ⟨⟨a, b⟩, h1, h2⟩ := h; cases h2; exact ⟨unModTail_eq h1, nofun⟩
  · obtain ⟨h1, h2⟩ := unAddNTail_eq h; exact ⟨h1, fun _ => h2⟩
  · exact ⟨unExpTail_eq h, nofun⟩

theorem TailOK.mono {tail : List MStmt} {el er e : MExpr} {cl cr ce : CExpr}
    {bl br bl' br' bo : Nat} (h : TailOK X S tail el er e cl cr ce bl' br' bo) (hl : bl ≤ bl')
    (hr : br ≤ br') : TailOK X S tail el er e cl cr ce bl br bo :=
  fun d0 d rt va vb hR hva hvb ha hb hcl hcr =>
    h d0 d rt va vb hR hva hvb (pow_mono_lt ha hl) (pow_mono_lt hb hr) hcl hcr

theorem TK.tailOK (hX : Conforms X st A) {k : TK} {p bl br : Nat} {t : String}
    {el er : MExpr} {a b : CExpr} (hok : k.okB st.checked p bl br el a = true)
    (hp : k = .addN → p < 256) (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    TailOK X S (k.tail p t el er) el er (.localVar t) a b (k.ce p a b) bl br (k.bo p bl) := by
  cases k
  · exact tailOK_mul hbl hbr ht hsl hsr (hX.chkT hok)
  · exact tailOK_div hbl hbr ht hsl hsr
  · exact tailOK_mod hbl hbr ht hsl hsr
  · simp only [TK.okB, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hc, h0⟩, hl⟩, hr⟩ := hok
    exact (tailOK_addN h0 (hp rfl) ht hsl hsr (hX.chkT hc)).mono hl hr
  · simp only [TK.okB, Bool.and_eq_true] at hok
    obtain ⟨hc, hB⟩ := hok
    split at hB
    · rename_i B B' hl hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
      obtain ⟨⟨⟨⟨⟨rfl, h1⟩, hBw⟩, hK⟩, hlo⟩, hhi⟩ := hB
      rw [CV.word?_eq hw]
      exact tailOK_exp ⟨hlo, hhi⟩ h1 hBw hK hbr ht hsl hsr (hX.chkT hc) fun d => by
        rw [MV.lit?_eq hl, eval_literal, wordNormalize_eq_of_lt hBw]
    · cases hB

theorem chkExpr_tail_sound (hX : Conforms X st A) {k : TK} {nl : Nat} {cl : ECert}
    {cr : ECert} (ih_cl : ExprSoundFor X st A S cl) (ih_cr : ExprSoundFor X st A S cr)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.tail k nl cl cr) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, ⟨el, er, p⟩, htail, ⟨a, b'⟩, hn, ⟨bl, nl'⟩, h1, ⟨br, nr'⟩, h2, u, he, hr⟩ := h
  cases hr
  try dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨hord, hbl⟩, hbr⟩, hst⟩, hfresh⟩, hsl⟩, hsr⟩, hok⟩ := he'
  obtain ⟨htl, hp⟩ := unTail_eq htail
  have hpre : pre = ((pre.take (pre.length - 2)).take nl ++
      (pre.take (pre.length - 2)).drop nl) ++ k.tail p t el er := by
    rw [List.take_append_drop, ← htl, List.take_append_drop]
  rw [hpre, MV.lvar?_eq ht, TK.node?_eq hn]
  cases hsf : (k == .mul && nl' && nr' && decide (bl + br ≤ 256))
  · exact exprOK_tail (k.cnode p a b')
      (TK.tailOK hX hok hp hbl hbr (not_mem_of_contains hfresh) hsl hsr)
      (ih_cl h1) (ih_cr h2) (ord_cases hord) (asgL_eq _ ▸ hst)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsf
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsum⟩ := hsf
    exact exprOK_mul_safe hsum (ih_cl h1) (ih_cr h2) (asgL_eq _ ▸ hst)
      (not_mem_of_contains hfresh) hsl hsr

theorem chkExpr_maskWord_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.maskWord c) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨e', m⟩, hba, mask, hm, w, hw, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨hb', hw256⟩, hm256⟩, hmask⟩ := he'
  rw [MV.bitAnd?_eq hba, MV.lit?_eq hm, CV.word?_eq hw]
  rw [CV.word?_eq hw] at hs
  exact exprOK_maskWord ((ih_c hs).widen hb') hw256 hm256 hmask

theorem chkExpr_lnot_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.lnot c) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr] at h
  split at h
  · rename_i ce'
    simp only [obind_eq_some] at h
    obtain ⟨_, h0, h⟩ := h
    cases h0
    split at h
    · rename_i e'
      simp only [obind_eq_some] at h
      obtain ⟨_, h1, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
      cases h1; cases hr
      exact exprOK_lnot (ih_c hs) (by simpa using ensure_eq he)
    · rename_i e'
      simp only [obind_eq_some] at h
      obtain ⟨_, h1, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
      cases h1; cases hr
      exact exprOK_lnotEq0 (ih_c hs) (by simpa using ensure_eq he)
    · simp at h
  · simp at h

theorem chkExpr_neZeroBool_sound {c cz : ECert} (ih_c : ExprSoundFor X st A S c)
    (ih_cz : ExprSoundFor X st A S cz) {pre : List MStmt} {e : MExpr} {ce : CExpr}
    {b : Nat} {nr : Bool} (h : chkExpr st A S (.neZeroBool c cz) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨op, a, zr⟩, hbin, ⟨b', nr'⟩, hc, ⟨bz, nrz⟩, hcz, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨hop, rfl⟩, rfl⟩, hb⟩, hbz⟩ := he'
  rw [CV.binary?_eq hbin, CmpK.isOp_eq hop]
  exact exprOK_neZeroBool (ih_c hc) hb ((ih_cz hcz).widen hbz)

theorem chkExpr_notEq0Bool_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.notEq0Bool c) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr] at h
  split at h
  · rename_i e'
    simp only [obind_eq_some] at h
    obtain ⟨_, h0, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
    cases h0; cases hr
    exact exprOK_notEq0Bool (ih_c hs) (by simpa using ensure_eq he)
  · rename_i e'
    simp only [obind_eq_some] at h
    obtain ⟨_, h0, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
    cases h0; cases hr
    exact exprOK_notNotBool (ih_c hs) (by simpa using ensure_eq he)
  · simp at h

theorem chkExpr_bitNot_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.bitNot c) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨e', he', ce', hce', ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr
  rw [MV.bitNot?_eq he', CV.bitNot?_eq hce']
  exact exprOK_bitNot (ih_c hs) (by simpa using ensure_eq he)

theorem chkExpr_ternary_sound {cc ca cb : ECert}
    (ih_c : ExprSoundFor X st A S cc) (ih_a : ExprSoundFor X st A S ca)
    (ih_b : ExprSoundFor X st A S cb)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.ternary cc ca cb) pre e ce = some (b, nr)) :
    ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨t, ht, ⟨c, a, b'⟩, hce, h⟩ := h
  cases htail : pre.drop (pre.length - 2) with
  | nil => simp [htail] at h
  | cons s0 rest =>
    cases rest with
    | nil => simp [htail] at h
    | cons s1 rest2 =>
      cases rest2 with
      | cons _ _ => simp [htail] at h
      | nil =>
        simp only [htail, obind_eq_some] at h
        obtain ⟨⟨t0, z⟩, hs0, ⟨ec, mt, me⟩, hs1, lt, hlt, le, hle, ⟨ta, ea⟩, hta, ⟨tb, eb⟩, htb,
          ⟨bc, nc⟩, hcc, ⟨ba, na⟩, hca, ⟨bb, nb⟩, hcb, u, he, hr⟩ := h
        cases hr
        have he' := ensure_eq he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
        obtain ⟨⟨⟨⟨⟨⟨ht0, hz⟩, hta'⟩, htb'⟩, hbc⟩, hfr⟩, hec⟩ := he'
        have hmt : mt = mt.dropLast ++ [.assignVar t ea] := by
          rw [← hta', ← MSV.assignVar?_eq hta]; exact split_last hlt
        have hme : me = me.dropLast ++ [.assignVar t eb] := by
          rw [← htb', ← MSV.assignVar?_eq htb]; exact split_last hle
        have hpre : pre = pre.take (pre.length - 2) ++ [.letVar t (.literal 0),
            .ite ec (mt.dropLast ++ [.assignVar t ea]) (me.dropLast ++ [.assignVar t eb])] := by
          conv_lhs => rw [← List.take_append_drop (pre.length - 2) pre, htail]
          rw [MSV.letVar?_eq hs0, ht0, MV.lit?_eq hz, MSV.ite?_eq hs1, ← hmt, ← hme]
        rw [hpre, MV.lvar?_eq ht, CV.ternary?_eq hce]
        exact exprOK_ternary (ih_c hcc) hbc (ih_a hca) (ih_b hcb) (not_mem_of_contains hfr) hec

theorem chkExpr_shortCircuit_sound {isOr : Bool} {ca cb : ECert}
    (ih_a : ExprSoundFor X st A S ca) (ih_b : ExprSoundFor X st A S cb) :
    ExprSoundFor X st A S (.shortCircuit isOr ca cb) := by
  intro pre e ce bits nr h
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨r, hr, ⟨op, a, b⟩, hce, h⟩ := h
  dsimp only at h
  cases htail : pre.drop (pre.length - 3) with
  | nil => rw [htail] at h; cases h
  | cons s0 t1 =>
    cases t1 with
    | nil => rw [htail] at h; cases h
    | cons s1 t2 =>
      cases t2 with
      | nil => rw [htail] at h; cases h
      | cons s2 t3 =>
        cases t3 with
        | cons _ _ => rw [htail] at h; cases h
        | nil =>
          rw [htail] at h; simp only [obind_eq_some] at h
          obtain ⟨⟨c0, ea⟩, hs0, ⟨r1, ec0⟩, hs1, ⟨ec1, mt, me⟩, hs2,
            last, hlast, ⟨r2, eb⟩, hrb, ⟨ba, na⟩, hca, ⟨bb, nb⟩, hcb, u, he, hres⟩ := h
          cases hres
          have he' := ensure_eq he
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he'
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hop, hr1⟩, hr2⟩, hec0⟩, hec1⟩, hsk⟩, rfl⟩, rfl⟩, hc0f⟩, hrf⟩ := he'
          have hop' : op = scOp isOr := by
            cases isOr <;> cases op <;> simp_all [scOp]
          have hbr : (if isOr then me else mt) =
              (if isOr then me else mt).dropLast ++ [.assignVar r eb] := by
            rw [← hr2, ← MSV.assignVar?_eq hrb]; exact split_last hlast
          have hpre : pre = scPre isOr (pre.take (pre.length - 3))
              (if isOr then me else mt).dropLast ea eb c0 r := by
            conv_lhs => rw [← List.take_append_drop (pre.length - 3) pre, htail]
            rw [MSV.letVar?_eq hs0, MSV.letVar?_eq hs1, hr1, MV.lvar?_eq hec0,
              MSV.ite?_eq hs2, MV.lvar?_eq hec1, scPre]
            cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsk hbr ⊢ <;>
              (conv_lhs => rw [hsk, hbr])
          rw [hpre, MV.lvar?_eq hr, CV.binary?_eq hce, hop']
          exact exprOK_shortCircuit (ih_a hca) (ih_b hcb)
            (not_mem_of_contains hc0f) (not_mem_of_contains hrf)

theorem chkExpr_guardLt_sound {c : ECert} (ih : ExprSoundFor X st A S c) :
    ExprSoundFor X st A S (.guardLt c) := by
  intro pre e ce bits nr h
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨cond, mt, me⟩, hite, ⟨el, ek⟩, hlt, k, hk, ⟨b, nr'⟩, hc, u, he, hres⟩ := h
  cases hres
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨heq, hmt⟩, hme⟩, hbk⟩, hk256⟩ := he'
  have hme' : me = [.panicCode (.literal 33)] := by split at hme <;> simp_all
  have hpre : pre = pre.dropLast ++ [.ite (.lt e (.literal k)) [] [.panicCode (.literal 33)]] := by
    conv_lhs => rw [split_last hlast]
    rw [MSV.ite?_eq hite, MV.lt?_eq hlt, MV.mexprEq_sound heq, MV.lit?_eq hk, hmt, hme']
  rw [hpre]
  exact exprOK_guardLt (ih hc) hbk hk256

theorem chkExpr_immLocal_sound (hX : Conforms X st A) {i : Nat}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.immLocal i) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨⟨c, w⟩, hl, n, hw, ⟨nm, b'⟩, hf, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have hwn : w = .imm n := by cases w <;> simp at hw; subst hw; rfl
  have hmem := List.mem_of_find?_eq_some hf
  have hnm := List.find?_some hf
  simp only [beq_iff_eq] at hnm
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨⟨rfl, hm⟩, hc⟩ := he'
  subst hwn; subst hnm
  rw [MV.immutable?_eq hm, CV.var?_eq hc]
  exact exprOK_immLocal (List.mem_of_getElem? hl) (hX.imms _ hmem)

theorem chkExpr_arrayLen_sound (hX : Conforms X st A) {sc : SCert}
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.arrayLen sc) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  cases ce with
  | length cp =>
    simp only [chkExpr, obind_eq_some] at h
    obtain ⟨⟨raw, es⟩, hraw, _, hcp, ⟨p, lay⟩, hsc, u, he, hr⟩ := h
    cases hcp; cases hr; dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true] at he'
    obtain ⟨⟨hrf, hdyn⟩, hp⟩ := he'
    obtain ⟨el, rfl⟩ : ∃ el, lay = .dynamicArray el := by
      cases lay <;> simp at hdyn; exact ⟨_, rfl⟩
    rw [MV.rawRead?_eq hraw]
    exact exprOK_arrayLen (chkSlot_sound hX sc hsc).2 (chkSlot_sound hX sc hsc).1
      (hX.fields ▸ rawFieldOk_sound hrf)
  | _ => simp [chkExpr] at h

theorem chkExpr_dlet_sound {c : ECert} (ih_c : ExprSoundFor X st A S c)
    {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : chkExpr st A S (.dlet c) pre e ce = some (b, nr)) : ExprOK X S pre e ce b nr := by
  simp only [chkExpr, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨t, z⟩, hlv, ⟨b', nr'⟩, hs, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨⟨hz, hfr⟩, hun⟩ := he'
  rw [split_last hlast, MSV.letVar?_eq hlv, MV.lit?_eq hz]
  exact exprOK_dlet (ih_c hs) (not_mem_of_contains hfr) hun

theorem chkExpr_sound (hX : Conforms X st A) : ∀ (c : ECert), ExprSoundFor X st A S c
  | .lit _ => chkExpr_lit_sound
  | .local _ => chkExpr_local_sound
  | .cleanup c => chkExpr_cleanup_sound (chkExpr_sound hX c)
  | .mask _ c => chkExpr_mask_sound (chkExpr_sound hX c)
  | .letT c => chkExpr_letT_sound (chkExpr_sound hX c)
  | .asgT c => chkExpr_asgT_sound (chkExpr_sound hX c)
  | .lt _ cl cr => chkExpr_lt_sound (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .gt _ cl cr => chkExpr_gt_sound (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .checkedAdd _ cl cr => chkExpr_checkedAdd_sound hX (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .storageField => chkExpr_storageField_sound hX
  | .packed _ _ _ _ => chkExpr_packed_sound hX
  | .widen _ c => chkExpr_widen_sound (chkExpr_sound hX c)
  | .notnot c => chkExpr_notnot_sound (chkExpr_sound hX c)
  | .lnot c => chkExpr_lnot_sound (chkExpr_sound hX c)
  | .neZeroBool c cz => chkExpr_neZeroBool_sound (chkExpr_sound hX c) (chkExpr_sound hX cz)
  | .notEq0Bool c => chkExpr_notEq0Bool_sound (chkExpr_sound hX c)
  | .packedBool _ _ _ => chkExpr_packedBool_sound hX
  | .cmp _ _ cl cr => chkExpr_cmp_sound (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .checkedSub _ cl cr => chkExpr_checkedSub_sound hX (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .scalarRead _ _ _ => chkExpr_scalarRead_sound hX
  | .env _ => chkExpr_env_sound
  | .envLocal _ => chkExpr_envLocal_sound
  | .bit _ _ cl cr => chkExpr_bit_sound (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .castFit c => chkExpr_castFit_sound (chkExpr_sound hX c)
  | .castMask c => chkExpr_castMask_sound (chkExpr_sound hX c)
  | .ternaryConst c => chkExpr_ternaryConst_sound (chkExpr_sound hX c)
  | .enumFit c => chkExpr_enumFit_sound (chkExpr_sound hX c)
  | .maskWord c => chkExpr_maskWord_sound (chkExpr_sound hX c)
  | .immutable => chkExpr_immutable_sound hX
  | .arith _ _ cl cr => chkExpr_arith_sound hX (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .cleanupWrap c => chkExpr_cleanupWrap_sound hX (chkExpr_sound hX c)
  | .tail _ _ cl cr => chkExpr_tail_sound hX (chkExpr_sound hX cl) (chkExpr_sound hX cr)
  | .bitNot c => chkExpr_bitNot_sound (chkExpr_sound hX c)
  | .ternary cc ca cb =>
      chkExpr_ternary_sound (chkExpr_sound hX cc) (chkExpr_sound hX ca) (chkExpr_sound hX cb)
  | .blockTimestamp => chkExpr_blockTimestamp_sound hX
  | .shortCircuit _ ca cb =>
      chkExpr_shortCircuit_sound (chkExpr_sound hX ca) (chkExpr_sound hX cb)
  | .guardLt c => chkExpr_guardLt_sound (chkExpr_sound hX c)
  | .immLocal _ => chkExpr_immLocal_sound hX
  | .arrayLen _ => chkExpr_arrayLen_sound hX
  | .dlet c => chkExpr_dlet_sound (chkExpr_sound hX c)

end VeritySolidCore.Direct
