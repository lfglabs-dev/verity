import VeritySolidCore.PathSim

/-!
# Expression simulation for the core fragment

Forward simulation: a SolAST expression result determines the SolidCore result
of the corresponding expression, for every fuel (SolAST's expression evaluation
is fuel-free on this fragment; SolidCore's is structural, `ExprEvals`).
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData StorageField
  StorageLayout CastKind StorageReadMode)
open VeritySolidCore.Core

/-! ## SolidCore-side facts about the fragment's storage fields -/

theorem storageField?_of_fieldFor {ctx : Context} {L : Layout} {name : String}
    {f : StorageField} (hL : ctx.storageFields = L) (hf : FieldFor L name f) :
    ctx.storageField? name = some f := by
  simp only [SolidCore.Solidity.Source.Context.storageField?, hL]; exact hf

theorem loadFieldWord_scalarU256 {cs : State} {f : StorageField} {c : SWord}
    (hs : ScalarU256At f c) : cs.loadFieldWord f = cs.loadSlot c.val := by
  simp [State.loadFieldWord, SolidCore.Solidity.Source.StorageField.isPacked,
    State.loadFieldSlot, hs.offset, hs.width, hs.persistent, hs.slot,
    SolidCore.Solidity.Source.wordBytes]

theorem loadStorageField_scalarU256 {ctx : Context} {rt : Runtime} {name : String}
    {f : StorageField} {c : SWord} (hF : ctx.storageField? name = some f)
    (hs : ScalarU256At f c) :
    rt.loadStorageField ctx name = .ok (Value.word (rt.state.loadSlot c.val)) := by
  simp [Runtime.loadStorageField, hF, hs.layout,
    SolidCore.Solidity.Source.StorageField.storageValueFromWord?,
    SolidCore.Solidity.Source.Ty.storageValueFromWord?, loadFieldWord_scalarU256 hs]

/-! ## Atoms -/

theorem wordBits_pos {ty : SolType} (h : isWordTy ty = true) : 0 < wordBits ty := by
  cases ty <;> simp_all [isWordTy, wordBits]

/-- Atoms never revert, never change the state, and produce corresponding values that are
    in range of their types. -/
theorem atom_sim {L : Layout} {Γ : TyEnv} {e : SolExpr} {ce : CExpr} {ty : SolType}
    (h : AtomCorr L Γ e ce ty) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ∃ w, (evalExpr fuel c oracle assumed st e).toOne = .ok w st ∧ ty.inRange w = true ∧
      ∃ v, ExprEvals ctx rt ce v rt ∧ ValRel ty w v := by
  induction h with
  | lit w =>
      refine ⟨w, by simp, by simp, Value.word w.val, ?_, rfl⟩
      have := exprEvals_word ctx rt w.val
      rwa [normWord_of_lt w.isLt] at this
  | var hx hty =>
      obtain ⟨v, hv, hrel, hr⟩ := hR.locals _ _ hx
      rw [valRel_word hty] at hrel; subst hrel
      exact ⟨_, by simp [clean_of_inRange hty hr], hr, _, exprEvals_var_word hv,
        (valRel_word hty).mpr rfl⟩
  | @storageTop c₀ f hf hs =>
      refine ⟨st.exec.sload c₀, by simp, by simp, _, exprEvals_storageRef
        (loadStorageField_scalarU256 (storageField?_of_fieldFor hL hf) hs), ?_⟩
      show Value.word (rt.state.loadSlot c₀.val) = Value.word (st.exec.sload c₀).val
      rw [hR.storage]
  | cleanup _ ih =>
      obtain ⟨w, hw, hr, v, hv, hrel⟩ := ih
      refine ⟨w, hw, hr, v, exprEvals_uintCleanup hv ?_, hrel⟩
      rw [valRel_uint256] at hrel; subst hrel
      exact uintCleanup_word_of_lt (by decide) (by decide) w.isLt
  | cleanupN _ hty hn hn256 ih =>
      obtain ⟨w, hw, hr, v, hv, hrel⟩ := ih
      refine ⟨w, hw, hr, v, exprEvals_uintCleanup hv ?_, hrel⟩
      rw [valRel_word hty] at hrel; subst hrel
      exact uintCleanup_word_of_lt (Nat.lt_of_lt_of_le (wordBits_pos hty) hn) hn256
        (Nat.lt_of_lt_of_le (inRange_lt hty hr) (Nat.pow_le_pow_right (by decide) hn))
  | widen _ h0 hn hk ih =>
      obtain ⟨w, hw, hr, v, hv, hrel⟩ := ih
      refine ⟨w, hw, ?_, v, hv, by rw [valRel_word (by simp [isWordTy]; omega)]; exact hrel⟩
      simp only [SolType.inRange, decide_eq_true_eq] at hr ⊢
      exact ⟨by omega, hk, Nat.lt_of_lt_of_le hr.2.2 (Nat.pow_le_pow_right (by decide) hn)⟩
  | pathRead hp hl => exact pathRead_sim hp hl hMap hR

/-! ## Core-fragment expressions -/

/-- The SolidCore side of a SolAST expression outcome. Expression-level reverts of
    the fragment are panics, encoded identically on both sides. -/
def ExprOut (ctx : Context) (rt : Runtime) (ce : CExpr) (ty : SolType) (st : SolState) :
    ExprWordOutcome → Prop
  | .ok w st' => st' = st ∧ ∃ v, ExprEvals ctx rt ce v rt ∧ ValRel ty w v
  | .rev bytes cp => cp = st.exec.checkpoint ∧
      ∃ code, code < 2 ^ 256 ∧ bytes = Compiler.CompilationModel.Denote.panicBytes code ∧
        ExprReverts ctx rt ce (RevertData.panic code)
  | .outOfFuel => True

theorem word_add_val (a b : SWord) : (a.add b).val = (a.val + b.val) % 2 ^ 256 := by
  simp [Compiler.Proofs.SolidityImport.Solcore.Core.Word.add, Fin.val_add,
    Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus]

/-- Checked/unchecked addition of two atoms. -/
theorem add_sim {L : Layout} {Γ : TyEnv} {a b : SolExpr} {ca cb : CExpr}
    (ha : AtomCorr L Γ a ca (.uintN 256)) (hb : AtomCorr L Γ b cb (.uintN 256))
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ExprOut ctx rt (.binary SolidCore.Solidity.Source.BinaryOp.add ca cb) (.uintN 256) st
      (evalExpr fuel c oracle assumed st (.binOp .add (.uintN 256) true a b)).toOne := by
  obtain ⟨wa, hwa, -, va, hva, hra⟩ := atom_sim ha (fuel := fuel) (c := c) (oracle := oracle)
    (assumed := assumed) hL hMap hR
  obtain ⟨wb, hwb, -, vb, hvb, hrb⟩ := atom_sim hb (fuel := fuel) (c := c) (oracle := oracle)
    (assumed := assumed) hL hMap hR
  rw [valRel_uint256] at hra hrb; subst hra hrb
  have hChk : ctx.checked = !st.inUnchecked := hR.env.1
  have hAnd : ∀ h : SolidCore.Solidity.Source.BinaryOp.add =
      SolidCore.Solidity.Source.BinaryOp.boolAnd, False := fun h => nomatch h
  have hOr : ∀ h : SolidCore.Solidity.Source.BinaryOp.add =
      SolidCore.Solidity.Source.BinaryOp.boolOr, False := fun h => nomatch h
  rw [evalExpr]; simp only [hwa]; simp only [hwb]
  simp only [evalPureBinOp, checkedAdd, SolType.base, SolType.clean_uint256]
  by_cases hU : st.inUnchecked = true
  · have hc : ctx.checked = false := by simp [hChk, hU]
    simp only [hU, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ExprOutcome.toOne_ok_singleton, ExprOut, true_and]
    refine ⟨Value.word (wa.add wb).val, exprEvals_binary hAnd hOr hvb hva ?_, rfl⟩
    rw [hc, word_add_val]; exact binaryApply_add_word_unchecked wa.isLt wb.isLt
  · have hc : ctx.checked = true := by simp [hChk, hU]
    have hU' : st.inUnchecked = false := by simpa using hU
    by_cases hov : wa.val + wb.val < 2 ^ 256
    · have hcond : 0 < 256 ∧ 256 ≤ 256 ∧ wa.val + wb.val < 2 ^ 256 := ⟨by decide, le_refl _, hov⟩
      simp only [hU', Bool.not_false, Bool.and_true, ↓reduceIte, hcond,
        ExprOutcome.toOne_ok_singleton, ExprOut, true_and]
      refine ⟨Value.word (wa.add wb).val, exprEvals_binary hAnd hOr hvb hva ?_, rfl⟩
      rw [hc, word_add_val, Nat.mod_eq_of_lt hov]; exact binaryApply_add_word hov
    · have hcond : ¬ (0 < 256 ∧ 256 ≤ 256 ∧ wa.val + wb.val < 2 ^ 256) := fun h => hov h.2.2
      simp only [hU', Bool.not_false, Bool.and_true, ↓reduceIte, hcond,
        ExprOutcome.toOne_rev, ExprOut, true_and]
      refine ⟨0x11, by decide, rfl, ?_⟩
      exact exprReverts_binary hAnd hOr hvb hva
        (by rw [hc]; exact binaryApply_add_word_overflow wa.isLt wb.isLt (by omega))
  all_goals exact fun h => nomatch h

/-- Unsigned comparison of two atoms (never reverts). -/
theorem gt_sim {L : Layout} {Γ : TyEnv} {a b : SolExpr} {ca cb : CExpr} {chk : Bool}
    (ha : AtomCorr L Γ a ca (.uintN 256)) (hb : AtomCorr L Γ b cb (.uintN 256))
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ExprOut ctx rt (.binary SolidCore.Solidity.Source.BinaryOp.gt ca cb) .bool st
      (evalExpr fuel c oracle assumed st (.binOp .gt (.uintN 256) chk a b)).toOne := by
  obtain ⟨wa, hwa, -, va, hva, hra⟩ := atom_sim ha (fuel := fuel) (c := c) (oracle := oracle)
    (assumed := assumed) hL hMap hR
  obtain ⟨wb, hwb, -, vb, hvb, hrb⟩ := atom_sim hb (fuel := fuel) (c := c) (oracle := oracle)
    (assumed := assumed) hL hMap hR
  rw [valRel_uint256] at hra hrb; subst hra hrb
  have hAnd : ∀ h : SolidCore.Solidity.Source.BinaryOp.gt =
      SolidCore.Solidity.Source.BinaryOp.boolAnd, False := fun h => nomatch h
  have hOr : ∀ h : SolidCore.Solidity.Source.BinaryOp.gt =
      SolidCore.Solidity.Source.BinaryOp.boolOr, False := fun h => nomatch h
  rw [evalExpr]; simp only [hwa]; simp only [hwb]
  simp only [evalPureBinOp, SolType.isSigned, SolType.clean_uint256, Bool.false_eq_true,
    ↓reduceIte, ExprOutcome.toOne_ok_singleton, ExprOut, true_and]
  refine ⟨_, exprEvals_binary hAnd hOr hvb hva (binaryApply_gt_word wa.isLt wb.isLt), ?_⟩
  show _ = Value.word (wordOfBool (decide (wb.val < wa.val))).val
  by_cases hlt : wb.val < wa.val <;>
    simp [hlt, wordOfBool, Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus]
  all_goals exact fun h => nomatch h

/-- **Expression simulation** for the core fragment. -/
theorem expr_sim {L : Layout} {Γ : TyEnv} {e : SolExpr} {ce : CExpr} {ty : SolType}
    (h : ExprCorr L Γ e ce ty) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ExprOut ctx rt ce ty st (evalExpr fuel c oracle assumed st e).toOne := by
  induction h with
  | atom ha =>
      obtain ⟨w, hw, -, v, hv, hrel⟩ := atom_sim ha (fuel := fuel) (c := c) (oracle := oracle)
        (assumed := assumed) hL hMap hR
      rw [hw]; exact ⟨rfl, v, hv, hrel⟩
  | add ha hb => exact add_sim ha hb hL hMap hR
  | gt ha hb => exact gt_sim ha hb hL hMap hR
  | @cleanup e₀ ce₀ _ ih =>
      revert ih
      cases (evalExpr fuel c oracle assumed st e₀).toOne with
      | ok w st' =>
          rintro ⟨hst, v, hv, hrel⟩
          refine ⟨hst, v, exprEvals_uintCleanup hv ?_, hrel⟩
          rw [valRel_uint256] at hrel; subst hrel
          exact uintCleanup_word_of_lt (by decide) (by decide) w.isLt
      | rev bytes cp =>
          rintro ⟨hcp, code, hcode, hb, hr⟩
          exact ⟨hcp, code, hcode, hb, exprReverts_castOp hr⟩
      | outOfFuel => intro; trivial

end VeritySolidCore.Bridge
