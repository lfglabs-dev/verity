import VeritySolidCore.Direct.StmtRules2

/-!
# Direct rules for the remaining exits

* `revert()` (SolidCore `revertError none`) against the model's `revertEmpty`: both revert
  with no bytes.
* `revert("msg")` (`revertError (some msg)`) against the model's `require(0, msg)`, and
  `require(c, "msg")` (`requireStmt c (some msg)`) against the model's `require(c, msg)`: the
  model's `errorStringBytes msg` is SolidCore's ABI encoding of `Error(string)`
  (`revertAgrees_error`, for every message).
* `assert(c)` (`assertStmt c`) against the model's `if c {} else { panic(1) }`: `Panic(0x01)`
  on both sides.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## The `Error(string)` bytes -/

theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      rw [ByteArray.toList.loop]
      have : ¬ i < bs.size := by omega
      have hl : bs.data.toList.length = bs.size := Array.length_toList
      simp only [this, if_false]
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | k + 1, i, r, h => by
      rw [ByteArray.toList.loop]
      have hi : i < bs.size := by omega
      have hl : bs.data.toList.length = bs.size := Array.length_toList
      simp only [hi, if_true]
      rw [byteArray_toList_loop bs k (i + 1) _ (by omega)]
      have hd : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 1
        rw [ByteArray.get!, getElem!_pos bs.data i hi]
        exact Array.getElem_toList _
      rw [hd, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop bs _ 0 [] rfl]
  simp

theorem mod_div_mod {v k : Nat} (hk : k < 32) :
    v % 2 ^ 256 / 256 ^ k % 256 = v / 256 ^ k % 256 := by
  have h : (2 : Nat) ^ 256 = 256 ^ k * 256 ^ (32 - k) := by
    rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]; norm_num
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 256 (by omega)

/-- SolidCore's ABI word is `Denote.wordBytes`, for every natural number. -/
theorem encodeWord_wordBytes (v : Nat) :
    ABI.encodeWord v = (Compiler.CompilationModel.Denote.wordBytes v).map UInt8.toNat := by
  rw [wordBytes_toNat, ABI.encodeWord, wordToBytesBE_eq]
  apply List.map_congr_left
  intro i hi
  have hi' : i < 32 := by simpa [ABI.wordBytes] using List.mem_range.mp hi
  simp only [SolidCore.Solidity.Shared.norm, wordModulus_eq, ABI.wordBytes]
  exact mod_div_mod (by omega)

theorem normalizeBytes_toNat (l : List UInt8) :
    ABI.normalizeBytes (l.map UInt8.toNat) = l.map UInt8.toNat := by
  simp only [ABI.normalizeBytes, SolidCore.Solidity.Shared.External.normalizeBytes, List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp, SolidCore.Solidity.Shared.External.byte]
  exact Nat.mod_eq_of_lt b.toNat_lt

/-- **`Error(string)`**: the model's bytes are SolidCore's ABI encoding, for every message. -/
theorem revertAgrees_error (P : Contract) (s : String) :
    RevertAgrees P (errorStringBytes s) (RevertData.error s) := by
  show ABI.Contract.encodeRevertData? P (RevertData.error s) = _
  simp only [ABI.Contract.encodeRevertData?, ABI.encodeValues?, ABI.Ty.listAbiHeadWords?,
    ABI.Ty.abiHeadWords?, ABI.Ty.isDynamicAbi, ABI.encodeValuesAux?, ABI.encodeDynamicPayload?,
    ABI.stringBytes, byteArray_toList, ABI.padRightWord, ABI.paddingLength, List.length_map,
    encodeWord_wordBytes, errorStringBytes]
  rw [normalizeBytes_toNat]
  simp [ABI.wordBytes, ABI.encodeSelector, ABI.errorSelector, ABI.selectorBytes,
    ABI.wordToBytesBE, SolidCore.Solidity.Shared.norm, wordModulus_eq, normByte,
    SolidCore.Solidity.Shared.Account.byte]

/-- No bytes on either side. -/
theorem revertAgrees_empty (P : Contract) : RevertAgrees P [] RevertData.empty := rfl

/-! ## Step equations -/

theorem stmtEvals_revertError (table : FunctionTable) (ctx : Context) (rt : Runtime)
    (r : Option String) :
    StmtEvals table ctx rt (.revertError r)
      (.reverted rt (match r with | some m => RevertData.error m | none => RevertData.empty)) :=
  ⟨1, by rw [Stmt.eval]; cases r <;> rfl⟩

theorem stmtEvals_requireStmt_true {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : CExpr} {v : Value} {w : Nat} {r : Option String}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = true) :
    StmtEvals table ctx rt (.requireStmt c r) (.normal rt₁) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, solidcore_simps]⟩

theorem stmtEvals_requireStmt_false {table : FunctionTable} {ctx : Context} {rt rt₁ : Runtime}
    {c : CExpr} {v : Value} {w : Nat} {m : String}
    (hc : ExprEvals ctx rt c v rt₁) (hw : v.expectWord = .ok w) (ht : wordTruthy w = false) :
    StmtEvals table ctx rt (.requireStmt c (some m)) (.reverted rt₁ (RevertData.error m)) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, hw, ht, solidcore_simps]⟩

theorem stmtEvals_requireStmt_cond_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {c : CExpr} {r : Option String} {rd : RevertData}
    (hc : ExprReverts ctx rt c rd) :
    StmtEvals table ctx rt (.requireStmt c r) (.reverted rt rd) :=
  ⟨1, by rw [Stmt.eval]; simp [hc.eval, solidcore_simps]⟩

theorem exec_require {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {c : MExpr} {m : String} {v : Nat} (h : evalExpr oracle fields d c = some v) :
    execStmt oracle fields d (.require c m) =
      if v != 0 then .continue d else .revertWithData (errorStringBytes m) := by
  unfold execStmt; rw [h]

theorem exec_panicCode {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {c : MExpr} {v : Nat} (h : evalExpr oracle fields d c = some v) :
    execStmt oracle fields d (.panicCode c) = .revertWithData (panicBytes v) := by
  unfold execStmt; rw [h]

/-! ## Rules -/

/-- **`revert()`**. -/
theorem stmtOK_revertEmpty {S' : DScope} {ft rv : Bool} {md : Mode} :
    StmtOK X S S' ft rv md [.revertEmpty] (.revertError none) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_revertError _ _ _ none, ?_⟩
  rw [execStmtList_singleton]
  exact revertAgrees_empty X.P

/-- **`revert("msg")`**, the model's `require(0, msg)`. -/
theorem stmtOK_revertString {S' : DScope} {ft rv : Bool} {md : Mode} {m : String} :
    StmtOK X S S' ft rv md [.require (.literal 0) m] (.revertError (some m)) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_revertError _ _ _ (some m), ?_⟩
  rw [execStmtList_singleton, exec_require (v := 0) (by rfl)]
  exact revertAgrees_error X.P m

/-- **`require(c, "msg")`**. -/
theorem stmtOK_requireString {md : Mode} {pc : List MStmt} {ec : MExpr} {cc : CExpr}
    {bc : Nat} {nc : Bool} {m : String} (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) :
    StmtOK X S S true false md (pc ++ [.require ec m]) (.requireStmt cc (some m)) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hv256 := pow_mono_lt hvb hbc
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_require hv]
    by_cases h0 : v = 0
    · subst h0
      exact ⟨_, stmtEvals_requireStmt_false hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; rfl), revertAgrees_error X.P m⟩
    · refine ⟨_, stmtEvals_requireStmt_true hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]), ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact ⟨rfl, hR1, Shape.refl _ _⟩
  · exact ⟨_, stmtEvals_requireStmt_cond_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

/-- **`assert(c)`**, the model's `if c {} else { panic(1) }`. -/
theorem stmtOK_assert {md : Mode} {pc : List MStmt} {ec : MExpr} {cc : CExpr}
    {bc : Nat} {nc : Bool} (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) :
    StmtOK X S S true false md (pc ++ [.ite ec [] [.panicCode (.literal 1)]]) (.assertStmt cc) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hv256 := pow_mono_lt hvb hbc
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_ite hv]
    by_cases h0 : v = 0
    · subst h0
      refine ⟨_, stmtEvals_assert_false hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; rfl), ?_⟩
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [execStmtList_singleton, exec_panicCode (v := 1) (by rfl)]
      exact encodeRevertData_panic X.P (by decide)
    · refine ⟨_, stmtEvals_assert_true hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]), ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      rw [execStmtList_nil]
      exact ⟨rfl, hR1, Shape.refl _ _⟩
  · exact ⟨_, stmtEvals_assert_cond_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

end VeritySolidCore.Direct
