import VeritySolidCore.Direct.StorageRules
import VeritySolidCore.Direct.LocalRules

/-!
# Direct rules (Round 8): hoisted immutable locals and fixed-size storage arrays

* `exprOK_immLocal`: SolidCore local holding an immutable (`(c, EnvW.imm n) ∈ S.envs`) against
  the model's `Expr.immutable n`, with width `bits` from `ImmOK X d0 n bits`.
* `resolveStoragePathSlot_fixedArray`: SolidCore `resolveStoragePathSlot` on a
  `StorageLayout.fixedArray size el` at constant index `k < size`.
* `slotOK_fixedArrayConst`: model bounds-checked constant fixed-array indexing
  (`let ti := k; if ti < size {} else panic(0x32); let ts := eb + ti`) against
  SolidCore's `Expr.index cp (Expr.word k)`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- **Hoisted immutable local**: `(c, EnvW.imm n) ∈ S.envs` against `Expr.immutable n`. -/
theorem exprOK_immLocal {c n : String} {bits : Nat}
    (he : (c, EnvW.imm n) ∈ S.envs) (hi : (n, bits) ∈ X.imms) :
    ExprOK X S [] (.immutable n) (.var c) bits true := fun d0 d rt h => by
  obtain ⟨_, _, _, _, hlt⟩ := h.imm.2 (n, bits) hi
  refine Or.inl ⟨d, execStmtList_nil _ _ _, h, (d0.immutable n).val, ?_, hlt, ?_⟩
  · exact congrArg some (h.env.imm n)
  · exact exprEvals_var_word (h.envs _ he)

/-- Fixed-size storage array step in SolidCore at in-bounds index `k < size`. -/
theorem resolveStoragePathSlot_fixedArray (st : State) {slot size k off : Nat}
    {el lay : StorageLayout} (hk : k < 2 ^ 256) (hlt : k < size)
    (hoff : StorageLayout.arrayElementOffsetAndLayout? k el = some (off, lay)) :
    State.resolveStoragePathSlot st slot (.fixedArray size el) [Value.word k] =
      .ok (normWord (SolidCore.Solidity.Shared.norm slot + off), lay) := by
  simp [State.resolveStoragePathSlot, Value.expectWord, fixedArrayLayoutStorageSlotAndLayout?,
    norm_of_lt hk, Nat.not_le.mpr hlt, hoff, solidcore_simps]

/-- The 3-statement model prelude for constant fixed-array indexing `eb[k]`. -/
def fixedArrayConstTail (ti ts : String) (k size : Nat) (eb : MExpr) : List MStmt :=
  [.letVar ti (.literal k),
   .ite (.lt (.localVar ti) (.literal size)) [] [.panicCode (.literal 50)],
   .letVar ts (.add eb (.localVar ti))]

private theorem fixedArrayConstTail_exec {d : DenoteState} {ti ts : String} {k size s : Nat}
    {eb : MExpr} (heb : evalExpr X.oracle X.fields d eb = some s)
    (hk : k < 2 ^ 256) (hsz : size < 2 ^ 256) (hlt : k < size)
    (hns : exprOnlyEnvAndUnwrittenLocals [ti] eb = true) :
    execStmtList X.oracle X.fields d (fixedArrayConstTail ti ts k size eb) = .continue
      { d with bindings := bindValue (bindValue d.bindings ti k) ts ((s + k) % 2 ^ 256) } := by
  let d1 : DenoteState := { d with bindings := bindValue d.bindings ti k }
  have e1 : execStmt X.oracle X.fields d (.letVar ti (.literal k)) = .continue d1 := by
    rw [exec_letVar (eval_literal k), wordNormalize_eq_of_lt hk]
  have hlt1 : evalExpr X.oracle X.fields d1 (.lt (.localVar ti) (.literal size)) = some 1 := by
    rw [eval_lt (eval_localVar ti) (eval_literal size), lookupValue_bindValue_same,
      wordNormalize_eq_of_lt hsz]
    simp [Denote.boolWord, hlt]
  have e2 : execStmt X.oracle X.fields d1
      (.ite (.lt (.localVar ti) (.literal size)) [] [.panicCode (.literal 50)]) = .continue d1 := by
    rw [exec_ite hlt1]; simp [execStmtList_nil]
  have heb1 : evalExpr X.oracle X.fields d1 eb = some s := by
    have h1 : EnvFixed d d1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    have h := eval_stable_of_bindings (X := X) (EnvFixed.refl d) h1 hns
      (fun x hx => lookupValue_bindValue_other _ _ (by simp at hx; exact hx))
    exact h.trans heb
  have hadd : evalExpr X.oracle X.fields d1 (.add eb (.localVar ti)) = some ((s + k) % 2 ^ 256) := by
    rw [eval_add heb1 (eval_localVar ti), lookupValue_bindValue_same, uint256_add_val_mod]
  rw [fixedArrayConstTail, execStmtList_cons, e1]
  simp only
  rw [execStmtList_cons, e2]
  simp only
  rw [execStmtList_singleton, exec_letVar hadd]

/-- **Fixed-size storage array element at constant index `k < size`** (1-word element stride). -/
theorem slotOK_fixedArrayConst {pre : List MStmt} {eb : MExpr} {cp : CExpr} {p : PtrLink}
    {size k : Nat} {el lay : StorageLayout} {ti ts : String}
    (hb : SlotOK X S pre eb cp p (.fixedArray size el))
    (hk : k < 2 ^ 256) (hsz : size < 2 ^ 256) (hlt : k < size)
    (hoff : StorageLayout.arrayElementOffsetAndLayout? k el = some (k, lay))
    (hns : exprOnlyEnvAndUnwrittenLocals [ti] eb = true)
    (hti : ti ∉ S.mnames) (hts : ts ∉ S.mnames) :
    SlotOK X S (pre ++ fixedArrayConstTail ti ts k size eb) (.localVar ts)
      (Expr.index cp (Expr.word k)) p lay := by
  refine ⟨PtrPath.index hb.1, fun d0 d rt hR => ?_⟩
  obtain ⟨d', s, idxs, hx, hR', heb, hs, hpr, hres⟩ := hb.2 d0 d rt hR
  have htail := fixedArrayConstTail_exec (X := X) (ts := ts) heb hk hsz hlt hns
  have hR2 : SRel X S d0
      { d' with bindings := bindValue (bindValue d'.bindings ti k) ts ((s + k) % 2 ^ 256) } rt :=
    (hR'.bind k hti).bind ((s + k) % 2 ^ 256) hts
  have hw := exprEvals_word X.ctx rt k
  rw [normWord_of_lt hk] at hw
  refine ⟨_, (s + k) % 2 ^ 256, idxs ++ [Value.word k], ?_, hR2, ?_,
    Nat.mod_lt _ (by decide), pathResolves_index hpr hw, ?_⟩
  · rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow.execStmtList_append, hx]; exact htail
  · rw [eval_localVar, lookupValue_bindValue_same]
  · rw [resolveStoragePathSlot_snoc _ _ hres, resolveStoragePathSlot_fixedArray _ hk hlt hoff]
    simp only [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hs]

/-- Double logical negation `!!e` on a `bool` (`bits ≤ 1`) is the identity. -/
theorem exprOK_notNotBool {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hb : b ≤ 1) :
    ExprOK X S pre (.logicalNot (.logicalNot e)) ce 1 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hev, hlt, hce⟩ | hrev
  · have hv2 : v < 2 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hb)
    have hnn : evalExpr X.oracle X.fields d' (.logicalNot (.logicalNot e)) = some v := by
      rw [eval_logicalNot (eval_logicalNot hev)]
      have h01 : v = 0 ∨ v = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [Denote.boolWord]
    exact Or.inl ⟨d', hx, hR', v, hnn, hv2, hce⟩
  · exact Or.inr hrev

/-- **Whole-slot `bool` member read** (layout `scalar .bool`): `!!(raw &&& 255)`. -/
theorem exprOK_scalarBool {pre : List MStmt} {e : MExpr} {b i : CExpr} {p : PtrLink}
    {raw : String}
    (hs : SlotOK X S pre e (Expr.index b i) p (.scalar .bool))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw) :
    ExprOK X S pre (.logicalNot (.logicalNot (packedRead raw 0 1 e))) (Expr.index b i) 1 true := by
  intro d0 d rt hR
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hr := eval_raw hraw hR' he hs256
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR'.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  refine Or.inl ⟨d', hx, hR', _, by rw [eval_logicalNot (eval_logicalNot
    (eval_packedRead hr hr256 (by decide) (by decide))), notnot_val], by split <;> decide,
    exprEvals_ptrPathRead hs.1 (hR.ptr_base hp) hpr ?_ (by simp [Runtime.derefMemoryValue])⟩
  rw [loadStorageBasePath_slot hres]
  simp [State.loadStorageLayoutAt, StorageLayout.depth, State.loadStorageLayoutAtFuel,
    loadStorageWordAs, Ty.storageValueFromWord?, laneOf, norm_of_lt hr256]

end VeritySolidCore.Direct
