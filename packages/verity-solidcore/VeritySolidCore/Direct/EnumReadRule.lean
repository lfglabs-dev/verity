import VeritySolidCore.Direct.StorageRules
import VeritySolidCore.Direct.ArithRules

/-!
# Direct rule: packed `enum` storage read with `Panic(0x21)` bounds check

Certifies `return ptr.enumField;` where `enumField` has layout
`StorageLayout.packedScalar o 1 false (Ty.enumStorage maxVal)`:
* when the stored byte `v ≤ maxVal`, both sides return `v`;
* when `v > maxVal`, both sides revert with `Panic(0x21)` (`panicCode 33`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- The model's 5-statement tail for reading a packed `enum` lane and returning it. -/
def enumReadTail (raw t1 t2 t3 : String) (o maxVal : Nat) (es : MExpr) : List MStmt :=
  [ .letVar t1 (packedRead raw o 1 es),
    .letVar t2 (.localVar t1),
    .ite (.lt (.localVar t2) (.literal (maxVal + 1))) [] [.panicCode (.literal 33)],
    .letVar t3 (.bitAnd (.localVar t2) (.literal 255)),
    .returnValues [.localVar t3] ]

private theorem eval_enumTail_ok {d : DenoteState} {raw t1 t2 t3 : String} {o maxVal v : Nat}
    {es : MExpr} (hrd : Denote.evalExpr X.oracle X.fields d (packedRead raw o 1 es) = some v)
    (hv : v ≤ maxVal) (hmax : maxVal < 255) :
    ∃ d' : DenoteState, execStmtList X.oracle X.fields d (enumReadTail raw t1 t2 t3 o maxVal es) =
        .stop d' ∧ d'.observedStop = false ∧ d'.observedReturnWords = some [v] ∧
        d'.world = d.world := by
  have hv256 : v < 256 := by omega
  have h255 : wordNormalize 255 = 255 := wordNormalize_eq_of_lt (by decide)
  have hm1 : wordNormalize (maxVal + 1) = maxVal + 1 := wordNormalize_eq_of_lt (by omega)
  let d1 : DenoteState := { d with bindings := bindValue d.bindings t1 v }
  let d2 : DenoteState := { d1 with bindings := bindValue d1.bindings t2 v }
  let d3 : DenoteState := { d2 with bindings := bindValue d2.bindings t3 v }
  have e1 : execStmt X.oracle X.fields d (.letVar t1 (packedRead raw o 1 es)) = .continue d1 :=
    exec_letVar hrd
  have e2 : execStmt X.oracle X.fields d1 (.letVar t2 (.localVar t1)) = .continue d2 :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  have e3 : execStmt X.oracle X.fields d2
      (.ite (.lt (.localVar t2) (.literal (maxVal + 1))) [] [.panicCode (.literal 33)]) =
      .continue d2 := by
    have hc : Denote.evalExpr X.oracle X.fields d2
        (.lt (.localVar t2) (.literal (maxVal + 1))) = some 1 := by
      rw [eval_lt (eval_localVar t2) (eval_literal _), lookupValue_bindValue_eq, hm1]
      simp [Denote.boolWord, show v < maxVal + 1 by omega]
    rw [exec_ite hc]; simp [execStmtList_nil]
  have e4 : execStmt X.oracle X.fields d2 (.letVar t3 (.bitAnd (.localVar t2) (.literal 255))) =
      .continue d3 := by
    refine exec_letVar ?_
    have h255' : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [eval_bitAnd (eval_localVar t2) (eval_literal 255), lookupValue_bindValue_eq, h255,
      uint256_and_val (by omega) (by decide), h255', Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hv256]
  have hl : evalExprList X.oracle X.fields d3 [.localVar t3] = some [v] := by
    rw [denoteEvalExprList_cons, eval_localVar, lookupValue_bindValue_eq, denoteEvalExprList_nil]
  refine ⟨{ d3 with observedReturnWords := some (List.map wordNormalize [v]), observedStop := false },
    ?_, rfl, by simp [wordNormalize_eq_of_lt (show v < 2 ^ 256 by omega)], rfl⟩
  rw [enumReadTail, execStmtList_cons, e1]
  simp only; rw [execStmtList_cons, e2]
  simp only; rw [execStmtList_cons, e3]
  simp only; rw [execStmtList_cons, e4]
  simp only; rw [execStmtList_singleton, exec_returnValues hl]

private theorem eval_enumTail_panic {d : DenoteState} {raw t1 t2 t3 : String} {o maxVal v : Nat}
    {es : MExpr} (hrd : Denote.evalExpr X.oracle X.fields d (packedRead raw o 1 es) = some v)
    (hv : maxVal < v) (hmax : maxVal < 255) :
    execStmtList X.oracle X.fields d (enumReadTail raw t1 t2 t3 o maxVal es) =
      .revertWithData (panicBytes 33) := by
  have hm1 : wordNormalize (maxVal + 1) = maxVal + 1 := wordNormalize_eq_of_lt (by omega)
  let d1 : DenoteState := { d with bindings := bindValue d.bindings t1 v }
  let d2 : DenoteState := { d1 with bindings := bindValue d1.bindings t2 v }
  have e1 : execStmt X.oracle X.fields d (.letVar t1 (packedRead raw o 1 es)) = .continue d1 :=
    exec_letVar hrd
  have e2 : execStmt X.oracle X.fields d1 (.letVar t2 (.localVar t1)) = .continue d2 :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])
  have hc : Denote.evalExpr X.oracle X.fields d2
      (.lt (.localVar t2) (.literal (maxVal + 1))) = some 0 := by
    rw [eval_lt (eval_localVar t2) (eval_literal _), lookupValue_bindValue_eq, hm1]
    simp [Denote.boolWord, show ¬(v < maxVal + 1) by omega]
  have e3 : execStmt X.oracle X.fields d2
      (.ite (.lt (.localVar t2) (.literal (maxVal + 1))) [] [.panicCode (.literal 33)]) =
      .revertWithData (panicBytes 33) := by
    rw [exec_ite hc]; simp [execStmt, Denote.evalExpr,
      wordNormalize_eq_of_lt (show (33 : Nat) < 2 ^ 256 by decide)]
  rw [enumReadTail, execStmtList_cons, e1]
  simp only; rw [execStmtList_cons, e2]
  simp only; rw [execStmtList_cons, e3]

private theorem exprReverts_ptrPathRead {ctx : Context} {rt : Runtime} {h : String} {b i : CExpr}
    {slot : Word} {layout : StorageLayout} {idxs : List Value} {v : Value} {err : RevertData}
    (hp : PtrPath h (Expr.index b i))
    (hb : rt.lookupStorageBase? h = some (StorageBase.slot slot layout))
    (hr : PathResolves ctx rt (Expr.index b i) slot layout idxs)
    (hl : rt.loadStorageBasePath ctx (StorageBase.slot slot layout) idxs = .ok v)
    (hd : rt.derefMemoryValue v = .error err) :
    ExprReverts ctx rt (Expr.index b i) err := by
  have hpb : PtrPath h b := by cases hp with | index hb' => exact hb'
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hg : Expr.orderFuel (Expr.index b i) ≤ g := by omega
  have h1 := hpb.hasStorageRoot_false
  have h2 := hpb.hasStorageRefRoot hb
  cases hpb with
  | var =>
      rw [Expr.evalFuel]
      simp [h1, h2, hr g hg, ResolvedLValue.read, ResolvedLValue.readRaw, hl, hd, solidcore_simps]
  | index =>
      rw [Expr.evalFuel]
      simp [h1, h2, hr g hg, ResolvedLValue.read, ResolvedLValue.readRaw, hl, hd, solidcore_simps]
      intro _ he; cases he

/-- Extract `(raw, byteOffset, slotExpr)` from a 1-byte `packedRead`. -/
def unPackedRead1? : MExpr → Option (String × Nat × MExpr)
  | .bitAnd (.storageArrayElement raw es) (.literal 255) => some (raw, 0, es)
  | .bitAnd (.shr (.literal sh) (.storageArrayElement raw es)) (.literal 255) =>
      if sh > 0 && sh % 8 == 0 then some (raw, sh / 8, es) else none
  | _ => none

/-- **`return ptr.enumField;`** for a packed 1-byte `enum` lane with `Panic(0x21)` bounds check. -/
theorem stmtOK_ret1Enum {pre : List MStmt} {es : MExpr} {b i : CExpr} {p : PtrLink}
    {raw t1 t2 t3 : String} {o maxVal r : Nat}
    (hs : SlotOK X S pre es (Expr.index b i) p (.packedScalar o 1 false (.enumStorage maxVal)))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw) (hfit : o + 1 ≤ 32)
    (hmax : maxVal < 255) (hr : 8 ≤ r) :
    StmtOK X S S false false (.entry [(r, 0)]) (pre ++ enumReadTail raw t1 t2 t3 o maxVal es)
      (.returnValues [Expr.index b i]) := by
  intro d0 d rt hR
  obtain ⟨d', s, idxs, hx, hR', he, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hrw := eval_raw hraw hR' he hs256
  have hr256' : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR'.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have hlane : laneOf (rt.state.loadSlot s) o 1 < 256 := by
    simpa using laneOf_lt (rt.state.loadSlot s) o 1
  have hrd := eval_packedRead hrw hr256' (by decide) hfit
  have hload : rt.loadStorageBasePath X.ctx (StorageBase.slot (p.slotAt d) p.layout) idxs =
      .ok (if laneOf (rt.state.loadSlot s) o 1 ≤ maxVal then
        Value.word (laneOf (rt.state.loadSlot s) o 1)
      else Value.abiLazy (AbiCleanup.enumStorage maxVal)
        (Value.word (laneOf (rt.state.loadSlot s) o 1))) := by
    rw [loadStorageBasePath_slot hres, loadStorageLayoutAt_packed (by decide) (by decide) hr256']
    simp [Ty.storageValueFromWord?, norm_of_lt (Nat.lt_trans hlane (by decide)),
      norm_of_lt (show maxVal < 2 ^ 256 by omega), Nat.mod_eq_of_lt hlane]
    by_cases h : laneOf (rt.state.loadSlot s) o 1 ≤ maxVal <;> simp [h]
  by_cases hle : laneOf (rt.state.loadSlot s) o 1 ≤ maxVal
  · simp only [hle, ↓reduceIte] at hload
    obtain ⟨d2, htail, hstop, hobs, hw2⟩ :=
      eval_enumTail_ok (X := X) (t1 := t1) (t2 := t2) (t3 := t3) hrd hle hmax
    have hce := exprEvals_ptrPathRead hs.1 (hR.ptr_base hp) hpr hload
      (by simp [Runtime.derefMemoryValue])
    have hret := stmtEvals_returnValues (table := X.table)
      (exprReturnListEvals_cons (by intro _ h; cases h) hce (exprReturnListEvals_nil X.ctx rt))
    have hvb : laneOf (rt.state.loadSlot s) o 1 < 2 ^ r :=
      Nat.lt_of_lt_of_le hlane (Nat.pow_le_pow_right (show 0 < 2 by decide) hr)
    refine ⟨_, hret, ?_⟩
    rw [execStmtList_append_continue _ hx, htail]
    exact ⟨hstop, [laneOf (rt.state.loadSlot s) o 1], [laneOf (rt.state.loadSlot s) o 1], hobs, rfl,
      ⟨hvb, by simp, trivial⟩, by rw [hw2]; exact hR'.storage, hR'.logs.congr (by rw [hw2]) rfl⟩
  · simp only [hle, ↓reduceIte] at hload
    have hgt : maxVal < laneOf (rt.state.loadSlot s) o 1 := by omega
    have htail := eval_enumTail_panic (X := X) (t1 := t1) (t2 := t2) (t3 := t3) hrd hgt hmax
    have hnotle : ¬(SolidCore.Solidity.Shared.norm (laneOf (rt.state.loadSlot s) o 1) ≤
        SolidCore.Solidity.Shared.norm maxVal) := by
      rw [norm_of_lt (by omega), norm_of_lt (by omega)]; omega
    have hce := exprReverts_ptrPathRead (err := RevertData.panic 33) hs.1 (hR.ptr_base hp) hpr hload
      (by simp [Runtime.derefMemoryValue, AbiCleanup.forceValue, AbiCleanup.accepts,
        hnotle, RevertData.enumConversion])
    refine ⟨_, stmtEvals_returnValues_reverts (fun _ h => by cases h) hce, ?_⟩
    rw [execStmtList_append_continue _ hx, htail]
    exact revertAgrees_panic X.P (by decide)

/-- **Dead enum bounds guard (`LC.deadGuard`):** if `l.m` is already known to be `< 2 ^ l.bits ≤ k`,
    then `ite (lt (localVar l.m) (literal k)) [] [panicCode 33]` is a no-op before `ms`. -/
theorem stmtListOK_deadGuard {X : DCtx} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {l : LocalLink} {k : Nat} {ms : List MStmt} {cs : List CStmt}
    (hl : l ∈ S.locals) (h2b : 2 ^ l.bits ≤ k) (hk : k < 2 ^ 256)
    (hRest : StmtListOK X S S' ft rv md ms cs) :
    StmtListOK X S S' ft rv md
      (.ite (.lt (.localVar l.m) (.literal k)) [] [.panicCode (.literal 33)] :: ms) cs := by
  intro d0 d rt hR
  obtain ⟨_, hv⟩ := hR.locals l hl
  have hlt : Denote.evalExpr X.oracle X.fields d (.lt (.localVar l.m) (.literal k)) = some 1 := by
    rw [eval_lt (eval_localVar l.m) (by rw [eval_literal, wordNormalize_eq_of_lt hk])]
    simp [show lookupValue d.bindings l.m < k by omega, Denote.boolWord]
  obtain ⟨o, hcs, hO⟩ := hRest d0 d rt hR
  refine ⟨o, hcs, ?_⟩
  rw [execStmtList_cons, exec_ite hlt]; simpa [execStmtList_nil] using hO

end VeritySolidCore.Direct
