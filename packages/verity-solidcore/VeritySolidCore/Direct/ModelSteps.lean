import Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
import Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
import Compiler.Proofs.SolidityImport.SolAST.CertSound

/-!
# Step equations for the imported model's semantics (`Denote.execStmt` / `evalExpr`)

One equation per construct the direct checker relates, proved by unfolding the evaluator
once here, so that the rule proofs never unfold `evalExpr`/`execStmt` (their equation
lemmas are large). Sequencing (`execStmtList_cons`, `execStmtList_append`) and the frame
facts about unwritten bindings (`execStmtList_preserves_unwritten_binding`,
`evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals`) are link C's, reused as they are.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote

variable {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}

/-! ## Expressions -/

theorem eval_literal (n : Nat) : evalExpr oracle fields d (.literal n) = some (wordNormalize n) :=
  rfl
theorem eval_localVar (x : String) :
    evalExpr oracle fields d (.localVar x) = some (lookupValue d.bindings x) := rfl
theorem eval_param (x : String) :
    evalExpr oracle fields d (.param x) = some (lookupValue d.bindings x) := rfl
theorem eval_blockTimestamp :
    evalExpr oracle fields d .blockTimestamp = some d.world.blockTimestamp.val := rfl

theorem eval_add {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.add a b) =
      some ((Verity.Core.Uint256.ofNat va) + (Verity.Core.Uint256.ofNat vb)).val := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_bitAnd {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.bitAnd a b) = some (Verity.Core.Uint256.and va vb).val := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_lt {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.lt a b) = some (boolWord (decide (va < vb))) := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_gt {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.gt a b) = some (boolWord (decide (va > vb))) := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_keccak {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.keccak256 a b) =
      some (oracle.keccakMemorySlice d.world.memory va vb) := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_rawRead {name : String} {i : Expr} {vi : Nat} {f : Field} {slot : Nat}
    (hi : evalExpr oracle fields d i = some vi)
    (hf : findFieldWithResolvedSlot fields name = some (f, slot))
    (hty : f.ty = .uint256) :
    evalExpr oracle fields d (.storageArrayElement name i) =
      some (readFieldWord d.world f vi).val := by
  obtain ⟨n, ty, tr, sl, pb, al⟩ := f
  cases hty
  unfold evalExpr; rw [hi]; simp only [bind, Option.bind, hf]

theorem eval_storage {name : String} {f : Field} {slot : Nat}
    (hf : findFieldWithResolvedSlot fields name = some (f, slot)) (hp : f.packedBits = none) :
    evalExpr oracle fields d (.storage name) = some (readFieldWord d.world f slot).val := by
  unfold evalExpr; rw [hf]; simp only [hp]

theorem eval_shr {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.shr a b) = some (Verity.Core.Uint256.shr va vb).val := by
  unfold evalExpr; rw [ha, hb]; rfl

theorem eval_calldataload {a : Expr} {va : Nat} (ha : evalExpr oracle fields d a = some va) :
    evalExpr oracle fields d (.calldataload a) =
      some (calldataloadWord d.selector d.world.calldata va) := by
  unfold evalExpr; rw [ha]; rfl

theorem eval_logicalNot {a : Expr} {va : Nat} (ha : evalExpr oracle fields d a = some va) :
    evalExpr oracle fields d (.logicalNot a) = some (boolWord (decide (va = 0))) := by
  unfold evalExpr; rw [ha]; rfl

theorem eval_bitNot {a : Expr} {va : Nat} (ha : evalExpr oracle fields d a = some va) :
    evalExpr oracle fields d (.bitNot a) =
      some (Verity.Core.Uint256.not (Verity.Core.Uint256.ofNat va)).val := by
  unfold evalExpr; rw [ha]; rfl

/-! ## Statements -/

theorem exec_letVar {x : String} {e : Expr} {v : Nat} (h : evalExpr oracle fields d e = some v) :
    execStmt oracle fields d (.letVar x e) =
      .continue { d with bindings := bindValue d.bindings x v } := by
  unfold execStmt; rw [h]

theorem exec_assignVar {x : String} {e : Expr} {v : Nat}
    (h : evalExpr oracle fields d e = some v) :
    execStmt oracle fields d (.assignVar x e) =
      .continue { d with bindings := bindValue d.bindings x v } := by
  unfold execStmt; rw [h]

theorem exec_mstore {a b : Expr} {va vb : Nat} (ha : evalExpr oracle fields d a = some va)
    (hb : evalExpr oracle fields d b = some vb) :
    execStmt oracle fields d (.mstore a b) =
      .continue { d with world := d.world.writePhysicalMemoryValue va vb } := by
  unfold execStmt; rw [ha, hb]

theorem exec_ite {c : Expr} {t e : List Stmt} {v : Nat}
    (h : evalExpr oracle fields d c = some v) :
    execStmt oracle fields d (.ite c t e) =
      if v != 0 then execStmtList oracle fields d t else execStmtList oracle fields d e := by
  unfold execStmt; rw [h]

theorem exec_panic (code : Verity.Core.PanicCode) :
    execStmt oracle fields d (.panic code) = .revertWithData (panicBytes code.toNat) := by
  unfold execStmt; rfl

theorem exec_revertEmpty : execStmt oracle fields d .revertEmpty = .revertWithData [] := by
  unfold execStmt; rfl

theorem exec_stop : execStmt oracle fields d .stop = .stop { d with observedStop := true } := by
  unfold execStmt; rfl

theorem exec_returnValues {es : List Expr} {vs : List Nat}
    (h : evalExprList oracle fields d es = some vs) :
    execStmt oracle fields d (.returnValues es) =
      .stop { d with observedReturnWords := some (vs.map wordNormalize), observedStop := false } := by
  unfold execStmt; rw [h]

theorem exec_requireError_true {c : Expr} {name : String} {args : List Expr} {v : Nat}
    (h : evalExpr oracle fields d c = some v) (hv : v ≠ 0) :
    execStmt oracle fields d (.requireError c name args) = .continue d := by
  unfold execStmt; rw [h]; simp [hv]

theorem exec_requireError_false {c : Expr} {name : String} {args : List Expr} {vs : List Nat}
    {bytes : List UInt8} (h : evalExpr oracle fields d c = some 0)
    (hargs : evalExprList oracle fields d args = some vs)
    (hb : customErrorBytes oracle d.errors name vs = some bytes) :
    execStmt oracle fields d (.requireError c name args) = .revertWithData bytes := by
  unfold execStmt; rw [h]; simp [hargs, hb]

theorem exec_setStorage {name : String} {e : Expr} {v : Nat} {slots : List Nat}
    (hs : findFieldWriteSlots fields name = some slots)
    (h : evalExpr oracle fields d e = some v) :
    execStmt oracle fields d (.setStorage name e) =
      .continue { d with world := writeUintFieldSlots fields name d.world slots v } := by
  unfold execStmt; rw [hs, h]

end VeritySolidCore.Direct
