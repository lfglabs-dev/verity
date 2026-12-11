import VeritySolidCore.Direct.CheckedRules
import VeritySolidCore.Direct.Views

/-!
# Views for the arithmetic family

The checker reads the model's operators and checked-operation tails backwards. Each view has
an equation lemma (`_eq`): when it succeeds, the model term is the rule's shape.

* `arM?`: the model's pure operator (`+ - *` wrapping, the `exp` builtin, shifts);
* `TK`, `unTail`: a checked operation's two-statement tail, with its parameter (the narrow
  width of `+`, the exponent bound of `**`); equality of the repeated operands is checked with
  `tEq`, an equality on the operand fragment.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source

set_option autoImplicit false

/-! ## Operand equality -/

namespace MV

def mul? : MExpr → Option (MExpr × MExpr) | .mul a b => some (a, b) | _ => none
def div? : MExpr → Option (MExpr × MExpr) | .div a b => some (a, b) | _ => none

theorem mul?_eq {e a b : MExpr} (h : mul? e = some (a, b)) : e = .mul a b := by
  unfold mul? at h; split at h <;> simp_all
theorem div?_eq {e a b : MExpr} (h : div? e = some (a, b)) : e = .div a b := by
  unfold div? at h; split at h <;> simp_all

end MV

/-- Equality on the operand fragment of the tails (false outside it). -/
def tEq : MExpr → MExpr → Bool
  | .mul a1 a2, b => match MV.mul? b with
      | some (b1, b2) => tEq a1 b1 && tEq a2 b2 | none => false
  | .div a1 a2, b => match MV.div? b with
      | some (b1, b2) => tEq a1 b1 && tEq a2 b2 | none => false
  | a, b => MV.mexprEq a b

theorem tEq_sound : ∀ {a b : MExpr}, tEq a b = true → a = b
  | .mul a1 a2, b, h => by
      simp only [tEq] at h; split at h
      · rename_i b1 b2 hb
        simp only [Bool.and_eq_true] at h
        rw [MV.mul?_eq hb, tEq_sound h.1, tEq_sound h.2]
      · cases h
  | .div a1 a2, b, h => by
      simp only [tEq] at h; split at h
      · rename_i b1 b2 hb
        simp only [Bool.and_eq_true] at h
        rw [MV.div?_eq hb, tEq_sound h.1, tEq_sound h.2]
      · cases h
  | .literal _, _, h | .localVar _, _, h | .param _, _, h | .add _ _, _, h | .bitAnd _ _, _, h
  | .lt _ _, _, h => MV.mexprEq_sound h

/-! ## Pure operators -/

/-- The model's pure operator, read backwards: the operands (value first for a shift). -/
def arM? : ArK → MExpr → Option (MExpr × MExpr)
  | .uadd, .add a b | .usub, .sub a b | .umul, .mul a b => some (a, b)
  | .uexp, .externalCall n [a, b] => if n == builtinExpName then some (a, b) else none
  | .shl, .shl s v | .shr, .shr s v => some (v, s)
  | _, _ => none

theorem arM?_eq {k : ArK} {e a b : MExpr} (h : arM? k e = some (a, b)) : e = k.mk a b := by
  unfold arM? at h
  split at h <;> try (cases h; rfl)
  · split at h
    · rename_i hn; cases h; simp only [beq_iff_eq] at hn; subst hn; rfl
    · cases h
  · cases h

/-! ## Checked tails -/

/-- The checked operations with a model tail. -/
inductive TK where
  | mul | div | mod | addN | exp
  deriving Repr, DecidableEq

/-- The tail of kind `k` with parameter `p`. -/
def TK.tail : TK → Nat → String → MExpr → MExpr → List MStmt
  | .mul, _ => mulTail
  | .div, _ => divTail .div
  | .mod, _ => divTail .mod
  | .addN, n => addNTail n
  | .exp, K => expTail K

/-- The width `n` of a mask `2^n - 1` (below 256). -/
def maskW (m : Nat) : Option Nat := (List.range 256).find? (fun n => 2 ^ n - 1 == m)

theorem maskW_eq {m n : Nat} (h : maskW m = some n) : m = 2 ^ n - 1 ∧ n < 256 := by
  unfold maskW at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [beq_iff_eq, List.mem_range] at h1 h2
  exact ⟨h1.symm, h2⟩

def unMulTail (t : String) : List MStmt → Option (MExpr × MExpr)
  | [.letVar t1 (.literal 0), .ite (.eq el (.literal 0)) [.assignVar t2 (.mul el1 er)]
      [.ite (.eq (.div (.mul el2 er2) el3) er3) [.assignVar t3 (.mul el4 er4)]
        [.panic .arithmeticOverflow]]] =>
      if t1 == t && t2 == t && t3 == t && tEq el el1 && tEq el el2 && tEq el el3 && tEq el el4 &&
        tEq er er2 && tEq er er3 && tEq er er4 then some (el, er) else none
  | _ => none

def unDivTail (t : String) : List MStmt → Option (MExpr × MExpr)
  | [.letVar t1 (.literal 0), .ite (.eq er (.literal 0)) [.panic .divisionByZero]
      [.assignVar t2 (.div el er2)]] =>
      if t1 == t && t2 == t && tEq er er2 then some (el, er) else none
  | _ => none

def unModTail (t : String) : List MStmt → Option (MExpr × MExpr)
  | [.letVar t1 (.literal 0), .ite (.eq er (.literal 0)) [.panic .divisionByZero]
      [.assignVar t2 (.mod el er2)]] =>
      if t1 == t && t2 == t && tEq er er2 then some (el, er) else none
  | _ => none

def unAddNTail (t : String) : List MStmt → Option (MExpr × MExpr × Nat)
  | [.letVar t1 (.literal 0), .ite (.lt (.literal m) (.add el er)) [.panic .arithmeticOverflow]
      [.assignVar t2 (.add el2 er2)]] =>
      match maskW m with
      | some n => if t1 == t && t2 == t && tEq el el2 && tEq er er2 then some (el, er, n) else none
      | none => none
  | _ => none

def unExpTail (t : String) : List MStmt → Option (MExpr × MExpr × Nat)
  | [.letVar t1 (.literal 0), .ite (.lt (.literal K) er) [.panic .arithmeticOverflow]
      [.assignVar t2 (.externalCall nm [el, er2])]] =>
      if t1 == t && t2 == t && nm == builtinExpName && tEq er er2 then some (el, er, K) else none
  | _ => none

/-- Read a checked tail backwards: the operands and the parameter. -/
def unTail : TK → String → List MStmt → Option (MExpr × MExpr × Nat)
  | .mul, t, tail => (unMulTail t tail).map fun (a, b) => (a, b, 0)
  | .div, t, tail => (unDivTail t tail).map fun (a, b) => (a, b, 0)
  | .mod, t, tail => (unModTail t tail).map fun (a, b) => (a, b, 0)
  | .addN, t, tail => unAddNTail t tail
  | .exp, t, tail => unExpTail t tail

theorem unMulTail_eq {t : String} {tail : List MStmt} {el er : MExpr}
    (h : unMulTail t tail = some (el, er)) : tail = mulTail t el er := by
  unfold unMulTail at h
  split at h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
      rw [← tEq_sound h1, ← tEq_sound h2, ← tEq_sound h3, ← tEq_sound h4, ← tEq_sound h5,
        ← tEq_sound h6, ← tEq_sound h7]; rfl
    · cases h
  · cases h

theorem unDivTail_eq {t : String} {tail : List MStmt} {el er : MExpr}
    (h : unDivTail t tail = some (el, er)) : tail = divTail .div t el er := by
  unfold unDivTail at h
  split at h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, h1⟩ := hc
      rw [← tEq_sound h1]; rfl
    · cases h
  · cases h

theorem unModTail_eq {t : String} {tail : List MStmt} {el er : MExpr}
    (h : unModTail t tail = some (el, er)) : tail = divTail .mod t el er := by
  unfold unModTail at h
  split at h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, h1⟩ := hc
      rw [← tEq_sound h1]; rfl
    · cases h
  · cases h

theorem unAddNTail_eq {t : String} {tail : List MStmt} {el er : MExpr} {n : Nat}
    (h : unAddNTail t tail = some (el, er, n)) : tail = addNTail n t el er ∧ n < 256 := by
  unfold unAddNTail at h
  split at h
  · split at h
    · rename_i m _ _ _ _ _ n' hm
      split at h
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := hc
        obtain ⟨rfl, hn⟩ := maskW_eq hm
        rw [← tEq_sound h1, ← tEq_sound h2]; exact ⟨rfl, hn⟩
      · cases h
    · cases h
  · cases h

theorem unExpTail_eq {t : String} {tail : List MStmt} {el er : MExpr} {K : Nat}
    (h : unExpTail t tail = some (el, er, K)) : tail = expTail K t el er := by
  unfold unExpTail at h
  split at h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩ := hc
      rw [← tEq_sound h1]; rfl
    · cases h
  · cases h

end VeritySolidCore.Direct
