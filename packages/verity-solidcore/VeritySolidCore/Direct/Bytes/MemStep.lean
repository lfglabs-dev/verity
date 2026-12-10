import VeritySolidCore.Direct.Bytes.Digit
import VeritySolidCore.Direct.ModelSteps

/-!
# Byte-memory step lemmas and model expression-evaluation helpers

Foundational lemmas for reasoning about Verity's `DenoteMemory.Memory` and `Denote.evalExpr`:
- Word/byte round-tripping (`wordValue_dig`, `wordValue_lt`, `valueWord_zero`).
- Single-byte update via word read-modify-write (`setByteW`, `setByteW_readByte`).
- `Memory.copyFrom` byte-level reads (`readByte_copyFrom_in`, `readByte_copyFrom_out`).
- `PhysicalMemory.Coherent` preservation (`coherent_install`, `install_self`).
- Expression step equations for arithmetic, shifts, and `mload`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open VeritySolidCore.Direct
open Verity.Core

/-! ## Word and byte-memory helpers -/

/-- Base-256 digit `31 - k` of a big-endian word's numeric value is its `k`-th byte. -/
theorem wordValue_dig (w : Word) (k : Fin 32) :
    dig (wordValue w).val (31 - k.val) = (w k).val := by
  have h := congrArg (fun f => (f k).val) (valueWord_wordValue w)
  simpa [valueWord] using h

/-- The numeric value of a 32-byte word is strictly below `256^32`. -/
theorem wordValue_lt (w : Word) : (wordValue w).val < 256 ^ 32 := by
  have := (wordValue w).isLt
  simpa [Uint256.modulus, UINT256_MODULUS] using this

/-- Every byte of `valueWord 0` is `zeroByte`. -/
theorem valueWord_zero (k : Fin 32) : (valueWord (Uint256.ofNat 0)) k = zeroByte := by
  apply Fin.ext
  simp [valueWord, zeroByte]

/-- Word-level "set a zero byte by addition" write at byte `j` of the word starting at `a`. -/
def setByteW (m : Memory) (a j b : Nat) : Memory :=
  m.writeWord a (valueWord (Uint256.ofNat
    ((wordValue (m.readWord a)).val + b * 256 ^ (31 - j))))

/-- When byte `a + j` is zero, `setByteW m a j b` sets byte `a + j` to `b` and preserves all
    other bytes. -/
theorem setByteW_readByte (m : Memory) {a j b : Nat} (hj : j < 32) (hb : b < 256)
    (hz : (m.readByte (a + j)).val = 0) (x : Nat) :
    ((setByteW m a j b).readByte x).val = if x = a + j then b else (m.readByte x).val := by
  unfold setByteW
  by_cases hin : a ≤ x ∧ x < a + 32
  · obtain ⟨k, rfl⟩ : ∃ k, x = a + k := ⟨x - a, by omega⟩
    have hk : k < 32 := by omega
    have hr := Memory.readByte_writeWord_at m a (valueWord (Uint256.ofNat
      ((wordValue (m.readWord a)).val + b * 256 ^ (31 - j)))) ⟨k, hk⟩
    simp only at hr
    rw [hr]
    have hzd : dig (wordValue (m.readWord a)).val (31 - j) = 0 := by
      rw [wordValue_dig (m.readWord a) ⟨j, hj⟩]; exact hz
    have hlt := add_digit_lt (wordValue_lt (m.readWord a)) (by omega : 31 - j < 32) hzd hb
    have hmod : Uint256.modulus = 256 ^ 32 := by decide
    show ((wordValue (m.readWord a)).val + b * 256 ^ (31 - j)) % Uint256.modulus /
        256 ^ (31 - k) % 256 = _
    rw [hmod, Nat.mod_eq_of_lt hlt]
    have hd := dig_add (e' := 31 - k) hzd hb
    unfold dig at hd
    rw [hd]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [if_neg (by omega), if_neg (by omega)]
      have := wordValue_dig (m.readWord a) ⟨k, hk⟩
      unfold dig at this
      rw [this]
      rfl
  · rw [Memory.readByte_writeWord_outside _ _ _ _ (by omega), if_neg (by omega)]

/-- Reading a byte inside the destination window of `Memory.copyFrom`. -/
theorem readByte_copyFrom_in (m : Memory) (src : Nat → DenoteMemory.Byte) {dst so n x : Nat}
    (h : dst ≤ x ∧ x < dst + n) :
    (m.copyFrom src dst so n).readByte x = src (so + (x - dst)) := by
  have hn : n ≠ 0 := by omega
  have hsz : x < (m.copyFrom src dst so n).size := by
    have h1 := expandedLength_covers (dst + n)
    have h2 : expandedLength (dst + n) ≤ (m.copyFrom src dst so n).size := by
      simp only [Memory.copyFrom, hn, if_false, Memory.expand]; exact Nat.le_max_right _ _
    omega
  unfold Memory.readByte; rw [if_pos hsz]
  simp only [Memory.copyFrom, hn, if_false, dif_pos h]

/-- Reading a byte outside the destination window of `Memory.copyFrom`. -/
theorem readByte_copyFrom_out (m : Memory) (src : Nat → DenoteMemory.Byte) {dst so n x : Nat}
    (h : ¬ (dst ≤ x ∧ x < dst + n)) :
    (m.copyFrom src dst so n).readByte x = m.readByte x := by
  by_cases hn : n = 0
  · subst hn; rfl
  have grows : m.size ≤ (m.copyFrom src dst so n).size := by
    simp only [Memory.copyFrom, hn, if_false]; exact Memory.expand_size_ge _ _
  by_cases hin : x < (m.copyFrom src dst so n).size
  · unfold Memory.readByte; rw [if_pos hin]
    simp only [Memory.copyFrom, hn, if_false, dif_neg h]
    rfl
  · have : ¬ x < m.size := by omega
    unfold Memory.readByte; rw [if_neg hin, if_neg this]

/-- Installing any physical memory produces a coherent `ContractState`. -/
theorem coherent_install (w : Verity.ContractState) (m : Memory) :
    Compiler.CompilationModel.PhysicalMemory.Coherent (w.installPhysicalMemory m) :=
  fun _ => rfl

/-- Installing a coherent state's own `byteMemory` is a no-op. -/
theorem install_self (w : Verity.ContractState)
    (h : Compiler.CompilationModel.PhysicalMemory.Coherent w) :
    w.installPhysicalMemory w.byteMemory = w := by
  have hm : (fun o => wordValue (w.byteMemory.readWord o)) = w.memory :=
    funext fun x => (h x).symm
  show { w with byteMemory := w.byteMemory, memory := _ } = w
  rw [hm]

/-! ## Expression evaluation step equations -/

section EvalSteps

variable {oracle : DenoteOracle} {fields : List Field}

/-- Evaluation step for `Expr.sub`. -/
theorem eval_sub {d : DenoteState} {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.sub a b) =
      some ((Uint256.ofNat va) - (Uint256.ofNat vb)).val := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Evaluation step for `Expr.mul`. -/
theorem eval_mul {d : DenoteState} {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.mul a b) =
      some ((Uint256.ofNat va) * (Uint256.ofNat vb)).val := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Evaluation step for `Expr.div`. -/
theorem eval_div {d : DenoteState} {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.div a b) =
      some ((Uint256.ofNat va) / (Uint256.ofNat vb)).val := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Evaluation step for `Expr.shl`. -/
theorem eval_shl {d : DenoteState} {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.shl a b) = some (Uint256.shl va vb).val := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Evaluation step for `Expr.mload`. -/
theorem eval_mload {d : DenoteState} {a : Expr} {va : Nat}
    (ha : evalExpr oracle fields d a = some va) :
    evalExpr oracle fields d (.mload a) = some (d.world.memory va).val := by
  unfold evalExpr; rw [ha]; rfl

/-- Evaluation of a literal strictly below `2^256`. -/
theorem lit_small {d : DenoteState} {n : Nat} (h : n < 2 ^ 256) :
    evalExpr oracle fields d (.literal n) = some n := by
  rw [eval_literal]; congr 1
  show n % Uint256.modulus = n
  rw [modulus_eq]; exact Nat.mod_eq_of_lt h

/-- Evaluation of `e - (e / 32) * 32` as `i % 32`. -/
theorem eval_mod32 {d : DenoteState} {e : Expr} {i : Nat}
    (he : evalExpr oracle fields d e = some i) (hi : i < 2 ^ 256) :
    evalExpr oracle fields d (.sub e (.mul (.div e (.literal 32)) (.literal 32))) =
      some (i % 32) := by
  have h32 : evalExpr oracle fields d (.literal 32) = some 32 := lit_small (by decide)
  have hdiv := eval_div he h32
  rw [u_div hi (by decide) (by decide)] at hdiv
  have hmul := eval_mul hdiv h32
  rw [u_mul (by omega) (by omega) (by decide)] at hmul
  rw [eval_sub he hmul, u_sub hi (by omega)]
  congr 1; omega

/-- Evaluation of `8 * (31 - (e - (e / 32) * 32))` as `8 * (31 - i % 32)`. -/
theorem eval_shift8 {d : DenoteState} {e : Expr} {i : Nat}
    (he : evalExpr oracle fields d e = some i) (hi : i < 2 ^ 256) :
    evalExpr oracle fields d (.mul (.literal 8) (.sub (.literal 31)
      (.sub e (.mul (.div e (.literal 32)) (.literal 32))))) = some (8 * (31 - i % 32)) := by
  have h8 : evalExpr oracle fields d (.literal 8) = some 8 := lit_small (by decide)
  have h31 : evalExpr oracle fields d (.literal 31) = some 31 := lit_small (by decide)
  have hm := eval_mod32 he hi
  have hs := eval_sub h31 hm
  rw [u_sub (by decide) (by omega)] at hs
  rw [eval_mul h8 hs, u_mul (by omega) (by decide) (by omega)]

/-- Evaluation of `a + (e / 32) * 32` as `va + i / 32 * 32`. -/
theorem eval_wordBase {d : DenoteState} {a e : Expr} {va i : Nat}
    (ha : evalExpr oracle fields d a = some va) (he : evalExpr oracle fields d e = some i)
    (hb : va + i < 2 ^ 255) :
    evalExpr oracle fields d (.add a (.mul (.div e (.literal 32)) (.literal 32))) =
      some (va + i / 32 * 32) := by
  have h32 : evalExpr oracle fields d (.literal 32) = some 32 := lit_small (by decide)
  have hdiv := eval_div he h32
  rw [u_div (by omega) (by decide) (by decide)] at hdiv
  have hmul := eval_mul hdiv h32
  rw [u_mul (by omega) (by omega) (by decide)] at hmul
  rw [eval_add ha hmul, u_add (by omega)]

end EvalSteps

end VeritySolidCore.Direct.Bytes
