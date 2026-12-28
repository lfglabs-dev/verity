/-
Copyright (c) 2026 Verity Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone Kernel-Decidable `PUSH1..PUSH32`-Aware `JUMPDEST` Scanner
(`Compiler.SolcCert.Jumpdest`).

Provides pure, dependency-free jump-destination scanning over `code : List UInt8`
ready to bridge to `EvmYul.EVM.D_J_total` and `EvmYul.EVM.D_J` inside Stage 3.0.
-/

set_option autoImplicit false

namespace Compiler.SolcCert

/-- Advance program counter past `op` and any `PUSH1..PUSH32` (`0x60..0x7f`) immediate bytes. -/
def nextPcAfterOp (op : UInt8) (pc : Nat) : Nat :=
  if 0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f then
    pc + 1 + (op.toNat - 0x5f)
  else
    pc + 1

/-- `nextPcAfterOp` always strictly advances the program counter. -/
theorem nextPcAfterOp_gt (op : UInt8) (pc : Nat) : pc < nextPcAfterOp op pc := by
  unfold nextPcAfterOp
  split <;> omega

/-- Collect valid `JUMPDEST` (`0x5b`) program counters strictly inside `[0, codeEndOffset)`. -/
def scanJumpdestsAux (code : List UInt8) (codeEndOffset pc fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
      if pc < codeEndOffset then
        match code[pc]? with
        | none => acc
        | some op =>
            let acc' := if op == 0x5b then pc :: acc else acc
            scanJumpdestsAux code codeEndOffset (nextPcAfterOp op pc) fuel' acc'
      else
        acc

/-- Entry point scanning `[0, min codeEndOffset code.length)`. -/
def scanJumpdests (code : List UInt8) (codeEndOffset : Nat) : List Nat :=
  scanJumpdestsAux code codeEndOffset 0 codeEndOffset []

/-- Every program counter added by `scanJumpdestsAux` is strictly below `codeEndOffset`
    and genuinely holds opcode `0x5b` (`JUMPDEST`). -/
theorem mem_scanJumpdestsAux_sound (code : List UInt8) (codeEndOffset pc fuel : Nat)
    (acc : List Nat)
    (hAcc : ∀ target ∈ acc, target < codeEndOffset ∧ code[target]? = some 0x5b) :
    ∀ target ∈ scanJumpdestsAux code codeEndOffset pc fuel acc,
      target < codeEndOffset ∧ code[target]? = some 0x5b := by
  induction fuel generalizing pc acc with
  | zero => exact hAcc
  | succ fuel' ih =>
      unfold scanJumpdestsAux
      by_cases hlt : pc < codeEndOffset
      · simp only [hlt, ↓reduceIte]
        cases hop : code[pc]? with
        | none => exact hAcc
        | some op =>
            apply ih
            intro target ht
            by_cases hjd : (op == 0x5b) = true
            · simp only [hjd, ↓reduceIte, List.mem_cons] at ht
              rcases ht with rfl | hmem
              · have heq : op = 0x5b := beq_iff_eq.mp hjd
                exact ⟨hlt, by rw [hop, heq]⟩
              · exact hAcc target hmem
            · simp only [hjd, Bool.false_eq_true, ↓reduceIte] at ht
              exact hAcc target ht
      · simp only [hlt, ↓reduceIte]
        exact hAcc

/-- Soundness of `scanJumpdests`. -/
theorem mem_scanJumpdests_sound (code : List UInt8) (codeEndOffset target : Nat)
    (hmem : target ∈ scanJumpdests code codeEndOffset) :
    target < codeEndOffset ∧ code[target]? = some 0x5b := by
  apply mem_scanJumpdestsAux_sound code codeEndOffset 0 codeEndOffset []
  · intro t ht; cases ht
  · exact hmem

end Compiler.SolcCert
