import Lean.Elab.Tactic.Omega
import Verity.Core.Model.ECM

namespace SolidityImportSmoke.PaddedCallInputBounds

/-- In non-wrapping byte offsets, a full padding MSTORE writes beyond the rounded
call input, even when every input byte is initialized. `tail` is the payload start. -/
theorem fullPadStoreExtendsPastInput (tail n : Nat) :
    tail + n ≤ tail + (n + 31) / 32 * 32 ∧
    tail + (n + 31) / 32 * 32 < tail + n + 32 := by
  omega

open Compiler.ECM.PaddedCalldataInput

/-- The emitted Yul compares frame size before subtraction. This is equivalent to
the physical write-footprint and prefix bounds checked by the model. -/
theorem framePreflight (s : Nat) :
    (64 ≤ s ∧ s ≤ rangeLimit - 164 - 32 + 64) ↔
    (64 ≤ s ∧ 164 + ((s - 64 + 31) / 32 * 32) ≤ 164 + (s - 64) + 32 ∧
      164 + (s - 64) + 32 ≤ rangeLimit) := by
  have h := fullPadStoreExtendsPastInput 164 (s - 64)
  unfold rangeLimit
  omega

end SolidityImportSmoke.PaddedCallInputBounds
