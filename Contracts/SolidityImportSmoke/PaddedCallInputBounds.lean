import Lean.Elab.Tactic.Omega

namespace SolidityImportSmoke.PaddedCallInputBounds

/-- In non-wrapping byte offsets, a full padding MSTORE writes beyond the rounded
call input, even when every input byte is initialized. `tail` is the payload start. -/
theorem fullPadStoreExtendsPastInput (tail n : Nat) :
    tail + n ≤ tail + (n + 31) / 32 * 32 ∧
    tail + (n + 31) / 32 * 32 < tail + n + 32 := by
  omega

end SolidityImportSmoke.PaddedCallInputBounds
