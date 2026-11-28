import Contracts.Common

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

/-!
`revertEmpty` ends the call with a revert whose payload is empty, in the executable EDSL as in
the compiled code (`revert(0, 0)`, `Stmt.revertEmpty`). Nothing after it runs, and it journals
no external call.
-/
verity_contract RevertEmptySmoke where
  storage
    marker : Uint256 := slot 0

  function stopIf (failed : Bool) : Unit := do
    if failed then
      revertEmpty
    else
      pure ()
    setStorage marker 1

/-- When the branch is taken, the call reverts with empty revert data, in the unchanged state. -/
theorem stopIf_reverts (s : ContractState) :
    (RevertEmptySmoke.stopIf true).run s = .revert (.raw []) s :=
  rfl

/-- Otherwise execution continues and writes `marker`. -/
theorem stopIf_continues (s : ContractState) :
    ∃ s', (RevertEmptySmoke.stopIf false).run s = .success () s' ∧
      s'.storage 0 = 1 := by
  exact ⟨_, rfl, rfl⟩

end Contracts.Smoke
