import Contracts.Common
import Verity.Proofs.Stdlib.Automation

/-!
# View frame theorems over memory writes in loops

Regression check for the `_view_frame` theorem `verity_contract` generates for every
parameterless `view` function that writes memory inside a `forEach`. Memory is not part of
the state a `view` must preserve (`Verity.Specs.viewPreservesState`).
- `fill`: `mstore` of each index into an array laid out at the free pointer.
- `copyCalldata`: `calldatacopy` per iteration.
- `copyReturndata`: `returndatacopy` per iteration (it may revert out of bounds).
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

set_option linter.unusedVariables false in
verity_contract ViewFrameMemorySmoke where
  storage
    count : Uint256 := slot 0

  function view fill ()
    local_obligations [memory_frame := assumed "Writes one word per index after the free pointer."]
    : Uint256 := do
    let c ← getStorage count
    let p := mload 64
    forEach "i" c (do
      mstore (add p (mul 32 i)) i)
    return c

  function view copyCalldata ()
    local_obligations [memory_frame := assumed "Copies the first calldata word to each slot."]
    : Uint256 := do
    let c ← getStorage count
    forEach "i" c (do
      calldatacopy (mul 32 i) 0 32)
    return c

  function view copyReturndata ()
    local_obligations [memory_frame := assumed "Copies the first returndata word to each slot."]
    : Uint256 := do
    let c ← getStorage count
    forEach "i" c (do
      returndataCopy (mul 32 i) 0 32)
    return c

theorem ViewFrameMemorySmoke.fill_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameMemorySmoke.fill.run s).snd := by
  verity_view_frame ViewFrameMemorySmoke.fill

theorem ViewFrameMemorySmoke.copyCalldata_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameMemorySmoke.copyCalldata.run s).snd := by
  verity_view_frame ViewFrameMemorySmoke.copyCalldata

theorem ViewFrameMemorySmoke.copyReturndata_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameMemorySmoke.copyReturndata.run s).snd := by
  verity_view_frame ViewFrameMemorySmoke.copyReturndata

end Contracts.Smoke
