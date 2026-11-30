import Contracts.Common
import Verity.Proofs.Stdlib.Automation

/-!
# View frame theorems over revert paths

Regression check for the `_view_frame` theorem `verity_contract` generates for every
parameterless `view` function: it must elaborate, within the default `maxHeartbeats`, for
bodies that only read state and may revert.
- `decremented`: checked subtraction (`subPanic`, `Panic(0x11)`).
- `incremented`, `doubled`: checked addition and multiplication.
- `nonZero`: `require`.
- `checkedSum`: `requireSomeUint` over `safeAdd`.
- `positive`: a custom-error revert (`requireError`).
- `chained`: several of the above in sequence.

Both the generated theorems and the `verity_view_frame` tactic (the `_by_tactic` theorems
below) prove them through the `Verity.Specs.StatePreserving` closure; before it, all
fourteen failed with `unsolved goals`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

verity_contract ViewFrameRevertSmoke where
  storage
    counter : Uint256 := slot 0
    other : Uint256 := slot 1

  errors
    error NonPositive(Uint256)

  function view decremented () : Uint256 := do
    let x ← getStorage counter
    let y ← subPanic x 1
    return y

  function view incremented () : Uint256 := do
    let x ← getStorage counter
    let y ← addPanic x 1
    return y

  function view doubled () : Uint256 := do
    let x ← getStorage counter
    let y ← mulPanic x 2
    return y

  function view nonZero () : Uint256 := do
    let x ← getStorage counter
    require (x != 0) "counter is zero"
    return x

  function view checkedSum () : Uint256 := do
    let x ← getStorage counter
    let y ← getStorage other
    let z ← requireSomeUint (safeAdd x y) "sum overflow"
    return z

  function view positive () : Uint256 := do
    let x ← getStorage counter
    requireError (x != 0) NonPositive(x)
    return x

  function view chained () : Uint256 := do
    let x ← getStorage counter
    let y ← getStorage other
    require (y != 0) "other is zero"
    let a ← subPanic x 1
    let b ← addPanic a y
    let c ← mulPanic b 2
    let d ← requireSomeUint (safeAdd c y) "sum overflow"
    return d

theorem ViewFrameRevertSmoke.decremented_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.decremented.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.decremented

theorem ViewFrameRevertSmoke.incremented_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.incremented.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.incremented

theorem ViewFrameRevertSmoke.doubled_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.doubled.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.doubled

theorem ViewFrameRevertSmoke.nonZero_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.nonZero.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.nonZero

theorem ViewFrameRevertSmoke.checkedSum_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.checkedSum.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.checkedSum

theorem ViewFrameRevertSmoke.positive_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.positive.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.positive

theorem ViewFrameRevertSmoke.chained_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameRevertSmoke.chained.run s).snd := by
  verity_view_frame ViewFrameRevertSmoke.chained

end Contracts.Smoke
