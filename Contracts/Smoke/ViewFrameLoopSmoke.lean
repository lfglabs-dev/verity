import Contracts.Common
import Verity.Proofs.Stdlib.Automation

/-!
# View frame theorems over loops

Regression check for the `_view_frame` theorem `verity_contract` generates for every
parameterless `view` function whose body runs a `forEach` that threads `let mut` locals
(lowered to `Contracts.loopList`).
- `walk`: a mapping walk, one loop-carried local read from storage.
- `sumIdx`: one loop-carried local updated with pure arithmetic.
- `pairSum`: two loop-carried locals (a tuple state).
- `checkedSum`: a loop body that may revert (`addPanic`).
- `plainLoop`: a loop with no loop-carried local.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

set_option linter.unusedVariables false in
verity_contract ViewFrameLoopSmoke where
  storage
    next : Address → Uint256 := slot 0
    count : Uint256 := slot 1

  function view walk () : Uint256 := do
    let c ← getStorage count
    let mut cur ← getMapping next (wordToAddress 1)
    forEach "i" c (do
      cur ← getMapping next (wordToAddress cur))
    return cur

  function view sumIdx () : Uint256 := do
    let c ← getStorage count
    let mut acc := 0
    forEach "i" c (do
      acc := add acc i)
    return acc

  function view pairSum () : Uint256 := do
    let c ← getStorage count
    let mut a := 0
    let mut b := 1
    forEach "i" c (do
      a := add a b
      b := add b i)
    return add a b

  function view checkedSum () : Uint256 := do
    let c ← getStorage count
    let mut acc := 0
    forEach "i" c (do
      let y ← addPanic acc i
      acc := y)
    return acc

  function view plainLoop () : Uint256 := do
    let c ← getStorage count
    forEach "i" c (do
      let x ← getMapping next (wordToAddress i)
      require (x != 0) "zero link")
    return c

theorem ViewFrameLoopSmoke.walk_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameLoopSmoke.walk.run s).snd := by
  verity_view_frame ViewFrameLoopSmoke.walk

theorem ViewFrameLoopSmoke.sumIdx_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameLoopSmoke.sumIdx.run s).snd := by
  verity_view_frame ViewFrameLoopSmoke.sumIdx

theorem ViewFrameLoopSmoke.pairSum_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameLoopSmoke.pairSum.run s).snd := by
  verity_view_frame ViewFrameLoopSmoke.pairSum

theorem ViewFrameLoopSmoke.checkedSum_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameLoopSmoke.checkedSum.run s).snd := by
  verity_view_frame ViewFrameLoopSmoke.checkedSum

theorem ViewFrameLoopSmoke.plainLoop_view_frame_by_tactic (s : ContractState) :
    Verity.Specs.viewPreservesState s (ViewFrameLoopSmoke.plainLoop.run s).snd := by
  verity_view_frame ViewFrameLoopSmoke.plainLoop

end Contracts.Smoke
