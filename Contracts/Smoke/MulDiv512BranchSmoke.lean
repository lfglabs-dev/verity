import Contracts.Smoke.Storage

/-!
# `mulDiv512Down`/`Up` in an `if` branch and nested in an expression

In a contract body both run as the reverting `mulDiv512DownChecked`/`mulDiv512UpChecked`.
Only the taken branch runs: `floorUnlessZero a b 0` returns `0` instead of reverting, and
`ceilPlusOne a b 0` reverts with empty data. `test/MulDiv512Smoke.t.sol` checks the compiled
contract.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

verity_contract MulDiv512BranchSmoke where
  storage

  function floorUnlessZero (a : Uint256, b : Uint256, c : Uint256) : Uint256 := do
    let q := if c == 0 then 0 else mulDiv512Down a b c
    return q

  function ceilPlusOne (a : Uint256, b : Uint256, c : Uint256) : Uint256 := do
    return add (mulDiv512Up a b c) 1

/-- `2^256 - 1`. -/
private def wordMax : Uint256 := Verity.Core.Uint256.ofNat Verity.Stdlib.Math.MAX_UINT256

example : ((MulDiv512BranchSmoke.floorUnlessZero 1 1 0).run Verity.defaultState).getValue? =
    some 0 := by
  rfl

example : (MulDiv512BranchSmoke.floorUnlessZero wordMax wordMax 1).run Verity.defaultState =
    ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

example : ((MulDiv512BranchSmoke.floorUnlessZero 3 5 2).run Verity.defaultState).getValue? =
    some 7 := by
  rfl

example : (MulDiv512BranchSmoke.ceilPlusOne 1 1 0).run Verity.defaultState =
    ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

example : ((MulDiv512BranchSmoke.ceilPlusOne 3 5 2).run Verity.defaultState).getValue? =
    some 9 := by
  rfl

end Contracts.Smoke
