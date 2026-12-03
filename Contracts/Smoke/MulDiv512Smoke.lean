import Contracts.Smoke.Storage

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

-- `mulDiv512Down(a, b, c)` and `mulDiv512Up(a, b, c)` compile to a Yul
-- helper that performs `floor((a * b) / c)` / `ceil((a * b) / c)` at
-- 512-bit precision using the OpenZeppelin/Solmate `FullMath.mulDiv`
-- algorithm. They revert on division by zero and on quotient overflow.
-- Unlike `mulDivDown` / `mulDivUp` (which compile to `div(mul(a, b), c)`
-- and require the intermediate product to fit in 256 bits), the
-- 512-bit variants handle the full Solidity `Math.mulDiv` semantics
-- needed by Cork Phoenix and other DeFi math.
-- In the executable EDSL, the macro runs them as `mulDiv512DownChecked` /
-- `mulDiv512UpChecked`, which revert with empty data exactly where the helper
-- does; the `example`s below pin that.
verity_contract MulDiv512Smoke where
  storage
    lastFloor : Uint256 := slot 0
    lastCeil  : Uint256 := slot 1

  function storeFloor (a : Uint256, b : Uint256, c : Uint256) : Uint256 := do
    let q := mulDiv512Down a b c
    setStorage lastFloor q
    return q

  function storeCeil (a : Uint256, b : Uint256, c : Uint256) : Uint256 := do
    let q := mulDiv512Up a b c
    setStorage lastCeil q
    return q

/-- `2^256 - 1`. -/
private def wordMax : Uint256 := Verity.Core.Uint256.ofNat Verity.Stdlib.Math.MAX_UINT256

/-- A zero divisor reverts with empty data, as the compiled helper's `revert(0, 0)`. -/
example : (MulDiv512Smoke.storeFloor 1 1 0).run Verity.defaultState =
    ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

example : (MulDiv512Smoke.storeCeil 1 1 0).run Verity.defaultState =
    ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

/-- Floor overflow: `(2^256 - 1)^2 / 1` does not fit. -/
example : (MulDiv512Smoke.storeFloor wordMax wordMax 1).run Verity.defaultState =
    ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

/-- Ceil overflow: `(2^256 - 2)^2 / (2^256 - 3)` floors to `2^256 - 1` with a nonzero
remainder, so the ceil is `2^256` and reverts while the floor fits. -/
example : (MulDiv512Smoke.storeCeil (wordMax - 1) (wordMax - 1) (wordMax - 2)).run
    Verity.defaultState = ContractResult.revert (.raw []) Verity.defaultState := by
  rfl

example : ((MulDiv512Smoke.storeFloor (wordMax - 1) (wordMax - 1) (wordMax - 2)).run
    Verity.defaultState).getValue? = some wordMax := by
  rfl

example : ((MulDiv512Smoke.storeFloor 3 5 2).run Verity.defaultState).getValue? = some 7 := by
  rfl

example : ((MulDiv512Smoke.storeCeil 3 5 2).run Verity.defaultState).getValue? = some 8 := by
  rfl

end Contracts.Smoke
