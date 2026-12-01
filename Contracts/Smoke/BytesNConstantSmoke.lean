import Contracts.Common

/-!
# Fixed-bytes (`bytes1`..`bytes31`) constants

A `Bytes4` constant `selector : Bytes4 := 0x12345678` denotes the word Solidity's
`bytes4 constant SELECTOR = 0x12345678` does: the value left-aligned in 32 bytes, like a
`Bytes4` parameter or a literal `return`. Its literal body is the right-aligned payload, so
the compiled code normalizes it at lowering. `test/BytesNConstantSmoke.t.sol` checks the
compiled ABI return and comparison against Solidity's (an ERC-165 `supportsInterface`-style
check compares a `bytes4` argument with such constants).
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract BytesNConstantSmoke where
  storage
    unused : Uint256 := slot 0

  constants
    selector : Bytes4 := 0x12345678

  function selectorConstant () : Bytes4 := do
    return selector

  function isSelector (key : Bytes4) : Bool := do
    return key == selector

private def selectorWord : Bytes4 := 0x12345678
private def otherWord : Bytes4 := 0x12345679

example : (BytesNConstantSmoke.selectorConstant.run Verity.defaultState).getValue? =
    some selectorWord := by
  decide +kernel

example :
    ((BytesNConstantSmoke.isSelector selectorWord).run Verity.defaultState).getValue? =
        some true ∧
      ((BytesNConstantSmoke.isSelector otherWord).run Verity.defaultState).getValue? =
        some false := by
  decide +kernel

end Contracts.Smoke
