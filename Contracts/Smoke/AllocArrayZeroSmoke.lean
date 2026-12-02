import Contracts.Common

/-!
# `allocArray` zeroes its elements

`allocArray len` is `len` zero words in the EDSL, like Solidity's `new uint256[](len)`. The
compiled allocation takes memory from the free-memory pointer, which may hold words written
earlier in the same call, so it must clear the elements itself.
- `freshAfterDirtyMemory`: writes non-zero words just past the free pointer, where the next
  array's elements go, then allocates a 2-element array and returns it unwritten: `[0, 0]`.

`test/AllocArrayZeroSmoke.t.sol` checks the compiled return against `abi.encode`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract AllocArrayZeroSmoke where
  storage

  function freshAfterDirtyMemory ()
      local_obligations [dirty_memory := assumed "writes words past the free-memory pointer"]
      : Array Uint256 := do
    let freePtr := mload 64
    mstore (add freePtr 32) 7
    mstore (add freePtr 64) 8
    let arr ← allocArray 2
    returnArray arr

example : (AllocArrayZeroSmoke.freshAfterDirtyMemory.run Verity.defaultState).getValue? =
    some #[0, 0] := by
  decide +kernel

end Contracts.Smoke
