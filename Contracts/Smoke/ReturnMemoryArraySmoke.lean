import Contracts.Common

/-!
# Returning a memory array

`returnArray arr` of a memory-array local (`allocArray` + `setMemoryArrayElement`) returns
`abi.encode` of the words written, like Solidity's `return arr` of a `T[] memory`: the
payload is copied from memory, not from calldata. The executable agrees: a write rebinds the
local to the updated array, and an out-of-range index reverts in both.
- `pair`: a `uint256[]` `[7, 8]` built by two writes.
- `owners`: an `address[]` built in a `forEach` of a parameterless `view` function from
  storage (a Safe-style `getOwners`).
- `writePastEnd`: an out-of-range write reverts.

`test/ReturnMemoryArraySmoke.t.sol` checks the compiled returns against `abi.encode`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract ReturnMemoryArraySmoke where
  storage
    ownerCount : Uint256 := slot 0
    firstOwner : Uint256 := slot 1

  function configure (count : Uint256, first : Uint256) : Unit := do
    setStorage ownerCount count
    setStorage firstOwner first

  function pair ()
      local_obligations [free_pointer := assumed "allocArray reads the free-memory pointer"]
      : Array Uint256 := do
    let arr ← allocArray 2
    setMemoryArrayElement arr 0 7
    setMemoryArrayElement arr 1 8
    returnArray arr

  function view owners ()
      local_obligations [free_pointer := assumed "allocArray reads the free-memory pointer"]
      : Array Address := do
    let count ← getStorage ownerCount
    let first ← getStorage firstOwner
    let arr : Array Address ← allocArray count
    forEach "i" count (do
      setMemoryArrayElement arr i (wordToAddress (add first i)))
    returnArray arr

  function writePastEnd ()
      local_obligations [free_pointer := assumed "allocArray reads the free-memory pointer"]
      : Array Uint256 := do
    let arr ← allocArray 2
    setMemoryArrayElement arr 2 7
    returnArray arr

example : (ReturnMemoryArraySmoke.pair.run Verity.defaultState).getValue? =
    some #[7, 8] := by
  decide +kernel

example :
    ((ReturnMemoryArraySmoke.configure 2 16 >>= fun _ => ReturnMemoryArraySmoke.owners).run
      Verity.defaultState).getValue? =
      some #[wordToAddress 16, wordToAddress 17] := by
  decide +kernel

example : (ReturnMemoryArraySmoke.writePastEnd.run Verity.defaultState).getValue? = none := by
  decide +kernel

end Contracts.Smoke
