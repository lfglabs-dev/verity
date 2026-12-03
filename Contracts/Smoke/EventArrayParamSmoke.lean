import Contracts.Common

/-!
# Calldata array event parameters

An event argument that is a calldata `Array` parameter logs the array's ABI encoding, read
from `{name}_data_offset`: the head word `{name}_offset` points at the length word, and is
bound only in the dispatcher, not in the outlined `internal_*` copy of the body.
- `first owners t` / `second t owners`: `Owners(address[],uint256)`, the array argument first
  in the event and first or second in the function.
- `values t xs`: `Values(uint256,uint256[])`, the array second in the event.
- `indexedOwners owners`: `IndexedOwners(address[] indexed)`, topic 1 is the keccak of the
  in-place encoding of the elements.

`test/EventArrayParamSmoke.t.sol` compares each log with Solidity's.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract EventArrayParamSmoke where
  storage

  event_defs
    event Owners(owners : Array Address, t : Uint256)
    event Values(t : Uint256, xs : Array Uint256)
    event IndexedOwners(@indexed owners : Array Address)

  function first (owners : Array Address, t : Uint256) : Unit := do
    emit "Owners" [owners, t]

  function second (t : Uint256, owners : Array Address) : Unit := do
    emit "Owners" [owners, t]

  function values (t : Uint256, xs : Array Uint256) : Unit := do
    emit "Values" [t, xs]

  function indexedOwners (owners : Array Address) : Unit := do
    emit "IndexedOwners" [owners]

end Contracts.Smoke
