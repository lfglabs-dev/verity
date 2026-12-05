import Contracts.Common

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

/-! A byte field that no longer fits its slot spills into the next one, as solc
does (#3104); a spill into a slot another field declares is a layout collision.
`test/PackedStorageParitySmoke.t.sol` compares it with `ScalarByteSpillReference`. -/

verity_contract ScalarByteSpillSmoke where
  storage
    x : Uint128 := slot 0
    y : Uint120 := slot 0
    first : Bool := slot 0
    second : Bool := slot 0
    word : Uint256 := slot 2

  function setFirst (value : Bool) : Unit := do
    setStorage first value

  function setSecond (value : Bool) : Unit := do
    setStorage second value

  function getSecond () : Bool := do
    let value ← getStorage second
    return value

-- solc: x, y, first fill slot 0 (16 + 15 + 1 bytes); second spills to slot 1.
example : ScalarByteSpillSmoke.spec.fields.map (fun field =>
    (field.name, field.slot, field.packedBits)) == [
      ("x", some 0, some { offset := 0, width := 128 }),
      ("y", some 0, some { offset := 128, width := 120 }),
      ("first", some 0, some { offset := 248, width := 8 }),
      ("second", some 1, some { offset := 0, width := 8 }),
      ("word", some 2, none)] := by decide

/-- error: storage layout collision at slot 1 between 'second' and 'word' -/
#guard_msgs in
verity_contract ScalarByteSpillCollisionRejected where
  storage
    x : Uint128 := slot 0
    y : Uint120 := slot 0
    first : Bool := slot 0
    second : Bool := slot 0
    word : Uint256 := slot 1

/-- error: storage layout collision at slot 0 between 'flag' and 'word' -/
#guard_msgs in
verity_contract ScalarByteFullWordCollisionRejected where
  storage
    flag : Bool := slot 0
    word : Uint256 := slot 0

end Contracts.Smoke
