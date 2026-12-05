import Contracts.Common

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

/-! Scalar `Bool` and `Uint8` fields pack one byte each in declaration order,
beside `Uint16` and `Address` neighbours, as solc lays them out (#3104).
`test/PackedStorageParitySmoke.t.sol` compares slot words and return data with
the Solidity reference `ScalarBytePackingReference`. -/

verity_contract ScalarBytePackingSmoke where
  storage
    a : Bool := slot 0
    b : Bool := slot 0
    c : Uint8 := slot 0
    d : Uint8 := slot 0
    e : Uint16 := slot 0
    owner : Address := slot 0
    tail : Uint256 := slot 1

  function setA (value : Bool) : Unit := do
    setStorage a value

  function getA () : Bool := do
    let value ← getStorage a
    return value

  function setB (value : Bool) : Unit := do
    setStorage b value

  function getB () : Bool := do
    let value ← getStorage b
    return value

  function setC (value : Uint256) : Unit := do
    setStorage c value

  function getC () : Uint8 := do
    let value ← getStorage c
    return value

  function setD (value : Uint8) : Unit := do
    setStorage d value

  function getD () : Uint8 := do
    let value ← getStorage d
    return value

  function setE (value : Uint16) : Unit := do
    setStorage e value

  function getE () : Uint16 := do
    let value ← getStorage e
    return value

  function setOwner (value : Address) : Unit := do
    setStorageAddr owner value

  function getOwner () : Address := do
    let value ← getStorageAddr owner
    return value

  function setTail (value : Uint256) modifies(tail) : Unit := do
    setStorage tail value

  function getTail () : Uint256 := do
    let value ← getStorage tail
    return value

-- solc: a, b, c, d at bytes 0..3, e at bytes 4..5, owner at bytes 6..25, tail at slot 1.
example : ScalarBytePackingSmoke.spec.fields.map (fun field =>
    (field.name, field.slot, field.packedBits)) == [
      ("a", some 0, some { offset := 0, width := 8 }),
      ("b", some 0, some { offset := 8, width := 8 }),
      ("c", some 0, some { offset := 16, width := 8 }),
      ("d", some 0, some { offset := 24, width := 8 }),
      ("e", some 0, some { offset := 32, width := 16 }),
      ("owner", some 0, some { offset := 48, width := 160 }),
      ("tail", some 1, none)] := by decide

example :
    let s := ((do
      ScalarBytePackingSmoke.setA true
      ScalarBytePackingSmoke.setB true
      ScalarBytePackingSmoke.setC 0x1ab
      ScalarBytePackingSmoke.setD 0x7f
      ScalarBytePackingSmoke.setOwner (Verity.wordToAddress 0xabcd)
      ScalarBytePackingSmoke.setA false) : Contract Unit).run defaultState
    s.snd.storage 0 = (2 ^ 8 + 0xab * 2 ^ 16 + 0x7f * 2 ^ 24 + 0xabcd * 2 ^ 48 : Nat) ∧
      s.snd.storage 1 = 0 := by
  decide

example :
    ((do
      ScalarBytePackingSmoke.setA true
      ScalarBytePackingSmoke.setB true
      ScalarBytePackingSmoke.setC 0x1ab
      ScalarBytePackingSmoke.setOwner (Verity.wordToAddress 0xabcd)
      ScalarBytePackingSmoke.setA false
      let a ← ScalarBytePackingSmoke.getA
      let b ← ScalarBytePackingSmoke.getB
      let c ← ScalarBytePackingSmoke.getC
      let owner ← ScalarBytePackingSmoke.getOwner
      pure (a, b, c, owner) : Contract (Bool × Bool × Uint256 × Address)).run defaultState).fst =
      (false, true, 0xab, Verity.wordToAddress 0xabcd) := by
  rfl

-- The `modifies(tail)` frame keeps the whole packed slot-0 word, including the
-- packed `owner`, which lives in the `storage` word rather than `storageAddr`.
example (s : ContractState) (value : Uint256) :
    ScalarBytePackingSmoke.setTail_frame s ((ScalarBytePackingSmoke.setTail value).run s).snd :=
  ScalarBytePackingSmoke.setTail_frame_holds value s

-- The last conjunct is `owner`'s: it constrains the shared `storage` word.
example (s s' : ContractState) (h : ScalarBytePackingSmoke.setTail_frame s s') :
    s'.storage 0 = s.storage 0 :=
  h.2

end Contracts.Smoke
