import Contracts.Common

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

/-! `StorageStruct` members declared with `packed(offset, width)`, including a
nested `StorageStruct` and inherited members, read and write only their bit
slice in the executable `Contract` model, as the compiled Yul does (#3103).
`test/PackedStorageParitySmoke.t.sol` checks the compiled side against a
Solidity reference with the same layout. Invalid `packed(offset, width)`
declarations are rejected at elaboration time. -/

verity_contract StorageStructPackedParitySmoke where
  storage
    st : StorageStruct [
      lo : Uint256 @word 0 packed(0,128),
      hi : Uint256 @word 0 packed(128,128),
      inner : StorageStruct [
        bit : Uint256 @word 0 packed(0,1),
        mid : Uint8 @word 0 packed(8,8),
        top : Uint256 @word 0 packed(248,8),
        owner : Address @word 1 packed(0,160),
        flag : Bool @word 1 packed(160,8),
        ready : Bool @word 1 packed(168,8)
      ] @word 1
    ] := slot 0

  function setLo (value : Uint256) : Unit := do
    setStorage st.lo value

  function getLo () : Uint256 := do
    let value ← getStorage st.lo
    return value

  function setHi (value : Uint256) : Unit := do
    setStorage st.hi value

  function getHi () : Uint256 := do
    let value ← getStorage st.hi
    return value

  function setBit (value : Uint256) : Unit := do
    setStorage st.inner.bit value

  function getBit () : Uint256 := do
    let value ← getStorage st.inner.bit
    return value

  function setMid (value : Uint256) : Unit := do
    setStorage st.inner.mid value

  function getMid () : Uint8 := do
    let value ← getStorage st.inner.mid
    return value

  function setTop (value : Uint256) : Unit := do
    setStorage st.inner.top value

  function getTop () : Uint256 := do
    let value ← getStorage st.inner.top
    return value

  function setOwner (value : Address) : Unit := do
    setStorageAddr st.inner.owner value

  function getOwner () : Address := do
    let value ← getStorageAddr st.inner.owner
    return value

  function setFlag (value : Bool) : Unit := do
    setStorage st.inner.flag value

  function getFlag () : Bool := do
    let value ← getStorage st.inner.flag
    return value

  function setReady (value : Bool) : Unit := do
    setStorage st.inner.ready value

  function getReady () : Bool := do
    let value ← getStorage st.inner.ready
    return value

  -- The #3103 reproduction: write both halves, read the low one back.
  function writeBothReadLo (x : Uint256, y : Uint256) : Uint256 := do
    setStorage st.lo x
    setStorage st.hi y
    let value ← getStorage st.lo
    return value

example : StorageStructPackedParitySmoke.spec.fields.map (fun field =>
    (field.name, field.slot, field.packedBits)) == [
      ("st_lo", some 0, some { offset := 0, width := 128 }),
      ("st_hi", some 0, some { offset := 128, width := 128 }),
      ("st_inner_bit", some 1, some { offset := 0, width := 1 }),
      ("st_inner_mid", some 1, some { offset := 8, width := 8 }),
      ("st_inner_top", some 1, some { offset := 248, width := 8 }),
      ("st_inner_owner", some 2, some { offset := 0, width := 160 }),
      ("st_inner_flag", some 2, some { offset := 160, width := 8 }),
      ("st_inner_ready", some 2, some { offset := 168, width := 8 })] := by decide

-- Writing `st.lo` then `st.hi` keeps `st.lo` (the executable model used to
-- return 9 here while the compiled code returned 7).
example :
    ((StorageStructPackedParitySmoke.writeBothReadLo 7 9).run defaultState).fst = 7 := by
  rfl

-- Overwriting `st.lo` keeps `st.hi`, and the slot word holds both halves.
example :
    let s := ((do
      StorageStructPackedParitySmoke.setHi 9
      StorageStructPackedParitySmoke.setLo 7
      StorageStructPackedParitySmoke.setLo 5) : Contract Unit).run defaultState
    s.snd.storage 0 = (5 + 9 * 2 ^ 128 : Nat) := by
  rfl

-- Dirty bits above the width are dropped, as the compiled `and(value, mask)` does.
example :
    let s := ((do
      StorageStructPackedParitySmoke.setHi 9
      StorageStructPackedParitySmoke.setLo 340282366920938463463374607431768211461
      StorageStructPackedParitySmoke.getHi) : Contract Uint256).run defaultState
    s.fst = 9 ∧ s.snd.storage 0 = (5 + 9 * 2 ^ 128 : Nat) := by
  decide

-- Nested members at offsets 0 (width 1), 8 (width 8) and 248 (width 8).
example :
    let s := ((do
      StorageStructPackedParitySmoke.setTop 0x1ff
      StorageStructPackedParitySmoke.setBit 3
      StorageStructPackedParitySmoke.setMid 0x1234) : Contract Unit).run defaultState
    s.snd.storage 1 = (1 + 0x34 * 2 ^ 8 + 0xff * 2 ^ 248 : Nat) ∧ s.snd.storage 0 = 0 := by
  decide

example :
    ((do
      StorageStructPackedParitySmoke.setTop 0x1ff
      StorageStructPackedParitySmoke.setBit 3
      StorageStructPackedParitySmoke.setMid 0x1234
      let top ← StorageStructPackedParitySmoke.getTop
      let bit ← StorageStructPackedParitySmoke.getBit
      let mid ← StorageStructPackedParitySmoke.getMid
      pure (top, bit, mid) : Contract (Uint256 × Uint256 × Uint256)).run defaultState).fst =
      (0xff, 1, 0x34) := by
  rfl

-- Address (offset 0, width 160) and two Bool bytes share one word.
example :
    let s := ((do
      StorageStructPackedParitySmoke.setReady true
      StorageStructPackedParitySmoke.setOwner (Verity.wordToAddress 0xabcd)
      StorageStructPackedParitySmoke.setFlag true
      StorageStructPackedParitySmoke.setFlag false) : Contract Unit).run defaultState
    s.snd.storage 2 = (0xabcd + 2 ^ 168 : Nat) := by
  decide

example :
    ((do
      StorageStructPackedParitySmoke.setReady true
      StorageStructPackedParitySmoke.setOwner (Verity.wordToAddress 0xabcd)
      StorageStructPackedParitySmoke.setFlag true
      StorageStructPackedParitySmoke.setFlag false
      let owner ← StorageStructPackedParitySmoke.getOwner
      let flag ← StorageStructPackedParitySmoke.getFlag
      let ready ← StorageStructPackedParitySmoke.getReady
      pure (owner, flag, ready) : Contract (Address × Bool × Bool)).run defaultState).fst =
      (Verity.wordToAddress 0xabcd, false, true) := by
  rfl

/--
error: StorageStruct member 'st.zero' has packed width 0; packed widths must be positive
-/
#guard_msgs in
verity_contract StorageStructZeroWidthRejected where
  storage
    st : StorageStruct [
      zero : Uint256 @word 0 packed(0,0)
    ] := slot 0

/--
error: StorageStruct member 'st.wide' has packed(200,64) past the 256-bit word; require offset + width <= 256
-/
#guard_msgs in
verity_contract StorageStructPastWordRejected where
  storage
    st : StorageStruct [
      wide : Uint256 @word 0 packed(200,64)
    ] := slot 0

/--
error: StorageStruct member 'st.small' has packed width 32, wider than its 16-bit type
-/
#guard_msgs in
verity_contract StorageStructWiderThanTypeRejected where
  storage
    st : StorageStruct [
      small : Uint16 @word 0 packed(0,32)
    ] := slot 0

/--
error: StorageStruct member 'st.signed' cannot be packed: only Uint256, Uint8/Uint16/UintN, Address, Bool, and enum members support packed(offset, width)
-/
#guard_msgs in
verity_contract StorageStructSignedPackedRejected where
  storage
    st : StorageStruct [
      signed : Int256 @word 0 packed(0,128)
    ] := slot 0

/-! Inherited `StorageStruct` packed members keep their bit slices in the child. -/

verity_contract InheritedStorageStructPackedBase where
  storage
    st : StorageStruct [
      lo : Uint256 @word 0 packed(0,128),
      hi : Uint256 @word 0 packed(128,128)
    ] := slot 0

  function setLo (value : Uint256) : Unit := do
    setStorage st.lo value

verity_contract InheritedStorageStructPackedChild is InheritedStorageStructPackedBase where
  storage
    extra : Uint256 := slot 1

  function setHiReadLo (value : Uint256) : Uint256 := do
    setStorage st.hi value
    let lo ← getStorage st.lo
    return lo

example :
    ((do
      InheritedStorageStructPackedChild.setLo 7
      InheritedStorageStructPackedChild.setHiReadLo 9 : Contract Uint256).run defaultState).fst =
      7 := by
  rfl

end Contracts.Smoke
