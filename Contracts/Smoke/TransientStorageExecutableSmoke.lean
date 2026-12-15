import Contracts.Common
import Compiler.CompilationModel.Compile

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.Stdlib.Math
open Contracts hiding contractAddress

/-! Regression coverage for #3156: `getStorage`/`setStorage` and
`getStorageAddr`/`setStorageAddr` on `transient` fields (unpacked `Uint256`,
`Int256`, lone `Address`, and packed transient fields) use EIP-1153 transient
storage in the executable model, matching compiled `tload`/`tstore` and
staying isolated from persistent fields at the same slot. -/

verity_contract TransientStorageExecutableSmoke where
  storage
    persisted : Uint256 := slot 100
    transient flag : Uint256 := slot 100
    transient delta : Int256 := slot 101
    persistedOwner : Address := slot 102
    transient actor : Address := slot 102
    transient packedBool : Bool := slot 103
    transient packedAddr : Address := slot 103
    transient packedSmall : Uint8 := slot 103
    persistedAtPackedSlot : Uint256 := slot 103

  function setFlag (v : Uint256) modifies(flag) : Unit := do
    setStorage flag v

  function getFlag () : Uint256 := do
    let v ← getStorage flag
    return v

  function setPersisted (v : Uint256) modifies(persisted) : Unit := do
    setStorage persisted v

  function getPersisted () : Uint256 := do
    let v ← getStorage persisted
    return v

  function setFlagThenTload (v : Uint256)
    local_obligations [tload_check := assumed "reads transient slot 100 to check tstore agreement"]
    : Uint256 := do
    setStorage flag v
    let out := tload 100
    return out

  function tstoreThenGetFlag (v : Uint256)
    local_obligations [tstore_check := assumed "writes transient slot 100 to check tload agreement"]
    : Uint256 := do
    tstore 100 v
    let out ← getStorage flag
    return out

  function setDelta (v : Int256) : Unit := do
    setStorage delta v

  function getDelta () : Int256 := do
    let v ← getStorage delta
    return v

  function addToDelta (step : Int256) : Int256 := do
    let cur ← getStorage delta
    let next ← addPanic cur step
    setStorage delta next
    return next

  function tstoreThenGetDelta (raw : Uint256)
    local_obligations [tstore_int := assumed "writes transient slot 101 to check signed tload"]
    : Int256 := do
    tstore 101 raw
    let out ← getStorage delta
    return out

  function setActor (a : Address) : Unit := do
    setStorageAddr actor a

  function getActor () : Address := do
    let a ← getStorageAddr actor
    return a

  function setActorThenTload (a : Address)
    local_obligations [tload_addr := assumed "reads transient slot 102 to check address tstore"]
    : Uint256 := do
    setStorageAddr actor a
    let out := tload 102
    return out

  function tstoreThenGetActor (raw : Uint256)
    local_obligations [tstore_addr := assumed "writes transient slot 102 to check address tload"]
    : Address := do
    tstore 102 raw
    let a ← getStorageAddr actor
    return a

  function setPersistedOwner (a : Address) : Unit := do
    setStorageAddr persistedOwner a

  function getPersistedOwner () : Address := do
    let a ← getStorageAddr persistedOwner
    return a

  function setPackedTransient (b : Bool, a : Address, u : Uint8) : Unit := do
    setStorage packedBool b
    setStorageAddr packedAddr a
    setStorage packedSmall u

  function getPackedBool () : Bool := do
    let b ← getStorage packedBool
    return b

  function getPackedAddr () : Address := do
    let a ← getStorageAddr packedAddr
    return a

  function getPackedSmall () : Uint8 := do
    let u ← getStorage packedSmall
    return u

  function setPersistedAtPackedSlot (v : Uint256) : Unit := do
    setStorage persistedAtPackedSlot v

  function getPersistedAtPackedSlot () : Uint256 := do
    let v ← getStorage persistedAtPackedSlot
    return v

private def clearTransientForNextTx (s : ContractState) : ContractState :=
  s.withStorageWords fun k =>
    match k with
    | .transient _ | .transientMapChain _ _ => 0
    | _ => s.storageWords k

-- 1. Unpacked transient Uint256 write goes to transientStorage, not persistent storage.
example :
    let st := ((TransientStorageExecutableSmoke.setFlag 1).run defaultState).getState
    st.transientStorage 100 = 1 ∧ st.storage 100 = 0 := by
  decide

-- 2. Unpacked transient Uint256 read observes transientStorage, not persistent storage.
example :
    let seeded := (defaultState.writeSlot 100 99).writeTransient 100 42
    ((TransientStorageExecutableSmoke.getFlag).run seeded).fst = 42 := by
  decide

-- 3. Agreement with tload / tstore in both directions (reporter's exact case + converse).
example :
    ((TransientStorageExecutableSmoke.setFlagThenTload 1).run defaultState).fst = 1 := by
  decide

example :
    ((TransientStorageExecutableSmoke.tstoreThenGetFlag 42).run defaultState).fst = 42 := by
  decide

-- 4. Persistent and transient Uint256 at the same slot (100) stay isolated.
example :
    let after := ((do
      TransientStorageExecutableSmoke.setPersisted 77
      TransientStorageExecutableSmoke.setFlag 1
      let p ← TransientStorageExecutableSmoke.getPersisted
      let t ← TransientStorageExecutableSmoke.getFlag
      pure (p, t) : Contract (Uint256 × Uint256)).run defaultState)
    after.fst = (77, 1) ∧ after.snd.storage 100 = 77 ∧ after.snd.transientStorage 100 = 1 := by
  decide

-- 5. Transaction boundary: clearing transient storage resets `flag` while `persisted` survives.
example :
    let tx1 := ((do
      TransientStorageExecutableSmoke.setPersisted 77
      TransientStorageExecutableSmoke.setFlag 1 : Contract Unit).run defaultState).getState
    let tx2Start := clearTransientForNextTx tx1
    let tx2 := ((do
      let p ← TransientStorageExecutableSmoke.getPersisted
      let t ← TransientStorageExecutableSmoke.getFlag
      pure (p, t) : Contract (Uint256 × Uint256)).run tx2Start)
    tx2.fst = (77, 0) := by
  decide

-- 6. Unpacked transient Int256: write, signed read, checked signed arithmetic, and tstore agreement.
example :
    let st := ((TransientStorageExecutableSmoke.setDelta (-5 : Int256)).run defaultState).getState
    st.storage 101 = 0 ∧ st.transientStorage 101 = ((-5 : Int256) : Uint256) := by
  decide

example :
    ((do
      TransientStorageExecutableSmoke.setDelta (-5 : Int256)
      TransientStorageExecutableSmoke.addToDelta (2 : Int256) : Contract Int256).run defaultState).fst =
      (-3 : Int256) := by
  decide

example :
    ((TransientStorageExecutableSmoke.tstoreThenGetDelta
      ((-9 : Int256) : Uint256)).run defaultState).fst = (-9 : Int256) := by
  decide

-- 7. Lone unpacked transient Address: write, read, tload/tstore agreement, and same-slot isolation.
example :
    let a := Verity.wordToAddress 0x1234
    let st := ((TransientStorageExecutableSmoke.setActor a).run defaultState).getState
    st.transientStorage 102 = Verity.addressToWord a ∧
      st.storageAddr 102 = Verity.wordToAddress 0 ∧
      st.storage 102 = 0 := by
  decide

example :
    let a := Verity.wordToAddress 0x1234
    ((TransientStorageExecutableSmoke.setActorThenTload a).run defaultState).fst = 0x1234 := by
  decide

example :
    ((TransientStorageExecutableSmoke.tstoreThenGetActor 0x1234).run defaultState).fst =
      Verity.wordToAddress 0x1234 := by
  decide

example :
    let pAddr := Verity.wordToAddress 0xaaaa
    let tAddr := Verity.wordToAddress 0xbbbb
    let after := ((do
      TransientStorageExecutableSmoke.setPersistedOwner pAddr
      TransientStorageExecutableSmoke.setActor tAddr
      let p ← TransientStorageExecutableSmoke.getPersistedOwner
      let t ← TransientStorageExecutableSmoke.getActor
      pure (p, t) : Contract (Address × Address)).run defaultState)
    after.fst = (pAddr, tAddr) ∧
      after.snd.storageAddr 102 = pAddr ∧
      after.snd.transientStorage 102 = Verity.addressToWord tAddr := by
  decide

-- 8. Packed transient fields alongside persistent field at the same slot (103).
example :
    let a := Verity.wordToAddress 0xabcd
    let after := ((do
      TransientStorageExecutableSmoke.setPersistedAtPackedSlot 0xdeadbeef
      TransientStorageExecutableSmoke.setPackedTransient true a 0x5a
      let p ← TransientStorageExecutableSmoke.getPersistedAtPackedSlot
      let b ← TransientStorageExecutableSmoke.getPackedBool
      let addr ← TransientStorageExecutableSmoke.getPackedAddr
      let u ← TransientStorageExecutableSmoke.getPackedSmall
      pure (p, b, addr, u) : Contract (Uint256 × Bool × Address × Uint256)).run defaultState)
    after.fst = (0xdeadbeef, true, a, 0x5a) ∧
      after.snd.storage 103 = 0xdeadbeef ∧
      after.snd.transientStorage 103 = (1 + 0xabcd * 2 ^ 8 + 0x5a * 2 ^ 168 : Nat) := by
  decide

-- 9. Ordinary persistent fields still write persistent storage and leave transient untouched.
example :
    let st := ((TransientStorageExecutableSmoke.setPersisted 55).run defaultState).getState
    st.storage 100 = 55 ∧ st.transientStorage 100 = 0 := by
  decide

-- 10. Auto-generated `modifies(...)` frames hold across same-slot persistent/transient fields.
example (s : ContractState) (v : Uint256) :
    TransientStorageExecutableSmoke.setFlag_frame s
      ((TransientStorageExecutableSmoke.setFlag v).run s).snd :=
  TransientStorageExecutableSmoke.setFlag_frame_holds v s

example (s : ContractState) (v : Uint256) :
    TransientStorageExecutableSmoke.setPersisted_frame s
      ((TransientStorageExecutableSmoke.setPersisted v).run s).snd :=
  TransientStorageExecutableSmoke.setPersisted_frame_holds v s

-- A persistent write preserves transient storage at the same numeric slot.
example (s : ContractState) (v : Uint256) :
    Verity.Specs.sameTransientSlot 100 s
      ((TransientStorageExecutableSmoke.setPersisted v).run s).snd := by
  verity_frame_auto [TransientStorageExecutableSmoke.setPersisted, TransientStorageExecutableSmoke.persisted]

-- A transient write preserves the other transient fields.
example (s : ContractState) (v : Uint256) :
    Verity.Specs.sameTransientSlot 101 s
      ((TransientStorageExecutableSmoke.setFlag v).run s).snd := by
  verity_auto [TransientStorageExecutableSmoke.setFlag, TransientStorageExecutableSmoke.flag]

end Contracts.Smoke
