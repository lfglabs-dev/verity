import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Verity.Core.Model.ByteCallStorageFrames

namespace SolidityImportSmoke.TransientReentrantGuardChecks
open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport.Transactions

/-! Permanent smoke checks for:
1. The unmodified minimal snippet from issue #2800 (`TransientGuardExample`) on both legacy
   and via-IR pipelines.
2. `TransientReentrantGuard`: a `bool` transient reentrancy lock packed with an `address`
   transient field in transient slot 0 (disjoint from persistent slot 0 `count`), written in a
   modifier, read across an internal helper, and cleared after `_;` around an external `CALL`. -/

solidity_profile irProfile where
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 10
  bytecodeHash := "none"

solidity_profile legacyProfile where
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 10
  bytecodeHash := "none"

solidity_import exampleIr from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"
  using irProfile
  contract TransientGuardExample
  function bump()

solidity_import exampleLegacy from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"
  using legacyProfile
  contract TransientGuardExample
  function bump()

solidity_import guardIr from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"
  using irProfile
  contract TransientReentrantGuard
  function guardedPing(address)
  function guardedTryPing(address)
  function guardedPingAndRevert(address)
  function observeDuringCallback()
  function read()

solidity_import guardLegacy from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"
  using legacyProfile
  contract TransientReentrantGuard
  function guardedPing(address)
  function guardedTryPing(address)
  function guardedPingAndRevert(address)
  function observeDuringCallback()
  function read()

private def oracle := SolidityImport.Differential.oracle

private def selectorBytes (sig : String) : List UInt8 :=
  let s := (KeccakEngine.keccak256_selector sig).toNat
  (List.range 4).map fun k => UInt8.ofNat ((s / 2 ^ (8 * (3 - k))) % 256)

private def errorReentrant : List UInt8 := selectorBytes "Reentrant()"
private def errorAlreadyActive : List UInt8 := selectorBytes "AlreadyActive()"
private def errorGuardedRollback : List UInt8 :=
  [0x08, 0xc3, 0x79, 0xa0] ++ (List.replicate 31 0 ++ [0x20]) ++ (List.replicate 31 0 ++ [16]) ++
    "guarded rollback".toUTF8.toList ++ List.replicate 16 0

-- Issue #2800 minimal snippet: both pipelines import `count` (persistent slot 0) and `_locked`
-- (transient slot 0, 8 bits at offset 0) and agree on unlocked/locked execution.
private def hasField (m : CompilationModel) (name : String) (isTransient : Bool)
    (slot : Nat) (packed : Option PackedBits) : Bool :=
  m.fields.any fun f =>
    f.name == name && f.isTransient == isTransient && f.slot == some slot && f.packedBits == packed

#guard [exampleIr.model, exampleLegacy.model].all fun m =>
  hasField m "count" false 0 none &&
  hasField m "_locked" true 0 (some { offset := 0, width := 8 })

#guard [exampleIr.model, exampleLegacy.model].all fun m => Id.run do
  let some fn := m.functions.find? (·.name == "bump") | return false
  let w0 := Verity.defaultState.writePhysicalSlot 0 (.ofNat 7)
  let r0 := denoteFunction oracle m fn { sender := 0, functionSelector := 0, args := [] } w0
  let w1 := w0.writeTransient 0 (.ofNat 1)
  let r1 := denoteFunction oracle m fn { sender := 0, functionSelector := 0, args := [] } w1
  return r0.success && r0.finalStorage 0 == 8 && !r1.success && r1.revertData == some [] &&
    r1.finalStorage 0 == 7

-- TransientReentrantGuard: `count` (persistent slot 0) does not alias `_activeCaller`
-- (transient slot 0, bits [0..160)) or `_locked` (transient slot 0, bits [160..168)).
#guard [guardIr.model, guardLegacy.model].all fun m =>
  hasField m "count" false 0 none &&
  hasField m "_activeCaller" true 0 (some { offset := 0, width := 160 }) &&
  hasField m "_locked" true 0 (some { offset := 160, width := 8 })

-- Execution checks on both pipelines:
-- 1. `guardedPing` to an inert contract callee: sets `_activeCaller = sender`, reads it across
--    `_currentCaller()`, updates `lastActor`/`count`, and clears transient slot 0 after `_;`.
-- 2. Seeded `_locked` (bit 160) rejects with `Reentrant()`; seeded `_activeCaller` rejects
--    with `AlreadyActive()`.
-- 3. `guardedPingAndRevert` reverts with `"guarded rollback"` and leaves transient slot 0
--    and persistent `count` rolled back.
-- 4. `observeDuringCallback` reads seeded `_locked` and `_activeCaller` across `_currentCaller()`.
private def inertCalls : ByteCallEnvironment :=
  { adversary := some inertCallee, gas := some 1000000 }

#guard [guardIr.model, guardLegacy.model].all fun m => Id.run do
  let some pingFn := m.functions.find? (·.name == "guardedPing") | return false
  let some revFn := m.functions.find? (·.name == "guardedPingAndRevert") | return false
  let some obsFn := m.functions.find? (·.name == "observeDuringCallback") | return false
  let fields := effectiveFields m
  let sender : Nat := 0x1234567890abcdef
  let callee : Nat := 0x77
  let baseWorld : Verity.ContractState :=
    { Verity.defaultState.writePhysicalSlot 0 (.ofNat 5) with
      sender := .ofNat sender,
      accountWorld := Verity.Core.AccountWorld.write Verity.Core.AccountWorld.empty
        (.ofNat callee) { code := [0] } }
  let some pingArgs := bindExternalParams 0 pingFn.bindingParams [callee] | return false
  let .ok okRes := executeBody oracle fields baseWorld pingArgs pingFn.body m.errors inertCalls
      | return false
  let lockedWorld := baseWorld.writeTransient 0 (.ofNat (2 ^ 160))
  let rLocked := denoteFunction oracle m pingFn
    { sender, functionSelector := 0, args := [callee] } lockedWorld
  let activeWorld := baseWorld.writeTransient 0 (.ofNat 0xdeadbeef)
  let rActive := denoteFunction oracle m pingFn
    { sender, functionSelector := 0, args := [callee] } activeWorld
  let .ok revRes := executeBody oracle fields baseWorld pingArgs revFn.body m.errors inertCalls
      | return false
  let seededBoth := baseWorld.writeTransient 0 (.ofNat (2 ^ 160 + sender))
  let rObs := denoteFunction oracle m obsFn
    { sender := 0x9999, functionSelector := 0, args := [] } seededBoth
  return okRes.success && okRes.data == wordBytes sender &&
    (okRes.world.readSlot 0).val == 6 &&
    (okRes.world.readSlot 1).val == sender &&
    (okRes.world.readTransient 0).val == 0 &&
    !rLocked.success && rLocked.revertData == some errorReentrant &&
    !rActive.success && rActive.revertData == some errorAlreadyActive &&
    !revRes.success && revRes.data == errorGuardedRollback &&
    (revRes.world.readSlot 0).val == 5 &&
    (revRes.world.readTransient 0).val == 0 &&
    rObs.success && rObs.returnWords == [1, sender] &&
    rObs.finalStorage 3 == sender

-- Both pipelines compile cleanly on Cancun and Osaka.
#guard (Compiler.CompilationModel.compile exampleIr.model [1] .cancun).isOk
#guard (Compiler.CompilationModel.compile exampleLegacy.model [1] .osaka).isOk
#guard (Compiler.CompilationModel.compile guardIr.model [1, 2, 3, 4, 5] .cancun).isOk
#guard (Compiler.CompilationModel.compile guardLegacy.model [1, 2, 3, 4, 5] .osaka).isOk

end SolidityImportSmoke.TransientReentrantGuardChecks
