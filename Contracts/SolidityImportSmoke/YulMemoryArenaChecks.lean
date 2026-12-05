import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
Smoke, kernel coverage (`denoteCovered = true`), state-count invariance (`OneSlot` / `TwoSlots`),
Denote execution checks (dirty-arena reuse + `calldatacopy(..., calldatasize(), ...)` zero-fill,
non-null `0x80` pointer invariants, even/word alignment, 1-bit pointer tagging, byte-exact
unaligned word overlap, multi-node relocation lists with `Struct memory`, `calldatasize()`),
universal arena-pointer provenance theorems, and located `#guard_msgs` rejections (`Refs #3045`,
`Refs #2620`).
-/
namespace SolidityImportSmoke.YulMemoryArenaChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import arenaIr from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArena.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchArenaFixture
  function probePointerInvariants(uint256)
  function dirtyArenaReuseProbe(uint256, uint256)
  function evenAlignAndTagProbe(uint256, uint256, bool)
  function unalignedOverlapProbe(uint256, uint256, uint256)
  function executeArenaBatch(uint256, uint256, uint256, uint256)
  function calldataSizeAndZeroBlockProbe(uint256)
  function arenaLoopBreakProbe(uint256, uint256)
  function committedDigest()
  function committedCount()
  function storedRecords(uint256)

solidity_import arenaLegacy from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArena.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchArenaFixture
  function probePointerInvariants(uint256)
  function dirtyArenaReuseProbe(uint256, uint256)
  function evenAlignAndTagProbe(uint256, uint256, bool)
  function unalignedOverlapProbe(uint256, uint256, uint256)
  function executeArenaBatch(uint256, uint256, uint256, uint256)
  function calldataSizeAndZeroBlockProbe(uint256)
  function arenaLoopBreakProbe(uint256, uint256)
  function committedDigest()
  function committedCount()
  function storedRecords(uint256)

solidity_import oneSlotIr from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaOneSlot
  function runArena(uint256, uint256)
  function inspectCalldataSize(uint256)

solidity_import twoSlotsIr from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaTwoSlots
  function runArena(uint256, uint256)
  function inspectCalldataSize(uint256)

solidity_import oneSlotLegacy from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaOneSlot
  function runArena(uint256, uint256)
  function inspectCalldataSize(uint256)

solidity_import twoSlotsLegacy from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaTwoSlots
  function runArena(uint256, uint256)
  function inspectCalldataSize(uint256)

-- Kernel coverage theorems and `denoteCovered = true` across via-IR, legacy, and slot counts.
example := arenaIr.covered
example := arenaLegacy.covered
example := oneSlotIr.covered
example := twoSlotsIr.covered
example := oneSlotLegacy.covered
example := twoSlotsLegacy.covered

#guard arenaIr.report.functions.all (·.denoteCovered)
#guard arenaLegacy.report.functions.all (·.denoteCovered)
#guard oneSlotIr.report.functions.all (·.denoteCovered)
#guard twoSlotsIr.report.functions.all (·.denoteCovered)
#guard oneSlotLegacy.report.functions.all (·.denoteCovered)
#guard twoSlotsLegacy.report.functions.all (·.denoteCovered)

-- State-count invariance: 1-slot and 2-slot lowered function specs are kernel-definitionally equal.
theorem stateCountInvariance_ir :
    oneSlotIr.model.functions = twoSlotsIr.model.functions :=
  rfl

theorem stateCountInvariance_legacy :
    oneSlotLegacy.model.functions = twoSlotsLegacy.model.functions :=
  rfl

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111

private def noByteCalls : Denote.ByteCallEnvironment :=
  { gas := some 30000000, adversary := none }

private def runAt (model : CompilationModel) (name : String) (args : List Nat)
    (world : Verity.ContractState := Verity.defaultState) :
    Option (Bool × List UInt8 × Verity.ContractState) :=
  match model.functions.find? (·.name == name) with
  | none => none
  | some fn =>
      let tx : Denote.DenoteTransaction :=
        { sender := user, txOrigin := user, thisAddress := self, blockTimestamp := 100,
          functionSelector := 0x12345678, args }
      let initial := Transactions.beginTransaction (Denote.withTransactionContext world tx)
      match Denote.bindExternalParams 0 fn.bindingParams args with
      | none => some (false, [], world)
      | some bindings =>
          match Transactions.executeBody Differential.oracle (Denote.effectiveFields model)
              initial bindings fn.body model.errors noByteCalls with
          | .ok r => some (r.success, r.data, r.world)
          | .error _ => none

private def runWords (model : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × List UInt8) :=
  (runAt model name args).map fun (ok, d, _) => (ok, d)

-- 1. Non-null & `0x80` pointer invariants (`s0 >= 0x80`, `n0 != 0`, aligned, exact deltas -> `0x7`).
#guard runWords arenaIr.model "probePointerInvariants" [4] ==
  some (true, Denote.wordBytes 7)
#guard runWords arenaLegacy.model "probePointerInvariants" [4] ==
  some (true, Denote.wordBytes 7)
#guard (runWords arenaIr.model "probePointerInvariants" [0]).map Prod.fst == some false

-- 2. Dirty-arena reuse check:
--    - Raw `allocWords(12)` after `resetScratch(saved)` observes the non-zero dirty words;
--    - `allocNode()` (`calldatacopy(node, calldatasize(), 0x180)`) after `resetScratch(saved)`
--      zeroes every previously dirty word (`clearedObserved == 0`)!
private def expectedStale (a b : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.lor a 0xdeadbeef01) (Nat.lor b 0xcafebabe02))
    (Nat.lor (Nat.xor a b) 0x1234567803)

#guard runWords arenaIr.model "dirtyArenaReuseProbe" [0x1100, 0x2200] ==
  some (true, Denote.wordBytes (expectedStale 0x1100 0x2200) ++ Denote.wordBytes 0)
#guard runWords arenaLegacy.model "dirtyArenaReuseProbe" [0x1100, 0x2200] ==
  some (true, Denote.wordBytes (expectedStale 0x1100 0x2200) ++ Denote.wordBytes 0)

-- 3. Even alignment (`add(ptr, and(ptr, 1))`) + 1-bit pointer tagging + word alignment:
--    `unalignedPos` is odd (`bit 0 = 1` -> `1 << 8 = 0x100`), `evenPtr` is even (`0`),
--    `wordAlignedAfter` is 32-byte aligned (`0`), `extractedTag == tagBit`.
#guard runWords arenaIr.model "evenAlignAndTagProbe" [0, 0xabcdef, 1] ==
  some (true, Denote.wordBytes 0xabcdef ++ Denote.wordBytes 0x101)
#guard runWords arenaLegacy.model "evenAlignAndTagProbe" [0, 0xabcdef, 0] ==
  some (true, Denote.wordBytes 0xabcdef ++ Denote.wordBytes 0x100)

-- 4. Byte-exact unaligned big-endian word overlap (`shift = 1` byte: `(w0 << 8) | (w1 >> 248)`).
private def w0Sample : Nat := 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20
private def w1Sample : Nat := 0xaabbccddeeff00112233445566778899aabbccddeeff00112233445566778899
private def wOverlap1 : Nat := 0x02030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20aa

#guard runWords arenaIr.model "unalignedOverlapProbe" [w0Sample, w1Sample, 0] ==
  some (true, Denote.wordBytes wOverlap1)
#guard runWords arenaLegacy.model "unalignedOverlapProbe" [w0Sample, w1Sample, 0] ==
  some (true, Denote.wordBytes wOverlap1)

-- 5. Multi-node tree + linked relocation list + `ArenaFrame memory` + storage writes.
private def expectedBatch : Nat := Nat.xor (1000 + 25 + 40 * 3) (Nat.xor 25 0x55)

#guard match runAt arenaIr.model "executeArenaBatch" [10, 1000, 25, 40] with
  | some (true, d, w1) =>
      d == Denote.wordBytes expectedBatch &&
        (runAt arenaIr.model "storedRecords" [10] w1).map (fun r => (r.1, r.2.1)) ==
          some (true, Denote.wordBytes expectedBatch) &&
        (runAt arenaIr.model "committedCount" [] w1).map (fun r => (r.1, r.2.1)) ==
          some (true, Denote.wordBytes 1)
  | _ => false

-- 6. `calldatasize()` (`4 + 32 * 1 = 36`) + dynamic zero-fill over dirty memory (`acc = 0`).
#guard runWords arenaIr.model "calldataSizeAndZeroBlockProbe" [3] ==
  some (true, Denote.wordBytes (36 * 256))
#guard runWords arenaLegacy.model "calldataSizeAndZeroBlockProbe" [3] ==
  some (true, Denote.wordBytes (36 * 256))

-- 6b. Bounded Yul `for` loop with taken (`stopAt = 0`, `1`) and untaken (`stopAt = 9`) `break`
--     inside a scratch-arena block with `0x40` restored after the loop (`fpDelta = 0`).
#guard runWords arenaIr.model "arenaLoopBreakProbe" [0, 0x101] ==
  some (true, Denote.wordBytes 0 ++ Denote.wordBytes 0 ++ Denote.wordBytes 0)
#guard runWords arenaLegacy.model "arenaLoopBreakProbe" [0, 0x101] ==
  some (true, Denote.wordBytes 0 ++ Denote.wordBytes 0 ++ Denote.wordBytes 0)
#guard runWords arenaIr.model "arenaLoopBreakProbe" [1, 0x101] ==
  some (true, Denote.wordBytes 0x101 ++ Denote.wordBytes 0x100 ++ Denote.wordBytes 0)
#guard runWords arenaLegacy.model "arenaLoopBreakProbe" [1, 0x101] ==
  some (true, Denote.wordBytes 0x101 ++ Denote.wordBytes 0x100 ++ Denote.wordBytes 0)
#guard runWords arenaIr.model "arenaLoopBreakProbe" [9, 0x101] ==
  some (true, Denote.wordBytes 4 ++ Denote.wordBytes 0x400 ++ Denote.wordBytes 0x104)
#guard runWords arenaLegacy.model "arenaLoopBreakProbe" [9, 0x101] ==
  some (true, Denote.wordBytes 4 ++ Denote.wordBytes 0x400 ++ Denote.wordBytes 0x104)

-- 7. Located fail-closed `#guard_msgs` rejection controls (`YulMemoryArenaRejections.sol`).

/--
error: YulMemoryArenaRejections.sol:20:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the zero slot at 0x60 to zero before it ends
closure: YulMemoryArenaRejections.zeroSlotClobbered
assembly {
            mstore(0x60, x)
            out := x
        }
-/
#guard_msgs in
solidity_import rejZeroSlot from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function zeroSlotClobbered(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.mixedWithBytesEncode -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejMixedBytes from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function mixedWithBytesEncode(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.mixedWithDynamicArray -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejMixedDynArray from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function mixedWithDynamicArray(uint256)

/--
error: YulMemoryArenaRejections.sol:51:29: YulIdentifier: [solidity-import:unsupported] Yul calldatacopy source offset must be calldatasize()
closure: YulMemoryArenaRejections.calldatacopyNonZeroFill
srcOff
-/
#guard_msgs in
solidity_import rejNonZeroFillCalldatacopy from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function calldatacopyNonZeroFill(uint256)

/--
error: YulMemoryArenaRejections.sol:60:13: YulFunctionCall: [solidity-import:unsupported] Yul mstore requires a fixed address below 0x80
closure: YulMemoryArenaRejections.forgedHeapPointerWrite
mstore(p, x)
-/
#guard_msgs in
solidity_import rejForgedHeapPtr from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function forgedHeapPointerWrite(uint256)

/--
error: YulMemoryArenaRejections.sol:69:13: YulFunctionCall: [solidity-import:unsupported] Yul mstore requires a fixed address below 0x80
closure: YulMemoryArenaRejections.useBeforeAlloc
mstore(p, x)
-/
#guard_msgs in
solidity_import rejUseBeforeAlloc from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function useBeforeAlloc(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.leakRawPointerWithStruct -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejLeakRawPtrStruct from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function leakRawPointerWithStruct(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.mixedWithEvent -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejMixedEvent from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function mixedWithEvent(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.leakRawPointerThroughMemory -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejLeakThroughMemory from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function leakRawPointerThroughMemory()

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.nonAffinePointerCancel -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejNonAffineCancel from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function nonAffinePointerCancel()

/--
error: YulMemoryArenaRejections.sol:145:18: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.maySeededConditionalDeref
mload(p)
-/
#guard_msgs in
solidity_import rejMaySeededConditional from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function maySeededConditionalDeref(bool)

/--
error: YulMemoryArenaRejections.sol:89:18: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.unpopulatedZeroedSlotDeref -> YulMemoryArenaRejections._readDirect
mload(ptr)
-/
#guard_msgs in
solidity_import rejUnpopulatedZeroedSlot from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function unpopulatedZeroedSlotDeref()

/--
error: YulMemoryArenaRejections.sol:160:20: BinaryOperation: [solidity-import:unsupported] memory-writing helper operands require explicit evaluation-order support
closure: YulMemoryArenaRejections.siblingBinaryArenaHazard
_readDirect(p) + _writeAndReturn(p, x)
-/
#guard_msgs in
solidity_import rejSiblingBinaryHazard from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function siblingBinaryArenaHazard(uint256)

/--
error: YulMemoryArenaRejections.sol:166:9: IndexAccess: [solidity-import:unsupported] memory-writing helper right-hand side with a memory-reading index or key is unsupported
closure: YulMemoryArenaRejections.siblingMappingWriteArenaHazard
records[_readDirect(p)]
-/
#guard_msgs in
solidity_import rejSiblingMappingHazard from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function siblingMappingWriteArenaHazard(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.structEpochPointerDelta -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejStructEpochDelta from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function structEpochPointerDelta(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena
closure: YulMemoryArenaRejections.structReadAfterRewind -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejStructReadAfterRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function structReadAfterRewind(uint256)

/--
error: YulMemoryArenaRejections.sol:95:13: YulFunctionCall: [solidity-import:unsupported] Yul mstore requires a fixed address below 0x80
closure: YulMemoryArenaRejections.unbumpedOriginOverlapForge -> YulMemoryArenaRejections._writeDirect
mstore(ptr, v)
-/
#guard_msgs in
solidity_import rejUnbumpedOriginOverlap from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function unbumpedOriginOverlapForge()

/--
error: YulMemoryArenaRejections.sol:215:13: YulFunctionCall: [solidity-import:unsupported] Yul mstore requires a fixed address below 0x80
closure: YulMemoryArenaRejections.negativeWrapOffsetWrite
mstore(add(p, neg32), x)
-/
#guard_msgs in
solidity_import rejNegativeWrapOffset from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function negativeWrapOffsetWrite(uint256)

/--
error: YulMemoryArenaRejections.sol:223:13: YulFunctionCall: [solidity-import:unsupported] Yul calldatacopy zero-fill length must have a proven static upper bound
closure: YulMemoryArenaRejections.unboundedArenaZeroFill
calldatacopy(p, calldatasize(), len)
-/
#guard_msgs in
solidity_import rejUnboundedZeroFill from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function unboundedArenaZeroFill(uint256)

/--
error: YulMemoryArenaRejections.sol:233:16: FunctionCall: [solidity-import:unsupported] computed receiver with memory-writing argument requires explicit evaluation-order support
closure: YulMemoryArenaRejections.legacyUsingReceiverArenaHazard
_readDirect(p).combineWords(_writeAndReturn(p, x))
-/
#guard_msgs in
solidity_import rejLegacyUsingReceiverHazard from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function legacyUsingReceiverArenaHazard(uint256)

/--
error: YulMemoryArenaRejections.sol:240:22: YulFunctionCall: [solidity-import:unsupported] Yul mload(0x40) cannot read a dirtied free-memory pointer
closure: YulMemoryArenaRejections.partialFreePtrOverlapRead
mload(0x40)
-/
#guard_msgs in
solidity_import rejPartialFreePtrOverlap from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function partialFreePtrOverlapRead()

/--
error: YulMemoryArenaRejections.sol:89:18: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.downwardAlignRewindForge -> YulMemoryArenaRejections._readDirect
mload(ptr)
-/
#guard_msgs in
solidity_import rejDownwardAlignRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function downwardAlignRewindForge()

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena
closure: YulMemoryArenaRejections.reassignedStructReadAfterRewind -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejReassignedStructRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function reassignedStructReadAfterRewind(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.deleteStructEpochPointerDelta -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejDeleteStructEpochDelta from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function deleteStructEpochPointerDelta()

/--
error: YulMemoryArenaRejections.sol:288:16: FunctionCall: [solidity-import:unsupported] computed receiver with memory-writing argument requires explicit evaluation-order support
closure: YulMemoryArenaRejections.siblingWriteAfterWriteHazard
_writeAndReturn(p, x).combineWords(_writeAndReturn(p, x + 1))
-/
#guard_msgs in
solidity_import rejSiblingWriteAfterWrite from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function siblingWriteAfterWriteHazard(uint256)

/--
error: YulMemoryArenaRejections.sol:293:9: IndexAccess: [solidity-import:unsupported] memory-writing helper right-hand side with a memory-reading index or key is unsupported
closure: YulMemoryArenaRejections.siblingStructAllocMappingHazard
records[_scratchStart() - p1]
-/
#guard_msgs in
solidity_import rejSiblingStructAllocMapping from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function siblingStructAllocMappingHazard(uint256)

/--
error: YulMemoryArenaRejections.sol:13:20: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.mixedWithInlineConstantArray -> YulMemoryArenaRejections._alloc
mload(0x40)
-/
#guard_msgs in
solidity_import rejMixedInlineConstArray from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function mixedWithInlineConstantArray(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena
closure: YulMemoryArenaRejections.helperStructParamReadAfterRewind -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejHelperStructParamRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function helperStructParamReadAfterRewind(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.unboundedAddendPointerWrapLeak -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejUnboundedAddendWrapLeak from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function unboundedAddendPointerWrapLeak(uint256)

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] raw free-memory pointer value cannot escape or be compared to a fixed address
closure: YulMemoryArenaRejections.nestedStructDeleteEpochDelta -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejNestedStructDeleteEpoch from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function nestedStructDeleteEpochDelta()

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena
closure: YulMemoryArenaRejections.nestedStructDeleteReadAfterRewind -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejNestedStructDeleteRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function nestedStructDeleteReadAfterRewind()

/--
error: YulMemoryArenaRejections.sol:171:20: YulFunctionCall: [solidity-import:unsupported] scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena
closure: YulMemoryArenaRejections.structCtorArgArenaRewind -> YulMemoryArenaRejections._scratchStart
mload(0x40)
-/
#guard_msgs in
solidity_import rejStructCtorArgRewind from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function structCtorArgArenaRewind(uint256)

/--
error: YulMemoryArenaRejections.sol:364:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: YulMemoryArenaRejections.breakSkipsDirtyFreePtrRestoreInBody
assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
-/
#guard_msgs in
solidity_import rejBreakSkipsDirtyFreePtrBody from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function breakSkipsDirtyFreePtrRestoreInBody(uint256)

/--
error: YulMemoryArenaRejections.sol:377:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: YulMemoryArenaRejections.breakSkipsDirtyFreePtrRestoreInPost
assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) {
                mstore(0x40, fp)
-/
#guard_msgs in
solidity_import rejBreakSkipsDirtyFreePtrPost from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function breakSkipsDirtyFreePtrRestoreInPost(uint256)

/--
error: YulMemoryArenaRejections.sol:401:20: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.breakLeavesArenaPtrUninitialized
mload(ptr)
-/
#guard_msgs in
solidity_import rejBreakArenaPtrUninitialized from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function breakLeavesArenaPtrUninitialized(uint256)

/--
error: YulMemoryArenaRejections.sol:410:23: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.breakModeledBumpLeakedToHighLevelMemory
mload(0x40)
-/
#guard_msgs in
solidity_import rejBreakModeledBumpHighLevelMem from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function breakModeledBumpLeakedToHighLevelMemory(uint256)

/--
error: YulMemoryArenaRejections.sol:423:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: YulMemoryArenaRejections.continueDirtyFreePtrRestoreInPost
assembly {
            let fp := mload(0x40)
            for { let i := 0 } lt(i, 4) {
                mstore(0x40, fp)
-/
#guard_msgs in
solidity_import rejContinueDirtyFreePtrPost from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function continueDirtyFreePtrRestoreInPost(uint256)

/--
error: YulMemoryArenaRejections.sol:447:20: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.continueLeavesArenaPtrUninitialized
mload(ptr)
-/
#guard_msgs in
solidity_import rejContinueArenaPtrUninitialized from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function continueLeavesArenaPtrUninitialized(uint256)

/--
error: YulMemoryArenaRejections.sol:459:33: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.continueSkipsPtrInitReadInPost
mload(ptr)
-/
#guard_msgs in
solidity_import rejContinuePtrInitReadInPost from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function continueSkipsPtrInitReadInPost(uint256)

/--
error: YulMemoryArenaRejections.sol:479:33: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulMemoryArenaRejections.continueSkipsPtrSlotInitReadInPost
mload(p)
-/
#guard_msgs in
solidity_import rejContinuePtrSlotInitReadInPost from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function continueSkipsPtrSlotInitReadInPost(uint256)

/--
error: YulMemoryArenaRejections.sol:492:23: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulMemoryArenaRejections.continueModeledBumpLeakedToHighLevelMemory
mload(0x40)
-/
#guard_msgs in
solidity_import rejContinueModeledBumpHighLevelMem from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArenaRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulMemoryArenaRejections
  function continueModeledBumpLeakedToHighLevelMemory(uint256)

-- 8. Universal provenance theorems over `exprIsArenaPtr`, `isArenaAlignMask`, and `computeArenaBindings`.

/-- Reading the free-memory pointer `mload(0x40)` is universally an arena pointer for any binding set. -/
theorem mload_freePtr_is_arenaPtr (bindings : Array String) :
    exprIsArenaPtr bindings (.mload (.literal 64)) = true :=
  rfl

/-- Fixed literal addresses (including `0x00`, `0x40`, `0x60`, `0x80`) are never accepted as arena pointers. -/
theorem literal_never_arenaPtr (bindings : Array String) (n : Nat) :
    exprIsArenaPtr bindings (.literal n) = false :=
  rfl

/-- Adding any offset expression on the right preserves arena-pointer provenance. -/
theorem add_offset_preserves_arenaPtr (bindings : Array String) (fuel : Nat) (base off : Expr)
    (h : exprIsArenaPtrAux bindings fuel base = true) :
    exprIsArenaPtrAux bindings (fuel + 1) (.add base off) = true := by
  simp [exprIsArenaPtrAux, h]

/-- Tagging any low bits via `bitOr` preserves arena-pointer provenance (`(a ||| tag) ≥ a ≥ 0x80`). -/
theorem bitOr_tag_preserves_arenaPtr (bindings : Array String) (fuel : Nat) (base tag : Expr)
    (h : exprIsArenaPtrAux bindings fuel base = true) :
    exprIsArenaPtrAux bindings (fuel + 1) (.bitOr base tag) = true := by
  simp [exprIsArenaPtrAux, h]

/-- Every `not(k)` alignment mask with `k < 32` (including `not(1)` and `not(0x1f)`) is an admitted align mask. -/
theorem bitNot_lt32_isArenaAlignMask (k : Nat) (hk : k < 32) :
    isArenaAlignMask (.bitNot (.literal k)) = true := by
  simp [isArenaAlignMask, hk]

end SolidityImportSmoke.YulMemoryArenaChecks
