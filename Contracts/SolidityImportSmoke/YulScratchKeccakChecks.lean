import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke, kernel coverage (`denoteCovered = true`), and located `#guard_msgs` rejection
boundaries for statically bounded, non-bumping inline-assembly scratch write + `keccak256`
blocks (`let m := mload(0x40)` without modifying `0x40`).
-/
namespace SolidityImportSmoke.YulScratchKeccakChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import scratchIr from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccak.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakFixture
  function hashFiveWords(bytes32, bytes32, bytes32)
  function hashAfterMultiReturnStrings(bytes32, bool)
  function hashUnalignedAndChained(bytes32, bytes32, bytes32)
  function hashSwitchAllPaths(uint256, bytes32, bytes32, bytes32)
  function hashConstantStrideAndEmpty(bytes32, bytes32)
  function hashThenHighLevelAlloc(bytes32, bytes32, bytes)
  function hashPreservingLiveBuffer(bytes32, uint256, bool)

solidity_import scratchLegacy from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccak.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakFixture
  function hashFiveWords(bytes32, bytes32, bytes32)
  function hashAfterMultiReturnStrings(bytes32, bool)
  function hashUnalignedAndChained(bytes32, bytes32, bytes32)
  function hashSwitchAllPaths(uint256, bytes32, bytes32, bytes32)
  function hashConstantStrideAndEmpty(bytes32, bytes32)
  function hashThenHighLevelAlloc(bytes32, bytes32, bytes)
  function hashPreservingLiveBuffer(bytes32, uint256, bool)

example := scratchIr.covered
example := scratchLegacy.covered

#guard scratchIr.report.functions.all (·.denoteCovered)
#guard scratchLegacy.report.functions.all (·.denoteCovered)

/--
error: YulScratchKeccakRejections.sol:11:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 96) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.unwrittenGap
keccak256(m, 0x60)
-/
#guard_msgs in
solidity_import rejUnwrittenGap from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function unwrittenGap(bytes32, bytes32)

/--
error: YulScratchKeccakRejections.sol:19:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 33) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.unwrittenTail
keccak256(m, 33)
-/
#guard_msgs in
solidity_import rejUnwrittenTail from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function unwrittenTail(bytes32)

/--
error: YulScratchKeccakRejections.sol:26:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 32) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.zeroInitAssumed
keccak256(m, 0x20)
-/
#guard_msgs in
solidity_import rejZeroInitAssumed from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function zeroInitAssumed()

/--
error: YulScratchKeccakRejections.sol:37:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 64) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.ifBranchOnly
keccak256(m, 0x40)
-/
#guard_msgs in
solidity_import rejIfBranchOnly from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function ifBranchOnly(bool, bytes32, bytes32)

/--
error: YulScratchKeccakRejections.sol:48:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 64) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.switchNoDefault
keccak256(m, 0x40)
-/
#guard_msgs in
solidity_import rejSwitchNoDefault from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function switchNoDefault(uint256, bytes32, bytes32)

/--
error: YulScratchKeccakRejections.sol:59:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 64) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.switchMissingArmWrite
keccak256(m, 0x40)
-/
#guard_msgs in
solidity_import rejSwitchMissingArmWrite from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function switchMissingArmWrite(uint256, bytes32, bytes32)

/--
error: YulScratchKeccakRejections.sol:70:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 64) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.forLoopBodyOnly
keccak256(m, 0x40)
-/
#guard_msgs in
solidity_import rejForLoopBodyOnly from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function forLoopBodyOnly(uint256, bytes32, bytes32)

/--
error: YulScratchKeccakRejections.sol:80:20: YulIdentifier: [solidity-import:unsupported] Yul scratch base pointer m cannot escape or be used outside bounded mstore, keccak256, revert or a call input
closure: YulScratchKeccakRejections.pointerEscapeReturn
m
-/
#guard_msgs in
solidity_import rejPointerEscapeReturn from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function pointerEscapeReturn(bytes32)

/--
error: YulScratchKeccakRejections.sol:88:22: YulIdentifier: [solidity-import:unsupported] Yul scratch base pointer m cannot escape or be used outside bounded mstore, keccak256, revert or a call input
closure: YulScratchKeccakRejections.pointerEscapeAlias
m
-/
#guard_msgs in
solidity_import rejPointerEscapeAlias from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function pointerEscapeAlias(bytes32)

/--
error: YulScratchKeccakRejections.sol:97:26: YulIdentifier: [solidity-import:unsupported] Yul scratch base pointer m cannot escape or be used outside bounded mstore, keccak256, revert or a call input
closure: YulScratchKeccakRejections.pointerEscapeAliasAdd
m
-/
#guard_msgs in
solidity_import rejPointerEscapeAliasAdd from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function pointerEscapeAliasAdd(bytes32)

/--
error: YulScratchKeccakRejections.sol:107:23: YulIdentifier: [solidity-import:unsupported] Yul scratch base pointer m cannot escape or be used outside bounded mstore, keccak256, revert or a call input
closure: YulScratchKeccakRejections.pointerEscapeStoreValue
m
-/
#guard_msgs in
solidity_import rejPointerEscapeStoreValue from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function pointerEscapeStoreValue()

/--
error: YulScratchKeccakRejections.sol:116:13: YulAssignment: [solidity-import:unsupported] Yul scratch base pointer m cannot be reassigned
closure: YulScratchKeccakRejections.pointerReassign
m := add(m, 0x20)
-/
#guard_msgs in
solidity_import rejPointerReassign from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function pointerReassign(bytes32)

/--
error: YulScratchKeccakRejections.sol:124:23: YulFunctionCall: [solidity-import:unsupported] multiple non-bumping Yul scratch base pointers in the same block are unsupported
closure: YulScratchKeccakRejections.multipleScratchBases
mload(0x40)
-/
#guard_msgs in
solidity_import rejMultipleScratchBases from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function multipleScratchBases(bytes32)

/--
error: YulScratchKeccakRejections.sol:134:27: YulIdentifier: [solidity-import:unsupported] Yul scratch offset from m must be a compile-time constant
closure: YulScratchKeccakRejections.dynamicMstoreOffset
off
-/
#guard_msgs in
solidity_import rejDynamicMstoreOffset from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function dynamicMstoreOffset(uint256, bytes32)

/--
error: YulScratchKeccakRejections.sol:143:36: YulIdentifier: [solidity-import:unsupported] Yul scratch keccak256 length must be a compile-time constant
closure: YulScratchKeccakRejections.dynamicKeccakLength
len
-/
#guard_msgs in
solidity_import rejDynamicKeccakLength from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function dynamicKeccakLength(uint256, bytes32)

/--
error: YulScratchKeccakRejections.sol:151:13: YulFunctionCall: [solidity-import:unsupported] Yul scratch mstore range [4096, 4128) exceeds static bound 4096
closure: YulScratchKeccakRejections.outOfBoundsMstore
mstore(add(m, 0x1000), a)
-/
#guard_msgs in
solidity_import rejOutOfBoundsMstore from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function outOfBoundsMstore(bytes32)

/--
error: YulScratchKeccakRejections.sol:160:23: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [0, 4097) exceeds static bound 4096
closure: YulScratchKeccakRejections.outOfBoundsKeccak
keccak256(m, 0x1001)
-/
#guard_msgs in
solidity_import rejOutOfBoundsKeccak from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function outOfBoundsKeccak(bytes32)

/--
error: YulScratchKeccakRejections.sol:168:22: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload
closure: YulScratchKeccakRejections.mloadFromScratchBase
mload(m)
-/
#guard_msgs in
solidity_import rejMloadFromScratchBase from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function mloadFromScratchBase(bytes32)

/--
error: YulScratchKeccakRejections.sol:176:22: YulFunctionCall: [solidity-import:unsupported] Yul reads of the free-memory pointer may only restore it or place a bubbled revert
closure: YulScratchKeccakRejections.noKeccakOnBase
mload(0x40)
-/
#guard_msgs in
solidity_import rejNoKeccakOnBase from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function noKeccakOnBase(bytes32)

/--
error: YulScratchKeccakRejections.sol:186:22: YulFunctionCall: [solidity-import:unsupported] Yul mload(0x40) cannot read a dirtied free-memory pointer
closure: YulScratchKeccakRejections.dirtyFreePointerBefore
mload(0x40)
-/
#guard_msgs in
solidity_import rejDirtyFreePointerBefore from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function dirtyFreePointerBefore(bytes32)

/--
error: YulScratchKeccakRejections.sol:194:22: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: YulScratchKeccakRejections.mixedWithBumpingArena -> YulScratchKeccakRejections._bumpingArenaHelper
mload(0x40)
-/
#guard_msgs in
solidity_import rejMixedWithBumpingArena from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function mixedWithBumpingArena(bytes32)

/--
error: YulScratchKeccakRejections.sol:220:20: YulFunctionCall: [solidity-import:unsupported] Yul scratch keccak256 range [12, 70) reads unwritten bytes above mload(0x40)
closure: YulScratchKeccakRejections.incompletePackedKeyScratch
keccak256(add(fmp, 0x0c), 0x3a)
-/
#guard_msgs in
solidity_import rejIncompletePackedKeyScratch from "Contracts/SolidityImportSmoke"
  entry "YulScratchKeccakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchKeccakRejections
  function incompletePackedKeyScratch(address, int24, bytes32)

end SolidityImportSmoke.YulScratchKeccakChecks
