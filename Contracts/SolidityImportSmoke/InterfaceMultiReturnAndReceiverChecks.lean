import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Verity.Core.Model.DenoteByteExternalCalls

namespace SolidityImportSmoke.InterfaceMultiReturnAndReceiverChecks
open Compiler.CompilationModel Denote DenoteByteExternalCalls ByteExternalCall

solidity_profile callProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile callProfileLegacy where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import imported from "Contracts/SolidityImportSmoke" entry "InterfaceMultiReturnAndReceiver.sol"
  using callProfile
  contract InterfaceMultiReturnAndReceiver
  function configure(address,uint256,address,address)
  function readStatusDecl(address)
  function readStatusAssign(address)
  function readStatusDirect(address)
  function readStatusElided(address)
  function readStatusDiscarded(address)
  function readQuote(address,uint256)
  function probeViaHelper(uint256,uint256)
  function probeViaFactory(address,uint256,uint256)
  function probeViaState(uint256)
  function probeViaConditional(bool,uint256,uint256)
  function statusViaHelper(uint256)
  function readCheckedQuote(address,uint256,uint256)
  function readCheckedQuoteViaHelper(uint256,uint256,uint256)
  function readTierStatus(address,uint256)
  function readTierStatusDestructured(address,uint256)
  function readTierStatusViaHelper(uint256,uint256)
  function readNamedQuote(address,uint256,uint256,address)
  function probeNamedViaHelper(uint256,uint256,uint256,address)
  function selectStatusDirect(bool,address)
  function selectStatusAssign(bool,address,address)
  function selectStatusStructAssign(bool,address,address)
  function selectStatusElided(bool,address,address)
  function selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)
  function readSignedStatus(address)
  function readSignedElided(address)
  function readTaggedValue(address)
  function readTaggedDiscarded(address)
  function readTierValue(address)
  function readTierElided(address)

solidity_import importedLegacy from "Contracts/SolidityImportSmoke" entry "InterfaceMultiReturnAndReceiver.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnAndReceiver
  function configure(address,uint256,address,address)
  function readStatusDecl(address)
  function readStatusAssign(address)
  function readStatusDirect(address)
  function readStatusElided(address)
  function readStatusDiscarded(address)
  function readQuote(address,uint256)
  function probeViaHelper(uint256,uint256)
  function probeViaFactory(address,uint256,uint256)
  function probeViaState(uint256)
  function probeViaConditional(bool,uint256,uint256)
  function statusViaHelper(uint256)
  function readCheckedQuote(address,uint256,uint256)
  function readCheckedQuoteViaHelper(uint256,uint256,uint256)
  function readTierStatus(address,uint256)
  function readTierStatusDestructured(address,uint256)
  function readTierStatusViaHelper(uint256,uint256)
  function readNamedQuote(address,uint256,uint256,address)
  function probeNamedViaHelper(uint256,uint256,uint256,address)
  function selectStatusDirect(bool,address)
  function selectStatusAssign(bool,address,address)
  function selectStatusStructAssign(bool,address,address)
  function selectStatusElided(bool,address,address)
  function selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)
  function readSignedStatus(address)
  function readSignedElided(address)
  function readTaggedValue(address)
  function readTaggedDiscarded(address)
  function readTierValue(address)
  function readTierElided(address)

example := imported.covered
example := importedLegacy.covered

#guard imported.report.functions.all (·.denoteCovered)
#guard importedLegacy.report.functions.all (·.denoteCovered)

private def oracle := SolidityImport.Differential.oracle

private def wordBytes (w : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((w / (2 ^ (8 * (31 - i)))) % 256)

private def srcGood : Nat := 0x1001
private def srcDirtyBool : Nat := 0x1002
private def srcShort63 : Nat := 0x1003
private def srcExtra96 : Nat := 0x1004
private def srcReverts : Nat := 0x1005
private def srcEmpty : Nat := 0x1006
private def srcQuoteGood : Nat := 0x1007
private def srcQuoteDirtyU16 : Nat := 0x1008
private def srcQuoteDirtyAddr : Nat := 0x1009
private def srcStatusFold : Nat := 0x100a
private def targetA : Nat := 0x2001
private def targetB : Nat := 0x2002
private def factoryGood : Nat := 0x3001
private def factoryDirtyAddr : Nat := 0x3002
private def srcSignedMin : Nat := 0x4001
private def srcSignedDirty : Nat := 0x4002
private def srcTagClean : Nat := 0x4003
private def srcTagDirty : Nat := 0x4004
private def srcTierOut : Nat := 0x4005

private def customRevert : List UInt8 := [0xde, 0xad, 0xbe, 0xef]
private def selGetAltStatus : List UInt8 := [0x2c, 0x05, 0x52, 0xcc]
private def selGetAltCheckedQuote : List UInt8 := [0x8b, 0x83, 0x37, 0x8a]

private def calldataWord (calldata : List UInt8) (idx : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => acc * 256 + (calldata.getD (4 + 32 * idx + i) 0).toNat) 0

private def calldataArg0 (calldata : List UInt8) : Nat :=
  calldataWord calldata 0

private def mockCalls : ByteCallEnvironment :=
  { gas := some 30000000
    adversary := some { (staticAdversary fun req _world =>
      if req.kind != .staticcall || req.value != 0 then (false, [], [])
      else if req.target == srcGood then
        (true, wordBytes 42 ++ wordBytes 1, [])
      else if req.target == srcDirtyBool then
        (true, wordBytes 42 ++ wordBytes 2, [])
      else if req.target == srcShort63 then
        (true, (wordBytes 42 ++ wordBytes 1).take 63, [])
      else if req.target == srcExtra96 then
        (true, wordBytes 99 ++ wordBytes 0 ++ wordBytes 777, [])
      else if req.target == srcReverts then
        (false, customRevert, [])
      else if req.target == srcQuoteGood then
        if req.calldata.length == 100 then
          let arg0 := calldataWord req.calldata 0
          let arg1 := calldataWord req.calldata 1
          let arg2 := calldataWord req.calldata 2
          (true, wordBytes (arg0 * 17 + arg1 * 3 + 1) ++ wordBytes 1 ++ wordBytes arg2, [])
        else if req.calldata.take 4 == selGetAltCheckedQuote then
          let id := calldataArg0 req.calldata
          (true, wordBytes (id + 200) ++ wordBytes 0 ++ wordBytes targetB, [])
        else
          let id := calldataArg0 req.calldata
          (true, wordBytes (id + 100) ++ wordBytes 1 ++ wordBytes targetA, [])
      else if req.target == srcStatusFold then
        if req.calldata.take 4 == selGetAltStatus then
          (true, wordBytes 77 ++ wordBytes 0, [])
        else if req.calldata.length == 36 then
          let tier := calldataArg0 req.calldata
          (true, wordBytes (42 + tier * 10) ++ wordBytes 1, [])
        else
          (true, wordBytes 42 ++ wordBytes 1, [])
      else if req.target == srcQuoteDirtyU16 then
        (true, wordBytes 0x10000 ++ wordBytes 1 ++ wordBytes targetA, [])
      else if req.target == srcQuoteDirtyAddr then
        (true, wordBytes 5 ++ wordBytes 1 ++ wordBytes (2 ^ 160 + 3), [])
      else if req.target == targetA then
        (true, wordBytes (calldataArg0 req.calldata * 3 + 1), [])
      else if req.target == targetB then
        if req.calldata.length == 100 then
          let arg0 := calldataWord req.calldata 0
          let arg1 := calldataWord req.calldata 1
          let arg2 := calldataWord req.calldata 2
          (true, wordBytes (arg0 * 257 + arg1 * 13 + arg2), [])
        else
          (true, wordBytes (calldataArg0 req.calldata * 5 + 2), [])
      else if req.target == factoryGood then
        let id := calldataArg0 req.calldata
        (true, wordBytes (if id == 1 then targetA else targetB), [])
      else if req.target == factoryDirtyAddr then
        (true, wordBytes (2 ^ 160 + targetA), [])
      else if req.target == srcSignedMin then
        (true, wordBytes (2 ^ 256 - 0x8000) ++ wordBytes 1, [])
      else if req.target == srcSignedDirty then
        (true, wordBytes 0x8000 ++ wordBytes 1, [])
      else if req.target == srcTagClean then
        (true, wordBytes 7 ++ wordBytes (0xabcd * 2 ^ 240), [])
      else if req.target == srcTagDirty then
        (true, wordBytes 7 ++ wordBytes (0xabcd * 2 ^ 240 + 2 ^ 239), [])
      else if req.target == srcTierOut then
        (true, wordBytes 7 ++ wordBytes 2, [])
      else (true, [], [])) with
        accepts := fun req world =>
          req.kind == .staticcall && req.value == 0 && req.target != world.thisAddress.val } }

private def configuredWorld : Verity.ContractState :=
  (((Verity.defaultState.writePhysicalSlot 3 (.ofNat targetA)).writePhysicalSlot
    (oracle.mappingSlot 4 7) (.ofNat targetB)).writePhysicalSlot
    (oracle.mappingSlot 5 7) (.ofNat srcGood)).writePhysicalSlot
    (oracle.mappingSlot 5 8) (.ofNat srcQuoteGood)

private def runModel (m : CompilationModel) (name : String) (args : List Nat)
    (world := configuredWorld) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← m.functions.find? (·.name == name)
  let r := denoteFunction oracle m fn
    { sender := 1, functionSelector := 0, args } world (byteCalls := mockCalls)
  let words := if r.returnWords.isEmpty then r.returnValue.toList else r.returnWords
  return (r.success, r.revertData, words)

private def run (name : String) (args : List Nat) (world := configuredWorld) :
    Option (Bool × Option (List UInt8) × List Nat) :=
  runModel imported.model name args world

private def runBoth (name : String) (args : List Nat)
    (expected : Option (Bool × Option (List UInt8) × List Nat)) : Bool :=
  runModel imported.model name args == expected &&
  runModel importedLegacy.model name args == expected

private def errAmountTooLarge (x : Nat) : List UInt8 :=
  [0x08, 0x08, 0x3b, 0x2a] ++ wordBytes x

private def errTagTooLarge (y : Nat) : List UInt8 :=
  [0x75, 0x65, 0xdd, 0x4f] ++ wordBytes y

private def errUnknownSource (id : Nat) : List UInt8 :=
  [0xa5, 0x62, 0x13, 0xc2] ++ wordBytes id

private def errInvalidSelect (mode : Nat) : List UInt8 :=
  [0x44, 0x66, 0x1e, 0xd2] ++ wordBytes mode

private def panicEnum : List UInt8 :=
  [0x4e, 0x48, 0x7b, 0x71] ++ wordBytes 0x21

-- Multi-return `(uint256, bool)` across declaration, assignment, direct return, elided, discarded.
#guard run "readStatusDecl" [srcGood] == some (true, none, [42, 1])
#guard run "readStatusAssign" [srcGood] == some (true, none, [42, 1])
#guard run "readStatusDirect" [srcGood] == some (true, none, [42, 1])
#guard run "readStatusElided" [srcGood] == some (true, none, [42])
#guard run "readStatusDiscarded" [srcGood] == some (true, none, [7])
#guard run "readStatusDirect" [srcExtra96] == some (true, none, [99, 0])

-- Exact Solidity ABI validation on multi-return staticcalls:
-- dirty bool (= 2), short returndata (< 64 bytes), empty account, and revert-data forwarding.
#guard run "readStatusDecl" [srcDirtyBool] == some (false, some [], [])
#guard run "readStatusElided" [srcDirtyBool] == some (false, some [], [])
#guard run "readStatusDiscarded" [srcDirtyBool] == some (false, some [], [])
#guard run "readStatusDecl" [srcShort63] == some (false, some [], [])
#guard run "readStatusDecl" [srcEmpty] == some (false, some [], [])
#guard run "readStatusDecl" [srcReverts] == some (false, some customRevert, [])

-- 3-tuple `(uint16, bool, address)` with arguments and per-word ABI bounds.
#guard run "readQuote" [srcQuoteGood, 5] == some (true, none, [105, 1, targetA])
#guard run "readQuote" [srcQuoteDirtyU16, 5] == some (false, some [], [])
#guard run "readQuote" [srcQuoteDirtyAddr, 5] == some (false, some [], [])

-- General receiver expressions: internal helper, chained interface call, state var, conditional.
#guard run "probeViaHelper" [7, 10] == some (true, none, [52])
#guard run "probeViaFactory" [factoryGood, 1, 10] == some (true, none, [31])
#guard run "probeViaFactory" [factoryGood, 2, 10] == some (true, none, [52])
#guard run "probeViaFactory" [factoryDirtyAddr, 1, 10] == some (false, some [], [])
#guard run "probeViaState" [10] == some (true, none, [31])
#guard run "probeViaConditional" [1, 7, 10] == some (true, none, [31])
#guard run "probeViaConditional" [0, 7, 10] == some (true, none, [52])
#guard run "statusViaHelper" [7] == some (true, none, [42, 1])

-- Checked/reverting internal helper arguments and fallible enum conversions in
-- multi-return staticcalls on both viaIR and legacy profiles: receiver -> arg0 -> arg1
-- -> external call evaluation order, plus dirty/short/empty responses.
private def u104Overflow : Nat := 2 ^ 104

#guard runBoth "readCheckedQuote" [srcQuoteGood, 5, 9] (some (true, none, [105, 1, targetA]))
#guard runBoth "readCheckedQuote" [srcQuoteGood, u104Overflow, 101]
  (some (false, some (errAmountTooLarge u104Overflow), []))
#guard runBoth "readCheckedQuote" [srcEmpty, 5, 101]
  (some (false, some (errTagTooLarge 101), []))
#guard runBoth "readCheckedQuote" [srcReverts, u104Overflow, 1]
  (some (false, some (errAmountTooLarge u104Overflow), []))
#guard runBoth "readCheckedQuote" [srcQuoteDirtyU16, 5, 9] (some (false, some [], []))
#guard runBoth "readCheckedQuote" [srcEmpty, 5, 9] (some (false, some [], []))

#guard runBoth "readCheckedQuoteViaHelper" [99, u104Overflow, 101]
  (some (false, some (errUnknownSource 99), []))
#guard runBoth "readCheckedQuoteViaHelper" [8, u104Overflow, 101]
  (some (false, some (errAmountTooLarge u104Overflow), []))
#guard runBoth "readCheckedQuoteViaHelper" [8, 5, 101]
  (some (false, some (errTagTooLarge 101), []))
#guard runBoth "readCheckedQuoteViaHelper" [8, 5, 9] (some (true, none, [105, 1, targetA]))

#guard runBoth "readTierStatus" [srcGood, 0] (some (true, none, [42, 1]))
#guard runBoth "readTierStatus" [srcGood, 1] (some (true, none, [42, 1]))
#guard runBoth "readTierStatus" [srcEmpty, 2] (some (false, some panicEnum, []))
#guard runBoth "readTierStatus" [srcDirtyBool, 1] (some (false, some [], []))
#guard runBoth "readTierStatus" [srcShort63, 1] (some (false, some [], []))

-- Destructured multi-return `view` call with a sole fallible `Enum(x)` argument
-- (#2831): in-range values encode distinct calldata words, out-of-range reverts
-- with `Panic(0x21)` before empty/reverting callees, and receiver errors precede
-- argument conversion in source order.
#guard runBoth "readTierStatusDestructured" [srcStatusFold, 0] (some (true, none, [43]))
#guard runBoth "readTierStatusDestructured" [srcStatusFold, 1] (some (true, none, [53]))
#guard runBoth "readTierStatusDestructured" [srcEmpty, 2] (some (false, some panicEnum, []))
#guard runBoth "readTierStatusDestructured" [srcReverts, 2] (some (false, some panicEnum, []))
#guard runBoth "readTierStatusDestructured" [srcDirtyBool, 1] (some (false, some [], []))
#guard runBoth "readTierStatusViaHelper" [99, 2] (some (false, some (errUnknownSource 99), []))
#guard runBoth "readTierStatusViaHelper" [7, 2] (some (false, some panicEnum, []))
#guard runBoth "readTierStatusViaHelper" [7, 1] (some (true, none, [43]))

-- Reordered side-effect-free named arguments on multi-return and single-return typed calls
-- on both viaIR and legacy profiles: distinct observable scalar words distinguish declared
-- parameter order from written argument order.
#guard runBoth "readNamedQuote" [srcQuoteGood, 5, 11, targetB]
  (some (true, none, [5 * 17 + 11 * 3 + 1, 1, targetB]))
#guard runBoth "readNamedQuote" [srcQuoteGood, 11, 5, targetA]
  (some (true, none, [11 * 17 + 5 * 3 + 1, 1, targetA]))
#guard runBoth "readNamedQuote" [srcQuoteDirtyU16, 5, 11, targetB] (some (false, some [], []))
#guard runBoth "readNamedQuote" [srcQuoteDirtyAddr, 5, 11, targetB] (some (false, some [], []))
#guard runBoth "readNamedQuote" [srcEmpty, 5, 11, targetB] (some (false, some [], []))
#guard runBoth "readNamedQuote" [srcReverts, 5, 11, targetB] (some (false, some customRevert, []))
#guard runBoth "probeNamedViaHelper" [7, 4, 9, targetA]
  (some (true, none, [4 * 257 + 9 * 13 + targetA]))
#guard runBoth "probeNamedViaHelper" [7, 9, 4, targetB]
  (some (true, none, [9 * 257 + 4 * 13 + targetB]))

-- Conditional `c ? x.f() : x.g()` returning a tuple on both viaIR and legacy profiles:
-- only the selected call executes, same-receiver selector distinguishes both branches,
-- untaken branch reverts/empty/dirty do not trigger, and condition -> receiver -> arg0 -> arg1 -> call
-- order holds on both arms.
#guard runBoth "selectStatusDirect" [1, srcStatusFold] (some (true, none, [77, 0]))
#guard runBoth "selectStatusDirect" [0, srcStatusFold] (some (true, none, [42, 1]))
#guard runBoth "selectStatusDirect" [1, srcDirtyBool] (some (false, some [], []))
#guard runBoth "selectStatusDirect" [0, srcShort63] (some (false, some [], []))
#guard runBoth "selectStatusDirect" [1, srcEmpty] (some (false, some [], []))
#guard runBoth "selectStatusDirect" [0, srcReverts] (some (false, some customRevert, []))

#guard runBoth "selectStatusAssign" [1, srcStatusFold, srcReverts] (some (true, none, [77, 0]))
#guard runBoth "selectStatusAssign" [0, srcReverts, srcStatusFold] (some (true, none, [42, 1]))
#guard runBoth "selectStatusAssign" [1, srcStatusFold, srcEmpty] (some (true, none, [77, 0]))
#guard runBoth "selectStatusAssign" [0, srcDirtyBool, srcStatusFold] (some (true, none, [42, 1]))
#guard runBoth "selectStatusAssign" [1, srcDirtyBool, srcStatusFold] (some (false, some [], []))
#guard runBoth "selectStatusAssign" [0, srcStatusFold, srcReverts] (some (false, some customRevert, []))

#guard runBoth "selectStatusStructAssign" [1, srcStatusFold, srcReverts] (some (true, none, [77, 0]))
#guard runBoth "selectStatusStructAssign" [0, srcReverts, srcStatusFold] (some (true, none, [42, 1]))
#guard runBoth "selectStatusStructAssign" [1, srcShort63, srcStatusFold] (some (false, some [], []))
#guard runBoth "selectStatusStructAssign" [0, srcStatusFold, srcEmpty] (some (false, some [], []))

#guard runBoth "selectStatusElided" [1, srcStatusFold, srcDirtyBool] (some (true, none, [77]))
#guard runBoth "selectStatusElided" [0, srcDirtyBool, srcStatusFold] (some (true, none, [42]))
#guard runBoth "selectStatusElided" [1, srcDirtyBool, srcStatusFold] (some (false, some [], []))
#guard runBoth "selectStatusElided" [0, srcStatusFold, srcDirtyBool] (some (false, some [], []))

#guard runBoth "selectCheckedQuoteOrder" [2, 99, 99, u104Overflow, 101, u104Overflow, 101]
  (some (false, some (errInvalidSelect 2), []))
#guard runBoth "selectCheckedQuoteOrder" [1, 8, 99, 5, 9, u104Overflow, 101]
  (some (true, none, [205, 0, targetB]))
#guard runBoth "selectCheckedQuoteOrder" [0, 99, 8, u104Overflow, 101, 5, 9]
  (some (true, none, [105, 1, targetA]))
#guard runBoth "selectCheckedQuoteOrder" [1, 99, 8, u104Overflow, 101, 5, 9]
  (some (false, some (errUnknownSource 99), []))
#guard runBoth "selectCheckedQuoteOrder" [1, 8, 99, u104Overflow, 101, 5, 9]
  (some (false, some (errAmountTooLarge u104Overflow), []))
#guard runBoth "selectCheckedQuoteOrder" [1, 8, 99, 5, 101, 5, 9]
  (some (false, some (errTagTooLarge 101), []))
#guard runBoth "selectCheckedQuoteOrder" [0, 8, 99, 5, 9, u104Overflow, 101]
  (some (false, some (errUnknownSource 99), []))
#guard runBoth "selectCheckedQuoteOrder" [0, 99, 8, 5, 9, u104Overflow, 101]
  (some (false, some (errAmountTooLarge u104Overflow), []))
#guard runBoth "selectCheckedQuoteOrder" [0, 99, 8, 5, 9, 5, 101]
  (some (false, some (errTagTooLarge 101), []))

/--
error: InterfaceMultiReturnArgRejections.sol:38:42: FunctionCall: [solidity-import:unsupported] typed interface staticcall arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.statefulArg
_bump()
-/
#guard_msgs in
solidity_import rejStatefulArg from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function statefulArg(address,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:42:42: UnaryOperation: [solidity-import:unsupported] typed interface staticcall arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.assignmentArg
x++
-/
#guard_msgs in
solidity_import rejAssignmentArg from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function assignmentArg(address,uint256)

-- A `view` call nested in another call's argument is admitted (#3265).
solidity_import nestedExternalArg from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function nestedExternalArg(address,address,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:96:42: FunctionCall: [solidity-import:unsupported] typed interface staticcall arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.nestedNonviewArg
IScalarCommit(probe).next()
-/
#guard_msgs in
solidity_import rejNestedNonviewArg from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function nestedNonviewArg(address,address,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:54:16: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.reorderedRevertingNamedArgs
IMultiArgTarget(src).pair({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejReorderedRevertingNamedArgs from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function reorderedRevertingNamedArgs(address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:54:16: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.reorderedRevertingNamedArgs
IMultiArgTarget(src).pair({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejReorderedRevertingNamedArgsLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function reorderedRevertingNamedArgs(address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:62:16: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.reorderedRevertingSingleNamedArgs
IScalarProbe(probe).two({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejReorderedRevertingSingleNamedArgs from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function reorderedRevertingSingleNamedArgs(address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:62:16: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.reorderedRevertingSingleNamedArgs
IScalarProbe(probe).two({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejReorderedRevertingSingleNamedArgsLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function reorderedRevertingSingleNamedArgs(address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:68:76: FunctionCall: [solidity-import:unsupported] typed interface staticcall in an assignment to a tuple is unsupported: solc evaluates the right-hand side first, and tuple assignments are outside this slice
closure: InterfaceMultiReturnArgRejections.condComputedKeyTarget
IMultiArgTarget(srcB).pair(b, a)
-/
#guard_msgs in
solidity_import rejCondComputedKeyTarget from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function condComputedKeyTarget(bool,uint256,address,address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:68:76: FunctionCall: [solidity-import:unsupported] typed interface staticcall in an assignment to a tuple is unsupported: solc evaluates the right-hand side first, and tuple assignments are outside this slice
closure: InterfaceMultiReturnArgRejections.condComputedKeyTarget
IMultiArgTarget(srcB).pair(b, a)
-/
#guard_msgs in
solidity_import rejCondComputedKeyTargetLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function condComputedKeyTarget(bool,uint256,address,address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:76:15: MemberAccess: [solidity-import:unsupported] typed interface staticcall must return exactly one uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address
closure: InterfaceMultiReturnArgRejections.condDiscardedTuple
IMultiArgTarget(srcA).pair
-/
#guard_msgs in
solidity_import rejCondDiscardedTuple from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function condDiscardedTuple(bool,address,address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:76:15: MemberAccess: [solidity-import:unsupported] typed interface staticcall must return exactly one uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address
closure: InterfaceMultiReturnArgRejections.condDiscardedTuple
IMultiArgTarget(srcA).pair
-/
#guard_msgs in
solidity_import rejCondDiscardedTupleLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function condDiscardedTuple(bool,address,address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:81:9: Conditional: [solidity-import:unsupported] a conditional expression statement between calls without return values is unsupported
closure: InterfaceMultiReturnArgRejections.condVoidDiscarded
alt ? IMultiArgTarget(srcA).ping() : IMultiArgTarget(srcB).ping()
-/
#guard_msgs in
solidity_import rejCondVoidDiscarded from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function condVoidDiscarded(bool,address,address)

/--
error: InterfaceMultiReturnArgRejections.sol:81:9: Conditional: [solidity-import:unsupported] a conditional expression statement between calls without return values is unsupported
closure: InterfaceMultiReturnArgRejections.condVoidDiscarded
alt ? IMultiArgTarget(srcA).ping() : IMultiArgTarget(srcB).ping()
-/
#guard_msgs in
solidity_import rejCondVoidDiscardedLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function condVoidDiscarded(bool,address,address)

/--
error: InterfaceMultiReturnArgRejections.sol:91:15: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.condReorderedRevertingNamedArgs
IMultiArgTarget(srcB).pair({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejCondReorderedRevertingNamedArgs from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfile
  contract InterfaceMultiReturnArgRejections
  function condReorderedRevertingNamedArgs(bool,address,address,uint256,uint256)

/--
error: InterfaceMultiReturnArgRejections.sol:91:15: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: InterfaceMultiReturnArgRejections.condReorderedRevertingNamedArgs
IMultiArgTarget(srcB).pair({b: _checkSecond(b), a: _checkFirst(a)})
-/
#guard_msgs in
solidity_import rejCondReorderedRevertingNamedArgsLegacy from "Contracts/SolidityImportSmoke"
  entry "InterfaceMultiReturnArgRejections.sol"
  using callProfileLegacy
  contract InterfaceMultiReturnArgRejections
  function condReorderedRevertingNamedArgs(bool,address,address,uint256,uint256)

-- Tuples with `int16`, `bytes2` and `enum` elements under ABI coder v2 (#2914), on both
-- pipelines: each word is checked as solc checks it, used, elided or discarded.
#guard runBoth "readSignedStatus" [srcSignedMin] (some (true, none, [2 ^ 256 - 0x8000, 1]))
#guard runBoth "readSignedStatus" [srcGood] (some (true, none, [42, 1]))
#guard runBoth "readSignedStatus" [srcSignedDirty] (some (false, some [], []))
#guard runBoth "readSignedElided" [srcSignedDirty] (some (false, some [], []))
#guard runBoth "readSignedElided" [srcDirtyBool] (some (false, some [], []))
#guard runBoth "readTaggedValue" [srcTagClean] (some (true, none, [7, 0xabcd * 2 ^ 240]))
#guard runBoth "readTaggedValue" [srcTagDirty] (some (false, some [], []))
#guard runBoth "readTaggedDiscarded" [srcTagClean] (some (true, none, [7]))
#guard runBoth "readTaggedDiscarded" [srcTagDirty] (some (false, some [], []))
#guard runBoth "readTierValue" [srcGood] (some (true, none, [42, 1]))
#guard runBoth "readTierValue" [srcTierOut] (some (false, some [], []))
#guard runBoth "readTierElided" [srcGood] (some (true, none, [2]))
#guard runBoth "readTierElided" [srcTierOut] (some (false, some [], []))
#guard runBoth "readTierElided" [srcShort63] (some (false, some [], []))

end SolidityImportSmoke.InterfaceMultiReturnAndReceiverChecks
