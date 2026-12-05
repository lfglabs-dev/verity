import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

namespace SolidityImportSmoke.CalldataBytesHelperModifierChecks
open Compiler.CompilationModel Denote

solidity_import imported from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifier
  function inspect(uint256,bytes,uint256,uint256,uint256)
  function subSliceInfo(bytes,uint256,uint256,uint256)
  function sliceModifierArg(bytes,uint256,uint256)

private def observe (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat × Nat) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle imported.model fn
    {sender := 0, functionSelector := 0, args} Verity.defaultState
  return (r.success, r.revertData, r.returnWords, r.finalStorage 0)

-- Exact return bytes and final storage observed under both solc 0.8.34 pipelines.
#guard observe "inspect" [3, 160, 1, 3, 2, 4, 0x02030405 * 2^224] == some (true, none,
  [0x589e0c4e37aeb811926597061255abf8372d01ad2dc26bd3011b684233a38772], 7040402030205)
#guard observe "inspect" [3, 160, 0, 1, 1, 1, 2 * 2^248] ==
  some (false, some (errorStringBytes "short"), [], 0)
#guard observe "inspect" [3, 160, 0, 2, 1, 2, 0xff03 * 2^240] ==
  some (false, some (errorStringBytes "post"), [], 0)
#guard observe "subSliceInfo" [128, 1, 4, 2, 4, 0x11223344 * 2^224] == some (true, none,
  [2, 0x44 * 2^248, 0x223344 * 2^232,
   0x3e065884a62abfbb4d6dfe8f8fddce4d1d446b6af51bc55cd64064a83b78d94b], 0)
#guard observe "subSliceInfo" [128, 1, 3, 2, 4, 0x11223344 * 2^224] ==
  some (false, some (panicBytes 0x32), [], 0)
#guard observe "subSliceInfo" [128, 1, 5, 0, 4, 0x11223344 * 2^224] == some (false, some [], [], 0)
#guard observe "sliceModifierArg" [96, 1, 3, 3, 0x050607 * 2^232] == some (true, none, [707], 70706)

#guard (Compiler.CompilationModel.compile imported.model
  (List.range imported.model.functions.length) .cancun).isOk

solidity_import copyCapture from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataCopyAndCapture
  function memSliceWord(bytes,uint256,uint256)
  function mutateArgInBody(uint256,bytes)
  function mutateArgChained(uint256,bytes,uint256)
  function safeMsgDataSlice(uint256)
  function competingAdd(bytes,uint256,uint256,uint256)
  function competingAddRev(bytes,uint256,uint256,uint256)
  function nestedFailures(bytes,uint256,uint256)
  function power(bytes,uint256)

private def observeCopyCapture (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← copyCapture.model.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle copyCapture.model fn
    {sender := 0, functionSelector := 0, args} Verity.defaultState
  return (r.success, r.revertData, r.returnWords)

-- Partial-word calldata-to-memory copies clear trailing bytes in both parameter and local buffers.
#guard observeCopyCapture "memSliceWord" [96, 0, 1, 2, 0xaabb * 2^240] ==
  some (true, none, [0xaa * 2^248, 0xaa * 2^248])
#guard observeCopyCapture "memSliceWord" [96, 1, 3, 4, 0xaabbccdd * 2^224] ==
  some (true, none, [0xbbcc * 2^240, 0xbbcc * 2^240])
#guard observeCopyCapture "memSliceWord" [96, 1, 1, 2, 0xaabb * 2^240] ==
  some (true, none, [0, 0])

-- Scalar modifier arguments capture their entry value before `_` mutates caller locals.
#guard observeCopyCapture "mutateArgInBody" [2, 64, 2, 0x1122 * 2^240] ==
  some (true, none, [99])
#guard observeCopyCapture "mutateArgInBody" [3, 64, 2, 0x1122 * 2^240] ==
  some (false, some (errorStringBytes "post_len"), [])
#guard observeCopyCapture "mutateArgChained" [1, 96, 1, 2, 0x1122 * 2^240] ==
  some (true, none, [77])
#guard observeCopyCapture "mutateArgChained" [1, 96, 3, 2, 0x1122 * 2^240] ==
  some (false, some [], [])

-- A literal start at byte 4 skips the selector; all three consumers read raw argument bytes.
#guard observeCopyCapture "safeMsgDataSlice" [0x11223344 * 2^224 + 99] ==
  some (true, none, [0x11223344 * 2^224, 0x11223344 * 2^224, 0x11223344 * 2^224 + 99])

-- On eager binary operands, solc via-IR is left-to-right and legacy is right-to-left.
-- An invalid helper slice reverts with empty data, while division by zero is panic 0x12.
#guard observeCopyCapture "competingAdd" [128, 2, 1, 0, 2, 0x1122 * 2^240] ==
  some (false, some [], [])
#guard observeCopyCapture "competingAddRev" [128, 2, 1, 0, 2, 0x1122 * 2^240] ==
  some (false, some (panicBytes 0x12), [])

#guard (Compiler.CompilationModel.compile copyCapture.model
  (List.range copyCapture.model.functions.length) .cancun).isOk

solidity_import legacyCompeting from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataCopyAndCapture
  function competingAdd(bytes,uint256,uint256,uint256)
  function competingAddRev(bytes,uint256,uint256,uint256)
  function nestedFailures(bytes,uint256,uint256)
  function power(bytes,uint256)

private def observeLegacyCompeting (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← legacyCompeting.model.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle legacyCompeting.model fn
    {sender := 0, functionSelector := 0, args} Verity.defaultState
  return (r.success, r.revertData, r.returnWords)

#guard observeLegacyCompeting "nestedFailures" [96, 1, 0, 1, 0x11 * 2^248] ==
  some (false, some (panicBytes 0x32), [])
#guard observeCopyCapture "nestedFailures" [96, 1, 0, 1, 0x11 * 2^248] ==
  some (false, some (panicBytes 0x12), [])
#guard observeLegacyCompeting "power" [64, 2, 2, 0x1122 * 2^240] == some (true, none, [4])
#guard observeCopyCapture "power" [64, 2, 2, 0x1122 * 2^240] == some (true, none, [4])

#guard observeLegacyCompeting "competingAdd" [128, 2, 1, 0, 2, 0x1122 * 2^240] ==
  some (false, some (panicBytes 0x12), [])
#guard observeLegacyCompeting "competingAddRev" [128, 2, 1, 0, 2, 0x1122 * 2^240] ==
  some (false, some [], [])

/--
error: CalldataBytesHelperModifier.sol:75:66: VariableDeclaration: [solidity-import:unsupported] named bytes calldata helper return is unsupported
closure: CalldataBytesHelperModifierUnsupported.useNamedHelper -> CalldataBytesHelperModifierUnsupported.namedHelper
bytes calldata out
-/
#guard_msgs in
solidity_import named from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useNamedHelper(bytes)

/--
error: CalldataBytesHelperModifier.sol:83:86: Block: [solidity-import:unsupported] calldata helper must directly return a parameter or slice
closure: CalldataBytesHelperModifierUnsupported.useMultiStmtHelper -> CalldataBytesHelperModifierUnsupported.multiStmtHelper
{
        uint256 n = x.length;
        n;
        return x;
    }
-/
#guard_msgs in
solidity_import multiStmt from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useMultiStmtHelper(bytes)

/--
error: CalldataBytesHelperModifier.sol:94:16: IndexRangeAccess: [solidity-import:unsupported] expected a slice of a calldata parameter
closure: CalldataBytesHelperModifierUnsupported.useMsgDataSliceHelper -> CalldataBytesHelperModifierUnsupported.msgDataSliceHelper
msg.data[start:]
-/
#guard_msgs in
solidity_import msgDataSlice from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useMsgDataSliceHelper(uint256)

/--
error: CalldataBytesHelperModifier.sol:101:34: VariableDeclaration: [solidity-import:unsupported] reassigned calldata parameter is outside this slice
closure: CalldataBytesHelperModifierUnsupported.useReassignHelperParam -> CalldataBytesHelperModifierUnsupported.reassignHelperParam
bytes calldata x
-/
#guard_msgs in
solidity_import reassignHelper from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useReassignHelperParam(bytes)

/--
error: CalldataBytesHelperModifier.sol:110:26: VariableDeclaration: [solidity-import:unsupported] reassigned calldata modifier parameter is outside this slice
closure: CalldataBytesHelperModifierUnsupported.useReassignMod -> CalldataBytesHelperModifierUnsupported.reassignMod
bytes calldata x
-/
#guard_msgs in
solidity_import mutated from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useReassignMod(bytes)

/--
error: CalldataBytesHelperModifier.sol:119:24: VariableDeclaration: [solidity-import:unsupported] unsupported modifier parameter type bytes
closure: CalldataBytesHelperModifierUnsupported.useMemoryMod
bytes memory x
-/
#guard_msgs in
solidity_import memoryMod from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useMemoryMod(bytes)

/--
error: CalldataBytesHelperModifier.sol:133:67: MemberAccess: [solidity-import:unsupported] expected a calldata bytes parameter or slice
closure: CalldataBytesHelperModifierUnsupported.useMsgDataInMod
msg.data
-/
#guard_msgs in
solidity_import msgDataMod from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useMsgDataInMod(uint256)

/--
error: CalldataBytesHelperModifier.sol:137:72: IndexRangeAccess: [solidity-import:unsupported] expected a slice of a calldata parameter
closure: CalldataBytesHelperModifierUnsupported.useMsgDataSliceInMod
msg.data[1:5]
-/
#guard_msgs in
solidity_import msgDataSliceMod from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function useMsgDataSliceInMod(uint256)

/--
error: CalldataBytesHelperModifier.sol:144:29: IndexRangeAccess: [solidity-import:unsupported] msg.data slices as helper arguments are unsupported
closure: CalldataBytesHelperModifierUnsupported.probe
msg.data[1:5]
-/
#guard_msgs in
solidity_import selectorCrossing from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function probe(uint256)

/--
error: CalldataBytesHelperModifier.sol:141:85: Identifier: [solidity-import:unsupported] expected a calldata bytes parameter or slice
closure: CalldataBytesHelperModifierUnsupported.probeCast -> CalldataBytesHelperModifierUnsupported.ident
x
-/
#guard_msgs in
solidity_import selectorCrossingCast from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function probeCast(uint256)

/--
error: CalldataBytesHelperModifier.sol:152:27: IndexRangeAccess: [solidity-import:unsupported] msg.data slice in abi.decode must start at or after offset 4
closure: CalldataBytesHelperModifierUnsupported.nestedDecode
msg.data[:][1:33]
-/
#guard_msgs in
solidity_import selectorCrossingDecode from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperModifierUnsupported
  function nestedDecode(uint256)

solidity_import receiverIR from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ReceiverOrder
  function nested(bytes,uint256,uint256)

private def receiverFailure : Bool := Id.run do
  let some fn := receiverIR.model.functions.head? | return false
  let r := denoteFunction SolidityImport.Differential.oracle receiverIR.model fn
    {sender := 0, functionSelector := 0, args := [96, 2, 0, 1, 0x11 * 2^248]} Verity.defaultState
  return !r.success && r.revertData == some []

#guard receiverFailure

/--
error: CalldataBytesHelperModifier.sol:252:16: FunctionCall: [solidity-import:unsupported] computed calldata receiver with nontrivial arguments requires legacy receiver-last evaluation
closure: ReceiverOrder.nested
window(x, e).take(1 / z)
-/
#guard_msgs in
solidity_import receiverLegacy from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ReceiverOrder
  function nested(bytes,uint256,uint256)

solidity_import overloadedLegacy from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ReceiverOrder
  function overloaded(bytes,uint256,uint256)

-- An overloaded operator is a function call: its first argument fails before division.
private def overloadFailure : Bool := Id.run do
  let some fn := overloadedLegacy.model.functions.head? | return false
  let r := denoteFunction SolidityImport.Differential.oracle overloadedLegacy.model fn
    {sender := 0, functionSelector := 0, args := [96, 2, 0, 1, 0x11 * 2^248]} Verity.defaultState
  return !r.success && r.revertData == some []

#guard overloadFailure

solidity_import resultUsesIR from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperResultUses
  function check(bytes)
  function decodeWord(bytes,uint256)
  function localTail(bytes,uint256)
  function encodeHash(bytes,uint256)

solidity_import resultUsesLegacy from "Contracts/SolidityImportSmoke" entry "CalldataBytesHelperModifier.sol"
  using { evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CalldataBytesHelperResultUses
  function check(bytes)
  function decodeWord(bytes,uint256)
  function localTail(bytes,uint256)
  function encodeHash(bytes,uint256)

private def observeResultUses (model : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← model.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle model fn
    {sender := 0, functionSelector := 0, args} Verity.defaultState
  return (r.success, r.revertData, r.returnWords)

-- Helpers taking arguments and returning `bytes calldata` (#2715). Expected values are the
-- solc 0.8.34 results (cancun, runs 200), identical under via-IR and legacy: a malformed
-- head or a slice start past the end reverts empty, a decode of fewer than 32 bytes
-- reverts empty, and indexing an empty result is Panic(0x32).
private def resultUsesCases : List (String × List Nat × (Bool × Option (List UInt8) × List Nat)) :=
  [("check", [32, 3, 0xaabbcc * 2^232], (true, none, [3])),
   ("check", [32, 0], (true, none, [0])),
   ("check", [4096], (false, some [], [])),
   ("check", [32, 5, 0x11 * 2^248], (true, none, [5])),
   ("check", [32, 64, 0x11 * 2^248], (false, some [], [])),
   ("decodeWord", [64, 1, 40, 0x11 * (2^248 - 1) / 255, 0x2222222222222222 * 2^192],
     (true, none, [0x1111111111111111111111111111111111111111111111111111111111111122])),
   ("decodeWord", [64, 9, 40, 0x11 * (2^248 - 1) / 255, 0x2222222222222222 * 2^192],
     (false, some [], [])),
   ("decodeWord", [64, 41, 40, 0x11 * (2^248 - 1) / 255, 0x2222222222222222 * 2^192],
     (false, some [], [])),
   ("localTail", [64, 1, 3, 0x112233 * 2^232], (true, none, [2, 0x22 * 2^248])),
   ("localTail", [64, 3, 3, 0x112233 * 2^232], (false, some (panicBytes 0x32), [])),
   ("localTail", [64, 4, 3, 0x112233 * 2^232], (false, some [], [])),
   ("encodeHash", [64, 1, 3, 0x112233 * 2^232],
     (true, none, [0xaad655369cabb234494bd5fa08550c1d0cfe364ee4d17c0c43cbddd6df76f8ea])),
   ("encodeHash", [64, 4, 3, 0x112233 * 2^232], (false, some [], []))]

#guard resultUsesCases.all fun (name, args, expected) =>
  observeResultUses resultUsesIR.model name args == some expected
#guard resultUsesCases.all fun (name, args, expected) =>
  observeResultUses resultUsesLegacy.model name args == some expected

#guard (Compiler.CompilationModel.compile resultUsesIR.model
  (List.range resultUsesIR.model.functions.length) .cancun).isOk
#guard (Compiler.CompilationModel.compile resultUsesLegacy.model
  (List.range resultUsesLegacy.model.functions.length) .cancun).isOk

end SolidityImportSmoke.CalldataBytesHelperModifierChecks
