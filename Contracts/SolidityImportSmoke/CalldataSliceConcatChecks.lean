import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.CalldataSliceConcatSequenceModel

namespace SolidityImportSmoke.CalldataSliceConcatChecks
open Compiler.CompilationModel

-- `bytes.concat` takes calldata slices (the A/B/C campaign is `check_calldata_slice_concat.py`), and
-- every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.CalldataSliceConcatSequenceModel.model
  (List.range SolidityImportSmoke.CalldataSliceConcatSequenceModel.model.functions.length)
  .osaka).isOk

-- A bound that changes state.
/--
error: CalldataSliceConcatRejections.sol:14:40: FunctionCall: [solidity-import:unsupported] stateful or assignment calldata slice start index is unsupported
closure: CalldataSliceConcatRejections.boundCalls
_bump()
-/
#guard_msgs in
solidity_import boundCallsIR from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatRejections
  function boundCalls(bytes)

-- The same through the legacy pipeline.
/--
error: CalldataSliceConcatRejections.sol:14:40: FunctionCall: [solidity-import:unsupported] stateful or assignment calldata slice start index is unsupported
closure: CalldataSliceConcatRejections.boundCalls
_bump()
-/
#guard_msgs in
solidity_import boundCallsLegacy from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatRejections
  function boundCalls(bytes)

-- A bound that assigns a variable another argument reads.
/--
error: CalldataSliceConcatRejections.sol:18:29: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceConcatRejections.boundAssigns
b[i++:]
-/
#guard_msgs in
solidity_import boundAssigns from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatRejections
  function boundAssigns(bytes,uint256)

-- solc's free memory pointer after the result is not the model's.
/--
error: CalldataSliceConcatRejections.sol:24:18: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: CalldataSliceConcatRejections.freePointer
mload(0x40)
-/
#guard_msgs in
solidity_import freePointerIR from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatRejections
  function freePointer(bytes)

-- The same through the legacy pipeline.
/--
error: CalldataSliceConcatRejections.sol:24:18: YulFunctionCall: [solidity-import:unsupported] inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root
closure: CalldataSliceConcatRejections.freePointer
mload(0x40)
-/
#guard_msgs in
solidity_import freePointerLegacy from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatRejections
  function freePointer(bytes)

end SolidityImportSmoke.CalldataSliceConcatChecks
