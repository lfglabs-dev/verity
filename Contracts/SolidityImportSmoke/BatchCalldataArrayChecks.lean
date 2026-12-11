import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.BatchCalldataArraySequenceModel

namespace SolidityImportSmoke.BatchCalldataArrayChecks
open Compiler.CompilationModel

-- Root `bytes[] calldata` arrays used as values are imported (the A/C campaign is `check_batch_calldata_array.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.BatchCalldataArraySequenceModel.model
  (List.range SolidityImportSmoke.BatchCalldataArraySequenceModel.model.functions.length)
  .osaka).isOk

-- A storage `string` beside a `bytes[] calldata` encoding argument: solc reads it while encoding.
/--
error: BatchCalldataArraySequence.sol:153:47: Identifier: [solidity-import:unsupported] storage ABI encoding argument beside a calldata bytes[] argument is unsupported
closure: BatchCalldataArrayUnsupported.storageSibling
label
-/
#guard_msgs in
solidity_import storageSibling from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function storageSibling(«bytes[]»)

-- A conjunction of length tests over memory arrays keeps the loop-condition rejection.
/--
error: BatchCalldataArraySequence.sol:158:29: BinaryOperation: [solidity-import:unsupported] a for loop condition must be counter < bound
closure: BatchCalldataArrayUnsupported.memoryBound
i < a.length && i < b.length
-/
#guard_msgs in
solidity_import memoryBound from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function memoryBound(«uint256[]», «uint256[]»)

end SolidityImportSmoke.BatchCalldataArrayChecks
