import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel

namespace SolidityImportSmoke.CalldataSliceSelectorArgChecks
open Compiler.CompilationModel

-- `bytesN(<calldata bytes slice>)` arguments of typed external calls are imported (the
-- A/C campaign is `check_calldata_slice_selector_arg.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model
  (List.range SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model.functions.length)
  .osaka).isOk

-- Outside an ordered argument list (`abi.encodePacked`) the slice conversion keeps the
-- rejection: its range check is not placed relative to the sibling arguments there.
/--
error: CalldataSliceSelectorArgSequence.sol:113:40: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.packed
msg.data[start:]
-/
#guard_msgs in
solidity_import packed from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function packed(uint256)

-- A slice of a helper call result keeps the rejection: the helper (and its modifiers) would
-- run inside the argument.
/--
error: CalldataSliceSelectorArgSequence.sol:117:78: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.helperBase
_msgData()[start:]
-/
#guard_msgs in
solidity_import helperBase from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function helperBase(address,uint256)

end SolidityImportSmoke.CalldataSliceSelectorArgChecks
