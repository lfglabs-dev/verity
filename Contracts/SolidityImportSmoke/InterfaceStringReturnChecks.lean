import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.InterfaceStringReturnSequenceModel

namespace SolidityImportSmoke.InterfaceStringReturnChecks
open Compiler.CompilationModel

-- Typed external `view` calls returning `string` / `bytes` inside encoding builtins are imported (the A/C campaign is `check_interface_string_return.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.InterfaceStringReturnSequenceModel.model
  (List.range SolidityImportSmoke.InterfaceStringReturnSequenceModel.model.functions.length)
  .osaka).isOk

-- A `string` result outside an encoding builtin's argument list keeps the rejection.
/--
error: InterfaceStringReturnSequence.sol:104:27: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: InterfaceStringReturnUnsupported.localResult
IStringSource(source).name
-/
#guard_msgs in
solidity_import localCall from "Contracts/SolidityImportSmoke" entry "InterfaceStringReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceStringReturnUnsupported
  function localResult()

end SolidityImportSmoke.InterfaceStringReturnChecks
