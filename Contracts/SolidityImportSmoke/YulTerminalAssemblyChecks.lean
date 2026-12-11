import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke, kernel coverage (`denoteCovered = true`), and located `#guard_msgs` fail-closed
rejection boundaries for terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`).
-/
namespace SolidityImportSmoke.YulTerminalAssemblyChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import termIr from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssembly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyFixture
  function verifyLike(bytes32, bytes32, bytes)
  function revertBounded(uint256)

example := termIr.covered

#guard termIr.report.functions.all (·.denoteCovered)
#guard termIr.model.functions.any (fun f => f.isInternal && f.name == "__yul_verifyLike_hashPair")

/--
error: YulTerminalAssemblyRejections.sol:8:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory offset must have a static bound
closure: YulTerminalAssemblyRejections.unboundedMstore
mstore(off, v)
-/
#guard_msgs in
solidity_import rejUnbounded from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function unboundedMstore(uint256, uint256)

/--
error: YulTerminalAssemblyRejections.sol:15:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory range may reach 4128, beyond 4096
closure: YulTerminalAssemblyRejections.beyondLimitMstore
mstore(0x1000, v)
-/
#guard_msgs in
solidity_import rejBeyondLimit from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function beyondLimitMstore(uint256)

/--
error: YulTerminalAssemblyRejections.sol:22:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory range may reach 4112, beyond 4096
closure: YulTerminalAssemblyRejections.beyondLimitMstore8
mstore8(0x0ff0, v)
-/
#guard_msgs in
solidity_import rejBeyondLimitMstore8 from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function beyondLimitMstore8(uint256)

/--
error: YulTerminalAssemblyRejections.sol:30:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly return size must be a whole number of words
closure: YulTerminalAssemblyRejections.unalignedReturn
return(0, 17)
-/
#guard_msgs in
solidity_import rejUnalignedReturn from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function unalignedReturn(uint256)

end SolidityImportSmoke.YulTerminalAssemblyChecks
