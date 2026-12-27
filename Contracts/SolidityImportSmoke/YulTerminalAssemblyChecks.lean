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
  function nestedHalt(uint256)

example := termIr.covered

#guard termIr.report.functions.all (·.denoteCovered)
#guard termIr.model.functions.any (fun f => f.isInternal && f.name == "__yul_verifyLike_hashPair")

/-- Success, returned words and returned raw bytes of `nestedHalt(x)`. -/
def nestedHaltAt (x : Nat) : Option (Bool × List Nat × Option (List UInt8)) := do
  let fn ← termIr.model.functions.find? (·.name == "nestedHalt")
  let result := Denote.denoteFunction Differential.oracle termIr.model fn
    { sender := 0, functionSelector := 0, args := [x] } Verity.defaultState
  return (result.success, result.returnWords, result.returnData)

-- Below ten the root returns; from ten on a helper two frames down returns for it.
#guard nestedHaltAt 4 == some (true, [4, 7], none)
#guard nestedHaltAt 10 ==
  some (true, [], some (List.replicate 31 0 ++ [10] ++ List.replicate 31 0 ++ [11]))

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
error: YulTerminalAssemblyRejections.sol:30:13: YulExpressionStatement: [solidity-import:unsupported] unsupported Yul expression statement return (unsupported statement InlineAssembly)
closure: YulTerminalAssemblyRejections.unalignedReturn
return(0, 0x51)
-/
#guard_msgs in
solidity_import rejUnalignedReturn from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function unalignedReturn(uint256)

end SolidityImportSmoke.YulTerminalAssemblyChecks
