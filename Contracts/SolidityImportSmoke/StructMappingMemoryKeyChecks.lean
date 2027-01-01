import Compiler.SolidityImport.Import
import Compiler.Codegen

namespace SolidityImportSmoke.StructMappingMemoryKeyChecks

solidity_import ir from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture function change(uint256) function fail() function read()

solidity_import leg from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture function change(uint256) function fail() function read()

example := ir.covered
example := leg.covered
#guard ir.report.functions.all (·.denoteCovered) && leg.report.functions.all (·.denoteCovered)
#guard (Compiler.CompilationModel.compile ir.model [1, 2, 3] .osaka).isOk
#guard (Compiler.CompilationModel.compile leg.model [1, 2, 3] .osaka).isOk

/--
error: StructMappingMemoryKeySequence.sol:139:95: UnaryOperation: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: StructMappingMemoryKeyRejections.rejAssignInner
k++
-/
#guard_msgs in
solidity_import rejAssignInner from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructMappingMemoryKeyRejections function rejAssignInner(uint256)

/--
error: StructMappingMemoryKeySequence.sol:141:59: FunctionCall: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: StructMappingMemoryKeyRejections.rejWritableLocalOuter
LedgerKeyLib.packedPartial(a, 0, 1, 0)
-/
#guard_msgs in
solidity_import rejWritableLocalOuter from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructMappingMemoryKeyRejections function rejWritableLocalOuter(uint256,address)

end SolidityImportSmoke.StructMappingMemoryKeyChecks
