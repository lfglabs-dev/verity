import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel

/-! Regression check for multi-line `import {Sym} from\n "path";` directives (`MultilineImport.sol`):
`collectSources` must collect imported sources whose quoted path appears on a continuation line. -/
namespace SolidityImportSmoke.MultilineImportChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import imported from "Contracts/SolidityImportSmoke" entry "MultilineImport.sol"
  using solc0828Legacy
  contract MultilineImport

#guard imported.model.functions.any (·.name == "bump")
#guard imported.model.functions.all fun fn =>
  (Differential.compileRoot imported.model fn).isOk

end SolidityImportSmoke.MultilineImportChecks
