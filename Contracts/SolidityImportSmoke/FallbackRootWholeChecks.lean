import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Whole-contract discovery of `FallbackRoot.sol`: no `function` clauses, so the effective
dispatch surface is imported — the ordinary function and the payable fallback, with the fallback
root named by its dispatch kind and mixed dispatch compiling with the named selector plus the
fallback as the default branch. -/
namespace SolidityImportSmoke.FallbackRootWholeChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_import whole from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot

private def wholeModel : CompilationModel := whole.model

private def wholeNames : List String := wholeModel.functions.map (·.name)

-- Discovery names the fallback root by its dispatch kind, never by the empty source name.
#guard ["named", "fallback"].all wholeNames.contains
#guard !wholeNames.contains ""

#guard match wholeModel.functions.find? (·.name == "fallback") with
  | some fn => fn.isPayable && fn.params.isEmpty && fn.returns.isEmpty
  | none => false

#guard match wholeModel.functions.find? (·.name == "named") with
  | some fn => !fn.isPayable && fn.params.length == 1
  | none => false

-- The fallback compiles with no selector (`compileRoot`) and mixed dispatch compiles with the
-- named function's real selector `named(uint256) == 0x80812f27` and the fallback as the default.
#guard match wholeModel.functions.find? (·.name == "fallback") with
  | some fn => (Compiler.CompilationModel.SolidityImport.Differential.compileRoot wholeModel fn).isOk
  | none => false

#guard (Compiler.CompilationModel.compile wholeModel [0x80812f27] .osaka).isOk

end SolidityImportSmoke.FallbackRootWholeChecks
