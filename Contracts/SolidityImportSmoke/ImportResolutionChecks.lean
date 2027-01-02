import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
How the importer finds a contract's sources (#3265), on the actual importer, both pipelines.
Each fixture's expected `value()` is what solc 0.8.34 gave on Anvil, legacy and via-IR, for the
files `forge build` (forge 1.5.0) compiled from the same project (read from its metadata). Every
candidate file returns a different number, so the value shows which files were used.

* `remapping-fixtures/import-forms/`: every import form solc accepts, among them a path on the
  line after `from`, comments between the tokens, `* as`, a unit alias, single quotes and a
  string escape. The word import in comments, a string, an identifier and inline assembly
  names files that do not exist. Imports are read from solc's own parse of each file.
* `remapping-fixtures/context-remappings/`: written context remappings. `@dep/` is
  `vendor/dep2/` in `src/`, `vendor/dep3/` in `src/sub/` (the longest context wins),
  `vendor/b/dep/` in `vendor/` (a unit reached through a remapping takes the contexts of its
  remapped name), and a relative import inside a remapped unit stays relative to it.
* `remapping-fixtures/import-parse-error/`: an imported file solc cannot parse fails with solc's
  located message.
-/
namespace SolidityImportSmoke.ImportResolutionChecks
open Compiler.CompilationModel

solidity_import formsIr from "Contracts/SolidityImportSmoke/remapping-fixtures/import-forms"
  entry "src/Entry.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract Entry
  function value()

solidity_import formsLegacy from "Contracts/SolidityImportSmoke/remapping-fixtures/import-forms"
  entry "src/Entry.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract Entry
  function value()

solidity_import contextIr from "Contracts/SolidityImportSmoke/remapping-fixtures/context-remappings"
  entry "src/Entry.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract Entry
  function value()

solidity_import contextLegacy from "Contracts/SolidityImportSmoke/remapping-fixtures/context-remappings"
  entry "src/Entry.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract Entry
  function value()

private def has (text needle : String) : Bool := (text.splitOn needle).length > 1

private def returns (model : CompilationModel) (n : Nat) : Bool :=
  match model.functions.find? (·.name == "value") with
  | some f =>
    let r := Denote.denoteFunction SolidityImport.Differential.oracle model f
      { sender := 1, functionSelector := 0, args := [] } Verity.defaultState
    r.success && (r.returnWords == [n] || (r.returnWords.isEmpty && r.returnValue == some n))
  | none => false

#guard returns formsIr.model 54323
#guard returns formsLegacy.model 54323
#guard returns contextIr.model 21110
#guard returns contextLegacy.model 21110

-- solc gets the context remappings as written, in order.
#guard has contextIr.report.settingsJson
  "\"remappings\":[\"@dep/=vendor/dep/\",\"src/:@dep/=vendor/dep2/\",\"vendor/:@dep/=vendor/b/dep/\",\"src/sub/:@dep/=vendor/dep3/\"]"
#guard contextIr.report.remappingScan == "none"

/--
error: solc: ParserError: Expected import path.
 --> src/Broken.sol:4:16:
  |
4 | import {A} from;
  |                ^
-/
#guard_msgs in
solidity_import parseError from "Contracts/SolidityImportSmoke/remapping-fixtures/import-parse-error"
  entry "src/Entry.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract Entry
  function value()

end SolidityImportSmoke.ImportResolutionChecks
