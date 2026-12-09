import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Checks for the payable `fallback()` root (`FallbackRoot.sol`) selected explicitly by its
declaration kind: the fallback and the ordinary `named(uint256)` root, the fallback's payability
and body shape, and `compileRoot` on both.

The import is inlined so a stale generated model cannot pass, and so the mutation campaign can
rebuild this file against a mutated importer. -/
namespace SolidityImportSmoke.FallbackRootChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_import imported from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot
  function named(uint256)
  function fallback()

private def model : CompilationModel := imported.model

private def rootNames : List String := model.functions.map (·.name)
#guard ["named", "fallback"].all rootNames.contains
#guard !rootNames.contains ""

-- The fallback is a payable root: the flag comes from the declaration's `stateMutability`.
#guard match model.functions.find? (·.name == "fallback") with
  | some fn => fn.isPayable && fn.params.isEmpty && fn.returns.isEmpty
  | none => false

-- The ordinary function is not payable and keeps its one parameter.
#guard match model.functions.find? (·.name == "named") with
  | some fn => !fn.isPayable && fn.params.length == 1
  | none => false

-- The fallback ends in the byte-exact raw-slice return of both scratch words.
#guard match model.functions.find? (·.name == "fallback") with
  | some fn =>
      fn.body.any fun s => match s with
        | .ecm mod _ => mod.byteTransport == some .returnRawMemory
        | _ => false
  | none => false

-- The fallback compiles through the real compile entry: it is dispatched by kind, so the compiler
-- expects an empty selector list and `compileRoot` must pass one.
#guard match model.functions.find? (·.name == "fallback") with
  | some fn => (Compiler.CompilationModel.SolidityImport.Differential.compileRoot model fn).isOk
  | none => false

-- The ordinary root still compiles with its placeholder selector.
#guard match model.functions.find? (·.name == "named") with
  | some fn => (Compiler.CompilationModel.SolidityImport.Differential.compileRoot model fn).isOk
  | none => false

end SolidityImportSmoke.FallbackRootChecks
