import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Contracts.SolidityImportSmoke.ScratchLeftoverWords
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Model driver of `check_scratch_output_call.py --batch`. The byte-call environment is
`reentrant-callback-v1` plus the leftover scratch words of the traced frames
(`ScratchLeftoverWords`). -/
namespace SolidityImportSmoke.ScratchOutputBatchSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "ScratchOutputBatchSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputBatchFixture
  function setPending(uint256)
  function clearHits()
  function probe(address)
  function expectKey(address,uint256)
  function multicall(«bytes[]»)
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.ScratchOutputBatchSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ScratchOutputBatchSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ScratchOutputBatchSequenceModel.model
        SolidityImportSmoke.ScratchOutputBatchSequenceModel.oracle args
        (configure := SolidityImportSmoke.ScratchLeftoverWords.configure
          SolidityImportSmoke.ScratchOutputBatchSequenceModel.model
          SolidityImportSmoke.ScratchOutputBatchSequenceModel.oracle)
