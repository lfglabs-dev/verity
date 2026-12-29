import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Contracts.SolidityImportSmoke.ScratchLeftoverWords
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Model driver of `check_scratch_output_call.py`. The byte-call environment is
`reentrant-callback-v1` plus the leftover scratch words of the traced frames
(`ScratchLeftoverWords`). -/
namespace SolidityImportSmoke.ScratchOutputCallSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "ScratchOutputCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputCallFixture
  function strictCall(address,uint256,uint256)
  function lenientCall(address,uint256,uint256)
  function resetThenCall(address,uint256,uint256)
  function rawCall(address,uint256,uint256)
  function repeatedCall(address,uint256,uint256)
  function mark(uint256,uint256)
  function refuse(uint256,uint256)
  function read(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.ScratchOutputCallSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ScratchOutputCallSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ScratchOutputCallSequenceModel.model
        SolidityImportSmoke.ScratchOutputCallSequenceModel.oracle args
        (configure := SolidityImportSmoke.ScratchLeftoverWords.configure
          SolidityImportSmoke.ScratchOutputCallSequenceModel.model
          SolidityImportSmoke.ScratchOutputCallSequenceModel.oracle)
