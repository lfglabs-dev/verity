import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulScratchCalldatacopySequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulScratchCalldatacopySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchCalldatacopyFixture
  function hashEnvelope(bytes,address,Mode,bytes32,uint8,bool,uint256)
  function hashForwarded(bytes)
  function hashOverlap(bytes,bytes32)
  function hashPatched(bytes,bytes32)
  function hashPairAndBranch(bool,bytes,bytes)
  function hashStringMemSafe(string,bytes,bytes32)
  function fail()
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
example := imported.covered
#guard imported.report.functions.all (·.denoteCovered)
end SolidityImportSmoke.YulScratchCalldatacopySequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulScratchCalldatacopySequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.YulScratchCalldatacopySequenceModel.model
        SolidityImportSmoke.YulScratchCalldatacopySequenceModel.oracle args
