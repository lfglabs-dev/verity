import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "ScalarArrayStructAndArrayStaticCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScalarArrayStructAndArrayStaticCallFixture
  function constructAndPass(uint256,uint256,address)
  function namedReturn(uint256,uint256,address)
  function fallthroughReturn(uint256,uint256,address)
  function boxesReturn(uint256,uint256,address)
  function uintArrayStruct(uint256,uint256)
  function uintNamedReturn(uint256,uint256)
  function readDirect(address,address)
  function readBytes4(address,address)
  function readSummary(address,address)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallSequenceModel.model
        SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
