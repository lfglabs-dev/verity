import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.BoolBytesCallSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallFixture
  function setup(address,address)
  function fund()
  function executeAction(address,uint256,bytes,«uint64[]»)
  function relayPositional(address,uint256,bytes)
  function relayReordered(address,uint256,bytes)
  function relayDataOnly(address,bytes)
  function relayFlagOnly(address,uint256,bytes)
  function relayTwice(address,address,bytes)
  function rawPair(address,bytes)
  function rawPairView(address,bytes)
  function payReordered(address,uint256,uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.BoolBytesCallSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.BoolBytesCallSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.BoolBytesCallSequenceModel.model
        SolidityImportSmoke.BoolBytesCallSequenceModel.oracle args
