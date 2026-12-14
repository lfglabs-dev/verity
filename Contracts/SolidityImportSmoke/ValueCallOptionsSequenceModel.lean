import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.ValueCallOptionsSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsFixture
  function wrap(address)
  function wrapFor(address,uint256)
  function wrapOrder(address,uint256,uint256)
  function wrapNamed(address,uint256,uint256)
  function wrapReordered(address,uint256,uint256)
  function wrapPositional(address,uint256,uint256)
  function relay(address,bytes)
  function relayFrom(address,uint256,bytes)
  function relayTwice(address,address,uint256,bytes)
  function transfer(address,uint256)
  function transferStatus(address,uint256)
  function transferData(address,uint256,bytes)
  function forward(address,uint256,bytes)
  function forwardNamed(address,uint256,bytes)
  function hashed(address,uint256,bytes)
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.ValueCallOptionsSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ValueCallOptionsSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ValueCallOptionsSequenceModel.model
        SolidityImportSmoke.ValueCallOptionsSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
