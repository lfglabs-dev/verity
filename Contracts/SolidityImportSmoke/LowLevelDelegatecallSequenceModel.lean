import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.DelegateResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.LowLevelDelegatecallSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "LowLevelDelegatecallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract LowLevelDelegatecallFixture
  function implementation()
  function install()
  function restore()
  function upgradeAndCall(address,bytes)
  function forward(address,bytes)
  function delegated(address,bytes)
  function probe(address,bytes)
  function status(address,bytes)
  function counter()
  function admin()
  function lastWord()
  function lastValue()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.LowLevelDelegatecallSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.LowLevelDelegatecallSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.LowLevelDelegatecallSequenceModel.model
        SolidityImportSmoke.LowLevelDelegatecallSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.DelegateResponderMocks.configure)
