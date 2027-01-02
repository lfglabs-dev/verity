import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.MixedStructParamsSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "MixedStructParamsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract MixedStructParamsFixture
  function change(uint256)
  function fail()
  function read()
  function dynamicFirst(Send,Fee)
  function staticFirst(Route,Send)
  function readsOneMember(Route,Send)
  function readsBackwards(Tagged,Batch)
  function memoryDynamicFirst(Batch,Route)
  function memoryStaticFirst(Route,Batch)
  function staticCalldataDynamicMemory(Route,Send)
  function staticMemoryDynamicCalldata(Send,Tagged)
  function between(Route,Send,Tagged)
  function several(Tagged,Send,Route,Outer,uint8)
  function besideOthers(uint8,Fee,bytes,Send,«uint16[]»,string)
  function besideArrays(Tagged,«Item[]»,«uint16[2]»,Route,«uint64[]»)
  function toHelper(Send,Route)
  function inPlaceDynamicFirst(Batch,Route)
  function inPlaceStaticFirst(Route,Batch)
  function inPlaceBeforeArray(Route,Fee,«uint16[]»,Send)
  function inPlaceBeforeBytes(Route,bytes)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.MixedStructParamsSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.MixedStructParamsSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.MixedStructParamsSequenceModel.model SolidityImportSmoke.MixedStructParamsSequenceModel.oracle args
