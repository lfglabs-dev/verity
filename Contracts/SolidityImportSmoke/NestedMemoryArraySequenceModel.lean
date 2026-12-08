import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.NestedMemoryArraySequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "NestedMemoryArraySequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract NestedMemoryArrayFixture
  function addVec(«uint256[][]»,«uint256[][]»)
  function echoU256(«uint256[][]»)
  function mutateFirst(«uint256[][]»)
  function helperNamedReturn(uint256)
  function helperUnnamedBranch(«uint256[][]»,«uint256[][]»,bool)
  function helperAliasCheck(«uint256[][]»)
  function helperMultiReturn(uint256,uint256)
  function aliasedRowsReturn(uint256,uint256)
  function defaultNamedReturn()
  function echoU8(«uint8[][]»)
  function echoBool(«bool[][]»)
  function echoInt16(«int16[][]»)
  function echoBytes4(«bytes4[][]»)
  function oobRead(«uint256[][]»,uint256,uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.NestedMemoryArraySequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.NestedMemoryArraySequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.NestedMemoryArraySequenceModel.model
        SolidityImportSmoke.NestedMemoryArraySequenceModel.oracle args
