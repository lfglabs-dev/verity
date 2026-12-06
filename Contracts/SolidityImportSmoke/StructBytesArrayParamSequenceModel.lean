import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructBytesArrayParamSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructBytesArrayParamSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture
  function change(uint256)
  function fail()
  function read()
  function count(«Node[]»)
  function countMemory(«Node[]»)
  function digestAll(«Node[]»)
  function digestAllMemory(«Node[]»)
  function nodeAt(«Node[]»,uint256)
  function nodeAtMemory(«Node[]»,uint256)
  function afterHead(uint256,bytes,«Node[]»)
  function weights(«Label[]»)
  function weightsMemory(«Label[]»)
  function payloadAt(«Node[]»,uint256)
  function payloadAtMemory(«Node[]»,uint256)
  function encodedAt(«Node[]»,uint256)
  function byteAt(«Node[]»,uint256,uint256)
  function storePayload(«Node[]»,uint256)
  function storedPayloadHash()
  function recordFromMemory(«Node[]»,uint256)
  function nodeAtLocal(«Node[]»,uint256)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructBytesArrayParamSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructBytesArrayParamSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructBytesArrayParamSequenceModel.model SolidityImportSmoke.StructBytesArrayParamSequenceModel.oracle args
