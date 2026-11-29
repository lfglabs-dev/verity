import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.CalldataBytesWrappedOffsetSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "CalldataBytesWrappedOffsetSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture
  function change(uint256)
  function fail()
  function read()
  function elementHash(«bytes[]»,uint256)
  function elementLocal(«bytes[]»,uint256)
  function elementAssign(«bytes[]»,uint256)
  function elementMemoryArg(«bytes[]»,uint256)
  function elementCalldataArg(«bytes[]»,uint256)
  function elementHelperReturn(«bytes[]»,uint256)
  function elementSliceHash(«bytes[]»,uint256)
  function elementSliceLocalHash(«bytes[]»,uint256)
  function elementSliceHelperHash(«bytes[]»,uint256)
  function elementTernaryHash(«bytes[]»,uint256)
  function elementTernaryMemoryArg(«bytes[]»,uint256)
  function elementSliceMemoryArg(«bytes[]»,uint256)
  function elementSliceCalldataArg(«bytes[]»,uint256)
  function elementStringArg(«bytes[]»,uint256)
  function elementMixedPacked(«bytes[]»,uint256)
  function elementPacked(«bytes[]»,uint256)
  function elementEncoded(«bytes[]»,uint256)
  function elementLength(«bytes[]»,uint256)
  function elementStore(«bytes[]»,uint256)
  function elementEmit(«bytes[]»,uint256)
  function orderElement(«bytes[]»,uint256,uint256)
  function orderSlice(«bytes[]»,uint256,uint256)
  function orderTernary(«bytes[]»,uint256,uint256)
  function orderString(«bytes[]»,uint256,uint256)
  function orderRelay(«bytes[]»,uint256,uint256)
  function orderMember(Box,uint256)
  function memberHash(Box)
  function memberReturn(Box)
  function memberLocal(Box)
  function memberMemoryArg(Box)
  function memberCalldataArg(Box)
  function memberPacked(Box)
  function labelHash(Box)
  function labelLocal(Box)
  function labelMemoryArg(Box)
  function labelBytesArg(Box)
  function nestedHash(Outer)
  function rootHash(bytes)
  function rootReturn(bytes)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CalldataBytesWrappedOffsetSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CalldataBytesWrappedOffsetSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.CalldataBytesWrappedOffsetSequenceModel.model SolidityImportSmoke.CalldataBytesWrappedOffsetSequenceModel.oracle args
