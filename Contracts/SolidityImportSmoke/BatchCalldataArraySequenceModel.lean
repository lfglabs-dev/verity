import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.BatchCalldataArraySequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayFixture
  function setBaseDelay(uint256)
  function digestBatch(address[],uint256[],bytes[],bytes32,bytes32)
  function digestPayloads(bytes[])
  function digestMixed(uint256,bytes,bytes[],uint256[])
  function digestPair(bytes[],bytes32,bytes[])
  function delayOf(address,bytes)
  function weigh(uint256[],uint256[])
  function queueBatch(address[],uint256[],bytes[],bytes32,bytes32,uint256)
  function runBatch(address[],uint256[],bytes[],bytes32,bytes32)
  function announce(address[],bytes[],uint256)
  function announceReversed(address[],bytes[],uint256)
  function stateOf(bytes32)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.BatchCalldataArraySequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.BatchCalldataArraySequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.BatchCalldataArraySequenceModel.model
        SolidityImportSmoke.BatchCalldataArraySequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
