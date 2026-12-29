import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
Differential sequence driver for contract- and interface-typed `constant`s (#3265).
-/
namespace SolidityImportSmoke.ContractConstantSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "ContractConstantSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ContractConstantFixture
  function allowedDirect(address)
  function allowedLiteral(address)
  function allowedAlias(address)
  function gate(uint256)
  function quoteFolding(uint256,bytes32)
  function quoteReverting(uint256)
  function quoteNoCode(uint256)
  function viaHelper(uint256,bytes32)
  function pick(bool)
  function addresses()
  function isKnown(address)
  function noCodeLength()
  function stored()
  function PUBLISHED()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.ContractConstantSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ContractConstantSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ContractConstantSequenceModel.model
        SolidityImportSmoke.ContractConstantSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
