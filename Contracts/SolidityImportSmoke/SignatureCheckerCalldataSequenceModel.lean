import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.PrecompileResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.SignatureCheckerCalldataSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "SignatureCheckerCalldataSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SignatureCheckerCalldataFixture
  function nonces(address)
  function allowance(address,address)
  function lastDigest()
  function checkNow(address,bytes32,bytes)
  function checkERC1271(address,bytes32,bytes)
  function checkERC1271V50(address,bytes32,bytes)
  function checkERC1271WithDirtyScratch(address,bytes32,bytes)
  function permitBySig(address,address,uint256,bytes)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.SignatureCheckerCalldataSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.SignatureCheckerCalldataSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.SignatureCheckerCalldataSequenceModel.model
        SolidityImportSmoke.SignatureCheckerCalldataSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.PrecompileResponderMocks.configure)
