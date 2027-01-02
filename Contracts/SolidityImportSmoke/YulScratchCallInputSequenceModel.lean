import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
namespace SolidityImportSmoke.YulScratchCallInputSequenceModel
open Compiler.CompilationModel Denote DenoteByteExternalCalls ByteExternalCall
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulScratchCallInputSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulScratchCallInputFixture
  function staticFive(address,bytes32,bytes32,bytes32,uint256,uint256)
  function staticSlice(address,uint256,bytes32,bytes32)
  function callFour(address,uint256,uint256,uint256,uint256)
  function delegateFive(bytes4,uint256,uint256,uint256,uint256,uint256)
  function echoFive(bytes32,bytes32,bytes32,uint256,uint256)
  function recordFive(uint256,uint256,uint256,uint256,uint256)
  function read()
def model : CompilationModel := imported.model
def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let cfg ← input.getObjVal? "byteCallEnvironment"
  if (← cfg.getObjValAs? String "program") == "identity-precompile-v1" then
    let some gas := (← cfg.getObjValAs? String "gas").toNat? | throw "invalid gas"
    let base := staticAdversary fun req _ => (true, req.calldata, [])
    return { gas := some gas, adversary := some { base with
      accepts := fun req _ => req.kind == .staticcall && req.value == 0 && req.target == 4 } }
  SolidityImport.CallResponderMocks.configure input
end SolidityImportSmoke.YulScratchCallInputSequenceModel
def main : List String → IO UInt32
  | ["compile", sel, out] => do
      let raw ← IO.FS.readFile sel
      let xs ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let c ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.YulScratchCallInputSequenceModel.model xs .osaka)
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled c)); return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulScratchCallInputSequenceModel.model Compiler.CompilationModel.SolidityImport.Differential.oracle args
      (configure := SolidityImportSmoke.YulScratchCallInputSequenceModel.configure)
