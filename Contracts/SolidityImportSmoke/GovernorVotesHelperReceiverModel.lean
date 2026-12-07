import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
Differential sequence driver for issue #2838: `GovernorVotes` / `GovernorVotesQuorumFraction`
helper-returned interface calls (`token().getPastVotes(...)`, `token().getPastTotalSupply(...)`).
-/
namespace SolidityImportSmoke.GovernorVotesHelperReceiverModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract GovernorVotesHelperReceiver
  function setStorageToken(address)
  function setQuorumNumerator(uint256)
  function token()
  function storageToken()
  function getVotes(address,uint256)
  function getStorageVotes(address,uint256)
  function quorum(uint256)
  function storageQuorum(uint256)
  function checkedVotesOrder(bool,address,uint256)
  function checkedStorageVotesOrder(bool,address,uint256)
  function checkedPairOrder(bool,uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.GovernorVotesHelperReceiverModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.GovernorVotesHelperReceiverModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.GovernorVotesHelperReceiverModel.model
        SolidityImportSmoke.GovernorVotesHelperReceiverModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
