import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.InterfaceMultiReturnAndReceiverLegacyModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "InterfaceMultiReturnAndReceiver.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceMultiReturnAndReceiver
  function configure(address,uint256,address,address)
  function readStatusDecl(address)
  function readStatusAssign(address)
  function readStatusDirect(address)
  function readStatusElided(address)
  function readStatusDiscarded(address)
  function readQuote(address,uint256)
  function probeViaHelper(uint256,uint256)
  function probeViaFactory(address,uint256,uint256)
  function probeViaState(uint256)
  function probeViaConditional(bool,uint256,uint256)
  function statusViaHelper(uint256)
  function readCheckedQuote(address,uint256,uint256)
  function readCheckedQuoteViaHelper(uint256,uint256,uint256)
  function readTierStatus(address,uint256)
  function readTierStatusDestructured(address,uint256)
  function readTierStatusViaHelper(uint256,uint256)
  function readNamedQuote(address,uint256,uint256,address)
  function probeNamedViaHelper(uint256,uint256,uint256,address)
  function selectStatusDirect(bool,address)
  function selectStatusAssign(bool,address,address)
  function selectStatusStructAssign(bool,address,address)
  function selectStatusElided(bool,address,address)
  function selectCheckedQuoteOrder(uint256,uint256,uint256,uint256,uint256,uint256,uint256)
  function readSignedStatus(address)
  function readSignedElided(address)
  function readTaggedValue(address)
  function readTaggedDiscarded(address)
  function readTierValue(address)
  function readTierElided(address)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.InterfaceMultiReturnAndReceiverLegacyModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.InterfaceMultiReturnAndReceiverLegacyModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.InterfaceMultiReturnAndReceiverLegacyModel.model
        SolidityImportSmoke.InterfaceMultiReturnAndReceiverLegacyModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
