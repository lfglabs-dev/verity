import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.ModelResponders
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
import Compiler.Keccak.Sponge

namespace SolidityImportSmoke.SelfDelegateBatchSequenceModel
open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport

solidity_import imported from "Contracts/SolidityImportSmoke" entry "SelfDelegateBatchSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SelfDelegateBatchFixture
  function setEngine(address)
  function deposit(address,uint256)
  function borrow(«SelfDelegateBatchFixture.BorrowSpec»)
  function failEmpty()
  function failString()
  function executeBatch(«bytes[]»)
  function dispatchRaw(bytes)
  function readAccount(address)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

private def selOnAction : Nat :=
  (KeccakEngine.keccak256_selector "onAction(address,uint256)").toNat

private def selIsSolvent : Nat :=
  (KeccakEngine.keccak256_selector "isSolvent(address,uint256,uint256)").toNat

private def errEngineRejected : List UInt8 :=
  (KeccakEngine.keccak256_str "EngineRejected(uint256)").data.toList.take 4

private def engineRespond (engineAddr : Nat) (request : Request)
    (world : Verity.ContractState) : Response Verity.ContractState Verity.StorageKey :=
  if request.target != engineAddr || request.value != 0 then
    .exceptional []
  else
    match decodeSubcallPayload request.calldata with
    | none => .revert [] []
    | some (sel, args) =>
        if request.kind == .staticcall && sel == selIsSolvent && args.length == 3 then
          let bal := args[1]!
          let dbt := args[2]!
          .success world (wordBytes (if bal >= dbt then 1 else 0)) []
        else if request.kind == .call && sel == selOnAction && args.length == 2 then
          let delta := args[1]!
          if delta == 999 then
            .revert (errEngineRejected ++ wordBytes delta) []
          else
            let keyCount := Verity.StorageKey.contractSlot engineAddr 0
            let keyDelta := Verity.StorageKey.contractSlot engineAddr 1
            let prev := (world.storageWords keyCount).val
            let nextWorld := world.withStorageWords fun k =>
              if k == keyCount then Verity.Core.Uint256.ofNat ((prev + 1) % 2 ^ 256)
              else if k == keyDelta then Verity.Core.Uint256.ofNat (delta % 2 ^ 256)
              else world.storageWords k
            .success nextWorld [] [keyCount, keyDelta]
        else
          .revert [] []

private def engineAdversary (engineAddr : Nat) :
    Adversary Verity.ContractState Verity.StorageKey where
  respond := engineRespond engineAddr
  valid request world := by
    by_cases hstatic : request.kind = .staticcall
    · simp only [engineRespond, hstatic]
      split
      · simp [Response.valid]
      · split
        · simp [Response.valid]
        · split
          · simp [Response.valid]
          · simp [Response.valid, show (Kind.staticcall == Kind.call) = false from rfl]
    · cases engineRespond engineAddr request world <;> simp [Response.valid, hstatic]

def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "self-delegate-batch-engine-v1" do
    throw s!"unsupported byteCallEnvironment program: {program}"
  let gasStr ← (← config.getObjVal? "gas").getStr?
  let some gas := gasStr.toNat? | throw "expected decimal gas"
  let engStr ← (← config.getObjVal? "engine").getStr?
  let some engineAddr := engStr.toNat? | throw "expected decimal engine address"
  return { gas := some gas, adversary := some (engineAdversary engineAddr) }

end SolidityImportSmoke.SelfDelegateBatchSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.SelfDelegateBatchSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.SelfDelegateBatchSequenceModel.model
        SolidityImportSmoke.SelfDelegateBatchSequenceModel.oracle args
        (configure := SolidityImportSmoke.SelfDelegateBatchSequenceModel.configure)
