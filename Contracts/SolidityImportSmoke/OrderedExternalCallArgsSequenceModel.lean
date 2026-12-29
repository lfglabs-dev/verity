import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
import Lean.Data.Json

/-! Differential sequence driver for `OrderedExternalCallArgs.sol` (`OrderedExternalCallArgs`
calling deployed `OrderedPeer` instances). Mirrors `OrderedPeer` in Denote over the peer's
three storage slots (`0 = trace`, `1 = failTag`, `2 = calls`). -/
namespace SolidityImportSmoke.OrderedExternalCallArgsSequenceModel

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.ByteExternalCall
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.CallResponderMocks

solidity_import imported from "Contracts/SolidityImportSmoke" entry "OrderedExternalCallArgs.sol"
  using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract OrderedExternalCallArgs
  function counter()
  function twoExternalArgs(address,uint256,uint256)
  function interleavedStorageAndExternal(address,uint256,uint256)
  function udvtHelperWithExternalArg(address,bool,bytes32)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

private def selOf (sig : String) : Nat :=
  (KeccakEngine.keccak256_selector sig).toNat

private def bytes4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2^24 % 256), UInt8.ofNat (n / 2^16 % 256),
   UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)]

private def selStep : Nat := selOf "step(uint256)"
private def selMakeHandle : Nat := selOf "makeHandle(uint256)"
private def selSelectHandle : Nat := selOf "selectHandle(bool,bytes32,bytes32)"
private def selStepFailed : Nat := selOf "StepFailed(uint256,uint256)"

private def orderedPeerRespond (peers : List Nat) (req : Request)
    (world : Verity.ContractState) : Response Verity.ContractState Verity.StorageKey :=
  if req.value != 0 then .revert [] []
  else if peers.contains req.target then
    if req.kind != .call then .revert [] []
    else
      let slot := fun idx => (world.storageWords (.contractSlot req.target idx)).val
      let touched := [0, 1, 2].map (Verity.StorageKey.contractSlot req.target)
      let sel := (req.calldata.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0
      let curTrace := slot 0
      let failTag := slot 1
      let calls := slot 2
      if sel == selStep then
        let tag := calldataWord req.calldata 4
        if failTag != 0 && tag == failTag then
          .revert (bytes4 selStepFailed ++ Denote.wordBytes tag ++ Denote.wordBytes curTrace) touched
        else
          let nextTrace := (curTrace * 100 + tag) % 2^256
          let nextCalls := (calls + 1) % 2^256
          .success (writeRecorded world req.target [(0, nextTrace), (2, nextCalls)])
            (Denote.wordBytes nextTrace) touched
      else if sel == selMakeHandle then
        let tag := (30 + calldataWord req.calldata 4) % 2^256
        let nextTrace := (curTrace * 100 + tag) % 2^256
        let nextCalls := (calls + 1) % 2^256
        .success (writeRecorded world req.target [(0, nextTrace), (2, nextCalls)])
          (Denote.wordBytes nextTrace) touched
      else if sel == selSelectHandle then
        let cond := calldataWord req.calldata 4
        let a := calldataWord req.calldata 36
        let b := calldataWord req.calldata 68
        let nextTrace := (curTrace * 100 + 40) % 2^256
        let nextCalls := (calls + 1) % 2^256
        .success (writeRecorded world req.target [(0, nextTrace), (2, nextCalls)])
          (Denote.wordBytes (if cond != 0 then a else b)) touched
      else
        .revert [] touched
  else
    .success world [] []

private theorem orderedPeerRespond_valid (peers : List Nat) (req : Request)
    (world : Verity.ContractState) :
    Response.valid req world (orderedPeerRespond peers req world) := by
  by_cases hstatic : req.kind = .staticcall
  · unfold orderedPeerRespond
    by_cases hval : (req.value != 0) = true
    · simp [hval, Response.valid]
    · by_cases hp : req.target ∈ peers
      · simp [hval, hp, hstatic, Response.valid,
          show (Kind.staticcall != Kind.call) = true from rfl]
      · simp [hval, hp, Response.valid]
  · cases orderedPeerRespond peers req world <;> simp [Response.valid, hstatic]

private def parseNatStr (j : Lean.Json) : Except String Nat := do
  let s ← j.getStr?
  match s.toNat? with
  | some n => pure n
  | none => throw s!"expected decimal nat string, got {s}"

def configure (config : Lean.Json) : Except String ByteCallEnvironment := do
  let prog ← (← config.getObjVal? "program").getStr?
  unless prog == "ordered-peer-v1" do
    throw s!"unexpected byteCallEnvironment program {prog}"
  let peers ← (← (← config.getObjVal? "peers").getArr?).toList.mapM parseNatStr
  let gas ← parseNatStr (← config.getObjVal? "gas")
  pure
    { gas := some gas
      adversary := some
        { respond := orderedPeerRespond peers
          valid := orderedPeerRespond_valid peers } }

end SolidityImportSmoke.OrderedExternalCallArgsSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.OrderedExternalCallArgsSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.OrderedExternalCallArgsSequenceModel.model
        SolidityImportSmoke.OrderedExternalCallArgsSequenceModel.oracle args
        (configure := SolidityImportSmoke.OrderedExternalCallArgsSequenceModel.configure)
        (certifiedDispatch :=
          SolidityImportSmoke.OrderedExternalCallArgsSequenceModel.imported.report.certifiedDispatch)
