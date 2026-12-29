import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulReturndataCopySequenceModel
open Compiler.CompilationModel Denote DenoteByteExternalCalls ByteExternalCall
open Compiler.CompilationModel.SolidityImport.CallResponderMocks
open Compiler.CompilationModel.SolidityImport.StaticOracleMocks

solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulReturndataCopySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulReturndataCopyFixture
  function scratchPrefixedDelegateRevert(address,bytes)
  function freePtrPrefixedDelegateRevert(address,bytes)
  function freePtrBumpedRevert(address,bytes,uint8)
  function windowRevert(address,bytes,uint256,uint256,bool)
  function conditionalRevert(address,bytes,bool)
  function copyBumpFirstDirect(address,bytes)
  function copyBumpFirstTemp(address,bytes)
  function copyTempAligned(address,bytes)
  function readState()

#guard imported.report.functions.all (·.denoteCovered)
def model : CompilationModel := imported.model
def oracle : DenoteOracle := SolidityImport.Differential.oracle

/-- Stateless responder mirroring `EchoSliceResponder` for `call`, `staticcall`, `delegatecall`. -/
def respondEcho (accounts : List Nat) (r : Request) (w : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if r.value != 0 then .revert [] []
  else if accounts.contains r.target then
    let s := calldataWord r.calldata 0
    let d := (List.range (calldataWord r.calldata 64)).map fun i => UInt8.ofNat ((s + i) % 256)
    if calldataWord r.calldata 32 != 0 then .revert d [] else .success w d []
  else .success w [] []

private theorem respondEcho_valid (accounts : List Nat) (r : Request) (w : Verity.ContractState) :
    Response.valid r w (respondEcho accounts r w) := by
  unfold respondEcho; split; · simp [Response.valid]
  · split; · (split <;> simp [Response.valid])
    · simp [Response.valid]

private def oobHalts (n src len : Nat) (scratch : Bool) : Bool :=
  let args := [0xaa, 160, src, len, if scratch then 1 else 0, 96, 1, 0, n]
  let tx : DenoteTransaction := { sender := 1, thisAddress := 2, functionSelector := 0x25bd0764, args }
  let adv : Adversary _ _ := { respond := respondEcho [0xaa], valid := respondEcho_valid [0xaa] }
  match model.functions.find? (·.name == "windowRevert") with
  | some fn => match bindExternalParams 0 fn.bindingParams args with
      | some bs => match execStmtList oracle (effectiveFields model)
            { world := withTransactionContext Verity.defaultState tx, bindings := bs, byteCallGas := some 1000000, byteCallAdversary := some adv }
            fn.body with | .revert => true | _ => false
      | none => false
  | none => false

#guard [(0,0,1),(0,1,0),(65,32,34),(16,0,2^256-1),(16,2^256-1,1),(16,2^256-1,0)].all fun (n,s,l) => oobHalts n s l false && oobHalts n s l true

def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let cfg ← input.getObjVal? "byteCallEnvironment"
  if (← cfg.getObjValAs? String "program") != "echo-slice-responder-v1" then
    return ← SolidityImport.CallResponderMocks.configure input
  let natOf (j : Lean.Json) := j.getStr? >>= fun s => match s.toNat? with | some n => .ok n | none => .error "bad nat"
  let caller ← natOf (← input.getObjVal? "account")
  let accounts ← (cfg.getObjVal? "accounts" >>= (·.getArr?)) >>= (·.toList.mapM natOf)
  let empty ← (cfg.getObjVal? "emptyAccounts" >>= (·.getArr?)) >>= (·.toList.mapM natOf)
  let ok (r : Request) (w : Verity.ContractState) := (r.kind == .call || r.kind == .staticcall || r.kind == .delegatecall) && r.value == 0 &&
    r.target != w.thisAddress.val && !reservedPrecompile r.target && r.target != caller &&
    (empty.contains r.target || (accounts.contains r.target && calldataWord r.calldata 64 ≤ 256))
  pure { gas := some (← natOf (← cfg.getObjVal? "gas")), adversary := some { accepts := ok, respond := respondEcho accounts, valid := respondEcho_valid accounts } }
end SolidityImportSmoke.YulReturndataCopySequenceModel

def main (args : List String) : IO UInt32 := do
  let m := SolidityImportSmoke.YulReturndataCopySequenceModel.model
  match args with
  | ["compile", selFile, out] =>
      let sels ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile selFile) >>= (·.getArr?)) >>=
        (·.toList.mapM (·.getNat?)))
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled
        (← IO.ofExcept (Compiler.CompilationModel.compile m sels .osaka)))); return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run m
        SolidityImportSmoke.YulReturndataCopySequenceModel.oracle args
        (configure := SolidityImportSmoke.YulReturndataCopySequenceModel.configure)
