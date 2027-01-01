import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Transactions
import Contracts.SolidityImportSmoke.OrderedExternalCallArgsSequenceModel
import Verity.Core.Model.DenoteRawDispatch
import Compiler.CompilationModel

/-! Regression checks for version-gated ordered positional scalar arguments of direct
internal/library helper calls containing plain typed external interface calls
(`OrderedExternalCallArgs.sol`):
1. Whole-contract import and `CertifiedDispatch` on verified pinned releases (`0.8.28` and
   `0.8.34`, both legacy and via-IR).
2. Fail-closed refusal on an unverified pinned release (`0.8.26`, both legacy and via-IR).
3. Non-commuting callee trace ordering (`11` then `22` yields `1122`, not `2211`), first-arg
   vs second-arg revert payloads (`StepFailed(11, 0)` vs `StepFailed(22, 11)`) with rollback,
   interleaved storage capture (`counter == 1` between arg 0 and arg 2), and UDVT library helper
   ordering (`makeHandle(0)` before `selectHandle`). -/
namespace SolidityImportSmoke.OrderedExternalCallArgsChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.ByteExternalCall
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0828ViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834Legacy where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834ViaIR where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0826LegacySurvey where
  solc := "0.8.26+commit.8a97fa7a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"
  collectUnsupported := true

solidity_profile solc0826ViaIRSurvey where
  solc := "0.8.26+commit.8a97fa7a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"
  collectUnsupported := true

solidity_import whole0828Legacy from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0828Legacy
  contract OrderedExternalCallArgs

solidity_import whole0828ViaIR from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0828ViaIR
  contract OrderedExternalCallArgs

solidity_import whole0834Legacy from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0834Legacy
  contract OrderedExternalCallArgs

solidity_import whole0834ViaIR from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0834ViaIR
  contract OrderedExternalCallArgs

solidity_import unverified0826Legacy from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0826LegacySurvey
  contract OrderedExternalCallArgs

solidity_import unverified0826ViaIR from "Contracts/SolidityImportSmoke"
  entry "OrderedExternalCallArgs.sol"
  using solc0826ViaIRSurvey
  contract OrderedExternalCallArgs

-- Verified releases certify cleanly under both legacy and via-IR.
#guard whole0828Legacy.report.certifiedDispatch.isSome
#guard whole0828ViaIR.report.certifiedDispatch.isSome
#guard whole0834Legacy.report.certifiedDispatch.isSome
#guard whole0834ViaIR.report.certifiedDispatch.isSome
#guard whole0828Legacy.report.certifiedDispatch.map (·.ordinary.length) == some 4
#guard whole0828ViaIR.report.certifiedDispatch == whole0828Legacy.report.certifiedDispatch
#guard whole0834Legacy.report.certifiedDispatch == whole0828Legacy.report.certifiedDispatch
#guard whole0834ViaIR.report.certifiedDispatch == whole0828Legacy.report.certifiedDispatch

#guard (match whole0828Legacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch whole0828Legacy.model cert).isOk
        | none => false)
#guard (match whole0828ViaIR.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch whole0828ViaIR.model cert).isOk
        | none => false)
#guard whole0828Legacy.model.functions.all fun fn =>
  (Differential.compileRoot whole0828Legacy.model fn).isOk
#guard whole0834ViaIR.model.functions.all fun fn =>
  (Differential.compileRoot whole0834ViaIR.model fn).isOk

-- Unverified `solc 0.8.26` fails closed on all three external-call-argument roots.
private def rejectedExternalArgRoots (r : ImportReport) : Nat :=
  (r.functions.filter fun st =>
    st.unsupported.any fun u =>
      u.reason == "stateful helper call arguments require explicit evaluation-order support").length

#guard rejectedExternalArgRoots unverified0826Legacy.report == 3
#guard rejectedExternalArgRoots unverified0826ViaIR.report == 3

-- Non-commuting stateful responder mirroring `OrderedPeer` (slot 0 = trace, slot 1 = failTag).
private def selOf (sig : String) : Nat :=
  (KeccakEngine.keccak256_selector sig).toNat

private def bytes4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2^24 % 256), UInt8.ofNat (n / 2^16 % 256),
   UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)]

private def word (n : Nat) : List UInt8 := Denote.wordBytes n

private def readWord (bs : List UInt8) (off : Nat) : Nat :=
  ((bs.drop off).take 32).foldl (fun acc b => acc * 256 + b.toNat) 0

private def peerAddr : Nat := 0x1234
private def selStep : Nat := selOf "step(uint256)"
private def selMakeHandle : Nat := selOf "makeHandle(uint256)"
private def selSelectHandle : Nat := selOf "selectHandle(bool,bytes32,bytes32)"
private def selStepFailed : Nat := selOf "StepFailed(uint256,uint256)"

private def stepFailedBytes (tag seenTrace : Nat) : List UInt8 :=
  bytes4 selStepFailed ++ word tag ++ word seenTrace

private def peerRespond (failTag : Nat) (req : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if req.kind != .call || req.target != peerAddr then .revert [] []
  else
    let sel := (req.calldata.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0
    let traceKey := Verity.StorageKey.contractSlot peerAddr 0
    let curTrace := (world.storageWords traceKey).val
    if sel == selStep then
      let tag := readWord req.calldata 4
      if failTag != 0 && tag == failTag then
        .revert (stepFailedBytes tag curTrace) [traceKey]
      else
        let nextTrace := curTrace * 100 + tag
        let nextWorld := world.withStorageWords fun k =>
          if k == traceKey then Verity.Core.Uint256.ofNat nextTrace else world.storageWords k
        .success nextWorld (word nextTrace) [traceKey]
    else if sel == selMakeHandle then
      let tag := 30 + readWord req.calldata 4
      let nextTrace := curTrace * 100 + tag
      let nextWorld := world.withStorageWords fun k =>
        if k == traceKey then Verity.Core.Uint256.ofNat nextTrace else world.storageWords k
      .success nextWorld (word nextTrace) [traceKey]
    else if sel == selSelectHandle then
      let cond := readWord req.calldata 4
      let a := readWord req.calldata 36
      let b := readWord req.calldata 68
      let nextTrace := curTrace * 100 + 40
      let nextWorld := world.withStorageWords fun k =>
        if k == traceKey then Verity.Core.Uint256.ofNat nextTrace else world.storageWords k
      .success nextWorld (word (if cond != 0 then a else b)) [traceKey]
    else
      .revert [] []

private theorem peerRespond_valid (failTag : Nat) (req : Request) (world : Verity.ContractState) :
    Response.valid req world (peerRespond failTag req world) := by
  by_cases hstatic : req.kind = .staticcall
  · unfold peerRespond
    simp [hstatic, Response.valid, show (Kind.staticcall != Kind.call) = true from rfl]
  · cases peerRespond failTag req world <;> simp [Response.valid, hstatic]

private def peerEnv (failTag : Nat := 0) : ByteCallEnvironment :=
  { gas := some 1000000
    adversary := some
      { respond := peerRespond failTag
        valid := peerRespond_valid failTag } }

private def observe (model : CompilationModel) (fnName : String) (args : List Nat)
    (failTag : Nat := 0) : Option (Bool × List UInt8 × Nat × Nat) := do
  let fn ← model.functions.find? (·.name == fnName)
  let tx : DenoteTransaction := { sender := 0x5e, thisAddress := 0x100, functionSelector := 0, args }
  let world := (withTransactionContext Verity.defaultState tx).writeAccount
    (Verity.Core.Address.ofNat peerAddr) { code := [0x00] }
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody Differential.oracle (effectiveFields model) world bindings fn.body
      model.errors (peerEnv failTag) with
  | .ok r =>
      let counterAfter := (r.world.storageWords (.slot 0)).val
      let peerTraceAfter := (r.world.storageWords (.contractSlot peerAddr 0)).val
      some (r.success, r.data, counterAfter, peerTraceAfter)
  | .error _ => none

-- Non-commuting order: `step(11)` then `step(22)` -> `trace = 1122`, return `11 * 10000 + 1122 = 111122`.
#guard observe whole0828Legacy.model "twoExternalArgs" [peerAddr, 11, 22]
  == some (true, word 111122, 0, 1122)
#guard observe whole0828ViaIR.model "twoExternalArgs" [peerAddr, 11, 22]
  == some (true, word 111122, 0, 1122)
#guard observe whole0834Legacy.model "twoExternalArgs" [peerAddr, 11, 22]
  == some (true, word 111122, 0, 1122)
#guard observe whole0834ViaIR.model "twoExternalArgs" [peerAddr, 11, 22]
  == some (true, word 111122, 0, 1122)

-- First-arg revert: `step(11)` fails with `seenTrace = 0`; second arg never runs.
#guard observe whole0828Legacy.model "twoExternalArgs" [peerAddr, 11, 22] 11
  == some (false, stepFailedBytes 11 0, 0, 0)

-- Second-arg revert: `step(11)` ran first (`seenTrace = 11`), then `step(22)` reverts with
-- `StepFailed(22, 11)` and the transaction rolls back `peer.trace` to 0.
#guard observe whole0828Legacy.model "twoExternalArgs" [peerAddr, 11, 22] 22
  == some (false, stepFailedBytes 22 11, 0, 0)

-- Interleaved storage read: arg 0 bumps `counter` to 1 and produces `trace = 1`; middle arg reads
-- `counter = 1`; arg 2 bumps `counter` to 2 and produces `trace = 102` -> `1001102`.
#guard observe whole0828Legacy.model "interleavedStorageAndExternal" [peerAddr, 1, 2]
  == some (true, word 1001102, 2, 102)
#guard observe whole0828ViaIR.model "interleavedStorageAndExternal" [peerAddr, 1, 2]
  == some (true, word 1001102, 2, 102)

-- UDVT scalar helper: `HandleOps.zero` appends `30` (`Handle(30)`), then `HandleOps.pick` appends
-- `40` (`trace = 3040`), returning `0x55` when `flag = 1` and `30` when `flag = 0`.
#guard observe whole0828Legacy.model "udvtHelperWithExternalArg" [peerAddr, 1, 0x55]
  == some (true, word 0x55, 0, 3040)
#guard observe whole0828Legacy.model "udvtHelperWithExternalArg" [peerAddr, 0, 0x55]
  == some (true, word 30, 0, 3040)

-- End-to-end check of `OrderedExternalCallArgsSequenceModel.configure` + `SequenceRunner.execute`
-- on the exact JSON payload shape emitted by `scripts/solidity_differential/denote.py`.
private def runnerSmokePayload : Lean.Json :=
  let selTwo := selOf "twoExternalArgs(address,uint256,uint256)"
  Lean.Json.mkObj
    [ ("account", Lean.toJson "256")
    , ("storage", Lean.Json.arr #[])
    , ("externalStorage", Lean.Json.arr #[
        Lean.Json.arr #[Lean.toJson "4097", Lean.toJson "1", Lean.toJson "0"],
        Lean.Json.arr #[Lean.toJson "4098", Lean.toJson "1", Lean.toJson "11"],
        Lean.Json.arr #[Lean.toJson "4099", Lean.toJson "1", Lean.toJson "22"] ])
    , ("byteCallEnvironment", Lean.Json.mkObj
        [ ("program", Lean.toJson "ordered-peer-v1")
        , ("peers", Lean.Json.arr #[Lean.toJson "4097", Lean.toJson "4098", Lean.toJson "4099"])
        , ("gas", Lean.toJson "1000000") ])
    , ("accountCode", Lean.Json.arr #[
        Lean.Json.arr #[Lean.toJson "4097", Lean.toJson "0x00"],
        Lean.Json.arr #[Lean.toJson "4098", Lean.toJson "0x00"],
        Lean.Json.arr #[Lean.toJson "4099", Lean.toJson "0x00"] ])
    , ("transactions", Lean.Json.arr #[
        Lean.Json.mkObj
          [ ("id", Lean.toJson "0"), ("function", Lean.toJson "twoExternalArgs")
          , ("args", Lean.Json.arr #[Lean.toJson "4097", Lean.toJson "11", Lean.toJson "22"])
          , ("sender", Lean.toJson "1"), ("target", Lean.toJson "256"), ("value", Lean.toJson "0")
          , ("timestamp", Lean.toJson "1000"), ("blockNumber", Lean.toJson "5")
          , ("observe", Lean.Json.arr #[]), ("selector", Lean.toJson (toString selTwo)) ],
        Lean.Json.mkObj
          [ ("id", Lean.toJson "1"), ("function", Lean.toJson "twoExternalArgs")
          , ("args", Lean.Json.arr #[Lean.toJson "4098", Lean.toJson "11", Lean.toJson "22"])
          , ("sender", Lean.toJson "1"), ("target", Lean.toJson "256"), ("value", Lean.toJson "0")
          , ("timestamp", Lean.toJson "1001"), ("blockNumber", Lean.toJson "6")
          , ("observe", Lean.Json.arr #[]), ("selector", Lean.toJson (toString selTwo)) ],
        Lean.Json.mkObj
          [ ("id", Lean.toJson "2"), ("function", Lean.toJson "twoExternalArgs")
          , ("args", Lean.Json.arr #[Lean.toJson "4099", Lean.toJson "11", Lean.toJson "22"])
          , ("sender", Lean.toJson "1"), ("target", Lean.toJson "256"), ("value", Lean.toJson "0")
          , ("timestamp", Lean.toJson "1002"), ("blockNumber", Lean.toJson "7")
          , ("observe", Lean.Json.arr #[]), ("selector", Lean.toJson (toString selTwo)) ] ]) ]

private def runnerSmokeSummary : Except String (List (String × String)) := do
  let env ← OrderedExternalCallArgsSequenceModel.configure runnerSmokePayload
  let out ← SequenceRunner.execute
    OrderedExternalCallArgsSequenceModel.model
    OrderedExternalCallArgsSequenceModel.oracle
    runnerSmokePayload env
  let arr ← out.getArr?
  arr.toList.mapM fun row => do
    let st ← row.getObjValAs? String "status"
    let dt ← row.getObjValAs? String "data"
    pure (st, dt)

#guard runnerSmokeSummary.toOption == some
  [ ("ok", "0x000000000000000000000000000000000000000000000000000000000001b212")
  , ("revert", "0xd99b752d" ++
      "000000000000000000000000000000000000000000000000000000000000000b" ++
      "0000000000000000000000000000000000000000000000000000000000000000")
  , ("revert", "0xd99b752d" ++
      "0000000000000000000000000000000000000000000000000000000000000016" ++
      "000000000000000000000000000000000000000000000000000000000000000b") ]

end SolidityImportSmoke.OrderedExternalCallArgsChecks
