import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Verity.Core.Model.DenoteRawDispatch

namespace SolidityImportSmoke.PaddedCalldataInputChecks
open Compiler.CompilationModel Denote SolidityImport ByteExternalCall

solidity_import imported from "Contracts/SolidityImportSmoke" entry "PaddedCalldataInput.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PaddedCalldataInput

private def body := (imported.model.functions.find? (·.name == "fallback")).map (·.body)

-- The adversary checks the whole call argument, including ABI header, physical bytes and
-- padding. Also inspect the *unsent* part of the pad and the first untouched byte.
private def responder (data : List UInt8) (ok : Bool) (ret : List UInt8) :
    Adversary Verity.ContractState Verity.StorageKey where
  accepts r w :=
    let payload := [0x12, 0x34, 0x56, 0x78] ++ ([3, 5, 7, 128, data.length].flatMap wordBytes) ++
      data ++ List.replicate ((32 - data.length % 32) % 32) 0
    r.kind == .call && r.target == 5 && r.value == 7 && r.calldata == payload &&
      (w.physicalByte (164 + data.length + 31)).val == 0 &&
      (w.physicalByte (164 + data.length + 32)).val == 0xcc
  respond _ w := if ok then .success w ret [] else .revert ret []
  valid _ _ := by cases ok <;> simp [Response.valid]

private def observed (frame : Option (List UInt8)) (n : Nat)
    (adv : Option (Adversary Verity.ContractState Verity.StorageKey)) : Option (Bool × List UInt8) := do
  let stmts ← body
  let world := (Verity.defaultState.writePhysicalMemoryByte (164 + n + 31) 0xaa
    ).writePhysicalMemoryByte (164 + n + 32) 0xcc
  let world := { world with sender := 5, thisAddress := 3, msgValue := 7, selfBalance := 7 }
  let st : DenoteState :=
    { world, bindings := [], rawCalldata := frame, byteCallGas := some 100000, byteCallAdversary := adv }
  match execStmtList Differential.oracle [] st stmts with
  | .stop final => return (true, ← final.observedReturnBytes)
  | .revertWithData bs => return (false, bs)
  | _ => none

private def run (data : List UInt8) (ok : Bool) (ret : List UInt8) :=
  observed (some (data ++ List.replicate 64 0xee)) data.length (some (responder data ok ret))

#guard run [] true (List.replicate 64 0xff) == some (true, [])
#guard run [0xa1, 0, 0xb2] true (List.replicate 64 0xff ++ [0, 0x42]) == some (true, [0, 0x42])
#guard run (List.replicate 32 0xba) false [0xde, 0, 0xad] == some (false, [0xde, 0, 0xad])
#guard run [] true [1] == some (false, [])
-- A missing call oracle would produce an instrumentation failure if the call were reached.
#guard observed (some (List.replicate 63 0xaa)) 0 none == some (false, [])
#guard observed (some []) 0 none == some (false, [])
#guard observed none 0 none == none

-- Raw transaction value: `denoteRawWithWorld` credits `msg.value` to the executing account before
-- the body runs and rolls it back with the frame on any revert. The adversary observes the
-- forwarded value, so a call only succeeds when the credit actually happened.
private def rawResponder (value : Nat) (ok : Bool) (ret : List UInt8) :
    Adversary Verity.ContractState Verity.StorageKey where
  accepts r _ := r.kind == .call && r.target == 5 && r.value == value
  respond _ w := if ok then .success w ret [] else .revert ret []
  valid _ _ := by cases ok <;> simp [Response.valid]

private def rawDispatch : SourceDispatch :=
  { entries := [], fallback := imported.model.functions.find? (fun fn => fn.name == "fallback") }

private def rawTx (value : Nat) : DenoteTransaction :=
  { sender := 5, msgValue := value, thisAddress := 3, blockTimestamp := 0, blockNumber := 1
    chainId := 0, blobBaseFee := 0, txOrigin := 5, functionSelector := 0, args := [] }

private def rawOutcome (selfBal value : Nat) (ok : Bool) (ret : List UInt8) :
    Option (Bool × Nat × Nat × Option (List UInt8)) :=
  let bytes := [0xa1, 0, 0xb2] ++ List.replicate 64 0xee
  let base : Verity.ContractState :=
    { Verity.defaultState with sender := 5, thisAddress := 3, selfBalance := selfBal }
  -- The account world carries the same balance as `selfBalance`, as a credited transaction frame does.
  let world : Verity.ContractState :=
    { base with
      accountWorld := Verity.Core.AccountWorld.write base.accountWorld base.thisAddress
        { (base.accountWorld base.thisAddress) with balance := selfBal } }
  match denoteRawWithWorld Differential.oracle imported.model rawDispatch bytes (rawTx value) world
      (byteCalls := { adversary := some (rawResponder value ok ret), gas := some 100000 }) with
  | .ok (result, finalWorld) =>
      some (result.success, finalWorld.selfBalance.val,
        (finalWorld.accountWorld finalWorld.thisAddress).balance.val, result.revertData)
  | .error _ => none

-- A 7-wei forwarding call from a zero balance runs (the credit is visible to the callee) and
-- leaves both caller balances at zero, because the value went out with the call.
#guard rawOutcome 0 7 true (List.replicate 64 0xff) == some (true, 0, 0, none)
-- An outer revert restores the frame it entered: 0 stays 0 and 10 stays 10, in both balances.
#guard rawOutcome 0 7 false [0xde, 0, 0xad] == some (false, 0, 0, some [0xde, 0, 0xad])
#guard rawOutcome 10 10 false [0xde, 0, 0xad] == some (false, 10, 10, some [0xde, 0, 0xad])
-- A credit past `2^256` fails closed instead of wrapping.
#guard rawOutcome (2 ^ 256 - 1) 7 true [] == none
-- The callee succeeds, but its short (< 64-byte) return makes the outer frame revert: the incoming
-- 7-wei credit and every callee effect roll back to the frame it entered (0 → 0, 10 → 10 in both
-- balances).
#guard rawOutcome 0 7 true [1] == some (false, 0, 0, some [])
#guard rawOutcome 10 7 true [1] == some (false, 10, 10, some [])

-- Exercise the maximum extent without allocating a multi-gigabyte frame.
open Compiler.ECM.PaddedCalldataInput in
#guard ((window? (rangeLimit - 132)).map (·.writtenEnd)) == some rangeLimit &&
  (window? (rangeLimit - 131)).isNone && (window? (2^256 - 1)).isNone

end SolidityImportSmoke.PaddedCalldataInputChecks
