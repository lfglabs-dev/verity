import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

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

-- Exercise the maximum extent without allocating a multi-gigabyte frame.
open Compiler.ECM.PaddedCalldataInput in
#guard ((window? (rangeLimit - 132)).map (·.writtenEnd)) == some rangeLimit &&
  (window? (rangeLimit - 131)).isNone && (window? (2^256 - 1)).isNone

end SolidityImportSmoke.PaddedCalldataInputChecks
