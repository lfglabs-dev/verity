import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Checks for the byte-exact terminal `return(offset, size)` (`ByteExactReturn.sol`): the frame
ends with exactly the bytes of the slice, at any length, and the ordinary word return and revert
are unchanged.

The import is inlined rather than imported from a `Model` module, so the mutation campaign can
rebuild this file against a mutated importer instead of a stale olean. -/
namespace SolidityImportSmoke.ByteExactReturnChecks

open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport

solidity_import imported from "Contracts/SolidityImportSmoke" entry "ByteExactReturn.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ByteExactReturn
  function slice()
  function whole()
  function empty()
  function across()
  function fail()

private def model : CompilationModel := imported.model

private def rootNames : List String := model.functions.map (·.name)
#guard ["slice", "whole", "empty", "across", "fail"].all rootNames.contains

/-- The closed raw-slice return is the transport each slice root ends with. -/
private def endsWithRawReturn (name : String) : Bool :=
  match model.functions.find? (·.name == name) with
  | some fn =>
      fn.body.any fun s => match s with
        | .ecm mod _ => mod.byteTransport == some .returnRawMemory
        | _ => false
  | none => false

#guard endsWithRawReturn "slice"
#guard endsWithRawReturn "empty"
#guard endsWithRawReturn "across"

/-! ## Direct Denote execution -/

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111

private def noByteCalls : Denote.ByteCallEnvironment :=
  { gas := some 30000000, adversary := none }

private def runAt (name : String) : Option (Bool × List UInt8) :=
  match model.functions.find? (·.name == name) with
  | none => none
  | some fn =>
      let tx : Denote.DenoteTransaction :=
        { sender := user, thisAddress := self, blockTimestamp := 100,
          functionSelector := 0x12345678, args := [] }
      let initial := Transactions.beginTransaction (Denote.withTransactionContext Verity.defaultState tx)
      match Denote.bindExternalParams 0 fn.bindingParams [] with
      | none => some (false, [])
      | some bindings =>
          match Transactions.executeBody SolidityImport.Differential.oracle
              (Denote.effectiveFields model) initial bindings fn.body model.errors noByteCalls with
          | .ok r => some (r.success, r.data)
          | .error _ => none

-- `return(1, 3)` over a word starting `ff 00 a5 00 fe` sends exactly `00 a5 00`.
#guard runAt "slice" == some (true, [0x00, 0xa5, 0x00])

-- The ordinary word return still sends all 32 bytes.
#guard runAt "whole" ==
  some (true, [0xff, 0x00, 0xa5, 0x00, 0xfe] ++ List.replicate 27 0x00)

-- Zero length is an empty success, not the surrounding bytes.
#guard runAt "empty" == some (true, [])

-- A slice crossing two initialized words takes two bytes of each.
#guard runAt "across" == some (true, [0x11, 0x11, 0x22, 0x22])

-- The revert control keeps its custom-error payload.
#guard match runAt "fail" with
  | some (false, bytes) => bytes.length == 36 && bytes.take 4 == [0x63, 0xa2, 0xa8, 0x1f]
  | _ => false

/-! ## The dynamic range `(64, sub(returndatasize(), 64))`

The Yul idiom subtracts 64 from `returndatasize()`; below 64 that wraps to a huge size. The
transport is exercised here directly on a frame whose last returndata has length 63, 64 and 65. -/

private def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

private def stateWith (returndata : List UInt8) (byte64 : UInt8) : DenoteState :=
  let world := (Verity.defaultState.copyPhysicalMemory (rawPhysicalByte [byte64]) 64 0 1)
  { world := { world with rawReturndata := some returndata }, bindings := [] }

private def sliceRange : List Expr := [.literal 64, .sub .returndataSize (.literal 64)]

-- `63 - 64` wraps: a nonempty range far past the bound is an exceptional halt, not an empty success.
#guard match executeByteReturnRawMemory oracle [] (stateWith (List.replicate 63 0x11) 0xab)
    Compiler.ECM.SolidityReturnRawMemory.module sliceRange with
  | .ok (.revertWithData []) => true
  | _ => false

-- `64 - 64` is a zero length: a successful empty return.
#guard match executeByteReturnRawMemory oracle [] (stateWith (List.replicate 64 0x11) 0xab)
    Compiler.ECM.SolidityReturnRawMemory.module sliceRange with
  | .ok (.stop st) => st.observedReturnBytes = some [] && st.observedStop = false
  | _ => false

-- `65 - 64` is one byte, read at offset 64.
#guard match executeByteReturnRawMemory oracle [] (stateWith (List.replicate 65 0x11) 0xab)
    Compiler.ECM.SolidityReturnRawMemory.module sliceRange with
  | .ok (.stop st) => st.observedReturnBytes = some [0xab]
  | _ => false

-- A zero size succeeds at the maximum offset, reading nothing.
#guard match executeByteReturnRawMemory oracle [] (stateWith [] 0x00)
    Compiler.ECM.SolidityReturnRawMemory.module [.literal (2 ^ 256 - 1), .literal 0] with
  | .ok (.stop st) => st.observedReturnBytes = some []
  | _ => false

end SolidityImportSmoke.ByteExactReturnChecks
