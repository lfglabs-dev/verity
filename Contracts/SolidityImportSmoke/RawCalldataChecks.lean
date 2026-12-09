import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Direct Denote checks for the raw-calldata frame (`withRawFrame`): the transaction's own bytes
drive `calldatasize()` and `calldataload`, and the imported payable `fallback()` of
`FallbackRoot.sol` returns the two scratch words the A3c2 plan tabulates.

These are model-level checks of the frame representation, not a differential campaign: the source
EVM, traced runner and compiled-model routes are A3c2's runner work. -/
namespace SolidityImportSmoke.RawCalldataChecks

open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport

solidity_import whole from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot

private def model : CompilationModel := whole.model

/-- Run the imported fallback body on an exact raw payload and return the frame's exact bytes. -/
private def runRaw (bytes : List UInt8) : Option (List UInt8) :=
  match model.functions.find? (·.name == "fallback") with
  | none => none
  | some fn =>
      let state : DenoteState := withRawFrame { world := Verity.defaultState, bindings := [] } bytes
      match execStmtList SolidityImport.Differential.oracle (effectiveFields model) state fn.body with
      | .stop st => st.observedReturnBytes
      | _ => none

private def word (n : Nat) : List UInt8 := Denote.wordBytes n

-- `W(calldatasize()) ‖ W(first four bytes, right-aligned)` for the plan's inputs.
#guard runRaw [] == some (word 0 ++ word 0)
#guard runRaw [0x80] == some (word 1 ++ word 0x80000000)
#guard runRaw [0x80, 0x81] == some (word 2 ++ word 0x80810000)
#guard runRaw [0x80, 0x81, 0x2f] == some (word 3 ++ word 0x80812f00)
#guard runRaw [0xaa, 0xbb, 0xcc, 0xdd] == some (word 4 ++ word 0xaabbccdd)
#guard runRaw [0xaa, 0xbb, 0xcc, 0xdd, 0xab] == some (word 5 ++ word 0xaabbccdd)

-- The fifth byte is visible to a load at offset 1: `aabbccddab` and `aabbccddcd` differ there and
-- nowhere else the size/prefix fixture can see.
#guard rawCalldataloadWord [0xaa, 0xbb, 0xcc, 0xdd, 0xab] 1 / 2 ^ 224 == 0xbbccddab
#guard rawCalldataloadWord [0xaa, 0xbb, 0xcc, 0xdd, 0xcd] 1 / 2 ^ 224 == 0xbbccddcd

-- A load past the end is zero-filled, and the length is the physical one.
#guard rawCalldataloadWord [0xaa] 4 == 0
#guard (withRawFrame { world := Verity.defaultState, bindings := [] } [0xaa, 0xbb]).world.calldataSize.val == 2

-- Below four bytes there is no selector; at four or more the selector word is the prefix.
#guard (withRawFrame { world := Verity.defaultState, bindings := [] } [0x80, 0x81, 0x2f]).selector == 0
#guard (withRawFrame { world := Verity.defaultState, bindings := [] }
  [0x80, 0x81, 0x2f, 0x27]).selector == 0x80812f27

end SolidityImportSmoke.RawCalldataChecks
