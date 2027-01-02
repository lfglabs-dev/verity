import Compiler.SolidityImport.ReentrantCallResponderMocks

/-! Leftover scratch words for the differential model drivers: `reentrant-callback-v1` plus the
word each EVM frame really held (`ByteExternalCall.Adversary.leftoverWord`), read from its trace by
`check_scratch_output_call.py`. A frame is found by what it was entered with, never by its
transaction alone: block timestamp, selector, calldata size and words, and storage values at entry.
`leftoverConstant` gives one word to every read instead. A frame or occurrence without a word is an
instrumentation error, never zero. -/
namespace SolidityImportSmoke.ScratchLeftoverWords
open Compiler.CompilationModel Compiler.CompilationModel.ByteExternalCall

/-- One traced frame: what identifies its entry, and the word before each of its calls. -/
structure Frame where
  timestamp : Nat
  selector : Nat
  calldataSize : Nat
  args : List Nat
  storage : List (Nat × Nat × Nat)
  words : List Nat

/-- The frame starts from this entry. `thisAddress` storage uses the caller's own keys. -/
def Frame.enters (frame : Frame) (entry : FrameEntry Verity.ContractState) : Bool :=
  let world := entry.world
  frame.timestamp == world.blockTimestamp.val && frame.selector == entry.selector &&
    frame.calldataSize == world.calldataSize.val && frame.args == world.calldata &&
    frame.storage.all fun (owner, slot, value) =>
      let key := if owner == world.thisAddress.val then Verity.StorageKey.slot slot
        else .contractSlot owner slot
      (world.storageWords key).val == value

private def decimal (value : Lean.Json) : Except String Nat := do
  let some n := (← value.getStr?).toNat? | throw "leftover words must be decimal strings"
  return n

private def decimals (value : Lean.Json) : Except String (List Nat) := do
  (← value.getArr?).toList.mapM decimal

private def parseFrame (row : Lean.Json) : Except String Frame := do
  let storage ← (← (← row.getObjVal? "storage").getArr?).toList.mapM fun entry => do
    let [owner, slot, value] ← decimals entry | throw "leftover storage expects three words"
    return (owner, slot, value)
  return {
    timestamp := ← decimal (← row.getObjVal? "timestamp")
    selector := ← decimal (← row.getObjVal? "selector")
    calldataSize := ← decimal (← row.getObjVal? "calldataSize")
    args := ← decimals (← row.getObjVal? "args")
    storage
    words := ← decimals (← row.getObjVal? "words") }

/-- `ReentrantCallResponderMocks.configure` with the leftover words of the configuration. -/
def configure (model : CompilationModel) (oracle : Denote.DenoteOracle) (input : Lean.Json) :
    Except String Denote.ByteCallEnvironment := do
  let base ← SolidityImport.ReentrantCallResponderMocks.configure model oracle input
  let config ← input.getObjVal? "byteCallEnvironment"
  let leftover : FrameEntry Verity.ContractState → Nat → Option Nat ←
    match config.getObjVal? "leftoverConstant" with
    | .ok word => do
        let word ← decimal word
        pure fun _ _ => some word
    | .error _ => do
        let frames ← (← (← config.getObjVal? "leftoverFrames").getArr?).toList.mapM parseFrame
        pure fun entry index => (frames.find? (·.enters entry)).bind (·.words[index]?)
  return { base with adversary := base.adversary.map ({ · with leftoverWord := leftover }) }

end SolidityImportSmoke.ScratchLeftoverWords
