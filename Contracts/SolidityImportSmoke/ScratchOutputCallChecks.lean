import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.SolidityImport.Coverage
import Compiler.SolidityImport.AdversarialEntryPointInvariants
import Verity.Core.Model.BytesObjectMemory
import Verity.Core.Model.DenoteLowLevelCall

/-!
Inline-assembly `call(gas(), target, 0, in, size, 0x00, 0x20)` and `mload(0x00)` in a block that
did not write word `0x00` (`ScratchOutputCallSequence.sol`). A return of fewer than 32 bytes
leaves solc's own bytes at the end of the word. The model binds an arbitrary word
(`ByteExternalCall.Adversary.leftoverWord`), so nothing about those bytes is provable, and the
callee's answer (`respond`) says nothing about them. The checks fix the callee and vary only that
word. Source and compiled EVM parity runs in `check_scratch_output_call.py`.
-/
namespace SolidityImportSmoke.ScratchOutputCallChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.ByteExternalCall
open Verity.Core DenoteMemory

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "ScratchOutputCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputCallFixture
  function strictCall(address,uint256,uint256)
  function lenientCall(address,uint256,uint256)
  function resetThenCall(address,uint256,uint256)
  function rawCall(address,uint256,uint256)
  function repeatedCall(address,uint256,uint256)
  function mark(uint256,uint256)
  function read(uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "ScratchOutputCallSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputCallFixture
  function strictCall(address,uint256,uint256)
  function lenientCall(address,uint256,uint256)

#guard viaIr.report.functions.length == 7
#guard viaIr.report.functions.all (·.denoteCovered)
#guard legacy.report.functions.all (·.denoteCovered)

/-! ## The word is arbitrary, and only bytes the callee did not return depend on it -/

/-- One read, every word: whatever the callee answers, some adversary with the same answers makes
the read bind `word`. In particular the word the compiled `mload(0x00)` reads is allowed, and a
statement about every adversary cannot rely on one value. How the words of several reads and
frames relate is `ScratchOutputBatchChecks.lean`. -/
theorem scratch_leftover_binds_any_word (oracle : Denote.DenoteOracle) (fields : List Field)
    (state : Denote.DenoteState) (resultVar : String)
    (adversary : Adversary Verity.ContractState Verity.StorageKey) (word : Nat)
    (entry : FrameEntry Verity.ContractState) (hentry : state.frameEntry = some entry) :
    ∃ other : Adversary Verity.ContractState Verity.StorageKey,
      other.respond = adversary.respond ∧ other.accepts = adversary.accepts ∧
      Denote.execStmt oracle fields { state with byteCallAdversary := some other }
          (.ecm (Compiler.ECM.YulScratchLeftover.module resultVar) [.literal 0]) =
        .continue { state with
          byteCallAdversary := some other
          bindings := Denote.bindValue state.bindings resultVar (Denote.wordNormalize word)
          externalCallIndex := state.externalCallIndex + 1 } := by
  refine ⟨{ adversary with leftoverWord := fun _ _ => some word }, rfl, rfl, ?_⟩
  rw [execStmt_ecm_scratchLeftover_arm,
    DenoteLowLevelCall.executeByteScratchLeftover_eq oracle fields _ resultVar 0 word _ rfl
      entry (by exact hentry) rfl]

/-- Byte `index` of word `0x00` after the call: a returned byte, else a leftover byte. -/
theorem read_byte_copy_over_leftover (memory : Memory) (leftover : Word) (source : Nat → Byte)
    (copied : Nat) (index : Fin 32) :
    ((memory.writeWord 0 leftover).copyFrom source 0 0 copied).readByte (0 + index.val) =
      if index.val < copied then source index.val else leftover index := by
  split
  · next inside =>
    simpa using InitCodeExecution.copyFrom_readByte_at (memory.writeWord 0 leftover) source
      0 0 copied ⟨index.val, inside⟩
  · next outside =>
    rw [InitCodeExecution.copyFrom_readByte_outside _ _ _ _ _ _ (Or.inr (by omega))]
    exact BytesObjectMemory.writeWord_readByte_at memory 0 leftover index

/-- A return of 32 bytes or more is exact: the leftover word does not reach the read. -/
theorem read_byte_full_copy_leftover_irrelevant (memory : Memory) (first second : Word)
    (source : Nat → Byte) (index : Fin 32) :
    ((memory.writeWord 0 first).copyFrom source 0 0 32).readByte (0 + index.val) =
      ((memory.writeWord 0 second).copyFrom source 0 0 32).readByte (0 + index.val) := by
  rw [read_byte_copy_over_leftover, read_byte_copy_over_leftover, ite_eq_left index.isLt,
    ite_eq_left index.isLt]

/-! ## Imported blocks in Denote -/

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111
private def callee : Nat := 0x7a11
private def noCode : Nat := 0x99

private def world0 : Verity.ContractState :=
  { Verity.defaultState with
    accountWorld := Verity.Core.AccountWorld.write Verity.Core.AccountWorld.empty
      (Verity.Core.Address.ofNat callee) { code := [0] } }

private abbrev Answer :=
  Request → Verity.ContractState → Response Verity.ContractState Verity.StorageKey

/-- A callee answering `CALL` with `answer`, with `leftover i` before the `i`-th call. -/
private def env (answer : Answer) (leftover : Nat → Option Nat) : Denote.ByteCallEnvironment :=
  { gas := some 30000000
    adversary := some
      { respond := fun request world =>
          if request.kind = .call then answer request world else .success world [] []
        valid := by
          intro request world
          by_cases h : request.kind = .call
          · simp only [h, ite_true]
            cases answer request world <;> simp [Response.valid, h]
          · simp [h, Response.valid]
        leftoverWord := fun _ index => leftover index } }

private def frame (model : CompilationModel) (name : String) (args : List Nat)
    (world : Verity.ContractState) (calls : Denote.ByteCallEnvironment) :
    Except String Transactions.FrameResult := do
  let some fn := model.functions.find? (·.name == name) | throw s!"missing function {name}"
  let tx : Denote.DenoteTransaction :=
    { sender := user, txOrigin := user, thisAddress := self, functionSelector := 0, args }
  let initial := Transactions.beginTransaction (Denote.withTransactionContext world tx)
  let some bindings := Denote.bindExternalParams 0 fn.bindingParams args | throw "abi"
  Transactions.executeBody Differential.oracle (Denote.effectiveFields model) initial bindings
    fn.body model.errors calls

private def returning (bytes : List UInt8) : Answer := fun _ world => .success world bytes []
private def zeros (length : Nat) : List UInt8 := List.replicate length 0

/-- Success flag and data of a root called with key 5 and amount 7. -/
private def outcome (model : CompilationModel) (name : String) (target : Nat) (answer : Answer)
    (leftover : Nat → Option Nat) : Option (Bool × List UInt8) :=
  match frame model name [target, 5, 7] world0 (env answer leftover) with
  | .ok r => some (r.success, r.data)
  | .error _ => none

private def strict (answer : Answer) (word : Nat) : Option Bool :=
  (outcome viaIr.model "strictCall" callee answer fun _ => some word).map (·.1)

private def raw (answer : Answer) (word : Nat) : Option (Bool × List UInt8) :=
  outcome viaIr.model "rawCall" callee answer fun _ => some word

private def words (values : List Nat) : Option (Bool × List UInt8) :=
  some (true, values.flatMap Denote.wordBytes)

/-- Two unlike leftover words: one ends in `…01`, the other does not. -/
private def one : Nat := 1
private def junk : Nat := 0xaabb * 2 ^ 240 + 0xccdd

-- Complete returns are exact, whatever was left in the word: `true`, `false`, another word, and
-- the same with trailing bytes.
#guard [one, junk].all fun w => strict (returning (Denote.wordBytes 1)) w == some true
#guard [one, junk].all fun w => strict (returning (Denote.wordBytes 0)) w == some false
#guard [one, junk].all fun w => strict (returning (Denote.wordBytes 2)) w == some false
#guard [one, junk].all fun w => strict (returning (Denote.wordBytes 1 ++ zeros 1)) w == some true
#guard [one, junk].all fun w => strict (returning (Denote.wordBytes 1 ++ zeros 32)) w == some true
#guard [one, junk].all fun w => strict (returning (zeros 33)) w == some false
#guard [one, junk].all fun w =>
  raw (returning (Denote.wordBytes 9 ++ [0xff])) w == words [1, 33, 9]
-- Short returns of zero bytes: the callee is the same, and only the leftover word decides. A
-- theorem that this call succeeds, or that it fails, is therefore false.
#guard strict (returning (zeros 31)) one == some true
#guard strict (returning (zeros 31)) junk == some false
#guard strict (returning (zeros 1)) one == some true
#guard strict (returning (zeros 1)) junk == some false
-- The returned prefix is exact: a nonzero returned byte rejects for every leftover word, and the
-- word is the prefix followed by the leftover bytes.
#guard [one, junk].all fun w => strict (returning (1 :: zeros 30)) w == some false
#guard raw (returning [0x11]) junk == words [1, 1, 0x11bb * 2 ^ 240 + 0xccdd]
#guard raw (returning (List.replicate 31 0x22)) junk ==
  words [1, 31, (2 ^ 256 - 1) / 255 * 0x22 - 0x22 + 0xdd]
-- An empty return leaves the whole word; the block's own size test hides it.
#guard raw (returning []) junk == words [1, 0, junk]
#guard [one, junk].all fun w => strict (returning []) w == some true
#guard [one, junk].all fun w =>
  outcome viaIr.model "strictCall" noCode (returning []) (fun _ => some w) ==
    outcome viaIr.model "strictCall" noCode (returning []) (fun _ => some 0)
#guard (outcome viaIr.model "strictCall" noCode (returning []) (fun _ => some one)).map (·.1) ==
  some false
-- A failed call copies its revert data under the same rule, and the caller bubbles it.
#guard raw (fun _ _ => .revert [0x11] []) junk == words [0, 1, 0x11bb * 2 ^ 240 + 0xccdd]
#guard raw (fun _ _ => .revert (Denote.wordBytes 9) []) junk == words [0, 32, 9]
#guard raw (fun _ _ => .exceptional []) junk == words [0, 0, junk]
#guard [one, junk].all fun w => outcome viaIr.model "strictCall" callee
  (fun _ _ => .revert [0xde, 0xad] []) (fun _ => some w) == some (false, [0xde, 0xad])
#guard [one, junk].all fun w => outcome viaIr.model "lenientCall" callee
  (fun _ _ => .revert (Denote.wordBytes 1) []) (fun _ => some w) == words [0]
-- Without a configured word, or in a frame that did not record what it started from, the frame is
-- an instrumentation error, never a run on zero.
#guard (outcome viaIr.model "strictCall" callee (returning (Denote.wordBytes 1))
  fun _ => none).isNone
#guard (outcome viaIr.model "rawCall" callee (returning []) fun _ => none).isNone
-- Each call of a loop has its own word: only the second iteration accepts.
#guard outcome viaIr.model "repeatedCall" callee (returning (zeros 31))
  (fun index => some (if index == 1 then one else junk)) == words [1]
-- The legacy pipeline's import behaves alike.
#guard (outcome legacy.model "strictCall" callee (returning (zeros 31)) fun _ => some one).map
  (·.1) == some true
#guard (outcome legacy.model "strictCall" callee (returning (zeros 31)) fun _ => some junk).map
  (·.1) == some false

/-! ## The call stays a reentrancy window -/

private def flags (name : String) : Option (Bool × Bool × Bool) :=
  (viaIr.model.functions.find? (·.name == name)).map fun f =>
    (f.reentrancyTrusted, f.reentrancyAdversarial,
      f.localObligations.any (·.name == "solidity_post_call_state_access"))

#guard ["strictCall", "lenientCall", "resetThenCall", "repeatedCall"].all fun name =>
  flags name == some (false, true, true)

/-- A callee that calls back into `mark(5, 9)` and commits it, then returns `bytes`. -/
private def reenterMark (bytes : List UInt8) : Answer := fun request world =>
  let nested := { Transactions.beginReentrantFrame world with
    events := world.events, sender := Verity.Core.Address.ofNat request.target }
  let callback : Except String Transactions.FrameResult := do
    let some fn := viaIr.model.functions.find? (fun f : FunctionSpec => f.name == "mark")
      | throw "missing callback"
    let some bindings := Denote.bindExternalParams 0 fn.bindingParams [5, 9] | throw "abi"
    Transactions.finishFrame nested (Denote.execStmtList Differential.oracle
      (Denote.effectiveFields viaIr.model)
      { world := nested, bindings, errors := viaIr.model.errors } fn.body)
  match callback with
  | .ok result =>
      .success (DenoteByteExternalCalls.commitCalleeWorld world result.world) bytes []
  | .error _ => .exceptional []

/-- `read(5)` after `strictCall(callee, 5, 7)`: `(completed, marks[5])`. -/
private def readAfter (answer : Answer) (word : Nat) : Option (List UInt8) :=
  match frame viaIr.model "strictCall" [callee, 5, 7] world0 (env answer fun _ => some word) with
  | .ok r => match frame viaIr.model "read" [5] r.world (env answer fun _ => none) with
      | .ok read => if r.success then some read.data else none
      | .error _ => none
  | .error _ => none

-- `completed += marks[key] + 1` reads the callback's write, not the word stored before the call.
#guard readAfter (returning (Denote.wordBytes 1)) junk == (words [8, 7]).map (·.2)
#guard readAfter (reenterMark (Denote.wordBytes 1)) junk == (words [17, 16]).map (·.2)
#guard readAfter (reenterMark (zeros 31)) one == (words [17, 16]).map (·.2)
#guard readAfter (reenterMark (zeros 31)) junk == none

end SolidityImportSmoke.ScratchOutputCallChecks
