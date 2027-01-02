import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.ModelResponders
import Verity.Core.Model.DenoteLowLevelCall
import Verity.Core.Model.DenoteRawDispatch
import Verity.Core.Model.DenoteFunctionCalls

/-!
Leftover scratch words of several frames under one adversary (`ScratchOutputBatchSequence.sol`):
self-delegated batches, transactions in sequence and raw frames. The word is a function of the
frame's entry and the read's index, so frames that were entered differently are unrelated, even
when the frame has cleared the difference from its world before it reads. EVM parity runs in
`check_scratch_output_call.py --batch`.
-/
namespace SolidityImportSmoke.ScratchOutputBatchChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.ByteExternalCall

private abbrev World := Verity.ContractState
private abbrev Callee := Adversary World Verity.StorageKey

/-! ## Words of distinct frames and reads are unrelated -/

/-- Any assignment of words to frame entries and reads is an adversary's, with the same callee. -/
theorem leftover_words_free (adversary : Callee) (words : FrameEntry World → Nat → Nat) :
    ∃ other : Callee, other.respond = adversary.respond ∧ other.accepts = adversary.accepts ∧
      ∀ entry index, other.leftoverWord entry index = some (words entry index) :=
  ⟨{ adversary with leftoverWord := fun entry index => some (words entry index) },
    rfl, rfl, fun _ _ => rfl⟩

/-- The leftover read of `state` binds `word`. -/
private def Binds (oracle : Denote.DenoteOracle) (fields : List Field) (adversary : Callee)
    (state : Denote.DenoteState) (resultVar : String) (word : Nat) : Prop :=
  Denote.executeByteScratchLeftover oracle fields { state with byteCallAdversary := some adversary }
      (Compiler.ECM.YulScratchLeftover.module resultVar) resultVar [.literal 0] =
    .ok (.continue { state with
      byteCallAdversary := some adversary
      bindings := Denote.bindValue state.bindings resultVar (Denote.wordNormalize word)
      externalCallIndex := state.externalCallIndex + 1 })

/-- Two frames entered in different worlds can read different words from one adversary, whatever
their current worlds and indices are, equal ones included. -/
theorem leftover_words_of_distinct_entry_worlds (oracle : Denote.DenoteOracle)
    (fields : List Field) (first second : Denote.DenoteState) (resultVar : String)
    (adversary : Callee) (entry₁ entry₂ : FrameEntry World)
    (h₁ : first.frameEntry = some entry₁) (h₂ : second.frameEntry = some entry₂)
    (hne : entry₁.world ≠ entry₂.world) (word₁ word₂ : Nat) :
    ∃ other : Callee, other.respond = adversary.respond ∧ other.accepts = adversary.accepts ∧
      Binds oracle fields other first resultVar word₁ ∧
      Binds oracle fields other second resultVar word₂ := by
  classical
  obtain ⟨other, hrespond, haccepts, hwords⟩ := leftover_words_free adversary
    fun entry _ => if entry.world = entry₁.world then word₁ else word₂
  refine ⟨other, hrespond, haccepts, ?_, ?_⟩
  · exact DenoteLowLevelCall.executeByteScratchLeftover_eq oracle fields _ resultVar 0 word₁
      other rfl entry₁ h₁ (by rw [hwords, ite_eq_left rfl])
  · exact DenoteLowLevelCall.executeByteScratchLeftover_eq oracle fields _ resultVar 0 word₂
      other rfl entry₂ h₂ (by rw [hwords, ite_eq_right (Ne.symm hne)])

/-- A frame constructor that does not record its entry cannot read a leftover word. -/
theorem leftover_without_entry_fails (oracle : Denote.DenoteOracle) (fields : List Field)
    (state : Denote.DenoteState) (resultVar : String) (h : state.frameEntry = none) :
    ∃ reason, Denote.executeByteScratchLeftover oracle fields state
      (Compiler.ECM.YulScratchLeftover.module resultVar) resultVar [.literal 0] =
        .error reason := by
  cases hadv : state.byteCallAdversary with
  | none =>
      exact ⟨_, by
        simp [Denote.executeByteScratchLeftover,
          DenoteLowLevelCall.yulScratchLeftover_module_beq_self, hadv]; rfl⟩
  | some adversary =>
      exact ⟨_, by
        simp [Denote.executeByteScratchLeftover,
          DenoteLowLevelCall.yulScratchLeftover_module_beq_self, hadv, h, Denote.evalExprList,
          Denote.evalExpr]; rfl⟩

/-- The widened call fragment refuses the read in every state, a recorded entry included: it never
turns it into a call that the adversary answers. -/
theorem leftover_refused_with_calls (env : DenoteFunctionCalls.CallEnv) (fields : List Field)
    (state : Denote.DenoteState) (resultVar : String) (args : List Expr) :
    DenoteFunctionCalls.execStmtWithCalls env fields state
      (.ecm (Compiler.ECM.YulScratchLeftover.module resultVar) args) = .revert := by
  simp [DenoteFunctionCalls.execStmtWithCalls, Compiler.ECM.YulScratchLeftover.module]

/-- A raw frame records its exact calldata bytes, which its world does not hold. -/
theorem rawFrame_entry_rawCalldata (state : Denote.DenoteState) (bytes : List UInt8) :
    (Denote.withRawFrame state bytes).frameEntry.bind (·.rawCalldata) = some bytes := rfl

/-! ## The imported batch -/

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "ScratchOutputBatchSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputBatchFixture
  function setPending(uint256)
  function probe(address)
  function expectKey(address,uint256)
  function multicall(«bytes[]»)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "ScratchOutputBatchSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchOutputBatchFixture
  function setPending(uint256)
  function probe(address)
  function expectKey(address,uint256)
  function multicall(«bytes[]»)

#guard viaIr.report.functions.all (·.denoteCovered)
#guard legacy.report.functions.all (·.denoteCovered)

private def callee : Nat := 0x7a11
private def pendingSlot : Nat := 1
private def hitsSlot : Nat := 2

private def world0 : World :=
  { Verity.defaultState with
    accountWorld := Verity.Core.AccountWorld.write Verity.Core.AccountWorld.empty
      (Verity.Core.Address.ofNat callee) { code := [0] } }

private def slot (world : World) (index : Nat) : Nat := (world.storageWords (.slot index)).val

/-- Answers every call with 31 zero bytes, and leaves `words entry index` in scratch. -/
private def calls (words : FrameEntry World → Nat → Nat) : Denote.ByteCallEnvironment :=
  { gas := some 30000000
    adversary := some
      { respond := fun _ world => .success world (List.replicate 31 0) []
        valid := by intro _ _ _; rfl
        leftoverWord := fun entry index => some (words entry index) } }

/-- What solc leaves: the key `probe` read from storage, or the one `expectKey` was given. -/
private def lastKey (entry : FrameEntry World) (_ : Nat) : Nat :=
  match entry.world.calldata with
  | [_, key] => key
  | _ => slot entry.world pendingSlot

private def selectorOf (fn : FunctionSpec) : Nat :=
  (KeccakEngine.keccak256_selector (functionSignature fn)).toNat

/-- The calldata of a call to `name`. -/
private def item (model : CompilationModel) (name : String) (args : List Nat) : List UInt8 :=
  match model.functions.find? (·.name == name) with
  | some fn => (Denote.wordBytes (selectorOf fn)).drop 28 ++ args.flatMap Denote.wordBytes
  | none => []

/-- ABI words of one `bytes[]` argument. -/
private def batchWords (items : List (List UInt8)) : List Nat :=
  let blocks := items.map fun bytes =>
    bytes.length :: (List.range ((bytes.length + 31) / 32)).map fun index =>
      Denote.bytesToWordBigEndian (bytes.drop (32 * index))
  let offsets := (List.range items.length).map fun index =>
    32 * (items.length + ((blocks.take index).map List.length).sum)
  [32, items.length] ++ offsets ++ blocks.flatten

/-- Run a public function in its own transaction. `traced` picks the traced frame runner and its
self-delegate handler. -/
private def run (traced : Bool) (model : CompilationModel) (name : String) (args : List Nat)
    (environment : Denote.ByteCallEnvironment) (world : World) :
    Except String Transactions.FrameResult := do
  let some fn := model.functions.find? (·.name == name) | throw s!"missing function {name}"
  let oracle := Differential.oracle
  let table := ModelResponders.externalDispatchTable model
  let handler := if traced
    then Transactions.buildTracedSelfDelegateHandler oracle model table false (fun _ => 0)
      environment 2
    else Denote.buildSelfDelegateHandler oracle model table false (fun _ => 0) environment 2
  let environment := { environment with selfDelegate := some handler }
  let selector := selectorOf fn
  let tx : Denote.DenoteTransaction :=
    { sender := 0x1111, txOrigin := 0x1111, thisAddress := 0xc0ffee, functionSelector := selector,
      args }
  let world := { Denote.withTransactionContext world tx with selector }
  let some bindings := Denote.bindExternalParams selector fn.bindingParams args | throw "abi"
  let fields := Denote.effectiveFields model
  if traced then
    return (← Transactions.executeTracedBody oracle fields world bindings fn.body model.events
      model.errors selector environment).frame
  Transactions.executeBody oracle fields world bindings fn.body model.errors environment

/-- Success flag and `hits` after a transaction. -/
private def outcome (result : Except String Transactions.FrameResult) : Option (Bool × Nat) :=
  result.toOption.map fun frame => (frame.success, slot frame.world hitsSlot)

private def runners : List (Bool × CompilationModel) :=
  [(false, viaIr.model), (true, viaIr.model), (false, legacy.model), (true, legacy.model)]

/-- `multicall([probe(callee), setPending(1), probe(callee)])`. -/
private def probeBatch (traced : Bool) (model : CompilationModel)
    (words : FrameEntry World → Nat → Nat) : Option (Bool × Nat) :=
  outcome (run traced model "multicall" (batchWords [item model "probe" [callee],
    item model "setPending" [1], item model "probe" [callee]]) (calls words) world0)

-- The EVM's outcome is one of the model's: the first word is 0, the second 1, and the batch
-- completes with `hits == 1`. Both reads have index 0 and equal worlds, in which `pending` is 0.
#guard runners.all fun (traced, model) => probeBatch traced model lastKey == some (true, 1)
-- One word for both frames cannot give it: 1 makes `setPending` revert, any other leaves no hit.
#guard runners.all fun (traced, model) =>
  probeBatch traced model (fun _ _ => 1) == some (false, 0) &&
    probeBatch traced model (fun _ _ => 0) == some (true, 0)

/-- The frame of `probe(callee)` entered with `pending` in storage. -/
private def probeFrame (pending : Nat) : Denote.DenoteState :=
  .enter
    { world := Denote.withTransactionContext
        (world0.writeSlot pendingSlot (Verity.Core.Uint256.ofNat pending))
        { sender := 0x1111, thisAddress := 0xc0ffee, functionSelector := 0, args := [callee] }
      bindings := [("target", callee)]
      errors := viaIr.model.errors }

/-- The premises of `leftover_words_of_distinct_entry_worlds` hold for the two `probe` frames of
the batch: one adversary gives them the words 0 and 1 that the EVM holds. -/
example (oracle : Denote.DenoteOracle) (fields : List Field) (adversary : Callee) :
    ∃ other : Callee, other.respond = adversary.respond ∧ other.accepts = adversary.accepts ∧
      Binds oracle fields other (probeFrame 0) "word" 0 ∧
      Binds oracle fields other (probeFrame 1) "word" 1 :=
  leftover_words_of_distinct_entry_worlds oracle fields _ _ "word" adversary _ _ rfl rfl
    (fun h => absurd (congrArg (slot · pendingSlot) h) (by decide)) 0 1

-- Two children in equal storage that differ only in their calldata.
#guard runners.all fun (traced, model) =>
  outcome (run traced model "multicall" (batchWords [item model "expectKey" [callee, 1],
    item model "expectKey" [callee, 2]]) (calls lastKey) world0) == some (true, 0)

/-- `probe(callee); setPending(1); probe(callee)` as three transactions under one environment. -/
private def probeSequence (traced : Bool) (model : CompilationModel)
    (words : FrameEntry World → Nat → Nat) : Option (Nat × Nat) := do
  let environment := calls words
  let first ← (run traced model "probe" [callee] environment world0).toOption
  let second ← (run traced model "setPending" [1] environment first.world).toOption
  let third ← (run traced model "probe" [callee] environment second.world).toOption
  return (slot first.world hitsSlot, slot third.world hitsSlot)

#guard runners.all fun (traced, model) => probeSequence traced model lastKey == some (0, 1)

/-- `probe(callee)` in the widened call fragment, every call answered with one word. -/
private def probeWithCalls (model : CompilationModel) : Option (Bool × Nat × Nat) := do
  let fn ← model.functions.find? (·.name == "probe")
  let env : DenoteFunctionCalls.CallEnv :=
    { oracle := Differential.oracle
      adversary :=
        { stateTransition := fun _ world => world
          result := fun _ _ => .success [1]
          gasUsed := fun _ _ => 0 }
      resolve := fun _ => none }
  let execution := DenoteFunctionCalls.executeFunctionWithCalls env model fn
    { sender := 0x1111, thisAddress := 0xc0ffee, functionSelector := selectorOf fn,
      args := [callee] } world0
  return (execution.result matches .success _, execution.world.calls.length,
    slot execution.world hitsSlot)

-- Refused: no success, no journaled call to address 0, no effect.
#guard [viaIr.model, legacy.model].all fun model => probeWithCalls model == some (false, 0, 0)

/-! ## Raw frames -/

/-- One leftover read in a raw frame of `bytes`, with the word taken from the exact calldata. -/
private def rawWord (bytes : List UInt8) : Option Nat :=
  let environment := calls fun entry _ => ((entry.rawCalldata.bind (·[4]?)).getD 0).toNat
  let state := Denote.rawFrame world0 [] 0 bytes [] (fun _ => 0) environment
  match Denote.execStmt Differential.oracle [] state
      (.ecm (Compiler.ECM.YulScratchLeftover.module "word") [.literal 0]) with
  | .continue next => some (Denote.lookupValue next.bindings "word")
  | _ => none

-- Equal lengths, selectors and worlds: only the payload tells the frames apart.
#guard rawWord [0, 0, 0, 1, 7] == some 7
#guard rawWord [0, 0, 0, 1, 9] == some 9

end SolidityImportSmoke.ScratchOutputBatchChecks
