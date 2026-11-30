import Contracts.Common
import Verity.Core.Model.DenoteFunctionCalls
import Verity.Core.Model.MultiContract

namespace Contracts.Smoke.ExternalCallValue

open Contracts
open Verity hiding pure bind
open Compiler.CompilationModel.DenoteFunctionCalls
open Compiler.CompilationModel.DenoteExternalCalls
open Compiler.CompilationModel.Denote (StmtOutcome)
open Verity.MultiContract

example :
    (lookup (fundedBus 5) busAddr).selfBalance = (5 : Uint256) :=
  fundedBus_bus_balance 5

/-! ### EIP-211 returndata in the call-aware denotation

Regressions for the widened-call lanes (`applyRawCall`,
`execExternalCallBind`, `execTryExternalCallBind`) and the multi-contract call
frame: every call-aware transition installs the observed result data as the
frame-local returndata buffer, and every frame entry starts it empty. -/

private def probeOracle : Compiler.CompilationModel.Denote.DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ _ => 0 }

private def revertAdversary :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ w => w
  result := fun _ _ => .revert [5]
  gasUsed := fun _ _ => 0

private def failAdversary :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ w => w
  result := fun _ _ => .failure []
  gasUsed := fun _ _ => 0

private def oversizedAdversary :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ w => w
  result := fun _ _ => .success [7, 9]
  gasUsed := fun _ _ => 0

private def echoEnv : CallEnv :=
  { oracle := probeOracle
    adversary := echoAdversary
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def revertEnv : CallEnv :=
  { oracle := probeOracle
    adversary := revertAdversary
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def failEnv : CallEnv :=
  { oracle := probeOracle
    adversary := failAdversary
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def oversizedEnv : CallEnv :=
  { oracle := probeOracle
    adversary := oversizedAdversary
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def identityEnv : CallEnv :=
  { oracle := probeOracle
    adversary := identityAdversary
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def stubEnv : CallEnv :=
  { oracle := probeOracle
    adversary := AdversaryModel.stub
    resolve := fun _ => some { target := 9, value := 0, siteId := 0 } }

private def nestedOnlyEnv : CallEnv :=
  { oracle := probeOracle
    adversary := echoAdversary
    resolve := fun name =>
      if name == "linked" then some { target := 9, value := 0, siteId := 0 }
      else none }

/-- Caller state whose pre-call buffer is stale, so a lane that fails to
install the new call's data is caught reading `[3]`. -/
private def staleCaller : Compiler.CompilationModel.Denote.DenoteState :=
  { world := { Verity.defaultState with selfBalance := 100, returndata := [3] }
    bindings := [] }

private def rawCallSite : CallSite :=
  { siteId := 0, kind := .call, target := 9, value := 0, calldata := [7], gas := 1000 }

/-- `readMemoryWords` reads byte ranges of the word view: one 32-byte region denotes one
word, and consecutive words are read at 32-byte offsets. -/
example : readMemoryWords (fun i => if i = 0 then 7 else if i = 32 then 9 else 11) 0 32 = [7] := by
  native_decide

example : readMemoryWords (fun i => if i = 0 then 7 else if i = 32 then 9 else 11) 0 64 = [7, 9] := by
  native_decide

private def rawCallLetVarWorks : Bool :=
    match execStmtWithCalls echoEnv [] staleCaller
        (.letVar "ok" (.call (.literal 1000) (.literal 9) (.literal 0)
          (.literal 0) (.literal 0) (.literal 0) (.literal 0))) with
    | .continue post =>
        Compiler.CompilationModel.Denote.lookupValue post.bindings "ok" == 1 &&
          post.world.calls.length == 1
    | _ => false

example : rawCallLetVarWorks = true := by
  native_decide

/-- A linked call nested under result normalization is evaluated through the
call environment, and its post-state is retained. -/
private def nestedLinkedCallWorks : Bool :=
  match evalExprCall echoEnv [] staleCaller
      (.bitAnd (.externalCall "linked" [.literal 7]) (.literal 255)) with
  | some (value, post) => value == 7 && post.world.calls.length == 1
  | none => false

example : nestedLinkedCallWorks = true := by
  native_decide

/-! #### Call-bearing operands in non-binding statements

The widened evaluator must thread the call post-state into every statement
family, not only local bindings and returns. -/

private def linkedSeven : Compiler.CompilationModel.Expr :=
  .externalCall "linked" [.literal 7]

private def callBearingMstoreWorks : Bool :=
  match execStmtWithCalls echoEnv [] staleCaller (.mstore (.literal 0) linkedSeven) with
  | .continue post => post.world.memory 0 == 7 && post.world.calls.length == 1
  | _ => false

example : callBearingMstoreWorks = true := by
  native_decide

private def callBearingRequireWorks : Bool :=
  match execStmtWithCalls echoEnv [] staleCaller (.require linkedSeven "linked") with
  | .continue post => post.world.calls.length == 1
  | _ => false

example : callBearingRequireWorks = true := by
  native_decide

private def callStorageFields : List Compiler.CompilationModel.Field :=
  [⟨"saved", .uint256, false, some 0, none, []⟩]

private def callBearingStorageWriteWorks : Bool :=
  match execStmtWithCalls echoEnv callStorageFields staleCaller
      (.setStorage "saved" linkedSeven) with
  | .continue post => post.world.storage 0 == 7 && post.world.calls.length == 1
  | _ => false

example : callBearingStorageWriteWorks = true := by
  native_decide

private def callBitBuffer (r : Option (Nat × Compiler.CompilationModel.Denote.DenoteState)) :
    Option (Nat × List Nat) :=
  r.map (fun (b, s) => (b, s.world.returndata))

private def outcomeBuffer (r : StmtOutcome) : Option (List Nat) :=
  match r with | .continue s => some s.world.returndata | _ => none

private def outcomeBinding (name : String) (r : StmtOutcome) : Option Nat :=
  match r with | .continue s => s.bindings.lookup name | _ => none

/-- `applyRawCall` success installs the callee's words as the buffer. -/
example :
    callBitBuffer (applyRawCall echoEnv staleCaller rawCallSite 0 0) = some (1, [7]) := by
  native_decide

/-- Regression: a reverting callee refills the buffer with its revert payload
instead of leaving the caller's stale `[3]` in place. -/
example :
    callBitBuffer (applyRawCall revertEnv staleCaller rawCallSite 0 0) = some (0, [5]) := by
  native_decide

/-- Regression: a failing callee clears the buffer; the stale `[3]` cannot
survive the call. -/
example :
    callBitBuffer (applyRawCall failEnv staleCaller rawCallSite 0 0) = some (0, []) := by
  native_decide

/-- Regression: the linked success lane installs the returned words over the
stale buffer. -/
example :
    outcomeBuffer (execExternalCallBind echoEnv [] staleCaller ["x"] "linked"
      [.literal 7]) = some [7] := by
  native_decide

/-- Regression: the try-lane failure branch installs the observed payload,
mirroring the source-lane `tryExternalCallBind_failure_installs_returndata`. -/
example :
    outcomeBuffer (execTryExternalCallBind revertEnv [] staleCaller "ok" ["r"] "linked"
      [.literal 7]) = some [5] := by
  native_decide

example :
    outcomeBinding "r" (execTryExternalCallBind revertEnv [] staleCaller "ok" ["r"]
      "linked" [.literal 7]) = some 5 := by
  decide

/-- Regression: the try-lane success branch installs the returned words. -/
example :
    outcomeBuffer (execTryExternalCallBind echoEnv [] staleCaller "ok" ["r"] "linked"
      [.literal 7]) = some [7] := by
  native_decide

/-- A result-returning try call supplies its exact name and arity to `.stub`. -/
example :
    outcomeBinding "r" (execTryExternalCallBind stubEnv [] staleCaller "ok" ["r"]
      "linked" [.literal 7]) = some (AdversaryModel.stubWord "linked" [7]) := by
  native_decide

/-- Successful try calls reject returndata outside the declared arity. -/
private def oversizedTryReverts : Bool :=
  match execTryExternalCallBind oversizedEnv [] staleCaller "ok" ["r"] "linked" [] with
  | .revert => true
  | _ => false

example : oversizedTryReverts = true := by
  native_decide

/-- An unresolved outer try-call retains the post-state produced while
evaluating its nested call-bearing arguments. -/
private def unresolvedTryRetainsArgumentCall : Bool :=
  match execTryExternalCallBind nestedOnlyEnv [] staleCaller "ok" ["r"] "missing"
      [.externalCall "linked" [.literal 7]] with
  | .continue post =>
      post.world.calls.length == 1 &&
        Compiler.CompilationModel.Denote.lookupValue post.bindings "ok" == 0 &&
        Compiler.CompilationModel.Denote.lookupValue post.bindings "r" == 0
  | _ => false

example : unresolvedTryRetainsArgumentCall = true := by
  native_decide

private def effectOnlyEcm : Compiler.ECM.ExternalCallModule where
  name := "effectOnly"
  numArgs := 0
  resultVars := []
  writesState := false
  readsState := false
  axioms := []
  compile := fun _ _ => pure []

/-- ECM statements use the supplied adversary and enforce zero result words. -/
private def oversizedEffectOnlyEcmReverts : Bool :=
  match execStmtWithCalls oversizedEnv [] staleCaller (.ecm effectOnlyEcm []) with
  | .revert => true
  | _ => false

example : oversizedEffectOnlyEcmReverts = true := by
  native_decide

private def emptyEffectOnlyEcmSucceeds : Bool :=
  match execStmtWithCalls identityEnv [] staleCaller (.ecm effectOnlyEcm []) with
  | .continue post => post.world.calls.length == 1
  | _ => false

example : emptyEffectOnlyEcmSucceeds = true := by
  native_decide

/-! #### Insufficient caller balance (PR #2400 Codex P1, round 2)

A value-bearing `call` the caller cannot fund fails with empty returndata;
the stale pre-call buffer must not survive the attempt. Reproduced first
against the pre-fix head: both lanes kept the caller's `[3]`. -/

private def unfundedCallSite : CallSite :=
  { siteId := 0, kind := .call, target := 9, value := 200, calldata := [7], gas := 1000 }

private def unaffordableEnv : CallEnv :=
  { oracle := probeOracle
    adversary := echoAdversary
    resolve := fun _ => some { target := 9, value := 200, siteId := 0 } }

/-- Regression: `applyRawCall` fails the unfundable `call` with bit 0 and
clears the buffer; the stale `[3]` cannot survive the attempt. -/
example :
    callBitBuffer (applyRawCall echoEnv staleCaller unfundedCallSite 0 0) = some (0, []) := by
  native_decide

/-- Regression: the try-lane insufficient-funds branch binds failure and
clears the buffer instead of preserving the pre-call `[3]`. -/
example :
    outcomeBuffer (execTryExternalCallBind unaffordableEnv [] staleCaller "ok" ["r"]
      "linked" [.literal 7]) = some [] := by
  native_decide

/-! #### Call-frame entry reset -/

/-- Two-account world whose callee still carries a stale buffer from an
earlier execution. -/
private def staleCalleeEntryWorld : MultiWorld :=
  { accounts :=
      [ { address := busAddr
          state := { Verity.defaultState with thisAddress := busAddr, selfBalance := 10 } }
        , { address := gatewayAddr
            state := { Verity.defaultState with thisAddress := gatewayAddr, returndata := [3, 3] } } ] }

private def busCallSite : CallSite :=
  { siteId := 0, kind := .call, target := gatewayAddr.toNat, value := 0,
    calldata := [], gas := 1000 }

/-- Regression: the callee enters its call frame with an empty buffer; the
caller-side stale data cannot cross the frame boundary. -/
example :
    (callEntry staleCalleeEntryWorld busAddr gatewayAddr busCallSite).map
      (fun frame => frame.calleeEntry.returndata) = some [] := by
  native_decide

/-! #### Round-3 Codex P1s: caller-side install and self-delegate entry

The framed multi-contract path must install the observed call result into
the *caller's* EIP-211 buffer on every outcome, and a self-delegate frame
must still enter with an empty buffer. Reproduced first against the
pre-fix head: the caller kept its stale `[3]` across its own outbound
call, and the self-delegate body inherited the account's `[3]`. -/

private def staleCallerEntryWorld : MultiWorld :=
  { accounts :=
      [ { address := busAddr
          state :=
            { Verity.defaultState with
              thisAddress := busAddr, selfBalance := 10, returndata := [3] } }
      , { address := gatewayAddr
          state := { Verity.defaultState with thisAddress := gatewayAddr } } ] }

private def framedSuccessBody (_frame : CallFrame) : CalleeExecution :=
  { result := .success [5], post := Verity.defaultState }

private def framedRevertBody (_frame : CallFrame) : CalleeExecution :=
  { result := .revert [5], post := Verity.defaultState }

/-- Regression: the framed call installs the callee's payload into the
caller's EIP-211 buffer; the caller's stale `[3]` cannot survive its own
outbound call. -/
example :
    (Verity.MultiContract.call staleCallerEntryWorld busAddr gatewayAddr busCallSite framedSuccessBody).map
      (fun observation => (lookup observation.world busAddr).returndata) = some [5] := by
  native_decide

/-- Regression: a reverting framed call installs the revert payload into
the caller's buffer. -/
example :
    (Verity.MultiContract.call staleCallerEntryWorld busAddr gatewayAddr busCallSite framedRevertBody).map
      (fun observation => (lookup observation.world busAddr).returndata) = some [5] := by
  native_decide

/-- Regression: `callValue` clears the caller's buffer, matching the empty
result it journals. -/
example :
    (callValue staleCallerEntryWorld busAddr gatewayAddr 0).map
      (fun world => (lookup world busAddr).returndata) = some [] := by
  native_decide

private def selfDelegateSite : CallSite :=
  { siteId := 0, kind := .delegatecall, target := busAddr.toNat, value := 0,
    calldata := [], gas := 1000 }

/-- Regression: a self-delegate frame enters with an empty buffer; the
account's stale `[3]` cannot cross the frame boundary. -/
example :
    (selfDelegateEntry staleCallerEntryWorld busAddr selfDelegateSite).map
      (fun frame => frame.calleeEntry.returndata) = some [] := by
  native_decide

/-! ### PR3 executable `evmCallWords` memory / value close-out -/

private def memState : ContractState :=
  { Verity.defaultState.writePhysicalMemoryValue 0 7 with
      selfBalance := 100
      returndata := [3] }

private def echoCallAdv :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ w => w
  result := fun site _ => .success site.calldata
  gasUsed := fun _ _ => 0

/-- Successful raw call reads caller memory as calldata, writes its 32 returndata
bytes at the output offset, and debits value. -/
example :
    let r := (Contracts.evmCallWords echoCallAdv 1000 9 10 0 32 2 32).run memState
    r.fst = (1 : Uint256) ∧
      r.snd.selfBalance = (90 : Uint256) ∧
      r.snd.returndata = [7] ∧
      r.snd.memory 2 = (7 : Uint256) := by
  native_decide

/-- Unfunded raw call returns bit 0 with an empty buffer and never invokes
the adversary (stale `[3]` does not survive). -/
example :
    let r := (Contracts.evmCallWords echoCallAdv 1000 9 200 0 1 0 0).run memState
    r.fst = (0 : Uint256) ∧ r.snd.returndata = [] ∧ r.snd.calls = [] := by
  native_decide

/-! ### Value-bearing ECM `selfBalance` debit (#2561) -/

private def fundedValueEcmWorks : Bool :=
  match execStmtWithCalls identityEnv [] staleCaller
      (.ecm Compiler.Modules.Calls.callWithValueModule
        [.literal 9, .literal 40, .literal 0, .literal 0]) with
  | .continue post =>
      post.world.selfBalance == (60 : Uint256) &&
        post.world.calls.length == 1
  | _ => false

example : fundedValueEcmWorks = true := by
  native_decide

private def unfundedValueEcmReverts : Bool :=
  match execStmtWithCalls identityEnv [] staleCaller
      (.ecm Compiler.Modules.Calls.callWithValueModule
        [.literal 9, .literal 200, .literal 0, .literal 0]) with
  | .revert => true
  | _ => false

example : unfundedValueEcmReverts = true := by
  native_decide

example :
    let r := (Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule
      .stub [9, 40, 0, 0] 0).run memState
    r.snd.selfBalance = (60 : Uint256) ∧ r.snd.calls.length = 1 := by
  native_decide

private def fundedSelfCallEcmPreservesBalance : Bool :=
  match execStmtWithCalls identityEnv [] staleCaller
      (.ecm Compiler.Modules.Calls.callWithValueModule
        [.literal 0, .literal 40, .literal 0, .literal 0]) with
  | .continue post =>
      post.world.selfBalance == (100 : Uint256) &&
        post.world.calls.length == 1
  | _ => false

example : fundedSelfCallEcmPreservesBalance = true := by
  native_decide

example :
    let r := (Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule
      .stub [0, 40, 0, 0] 0).run memState
    r.snd.selfBalance = (100 : Uint256) ∧ r.snd.calls.length = 1 := by
  native_decide

/-! ### Raw-call output lands as bytes

A call's output region is a byte range: returned word `i` lands at
`outOffset + 32 * i`, and exactly `min outSize (32 * words)` bytes are copied into
physical memory, so the word at `outOffset + 1` is word 0's low 31 bytes followed by one
byte of word 1, and a 33-byte region keeps only word 1's first byte. The word-keyed
helper `writeMemoryWords` writes whole words. -/

private def wordsAdversary (ws : List Nat) :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ w => w
  result := fun _ _ => .success ws
  gasUsed := fun _ _ => 0

example : writeMemoryWords (fun _ => 0) 0 [11, 22] 64 32 = (22 : Uint256) := by
  decide

example : writeMemoryWords (fun _ => 0) 0 [11, 22] 64 1 = (0 : Uint256) := by
  decide

/-- Model raw call (`applyRawCall`, physical memory like the EDSL's `evmCallWords`):
memory at `256`, `257`, `288`, `320`. -/
private def rawCallOut (kind : CallKind) (ws : List Nat) (outSize : Nat) :
    Option (List Nat) :=
  let env : CallEnv :=
    { oracle := probeOracle, adversary := wordsAdversary ws, resolve := fun _ => none }
  (applyRawCall env staleCaller { rawCallSite with kind := kind } 256 outSize).map
    fun (_, post) => [256, 257, 288, 320].map fun k => (post.world.memory k).val

example : rawCallOut .call [11, 22, 33] 96 = some [11, 11 * 256, 22, 33] := by
  decide

example : rawCallOut .staticcall [11, 22] 64 = some [11, 11 * 256, 22, 0] := by
  decide

example : rawCallOut .call [11, 22, 33] 33 = some [11, 11 * 256, 0, 0] := by
  decide

example : rawCallOut .delegatecall [11, 22, 33] 32 = some [11, 11 * 256, 0, 0] := by
  decide

/-- `mloadLive` at `256`, `257`, `288`, `320` in a post-call state. -/
private def loadOut (s : ContractState) : List Nat :=
  [256, 257, 288, 320].map fun k => ((Contracts.mloadLive (k : Uint256)).run s).fst.val

/-- EDSL raw call (`evmCallWords`) with output region `[256, 256 + outSize)`. EDSL memory is
physical: exactly `outSize` returned bytes are copied, so the word at `257` is word 0's
low 31 bytes followed by one byte of word 1, and a 33-byte region keeps only word 1's
first byte (zero here). -/
private def evmCallOut (ws : List Nat) (outSize : Uint256) : List Nat :=
  loadOut ((Contracts.evmCallWords (wordsAdversary ws) 1000 9 0 0 0 256 outSize).run
    memState).snd

/-- EDSL `evmStaticCallWords` with output region `[256, 256 + outSize)`. -/
private def evmStaticCallOut (ws : List Nat) (outSize : Uint256) : List Nat :=
  loadOut ((Contracts.evmStaticCallWords (wordsAdversary ws) 1000 9 0 0 256 outSize).run
    memState).snd

example : evmCallOut [11, 22, 33] 96 = [11, 11 * 256, 22, 33] := by
  decide

example : evmStaticCallOut [11, 22] 64 = [11, 11 * 256, 22, 0] := by
  decide

example : evmCallOut [11, 22, 33] 33 = [11, 11 * 256, 0, 0] := by
  decide

example : evmStaticCallOut [11, 22, 33] 32 = [11, 11 * 256, 0, 0] := by
  decide

end Contracts.Smoke.ExternalCallValue
