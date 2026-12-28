import Verity.Core.Model.DenoteRawDispatch

/-!
# `DELEGATECALL` into known code: the target's code on the caller's storage

`Denote` hands a `DELEGATECALL` to a `ByteExternalCall.Adversary` together with the whole caller
world, so by itself it says nothing about what the target does there. This module supplies the
adversary for a target whose code is known: the target's own raw entry (`Denote.planRaw`, then
`Denote.denoteSelectedWithWorld`) runs on the *caller's* world.

The child frame keeps the caller's storage, transient storage, logs, balance, `msg.sender`,
`msg.value` and `address(this)`. It gets fresh memory, an empty return-data buffer, the payload
as its calldata, and the target's field layout, errors and immutables. No value moves. Success
commits the child's world and restores the caller's frame-local state; a revert restores the
caller's world and keeps the exact revert bytes.

The mapping onto the native interpreter (`EvmYul.Yul.prepareChildCallEnv .DelegateCall`):
`codeOwner` is `thisAddress`, `sender` is `sender`, `weiValue` is `msgValue`, the shared account
map is the caller's `storageWords`, and a target without an account succeeds with no data
(`DelegateTarget.empty`).

Not modelled: gas, the 63/64 rule, the 1024 call depth and a static flag inherited from an outer
`STATICCALL`. A payload the raw entry cannot decode, a failure without exact revert bytes and
exhausted nesting fuel are outside the adversary's domain (`accepts = false`): none becomes a
Solidity revert.
-/

namespace Compiler.CompilationModel.DelegateCall

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.ByteExternalCall (Adversary Request Response)

/-- The code at a `DELEGATECALL` target: its model, its dispatch surface and the immutables in
its bytecode. Immutables belong to the code that runs, so they are the target's. -/
structure DelegateCode where
  spec : CompilationModel
  dispatch : SourceDispatch
  immutables : String → Verity.Core.Uint256 := fun _ => 0

/-- What a `DELEGATECALL` target address holds. -/
inductive DelegateTarget where
  /-- A contract with this code. -/
  | code (code : DelegateCode)
  /-- No code: the call succeeds, returns nothing and changes nothing. -/
  | empty

/-- The world the target's code starts in: the caller's, with the memory and return-data buffer
of a new frame. -/
def childWorld (caller : Verity.ContractState) : Verity.ContractState :=
  { caller with
    memory := fun _ => 0
    byteMemory := DenoteMemory.Memory.empty
    returndata := []
    rawReturndata := none }

/-- The caller frame's context as a transaction. `Denote.planRaw` reads its `msgValue` to check
payability: a delegated frame inherits the caller's `msg.value`. -/
def frameContext (caller : Verity.ContractState) : DenoteTransaction :=
  { sender := caller.sender.val
    msgValue := caller.msgValue.val
    thisAddress := caller.thisAddress.val
    blockTimestamp := caller.blockTimestamp.val
    blockNumber := caller.blockNumber.val
    chainId := caller.chainId.val
    blobBaseFee := caller.blobBaseFee.val
    txOrigin := caller.txOrigin.val
    functionSelector := 0
    args := [] }

/-- The caller's world after a successful child: the child's storage, logs, balance and account
world, with the caller's own memory, calldata, return-data buffer and call context. -/
def commitWorld (caller child : Verity.ContractState) : Verity.ContractState :=
  { commitSelfDelegateWorld caller child with
    sender := caller.sender
    thisAddress := caller.thisAddress
    msgValue := caller.msgValue
    txOrigin := caller.txOrigin }

/-- The bytes a successful frame returns. -/
def returnBytes (result : DenoteResult) : List UInt8 :=
  match result.returnData with
  | some bytes => bytes
  | none =>
      match result.returnValue with
      | some value => wordBytes value
      | none => result.returnWords.flatMap wordBytes

/-- The caller's view of a finished child: success bit, caller world and return data. A failure
without exact revert bytes is an error, not an invented empty revert. -/
def observe (caller : Verity.ContractState) (result : DenoteResult)
    (child : Verity.ContractState) :
    Except String (Bool × Verity.ContractState × List UInt8) :=
  if result.success then
    .ok (true, commitWorld caller child, returnBytes result)
  else
    match result.revertData with
    | some bytes => .ok (false, caller, bytes)
    | none => .error "delegatecall child failed without an exact revert payload"

/-- Run `code` on `caller`'s world with `payload` as calldata. -/
def run (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller : Verity.ContractState) (env : ByteCallEnvironment := {}) :
    Except String (Bool × Verity.ContractState × List UInt8) :=
  match planRaw oracle code.spec code.dispatch payload (frameContext caller) caller with
  | .error reason => .error reason
  | .ok (.revert _) => .ok (false, caller, [])
  | .ok (.execute fn bindings selector) =>
      let executed := denoteSelectedWithWorld oracle code.spec fn bindings selector payload
        caller (childWorld caller) code.immutables env
      observe caller executed.1 executed.2

/-- The response of a known target to a `DELEGATECALL` from `caller`. -/
def respond (oracle : DenoteOracle) (target : DelegateTarget) (payload : List UInt8)
    (caller : Verity.ContractState) (env : ByteCallEnvironment) :
    Except String (Response Verity.ContractState Verity.StorageKey) :=
  match target with
  | .empty => .ok (.success caller [] [])
  | .code code =>
      match run oracle code payload caller env with
      | .ok (true, post, data) => .ok (.success post data [])
      | .ok (false, _, data) => .ok (.revert data [])
      | .error reason => .error reason

/-- The known target of a `DELEGATECALL` request, if it is one. -/
def delegated (codeAt : Nat → Option DelegateTarget) (request : Request) :
    Option DelegateTarget :=
  if request.kind = .delegatecall then codeAt request.target else none

/-- A `DELEGATECALL` forwards its own frame's `CALLER` and `CALLVALUE`. -/
def inFrame (request : Request) (caller : Verity.ContractState) : Bool :=
  request.caller == caller.sender.val && request.value == caller.msgValue.val

/-- A response to a `DELEGATECALL` meets the adversary's validity condition, which only
constrains a `STATICCALL`. -/
theorem valid_of_delegatecall (request : Request) (world : Verity.ContractState)
    (response : Response Verity.ContractState Verity.StorageKey)
    (kind : request.kind = .delegatecall) : response.valid request world := by
  cases response <;> simp [Response.valid, kind]

theorem delegated_kind {codeAt : Nat → Option DelegateTarget} {request : Request}
    {target : DelegateTarget} (known : delegated codeAt request = some target) :
    request.kind = .delegatecall ∧ codeAt request.target = some target := by
  unfold delegated at known
  split at known
  · exact ⟨by assumption, known⟩
  · cases known

/-- The answer to a request when delegated frames run in `nested`: known code runs on the
caller's world, every other request goes to `base`. -/
def answer (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (nested : ByteCallEnvironment)
    (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  match delegated codeAt request with
  | some target =>
      match respond oracle target request.calldata world nested with
      | .ok response => response
      | .error _ => .exceptional []
  | none => base.respond request world

/-- The requests `answer` covers: a `DELEGATECALL` to known code made from its own frame whose
run is defined, and whatever `base` accepts among the others. -/
def admits (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (nested : ByteCallEnvironment)
    (request : Request) (world : Verity.ContractState) : Bool :=
  match delegated codeAt request with
  | some target =>
      inFrame request world &&
        (match respond oracle target request.calldata world nested with
          | .ok _ => true
          | .error _ => false)
  | none => base.accepts request world

theorem answer_valid (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (nested : ByteCallEnvironment)
    (request : Request) (world : Verity.ContractState) :
    (answer oracle codeAt base nested request world).valid request world := by
  unfold answer
  cases known : delegated codeAt request with
  | none => exact base.valid request world
  | some target => exact valid_of_delegatecall _ _ _ (delegated_kind known).1

/-- The adversary that runs the code `codeAt` knows and leaves every other request to `base`.
`fuel` bounds the nesting of delegated frames; a frame nested deeper is outside the domain. -/
def adversary (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Option Nat := none) :
    Nat → Adversary Verity.ContractState Verity.StorageKey
  | 0 =>
      { accepts := fun request world =>
          (delegated codeAt request).isNone && base.accepts request world
        respond := base.respond
        valid := base.valid }
  | fuel + 1 =>
      { accepts := admits oracle codeAt base
          { adversary := some (adversary oracle codeAt base gas fuel), gas := gas }
        respond := answer oracle codeAt base
          { adversary := some (adversary oracle codeAt base gas fuel), gas := gas }
        valid := answer_valid oracle codeAt base _ }

/-- The environment a caller frame runs in when `codeAt` is deployed around it. -/
def environment (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Nat) (fuel : Nat) :
    ByteCallEnvironment :=
  { adversary := some (adversary oracle codeAt base (some gas) fuel), gas := some gas }

/-! ## The child frame inherits the caller's context and storage -/

@[simp] theorem childWorld_sender (caller : Verity.ContractState) :
    (childWorld caller).sender = caller.sender := rfl

@[simp] theorem childWorld_msgValue (caller : Verity.ContractState) :
    (childWorld caller).msgValue = caller.msgValue := rfl

@[simp] theorem childWorld_thisAddress (caller : Verity.ContractState) :
    (childWorld caller).thisAddress = caller.thisAddress := rfl

/-- Persistent and transient storage: both live in `storageWords`. -/
@[simp] theorem childWorld_storageWords (caller : Verity.ContractState) :
    (childWorld caller).storageWords = caller.storageWords := rfl

@[simp] theorem childWorld_storageArray (caller : Verity.ContractState) :
    (childWorld caller).storageArray = caller.storageArray := rfl

/-- No value moves: the child sees the caller's balance. -/
@[simp] theorem childWorld_selfBalance (caller : Verity.ContractState) :
    (childWorld caller).selfBalance = caller.selfBalance := rfl

@[simp] theorem childWorld_events (caller : Verity.ContractState) :
    (childWorld caller).events = caller.events := rfl

@[simp] theorem childWorld_memory (caller : Verity.ContractState) (offset : Nat) :
    (childWorld caller).memory offset = 0 := rfl

@[simp] theorem childWorld_returndata (caller : Verity.ContractState) :
    (childWorld caller).returndata = [] := rfl

/-! ## Commit and rollback -/

/-- What the child wrote is what the caller keeps. -/
@[simp] theorem commitWorld_storageWords (caller child : Verity.ContractState) :
    (commitWorld caller child).storageWords = child.storageWords := rfl

@[simp] theorem commitWorld_events (caller child : Verity.ContractState) :
    (commitWorld caller child).events = child.events := rfl

@[simp] theorem commitWorld_sender (caller child : Verity.ContractState) :
    (commitWorld caller child).sender = caller.sender := rfl

@[simp] theorem commitWorld_thisAddress (caller child : Verity.ContractState) :
    (commitWorld caller child).thisAddress = caller.thisAddress := rfl

@[simp] theorem commitWorld_msgValue (caller child : Verity.ContractState) :
    (commitWorld caller child).msgValue = caller.msgValue := rfl

@[simp] theorem commitWorld_memory (caller child : Verity.ContractState) :
    (commitWorld caller child).memory = caller.memory := rfl

@[simp] theorem commitWorld_byteMemory (caller child : Verity.ContractState) :
    (commitWorld caller child).byteMemory = caller.byteMemory := rfl

@[simp] theorem commitWorld_calldata (caller child : Verity.ContractState) :
    (commitWorld caller child).calldata = caller.calldata := rfl

@[simp] theorem commitWorld_calldataSize (caller child : Verity.ContractState) :
    (commitWorld caller child).calldataSize = caller.calldataSize := rfl

theorem observe_failure (caller child post : Verity.ContractState) (result : DenoteResult)
    (data : List UInt8) (h : observe caller result child = .ok (false, post, data)) :
    post = caller ∧ result.revertData = some data := by
  unfold observe at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h

theorem observe_success (caller child post : Verity.ContractState) (result : DenoteResult)
    (data : List UInt8) (h : observe caller result child = .ok (true, post, data)) :
    post = commitWorld caller child ∧ data = returnBytes result ∧ result.success = true := by
  unfold observe at h
  split at h
  · cases h; exact ⟨rfl, rfl, by assumption⟩
  · split at h <;> cases h

/-! ## `run` is the target's raw entry on the caller's world -/

/-- When the target's dispatch selects `fn`, the delegated frame is `fn`'s body under the
target's layout, started in the caller's world. -/
theorem run_execute (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller : Verity.ContractState) (env : ByteCallEnvironment) (fn : FunctionSpec)
    (bindings : Env) (selector : Nat)
    (plan : planRaw oracle code.spec code.dispatch payload (frameContext caller) caller =
      .ok (.execute fn bindings selector)) :
    run oracle code payload caller env =
      observe caller
        (denoteSelectedWithWorld oracle code.spec fn bindings selector payload caller
          (childWorld caller) code.immutables env).1
        (denoteSelectedWithWorld oracle code.spec fn bindings selector payload caller
          (childWorld caller) code.immutables env).2 := by
  simp [run, plan]

/-- A payload the target rejects before any body runs reverts with no data. -/
theorem run_rejected (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller : Verity.ContractState) (env : ByteCallEnvironment) (result : DenoteResult)
    (plan : planRaw oracle code.spec code.dispatch payload (frameContext caller) caller =
      .ok (.revert result)) :
    run oracle code payload caller env = .ok (false, caller, []) := by
  simp [run, plan]

/-- A failed delegated frame leaves the caller's world as it was. -/
theorem run_failure_world (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller post : Verity.ContractState) (env : ByteCallEnvironment) (data : List UInt8)
    (h : run oracle code payload caller env = .ok (false, post, data)) : post = caller := by
  unfold run at h
  split at h
  · cases h
  · cases h; rfl
  · exact (observe_failure caller _ post _ data h).1

/-- A successful delegated frame returns to the caller's own frame: same memory, calldata and
call context. -/
theorem run_success_frame (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller post : Verity.ContractState) (env : ByteCallEnvironment) (data : List UInt8)
    (h : run oracle code payload caller env = .ok (true, post, data)) :
    post.sender = caller.sender ∧ post.thisAddress = caller.thisAddress ∧
      post.msgValue = caller.msgValue ∧ post.memory = caller.memory ∧
      post.byteMemory = caller.byteMemory ∧ post.calldata = caller.calldata ∧
      post.calldataSize = caller.calldataSize := by
  unfold run at h
  split at h
  · cases h
  · cases h
  · obtain ⟨rfl, -, -⟩ := observe_success caller _ post _ data h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The storage a successful delegated frame leaves in the caller is the storage the target's
body ended with. -/
theorem run_success_storage (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller post : Verity.ContractState) (env : ByteCallEnvironment) (data : List UInt8)
    (fn : FunctionSpec) (bindings : Env) (selector : Nat)
    (plan : planRaw oracle code.spec code.dispatch payload (frameContext caller) caller =
      .ok (.execute fn bindings selector))
    (h : run oracle code payload caller env = .ok (true, post, data)) :
    post.storageWords =
      (denoteSelectedWithWorld oracle code.spec fn bindings selector payload caller
        (childWorld caller) code.immutables env).2.storageWords := by
  rw [run_execute oracle code payload caller env fn bindings selector plan] at h
  obtain ⟨rfl, -, -⟩ := observe_success caller _ post _ data h
  rfl

/-! ## The adversary -/

theorem delegated_of_kind {codeAt : Nat → Option DelegateTarget} {request : Request}
    (kind : request.kind = .delegatecall) :
    delegated codeAt request = codeAt request.target := by
  simp [delegated, kind]

theorem delegated_other {codeAt : Nat → Option DelegateTarget} {request : Request}
    (kind : request.kind ≠ .delegatecall) : delegated codeAt request = none := by
  simp [delegated, kind]

/-- A request that is not a `DELEGATECALL` to known code is answered by `base`. -/
theorem adversary_respond_base (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Option Nat) (fuel : Nat)
    (request : Request) (world : Verity.ContractState)
    (unknown : delegated codeAt request = none) :
    (adversary oracle codeAt base gas fuel).respond request world = base.respond request world ∧
      (adversary oracle codeAt base gas fuel).accepts request world =
        base.accepts request world := by
  cases fuel with
  | zero => simp [adversary, unknown]
  | succ fuel => simp [adversary, answer, admits, unknown]

/-- A `DELEGATECALL` to known code is answered by running that code on the caller's world. -/
theorem adversary_respond_delegate (oracle : DenoteOracle)
    (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Option Nat) (fuel : Nat)
    (request : Request) (world : Verity.ContractState) (target : DelegateTarget)
    (response : Response Verity.ContractState Verity.StorageKey)
    (known : delegated codeAt request = some target)
    (frame : inFrame request world = true)
    (answer : respond oracle target request.calldata world
      { adversary := some (adversary oracle codeAt base gas fuel), gas := gas } = .ok response) :
    (adversary oracle codeAt base gas (fuel + 1)).respond request world = response ∧
      (adversary oracle codeAt base gas (fuel + 1)).accepts request world = true := by
  simp [adversary, DelegateCall.answer, admits, known, frame, answer]

/-- With no fuel left, a `DELEGATECALL` to known code is outside the domain. -/
theorem adversary_zero_rejects (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Option Nat)
    (request : Request) (world : Verity.ContractState) (target : DelegateTarget)
    (known : delegated codeAt request = some target) :
    (adversary oracle codeAt base gas 0).accepts request world = false := by
  simp [adversary, known]

end Compiler.CompilationModel.DelegateCall
