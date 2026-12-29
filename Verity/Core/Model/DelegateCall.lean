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

Not modelled: gas, the 63/64 rule and the 1024 call depth. The enclosing frame is assumed
non-static: `ContractState` has no static flag, so a delegated frame entered under an outer
`STATICCALL` is not represented.

A payload the raw entry cannot decode, a failure without exact revert bytes and exhausted nesting
fuel are outside the adversary's domain (`accepts = false`). `Denote` ends the calling frame of
such a request as `StmtOutcome.revert`, a failure with no revert data: its marker for an outcome
it did not compute. Such a run never succeeds and never carries invented bytes.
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

/-- Every revert `Denote.planRaw` decides before a body runs carries exactly empty data: the `[]`
of a rejected payload is that result's own payload. -/
theorem planRaw_revert_data (oracle : DenoteOracle) (spec : CompilationModel)
    (dispatch : SourceDispatch) (bytes : List UInt8) (tx : DenoteTransaction)
    (world : Verity.ContractState) (result : DenoteResult)
    (plan : planRaw oracle spec dispatch bytes tx world = .ok (.revert result)) :
    result.success = false ∧ result.revertData = some [] := by
  unfold planRaw at plan
  repeat' split at plan
  all_goals first
    | (cases plan; exact ⟨rfl, rfl⟩)
    | cases plan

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

/-! ## The `delegatecall` statement runs the target's code -/

/-- The bytes a memory call sends: `inSize` bytes of the caller's memory at `inOffset`. -/
def memoryPayload (world : Verity.ContractState) (inOffset inSize : Nat) : List UInt8 :=
  (List.range inSize).map fun index => UInt8.ofNat (world.physicalByte (inOffset + index)).val

/-- The request `Denote` builds for `delegatecall(gas(), target, inOffset, inSize, _, _)`. -/
def delegateRequest (world : Verity.ContractState) (target inOffset inSize gas : Nat) : Request :=
  { kind := .delegatecall
    caller := world.sender.val
    target := target % 2 ^ 160
    value := world.msgValue.val
    gas := gas
    calldata := memoryPayload world inOffset inSize }

theorem respond_code (oracle : DenoteOracle) (code : DelegateCode) (payload : List UInt8)
    (caller post : Verity.ContractState) (env : ByteCallEnvironment) (ok : Bool)
    (data : List UInt8) (h : run oracle code payload caller env = .ok (ok, post, data)) :
    respond oracle (.code code) payload caller env =
      .ok (if ok then .success post data [] else .revert data []) := by
  cases ok <;> simp [respond, h]

/-- `Denote`'s request is made from its own frame. -/
theorem delegateRequest_inFrame (world : Verity.ContractState) (target inOffset inSize gas : Nat) :
    inFrame (delegateRequest world target inOffset inSize gas) world = true := by
  simp [inFrame, delegateRequest]

theorem delegateRequest_delegated (codeAt : Nat → Option DelegateTarget)
    (world : Verity.ContractState) (target inOffset inSize gas : Nat) :
    delegated codeAt (delegateRequest world target inOffset inSize gas) =
      codeAt (target % 2 ^ 160) := by
  simp [delegated, delegateRequest]

/-- The checked boundary observes exactly the delegated run. -/
theorem adversary_executeChecked (oracle : DenoteOracle) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas : Option Nat) (fuel : Nat)
    (request : Request) (world : Verity.ContractState) (target : DelegateTarget)
    (response : Response Verity.ContractState Verity.StorageKey)
    (known : delegated codeAt request = some target)
    (frame : inFrame request world = true)
    (answer : respond oracle target request.calldata world
      { adversary := some (adversary oracle codeAt base gas fuel), gas := gas } = .ok response) :
    ByteExternalCall.executeChecked (adversary oracle codeAt base gas (fuel + 1)) request world =
      .ok { success := response.succeeded
            world := response.commit world
            returndata := response.returndata
            touched := response.accesses } := by
  have both := adversary_respond_delegate oracle codeAt base gas fuel request world target
    response known frame answer
  rw [ByteExternalCall.executeChecked_agrees _ _ _ both.2]
  simp [ByteExternalCall.execute, both.1]

/-- Under `adversary`, `delegatecall(gas(), target, inOffset, inSize, outOffset, outSize)` to
known code continues in the world the target's code left: `resultVar` is the success bit, the
return data is installed and its first `min outSize returndatasize` bytes are copied out. -/
theorem delegatecall_runs_target (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas fuel : Nat)
    (resultVar : String) (args : List Expr) (target inOffset inSize outOffset outSize : Nat)
    (code : DelegateCode) (ok : Bool) (post : Verity.ContractState) (data : List UInt8)
    (adv : state.byteCallAdversary = some (adversary oracle codeAt base (some gas) (fuel + 1)))
    (allowance : state.byteCallGas = some gas)
    (evaluated : evalExprList oracle fields state args =
      some [target, inOffset, inSize, outOffset, outSize])
    (inRange : ((inSize != 0 && yulMemoryCallRangeLimit < inOffset + inSize) ||
      (outSize != 0 && yulMemoryCallRangeLimit < outOffset + outSize)) = false)
    (known : codeAt (target % 2 ^ 160) = some (.code code))
    (ran : run oracle code (memoryPayload state.world inOffset inSize) state.world
      { adversary := some (adversary oracle codeAt base (some gas) fuel), gas := some gas } =
        .ok (ok, post, data)) :
    executeByteYulMemoryCallWithKind oracle fields state .delegatecall resultVar args =
      .ok (.continue { state with
        world := { post.copyPhysicalMemory (rawPhysicalByte data) outOffset 0
          (Nat.min outSize data.length) with rawReturndata := some data }
        bindings := bindValue state.bindings resultVar (if ok then 1 else 0)
        byteCallAccesses := state.byteCallAccesses ++ [] }, []) := by
  have checked := adversary_executeChecked oracle codeAt base (some gas) fuel
    (delegateRequest state.world target inOffset inSize gas) state.world (.code code) _
    (by rw [delegateRequest_delegated, known]) (delegateRequest_inFrame _ _ _ _ _)
    (respond_code oracle code _ state.world post _ ok data ran)
  have unchanged : ok = false → post = state.world := fun failed =>
    run_failure_world oracle code _ state.world post _ data (failed ▸ ran)
  have same : (ByteExternalCall.Kind.delegatecall == ByteExternalCall.Kind.delegatecall) = true :=
    rfl
  unfold executeByteYulMemoryCallWithKind
  simp only [adv, allowance, evaluated, inRange]
  cases ok
  · obtain rfl := unchanged rfl
    simp [delegateRequest, memoryPayload, Response.succeeded, Response.commit,
      Response.returndata, Response.accesses] at checked
    simp [same, checked, Functor.map, Except.map]
  · simp [delegateRequest, memoryPayload, Response.succeeded, Response.commit,
      Response.returndata, Response.accesses] at checked
    simp [same, checked, Functor.map, Except.map]

/-! ## The `delegatecall` statement, and a body that forwards the whole calldata -/

theorem delegateModule_beq (resultVar : String) :
    (Compiler.ECM.YulMemoryDelegateCall.module resultVar ==
      Compiler.ECM.YulMemoryDelegateCall.module resultVar) = true := by
  simp only [BEq.beq, Compiler.ECM.YulMemoryDelegateCall.module, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first
    | rfl
    | (simp [List.beq]; done)
    | (simp [instBEqOption.beq]; done)

theorem memoryPayload_copy (world : Verity.ContractState) (bytes : List UInt8) :
    memoryPayload (world.copyPhysicalMemory (rawPhysicalByte bytes) 0 0 bytes.length) 0
      bytes.length = bytes := by
  apply List.ext_getElem
  · simp [memoryPayload]
  · intro index inRange _
    have inBytes : index < bytes.length := by simpa [memoryPayload] using inRange
    have read := InitCodeExecution.copyFrom_readByte_at world.byteMemory (rawPhysicalByte bytes)
      0 0 bytes.length ⟨index, inBytes⟩
    simp only [Nat.zero_add] at read
    simp [memoryPayload, Verity.ContractState.physicalByte,
      Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, read,
      rawPhysicalByte, inBytes]

theorem delegatecall_stmt_runs_target (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas fuel : Nat)
    (resultVar : String) (args : List Expr) (target inOffset inSize outOffset outSize : Nat)
    (code : DelegateCode) (ok : Bool) (post : Verity.ContractState) (data : List UInt8)
    (adv : state.byteCallAdversary = some (adversary oracle codeAt base (some gas) (fuel + 1)))
    (allowance : state.byteCallGas = some gas)
    (evaluated : evalExprList oracle fields state args =
      some [target, inOffset, inSize, outOffset, outSize])
    (inBound : inSize = 0 ∨ inOffset + inSize ≤ yulMemoryCallRangeLimit)
    (outBound : outSize = 0 ∨ outOffset + outSize ≤ yulMemoryCallRangeLimit)
    (other : (target % 2 ^ 160 == state.world.thisAddress.val) = false)
    (known : codeAt (target % 2 ^ 160) = some (.code code))
    (ran : run oracle code (memoryPayload state.world inOffset inSize) state.world
      { adversary := some (adversary oracle codeAt base (some gas) fuel), gas := some gas } =
        .ok (ok, post, data)) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.YulMemoryDelegateCall.module resultVar) args) =
      .continue { state with
        world := { post.copyPhysicalMemory (rawPhysicalByte data) outOffset 0
          (Nat.min outSize data.length) with rawReturndata := some data }
        bindings := bindValue state.bindings resultVar (if ok then 1 else 0)
        byteCallAccesses := state.byteCallAccesses ++ [] } := by
  have inner := delegatecall_runs_target oracle fields state codeAt base gas fuel resultVar args
    target inOffset inSize outOffset outSize code ok post data adv allowance evaluated
    (by rcases inBound with h | h <;> rcases outBound with h' | h' <;> simp [h, h'] <;> omega)
    known ran
  have transport : (Compiler.ECM.YulMemoryDelegateCall.module resultVar).byteTransport =
      some (.yulMemoryDelegateCall resultVar) := rfl
  have range : ((decide (inSize > 0) && decide (yulMemoryCallRangeLimit < inOffset + inSize)) ||
      (decide (outSize > 0) && decide (yulMemoryCallRangeLimit < outOffset + outSize))) = false := by
    rcases inBound with h | h <;> rcases outBound with h' | h' <;> simp [h, h'] <;> omega
  simp only [execStmt, transport]
  simp [executeByteYulMemoryDelegateCall, delegateModule_beq, evaluated, range, other, inner]


/-- Copy the frame's calldata to memory, `delegatecall` `target` with it, then return what it
returned or revert with what it reverted with. -/
def forwarder (resultVar : String) (target : Expr) : List Stmt :=
  [ .ecm Compiler.ECM.RawCalldataCopy.module [.literal 0],
    .ecm (Compiler.ECM.YulMemoryDelegateCall.module resultVar)
      [target, .literal 0, .calldatasize, .literal 0, .literal 0],
    .ite (.logicalNot (.eq (.localVar resultVar) (.literal 0)))
      [.returnReturndata] [.revertReturndata],
    .stop ]

/-- The frame once its calldata is in memory at offset 0. -/
def afterCopy (state : DenoteState) (bytes : List UInt8) : DenoteState :=
  { state with
    world := state.world.copyPhysicalMemory (rawPhysicalByte bytes) 0 0 bytes.length }

/-- The frame once the target has answered: the world its code left, its return data, and the
success bit in `resultVar`. -/
def afterCall (state : DenoteState) (bytes : List UInt8) (resultVar : String) (ok : Bool)
    (post : Verity.ContractState) (data : List UInt8) : DenoteState :=
  { afterCopy state bytes with
    world := { post.copyPhysicalMemory (rawPhysicalByte data) 0 0 (Nat.min 0 data.length) with
      rawReturndata := some data }
    bindings := bindValue state.bindings resultVar (if ok then 1 else 0)
    byteCallAccesses := state.byteCallAccesses ++ [] }

theorem calldataCopy_stmt (oracle : DenoteOracle) (fields : List Field) (state : DenoteState)
    (bytes : List UInt8) (raw : state.rawCalldata = some bytes)
    (size : state.world.calldataSize.val = bytes.length)
    (small : bytes.length ≤ yulMemoryCallRangeLimit) :
    execStmt oracle fields state (.ecm Compiler.ECM.RawCalldataCopy.module [.literal 0]) =
      .continue (afterCopy state bytes) := by
  have transport : Compiler.ECM.RawCalldataCopy.module.byteTransport = some .rawCalldataCopy :=
    rfl
  have same : (Compiler.ECM.RawCalldataCopy.module == Compiler.ECM.RawCalldataCopy.module) =
      true := by decide
  simp only [execStmt, transport]
  simp [executeRawCalldataCopy, same, raw, evalExprList, evalExpr, wordNormalize, size, afterCopy,
    Nat.not_lt.mpr small, pure, Except.pure]

/-- Binding a name makes it the value read back. -/
theorem lookupValue_bindValue (bindings : Env) (name : String) (value : Nat) :
    lookupValue (bindValue bindings name value) name = value := by
  simp [lookupValue, bindValue]

/-- The forwarder is the target's code run on the caller's world with the caller's exact
calldata: it stops with the bytes that code returned, in the world it left, or reverts with the
bytes it reverted with. -/
theorem forwarder_runs_target (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas fuel : Nat)
    (resultVar : String) (targetExpr : Expr) (bytes : List UInt8) (target : Nat)
    (code : DelegateCode) (ok : Bool) (post : Verity.ContractState) (data : List UInt8)
    (adv : state.byteCallAdversary = some (adversary oracle codeAt base (some gas) (fuel + 1)))
    (allowance : state.byteCallGas = some gas)
    (raw : state.rawCalldata = some bytes)
    (size : state.world.calldataSize.val = bytes.length)
    (small : bytes.length ≤ yulMemoryCallRangeLimit)
    (targetValue : evalExpr oracle fields (afterCopy state bytes) targetExpr = some target)
    (other : (target % 2 ^ 160 == state.world.thisAddress.val) = false)
    (known : codeAt (target % 2 ^ 160) = some (.code code))
    (ran : run oracle code bytes (afterCopy state bytes).world
      { adversary := some (adversary oracle codeAt base (some gas) fuel), gas := some gas } =
        .ok (ok, post, data)) :
    execStmtList oracle fields state (forwarder resultVar targetExpr) =
      if ok then
        .stop { afterCall state bytes resultVar ok post data with
          observedReturnBytes := some data, observedStop := false }
      else .revertWithData data := by
  have copy := calldataCopy_stmt oracle fields state bytes raw size small
  have evaluated : evalExprList oracle fields (afterCopy state bytes)
      [targetExpr, .literal 0, .calldatasize, .literal 0, .literal 0] =
        some [target, 0, bytes.length, 0, 0] := by
    simp [evalExprList, evalExpr, targetValue, wordNormalize]
    exact size
  have call := delegatecall_stmt_runs_target oracle fields (afterCopy state bytes) codeAt base
    gas fuel resultVar _ target 0 bytes.length 0 0 code ok post data adv allowance evaluated
    (Or.inr (by simpa using small)) (Or.inl rfl) other known
    (by rw [show (afterCopy state bytes).world = state.world.copyPhysicalMemory
      (rawPhysicalByte bytes) 0 0 bytes.length from rfl, memoryPayload_copy]; exact ran)
  simp only [forwarder, execStmtList, copy, call]
  cases ok <;>
    simp [execStmt, execStmtList, evalExpr, lookupValue_bindValue, boolWord, wordNormalize,
      afterCall, afterCopy]

/-- `forwarder` with the copy written as the `calldatacopy` statement. -/
def calldatacopyForwarder (resultVar : String) (target : Expr) : List Stmt :=
  [ .calldatacopy (.literal 0) (.literal 0) .calldatasize,
    .ecm (Compiler.ECM.YulMemoryDelegateCall.module resultVar)
      [target, .literal 0, .calldatasize, .literal 0, .literal 0],
    .ite (.logicalNot (.eq (.localVar resultVar) (.literal 0)))
      [.returnReturndata] [.revertReturndata],
    .stop ]

/-- In a raw frame, `calldatacopy(0, 0, calldatasize())` puts the frame's exact bytes in memory. -/
theorem calldatacopy_stmt (oracle : DenoteOracle) (fields : List Field) (state : DenoteState)
    (bytes : List UInt8) (raw : state.rawCalldata = some bytes)
    (size : state.world.calldataSize.val = bytes.length) :
    execStmt oracle fields state (.calldatacopy (.literal 0) (.literal 0) .calldatasize) =
      .continue (afterCopy state bytes) := by
  simp [execStmt, evalExpr, wordNormalize, raw, size, afterCopy]

/-- `forwarder_runs_target` for the body that copies with the `calldatacopy` statement. -/
theorem calldatacopyForwarder_runs_target (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (codeAt : Nat → Option DelegateTarget)
    (base : Adversary Verity.ContractState Verity.StorageKey) (gas fuel : Nat)
    (resultVar : String) (targetExpr : Expr) (bytes : List UInt8) (target : Nat)
    (code : DelegateCode) (ok : Bool) (post : Verity.ContractState) (data : List UInt8)
    (adv : state.byteCallAdversary = some (adversary oracle codeAt base (some gas) (fuel + 1)))
    (allowance : state.byteCallGas = some gas)
    (raw : state.rawCalldata = some bytes)
    (size : state.world.calldataSize.val = bytes.length)
    (small : bytes.length ≤ yulMemoryCallRangeLimit)
    (targetValue : evalExpr oracle fields (afterCopy state bytes) targetExpr = some target)
    (other : (target % 2 ^ 160 == state.world.thisAddress.val) = false)
    (known : codeAt (target % 2 ^ 160) = some (.code code))
    (ran : run oracle code bytes (afterCopy state bytes).world
      { adversary := some (adversary oracle codeAt base (some gas) fuel), gas := some gas } =
        .ok (ok, post, data)) :
    execStmtList oracle fields state (calldatacopyForwarder resultVar targetExpr) =
      if ok then
        .stop { afterCall state bytes resultVar ok post data with
          observedReturnBytes := some data, observedStop := false }
      else .revertWithData data := by
  have copy := calldatacopy_stmt oracle fields state bytes raw size
  have evaluated : evalExprList oracle fields (afterCopy state bytes)
      [targetExpr, .literal 0, .calldatasize, .literal 0, .literal 0] =
        some [target, 0, bytes.length, 0, 0] := by
    simp [evalExprList, evalExpr, targetValue, wordNormalize]
    exact size
  have call := delegatecall_stmt_runs_target oracle fields (afterCopy state bytes) codeAt base
    gas fuel resultVar _ target 0 bytes.length 0 0 code ok post data adv allowance evaluated
    (Or.inr (by simpa using small)) (Or.inl rfl) other known
    (by rw [show (afterCopy state bytes).world = state.world.copyPhysicalMemory
      (rawPhysicalByte bytes) 0 0 bytes.length from rfl, memoryPayload_copy]; exact ran)
  simp only [calldatacopyForwarder, execStmtList, copy, call]
  cases ok <;>
    simp [execStmt, execStmtList, evalExpr, lookupValue_bindValue, boolWord, wordNormalize,
      afterCall, afterCopy]

end Compiler.CompilationModel.DelegateCall
