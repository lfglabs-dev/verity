import Verity.Core.Model.Denote

/-! Transaction boundaries for the differential Denote adapter. These helpers
execute the real model semantics. They do not encode events or recover access
traces; the adapter must provide those before claiming complete observations. -/
namespace Compiler.CompilationModel.SolidityImport.Transactions
open Denote Verity.Core

/-- Transient keys can be parked under another account during external calls. -/
def isTransientKey : Verity.StorageKey → Bool
  | .transient _ => true
  | .transientMapChain _ _ => true
  | .scoped _ key => isTransientKey key
  | _ => false

/-- Start a fresh top-level frame while preserving persistent world state.
The caller supplies the explicit transaction environment in `world` first.
Dispatch and ABI decoding are separate adapter obligations; the call's value is credited by
`enterFrame`, and this world is what a reverting frame rolls back to. -/
def beginTransaction (world : Verity.ContractState) : Verity.ContractState :=
  let fresh := world.withStorageWords fun key =>
    if isTransientKey key then 0 else world.storageWords key
  { fresh with
    memory := fun _ => 0
    byteMemory := DenoteMemory.Memory.empty
    returndata := []
    events := []
    calls := [] }

/-- The call's value, credited to the executing account before its code runs. The EVM moves
`msg.value` to the callee as part of the call, so a payable function reads its own payment in
`address(this).balance`; both views of the account's balance take it (`selfBalance`, which the
statements read, and the account entry the `CREATE` paths debit). A frame that reverts gives the
value back, which is why the rollback point of `executeBody` is not this world. -/
def creditCallValue (world : Verity.ContractState) : Verity.ContractState :=
  let account := world.accountWorld world.thisAddress
  { world with
    selfBalance := world.selfBalance + world.msgValue
    accountWorld := Verity.Core.AccountWorld.write world.accountWorld world.thisAddress
      { account with balance := account.balance + world.msgValue } }

/-- The world a top-level frame runs its code in: a fresh frame (`beginTransaction`) that holds
the call's value (`creditCallValue`). A transaction with `msgValue = 0` enters the world of
`beginTransaction`. -/
def enterFrame (world : Verity.ContractState) : Verity.ContractState :=
  creditCallValue (beginTransaction world)

structure FrameResult where
  success : Bool
  data : List UInt8
  world : Verity.ContractState
  invalid : Bool := false

/-- Preserve exact bytes and select the committed or rolled-back world.
A payload-free Denote failure is an instrumentation error, never an invented
empty revert. Events remain in the returned world for subsequent ABI encoding. -/
def finishFrame (initial : Verity.ContractState) : StmtOutcome → Except String FrameResult
  | .continue _ => .error "Denote frame fell through without an explicit return"
  | .stop final =>
      if final.observedStop then .ok ⟨true, [], final.world, false⟩ else
      -- A byte-level return carries the exact bytes, whatever their length; the word
      -- projection below is the older ABI path and is only consulted when no byte return ran.
      match final.observedReturnBytes with
      | some bytes => .ok ⟨true, bytes, final.world, false⟩
      | none =>
        match final.observedReturnWords with
        | none => .error "Denote frame stopped without an explicit return observation"
        | some words => .ok ⟨true, words.flatMap wordBytes, final.world, false⟩
  | .return value final => .ok ⟨true, wordBytes value, final.world, false⟩
  | .revert => .error "Denote failure has no exact revert payload"
  | .revertWithData bytes => .ok ⟨false, bytes, initial, false⟩
  | .invalid => .ok ⟨false, [], initial, true⟩

/-- Execute a body through Denote, after installing fresh frame-local state and crediting the
call's value (`enterFrame`). A reverting frame rolls back to `beginTransaction world`, the world
before the value moved: the persistent state the next transaction starts from keeps no value of
a failed call.
This function is a frame runner, not yet a full ABI/dispatch transaction runner.
`immutables` are the deployed contract's immutable values: fixed at deployment, so a caller
that runs several transactions passes the same function to each. The frame's selector is
`world.selector`, the one `EntryPointInvariants.DecodedCall` decodes the arguments with, so
`msg.sig` and calldata word 0 read the call's own selector. (Calldata offsets 1 to 3 are a
separate question: `Denote.calldataloadWord` reads them as `0`.) -/
def executeBody (oracle : DenoteOracle) (fields : List Field)
    (world : Verity.ContractState) (bindings : Env) (body : List Stmt)
    (errors : List ErrorDef := []) (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) :
    Except String FrameResult :=
  let initial := beginTransaction world
  finishFrame initial (execStmtList oracle fields
    (.enter
      { world := enterFrame world, bindings, errors, immutable := immutables,
        selector := initial.selector,
        byteCallAdversary := byteCalls.adversary, byteCallGas := byteCalls.gas,
        selfDelegate := byteCalls.selfDelegate }) body)

@[simp] theorem enterFrame_storage (world : Verity.ContractState) (key : Verity.StorageKey) :
    (enterFrame world).storageWords key = (beginTransaction world).storageWords key := rfl

@[simp] theorem enterFrame_msgValue (world : Verity.ContractState) :
    (enterFrame world).msgValue = world.msgValue := rfl

@[simp] theorem enterFrame_selector (world : Verity.ContractState) :
    (enterFrame world).selector = world.selector := rfl

@[simp] theorem enterFrame_events (world : Verity.ContractState) :
    (enterFrame world).events = [] := rfl

@[simp] theorem beginTransaction_storage (world : Verity.ContractState) (slot : Nat) :
    (beginTransaction world).storageWords (.slot slot) = world.storageWords (.slot slot) := rfl

@[simp] theorem beginTransaction_accounts (world : Verity.ContractState) :
    (beginTransaction world).accountWorld = world.accountWorld := rfl

/-- The existing canonical frame rollback restores code/nonces/balances along
with storage, rather than retaining a successful child creation. -/
theorem finishFrame_revert_accounts (initial : Verity.ContractState) (bytes : List UInt8) :
    (finishFrame initial (.revertWithData bytes)).map (fun result => result.world.accountWorld) =
      .ok initial.accountWorld := rfl

@[simp] theorem beginTransaction_foreignStorage (world : Verity.ContractState)
    (account slot : Nat) :
    (beginTransaction world).storageWords (.contractSlot account slot) =
      world.storageWords (.contractSlot account slot) := rfl

@[simp] theorem beginTransaction_transient (world : Verity.ContractState) (slot : Nat) :
    (beginTransaction world).storageWords (.transient slot) = 0 := rfl

@[simp] theorem beginTransaction_parkedTransient (world : Verity.ContractState)
    (account slot : Nat) :
    (beginTransaction world).storageWords (.scoped account (.transient slot)) = 0 := rfl

/-- Rollback retains the original persistent world and exact revert bytes. -/
theorem finishFrame_revert (initial : Verity.ContractState) (bytes : List UInt8) :
    finishFrame initial (.revertWithData bytes) = .ok ⟨false, bytes, initial, false⟩ := rfl

/-- An explicit `INVALID` (`0xfe`) rolls back to `initial` with empty return bytes and
`invalid = true`, strictly distinct from an ordinary empty `REVERT`. -/
theorem finishFrame_invalid (initial : Verity.ContractState) :
    finishFrame initial .invalid = .ok ⟨false, [], initial, true⟩ := rfl

end Compiler.CompilationModel.SolidityImport.Transactions
