import Compiler.SolidityImport.StaticOracleMocks

/-! Explicit configurable recording call responder for differential validation
of value-free low-level `CALL`s. It mirrors `RecordingCallResponder` in
`Contracts/SolidityImportSmoke/ExternalCodeAndLowLevelCallResponder.sol`: slots
0..2 are the response value, failure flag and response length; every call reads
them, increments the call counter in slot 3 and records the calldata size and
first four calldata words in slots 4..8 before answering. A failed response rolls
those writes back; the accessed slots stay observable. Response bytes, writes and
accesses are computed from the current world and request, never copied from an
EVM trace. Gas equivalence is not claimed; campaigns supply ample real EVM gas.
-/
namespace Compiler.CompilationModel.SolidityImport.CallResponderMocks

open Denote DenoteByteExternalCalls ByteExternalCall StaticOracleMocks

/-- `calldataload(offset)`: 32 calldata bytes from `offset`, zero padded. -/
def calldataWord (calldata : Bytes) (offset : Nat) : Nat :=
  (List.range 32).foldl (fun word index => word * 256 + (calldata.getD (offset + index) 0).toNat) 0

/-- `world` with the listed storage words of `account` replaced. -/
def writeRecorded (world : Verity.ContractState) (account : Nat) (recorded : List (Nat × Nat)) :
    Verity.ContractState :=
  world.withStorageWords fun key =>
    match recorded.find? (fun (slot, _) => key == .contractSlot account slot) with
    | some (_, value) => Verity.Core.Uint256.ofNat value
    | none => world.storageWords key

/-- The responder's storage after one recorded call to `account`. -/
def record (world : Verity.ContractState) (account : Nat) (calldata : Bytes) :
    Verity.ContractState :=
  writeRecorded world account
    [(3, ((world.storageWords (.contractSlot account 3)).val + 1) % 2^256),
     (4, calldata.length), (5, calldataWord calldata 0), (6, calldataWord calldata 32),
     (7, calldataWord calldata 64), (8, calldataWord calldata 96)]

/-- Response of the configured accounts; empty accounts answer every call with
empty success and touch nothing. -/
def respond (accounts : List Nat) (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if request.value != 0 then .revert [] []
  else if accounts.contains request.target then
    -- A responder's fallback writes storage, which a `staticcall` forbids: the call fails.
    if request.kind != .call then .revert [] [] else
    let slot := fun index => (world.storageWords (.contractSlot request.target index)).val
    let touched := (List.range 9).map (Verity.StorageKey.contractSlot request.target)
    let data := responseBytes (slot 0) (slot 2)
    if slot 1 % 256 != 0 then .revert data touched
    else .success (record world request.target request.calldata) data touched
  else .success world [] []

/-- A `staticcall` reverts at a responder and succeeds without effect elsewhere. -/
theorem respond_staticcall_valid (accounts : List Nat) (request : Request)
    (world : Verity.ContractState) (hstatic : request.kind = .staticcall) :
    Response.valid request world (respond accounts request world) := by
  unfold respond
  by_cases hvalue : (request.value != 0) = true
  · simp [hvalue, Response.valid]
  · by_cases haccount : request.target ∈ accounts
    · simp [hvalue, haccount, hstatic, Response.valid,
        show (Kind.staticcall != Kind.call) = true from rfl]
    · simp [hvalue, haccount, Response.valid]

def environment (accounts : List Nat) (gas : Nat) (emptyAccounts : List Nat := []) :
    ByteCallEnvironment :=
  { gas := some gas
    adversary := some
      { respond := respond accounts
        -- The counter never overflows within a campaign; its wrap is outside the domain.
        accepts := fun request world =>
          (request.kind == .call || request.kind == .staticcall) && request.value == 0 &&
          request.target != world.thisAddress.val && !reservedPrecompile request.target &&
          (emptyAccounts.contains request.target ||
            (accounts.contains request.target &&
              (world.storageWords (.contractSlot request.target 3)).val + 1 < 2^256))
        valid := by
          intro request world
          by_cases hstatic : request.kind = .staticcall
          · exact respond_staticcall_valid accounts request world hstatic
          · cases respond accounts request world <;> simp [Response.valid, hstatic] } }

/-- The value-recording responder's storage after one recorded call to `account`
(slots 3..8 plus slot 9 for `callvalue()`). -/
def recordWithValue (world : Verity.ContractState) (account : Nat) (value : Nat)
    (calldata : Bytes) : Verity.ContractState :=
  writeRecorded world account
    [(3, ((world.storageWords (.contractSlot account 3)).val + 1) % 2^256),
     (4, calldata.length), (5, calldataWord calldata 0), (6, calldataWord calldata 32),
     (7, calldataWord calldata 64), (8, calldataWord calldata 96), (9, value % 2^256)]

/-- Response of the value-recording configured accounts; empty accounts answer every call
with empty success and touch nothing (value debit is already applied by Denote). -/
def respondWithValue (accounts : List Nat) (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if accounts.contains request.target then
    if request.kind != .call then .revert [] [] else
    let slot := fun index => (world.storageWords (.contractSlot request.target index)).val
    let touched := (List.range 10).map (Verity.StorageKey.contractSlot request.target)
    let data := responseBytes (slot 0) (slot 2)
    if slot 1 % 256 != 0 then .revert data touched
    else .success (recordWithValue world request.target request.value request.calldata) data touched
  else .success world [] []

/-- A `staticcall` reverts at a value-recording responder and succeeds without effect elsewhere. -/
theorem respondWithValue_staticcall_valid (accounts : List Nat) (request : Request)
    (world : Verity.ContractState) (hstatic : request.kind = .staticcall) :
    Response.valid request world (respondWithValue accounts request world) := by
  unfold respondWithValue
  by_cases haccount : request.target ∈ accounts
  · simp [haccount, hstatic, Response.valid,
      show (Kind.staticcall != Kind.call) = true from rfl]
  · simp [haccount, Response.valid]

def valueEnvironment (accounts : List Nat) (gas : Nat) (emptyAccounts : List Nat := []) :
    ByteCallEnvironment :=
  { gas := some gas
    adversary := some
      { respond := respondWithValue accounts
        accepts := fun request world =>
          (request.kind == .call || (request.kind == .staticcall && request.value == 0)) &&
          request.target != world.thisAddress.val && !reservedPrecompile request.target &&
          (emptyAccounts.contains request.target ||
            (accounts.contains request.target &&
              (world.storageWords (.contractSlot request.target 3)).val + 1 < 2^256))
        valid := by
          intro request world
          by_cases hstatic : request.kind = .staticcall
          · exact respondWithValue_staticcall_valid accounts request world hstatic
          · cases respondWithValue accounts request world <;> simp [Response.valid, hstatic] } }

/-- The first `length` bytes of big-endian words. -/
def wordsBytes (words : List Nat) (length : Nat) : Bytes :=
  (List.range length).map fun offset =>
    UInt8.ofNat (words.getD (offset / 32) 0 / 2 ^ (8 * (31 - offset % 32)) % 256)

/-- `RecordingReplyResponder` in `Contracts/SolidityImportSmoke/RecordingReplyResponder.sol`:
slot 0 holds the flags (bit 0: the answer reverts; bit 1: a view answer, given without
recording, so a `staticcall` gets it too; bit 2: a request of exactly four calldata bytes gets a
view answer holding the counter as one word), slot 1 the reply length `≤ 256`, slots 2..9 the
reply words; a recording answer increments the counter in slot 10 and records the calldata
size, the first four calldata words and `callvalue()` in slots 11..16. -/
def recordReply (world : Verity.ContractState) (account : Nat) (value : Nat) (calldata : Bytes) :
    Verity.ContractState :=
  writeRecorded world account
    [(10, ((world.storageWords (.contractSlot account 10)).val + 1) % 2^256),
     (11, calldata.length), (12, calldataWord calldata 0), (13, calldataWord calldata 32),
     (14, calldataWord calldata 64), (15, calldataWord calldata 96), (16, value % 2^256)]

/-- Response of the reply-recording configured accounts: the configured raw reply, returned or
reverted with; empty accounts answer every call with empty success and touch nothing (value
debit is already applied by Denote). -/
def respondWithReply (accounts : List Nat) (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if accounts.contains request.target then
    let slot := fun index => (world.storageWords (.contractSlot request.target index)).val
    let touched := (List.range 17).map (Verity.StorageKey.contractSlot request.target)
    let data := wordsBytes ((List.range 8).map fun word => slot (2 + word)) (slot 1)
    if slot 0 / 4 % 2 == 1 && request.calldata.length == 4 then
      .success world (wordsBytes [slot 10] 32) touched
    else if slot 0 / 2 % 2 == 1 then
      if slot 0 % 2 == 1 then .revert data touched else .success world data touched
    else if request.kind != .call then .exceptional touched
    else if slot 0 % 2 == 1 then .revert data touched
    else .success (recordReply world request.target request.value request.calldata) data touched
  else .success world [] []

/-- A `staticcall` commits only the world it started from. -/
theorem respondWithReply_staticcall_valid (accounts : List Nat) (request : Request)
    (world : Verity.ContractState) (hstatic : request.kind = .staticcall) :
    Response.valid request world (respondWithReply accounts request world) := by
  unfold respondWithReply
  by_cases haccount : request.target ∈ accounts
  · simp only [haccount, List.contains_iff_mem, ite_true]
    split
    · simp [Response.valid]
    · split
      · split <;> simp [Response.valid]
      · split <;> (try split) <;>
          simp_all [Response.valid, show (Kind.staticcall != Kind.call) = true from rfl]
  · simp [haccount, Response.valid]

/-- Every configured reply responder holds a reply of at most 256 bytes and an unsaturated
counter. -/
def replyWellFormed (world : Verity.ContractState) (account : Nat) : Bool :=
  (world.storageWords (.contractSlot account 1)).val ≤ 256 &&
    (world.storageWords (.contractSlot account 10)).val + 1 < 2^256

def replyEnvironment (accounts : List Nat) (gas : Nat) (emptyAccounts : List Nat := []) :
    ByteCallEnvironment :=
  { gas := some gas
    adversary := some
      { respond := respondWithReply accounts
        accepts := fun request world =>
          (request.kind == .call || (request.kind == .staticcall && request.value == 0)) &&
          request.target != world.thisAddress.val && !reservedPrecompile request.target &&
          (emptyAccounts.contains request.target ||
            (accounts.contains request.target && replyWellFormed world request.target))
        valid := by
          intro request world
          by_cases hstatic : request.kind = .staticcall
          · exact respondWithReply_staticcall_valid accounts request world hstatic
          · cases respondWithReply accounts request world <;> simp [Response.valid, hstatic] } }

private def decimal (value : Lean.Json) : Except String Nat := do
  let text ← value.getStr?
  let some n := text.toNat? | throw "call responder mock expects decimal words"
  unless n < 2^256 do throw "call responder mock word exceeds uint256"
  return n

/-- Parse `recording-call-responder-v1`, `recording-value-call-responder-v1` or
`recording-reply-responder-v1`; every other program is configured by
`StaticOracleMocks.configure`. The account lists are a code deployment model, not inferred
from requested slots. -/
def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "recording-call-responder-v1" ||
      program == "recording-value-call-responder-v1" ||
      program == "recording-reply-responder-v1" do
    return ← StaticOracleMocks.configure input
  let caller ← decimal (← input.getObjVal? "account")
  let accounts ← (← (← config.getObjVal? "accounts").getArr?).toList.mapM fun entry => do
    let address ← decimal entry
    unless address < 2^160 && !reservedPrecompile address && address != caller do
      throw "invalid call responder mock account"
    return address
  unless accounts.eraseDups.length == accounts.length do throw "duplicate call responder account"
  let emptyAccounts ← (← (← config.getObjVal? "emptyAccounts").getArr?).toList.mapM fun entry => do
    let address ← decimal entry
    unless address < 2^160 && !reservedPrecompile address && address != caller &&
        !accounts.contains address do
      throw "invalid empty call responder account"
    return address
  unless emptyAccounts.eraseDups.length == emptyAccounts.length do
    throw "duplicate empty call responder account"
  let gas ← decimal (← config.getObjVal? "gas")
  if program == "recording-value-call-responder-v1" then
    return valueEnvironment accounts gas emptyAccounts
  if program == "recording-reply-responder-v1" then
    return replyEnvironment accounts gas emptyAccounts
  return environment accounts gas emptyAccounts

end Compiler.CompilationModel.SolidityImport.CallResponderMocks
