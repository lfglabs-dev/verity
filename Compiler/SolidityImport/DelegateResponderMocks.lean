import Compiler.SolidityImport.CallResponderMocks

/-! Explicit configurable delegate-target responder for differential validation of low-level
`delegatecall`. It mirrors `LowLevelDelegatecallTarget` in
`Contracts/SolidityImportSmoke/LowLevelDelegatecallSequence.sol`, whose code runs in the frame of
whoever calls it:

* calldata of at least four bytes starting with the configured view selector answers the target's
  configured word (32 bytes), and reverts with no data when the request carries value (the view
  function is not payable);
* any other calldata runs the fallback, which reads the operation from byte `0` (`0` when the
  calldata is empty) and two words from byte offsets `1` and `33`, zero padded:
  `1` stores the second word at the slot named by the first; `2` reverts with `a` pattern bytes
  `(0xc0 + i) % 256`; `3` returns `a` pattern bytes `(1 + i) % 256`; `4` stores `CALLER` at slot
  `2` and `CALLVALUE` at slot `3`; `7` halts exceptionally; every other operation returns nothing.

Under `delegatecall` the stores land in the executing account's own storage (`.slot`, kept
coherent with its account world by `writePhysicalSlot`), and `CALLER` / `CALLVALUE` are the outer
frame's. Under `call` they land in the target's storage. Under `staticcall` a store halts. Accounts
listed as empty have no code and answer every request with empty success. Response bytes and
writes are computed from the request and the world, never copied from an EVM trace. Gas
equivalence is not claimed; campaigns supply ample real EVM gas.
-/
namespace Compiler.CompilationModel.SolidityImport.DelegateResponderMocks

open Denote DenoteByteExternalCalls ByteExternalCall StaticOracleMocks CallResponderMocks

/-- A deployed delegate target and the word its view function answers. -/
structure Target where
  account : Nat
  word : Nat

/-- The campaign's deployment model. -/
structure Config where
  targets : List Target
  emptyAccounts : List Nat
  viewSelector : Nat

/-- What the target's code does with one request. -/
inductive Outcome where
  | ok (writes : List (Nat × Nat)) (data : Bytes)
  | fail (data : Bytes)
  | halt

/-- `count` bytes `(base + i) % 256`. -/
def patternBytes (base count : Nat) : Bytes :=
  (List.range count).map fun index => UInt8.ofNat ((base + index) % 256)

/-- The fallback operation byte (`0` for empty calldata). -/
def operation (calldata : Bytes) : Nat :=
  (calldata.head?.map UInt8.toNat).getD 0

/-- The target's code on `request`, before its writes are placed in a storage world. -/
def outcome (word viewSelector : Nat) (request : Request) : Outcome :=
  let calldata := request.calldata
  if 4 ≤ calldata.length && calldataWord calldata 0 / 2 ^ 224 == viewSelector then
    if request.value != 0 then .fail [] else .ok [] (wordsBytes [word] 32)
  else
    let a := calldataWord calldata 1
    let b := calldataWord calldata 33
    match operation calldata with
    | 1 => .ok [(a, b)] []
    | 2 => .fail (patternBytes 0xc0 a)
    | 3 => .ok [] (patternBytes 1 a)
    | 4 => .ok [(2, request.caller), (3, request.value)] []
    | 7 => .halt
    | _ => .ok [] []

/-- The storage key a store of the target's code writes under `request`. -/
def storeKey (request : Request) (slot : Nat) : Verity.StorageKey :=
  if request.kind == .delegatecall then .slot slot else .contractSlot request.target slot

/-- `world` after the target's stores under `request`. -/
def applyWrites (request : Request) (world : Verity.ContractState)
    (writes : List (Nat × Nat)) : Verity.ContractState :=
  writes.foldl (fun current (slot, value) =>
    if request.kind == .delegatecall then
      current.writePhysicalSlot slot (Verity.Core.Uint256.ofNat value)
    else writeRecorded current request.target [(slot, value)]) world

/-- Response of the configured accounts; unconfigured accounts are outside `accepts`. -/
def respond (config : Config) (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if config.emptyAccounts.contains request.target then .success world [] [] else
  match config.targets.find? (·.account == request.target) with
  | none => .success world [] []
  | some target =>
      match outcome target.word config.viewSelector request with
      | .ok writes data =>
          if request.kind == .staticcall && !writes.isEmpty then .exceptional []
          else .success (applyWrites request world writes) data
            (writes.map fun (slot, _) => storeKey request slot)
      | .fail data => .revert data []
      | .halt => .exceptional []

private theorem staticcall_no_writes (request : Request) (writes : List (Nat × Nat))
    (hstatic : request.kind = .staticcall)
    (hguard : ¬ (request.kind == .staticcall && !writes.isEmpty) = true) : writes = [] := by
  cases writes with
  | nil => rfl
  | cons _ _ => exact absurd (by rw [hstatic]; rfl) hguard

/-- A successful `staticcall` commits the world it started from. -/
theorem respond_valid (config : Config) (request : Request) (world : Verity.ContractState) :
    Response.valid request world (respond config request world) := by
  unfold respond
  split
  · exact fun _ => rfl
  · split
    · exact fun _ => rfl
    · split
      · split
        · trivial
        · rename_i writes _ _ hguard
          intro hstatic
          rw [staticcall_no_writes request writes hstatic hguard]
          rfl
      · trivial
      · trivial

/-- Requests whose reply stays within a campaign's range: a pattern reply of at most 4096
bytes, to a configured account other than the executing one. -/
def accepts (config : Config) (request : Request) (world : Verity.ContractState) : Bool :=
  let calldata := request.calldata
  let patterned := operation calldata == 2 || operation calldata == 3
  (request.kind == .delegatecall || request.kind == .staticcall || request.kind == .call) &&
    request.target != world.thisAddress.val && !reservedPrecompile request.target &&
    (config.emptyAccounts.contains request.target ||
      config.targets.any (·.account == request.target)) &&
    (!patterned || calldataWord calldata 1 ≤ 4096)

def environment (config : Config) (gas : Nat) : ByteCallEnvironment :=
  { gas := some gas
    adversary := some
      { respond := respond config
        accepts := accepts config
        valid := respond_valid config } }

private def decimal (value : Lean.Json) : Except String Nat := do
  let text ← value.getStr?
  let some n := text.toNat? | throw "delegate responder mock expects decimal words"
  unless n < 2^256 do throw "delegate responder mock word exceeds uint256"
  return n

private def account (caller : Nat) (value : Lean.Json) : Except String Nat := do
  let address ← decimal value
  unless address < 2^160 && !reservedPrecompile address && address != caller do
    throw "invalid delegate responder mock account"
  return address

/-- Parse `delegate-target-responder-v1`; every other program is configured by
`CallResponderMocks.configure`. The account lists are a code deployment model, not inferred
from requested slots. -/
def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "delegate-target-responder-v1" do return ← CallResponderMocks.configure input
  let caller ← decimal (← input.getObjVal? "account")
  let targets ← (← (← config.getObjVal? "targets").getArr?).toList.mapM fun entry => do
    return { account := ← account caller (← entry.getObjVal? "account"),
             word := ← decimal (← entry.getObjVal? "word") : Target }
  let emptyAccounts ← (← (← config.getObjVal? "emptyAccounts").getArr?).toList.mapM
    (account caller)
  let accounts := targets.map (·.account) ++ emptyAccounts
  unless accounts.eraseDups.length == accounts.length do
    throw "duplicate delegate responder account"
  let viewSelector ← decimal (← config.getObjVal? "viewSelector")
  unless viewSelector < 2^32 do throw "delegate responder view selector exceeds four bytes"
  let gas ← decimal (← config.getObjVal? "gas")
  return environment { targets, emptyAccounts, viewSelector } gas

end Compiler.CompilationModel.SolidityImport.DelegateResponderMocks
