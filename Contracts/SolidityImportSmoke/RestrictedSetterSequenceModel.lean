import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.ReentrantCallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
A/B/C driver for `PostCallStateAccess.sol` (`check_reentrant_callback.py`): a modifier that
asks an authority by `STATICCALL` for a `(bool, uint32)` pair and, when the answer is
`(false, delay > 0)`, makes a `CALL` to the same account before the setter body reads and
writes storage (`SyntheticRestrictedSetter`).

The authority is `SelectorViewCallbackHook.sol` on the EVM routes and the test-only
`selector-view-callback-v1` responder below on the Denote route. It is
`ReentrantCallResponderMocks.respondWith` (slots 0..6, unchanged) plus one view entry (slot 7:
selector, slot 8: answer length `≤ 64`, slots 9 and 10: the answer words): a value-free request
to a configured account whose selector equals a nonzero slot 7 writes nothing and returns the
first `slot 8` bytes of `(slot 9, slot 10)`, or `(1, 0)` when its first argument word is the
account itself. Each nesting level's callbacks run with the next level's responder, so a callback
that asks the authority back through the view entry gets the view answer. With `callbacks` set to
`false` (the negative control), every non-view `CALL` to a configured account is answered as an
inert account would answer it (count, then the configured return data or an empty revert),
which removes exactly the re-entry. This instrument admits nothing in the importer and adds no
trust assumption.
-/
namespace SolidityImportSmoke.RestrictedSetterSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "PostCallStateAccess.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SyntheticRestrictedSetter
  function setAuthority(address)
  function setFee(uint256)
  function bumpFee(uint256)
  function readFee()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

section Responder
open Denote DenoteByteExternalCalls ByteExternalCall SolidityImport.StaticOracleMocks
open SolidityImport.CallResponderMocks SolidityImport.ReentrantCallResponderMocks

/-- The request selects the account's view entry. -/
def answersView (request : Request) (world : Verity.ContractState) : Bool :=
  request.value == 0 && slotValue world request.target 7 != 0 &&
    payloadSelector request.calldata == slotValue world request.target 7

/-- The view entry's answer: `(1, 0)` when asked about the account itself, else the first
`slot 8` bytes of `(slot 9, slot 10)`. -/
def viewBytes (request : Request) (world : Verity.ContractState) : Bytes :=
  let account := request.target
  if calldataWord request.calldata 4 == account then wordBytes 1 ++ wordBytes 0
  else (wordBytes (slotValue world account 9) ++ wordBytes (slotValue world account 10)).take
    (slotValue world account 8)

/-- Slots the view entry reads. -/
def viewSlots (account : Nat) : List Verity.StorageKey :=
  (List.range 11).map (.contractSlot account)

/-- A configured account's view configuration is well formed. -/
def viewWellFormed (world : Verity.ContractState) (account : Nat) : Bool :=
  slotValue world account 7 < 2 ^ 32 && slotValue world account 8 ≤ 64

/-- The inert answer to a non-view `CALL` (`callbacks = false`). -/
def inertResponse (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  let account := request.target
  if isRevertAfter world account then .revert [] (touchedSlots account)
  else .success (countCall world account) (returnBytes world account) (touchedSlots account)

/-- One nesting level's response. -/
def respondView (accounts : List Nat) (nested : ByteCallEnvironment) (allowCallback callbacks : Bool)
    (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if accounts.contains request.target && answersView request world then
    .success world (viewBytes request world) (viewSlots request.target)
  else
    match request.kind with
    | .call =>
        if !callbacks && accounts.contains request.target && request.value == 0 &&
            !isPureWord world request.target then
          inertResponse request world
        else respondWith model oracle accounts nested allowCallback request world
    | _ => respondWith model oracle accounts nested allowCallback request world

/-- Every response to a request other than a `STATICCALL` is valid. -/
theorem valid_of_not_staticcall {request : Request} {world : Verity.ContractState}
    (response : Response Verity.ContractState Verity.StorageKey)
    (hkind : request.kind ≠ .staticcall) : Response.valid request world response := by
  cases response with
  | success after data touched => exact fun h => absurd h hkind
  | revert data touched => trivial
  | exceptional touched => trivial

theorem respondView_valid (accounts : List Nat) (nested : ByteCallEnvironment)
    (allowCallback callbacks : Bool) (request : Request) (world : Verity.ContractState) :
    Response.valid request world
      (respondView accounts nested allowCallback callbacks request world) := by
  by_cases hstatic : request.kind = .staticcall
  · unfold respondView
    split
    · intro _; rfl
    · rw [hstatic]
      exact respondWith_staticcall_valid model oracle accounts nested allowCallback request
        world false hstatic
  · exact valid_of_not_staticcall _ hstatic

/-- Requests a nesting level accepts: the view entry, then `respondWith`'s own domain. -/
def acceptsAt (accounts emptyAccounts : List Nat) (nested : ByteCallEnvironment)
    (allowCallback callbacks : Bool) (request : Request) (world : Verity.ContractState) : Bool :=
  (request.kind == .call || request.kind == .staticcall) && request.value == 0 &&
    request.target != world.thisAddress.val && !reservedPrecompile request.target &&
    (emptyAccounts.contains request.target ||
      (accounts.contains request.target && wellFormed world request.target &&
        viewWellFormed world request.target &&
        (answersView request world || isPureWord world request.target ||
          isNoCallback world request.target || request.kind != .call || !callbacks ||
          (allowCallback && (runCallback model oracle (countCall world request.target)
            request.target (payload world request.target) nested).isSome))))

/-- The responder up to `depth` nested callback levels. -/
def environmentAt (accounts emptyAccounts : List Nat) (gas : Nat) (callbacks : Bool) :
    Nat → ByteCallEnvironment
  | 0 =>
      { gas := some gas
        adversary := some
          { respond := respondView accounts {} false callbacks
            accepts := acceptsAt accounts emptyAccounts {} false callbacks
            valid := respondView_valid accounts {} false callbacks } }
  | depth + 1 =>
      let nested := environmentAt accounts emptyAccounts gas callbacks depth
      { gas := some gas
        adversary := some
          { respond := respondView accounts nested true callbacks
            accepts := acceptsAt accounts emptyAccounts nested true callbacks
            valid := respondView_valid accounts nested true callbacks } }

private def decimal (value : Lean.Json) : Except String Nat := do
  let text ← value.getStr?
  let some n := text.toNat? | throw "selector view callback mock expects decimal words"
  unless n < 2 ^ 256 do throw "selector view callback mock word exceeds uint256"
  return n

/-- Parse `selector-view-callback-v1` (one callback level, as `reentrant-callback-v1`). -/
def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "selector-view-callback-v1" do throw "unsupported byte-call program"
  let caller ← decimal (← input.getObjVal? "account")
  let address (entry : Lean.Json) : Except String Nat := do
    let address ← decimal entry
    unless address < 2 ^ 160 && !reservedPrecompile address && address != caller do
      throw "invalid selector view callback account"
    return address
  let accounts ← (← (← config.getObjVal? "accounts").getArr?).toList.mapM address
  let emptyAccounts ← (← (← config.getObjVal? "emptyAccounts").getArr?).toList.mapM address
  let all := accounts ++ emptyAccounts
  unless all.eraseDups.length == all.length do throw "duplicate selector view callback account"
  let callbacks := (config.getObjValAs? Bool "callbacks").toOption.getD true
  return environmentAt accounts emptyAccounts (← decimal (← config.getObjVal? "gas")) callbacks 1

end Responder
end SolidityImportSmoke.RestrictedSetterSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.RestrictedSetterSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.RestrictedSetterSequenceModel.model
        SolidityImportSmoke.RestrictedSetterSequenceModel.oracle args
        (configure := SolidityImportSmoke.RestrictedSetterSequenceModel.configure)
