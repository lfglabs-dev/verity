import Compiler.SolidityImport.CallResponderMocks
import Lean.Data.Json

/-! Explicit configurable flag-oracle and recording-sink program for differential validation of an
external `view` call used as an ABI-encoding argument.

The fixture calls `flag()` on an oracle and then `setFlag(address,bool)` on a sink. The campaign's
ordinary recording responder cannot play the oracle role: its fallback writes storage, which a
`STATICCALL` forbids, so the static call fails. This program splits the two roles:

* a configured **oracle** answers a `staticcall` with one configured word and touches nothing — it
  is `InterfaceWordStaticCallOracle.sol` on the EVM side;
* a configured **reverting oracle** reverts a `staticcall` with no data;
* a configured **sink** is the ordinary `RecordingCallResponder`: slots 0..2 are the response
  value, failure flag and length, slot 3 counts calls, slots 4..8 record the calldata size and
  first four words, so `setFlag(address to, bool flag)` records the flag in slot 6.

Because every route samples the cumulative union of touched slots, a successful relay is observed
as the sink's recorded flag word, computed independently by Denote rather than copied from a trace.
Gas equivalence is not claimed; campaigns supply ample real EVM gas. -/
namespace Compiler.CompilationModel.SolidityImport.FlagSinkMocks

open Denote DenoteByteExternalCalls ByteExternalCall StaticOracleMocks CallResponderMocks

/-- Response of the configured program. Oracles answer a `staticcall` with their configured word,
a reverting oracle reverts, a sink records calls exactly like `RecordingCallResponder`, and every
other account has empty code. -/
def respond (oracles : List (Nat × Nat)) (reverting sinks : List Nat) (request : Request)
    (world : Verity.ContractState) : Response Verity.ContractState Verity.StorageKey :=
  if request.value != 0 then .revert [] []
  else
    match request.kind with
    | .staticcall =>
      match oracles.find? (fun entry => entry.1 == request.target) with
      | some (_, word) => .success world (responseBytes word 32) []
      | none =>
        if reverting.contains request.target then .revert [] []
        else .success world [] []
    | .call =>
      if sinks.contains request.target then
        let slot := fun index => (world.storageWords (.contractSlot request.target index)).val
        let touched := (List.range 9).map (Verity.StorageKey.contractSlot request.target)
        let data := responseBytes (slot 0) (slot 2)
        if slot 1 % 256 != 0 then .revert data touched
        else .success (record world request.target request.calldata) data touched
      else .success world [] []
    | .delegatecall => .success world [] []
    -- `create2` is outside this mock's two roles (a static oracle and a recording sink);
    -- no campaign issues one, so it is modelled as an empty deployment touching nothing.
    | .create2 => .success world [] []

/-- A `staticcall` never mutates the world: an oracle answers a configured word, a reverting
oracle reverts, and every other account is empty success. -/
theorem respond_staticcall_valid (oracles : List (Nat × Nat)) (reverting sinks : List Nat)
    (request : Request) (world : Verity.ContractState) (hstatic : request.kind = .staticcall) :
    Response.valid request world (respond oracles reverting sinks request world) := by
  unfold respond
  rw [hstatic]
  by_cases hvalue : (request.value != 0) = true
  · simp [hvalue, Response.valid]
  · simp only [hvalue]
    repeat' split
    all_goals simp [Response.valid]

def environment (oracles : List (Nat × Nat)) (reverting sinks : List Nat) (gas : Nat)
    (emptyAccounts : List Nat := []) : ByteCallEnvironment :=
  { gas := some gas
    adversary := some
      { respond := respond oracles reverting sinks
        accepts := fun request world =>
          (request.kind == .call || request.kind == .staticcall) && request.value == 0 &&
          request.target != world.thisAddress.val && !reservedPrecompile request.target &&
          (emptyAccounts.contains request.target ||
            (oracles.map Prod.fst).contains request.target || reverting.contains request.target ||
            (sinks.contains request.target &&
              (world.storageWords (.contractSlot request.target 3)).val + 1 < 2^256))
        valid := by
          intro request world
          by_cases hstatic : request.kind = .staticcall
          · exact respond_staticcall_valid oracles reverting sinks request world hstatic
          · cases respond oracles reverting sinks request world <;> simp [Response.valid, hstatic] } }

private def decimal (value : Lean.Json) : Except String Nat := do
  let text ← value.getStr?
  let some n := text.toNat? | throw "flag sink mock expects decimal words"
  unless n < 2^256 do throw "flag sink mock word exceeds uint256"
  return n

private def addresses (json : Lean.Json) (key : String) (caller : Nat)
    (reject : List Nat) : Except String (List Nat) := do
  let entries ← (← (← json.getObjVal? key).getArr?).toList.mapM fun entry => do
    let address ← decimal entry
    unless address < 2^160 && !reservedPrecompile address && address != caller do
      throw s!"invalid flag sink mock {key} account"
    return address
  unless entries.eraseDups.length == entries.length do throw s!"duplicate flag sink mock {key} account"
  if entries.any reject.contains then throw s!"flag sink mock {key} account has another role"
  return entries

/-- Parse `flag-sink-v1`; every other program is configured by `CallResponderMocks.configure`
(which itself falls back to `StaticOracleMocks.configure`). The account lists are a code
deployment model, not inferred from requested slots. -/
def configure (input : Lean.Json) : Except String ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "flag-sink-v1" do return ← CallResponderMocks.configure input
  let caller ← decimal (← input.getObjVal? "account")
  let reverting ← addresses config "revertingOracles" caller []
  let sinks ← addresses config "sinks" caller reverting
  let oracles ← (← (← config.getObjVal? "oracles").getArr?).toList.mapM fun entry => do
    let address ← decimal (← entry.getObjVal? "address")
    unless address < 2^160 && !reservedPrecompile address && address != caller &&
        !reverting.contains address && !sinks.contains address do
      throw "invalid flag sink mock oracle account"
    let word ← decimal (← entry.getObjVal? "word")
    return (address, word)
  unless (oracles.map Prod.fst).eraseDups.length == oracles.length do
    throw "duplicate flag sink mock oracle account"
  let emptyAccounts ← addresses config "emptyAccounts" caller
    (oracles.map Prod.fst ++ reverting ++ sinks)
  let gas ← decimal (← config.getObjVal? "gas")
  return environment oracles reverting sinks gas emptyAccounts

end Compiler.CompilationModel.SolidityImport.FlagSinkMocks
