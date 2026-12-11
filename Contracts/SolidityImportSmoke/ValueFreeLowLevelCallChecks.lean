import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
Value-free low-level `.call(payload)` declarations that are not the two-statement
Solady/OpenZeppelin optional-bool sequence (`ValueFreeLowLevelCallSequence.sol`):

    (bool success, bytes memory data) = target.call(payload);
    if (!success) { assembly ("memory-safe") { revert(add(32, data), mload(data)) } }
    if (!isEmptyOrTrueReturn(data)) revert ReturnedFalse();

`target.call(payload)` lowers through the closed value-free `YulMemoryCall.module false`
transport over the payload buffer: nothing reverts by itself, `success` is an ordinary `bool`
local, and a named `data` is solc's `extract_returndata` buffer of the complete return (or
revert) data. The forwarding, the optional-bool check and every other read of either local are
ordinary statements, so a caller-decided failure policy is expressible. Each check below runs a
root through Denote against an explicit byte-call adversary and pins the success flag, the exact
return or revert bytes and the post-call storage.
-/
namespace SolidityImportSmoke.ValueFreeLowLevelCallChecks
open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_profile valueFreeProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import imported from "Contracts/SolidityImportSmoke" entry "ValueFreeLowLevelCallSequence.sol"
  using valueFreeProfile
  contract ValueFreeLowLevelCallFixture
  function forward(address,bytes)
  function delegated(address,bytes)
  function strictBool(address,address,uint256)
  function fire(address,bytes)
  function probe(address,bytes)
  function remember(address,bytes)
  function pingViaSelector(address,address,uint256)
  function stored()

#guard imported.report.functions.length == 8
#guard imported.report.functions.all (·.denoteCovered)

/-- The compiled spec of the imported function `name`, if the import declared it. -/
private def specNamed (name : String) : Option Compiler.CompilationModel.FunctionSpec :=
  imported.model.functions.find? (·.name == name)

private def postCallStateAccess (name : String) : Bool :=
  (specNamed name).any fun fn =>
    fn.allowPostInteractionWrites && fn.reentrancyAdversarial && !fn.reentrancyTrusted &&
      fn.localObligations.any (·.name == "solidity_post_call_state_access")

private def trailingCallTrusted (name : String) : Bool :=
  (specNamed name).any fun fn =>
    fn.reentrancyTrusted && !fn.reentrancyAdversarial &&
      !fn.localObligations.any (·.name == "solidity_post_call_state_access")

-- Storage writes and a log follow the call in the root.
#guard postCallStateAccess "forward"

-- The same inside an inlined void helper, followed by a state write.
#guard postCallStateAccess "delegated"

-- A trailing value-free call with no state access after it stays trusted.
#guard trailingCallTrusted "fire"

private def selfAddr : Nat := 0xc0de
private def silentTarget : Nat := 0xa3
private def trueTarget : Nat := 0xa4
private def falseWordTarget : Nat := 0xa5
private def shortTarget : Nat := 0xa6
private def nonCanonicalTarget : Nat := 0xa7
private def revertPayloadTarget : Nat := 0xb1
private def revertEmptyTarget : Nat := 0xb2

private def respond (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if request.target == silentTarget then
    .success world [] []
  else if request.target == trueTarget then
    .success world (wordBytes 1) []
  else if request.target == falseWordTarget then
    .success world (wordBytes 0) []
  else if request.target == shortTarget then
    .success world [0x11, 0x22, 0x33] []
  else if request.target == nonCanonicalTarget then
    .success world (wordBytes 2) []
  else if request.target == revertPayloadTarget then
    .revert [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02] []
  else if request.target == revertEmptyTarget then
    .revert [] []
  else
    .success world [] []

private def env : ByteCallEnvironment :=
  { gas := some 1000000
    adversary := some
      { respond
        valid := by
          intro request world
          unfold respond
          by_cases h1 : (request.target == silentTarget) = true
          · simp [h1, Response.valid]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (request.target == trueTarget) = true
            · simp [h2, Response.valid]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (request.target == falseWordTarget) = true
              · simp [h3, Response.valid]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (request.target == shortTarget) = true
                · simp [h4, Response.valid]
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5 : (request.target == nonCanonicalTarget) = true
                  · simp [h5, Response.valid]
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                    by_cases h6 : (request.target == revertPayloadTarget) = true
                    · simp [h6, Response.valid]
                    · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                      by_cases h7 : (request.target == revertEmptyTarget) = true <;>
                        simp [h7, Response.valid] } }

private def bytesTail (data : List UInt8) : List Nat :=
  data.length :: (List.range ((data.length + 31) / 32)).map fun word =>
    (List.range 32).foldl (fun acc lane => acc * 256 + (data.getD (32 * word + lane) 0).toNat) 0

/-- The success flag, the exact return or revert bytes and the three storage slots. -/
private def observe (name : String) (args : List Nat) :
    Option (Bool × List UInt8 × Nat × Nat × Nat) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let bindings ← bindExternalParams 0 fn.bindingParams args
  let tx : DenoteTransaction :=
    { sender := 0x5e, thisAddress := selfAddr, functionSelector := 0, args }
  let world := withTransactionContext Verity.defaultState tx
  match executeBody SolidityImport.Differential.oracle (effectiveFields imported.model)
      world bindings fn.body imported.model.errors env with
  | .ok r => some (r.success, r.data, (r.world.readSlot 0).val, (r.world.readSlot 1).val,
      (r.world.readSlot 2).val)
  | .error _ => none

/-- `CallHelpers.ReturnedFalse()` selector: `0xb1333217`. -/
private def returnedFalseBytes : List UInt8 := [0xb1, 0x33, 0x32, 0x17]

/-- `ValueFreeLowLevelCallFixture.StrictFalse()` selector: `0xf29d7220`. -/
private def strictFalseBytes : List UInt8 := [0xf2, 0x9d, 0x72, 0x20]

/-- `CallHelpers.EmptyError()` selector: `0x4f3d7def`. -/
private def emptyErrorBytes : List UInt8 := [0x4f, 0x3d, 0x7d, 0xef]

private def zeroWord : List UInt8 := wordBytes 0

private def payload : List Nat := bytesTail [0x11, 0x22, 0x33]

-- 1. Success with empty returndata is accepted and the post-call state is written.
#guard observe "forward" ([silentTarget, 64] ++ payload) ==
  some (true, wordBytes 1, 1, 0, 0)

-- 2. Success with a `true` word is accepted.
#guard observe "forward" ([trueTarget, 64] ++ payload) ==
  some (true, wordBytes 1, 1, 0, 0)

-- 3. Success with a `false` word reverts with the caller's own error; no state is written.
#guard observe "forward" ([falseWordTarget, 64] ++ payload) ==
  some (false, returnedFalseBytes, 0, 0, 0)

-- 4. A short successful answer is rejected by the root's own policy, not decoded.
#guard observe "forward" ([shortTarget, 64] ++ payload) ==
  some (false, returnedFalseBytes, 0, 0, 0)

-- 5. A failed call's complete revert data is bubbled verbatim.
#guard observe "forward" ([revertPayloadTarget, 64] ++ payload) ==
  some (false, [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02], 0, 0, 0)

-- 6. A failed call with empty revert data is not a revert of its own: `forward` returns `false`.
#guard observe "forward" ([revertEmptyTarget, 64] ++ payload) ==
  some (true, zeroWord, 1, 0, 0)

-- The library policy in an inlined void helper, over the same seven answers.
-- 1. Empty returndata is accepted.
#guard observe "delegated" ([silentTarget, 64] ++ payload) == some (true, [], 0, 1, 0)

-- 2. A `true` word is accepted.
#guard observe "delegated" ([trueTarget, 64] ++ payload) == some (true, [], 0, 1, 0)

-- 3. A `false` word bubbles the 32 zero bytes it was given (not an empty revert).
#guard observe "delegated" ([falseWordTarget, 64] ++ payload) ==
  some (false, zeroWord, 0, 0, 0)

-- 4. A short answer bubbles its own bytes; `data.length >= 32` short-circuits `abi.decode`.
#guard observe "delegated" ([shortTarget, 64] ++ payload) ==
  some (false, [0x11, 0x22, 0x33], 0, 0, 0)

-- 5. A non-canonical `bool` word reverts with no data inside `abi.decode`.
#guard observe "delegated" ([nonCanonicalTarget, 64] ++ payload) ==
  some (false, [], 0, 0, 0)

-- 6. A failed call's data is bubbled verbatim.
#guard observe "delegated" ([revertPayloadTarget, 64] ++ payload) ==
  some (false, [0xde, 0xad, 0xbe, 0xef, 0x01, 0x02], 0, 0, 0)

-- 7. A failed call with empty revert data falls through to the caller's own error.
#guard observe "delegated" ([revertEmptyTarget, 64] ++ payload) ==
  some (false, emptyErrorBytes, 0, 0, 0)

-- A strict validation over the two-statement sequence's own payload: an empty answer is not
-- accepted (`abi.decode` of a buffer shorter than one word reverts with no data) where that
-- sequence accepts it as `true`, and a `false` word reverts with the caller's own error.
#guard observe "strictBool" [silentTarget, 0x11, 7] == some (false, [], 0, 0, 0)
#guard observe "strictBool" [trueTarget, 0x11, 7] == some (true, [], 0, 0, 0)
#guard observe "strictBool" [falseWordTarget, 0x11, 7] ==
  some (false, strictFalseBytes, 0, 0, 0)

-- Only the success bit is bound: nothing reverts, the flag is returned as-is, and a
-- successful call that returns a `false` word is still a success.
#guard observe "fire" ([falseWordTarget, 64] ++ payload) == some (true, wordBytes 1, 0, 0, 0)
#guard observe "fire" ([silentTarget, 64] ++ payload) == some (true, wordBytes 1, 0, 0, 0)

-- Only the returndata is bound: `data.length` reads the materialized buffer.
#guard observe "probe" ([shortTarget, 64] ++ payload) == some (true, wordBytes 3, 0, 0, 0)
#guard observe "probe" ([revertPayloadTarget, 64] ++ payload) ==
  some (true, wordBytes 6, 0, 0, 0)

-- The returndata length is written to storage after the call.
#guard observe "remember" ([shortTarget, 64] ++ payload) == some (true, [], 0, 0, 3)
#guard observe "remember" ([silentTarget, 64] ++ payload) == some (true, [], 0, 0, 0)

-- A payload built with `abi.encodeWithSelector` takes the same path.
#guard observe "pingViaSelector" [silentTarget, 0x11, 7] == some (true, [], 0, 0, 0)

/-- Whatever the callee answers, the closed value-free transport hands the caller exactly that
answer: for every world, target, payload and adversary response, the observation's success bit
is the adversary's and its return data is the adversary's bytes. Nothing is filtered, emptied or
substituted, which is what makes a caller-decided failure policy sound on this path — the
`#guards` above are instances of it. -/
theorem byteExternalCall_observation_is_response
    {World Access : Type} (adversary : Adversary World Access) (request : Request)
    (before : World) :
    (ByteExternalCall.execute adversary request before).success =
        (adversary.respond request before).succeeded ∧
      (ByteExternalCall.execute adversary request before).returndata =
        (adversary.respond request before).returndata :=
  ⟨rfl, rfl⟩

end SolidityImportSmoke.ValueFreeLowLevelCallChecks
