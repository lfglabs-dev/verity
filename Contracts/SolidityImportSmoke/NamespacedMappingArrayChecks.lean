import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.AdversarialEntryPointInvariants
import Compiler.CompilationModel.TrustSurface
import Verity.Core.Model.ByteCallStorageFrames

/-!
Array-valued, three-key and `bytes`-valued mapping members of a namespaced (raw-slot) storage
struct accessed after a typed external call (`NamespacedMappingArrayPostCall.sol`). The accesses
are raw storage-array words, so the post-call classifiers must see them: each function carries the open post-call window
(`reentrancyAdversarial`, NOT `reentrancyTrusted`, plus `solidity_post_call_state_access`), and
Denote runs the reads against the world the callee committed. A callee that re-enters `add`
during the call makes the outer `.length` and element reads see the pushed entry. The A/B/C
campaigns for the members themselves are `NamespacedMappingArraySequence`,
`NamespacedMappingKeysSequence` and `NamespacedMappingBytesSequence`.
-/
namespace SolidityImportSmoke.NamespacedMappingArrayChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.ByteExternalCall

solidity_import postCallIr from "Contracts/SolidityImportSmoke"
  entry "NamespacedMappingArrayPostCall.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NamespacedArrayPostCall
  function add(uint256,address)
  function pingThenLength(address,uint256)
  function pingThenLast(address,uint256)
  function store(uint256,uint256)
  function pingThenCube(address,uint256)
  function pingThenBlobLength(address,uint256)
  function pingThenBlob(address,uint256)
  function pingThenSetCube(address,uint256)
  function pingThenSetBlob(address,uint256)
  function pingThenDeleteBlob(address,uint256)

solidity_import postCallLegacy from "Contracts/SolidityImportSmoke"
  entry "NamespacedMappingArrayPostCall.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NamespacedArrayPostCall
  function add(uint256,address)
  function pingThenLength(address,uint256)
  function pingThenLast(address,uint256)
  function store(uint256,uint256)
  function pingThenCube(address,uint256)
  function pingThenBlobLength(address,uint256)
  function pingThenBlob(address,uint256)
  function pingThenSetCube(address,uint256)
  function pingThenSetBlob(address,uint256)
  function pingThenDeleteBlob(address,uint256)

private def ir : CompilationModel := postCallIr.model
private def legacy : CompilationModel := postCallLegacy.model

private def flags (model : CompilationModel) (name : String) :
    Option (Bool × Bool × Bool × List String) :=
  (model.functions.find? (·.name == name)).map fun f =>
    (f.allowPostInteractionWrites, f.reentrancyTrusted, f.reentrancyAdversarial,
      f.localObligations.map (·.name))

private def postCallRead : Option (Bool × Bool × Bool × List String) :=
  some (true, false, true,
    ["solidity_scalar_abi_entry", "solidity_closed_transport_cei", "solidity_post_call_state_access"])

/-- A write after the call also breaks the checks-effects-interactions order, so the function
does not carry the obligation that only the transport itself does. -/
private def postCallWrite : Option (Bool × Bool × Bool × List String) :=
  some (true, false, true, ["solidity_scalar_abi_entry", "solidity_post_call_state_access"])

-- Reads of `members[id].length` and of a two-key `uint64[]` element after the call.
#guard flags ir "pingThenLength" == postCallRead
#guard flags ir "pingThenLast" == postCallRead
#guard flags legacy "pingThenLength" == postCallRead
#guard flags legacy "pingThenLast" == postCallRead
-- Reads and writes of a three-key value and of a `bytes` value after the call.
#guard flags ir "pingThenCube" == postCallRead
#guard flags ir "pingThenBlobLength" == postCallRead
#guard flags ir "pingThenBlob" == postCallRead
#guard flags ir "pingThenSetCube" == postCallWrite
#guard flags ir "pingThenSetBlob" == postCallWrite
#guard flags ir "pingThenDeleteBlob" == postCallWrite
#guard ["pingThenCube", "pingThenBlobLength", "pingThenBlob"].all (flags legacy · == postCallRead)
#guard ["pingThenSetCube", "pingThenSetBlob", "pingThenDeleteBlob"].all
  (flags legacy · == postCallWrite)
#guard (collectStaticOptOuts ir).all (·.optOut != "reentrancy_trusted")
-- No call: no flag.
#guard flags ir "add" == some (false, false, false, ["solidity_scalar_abi_entry"])
#guard flags ir "store" == some (false, false, false, ["solidity_scalar_abi_entry"])

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111
private def callee : Nat := 0x7a11
private def gas : Nat := 30000000

private def world0 : Verity.ContractState :=
  { Verity.defaultState with
    accountWorld := Verity.Core.AccountWorld.write Verity.Core.AccountWorld.empty
      (Verity.Core.Address.ofNat callee) { code := [0] } }

private def frame (model : CompilationModel) (name : String) (args : List Nat)
    (world : Verity.ContractState) (byteCalls : Denote.ByteCallEnvironment) :
    Except String Transactions.FrameResult := do
  let some fn := model.functions.find? (·.name == name) | throw s!"missing function {name}"
  let tx : Denote.DenoteTransaction :=
    { sender := user, txOrigin := user, thisAddress := self, functionSelector := 0, args }
  let initial := Transactions.beginTransaction (Denote.withTransactionContext world tx)
  let some bindings := Denote.bindExternalParams 0 fn.bindingParams args | throw "abi"
  Transactions.executeBody Differential.oracle (Denote.effectiveFields model) initial bindings
    fn.body model.errors byteCalls

/-- A callee that answers only `CALL` with `answer`; any other request succeeds inertly. -/
private def callOnly
    (answer : Request → Verity.ContractState → Response Verity.ContractState Verity.StorageKey) :
    Adversary Verity.ContractState Verity.StorageKey where
  respond request world :=
    if request.kind = .call then answer request world else .success world [] []
  valid request world := by
    by_cases h : request.kind = .call
    · simp only [h, ite_true]
      cases answer request world <;> simp [Response.valid, h]
    · simp [h, Response.valid]

private def env (adversary : Adversary Verity.ContractState Verity.StorageKey) :
    Denote.ByteCallEnvironment :=
  { adversary := some adversary, gas := some gas }

private def inert : Denote.ByteCallEnvironment := env Denote.inertCallee

/-- The callee calls back into `name` of `model` once, in a reentrant frame, and its persistent
effects are committed into the caller's world. -/
private def reenter (model : CompilationModel) (name : String) (args : List Nat) :
    Denote.ByteCallEnvironment :=
  env <| callOnly fun request world =>
    let nested := { Transactions.beginReentrantFrame world with
      events := world.events, sender := Verity.Core.Address.ofNat request.target }
    let callback : Except String Transactions.FrameResult := do
      let some fn := model.functions.find? (fun f : FunctionSpec => f.name == name)
        | throw "missing callback"
      let some bindings := Denote.bindExternalParams 0 fn.bindingParams args | throw "abi"
      Transactions.finishFrame nested (Denote.execStmtList Differential.oracle
        (Denote.effectiveFields model)
        { world := nested, bindings, errors := model.errors,
          byteCallAdversary := some Denote.inertCallee, byteCallGas := some gas } fn.body)
    match callback with
    | .ok result =>
        if result.success then
          .success (DenoteByteExternalCalls.commitCalleeWorld world result.world) [] []
        else .revert result.data []
    | .error _ => .exceptional []

private def returned (r : Except String Transactions.FrameResult) : Option (Bool × List UInt8) :=
  match r with
  | .ok r => some (r.success, r.data)
  | .error _ => none

private def word (n : Nat) : Option (Bool × List UInt8) := some (true, Denote.wordBytes n)

/-- The world after `add(id, who)` ran once. -/
private def seeded (model : CompilationModel) (id who : Nat) : Verity.ContractState :=
  match frame model "add" [id, who] world0 inert with
  | .ok r => r.world
  | .error _ => world0

-- An inert callee leaves the pre-call arrays; a callback's `add(id, 0x55)` is seen by the outer
-- frame's post-call reads (the length, and the last element of the two-key array).
#guard returned (frame ir "pingThenLength" [callee, 7] world0 inert) == word 0
#guard returned (frame ir "pingThenLength" [callee, 7] world0 (reenter ir "add" [7, 0x55])) == word 1
#guard returned (frame ir "pingThenLength" [callee, 7] (seeded ir 7 0x44)
  (reenter ir "add" [7, 0x55])) == word 2
#guard returned (frame ir "pingThenLast" [callee, 7] (seeded ir 7 0x44) inert) == word (1000 + 0x44)
#guard returned (frame ir "pingThenLast" [callee, 7] (seeded ir 7 0x44)
  (reenter ir "add" [7, 0x55])) == word (2000 + 0x55)
-- Another key is another array: the callback's push to id 8 leaves id 7 unchanged.
#guard returned (frame ir "pingThenLast" [callee, 7] (seeded ir 7 0x44)
  (reenter ir "add" [8, 0x55])) == word (1000 + 0x44)
#guard returned (frame legacy "pingThenLast" [callee, 7] (seeded legacy 7 0x44)
  (reenter legacy "add" [7, 0x55])) == word (2000 + 0x55)

/-- The world after `store(id, v)` ran once. -/
private def stored (model : CompilationModel) (id v : Nat) : Verity.ContractState :=
  match frame model "store" [id, v] world0 inert with
  | .ok r => r.world
  | .error _ => world0

-- A callback's `store(7, _)` is seen by the outer frame's reads of `cube[7][8][9]` and
-- `blobs[7]` (header word and data slot); one under another key is not.
#guard returned (frame ir "pingThenCube" [callee, 7] (stored ir 7 5) inert) == word 5
#guard returned (frame ir "pingThenCube" [callee, 7] (stored ir 7 5)
  (reenter ir "store" [7, 6])) == word 6
#guard returned (frame ir "pingThenCube" [callee, 7] (stored ir 7 5)
  (reenter ir "store" [8, 6])) == word 5
#guard returned (frame ir "pingThenBlobLength" [callee, 7] world0 inert) == word 0
#guard returned (frame ir "pingThenBlobLength" [callee, 7] world0
  (reenter ir "store" [7, 6])) == word 32
#guard returned (frame ir "pingThenBlob" [callee, 7] (stored ir 7 5)
  (reenter ir "store" [7, 6])) == word 6
#guard returned (frame legacy "pingThenBlob" [callee, 7] (stored legacy 7 5)
  (reenter legacy "store" [7, 6])) == word 6
-- The post-call writes land after the callback's.
#guard (match frame ir "pingThenSetBlob" [callee, 7] world0 (reenter ir "store" [7, 6]) with
  | .ok r => returned (frame ir "pingThenBlobLength" [callee, 7] r.world inert)
  | .error _ => none) == word 2
#guard (match frame ir "pingThenSetCube" [callee, 7] world0 (reenter ir "store" [7, 6]) with
  | .ok r => returned (frame ir "pingThenCube" [callee, 7] r.world inert)
  | .error _ => none) == word 9

end SolidityImportSmoke.NamespacedMappingArrayChecks
