import Compiler.SolidityImport.Import
import Compiler.CompilationModel.TrustSurface
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
Accesses of a namespaced (raw-slot) storage struct with a length-and-elements-only `Item[]` member
after a typed external call (`NamespacedStructArrayMemberPostCall.sol`). Each is a raw
storage-array word, so every function carries the open post-call window (`reentrancyAdversarial`,
NOT `reentrancyTrusted`, plus `solidity_post_call_state_access`). The A/B/C campaigns for the
members themselves are `NamespacedStructArrayMemberSequence`.

The last part imports `NamespacedStructArrayMemberCollect.sol` with and without `collectUnsupported`:
a layout error that only keeps one member out does not change the emitted Yul.
-/
namespace SolidityImportSmoke.NamespacedStructArrayMemberChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import postCallIr from "Contracts/SolidityImportSmoke"
  entry "NamespacedStructArrayMemberPostCall.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NamespacedStructArrayMemberPostCall
  function store(uint256)
  function pingThenTotal(address)
  function pingThenLength(address)
  function pingThenElement(address,uint256)
  function pingThenSetTotal(address)
  function pingThenSetElement(address,uint256)

solidity_import postCallLegacy from "Contracts/SolidityImportSmoke"
  entry "NamespacedStructArrayMemberPostCall.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NamespacedStructArrayMemberPostCall
  function store(uint256)
  function pingThenTotal(address)
  function pingThenLength(address)
  function pingThenElement(address,uint256)
  function pingThenSetTotal(address)
  function pingThenSetElement(address,uint256)

private def flags (model : CompilationModel) (name : String) :
    Option (Bool × Bool × Bool × List String) :=
  (model.functions.find? (·.name == name)).map fun f =>
    (f.allowPostInteractionWrites, f.reentrancyTrusted, f.reentrancyAdversarial,
      f.localObligations.map (·.name))

private def postCallRead : Option (Bool × Bool × Bool × List String) :=
  some (true, false, true,
    ["solidity_scalar_abi_entry", "solidity_closed_transport_cei", "solidity_post_call_state_access"])

private def postCallWrite : Option (Bool × Bool × Bool × List String) :=
  some (true, false, true, ["solidity_scalar_abi_entry", "solidity_post_call_state_access"])

#guard [postCallIr.model, postCallLegacy.model].all fun model =>
  ["pingThenTotal", "pingThenLength", "pingThenElement"].all (flags model · == postCallRead)
#guard [postCallIr.model, postCallLegacy.model].all fun model =>
  ["pingThenSetTotal", "pingThenSetElement"].all (flags model · == postCallWrite)
#guard [postCallIr.model, postCallLegacy.model].all fun model =>
  (collectStaticOptOuts model).all (·.optOut != "reentrancy_trusted")
-- No call: no flag.
#guard (flags postCallIr.model "store").any fun (writes, trusted, adversarial, obligations) =>
  !writes && !trusted && !adversarial && !obligations.contains "solidity_post_call_state_access"

solidity_import strict from "Contracts/SolidityImportSmoke"
  entry "NamespacedStructArrayMemberCollect.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NamespacedStructArrayMemberCollect
  function digest(uint256)

solidity_import collected from "Contracts/SolidityImportSmoke"
  entry "NamespacedStructArrayMemberCollect.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none",
          collectUnsupported := true }
  contract NamespacedStructArrayMemberCollect
  function digest(uint256)

private def yul? (model : CompilationModel) : Option String :=
  (Compiler.CompilationModel.compile model [1] .osaka).toOption.map fun contract =>
    Compiler.Yul.render (Compiler.emitYulSpilled contract)

#guard (yul? strict.model).isSome
#guard yul? strict.model == yul? collected.model

end SolidityImportSmoke.NamespacedStructArrayMemberChecks
