import Compiler.SolidityImport.Import
import Compiler.CompilationModel.TrustSurface

/-!
The post-call flags of functions whose external `try` is in an internal helper
(`TryInHelperPostCall.sol`). The call must be as visible as when the same `try` is written in the
external function: a storage read, storage write or log that may follow it sets
`reentrancyAdversarial` and `solidity_post_call_state_access`, not `reentrancyTrusted`.
Values are compared with solc's bytecode in `check_try_in_helper.py`.
-/
namespace SolidityImportSmoke.TryInHelperChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import ir from "Contracts/SolidityImportSmoke" entry "TryInHelperPostCall.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TryInHelperPostCall
  function writeDirect(address,uint256)
  function writeHelper(address,uint256)
  function readDirect(address,uint256)
  function readHelper(address,uint256)
  function logDirect(address,uint256)
  function logHelper(address,uint256)
  function successDirect(address,uint256)
  function successHelper(address,uint256)
  function failureDirect(address,uint256)
  function failureHelper(address,uint256)
  function lastDirect(address,uint256)
  function lastHelper(address,uint256)
  function viewDirect(address,uint256)
  function viewHelper(address,uint256)
  function nestedHelper(address,uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "TryInHelperPostCall.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TryInHelperPostCall
  function writeDirect(address,uint256)
  function writeHelper(address,uint256)
  function readDirect(address,uint256)
  function readHelper(address,uint256)
  function logDirect(address,uint256)
  function logHelper(address,uint256)
  function successDirect(address,uint256)
  function successHelper(address,uint256)
  function failureDirect(address,uint256)
  function failureHelper(address,uint256)
  function lastDirect(address,uint256)
  function lastHelper(address,uint256)
  function viewDirect(address,uint256)
  function viewHelper(address,uint256)
  function nestedHelper(address,uint256)

private def flags (model : CompilationModel) (name : String) :
    Option (Bool × Bool × Bool × List String) :=
  (model.functions.find? (·.name == name)).map fun f =>
    (f.allowPostInteractionWrites, f.reentrancyTrusted, f.reentrancyAdversarial,
      f.localObligations.map (·.name))

private def optOuts (model : CompilationModel) (name : String) : List String :=
  ((collectStaticOptOuts model).filter (·.function == name)).map (·.optOut)

private def openWindow (model : CompilationModel) (name : String) : Bool :=
  match flags model name with
  | some (_, trusted, adversarial, obligations) =>
      !trusted && adversarial && obligations.contains "solidity_post_call_state_access" &&
        (optOuts model name).contains "reentrancy_adversarial"
  | none => false

private def models : List CompilationModel := [ir.model, legacy.model]

-- The helper form carries exactly the flags and the report entries of the direct form.
#guard models.all fun m =>
  ["write", "read", "log", "success", "failure", "last", "view"].all fun name =>
    (flags m (name ++ "Direct")).isSome &&
      flags m (name ++ "Direct") == flags m (name ++ "Helper") &&
      optOuts m (name ++ "Direct") == optOuts m (name ++ "Helper")
#guard models.all fun m =>
  ["writeHelper", "readHelper", "logHelper", "successHelper", "failureHelper",
    "nestedHelper"].all (openWindow m)
-- A call nothing follows keeps the trailing-call obligation, and a `STATICCALL` opens no window.
#guard models.all fun m => flags m "lastHelper" == some (false, true, false,
  ["solidity_scalar_abi_entry", "solidity_trailing_low_level_call_reentrancy"])
#guard models.all fun m => flags m "viewHelper" == some (true, false, false,
  ["solidity_scalar_abi_entry", "solidity_static_call_cei"])

end SolidityImportSmoke.TryInHelperChecks
