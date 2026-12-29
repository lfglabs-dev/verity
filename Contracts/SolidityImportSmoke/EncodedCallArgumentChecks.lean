import Compiler.SolidityImport.Import

/-!
Shape and trust checks for typed `view` calls inside encoded arguments (#3265,
`EncodedCallArgumentSequence.sol`): on both pipelines the inner call is a `STATICCALL` that runs
before the outer call's transport, at its argument's position beside a state-changing sibling,
and only the outer `CALL` opens a reentrancy window: a later state write is flagged
`reentrancyAdversarial` with `solidity_post_call_state_access`, and an entry point whose only
calls are the inner ones carries no reentrancy flag. A/B/C parity runs in
`check_encoded_call_argument.py`.
-/
namespace SolidityImportSmoke.EncodedCallArgumentChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import viaIr from "Contracts/SolidityImportSmoke"
  entry "EncodedCallArgumentSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract EncodedCallArgumentSequence
  function wrapProduct(address,uint256)
  function putCallThenGuard(address,uint256)
  function putPingThenCount(address)
  function putCountThenPing(address)
  function lowLevel(address,uint256)
  function encodeWords(uint256)
  function returnCalls(uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke"
  entry "EncodedCallArgumentSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract EncodedCallArgumentSequence
  function wrapProduct(address,uint256)
  function putCallThenGuard(address,uint256)
  function putPingThenCount(address)
  function putCountThenPing(address)
  function lowLevel(address,uint256)
  function encodeWords(uint256)
  function returnCalls(uint256)

/-- The external modules of a body's top-level statements, in order. -/
private def modules (body : List Stmt) : List String :=
  body.filterMap fun
    | .ecm module _ => some module.name
    | _ => none

/-- On both pipelines, `name` runs `expected` in order, with the reentrancy flags
`(trusted, adversarial)` and the post-call obligation exactly when `adversarial`. -/
private def runs (name : String) (expected : List String) (trusted adversarial : Bool) : Bool :=
  [viaIr.model, legacy.model].all fun model =>
    (model.functions.find? (·.name == name)).any fun f =>
      modules f.body == expected && f.reentrancyTrusted == trusted &&
        f.reentrancyAdversarial == adversarial &&
        f.localObligations.any (·.name == "solidity_post_call_state_access") == adversarial

#guard runs "wrapProduct" ["solidityStaticUint256", "solidityExtCodeSize", "yulMemoryCall"]
  true false
#guard runs "putCallThenGuard" ["solidityStaticUint256", "solidityCallBytesUint256"] false true
-- The state-changing sibling's `CALL` runs before the later view call, and after the earlier one.
#guard runs "putPingThenCount" ["solidityExtCodeSize", "yulMemoryCall", "solidityStaticUint256",
  "solidityCallBytesUint256"] false true
#guard runs "putCountThenPing" ["solidityStaticUint256", "solidityExtCodeSize", "yulMemoryCall",
  "solidityCallBytesUint256"] false true
#guard runs "lowLevel" ["solidityStaticUint256", "yulMemoryCall"] false true
#guard runs "encodeWords" ["solidityStaticUint256", "solidityStaticUint256"] false false
#guard runs "returnCalls" ["solidityStaticUint256", "solidityStaticUint256"] false false

end SolidityImportSmoke.EncodedCallArgumentChecks
