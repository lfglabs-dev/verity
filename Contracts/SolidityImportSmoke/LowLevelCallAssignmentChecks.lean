import Contracts.SolidityImportSmoke.LowLevelCallAssignmentSequenceModel

namespace SolidityImportSmoke.LowLevelCallAssignmentChecks

-- The four `(success, returndata) = <low-level call>` assignment forms lower to the same
-- closed transports as their declaration forms, so the post-call classifiers are the same:
-- a storage write after a value-free or value-carrying `call` is a post-CALL state access
-- under `solidity_post_call_state_access`, a storage write after a `staticcall` is
-- `solidity_static_call_cei`, and a function that only returns after the call carries
-- `solidity_trailing_low_level_call_reentrancy`.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "forward") with
  | some fn =>
      fn.allowPostInteractionWrites && !fn.reentrancyTrusted && fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access") &&
        !fn.localObligations.any (·.name == "solidity_static_call_cei")
  | none => false

-- The success-only and returndata-only components bind the same way as the full tuple.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "successOnly") with
  | some fn =>
      fn.allowPostInteractionWrites && fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "dataOnly") with
  | some fn =>
      fn.allowPostInteractionWrites && fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

-- The value-carrying assignment is a closed value `CALL` transport, not a static one.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "callValue") with
  | some fn =>
      fn.allowPostInteractionWrites && fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access") &&
        !fn.localObligations.any (·.name == "solidity_static_call_cei")
  | none => false

-- `staticcall` in assignment position never opens a reentrancy window.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "probeStatic") with
  | some fn =>
      fn.allowPostInteractionWrites && !fn.reentrancyTrusted && !fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_static_call_cei") &&
        !fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

-- One buffer rebound by two calls keeps the second call's classifier.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "reuse") with
  | some fn =>
      fn.allowPostInteractionWrites &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

-- A failed assignment that forwards the complete revert payload ends the function.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "forwarded") with
  | some fn =>
      !fn.allowPostInteractionWrites && fn.reentrancyTrusted && !fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_trailing_low_level_call_reentrancy") &&
        !fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

-- `address(this).delegatecall(payload)` in assignment position.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "delegated") with
  | some fn =>
      fn.reentrancyTrusted && !fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_trailing_low_level_call_reentrancy")
  | none => false

-- A header-consuming use of the rebound returndata (a memory struct's `bytes` member binds the
-- buffer header) imports as the same trailing reentrancy window, so the A/B/C campaign can
-- compare it against solc.
#guard match LowLevelCallAssignmentSequenceModel.model.functions.find? (·.name == "delegatedBox") with
  | some fn =>
      fn.reentrancyTrusted && !fn.reentrancyAdversarial &&
        fn.localObligations.any (·.name == "solidity_trailing_low_level_call_reentrancy")
  | none => false

-- The imported root set is the one the A/B/C campaign drives: every assignment shape is a
-- root of the model, not an inlined helper.
private def rootNames : List String := LowLevelCallAssignmentSequenceModel.model.functions.map (·.name)
#guard ["forward", "successOnly", "dataOnly", "callValue", "probeStatic", "reuse", "forwarded",
        "delegated", "delegatedBox"].all rootNames.contains

end SolidityImportSmoke.LowLevelCallAssignmentChecks
