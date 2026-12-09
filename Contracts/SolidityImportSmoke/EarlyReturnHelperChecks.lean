import Contracts.SolidityImportSmoke.EarlyReturnHelperModel

namespace SolidityImportSmoke.EarlyReturnHelperChecks

-- The caller keeps running after a call whose body returns on one path and reverts on the
-- other: the statement after the call is imported, and the function has no reentrancy window.
#guard match EarlyReturnHelperModel.model.functions.find? (·.name == "run") with
  | some fn => !fn.reentrancyTrusted && !fn.reentrancyAdversarial && !fn.allowPostInteractionWrites
  | none => false

-- The same two statements in a root body (`if (flag) return;` then `revert`).
#guard match EarlyReturnHelperModel.model.functions.find? (·.name == "tail") with
  | some fn => !fn.reentrancyTrusted && !fn.reentrancyAdversarial
  | none => false

-- A void helper with the same body, called as a statement: the caller continues, and a call to
-- a `pure` helper opens no reentrancy window.
#guard match EarlyReturnHelperModel.model.functions.find? (·.name == "pass") with
  | some fn => !fn.reentrancyTrusted && !fn.reentrancyAdversarial && !fn.allowPostInteractionWrites
  | none => false

-- A low-level call declaration inside a scalar helper: the call is a state interaction, so the
-- caller keeps the post-call write obligation and is never trusted.
#guard match EarlyReturnHelperModel.model.functions.find? (·.name == "poke") with
  | some fn =>
      fn.allowPostInteractionWrites && fn.reentrancyAdversarial && !fn.reentrancyTrusted &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

private def rootNames : List String := EarlyReturnHelperModel.model.functions.map (·.name)
#guard ["run", "tail", "poke", "pass", "last"].all rootNames.contains

end SolidityImportSmoke.EarlyReturnHelperChecks
