module

public import Lean

/-!
# `state_preserving`: closure tactic for `Verity.Specs.StatePreserving`

Kept apart from the lemmas (`Verity.Specs.StatePreserving`) so that the `verity_contract`
macro (`Verity.Macro.Bridge`) can quote the tactic without importing the contract model.
Each step names its lemma by its full name; the names resolve where the tactic runs.
-/

public section

namespace Verity.Specs

-- Unhygienic: the lemma names below are not in scope here and resolve at the use site.
set_option hygiene false

/-- One closure step towards a `StatePreserving` goal. Extended with `macro_rules`;
the last alternative declared is tried first. -/
syntax "state_preserving_step" : tactic

macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.of_read fun _ => ⟨_, rfl⟩)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.requireSomeInt _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.requireSomeUint _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.revertWith _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.requireWith _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.require _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Verity.Specs.StatePreserving.pure _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| refine Verity.Specs.StatePreserving.ite ?_ ?_)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| refine Verity.Specs.StatePreserving.bind ?_ fun _ => ?_)

/-- Close a `StatePreserving` goal by closure steps alone; fails if any leaf is unknown. -/
macro "state_preserving" : tactic => `(tactic| (repeat' state_preserving_step) <;> done)

end Verity.Specs

end
