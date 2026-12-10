import VeritySolidCore.Examples.CounterBridge
import VeritySolidCore.Compose

/-! Axiom audit of the walking skeleton and the general theorems it instantiates.
Expected for every line: `[propext, Classical.choice, Quot.sound]`. -/

open VeritySolidCore.Bridge VeritySolidCore.Examples.CounterBridge

#print axioms counter_add_success
#print axioms counter_add_tooLarge
#print axioms counter_add_overflow
#print axioms counter_fnCorr
#print axioms entry_sim
#print axioms stmt_sim
#print axioms expr_sim
#print axioms verity_model_agrees_with_solidcore
