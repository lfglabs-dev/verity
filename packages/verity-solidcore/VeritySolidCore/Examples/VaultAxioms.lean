import VeritySolidCore.Examples.VaultBridge

/-! Axiom audit of the ERC-7201 vault theorems, the Keccak witness, and the general
theorems added for storage pointers and the checker.
Expected for every line: `[propext, Classical.choice, Quot.sound]`. -/

open VeritySolidCore.Bridge VeritySolidCore.Examples.VaultBridge
open VeritySolidCore.Examples.KeccakOracle

#print axioms vault_total_agrees
#print axioms vault_amountOf_agrees
#print axioms total_fnCorr
#print axioms amountOf_fnCorr
#print axioms keccakOracle_keccakLocal
#print axioms keccakOracle_mappingSlotConsistent
#print axioms keccakOracle_mappingSlotAgrees
#print axioms slot_sim
#print axioms pathRead_sim
#print axioms leafRead_sim
#print axioms fnCorr?_sound
#print axioms FnCorr.mono_table
