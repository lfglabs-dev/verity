import VeritySolidCore.Core.SimpSet

/-!
# Read-over-write lemmas for SolidCore's `State`

SolidCore storage is a `Std.HashMap` keyed by normalised words; reads and writes
normalise the key (`StorageMap.lookup?` / `insertLoop`).
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

theorem loadSlot_storeSlot (cs : State) (k v q : Word) :
    (cs.storeSlot k v).loadSlot q =
      if SolidCore.Solidity.Shared.norm k = SolidCore.Solidity.Shared.norm q then
        SolidCore.Solidity.Shared.norm v
      else cs.loadSlot q := by
  simp only [State.storeSlot, State.loadSlot, StorageMap.lookup?, StorageMap.insertLoop,
    Std.HashMap.get?_insert]
  by_cases h : SolidCore.Solidity.Shared.norm k = SolidCore.Solidity.Shared.norm q
  · simp [h]
  · have : (SolidCore.Solidity.Shared.norm k == SolidCore.Solidity.Shared.norm q) = false := by
      simpa using h
    simp [this, h]

theorem loadTransientSlot_storeSlot (cs : State) (k v q : Word) :
    (cs.storeSlot k v).loadTransientSlot q = cs.loadTransientSlot q := rfl

end VeritySolidCore.Core
