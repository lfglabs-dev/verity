module

public import Verity.Core

/-!
The EVM's `BLOCKHASH(n)`: the hash of block `n` when `block.number - 256 <= n < block.number`,
and `0` for the current block, a later one or an older one. The hashes are an input of the world
(`ContractState.blockHashes`), like the block's timestamp; the window is computed here. A hash
inside the window that the world does not supply makes the read undefined (`none`), so it is
never mistaken for the `0` of a block outside the window.
-/
public section

namespace Compiler.CompilationModel.DenoteBlockHash

/-- EVM `BLOCKHASH(number)`; `none` when the block is in the window and its hash was not
supplied. The bounds are compared over the natural numbers, so no height or argument wraps. -/
@[expose] def blockHashWord? (world : Verity.ContractState) (number : Nat) : Option Nat :=
  if number < world.blockNumber.val ∧ world.blockNumber.val ≤ number + 256 then
    (world.blockHashes number).map (·.val)
  else some 0

/-- One of the 256 blocks before the current one answers its supplied hash. -/
theorem blockHashWord?_of_mem_window (world : Verity.ContractState) (number : Nat)
    (hbefore : number < world.blockNumber.val) (hrecent : world.blockNumber.val ≤ number + 256) :
    blockHashWord? world number = (world.blockHashes number).map (·.val) := by
  simp [blockHashWord?, hbefore, hrecent]

/-- The current block and every later one answer `0`, whatever hash was supplied for them. -/
theorem blockHashWord?_of_le (world : Verity.ContractState) (number : Nat)
    (hlater : world.blockNumber.val ≤ number) : blockHashWord? world number = some 0 := by
  simp [blockHashWord?, Nat.not_lt.mpr hlater]

/-- A block more than 256 before the current one answers `0`. -/
theorem blockHashWord?_of_old (world : Verity.ContractState) (number : Nat)
    (hold : number + 256 < world.blockNumber.val) : blockHashWord? world number = some 0 := by
  simp [blockHashWord?, Nat.not_le.mpr hold]

/-- The read depends only on the block number and the supplied hashes: it commutes with every
storage, memory, account or log change. -/
theorem blockHashWord?_congr (world world' : Verity.ContractState) (number : Nat)
    (hnumber : world'.blockNumber = world.blockNumber)
    (hhashes : world'.blockHashes = world.blockHashes) :
    blockHashWord? world' number = blockHashWord? world number := by
  simp [blockHashWord?, hnumber, hhashes]

end Compiler.CompilationModel.DenoteBlockHash

end
