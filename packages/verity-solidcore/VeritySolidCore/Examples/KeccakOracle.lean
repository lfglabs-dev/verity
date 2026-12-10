import VeritySolidCore.Relations
import Compiler.Proofs.SolidityImport.SolAST.StateBridge

/-!
# The Keccak hypotheses are jointly satisfiable

Verity's certificate soundness assumes `KeccakLocal oracle` and
`MappingSlotConsistent oracle`; the bridge adds `MappingSlotAgrees oracle` (the oracle's
mapping slot is SolidCore's pure Keccak). `keccakOracle` answers every 1- and 2-word
Keccak query with SolidCore's Keccak-256 (`SolidCore/Solidity/Keccak.lean`) and satisfies
all three, so none of them is vacuous. It is *the* intended oracle: on these queries the
real EVM `keccak256` is SolidCore's Keccak (byte-parity-checked there against the FFI hash).
-/

namespace VeritySolidCore.Examples.KeccakOracle

open Compiler.CompilationModel.Denote (DenoteOracle)
open Compiler.Proofs.SolidityImport.SolAST
open VeritySolidCore.Bridge

/-- The bytes of a memory slice, reading word-addressed memory as Verity lays it out
    (`m (32 * j)` holds bytes `32 j .. 32 j + 31`, big-endian; `Denote.signatureMemory`). -/
def sliceBytes (m : Nat → Verity.Core.Uint256) (off sz : Nat) : List Nat :=
  (List.range sz).map fun i =>
    (m (32 * ((off + i) / 32))).val / 256 ^ (31 - (off + i) % 32) % 256

/-- The oracle whose Keccak is SolidCore's Keccak-256 of the queried slice (the one- and
    two-word queries are spelled with SolidCore's own `keccakWord`/`mappingStorageSlot`). -/
def keccakOracle : DenoteOracle where
  mappingSlot base key := SolidCore.Solidity.Source.mappingStorageSlot base key
  keccakMemorySlice m off sz :=
    if off = 0 ∧ sz = 64 then
      SolidCore.Solidity.Source.mappingStorageSlot (m 32).val (m 0).val
    else if off = 0 ∧ sz = 32 then
      SolidCore.Solidity.Source.keccakWord (SolidCore.Solidity.Source.storageWordBytes (m 0).val)
    else SolidCore.Solidity.Source.keccakWord (sliceBytes m off sz)

theorem keccakWord_lt (bs : List SolidCore.Solidity.Source.Byte) :
    SolidCore.Solidity.Source.keccakWord bs < 2 ^ 256 :=
  VeritySolidCore.Core.norm_lt _

theorem mappingStorageSlot_lt (b k : Nat) :
    SolidCore.Solidity.Source.mappingStorageSlot b k < 2 ^ 256 :=
  keccakWord_lt _

theorem keccakOracle_keccakLocal : KeccakLocal keccakOracle where
  word256 m off sz := by
    simp only [keccakOracle]
    split
    · exact mappingStorageSlot_lt _ _
    · split
      · exact keccakWord_lt _
      · exact keccakWord_lt _
  local32 m₁ m₂ h := by simp [keccakOracle, h]
  local64 m₁ m₂ h0 h32 := by simp [keccakOracle, h0, h32]

theorem uint256_ofNat_val {x : Nat} (h : x < 2 ^ 256) : (Verity.Core.Uint256.ofNat x).val = x := by
  simp only [Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
  exact Nat.mod_eq_of_lt h

theorem keccakOracle_mappingSlotConsistent : MappingSlotConsistent keccakOracle := by
  intro base key
  simp [keccakOracle, hashPair]

theorem keccakOracle_mappingSlotAgrees : MappingSlotAgrees keccakOracle := by
  intro base key
  exact Nat.mod_eq_of_lt (mappingStorageSlot_lt _ _)

/-! ## The selector hypotheses, by evaluation

`ErrorSelectorAgrees` does not reduce in the kernel (Keccak, `DESIGN.md` R4); for
`keccakOracle` it is checked by evaluation for the error signatures of the examples, against
the selectors SolidCore's front end stored in the lowered contracts. -/

/-- `ErrorSelectorAgrees keccakOracle sig sel`, as a Bool. -/
def selectorAgrees (sig : String) (sel : Nat) : Bool :=
  ((Compiler.CompilationModel.Denote.wordBytes (Compiler.CompilationModel.Denote.oracleBytesHash
      keccakOracle sig.toUTF8.data.toList)).take 4).map UInt8.toNat ==
    SolidCore.Solidity.Source.ABI.encodeSelector sel

#guard selectorAgrees "TooLarge(uint256)" 525163198
#guard selectorAgrees "NullAmount()" 3852944528

end VeritySolidCore.Examples.KeccakOracle
