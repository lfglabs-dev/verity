import SolidCore.Solidity.ABI
import Verity.Core.Model.Denote
import VeritySolidCore.Core.SimpSet

/-!
# ABI encoding agreement: SolidCore's `ABI` encoder vs Verity's `Denote` bytes

SolidCore encodes return and revert payloads with `ABI.encodeValues?` over `Nat`
bytes; SolAST/Verity produce `List UInt8` via `Denote.wordBytes`. These lemmas
identify the two encodings on the static word fragment.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open SolidCore.Solidity.Source.ABI

/-- Big-endian byte decomposition, closed form. -/
theorem wordToBytesBE_eq (n v : Nat) :
    ABI.wordToBytesBE n v = (List.range n).map (fun i => v / 256 ^ (n - 1 - i) % 256) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
      rw [ABI.wordToBytesBE, ih, List.range_succ, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro i hi
        have hi' : i < n := List.mem_range.mp hi
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        congr 3
        omega
      · simp [normByte, SolidCore.Solidity.Shared.Account.byte]

/-- `Denote.wordBytes`, read as `Nat`s, is the same decomposition. -/
theorem wordBytes_toNat (v : Nat) :
    (Compiler.CompilationModel.Denote.wordBytes v).map UInt8.toNat =
      (List.range 32).map (fun i => v / 256 ^ (32 - 1 - i) % 256) := by
  simp only [Compiler.CompilationModel.Denote.wordBytes, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < 32 := List.mem_range.mp hi
  have hpow : (256 : Nat) ^ (32 - 1 - i) = 2 ^ (8 * (31 - i)) := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
  have hb : (UInt8.ofNat (v / 2 ^ (8 * (31 - i)) % 256)).toNat =
      v / 2 ^ (8 * (31 - i)) % 256 := by
    simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  simp only [Function.comp, hb, hpow]

/-- SolidCore's ABI word encoding is `Denote.wordBytes`. -/
theorem encodeWord_eq_wordBytes {v : Nat} (hv : v < 2 ^ 256) :
    ABI.encodeWord v = (Compiler.CompilationModel.Denote.wordBytes v).map UInt8.toNat := by
  rw [wordBytes_toNat, ABI.encodeWord, norm_of_lt hv, wordToBytesBE_eq]
  rfl

/-- Static encoding of a list of `uint256` words. -/
theorem encodeValuesAux_uint256 (ws : List Nat) (offset : Nat) :
    ABI.encodeValuesAux? (List.replicate ws.length Ty.uint256) (ws.map Value.word) offset =
      some (ws.flatMap ABI.encodeWord, [], offset) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp [List.replicate_succ, ABI.encodeValuesAux?, ABI.Ty.isDynamicAbi,
        ABI.encodeStaticValue?, ih]

theorem listAbiHeadWords_uint256 (n : Nat) :
    ABI.Ty.listAbiHeadWords? (List.replicate n Ty.uint256) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, ABI.Ty.listAbiHeadWords?, ABI.Ty.abiHeadWords?,
        ABI.Ty.isDynamicAbi, ABI.Ty.staticAbiHeadWords?, ih, solidcore_simps]
      omega

theorem encodeValues_uint256 (ws : List Nat) :
    ABI.encodeValues? (List.replicate ws.length Ty.uint256) (ws.map Value.word) =
      some (ws.flatMap ABI.encodeWord) := by
  simp [ABI.encodeValues?, listAbiHeadWords_uint256, encodeValuesAux_uint256, solidcore_simps]

/-- `Panic(code)` payloads agree. -/
theorem encodeRevertData_panic (P : Contract) {code : Nat} (hc : code < 2 ^ 256) :
    ABI.Contract.encodeRevertData? P (RevertData.panic code) =
      some ((Compiler.CompilationModel.Denote.panicBytes code).map UInt8.toNat) := by
  have h := encodeValues_uint256 [code]
  simp only [List.length_singleton, List.replicate_one, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp [ABI.Contract.encodeRevertData?, h, encodeWord_eq_wordBytes hc,
    Compiler.CompilationModel.Denote.panicBytes]
  rfl

/-- A custom error over `uint256` fields encodes as selector ++ words. -/
theorem encodeRevertData_custom_uint256 (P : Contract) {name : String} {d : ErrorDecl}
    {ws : List Nat} (hd : ABI.Contract.findErrorDecl? P name = some d)
    (hf : d.fields = List.replicate ws.length Ty.uint256) :
    ABI.Contract.encodeRevertData? P (RevertData.custom name (ws.map Value.word)) =
      some (ABI.encodeSelector d.selector ++ ws.flatMap ABI.encodeWord) := by
  simp [ABI.Contract.encodeRevertData?, hd, hf, encodeValues_uint256]

end VeritySolidCore.Core
