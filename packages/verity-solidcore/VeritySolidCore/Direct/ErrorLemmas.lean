import VeritySolidCore.Direct.ExitRules

/-!
# Custom errors over `uint256` fields: discharging `ErrorAgrees`

`errorAgrees_uint256s`: a custom error whose model declaration and SolidCore declaration both
have `n` `uint256` fields has the same bytes on both sides, given the Keccak fact of its
signature (`ErrorSelectorAgrees`, checked by evaluation for the real Keccak oracle).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Bridge

/-- The model's signature of an error with `n` `uint256` fields. -/
def u256Sig (name : String) (n : Nat) : String :=
  name ++ "(" ++ String.intercalate "," (List.replicate n "uint256") ++ ")"

theorem mapM_uint256 (n : Nat) :
    (List.replicate n ParamType.uint256).mapM customErrorScalarType =
      some (List.replicate n "uint256") := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.mapM_cons, ih, List.replicate_succ]
      rfl

theorem flatMap_zip_uint256 : ∀ (ws : List Nat), (∀ w ∈ ws, w < 2 ^ 256) →
    ((List.replicate ws.length ParamType.uint256).zip ws).flatMap
      (fun pair => wordBytes (customErrorArgWord pair.1 pair.2)) = ws.flatMap wordBytes
  | [], _ => rfl
  | w :: ws, h => by
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.flatMap_cons,
        List.flatMap_cons, flatMap_zip_uint256 ws (fun v hv => h v (List.mem_cons_of_mem _ hv))]
      have he : customErrorArgWord .uint256 w = w := Nat.mod_eq_of_lt (h w (List.mem_cons_self ..))
      rw [he]

theorem wordsFit_256 : ∀ {n : Nat} {ws : List Nat}, WordsFit (List.replicate n 256) ws →
    ws.length = n ∧ ∀ w ∈ ws, w < 2 ^ 256
  | 0, [], _ => ⟨rfl, nofun⟩
  | n + 1, w :: ws, ⟨hw, h⟩ => by
      obtain ⟨h1, h2⟩ := wordsFit_256 h
      refine ⟨by simp [h1], fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hw
      · exact h2 v hv
  | 0, _ :: _, h | _ + 1, [], h => h.elim

theorem untag_custom (name : String) (ws : List Nat) :
    (RevertData.custom name (ws.map Value.word)).untagFixedBytes =
      RevertData.custom name (ws.map Value.word) := by
  simp only [RevertData.untagFixedBytes, List.map_map]
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Value.untagFixedBytes]

/-- **A custom error with `n` `uint256` fields.** -/
theorem errorAgrees_uint256s {X : DCtx} {name : String} {n sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, List.replicate n .uint256⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d) (hsel : d.selector = sel)
    (hf : d.fields = List.replicate n .uint256)
    (hSel : ErrorSelectorAgrees X.oracle (u256Sig name n) sel) :
    ErrorAgrees X name (List.replicate n 256) := by
  intro ws hfit
  obtain ⟨hlen, hlt⟩ := wordsFit_256 hfit
  subst hlen
  refine ⟨(wordBytes (oracleBytesHash X.oracle (u256Sig name ws.length).toUTF8.data.toList)).take
    4 ++ ws.flatMap wordBytes, ?_, ?_⟩
  · simp only [customErrorBytes, hm, List.length_replicate, bne_self_eq_false, Bool.false_eq_true,
      if_false, mapM_uint256, flatMap_zip_uint256 ws hlt, oracleBytesHash, u256Sig]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · show ABI.Contract.encodeRevertData? X.P
      (RevertData.custom name (ws.map Value.word)).untagFixedBytes = _
    rw [untag_custom, encodeRevertData_custom_uint256 X.P hd (by rw [hf])]
    unfold ErrorSelectorAgrees at hSel
    have hb : ws.flatMap ABI.encodeWord = (ws.flatMap wordBytes).map UInt8.toNat := by
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun w _ => encodeWord_wordBytes w)
    rw [hsel, ← hSel, hb, List.map_append]

end VeritySolidCore.Direct
