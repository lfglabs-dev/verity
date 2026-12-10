import Compiler.Proofs.SolidityImport.SolAST.Eval
import Verity.Core.Model.PhysicalMemory

set_option autoImplicit false

/-!
# Byte-level facts for external calls

The model's typed `staticcall` transport writes the selector word and one word per argument
into physical memory at the free-memory pointer, sends the bytes `[p, p + 4 + 32n)` as
calldata, and reads the first returned word back from memory. This file proves that these
bytes are exactly SolAST's `extCalldata` (`selectorBytes ++ wordBytes …`), and that the word read
back is SolAST's `abiWordAt data 0`, provided the pointer leaves room below `2^256`.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CallBytes

open Compiler.CompilationModel
open Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.Denote (DenoteOracle)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus)

/-! ## Big-endian bytes of words -/

theorem uint256_ofNat_val_of_lt {n : Nat} (h : n < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat n).val = n := by
  change n % Verity.Core.Uint256.modulus = n
  exact Nat.mod_eq_of_lt h

theorem pow256_eq (k : Nat) : (2 : Nat) ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

/-- Byte `k` of a word written with `writePhysicalMemoryValue` is byte `k` of `wordBytes`. -/
theorem valueWord_ofNat_byte {v : Nat} (hv : v < 2 ^ 256) (k : Nat) (hk : k < 32) :
    UInt8.ofNat ((valueWord (Verity.Core.Uint256.ofNat v)) ⟨k, hk⟩).val =
      (Denote.wordBytes v)[k]'(by simp [Denote.wordBytes, hk]) := by
  simp only [valueWord, Denote.wordBytes, List.getElem_map, List.getElem_range,
    uint256_ofNat_val_of_lt hv, pow256_eq]

theorem selector_div {sel i : Nat} (hi : i < 4) :
    sel * 2 ^ 224 / 256 ^ (31 - i) = sel / 256 ^ (3 - i) := by
  have hSplit : (256 : Nat) ^ (31 - i) = 2 ^ 224 * 256 ^ (3 - i) := by
    have h224 : (2 : Nat) ^ 224 = 256 ^ 28 := by rw [← pow256_eq]
    rw [h224, ← Nat.pow_add]
    congr 1
    omega
  rw [hSplit, Nat.mul_comm sel, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 224)]

/-- The first four bytes of the selector word are the selector bytes. -/
theorem valueWord_selector_byte {sel : Nat} (hSel : sel < 2 ^ 32) (i : Nat) (hi : i < 4) :
    UInt8.ofNat ((valueWord (Verity.Core.Uint256.ofNat (sel * 2 ^ 224))) ⟨i, by omega⟩).val =
      (selectorBytes sel)[i]'(by simp [selectorBytes, hi]) := by
  have hLt : sel * 2 ^ 224 < 2 ^ 256 := by
    have : (2 : Nat) ^ 256 = 2 ^ 32 * 2 ^ 224 := by rw [← Nat.pow_add]
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right hSel (Nat.two_pow_pos 224)
  simp only [valueWord, selectorBytes, List.getElem_map, List.getElem_range,
    uint256_ofNat_val_of_lt hLt, selector_div hi]

/-! ## Words of a byte list -/

theorem length_flatMap_wordBytes (ws : List Nat) :
    (ws.flatMap Denote.wordBytes).length = 32 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [Denote.wordBytes, List.length_map, List.length_range]
      omega

theorem getElem_flatMap_wordBytes :
    ∀ (ws : List Nat) (q : Nat) (hq : q < (ws.flatMap Denote.wordBytes).length),
      (ws.flatMap Denote.wordBytes)[q] =
        (Denote.wordBytes (ws[q / 32]'(by
          rw [length_flatMap_wordBytes] at hq; omega)))[q % 32]'(by
          simp [Denote.wordBytes]; omega)
  | [], q, hq => by simp at hq
  | w :: ws, q, hq => by
      have hLen : (Denote.wordBytes w).length = 32 := by simp [Denote.wordBytes]
      simp only [List.flatMap_cons]
      by_cases hLow : q < 32
      · rw [List.getElem_append_left (by rw [hLen]; exact hLow)]
        simp [Nat.div_eq_of_lt hLow, Nat.mod_eq_of_lt hLow]
      · have hq' : q - 32 < (ws.flatMap Denote.wordBytes).length := by
          simp only [List.flatMap_cons, List.length_append, hLen] at hq; omega
        rw [List.getElem_append_right (by rw [hLen]; omega)]
        simp only [hLen]
        rw [getElem_flatMap_wordBytes ws (q - 32) hq']
        have hDiv : q / 32 = (q - 32) / 32 + 1 := by omega
        have hMod : q % 32 = (q - 32) % 32 := by omega
        simp only [hDiv, hMod, List.getElem_cons_succ]

/-! ## Reading back the first returned word -/

theorem readByte_copyFrom_inside (m : Memory) (source : Nat → Byte) (dst size i : Nat)
    (hi : i < size) :
    (m.copyFrom source dst 0 size).readByte (dst + i) = source i := by
  have hSize : size ≠ 0 := by omega
  have hCover : dst + size ≤ (m.copyFrom source dst 0 size).size := by
    simp only [Memory.copyFrom, hSize, if_false, Memory.expand]
    exact Nat.le_trans (expandedLength_covers _) (Nat.le_max_right _ _)
  rw [Memory.readByte, if_pos (by omega)]
  simp only [Memory.copyFrom, hSize, if_false]
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1
  omega

theorem rawPhysicalByte_val_of_lt (data : List UInt8) (i : Nat) (hi : i < data.length) :
    (Denote.rawPhysicalByte data i).val = (data[i]'hi).toNat := by
  simp [Denote.rawPhysicalByte, List.getElem?_eq_getElem hi]

theorem ofFn_rawPhysicalByte (data : List UInt8) (hLen : 32 ≤ data.length) :
    (List.ofFn fun i : Fin 32 => Denote.rawPhysicalByte data i.val).map (·.val) =
      (data.take 32).map (·.toNat) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_take]
    exact rawPhysicalByte_val_of_lt data i (by simp at h1; omega)

theorem foldl_bytes_map {α : Type} (f : α → Nat) (xs : List α) :
    xs.foldl (fun acc b => acc * 256 + f b) 0 =
      (xs.map f).foldl (fun acc b => acc * 256 + b) 0 := by
  generalize (0 : Nat) = a
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons]; exact ih _

/-- The word the transport reads back at `p` after copying 32 returned bytes there is
    SolAST's first ABI word of the return data. -/
theorem copied_word_eq_abiWordAt (w : Verity.ContractState) (data : List UInt8) (p : Nat)
    (hLen : 32 ≤ data.length) :
    ((w.copyPhysicalMemory (Denote.rawPhysicalByte data) p 0 32).memory p).val =
      (abiWordAt data 0).val := by
  have hRead : (w.copyPhysicalMemory (Denote.rawPhysicalByte data) p 0 32).byteMemory.readWord p =
      fun i : Fin 32 => Denote.rawPhysicalByte data i.val := by
    funext i
    exact readByte_copyFrom_inside _ _ p 32 i.val i.isLt
  change (wordValue ((w.copyPhysicalMemory (Denote.rawPhysicalByte data) p 0 32).byteMemory.readWord
    p)).val = _
  rw [hRead]
  simp only [wordValue, abiWordAt, Nat.mul_zero, List.drop_zero]
  rw [foldl_bytes_map (fun b : Byte => b.val), foldl_bytes_map (fun b : UInt8 => b.toNat),
    ofFn_rawPhysicalByte data hLen]
  rfl

/-! ## Argument expressions the transport can re-evaluate -/

/-- Literals, locals and parameters: their value depends only on the bindings. -/
def isAtom : Expr → Bool
  | .literal _ | .localVar _ | .param _ => true
  | _ => false

/-- The atom does not read the binding `r`. -/
def atomAvoids (r : String) : Expr → Bool
  | .localVar x | .param x => x != r
  | _ => true

theorem evalExpr_atom_of_bindings {oracle : DenoteOracle} {fields : List Field}
    {st st' : Denote.DenoteState} {e : Expr} (hA : isAtom e = true)
    (hB : ∀ x, atomAvoids x e = false → Denote.lookupValue st'.bindings x =
      Denote.lookupValue st.bindings x) :
    Denote.evalExpr oracle fields st' e = Denote.evalExpr oracle fields st e := by
  cases e <;> simp only [isAtom, reduceCtorEq] at hA
  · rfl
  · rename_i x; simp only [Denote.evalExpr]; rw [hB x (by simp [atomAvoids])]
  · rename_i x; simp only [Denote.evalExpr]; rw [hB x (by simp [atomAvoids])]

theorem evalExprList_atoms_of_bindings {oracle : DenoteOracle} {fields : List Field}
    {st st' : Denote.DenoteState} :
    ∀ {es : List Expr}, (∀ e ∈ es, isAtom e = true) →
      (∀ x, (∀ e ∈ es, atomAvoids x e = true) ∨
        Denote.lookupValue st'.bindings x = Denote.lookupValue st.bindings x) →
      Denote.evalExprList oracle fields st' es = Denote.evalExprList oracle fields st es
  | [], _, _ => rfl
  | e :: es, hA, hB => by
      have hHead : Denote.evalExpr oracle fields st' e = Denote.evalExpr oracle fields st e := by
        refine evalExpr_atom_of_bindings (hA e (List.Mem.head _)) fun x hx => ?_
        rcases hB x with h | h
        · rw [h e (List.Mem.head _)] at hx; cases hx
        · exact h
      have hTail : Denote.evalExprList oracle fields st' es =
          Denote.evalExprList oracle fields st es := by
        refine evalExprList_atoms_of_bindings (fun a ha => hA a (List.Mem.tail _ ha)) fun x => ?_
        rcases hB x with h | h
        · exact Or.inl fun a ha => h a (List.Mem.tail _ ha)
        · exact Or.inr h
      simp only [Denote.evalExprList, hHead, hTail]

/-- Same bindings: atoms evaluate alike. -/
theorem evalExprList_atoms_same {oracle : DenoteOracle} {fields : List Field}
    {st st' : Denote.DenoteState} {es : List Expr} (hA : ∀ e ∈ es, isAtom e = true)
    (hB : st'.bindings = st.bindings) :
    Denote.evalExprList oracle fields st' es = Denote.evalExprList oracle fields st es :=
  evalExprList_atoms_of_bindings hA fun _ => Or.inr (by rw [hB])

/-! ## The argument stores -/

/-- The memory after the transport's argument stores `mstore(p + 4 + 32 i, v_i)`. -/
def storeArgWords (w : Verity.ContractState) (p : Nat) : Nat → List Nat → Verity.ContractState
  | _, [] => w
  | i, v :: vs =>
      storeArgWords (w.writePhysicalMemoryValue (Denote.wordNormalize (p + 4 + i * 32))
        (Verity.Core.Uint256.ofNat v)) p (i + 1) vs

theorem byteStaticArgumentStores_atoms {oracle : DenoteOracle} {fields : List Field} {p : Nat} :
    ∀ (st : Denote.DenoteState) (idx : Nat) (args : List Expr) (vals : List Nat),
      (∀ a ∈ args, isAtom a = true) →
      Denote.evalExprList oracle fields st args = some vals →
      ∃ reads, Denote.byteStaticArgumentStores oracle fields p st idx args =
        some ({ st with world := storeArgWords st.world p idx vals }, reads)
  | st, idx, [], vals, _, h => by
      simp only [Denote.evalExprList, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl⟩
  | st, idx, a :: as, vals, hA, h => by
      simp only [Denote.evalExprList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h
      let w' := st.world.writePhysicalMemoryValue (Denote.wordNormalize (p + 4 + idx * 32))
        (Verity.Core.Uint256.ofNat v)
      let next : Denote.DenoteState := { st with world := w' }
      have hvs' : Denote.evalExprList oracle fields next as = some vs := by
        have hSame := evalExprList_atoms_same (oracle := oracle) (fields := fields) (st := st)
          (st' := next) (fun e he => hA e (List.Mem.tail _ he)) rfl
        rw [hSame]; exact hvs
      obtain ⟨reads, hR⟩ := byteStaticArgumentStores_atoms next (idx + 1) as vs
        (fun e he => hA e (List.Mem.tail _ he)) hvs'
      refine ⟨(st, a) :: reads, ?_⟩
      simp only [Denote.byteStaticArgumentStores, hv, Option.bind_eq_bind, Option.bind_some]
      rw [hR]
      rfl

theorem storeArgWords_byte_outside (p : Nat) :
    ∀ (w : Verity.ContractState) (idx : Nat) (vals : List Nat) (q : Nat),
      p + 4 + 32 * (idx + vals.length) ≤ 2 ^ 256 →
      (q < p + 4 + 32 * idx ∨ p + 4 + 32 * (idx + vals.length) ≤ q) →
      (storeArgWords w p idx vals).physicalByte q = w.physicalByte q
  | w, idx, [], q, _, _ => rfl
  | w, idx, v :: vs, q, hRoom, hOut => by
      simp only [List.length_cons] at hRoom hOut
      simp only [storeArgWords]
      rw [storeArgWords_byte_outside p _ (idx + 1) vs q (by omega) (by omega),
        Denote.wordNormalize, uint256_ofNat_val_of_lt (by omega)]
      exact Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_byte_outside _ _ _ _ (by omega)

theorem storeArgWords_byte_inside (p : Nat) :
    ∀ (w : Verity.ContractState) (idx : Nat) (vals : List Nat) (j k : Nat) (hj : j < vals.length)
      (hk : k < 32),
      p + 4 + 32 * (idx + vals.length) ≤ 2 ^ 256 →
      (storeArgWords w p idx vals).physicalByte (p + 4 + 32 * (idx + j) + k) =
        (valueWord (Verity.Core.Uint256.ofNat vals[j])) ⟨k, hk⟩
  | w, idx, [], j, k, hj, _, _ => by simp at hj
  | w, idx, v :: vs, j, k, hj, hk, hRoom => by
      simp only [List.length_cons] at hRoom hj
      simp only [storeArgWords]
      cases j with
      | zero =>
          rw [storeArgWords_byte_outside p _ (idx + 1) vs _ (by omega) (by omega),
            Denote.wordNormalize, uint256_ofNat_val_of_lt (by omega)]
          have hEq : p + 4 + 32 * (idx + 0) + k = (p + 4 + idx * 32) + (⟨k, hk⟩ : Fin 32).val := by
            simp only [Nat.add_zero]; omega
          rw [hEq, Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_byte_at]
          rfl
      | succ j =>
          have hEq : p + 4 + 32 * (idx + (j + 1)) + k = p + 4 + 32 * (idx + 1 + j) + k := by omega
          rw [hEq, storeArgWords_byte_inside p _ (idx + 1) vs j k (by omega) hk (by omega)]
          rfl

/-- The prepared memory of the typed `staticcall` transport: selector word at `p`, the argument
    words after it, then the free-pointer bump at `64`. -/
def preparedWorld (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat) :
    Verity.ContractState :=
  (storeArgWords (w.writePhysicalMemoryValue p (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))
    p 0 vals).writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat bump)

theorem preparedWorld_byte (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat)
    (hP : 96 ≤ p) (i : Nat) :
    (preparedWorld w p sel bump vals).physicalByte (p + i) =
      (storeArgWords (w.writePhysicalMemoryValue p (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))
        p 0 vals).physicalByte (p + i) :=
  Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_byte_outside _ _ _ _
    (by omega)

theorem calldata_byte_selector (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat)
    (hSel : sel < 2 ^ 32) (hP : 96 ≤ p) (hRoom : p + 4 + 32 * vals.length ≤ 2 ^ 256)
    (i : Nat) (hi : i < 4) :
    UInt8.ofNat ((preparedWorld w p sel bump vals).physicalByte (p + i)).val =
      (selectorBytes sel)[i]'(by simp [selectorBytes, hi]) := by
  rw [preparedWorld_byte w p sel bump vals hP,
    storeArgWords_byte_outside p _ 0 vals _ (by omega) (Or.inl (by omega))]
  rw [show p + i = p + (⟨i, by omega⟩ : Fin 32).val from rfl,
    Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_byte_at]
  exact valueWord_selector_byte hSel i hi

theorem calldata_byte_arg (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat)
    (hP : 96 ≤ p) (hRoom : p + 4 + 32 * vals.length ≤ 2 ^ 256) (hVals : ∀ v ∈ vals, v < 2 ^ 256)
    (q : Nat) (hq : q < (vals.flatMap Denote.wordBytes).length) :
    UInt8.ofNat ((preparedWorld w p sel bump vals).physicalByte (p + (4 + q))).val =
      (vals.flatMap Denote.wordBytes)[q] := by
  have hLen := length_flatMap_wordBytes vals
  have hj : q / 32 < vals.length := by omega
  have hk : q % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [preparedWorld_byte w p sel bump vals hP]
  have hEq : p + (4 + q) = p + 4 + 32 * (0 + q / 32) + q % 32 := by omega
  rw [hEq, storeArgWords_byte_inside p _ 0 vals (q / 32) (q % 32) hj hk (by omega),
    getElem_flatMap_wordBytes vals q hq]
  exact valueWord_ofNat_byte (hVals _ (List.getElem_mem hj)) (q % 32) hk

/-- The calldata the transport sends is SolAST's selector-then-words encoding. -/
theorem transport_calldata (w : Verity.ContractState) (p sel bump : Nat) (vals : List Nat)
    (hSel : sel < 2 ^ 32) (hP : 96 ≤ p) (hRoom : p + 4 + 32 * vals.length ≤ 2 ^ 256)
    (hVals : ∀ v ∈ vals, v < 2 ^ 256) :
    (List.range (4 + vals.length * 32)).map
        (fun i => UInt8.ofNat ((preparedWorld w p sel bump vals).physicalByte (p + i)).val) =
      selectorBytes sel ++ vals.flatMap Denote.wordBytes := by
  have hLen := length_flatMap_wordBytes vals
  have hSelLen : (selectorBytes sel).length = 4 := by simp [selectorBytes]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, hSelLen, hLen]; omega
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < 4
    · rw [List.getElem_append_left (by rw [hSelLen]; exact hi)]
      exact calldata_byte_selector w p sel bump vals hSel hP hRoom i hi
    · rw [List.getElem_append_right (by rw [hSelLen]; omega)]
      have hq : i - (selectorBytes sel).length < (vals.flatMap Denote.wordBytes).length := by
        rw [hSelLen, hLen]; omega
      have hEq : p + i = p + (4 + (i - (selectorBytes sel).length)) := by rw [hSelLen]; omega
      rw [hEq]
      exact calldata_byte_arg w p sel bump vals hP hRoom hVals _ hq

/-! ## Memory-only world changes -/

theorem install_install (w : Verity.ContractState) (m1 m2 : Memory) :
    (w.installPhysicalMemory m1).installPhysicalMemory m2 = w.installPhysicalMemory m2 := rfl

theorem storeArgWords_install (p : Nat) :
    ∀ (w : Verity.ContractState) (m : Memory) (i : Nat) (vals : List Nat),
      ∃ m', storeArgWords (w.installPhysicalMemory m) p i vals = w.installPhysicalMemory m'
  | w, m, _, [] => ⟨m, rfl⟩
  | w, m, i, v :: vs => by
      simp only [storeArgWords, Verity.ContractState.writePhysicalMemoryValue,
        Verity.ContractState.writePhysicalMemoryWord, install_install]
      exact storeArgWords_install p w _ (i + 1) vs

/-- The prepared world differs from the frame's world only in memory. -/
theorem preparedWorld_eq_install (w : Verity.ContractState) (p sel bump : Nat)
    (vals : List Nat) : ∃ m, preparedWorld w p sel bump vals = w.installPhysicalMemory m := by
  obtain ⟨m', hm'⟩ := storeArgWords_install p w
    (w.byteMemory.writeWord p (valueWord (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))) 0 vals
  simp only [preparedWorld, Verity.ContractState.writePhysicalMemoryValue,
    Verity.ContractState.writePhysicalMemoryWord]
  rw [hm', install_install]
  exact ⟨_, rfl⟩

/-! ## The prepared request -/

theorem lookupValue_bindValue_ne (bindings : Denote.Env) {written query : String} (val : Nat)
    (hNe : query ≠ written) :
    Denote.lookupValue (Denote.bindValue bindings written val) query =
      Denote.lookupValue bindings query := by
  have hBeq : (written == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = written) && decide (a.1 = query))) =
      (fun a => a.1 == query) := by
    funext a
    by_cases h : a.1 = query <;> simp [h, hNe]
  simp [Denote.lookupValue, Denote.bindValue, hBeq, List.find?_filter, hPred]

/-- Atom operands that avoid `r` evaluate alike once `r` is bound to `0`. -/
theorem atoms_eval_split {oracle : DenoteOracle} {fields : List Field}
    {state : Denote.DenoteState} {r : String} {tv : Nat} {tE : Expr} {aEs : List Expr}
    {vals : List Nat}
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hEval : Denote.evalExprList oracle fields state (tE :: aEs) = some (tv :: vals))
    (st : Denote.DenoteState) (hB : st.bindings = Denote.bindValue state.bindings r 0) :
    Denote.evalExpr oracle fields st tE = some tv ∧
      Denote.evalExprList oracle fields st aEs = some vals := by
  rw [← evalExprList_atoms_of_bindings (st' := st) (st := state) hAtoms (fun x => by
    by_cases hx : x = r
    · subst hx; exact Or.inl hAvoid
    · exact Or.inr (by rw [hB]; exact lookupValue_bindValue_ne _ _ hx))] at hEval
  simp only [Denote.evalExprList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, List.cons.injEq] at hEval
  obtain ⟨tv', htv, vs', hvs, rfl, rfl⟩ := hEval
  exact ⟨htv, hvs⟩

/-- The typed `staticcall` transport's preparation on atom arguments: the request carries
    SolAST's calldata, and the frame only gains the zeroed result binding and memory. -/
theorem prepareByteWordCall_atoms {oracle : DenoteOracle} {fields : List Field}
    {state : Denote.DenoteState} {r : String} {sel gas tv : Nat} {tE : Expr}
    {aEs : List Expr} {vals : List Nat}
    (hSel : sel < 2 ^ 32) (hGas : state.byteCallGas = some gas)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hEval : Denote.evalExprList oracle fields state (tE :: aEs) = some (tv :: vals)) :
    let p := (state.world.memory 64).val
    let frame : Denote.DenoteState :=
      { state with bindings := Denote.bindValue state.bindings r 0
                   world := preparedWorld state.world p sel
                     (p + ((4 + aEs.length * 32 + 31) / 32) * 32) vals }
    ∃ reads, Denote.prepareByteWordCall .staticcall oracle fields state r sel aEs.length
        (tE :: aEs) true =
      .ok { request := { kind := .staticcall, caller := frame.world.thisAddress.val
                         target := tv % 2 ^ 160, value := 0, gas
                         calldata := (List.range (4 + aEs.length * 32)).map fun i =>
                           UInt8.ofNat (frame.world.physicalByte (p + i)).val }
            frame, pointer := p, reads } := by
  intro p frame
  unfold Denote.prepareByteWordCall
  simp only [hSel, List.length_cons, hGas, List.head?_cons, List.drop_succ_cons, List.drop_zero]
  have hTailAtoms : ∀ e ∈ aEs, isAtom e = true := fun e he => hAtoms e (List.Mem.tail _ he)
  let selSt : Denote.DenoteState :=
    { state with bindings := Denote.bindValue state.bindings r 0, byteCallGas := some gas
                 world := state.world.writePhysicalMemoryValue p
                   (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)) }
  obtain ⟨reads, hR⟩ := byteStaticArgumentStores_atoms (p := p) selSt 0 aEs vals hTailAtoms
    (atoms_eval_split hAtoms hAvoid hEval selSt rfl).2
  refine ⟨reads ++ [(frame, tE)], ?_⟩
  simp only [ite_true, beq_self_eq_true]
  rw [hR]
  dsimp only
  let prepW := (storeArgWords selSt.world p 0 vals).writePhysicalMemoryValue 64
    (Verity.Core.Uint256.ofNat (p + (4 + aEs.length * 32 + 31) / 32 * 32))
  let prepSt : Denote.DenoteState := { selSt with world := prepW }
  rw [(atoms_eval_split hAtoms hAvoid hEval prepSt rfl).1]
  simp only [frame, selSt, preparedWorld, ← hGas]
  rfl

/-! ## The transport statement -/

/-- What the typed `staticcall` transport does once its request is answered. -/
def staticWordOutcome (frame : Denote.DenoteState) (p : Nat) (r : String)
    (obs : ByteExternalCall.Observation Verity.ContractState Verity.StorageKey) :
    Denote.StmtOutcome :=
  if !obs.success then .revertWithData obs.returndata
  else if obs.returndata.length < 32 then .revertWithData []
  else
    let world := obs.world.copyPhysicalMemory (Denote.rawPhysicalByte obs.returndata) p 0 32
    .continue { frame with
      world := { world with rawReturndata := some obs.returndata }
      bindings := Denote.bindValue frame.bindings r (world.memory p).val
      byteCallAccesses := frame.byteCallAccesses ++ obs.touched }

/-- `execStmt` of the typed `staticcall` transport on atom arguments (let form). -/
theorem execStmt_staticUint256_atoms_let {oracle : DenoteOracle} {fields : List Field}
    {state : Denote.DenoteState} {mod : Compiler.ECM.ExternalCallModule} {r : String}
    {sel gas tv : Nat} {tE : Expr} {aEs : List Expr} {vals : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hAdv : state.byteCallAdversary = some A)
    (hSel : sel < 2 ^ 32) (hGas : state.byteCallGas = some gas)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hEval : Denote.evalExprList oracle fields state (tE :: aEs) = some (tv :: vals)) :
    let p := (state.world.memory 64).val
    let frame : Denote.DenoteState :=
      { state with bindings := Denote.bindValue state.bindings r 0
                   world := preparedWorld state.world p sel
                     (p + ((4 + aEs.length * 32 + 31) / 32) * 32) vals }
    let req : ByteExternalCall.Request :=
      { kind := .staticcall, caller := frame.world.thisAddress.val, target := tv % 2 ^ 160
        value := 0, gas
        calldata := (List.range (4 + aEs.length * 32)).map fun i =>
          UInt8.ofNat (frame.world.physicalByte (p + i)).val }
    A.accepts req frame.world = true →
    Denote.execStmt oracle fields state (.ecm mod (tE :: aEs)) =
      staticWordOutcome frame p r (ByteExternalCall.execute A req frame.world) := by
  intro p frame req hAcc
  obtain ⟨reads, hPrep⟩ := prepareByteWordCall_atoms (oracle := oracle) (fields := fields)
    (state := state) (r := r) hSel hGas hAtoms hAvoid hEval
  rw [Denote.execStmt]
  simp only [hBT]
  have hRun : Denote.executeByteStaticCall oracle fields state mod r sel aEs.length (tE :: aEs) =
      .ok (staticWordOutcome frame p r (ByteExternalCall.execute A req frame.world),
        (ByteExternalCall.execute A req frame.world).touched) := by
    have hChk : ∀ rq w, rq = req → w = frame.world →
        ByteExternalCall.executeChecked A rq w = .ok (ByteExternalCall.execute A req frame.world) := by
      intro rq w h1 h2; subst h1 h2; exact ByteExternalCall.executeChecked_agrees A req frame.world hAcc
    unfold Denote.executeByteStaticCall Denote.prepareByteStaticCall
    simp only [hMod, hAdv, hPrep, bind, Except.bind, pure, Except.pure]
    rw [hChk _ _ rfl rfl]
    simp only [staticWordOutcome]
    by_cases hS : (ByteExternalCall.execute A req frame.world).success = true
    · by_cases hL : (ByteExternalCall.execute A req frame.world).returndata.length < 32
      · simp only [hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, frame, hAdv]; rfl
    · have hS' : (ByteExternalCall.execute A req frame.world).success = false := by simpa using hS
      simp only [hS', Bool.not_false, ↓reduceIte]
  rw [hRun]

/-- `execStmt` of the typed `staticcall` transport on atom arguments. -/
theorem execStmt_staticUint256_atoms {oracle : DenoteOracle} {fields : List Field}
    {state : Denote.DenoteState} {mod : Compiler.ECM.ExternalCallModule} {r : String}
    {sel gas tv : Nat} {tE : Expr} {aEs : List Expr} {vals : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hAdv : state.byteCallAdversary = some A)
    (hSel : sel < 2 ^ 32) (hGas : state.byteCallGas = some gas)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hEval : Denote.evalExprList oracle fields state (tE :: aEs) = some (tv :: vals))
    (W : Verity.ContractState)
    (hW : W = preparedWorld state.world (state.world.memory 64).val sel
      ((state.world.memory 64).val + ((4 + aEs.length * 32 + 31) / 32) * 32) vals)
    (req : ByteExternalCall.Request)
    (hReq : req = { kind := .staticcall, caller := W.thisAddress.val, target := tv % 2 ^ 160
                    value := 0, gas
                    calldata := (List.range (4 + aEs.length * 32)).map fun i =>
                      UInt8.ofNat (W.physicalByte ((state.world.memory 64).val + i)).val })
    (hAcc : A.accepts req W = true) :
    Denote.execStmt oracle fields state (.ecm mod (tE :: aEs)) =
      staticWordOutcome { state with bindings := Denote.bindValue state.bindings r 0, world := W }
        (state.world.memory 64).val r (ByteExternalCall.execute A req W) := by
  subst hW hReq
  exact execStmt_staticUint256_atoms_let hBT hMod hAdv hSel hGas hAtoms hAvoid hEval hAcc

end Compiler.Proofs.SolidityImport.SolAST.CallBytes
