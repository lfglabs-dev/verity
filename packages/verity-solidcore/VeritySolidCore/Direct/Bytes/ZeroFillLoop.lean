import VeritySolidCore.Direct.Bytes.ByteObs

/-!
# Word-store zero-fill loop rule (`ZeroFillLoop`)

Statement-level execution rule for the importer's word-store zero-fill `forEach` loop:
```
forEach iv cnt [mstore (pv + iv * 32) 0]
```
Establishes zero bytes on `[P, P + 32 * n)`, frame outside, and preserves
`PhysicalMemory.Coherent` and all variable bindings other than `iv`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open VeritySolidCore.Direct
open Verity.Core
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_other
  lookupValue_bindValue_same)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil)

/-- Memory-level model of `i` iterations of zero-filling 32-byte words starting at `P`. -/
def zeroFillMem (m0 : Memory) (P : Nat) : Nat → Memory
  | 0 => m0
  | i + 1 => (zeroFillMem m0 P i).writeWord (P + i * 32) (valueWord (Uint256.ofNat 0))

/-- After `i` zero-fill iterations, bytes in `[P, P + 32 * i)` are 0 and all other bytes
    are unchanged. -/
theorem zeroFillMem_readByte (m0 : Memory) (P : Nat) :
    ∀ i x, ((zeroFillMem m0 P i).readByte x).val =
      if P ≤ x ∧ x < P + 32 * i then 0 else (m0.readByte x).val
  | 0, x => by simp [zeroFillMem]
  | i + 1, x => by
      simp only [zeroFillMem]
      by_cases hin : P + i * 32 ≤ x ∧ x < P + i * 32 + 32
      · obtain ⟨k, rfl⟩ : ∃ k, x = P + i * 32 + k := ⟨x - (P + i * 32), by omega⟩
        have hr := Memory.readByte_writeWord_at (zeroFillMem m0 P i) (P + i * 32)
          (valueWord (Uint256.ofNat 0)) ⟨k, by omega⟩
        simp only at hr
        rw [hr, valueWord_zero, if_pos (by omega)]
        rfl
      · rw [Memory.readByte_writeWord_outside _ _ _ _ (by omega), zeroFillMem_readByte m0 P i x]
        by_cases hprev : P ≤ x ∧ x < P + 32 * i
        · rw [if_pos hprev, if_pos (by omega)]
        · rw [if_neg hprev, if_neg (by omega)]

/-- The zero-fill loop body emitted by the importer. -/
def zeroFillBody (iv pv : String) : List Stmt :=
  [.mstore (.add (.localVar pv) (.mul (.localVar iv) (.literal 32))) (.literal 0)]

section Exec

variable {oracle : DenoteOracle} {fields : List Field}

/-- One iteration of `zeroFillBody` writes a zero word at `P + i * 32`. -/
theorem zeroFillBody_exec (st : DenoteState) {iv pv : String} {P i : Nat}
    (hiv : lookupValue st.bindings iv = i) (hpv : lookupValue st.bindings pv = P)
    (hbound : P + (i + 1) * 32 < 2 ^ 256) :
    execStmtList oracle fields st (zeroFillBody iv pv) =
      .continue { st with
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord (P + i * 32) (valueWord (Uint256.ofNat 0))) } := by
  have hP : evalExpr oracle fields st (.localVar pv) = some P := by rw [eval_localVar, hpv]
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hiv]
  have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
  have h0 : evalExpr oracle fields st (.literal 0) = some 0 := lit_small (by decide)
  have hmul := eval_mul hI h32
  rw [u_mul (by omega) (by omega) (by decide)] at hmul
  have haddr := eval_add hP hmul
  rw [u_add (by omega)] at haddr
  simp only [zeroFillBody, execStmtList_cons, exec_mstore haddr h0, execStmtList_nil]
  rfl

/-- Induction on the remaining `n` iterations of `zeroFillBody` starting from index `k`. -/
theorem zeroFillLoop_exec {iv pv : String} {P N : Nat}
    (W : Verity.ContractState) (base : Env)
    (hpv : lookupValue base pv = P) (hne : pv ≠ iv) (hbound : P + 32 * N < 2 ^ 256) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.world = W.installPhysicalMemory (zeroFillMem W.byteMemory P k) →
      (∀ y, y ≠ iv → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv (fun ls => execStmtList oracle fields ls (zeroFillBody iv pv))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory (zeroFillMem W.byteMemory P (k + n)) } ∧
        ∀ y, y ≠ iv → lookupValue bs y = lookupValue base y
  | 0, k, st, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]
        show k % Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := zeroFillBody_exec (oracle := oracle) (fields := fields) ls
        hkiv (by rw [hlsb _ hne, hb _ hne, hpv]) (by omega)
      obtain ⟨bs, hrest, hbs⟩ := zeroFillLoop_exec W base hpv hne hbound n (k + 1)
        { ls with world := (ls.world.installPhysicalMemory
            (ls.world.byteMemory.writeWord (P + k * 32) (valueWord (Uint256.ofNat 0)))) }
        (by omega) (by rw [show ls.world = st.world from rfl, hw]; rfl)
        (fun y hy => by rw [hlsb y hy, hb y hy])
      refine ⟨bs, ?_, hbs⟩
      rw [execForEachLoop]; dsimp only; rw [hstep]
      dsimp only
      rw [hrest, show k + 1 + n = k + (n + 1) by omega]

/-- **Zero-fill loop rule**: executing `forEach iv cnt [mstore (pv + iv * 32) 0]` zeroes
    `[P, P + 32 * n)`, frames all other bytes and bindings (`y ≠ iv`), and preserves
    `PhysicalMemory.Coherent`. -/
theorem forEach_zeroFill (st : DenoteState) {iv pv : String} {cnt : Expr} {P n : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcnt : evalExpr oracle fields st cnt = some n)
    (hpv : lookupValue st.bindings pv = P) (hbound : P + 32 * n < 2 ^ 256) (hne : pv ≠ iv) :
    ∃ bs, execStmt oracle fields st (.forEach iv cnt (zeroFillBody iv pv)) =
        .continue { st with
          bindings := bs
          world := st.world.installPhysicalMemory (zeroFillMem st.world.byteMemory P n) } ∧
      (∀ y, y ≠ iv → lookupValue bs y = lookupValue st.bindings y) ∧
      (∀ x, ((zeroFillMem st.world.byteMemory P n).readByte x).val =
        if P ≤ x ∧ x < P + 32 * n then 0 else (st.world.byteMemory.readByte x).val) := by
  obtain ⟨bs, hl, hbs⟩ := zeroFillLoop_exec (oracle := oracle) (fields := fields)
    st.world st.bindings hpv hne hbound n 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega)
    (by show st.world = _; simp only [zeroFillMem]; exact (install_self _ hcoh).symm)
    (fun y hy => lookupValue_bindValue_other _ _ hy)
  refine ⟨bs, ?_, hbs, zeroFillMem_readByte _ P n⟩
  unfold execStmt
  rw [hcnt]
  simpa using hl

/-- `zeroFillMem` establishes `BytesObs` of `32 * n` zero bytes at `P`. -/
theorem bytesObs_zeroFillMem (m0 : Memory) (P n : Nat) :
    BytesObs (zeroFillMem m0 P n) P (List.replicate (32 * n) 0) := by
  intro k hk
  simp only [List.length_replicate] at hk
  rw [zeroFillMem_readByte, if_pos (by omega), List.getElem_replicate]

/-- `zeroFillMem` preserves any `BytesObs` disjoint from `[P, P + 32 * n)`. -/
theorem bytesObs_zeroFillMem_frame {m0 : Memory} {P n q : Nat} {bs : List Nat}
    (hout : q + bs.length ≤ P ∨ P + 32 * n ≤ q) (ho : BytesObs m0 q bs) :
    BytesObs (zeroFillMem m0 P n) q bs := by
  intro k hk
  rw [zeroFillMem_readByte, if_neg (by omega)]
  exact ho k hk

end Exec

end VeritySolidCore.Direct.Bytes
