import VeritySolidCore.Direct.Bytes.ByteObs

/-!
# Word-copy loop rule (`WordCopyLoop`)

Statement-level execution rules for the importer's word-copy `forEach` loops:
- Direct form: `forEach iv cnt [mstore (dst + iv * 32) (mload (src + iv * 32))]`
- Temp-bound form: `forEach iv cnt [letVar tmp (mload (src + iv * 32)), mstore (dst + iv * 32) tmp]`

Moves `BytesObs` across word-aligned copies, frames all bytes outside `[dst, dst + 32 * n)`,
and preserves `PhysicalMemory.Coherent`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open VeritySolidCore.Direct
open Verity.Core
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_other
  lookupValue_bindValue_same)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil)

/-- Memory-level model of `i` word-copy iterations from `src` to `dst`. -/
def wordCopyMem (m0 : Memory) (src dst : Nat) : Nat → Memory
  | 0 => m0
  | i + 1 =>
      let m := wordCopyMem m0 src dst i
      m.writeWord (dst + i * 32) (m.readWord (src + i * 32))

/-- Byte-level characterization of `wordCopyMem` when source and destination windows are
    disjoint (`src + 32 * N ≤ dst ∨ dst + 32 * N ≤ src`). -/
theorem wordCopyMem_readByte (m0 : Memory) (src dst N : Nat)
    (hdisj : src + 32 * N ≤ dst ∨ dst + 32 * N ≤ src) :
    ∀ i, i ≤ N → ∀ x, (wordCopyMem m0 src dst i).readByte x =
      if dst ≤ x ∧ x < dst + 32 * i then m0.readByte (src + (x - dst)) else m0.readByte x
  | 0, _, x => by simp [wordCopyMem]
  | i + 1, hi, x => by
      have ih := wordCopyMem_readByte m0 src dst N hdisj i (by omega)
      simp only [wordCopyMem]
      by_cases hin : dst + i * 32 ≤ x ∧ x < dst + i * 32 + 32
      · obtain ⟨k, rfl⟩ : ∃ k, x = dst + i * 32 + k := ⟨x - (dst + i * 32), by omega⟩
        have hr := Memory.readByte_writeWord_at (wordCopyMem m0 src dst i) (dst + i * 32)
          ((wordCopyMem m0 src dst i).readWord (src + i * 32)) ⟨k, by omega⟩
        simp only at hr
        rw [hr, if_pos (by omega)]
        show (wordCopyMem m0 src dst i).readByte (src + i * 32 + k) = _
        rw [ih, if_neg (by omega)]
        congr 1; omega
      · rw [Memory.readByte_writeWord_outside _ _ _ _ (by omega), ih]
        by_cases hprev : dst ≤ x ∧ x < dst + 32 * i
        · rw [if_pos hprev, if_pos (by omega)]
        · rw [if_neg hprev, if_neg (by omega)]

/-- Word-copy moves `BytesObs` when `bs.length ≤ 32 * n` and windows are disjoint. -/
theorem bytesObs_wordCopyMem {m0 : Memory} {src dst n : Nat} {bs : List Nat}
    (hlen : bs.length ≤ 32 * n) (hdisj : src + 32 * n ≤ dst ∨ dst + 32 * n ≤ src)
    (ho : BytesObs m0 src bs) : BytesObs (wordCopyMem m0 src dst n) dst bs := by
  intro k hk
  rw [wordCopyMem_readByte m0 src dst n hdisj n (Nat.le_refl _), if_pos (by omega)]
  rw [show dst + k - dst = k by omega]
  exact ho k hk

/-- Word-copy preserves any `BytesObs` disjoint from `[dst, dst + 32 * n)`. -/
theorem bytesObs_wordCopyMem_frame {m0 : Memory} {src dst n p : Nat} {bs : List Nat}
    (hdisj : src + 32 * n ≤ dst ∨ dst + 32 * n ≤ src)
    (hout : p + bs.length ≤ dst ∨ dst + 32 * n ≤ p) (ho : BytesObs m0 p bs) :
    BytesObs (wordCopyMem m0 src dst n) p bs := by
  intro k hk
  rw [wordCopyMem_readByte m0 src dst n hdisj n (Nat.le_refl _), if_neg (by omega)]
  exact ho k hk

/-- Direct word-copy loop body: `mstore (dst + iv * 32) (mload (src + iv * 32))`. -/
def wordCopyBody (iv srcV dstV : String) : List Stmt :=
  [.mstore (.add (.localVar dstV) (.mul (.localVar iv) (.literal 32)))
    (.mload (.add (.localVar srcV) (.mul (.localVar iv) (.literal 32))))]

/-- Temp-bound word-copy loop body: `let tmp := mload (src + iv * 32); mstore (dst + iv * 32) tmp`. -/
def wordCopyTempBody (iv tmp srcV dstV : String) : List Stmt :=
  [.letVar tmp (.mload (.add (.localVar srcV) (.mul (.localVar iv) (.literal 32)))),
   .mstore (.add (.localVar dstV) (.mul (.localVar iv) (.literal 32))) (.localVar tmp)]

section Exec

variable {oracle : DenoteOracle} {fields : List Field}

/-- Helper: evaluate `base + iv * 32`. -/
private theorem eval_base_add_mul32 {st : DenoteState} {iv bv : String} {b i : Nat}
    (hb : lookupValue st.bindings bv = b) (hi : lookupValue st.bindings iv = i)
    (hbound : b + i * 32 < 2 ^ 256) :
    evalExpr oracle fields st (.add (.localVar bv) (.mul (.localVar iv) (.literal 32))) =
      some (b + i * 32) := by
  have hB : evalExpr oracle fields st (.localVar bv) = some b := by rw [eval_localVar, hb]
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hi]
  have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
  have hmul := eval_mul hI h32
  rw [u_mul (by omega) (by omega) (by decide)] at hmul
  rw [eval_add hB hmul, u_add (by omega)]

/-- One iteration of `wordCopyBody`. -/
theorem wordCopyBody_exec (st : DenoteState) {iv srcV dstV : String} {s d i : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hbound : s + d + (i + 1) * 32 < 2 ^ 256) :
    execStmtList oracle fields st (wordCopyBody iv srcV dstV) =
      .continue { st with
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord (d + i * 32)
            (st.world.byteMemory.readWord (s + i * 32))) } := by
  have hsrc := eval_base_add_mul32 (oracle := oracle) (fields := fields) hs hiv (by omega)
  have hdst := eval_base_add_mul32 (oracle := oracle) (fields := fields) hd hiv (by omega)
  have hml := eval_mload hsrc
  simp only [wordCopyBody, execStmtList_cons, exec_mstore hdst hml, execStmtList_nil]
  have hw : Uint256.ofNat (st.world.memory (s + i * 32)).val =
      wordValue (st.world.byteMemory.readWord (s + i * 32)) := by
    rw [hcoh]; apply Uint256.ext
    rw [Uint256.val_ofNat, modulus_eq, Nat.mod_eq_of_lt (u_lt _)]
  change StmtOutcome.continue { st with world := (st.world.installPhysicalMemory
      (st.world.byteMemory.writeWord (d + i * 32)
        (valueWord (Uint256.ofNat (st.world.memory (s + i * 32)).val)))) } = _
  rw [hw, valueWord_wordValue]

/-- Induction for `wordCopyBody` over `n` iterations. -/
theorem wordCopyLoop_exec {iv srcV dstV : String} {s d N : Nat}
    (W : Verity.ContractState) (base : Env)
    (hs : lookupValue base srcV = s) (hd : lookupValue base dstV = d)
    (hsrc : srcV ≠ iv) (hdst : dstV ≠ iv) (hbound : s + d + 32 * N < 2 ^ 256) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.world = W.installPhysicalMemory (wordCopyMem W.byteMemory s d k) →
      (∀ y, y ≠ iv → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv (fun ls => execStmtList oracle fields ls (wordCopyBody iv srcV dstV))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory (wordCopyMem W.byteMemory s d (k + n)) } ∧
        ∀ y, y ≠ iv → lookupValue bs y = lookupValue base y
  | 0, k, st, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]; show k % Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := wordCopyBody_exec (oracle := oracle) (fields := fields) ls
        (by rw [show ls.world = st.world from rfl, hw]; exact coherent_install _ _)
        hkiv (by rw [hlsb _ hsrc, hb _ hsrc, hs]) (by rw [hlsb _ hdst, hb _ hdst, hd]) (by omega)
      obtain ⟨bs, hrest, hbs⟩ := wordCopyLoop_exec W base hs hd hsrc hdst hbound n (k + 1)
        { ls with world := (ls.world.installPhysicalMemory
            (ls.world.byteMemory.writeWord (d + k * 32)
              (ls.world.byteMemory.readWord (s + k * 32)))) }
        (by omega) (by rw [show ls.world = st.world from rfl, hw]; rfl)
        (fun y hy => by rw [hlsb y hy, hb y hy])
      refine ⟨bs, ?_, hbs⟩
      rw [execForEachLoop]; dsimp only; rw [hstep]; dsimp only
      rw [hrest, show k + 1 + n = k + (n + 1) by omega]

/-- **Direct word-copy loop rule**: `forEach iv cnt [mstore (dst + iv * 32) (mload (src + iv * 32))]`. -/
theorem forEach_wordCopy (st : DenoteState) {iv srcV dstV : String} {cnt : Expr} {s d n : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcnt : evalExpr oracle fields st cnt = some n)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hsrc : srcV ≠ iv) (hdst : dstV ≠ iv) (hbound : s + d + 32 * n < 2 ^ 256)
    (hdisj : s + 32 * n ≤ d ∨ d + 32 * n ≤ s) :
    ∃ bs, execStmt oracle fields st (.forEach iv cnt (wordCopyBody iv srcV dstV)) =
        .continue { st with
          bindings := bs
          world := st.world.installPhysicalMemory (wordCopyMem st.world.byteMemory s d n) } ∧
      (∀ y, y ≠ iv → lookupValue bs y = lookupValue st.bindings y) ∧
      (∀ x, (wordCopyMem st.world.byteMemory s d n).readByte x =
        if d ≤ x ∧ x < d + 32 * n then st.world.byteMemory.readByte (s + (x - d))
        else st.world.byteMemory.readByte x) := by
  obtain ⟨bs, hl, hbs⟩ := wordCopyLoop_exec (oracle := oracle) (fields := fields)
    st.world st.bindings hs hd hsrc hdst hbound n 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega)
    (by show st.world = _; simp only [wordCopyMem]; exact (install_self _ hcoh).symm)
    (fun y hy => lookupValue_bindValue_other _ _ hy)
  refine ⟨bs, ?_, hbs, wordCopyMem_readByte _ s d n hdisj n (Nat.le_refl _)⟩
  unfold execStmt; rw [hcnt]; simpa using hl

/-- One iteration of `wordCopyTempBody`. -/
theorem wordCopyTempBody_exec (st : DenoteState) {iv tmp srcV dstV : String} {s d i : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hivT : iv ≠ tmp) (hdstT : dstV ≠ tmp) (hbound : s + d + (i + 1) * 32 < 2 ^ 256) :
    execStmtList oracle fields st (wordCopyTempBody iv tmp srcV dstV) =
      .continue { st with
        bindings := bindValue st.bindings tmp (st.world.memory (s + i * 32)).val
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord (d + i * 32)
            (st.world.byteMemory.readWord (s + i * 32))) } := by
  have hsrc := eval_base_add_mul32 (oracle := oracle) (fields := fields) hs hiv (by omega)
  have hml := eval_mload hsrc
  set st1 : DenoteState := { st with bindings := bindValue st.bindings tmp (st.world.memory (s + i * 32)).val } with hst1
  have hd1 : lookupValue st1.bindings dstV = d := by rw [lookupValue_bindValue_other _ _ hdstT, hd]
  have hi1 : lookupValue st1.bindings iv = i := by rw [lookupValue_bindValue_other _ _ hivT, hiv]
  have hdst := eval_base_add_mul32 (oracle := oracle) (fields := fields) hd1 hi1 (by omega)
  have htmp : evalExpr oracle fields st1 (.localVar tmp) = some (st.world.memory (s + i * 32)).val := by
    rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_same _ _ _)
  simp only [wordCopyTempBody, execStmtList_cons, exec_letVar hml]
  rw [← hst1, exec_mstore hdst htmp]
  simp only [execStmtList_nil]
  have hw : Uint256.ofNat (st.world.memory (s + i * 32)).val =
      wordValue (st.world.byteMemory.readWord (s + i * 32)) := by
    rw [hcoh]; apply Uint256.ext
    rw [Uint256.val_ofNat, modulus_eq, Nat.mod_eq_of_lt (u_lt _)]
  change StmtOutcome.continue { st1 with world := (st.world.installPhysicalMemory
      (st.world.byteMemory.writeWord (d + i * 32)
        (valueWord (Uint256.ofNat (st.world.memory (s + i * 32)).val)))) } = _
  rw [hw, valueWord_wordValue]

/-- Induction for `wordCopyTempBody` over `n` iterations. -/
theorem wordCopyTempLoop_exec {iv tmp srcV dstV : String} {s d N : Nat}
    (W : Verity.ContractState) (base : Env)
    (hs : lookupValue base srcV = s) (hd : lookupValue base dstV = d)
    (hivT : iv ≠ tmp) (hsrc : srcV ≠ iv ∧ srcV ≠ tmp) (hdst : dstV ≠ iv ∧ dstV ≠ tmp)
    (hbound : s + d + 32 * N < 2 ^ 256) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.world = W.installPhysicalMemory (wordCopyMem W.byteMemory s d k) →
      (∀ y, y ≠ iv → y ≠ tmp → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv
          (fun ls => execStmtList oracle fields ls (wordCopyTempBody iv tmp srcV dstV))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory (wordCopyMem W.byteMemory s d (k + n)) } ∧
        ∀ y, y ≠ iv → y ≠ tmp → lookupValue bs y = lookupValue base y
  | 0, k, st, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]; show k % Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := wordCopyTempBody_exec (oracle := oracle) (fields := fields) ls
        (by rw [show ls.world = st.world from rfl, hw]; exact coherent_install _ _)
        hkiv (by rw [hlsb _ hsrc.1, hb _ hsrc.1 hsrc.2, hs])
        (by rw [hlsb _ hdst.1, hb _ hdst.1 hdst.2, hd]) hivT hdst.2 (by omega)
      obtain ⟨bs, hrest, hbs⟩ := wordCopyTempLoop_exec W base hs hd hivT hsrc hdst hbound n (k + 1)
        { ls with
          bindings := bindValue ls.bindings tmp (ls.world.memory (s + k * 32)).val
          world := (ls.world.installPhysicalMemory
            (ls.world.byteMemory.writeWord (d + k * 32)
              (ls.world.byteMemory.readWord (s + k * 32)))) }
        (by omega) (by rw [show ls.world = st.world from rfl, hw]; rfl)
        (fun y h1 h2 => by rw [lookupValue_bindValue_other _ _ h2, hlsb y h1, hb y h1 h2])
      refine ⟨bs, ?_, hbs⟩
      rw [execForEachLoop]; dsimp only; rw [hstep]; dsimp only
      rw [hrest, show k + 1 + n = k + (n + 1) by omega]

/-- **Temp-bound word-copy loop rule**: `forEach iv cnt (wordCopyTempBody iv tmp srcV dstV)`. -/
theorem forEach_wordCopyTemp (st : DenoteState) {iv tmp srcV dstV : String} {cnt : Expr}
    {s d n : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcnt : evalExpr oracle fields st cnt = some n)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hivT : iv ≠ tmp) (hsrc : srcV ≠ iv ∧ srcV ≠ tmp) (hdst : dstV ≠ iv ∧ dstV ≠ tmp)
    (hbound : s + d + 32 * n < 2 ^ 256)
    (hdisj : s + 32 * n ≤ d ∨ d + 32 * n ≤ s) :
    ∃ bs, execStmt oracle fields st (.forEach iv cnt (wordCopyTempBody iv tmp srcV dstV)) =
        .continue { st with
          bindings := bs
          world := st.world.installPhysicalMemory (wordCopyMem st.world.byteMemory s d n) } ∧
      (∀ y, y ≠ iv → y ≠ tmp → lookupValue bs y = lookupValue st.bindings y) ∧
      (∀ x, (wordCopyMem st.world.byteMemory s d n).readByte x =
        if d ≤ x ∧ x < d + 32 * n then st.world.byteMemory.readByte (s + (x - d))
        else st.world.byteMemory.readByte x) := by
  obtain ⟨bs, hl, hbs⟩ := wordCopyTempLoop_exec (oracle := oracle) (fields := fields)
    st.world st.bindings hs hd hivT hsrc hdst hbound n 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega)
    (by show st.world = _; simp only [wordCopyMem]; exact (install_self _ hcoh).symm)
    (fun y h1 _ => lookupValue_bindValue_other _ _ h1)
  refine ⟨bs, ?_, hbs, wordCopyMem_readByte _ s d n hdisj n (Nat.le_refl _)⟩
  unfold execStmt; rw [hcnt]; simpa using hl

end Exec

end VeritySolidCore.Direct.Bytes
