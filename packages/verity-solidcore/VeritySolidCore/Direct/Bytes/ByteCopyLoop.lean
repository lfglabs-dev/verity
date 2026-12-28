import VeritySolidCore.Direct.Bytes.ZeroFillLoop

/-!
# Byte-copy loop rule (`ByteCopyLoop`) and zero-fill + byte-copy composition

Statement-level execution rule for the importer's byte-copy `forEach` loop (`cpBody`),
factored into small lemmas (every proof ≤ 50 lines):
- Memory-level `cpMem`, `cpMem_readByte`, `bytesObs_cpMem`, `bytesObs_cpMem_frame`.
- Statement-level `cpBody_exec`, `cpLoop_exec`, `forEach_copy`.
- One-call composition `zeroFill_then_byteCopy`: zero-filling a fresh destination and then
  byte-copying `bs` into it establishes `BytesObs` at the destination plus frame outside.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open VeritySolidCore.Direct
open Verity.Core
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_other
  lookupValue_bindValue_same)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil)

/-! ## Memory-level byte copy -/

/-- `n` steps of the byte-copy loop, reading each source byte from the current memory. -/
def cpMem (m0 : Memory) (s d o : Nat) : Nat → Memory
  | 0 => m0
  | i + 1 =>
      let m := cpMem m0 s d o i
      setByteW m (d + (o + i) / 32 * 32) ((o + i) % 32) (m.readByte (s + i)).val

/-- After `i ≤ N` steps, target window `[d + o, d + o + i)` holds the source bytes and all
    other bytes are untouched. -/
theorem cpMem_readByte (m0 : Memory) (s d o N : Nat)
    (hz : ∀ t, t < N → (m0.readByte (d + o + t)).val = 0)
    (hdisj : ∀ t u, t < N → u < N → s + t ≠ d + o + u) :
    ∀ i, i ≤ N → ∀ x, ((cpMem m0 s d o i).readByte x).val =
      if d + o ≤ x ∧ x < d + o + i then (m0.readByte (s + (x - (d + o)))).val
      else (m0.readByte x).val
  | 0, _, x => by simp [cpMem]
  | i + 1, hi, x => by
      have ih := cpMem_readByte m0 s d o N hz hdisj i (by omega)
      have haddr : d + (o + i) / 32 * 32 + (o + i) % 32 = d + o + i := by omega
      have hsrc : ((cpMem m0 s d o i).readByte (s + i)).val = (m0.readByte (s + i)).val := by
        rw [ih, if_neg]; intro h
        exact hdisj i (s + i - (d + o)) (by omega) (by omega) (by omega)
      have htgt : ((cpMem m0 s d o i).readByte (d + (o + i) / 32 * 32 + (o + i) % 32)).val = 0 := by
        rw [haddr, ih, if_neg (by omega)]; exact hz i (by omega)
      simp only [cpMem]
      rw [setByteW_readByte _ (Nat.mod_lt _ (by decide)) (Fin.isLt _) htgt, haddr, hsrc]
      by_cases hx : x = d + o + i
      · subst hx; simp
      · rw [if_neg hx]
        by_cases hw : d + o ≤ x ∧ x < d + o + i
        · rw [ih x, if_pos hw, if_pos (by omega)]
        · rw [ih x, if_neg hw, if_neg (by omega)]

/-- The byte-copy loop moves `BytesObs` from `s` to `d + o`. -/
theorem bytesObs_cpMem {m : Memory} {s d o : Nat} {bs : List Nat}
    (hz : ∀ t, t < bs.length → (m.readByte (d + o + t)).val = 0)
    (hdisj : ∀ t u, t < bs.length → u < bs.length → s + t ≠ d + o + u)
    (ho : BytesObs m s bs) : BytesObs (cpMem m s d o bs.length) (d + o) bs := by
  intro k hk
  rw [cpMem_readByte m s d o bs.length hz hdisj bs.length (Nat.le_refl _), if_pos (by omega)]
  rw [show d + o + k - (d + o) = k by omega]
  exact ho k hk

/-- A byte-copy loop preserves any `BytesObs` disjoint from `[d + o, d + o + N)`. -/
theorem bytesObs_cpMem_frame {m : Memory} {s d o N p : Nat} {bs : List Nat}
    (hz : ∀ t, t < N → (m.readByte (d + o + t)).val = 0)
    (hdisj : ∀ t u, t < N → u < N → s + t ≠ d + o + u)
    (hout : p + bs.length ≤ d + o ∨ d + o + N ≤ p) (ho : BytesObs m p bs) :
    BytesObs (cpMem m s d o N) p bs := by
  intro k hk
  rw [cpMem_readByte m s d o N hz hdisj N (Nat.le_refl _), if_neg (by omega)]
  exact ho k hk

/-! ## Statement-level byte copy -/

/-- The importer's byte-copy loop body. -/
def cpBody (iv B D src dst : String) (offE : Expr) : List Stmt :=
  [.letVar B (.bitAnd (.shr (.mul (.literal 8) (.sub (.literal 31) (.sub (.localVar iv)
      (.mul (.div (.localVar iv) (.literal 32)) (.literal 32)))))
      (.mload (.add (.localVar src) (.mul (.div (.localVar iv) (.literal 32)) (.literal 32)))))
      (.literal 255)),
   .letVar D (.add (.localVar dst) (.mul (.div (.add offE (.localVar iv)) (.literal 32))
      (.literal 32))),
   .mstore (.localVar D) (.add (.mload (.localVar D)) (.shl (.mul (.literal 8) (.sub
      (.literal 31) (.sub (.add offE (.localVar iv)) (.mul (.div (.add offE (.localVar iv))
      (.literal 32)) (.literal 32))))) (.localVar B)))]

section Exec

variable {oracle : DenoteOracle} {fields : List Field}

/-- Statement 1 of `cpBody`: extracts byte `s + i`. -/
private theorem cpBody_eval_byte (st : DenoteState) {iv src : String} {i s : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i) (hs : lookupValue st.bindings src = s)
    (hbound : s + i < 2 ^ 200) :
    evalExpr oracle fields st
      (.bitAnd (.shr (.mul (.literal 8) (.sub (.literal 31) (.sub (.localVar iv)
        (.mul (.div (.localVar iv) (.literal 32)) (.literal 32)))))
        (.mload (.add (.localVar src) (.mul (.div (.localVar iv) (.literal 32)) (.literal 32)))))
        (.literal 255)) =
      some (st.world.byteMemory.readByte (s + i)).val := by
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hiv]
  have hS : evalExpr oracle fields st (.localVar src) = some s := by rw [eval_localVar, hs]
  have hsh := eval_shift8 (oracle := oracle) (fields := fields) hI (by omega)
  have hwa := eval_wordBase (oracle := oracle) (fields := fields) hS hI (by omega)
  have hml := eval_mload hwa
  have h255 : evalExpr oracle fields st (.literal 255) = some 255 := lit_small (by decide)
  rw [eval_bitAnd (eval_shr hsh hml) h255]
  congr 1
  rw [shr_and_255 (u_lt _) (by omega), hcoh, wordValue_dig _ ⟨i % 32, Nat.mod_lt _ (by decide)⟩]
  show (st.world.byteMemory.readByte (s + i / 32 * 32 + i % 32)).val = _
  congr 2; omega

/-- Statement 2 of `cpBody`: computes destination word address `d + (o + i) / 32 * 32`. -/
private theorem cpBody_eval_addr (st : DenoteState) {iv dst : String} {offE : Expr} {i d o : Nat}
    (hiv : lookupValue st.bindings iv = i) (hd : lookupValue st.bindings dst = d)
    (hoff : evalExpr oracle fields st offE = some o) (hbound : d + o + i < 2 ^ 200) :
    evalExpr oracle fields st
      (.add (.localVar dst) (.mul (.div (.add offE (.localVar iv)) (.literal 32)) (.literal 32))) =
      some (d + (o + i) / 32 * 32) := by
  have hD : evalExpr oracle fields st (.localVar dst) = some d := by rw [eval_localVar, hd]
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hiv]
  have hOI := eval_add hoff hI
  rw [u_add (by omega)] at hOI
  exact eval_wordBase hD hOI (by omega)

/-- Statement 3 of `cpBody`: computes the updated destination word value. -/
private theorem cpBody_eval_word (st : DenoteState) {iv B D : String} {offE : Expr}
    {i d o b : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i)
    (hB : lookupValue st.bindings B = b)
    (hD : lookupValue st.bindings D = d + (o + i) / 32 * 32)
    (hoff : evalExpr oracle fields st offE = some o)
    (hblt : b < 256) (hbound : d + o + i < 2 ^ 200)
    (hz : (st.world.byteMemory.readByte (d + o + i)).val = 0) :
    evalExpr oracle fields st
      (.add (.mload (.localVar D)) (.shl (.mul (.literal 8) (.sub (.literal 31)
        (.sub (.add offE (.localVar iv)) (.mul (.div (.add offE (.localVar iv)) (.literal 32))
        (.literal 32))))) (.localVar B))) =
      some ((wordValue (st.world.byteMemory.readWord (d + (o + i) / 32 * 32))).val +
        b * 256 ^ (31 - (o + i) % 32)) := by
  set a := d + (o + i) / 32 * 32
  set j := (o + i) % 32
  have hA : evalExpr oracle fields st (.localVar D) = some a := by rw [eval_localVar, hD]
  have hBv : evalExpr oracle fields st (.localVar B) = some b := by rw [eval_localVar, hB]
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hiv]
  have hOI := eval_add hoff hI
  rw [u_add (by omega)] at hOI
  have hX := eval_shl (eval_shift8 hOI (by omega)) hBv
  rw [shl_byte hblt (by omega)] at hX
  have hV := eval_mload (d := st) hA
  have hzd : dig (wordValue (st.world.byteMemory.readWord a)).val (31 - j) = 0 := by
    rw [wordValue_dig _ ⟨j, Nat.mod_lt _ (by decide)⟩]
    show (st.world.byteMemory.readByte (a + j)).val = 0
    rw [show a + j = d + o + i by omega]; exact hz
  have hlt := add_digit_lt (wordValue_lt (st.world.byteMemory.readWord a)) (by omega) hzd hblt
  rw [eval_add hV hX, hcoh, u_add (by simpa using hlt)]

/-- One iteration of `cpBody` performs `setByteW` at `d + o + i`. -/
theorem cpBody_exec (st : DenoteState) {iv B D src dst : String} {offE : Expr}
    {i s d o : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i) (hs : lookupValue st.bindings src = s)
    (hd : lookupValue st.bindings dst = d)
    (hoff : ∀ st' : DenoteState, (∀ y, y ≠ B → y ≠ D →
      lookupValue st'.bindings y = lookupValue st.bindings y) →
      evalExpr oracle fields st' offE = some o)
    (hBD : D ≠ B) (hivB : iv ≠ B) (hivD : iv ≠ D) (hdstB : dst ≠ B)
    (hbound : s + d + o + i < 2 ^ 200)
    (hz : (st.world.byteMemory.readByte (d + o + i)).val = 0) :
    execStmtList oracle fields st (cpBody iv B D src dst offE) =
      .continue { st with
        bindings := bindValue (bindValue st.bindings B (st.world.byteMemory.readByte (s + i)).val)
          D (d + (o + i) / 32 * 32)
        world := st.world.installPhysicalMemory (setByteW st.world.byteMemory
          (d + (o + i) / 32 * 32) ((o + i) % 32) (st.world.byteMemory.readByte (s + i)).val) } := by
  have hb1 := cpBody_eval_byte (oracle := oracle) (fields := fields) st hcoh hiv hs (by omega)
  set b := (st.world.byteMemory.readByte (s + i)).val
  set st1 : DenoteState := { st with bindings := bindValue st.bindings B b } with hst1
  have h1 : ∀ y, y ≠ B → lookupValue st1.bindings y = lookupValue st.bindings y :=
    fun y hy => lookupValue_bindValue_other _ _ hy
  have hDA := cpBody_eval_addr (oracle := oracle) (fields := fields) st1
    (by rw [h1 _ hivB, hiv]) (by rw [h1 _ hdstB, hd]) (hoff st1 (fun y hy _ => h1 y hy)) (by omega)
  set a := d + (o + i) / 32 * 32
  set st2 : DenoteState := { st1 with bindings := bindValue st1.bindings D a } with hst2
  have h2 : ∀ y, y ≠ D → lookupValue st2.bindings y = lookupValue st1.bindings y :=
    fun y hy => lookupValue_bindValue_other _ _ hy
  have hA2 : evalExpr oracle fields st2 (.localVar D) = some a := by
    rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_same _ _ _)
  have hval := cpBody_eval_word (oracle := oracle) (fields := fields) st2 hcoh
    (by rw [h2 _ hivD, h1 _ hivB, hiv])
    (by rw [h2 _ (Ne.symm hBD)]; exact lookupValue_bindValue_same _ _ _)
    (lookupValue_bindValue_same _ _ _)
    (hoff st2 (fun y hy hy' => by rw [h2 _ hy', h1 _ hy]))
    (st.world.byteMemory.readByte (s + i)).isLt (by omega) hz
  simp only [cpBody, execStmtList_cons, exec_letVar hb1]
  rw [← hst1, exec_letVar hDA]
  dsimp only
  rw [← hst2, exec_mstore hA2 hval]
  simp only [execStmtList_nil]
  rfl

/-- Induction on the remaining `n` iterations of `cpBody`. -/
theorem cpLoop_exec {iv B D src dst : String} {offE : Expr} {s d o N : Nat}
    (W : Verity.ContractState) (base : Env)
    (hs : lookupValue base src = s) (hd : lookupValue base dst = d)
    (hoff : ∀ st' : DenoteState, (∀ y, y ≠ iv → y ≠ B → y ≠ D →
      lookupValue st'.bindings y = lookupValue base y) → evalExpr oracle fields st' offE = some o)
    (hBD : D ≠ B) (hivB : iv ≠ B) (hivD : iv ≠ D) (hdstB : dst ≠ B)
    (hsrc : src ≠ iv ∧ src ≠ B ∧ src ≠ D) (hdst : dst ≠ iv ∧ dst ≠ D)
    (hbound : s + d + o + N < 2 ^ 200)
    (hz : ∀ t, t < N → (W.byteMemory.readByte (d + o + t)).val = 0)
    (hdisj : ∀ t u, t < N → u < N → s + t ≠ d + o + u) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.world = W.installPhysicalMemory (cpMem W.byteMemory s d o k) →
      (∀ y, y ≠ iv → y ≠ B → y ≠ D → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv (fun ls => execStmtList oracle fields ls (cpBody iv B D src dst offE))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory (cpMem W.byteMemory s d o (k + n)) } ∧
        ∀ y, y ≠ iv → y ≠ B → y ≠ D → lookupValue bs y = lookupValue base y
  | 0, k, st, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]; show k % Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hzk : ((cpMem W.byteMemory s d o k).readByte (d + o + k)).val = 0 := by
        rw [cpMem_readByte W.byteMemory s d o N hz hdisj k (by omega), if_neg (by omega)]
        exact hz k (by omega)
      have hstep := cpBody_exec (oracle := oracle) (fields := fields) ls
        (by rw [show ls.world = st.world from rfl, hw]; exact coherent_install _ _)
        hkiv (by rw [hlsb _ hsrc.1, hb _ hsrc.1 hsrc.2.1 hsrc.2.2, hs])
        (by rw [hlsb _ hdst.1, hb _ hdst.1 hdstB hdst.2, hd])
        (fun st' h' => hoff st' (fun y h1 h2 h3 => by rw [h' y h2 h3, hlsb _ h1, hb _ h1 h2 h3]))
        hBD hivB hivD hdstB (by omega) (by rw [show ls.world = st.world from rfl, hw]; exact hzk)
      let stNext : DenoteState := { ls with
        bindings := bindValue (bindValue ls.bindings B (ls.world.byteMemory.readByte (s + k)).val)
          D (d + (o + k) / 32 * 32)
        world := ls.world.installPhysicalMemory (setByteW ls.world.byteMemory
          (d + (o + k) / 32 * 32) ((o + k) % 32) (ls.world.byteMemory.readByte (s + k)).val) }
      obtain ⟨bs, hrest, hbs⟩ := cpLoop_exec W base hs hd hoff hBD hivB hivD hdstB hsrc hdst
        hbound hz hdisj n (k + 1) stNext (by omega)
        (by dsimp only [stNext]; rw [show ls.world = st.world from rfl, hw]; rfl)
        (fun y h1 h2 h3 => by
          rw [lookupValue_bindValue_other _ _ h3, lookupValue_bindValue_other _ _ h2, hlsb _ h1, hb _ h1 h2 h3])
      exact ⟨bs, by rw [execForEachLoop]; dsimp only; rw [hstep]; dsimp only; rw [hrest, show k + 1 + n = k + (n + 1) by omega], hbs⟩

/-- **Byte-copy loop rule**: `forEach iv cnt (cpBody iv B D src dst offE)` copies `N` bytes
    from `src` to `dst + off` (zero-filled, disjoint), framing all other bytes and bindings. -/
theorem forEach_copy (st : DenoteState) {iv B D src dst : String} {cnt offE : Expr}
    {s d o N : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hN : evalExpr oracle fields st cnt = some N)
    (hs : lookupValue st.bindings src = s) (hd : lookupValue st.bindings dst = d)
    (hoff : ∀ st' : DenoteState, (∀ y, y ≠ iv → y ≠ B → y ≠ D →
      lookupValue st'.bindings y = lookupValue st.bindings y) →
      evalExpr oracle fields st' offE = some o)
    (hBD : D ≠ B) (hivB : iv ≠ B) (hivD : iv ≠ D) (hdstB : dst ≠ B)
    (hsrc : src ≠ iv ∧ src ≠ B ∧ src ≠ D) (hdst : dst ≠ iv ∧ dst ≠ D)
    (hbound : s + d + o + N < 2 ^ 200)
    (hz : ∀ t, t < N → (st.world.byteMemory.readByte (d + o + t)).val = 0)
    (hdisj : ∀ t u, t < N → u < N → s + t ≠ d + o + u) :
    ∃ bs, execStmt oracle fields st (.forEach iv cnt (cpBody iv B D src dst offE)) =
        .continue { st with
          bindings := bs
          world := st.world.installPhysicalMemory (cpMem st.world.byteMemory s d o N) } ∧
      (∀ y, y ≠ iv → y ≠ B → y ≠ D → lookupValue bs y = lookupValue st.bindings y) ∧
      ∀ x, ((cpMem st.world.byteMemory s d o N).readByte x).val =
        if d + o ≤ x ∧ x < d + o + N then (st.world.byteMemory.readByte (s + (x - (d + o)))).val
        else (st.world.byteMemory.readByte x).val := by
  obtain ⟨bs, hl, hbs⟩ := cpLoop_exec (oracle := oracle) (fields := fields) st.world st.bindings
    hs hd hoff hBD hivB hivD hdstB hsrc hdst hbound hz hdisj N 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega)
    (by show st.world = _; simp only [cpMem]; exact (install_self _ hcoh).symm)
    (fun y h1 _ _ => lookupValue_bindValue_other _ _ h1)
  refine ⟨bs, ?_, hbs, cpMem_readByte _ s d o N hz hdisj N (Nat.le_refl _)⟩
  unfold execStmt; rw [hN]; simpa using hl

/-- **Zero-fill + byte-copy composition**: zero-filling `nw` words at `dst`, then byte-copying
    `bs` from `src` to `dst + o` (within `[dst, dst + 32 * nw)` and disjoint from `src`)
    establishes `BytesObs` of `bs` at `dst + o`, zeroes on the rest of `[dst, dst + 32 * nw)`,
    and preserves all bytes outside `[dst, dst + 32 * nw)` as well as `PhysicalMemory.Coherent`. -/
theorem zeroFill_then_byteCopy (st : DenoteState)
    {ivZ ivC B D src dst : String} {cntZ cntC offE : Expr}
    {s d o nw : Nat} {bs : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcntZ : evalExpr oracle fields st cntZ = some nw)
    (hcntC : ∀ st' : DenoteState, (∀ y, y ≠ ivZ → lookupValue st'.bindings y = lookupValue st.bindings y) →
      evalExpr oracle fields st' cntC = some bs.length)
    (hs : lookupValue st.bindings src = s) (hd : lookupValue st.bindings dst = d)
    (hoff : ∀ st' : DenoteState, (∀ y, y ≠ ivZ → y ≠ ivC → y ≠ B → y ≠ D →
      lookupValue st'.bindings y = lookupValue st.bindings y) →
      evalExpr oracle fields st' offE = some o)
    (hdstZ : dst ≠ ivZ) (hsrcZ : src ≠ ivZ)
    (hBD : D ≠ B) (hivB : ivC ≠ B) (hivD : ivC ≠ D) (hdstB : dst ≠ B)
    (hsrc : src ≠ ivC ∧ src ≠ B ∧ src ≠ D) (hdst : dst ≠ ivC ∧ dst ≠ D)
    (hfit : o + bs.length ≤ 32 * nw) (hbound : s + d + 32 * nw < 2 ^ 200)
    (hdisj : s + bs.length ≤ d ∨ d + 32 * nw ≤ s)
    (hobs : BytesObs st.world.byteMemory s bs) :
    ∃ st', execStmtList oracle fields st
        [.forEach ivZ cntZ (zeroFillBody ivZ dst),
         .forEach ivC cntC (cpBody ivC B D src dst offE)] = .continue st' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent st'.world ∧
      BytesObs st'.world.byteMemory (d + o) bs ∧
      (∀ x, (x < d ∨ d + 32 * nw ≤ x) →
        (st'.world.byteMemory.readByte x).val = (st.world.byteMemory.readByte x).val) := by
  obtain ⟨bs1, hzExec, hbs1, hzMem⟩ := forEach_zeroFill (oracle := oracle) (fields := fields)
    st hcoh hcntZ hd (by omega) hdstZ
  set st1 : DenoteState := { st with
    bindings := bs1
    world := st.world.installPhysicalMemory (zeroFillMem st.world.byteMemory d nw) }
  have hobs1 : BytesObs st1.world.byteMemory s bs :=
    bytesObs_zeroFillMem_frame (by omega) hobs
  obtain ⟨bs2, hcExec, _, hcMem⟩ := forEach_copy (oracle := oracle) (fields := fields) st1
    (coherent_install _ _) (hcntC st1 hbs1) (by rw [hbs1 _ hsrcZ, hs]) (by rw [hbs1 _ hdstZ, hd])
    (fun st' h' => hoff st' (fun y h1 h2 h3 h4 => by rw [h' y h2 h3 h4, hbs1 y h1]))
    hBD hivB hivD hdstB hsrc hdst (by omega)
    (fun t ht => by rw [show st1.world.byteMemory = zeroFillMem st.world.byteMemory d nw from rfl,
      hzMem, if_pos (by omega)])
    (fun t u ht hu => by omega)
  set st2 : DenoteState := { st1 with
    bindings := bs2
    world := st1.world.installPhysicalMemory (cpMem st1.world.byteMemory s d o bs.length) }
  refine ⟨st2, ?_, coherent_install _ _, bytesObs_cpMem (s := s) (d := d) (o := o)
    (fun t ht => by show ((zeroFillMem st.world.byteMemory d nw).readByte (d + o + t)).val = 0; rw [hzMem, if_pos (by omega)])
    (fun t u ht hu => by omega) hobs1, ?_⟩
  · simp only [execStmtList_cons, hzExec, hcExec, execStmtList_nil]
  · intro x hx
    change ((cpMem st1.world.byteMemory s d o bs.length).readByte x).val = _
    rw [hcMem x, if_neg (by omega)]
    change ((zeroFillMem st.world.byteMemory d nw).readByte x).val = _
    rw [hzMem x, if_neg (by omega)]

end Exec

end VeritySolidCore.Direct.Bytes
