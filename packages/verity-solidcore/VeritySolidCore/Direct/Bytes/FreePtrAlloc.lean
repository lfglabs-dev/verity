import VeritySolidCore.Direct.Bytes.ByteObs

/-!
# Free-memory-pointer (`0x40`) allocation invariant and statement rules (`FreePtrAlloc`)

Reusable rules for the importer's Yul free-memory-pointer (`0x40` = 64) allocation pattern:
- `MemAllocInv m fp`: tracks `128 ≤ fp`, `fp < 2^64`, and `(wordValue (m.readWord 64)).val = fp`.
- Frame lemmas preserving `MemAllocInv` across writes/copies outside `[64, 96)` and preserving
  `BytesObs` at offsets `≥ 96` across free-pointer updates.
- `exec_initFreePtr`: `mstore(64, 128)` establishes `MemAllocInv _ 128`.
- `exec_allocBlock`: one-step statement-list rule for the 5-statement allocation block
  (`mload 64; add; two 0x41 guards; mstore 64`), updating `MemAllocInv` from `fp` to `fp + sz`
  and discharging region disjointness (`p₁ + n₁ ≤ fp ≤ p₂`) and `< 2^64` bounds.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open VeritySolidCore.Direct
open Verity.Core

/-! ## Allocation invariant and frame lemmas -/

/-- Free-memory-pointer invariant at slot `0x40` (64):
    - `128 ≤ fp` (above scratch `[0, 64)`, free pointer `[64, 96)`, and zero slot `[96, 128)`),
    - `fp < 2 ^ 64` (below the `0x41` panic limit `2^64 - 1`),
    - the 32-byte word at byte offset `64` in `m` equals `fp`. -/
structure MemAllocInv (m : Memory) (fp : Nat) : Prop where
  ge_init : 128 ≤ fp
  lt_limit : fp < 2 ^ 64
  fp_word : (wordValue (m.readWord 64)).val = fp

/-- Updating byte offset `64` to `fp'` (`128 ≤ fp' < 2^64`) establishes `MemAllocInv _ fp'`. -/
theorem memAllocInv_updateFp (m : Memory) {fp' : Nat} (hlo : 128 ≤ fp') (hhi : fp' < 2 ^ 64) :
    MemAllocInv (m.writeWord 64 (valueWord (Uint256.ofNat fp'))) fp' := by
  refine ⟨hlo, hhi, ?_⟩
  have hrw : (m.writeWord 64 (valueWord (Uint256.ofNat fp'))).readWord 64 =
      valueWord (Uint256.ofNat fp') := by
    funext i
    exact Memory.readByte_writeWord_at m 64 (valueWord (Uint256.ofNat fp')) i
  rw [hrw, wordValue_valueWord, Uint256.val_ofNat, modulus_eq, Nat.mod_eq_of_lt (by omega)]

/-- `mstore(64, 128)` establishes `MemAllocInv _ 128`. -/
theorem memAllocInv_init (m : Memory) :
    MemAllocInv (m.writeWord 64 (valueWord (Uint256.ofNat 128))) 128 :=
  memAllocInv_updateFp m (by omega) (by decide)

/-- Transfer `MemAllocInv` across two memories that agree on `[64, 96)`. -/
theorem memAllocInv_congr {m₁ m₂ : Memory} {fp : Nat}
    (heq : ∀ x, 64 ≤ x → x < 96 → m₂.readByte x = m₁.readByte x)
    (h : MemAllocInv m₁ fp) : MemAllocInv m₂ fp := by
  refine ⟨h.ge_init, h.lt_limit, ?_⟩
  have hrw : m₂.readWord 64 = m₁.readWord 64 := by
    funext i
    exact heq (64 + i.val) (by omega) (by omega)
  rw [hrw]
  exact h.fp_word

/-- Word writes disjoint from `[64, 96)` preserve `MemAllocInv`. -/
theorem memAllocInv_writeWord_outside {m : Memory} {fp q : Nat}
    (w : DenoteMemory.Word) (hq : q + 32 ≤ 64 ∨ 96 ≤ q)
    (h : MemAllocInv m fp) : MemAllocInv (m.writeWord q w) fp :=
  memAllocInv_congr (fun x hx1 hx2 => Memory.readByte_writeWord_outside m q w x (by omega)) h

/-- `Memory.copyFrom` disjoint from `[64, 96)` preserves `MemAllocInv`. -/
theorem memAllocInv_copyFrom_outside {m : Memory} {fp dst so n : Nat}
    (src : Nat → DenoteMemory.Byte) (hd : dst + n ≤ 64 ∨ 96 ≤ dst)
    (h : MemAllocInv m fp) : MemAllocInv (m.copyFrom src dst so n) fp :=
  memAllocInv_congr (fun x hx1 hx2 => readByte_copyFrom_out m src (by omega)) h

/-- Updating the free pointer at `64` preserves any `BytesObs` at offset `p ≥ 96`. -/
theorem bytesObs_updateFp {m : Memory} {p fp' : Nat} {bs : List Nat}
    (hp : 96 ≤ p) (ho : BytesObs m p bs) :
    BytesObs (m.writeWord 64 (valueWord (Uint256.ofNat fp'))) p bs :=
  bytesObs_writeWord_outside 64 _ (Or.inl (by omega)) ho

/-- Word writes at `q ≥ fp` preserve any `BytesObs` ending at or below `fp`. -/
theorem bytesObs_writeWord_above {m : Memory} {p fp q : Nat} {bs : List Nat}
    (w : DenoteMemory.Word) (hbelow : p + bs.length ≤ fp) (habove : fp ≤ q)
    (ho : BytesObs m p bs) : BytesObs (m.writeWord q w) p bs :=
  bytesObs_writeWord_outside q w (Or.inr (by omega)) ho

/-- Reading `mload(64)` under `Coherent` and `MemAllocInv m fp` returns `fp`. -/
theorem eval_mload_64 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) :
    evalExpr oracle fields st (.mload (.literal 64)) = some fp := by
  rw [eval_mload (lit_small (by decide)), hcoh 64, hinv.fp_word]

/-! ## Word-ceiling size evaluation helpers -/

/-- `32 * ((n + 31) / 32)` for `Expr.mul (#32) (Expr.div (Expr.add e (#31)) (#32))`. -/
theorem eval_wordCeil32_left {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {e : Expr} {n : Nat} (he : evalExpr oracle fields st e = some n) (hn : n < 2 ^ 64) :
    evalExpr oracle fields st (.mul (.literal 32) (.div (.add e (.literal 31)) (.literal 32))) =
      some (32 * ((n + 31) / 32)) := by
  have h31 : evalExpr oracle fields st (.literal 31) = some 31 := lit_small (by decide)
  have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
  have hadd := eval_add he h31
  rw [u_add (by omega)] at hadd
  have hdiv := eval_div hadd h32
  rw [u_div (by omega) (by decide) (by decide)] at hdiv
  rw [eval_mul h32 hdiv, u_mul (by omega) (by decide) (by omega)]

/-- `((n + 31) / 32) * 32` for `Expr.mul (Expr.div (Expr.add e (#31)) (#32)) (#32)`. -/
theorem eval_wordCeil32_right {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {e : Expr} {n : Nat} (he : evalExpr oracle fields st e = some n) (hn : n < 2 ^ 64) :
    evalExpr oracle fields st (.mul (.div (.add e (.literal 31)) (.literal 32)) (.literal 32)) =
      some ((n + 31) / 32 * 32) := by
  have h31 : evalExpr oracle fields st (.literal 31) = some 31 := lit_small (by decide)
  have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
  have hadd := eval_add he h31
  rw [u_add (by omega)] at hadd
  have hdiv := eval_div hadd h32
  rw [u_div (by omega) (by decide) (by decide)] at hdiv
  rw [eval_mul hdiv h32, u_mul (by omega) (by omega) (by decide)]

/-! ## Statement-level free-pointer rules -/

/-- Executing `mstore(64, 128)` initializes the free memory pointer to `128`. -/
theorem exec_initFreePtr (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    let m' := st.world.byteMemory.writeWord 64 (valueWord (Uint256.ofNat 128))
    let st' := { st with world := st.world.installPhysicalMemory m' }
    execStmt oracle fields st (.mstore (.literal 64) (.literal 128)) = .continue st' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent st'.world ∧
      MemAllocInv st'.world.byteMemory 128 := by
  refine ⟨?_, coherent_install _ _, memAllocInv_init _⟩
  rw [exec_mstore (lit_small (by decide)) (lit_small (by decide))]
  rfl

/-- The importer's canonical 5-statement free-memory-pointer allocation block:
    `p := mload 64; q := p + sizeExpr; guard (q ≤ 2^64 - 1); guard (q ≥ p); mstore(64, q)`. -/
def allocBlock (p q : String) (sizeExpr : Expr) : List Compiler.CompilationModel.Stmt :=
  [ .letVar p (.mload (.literal 64)),
    .letVar q (.add (.localVar p) sizeExpr),
    .ite (.le (.localVar q) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
    .ite (.ge (.localVar q) (.localVar p)) [] [.panicCode (.literal 65)],
    .mstore (.literal 64) (.localVar q) ]

/-- Helper: `evalExpr` for `Expr.le` on two expressions. -/
private theorem eval_le' {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields st a = some va) (hb : evalExpr oracle fields st b = some vb) :
    evalExpr oracle fields st (.le a b) = some (Denote.boolWord (decide (va ≤ vb))) := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Helper: `evalExpr` for `Expr.ge` on two expressions. -/
private theorem eval_ge' {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {a b : Expr} {va vb : Nat}
    (ha : evalExpr oracle fields st a = some va) (hb : evalExpr oracle fields st b = some vb) :
    evalExpr oracle fields st (.ge a b) = some (Denote.boolWord (decide (vb ≤ va))) := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Helper: after `p := fp; q := fp + sz`, both `0x41` guards pass when `fp + sz < 2^64`. -/
private theorem exec_allocGuards {oracle : DenoteOracle} {fields : List Field} {st2 : DenoteState}
    {p q : String} {fp sz : Nat}
    (hq2 : evalExpr oracle fields st2 (.localVar q) = some (fp + sz))
    (hp2 : evalExpr oracle fields st2 (.localVar p) = some fp)
    (hlt : fp + sz < 2 ^ 64) :
    execStmt oracle fields st2
      (.ite (.le (.localVar q) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)]) =
      .continue st2 ∧
    execStmt oracle fields st2
      (.ite (.ge (.localVar q) (.localVar p)) [] [.panicCode (.literal 65)]) =
      .continue st2 := by
  have hle : evalExpr oracle fields st2
      (.le (.localVar q) (.literal 18446744073709551615)) = some 1 := by
    rw [eval_le' hq2 (lit_small (by decide))]
    simp [Denote.boolWord, show fp + sz ≤ 18446744073709551615 by omega]
  have hge : evalExpr oracle fields st2 (.ge (.localVar q) (.localVar p)) = some 1 := by
    rw [eval_ge' hq2 hp2]
    simp [Denote.boolWord]
  exact ⟨by unfold execStmt; rw [hle]; rfl, by unfold execStmt; rw [hge]; rfl⟩

/-- Helper: the statement-list execution of `allocBlock`. -/
private theorem exec_allocBlock_run {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {p q : String} {sizeExpr : Expr} {fp sz : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp)
    (hne : p ≠ q)
    (hsz : evalExpr oracle fields { st with bindings := bindValue st.bindings p fp }
      sizeExpr = some sz)
    (hlt : fp + sz < 2 ^ 64) :
    execStmtList oracle fields st (allocBlock p q sizeExpr) = .continue
      { st with
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord 64 (valueWord (Uint256.ofNat (fp + sz))))
        bindings := bindValue (bindValue st.bindings p fp) q (fp + sz) } := by
  have h1 : evalExpr oracle fields st (.mload (.literal 64)) = some fp := eval_mload_64 hcoh hinv
  let st1 : DenoteState := { st with bindings := bindValue st.bindings p fp }
  have hp1 : evalExpr oracle fields st1 (.localVar p) = some fp := by
    simp [evalExpr, st1, lookupValue, bindValue]
  have hadd : evalExpr oracle fields st1 (.add (.localVar p) sizeExpr) = some (fp + sz) := by
    rw [eval_add hp1 hsz, u_add (by omega)]
  let st2 : DenoteState := { st1 with bindings := bindValue st1.bindings q (fp + sz) }
  have hq2 : evalExpr oracle fields st2 (.localVar q) = some (fp + sz) := by
    simp [evalExpr, st2, lookupValue, bindValue]
  have hp2 : evalExpr oracle fields st2 (.localVar p) = some fp := by
    simp [evalExpr, st2, st1, lookupValue, bindValue, hne, Ne.symm hne]
  obtain ⟨hite1, hite2⟩ := exec_allocGuards hq2 hp2 hlt
  let m' := st.world.byteMemory.writeWord 64 (valueWord (Uint256.ofNat (fp + sz)))
  have hmst : execStmt oracle fields st2 (.mstore (.literal 64) (.localVar q)) =
      .continue { st2 with world := st2.world.installPhysicalMemory m' } := by
    rw [exec_mstore (lit_small (by decide)) hq2]; rfl
  simp only [allocBlock, execStmtList, exec_letVar h1,
    show { st with bindings := bindValue st.bindings p fp } = st1 from rfl,
    exec_letVar hadd,
    show { st1 with bindings := bindValue st1.bindings q (fp + sz) } = st2 from rfl,
    hite1, hite2, hmst]; rfl

/-- One-step execution of `allocBlock p q sizeExpr`:
    advances the free pointer from `fp` to `fp + sz` when `fp + sz < 2^64`, binds `p := fp`
    and `q := fp + sz`, preserves coherence and `MemAllocInv`, and leaves all bytes outside
    `[64, 96)` untouched. -/
theorem exec_allocBlock {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {p q : String} {sizeExpr : Expr} {fp sz : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp)
    (hne : p ≠ q)
    (hsz : evalExpr oracle fields { st with bindings := bindValue st.bindings p fp }
      sizeExpr = some sz)
    (hlt : fp + sz < 2 ^ 64) :
    let m' := st.world.byteMemory.writeWord 64 (valueWord (Uint256.ofNat (fp + sz)))
    let st' : DenoteState :=
      { st with
        world := st.world.installPhysicalMemory m'
        bindings := bindValue (bindValue st.bindings p fp) q (fp + sz) }
    execStmtList oracle fields st (allocBlock p q sizeExpr) = .continue st' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent st'.world ∧
      MemAllocInv st'.world.byteMemory (fp + sz) ∧
      (∀ x, (x < 64 ∨ 96 ≤ x) → st'.world.byteMemory.readByte x = st.world.byteMemory.readByte x) := by
  have hge128 := hinv.ge_init
  refine ⟨exec_allocBlock_run hcoh hinv hne hsz hlt, coherent_install _ _,
    memAllocInv_updateFp _ (by omega) hlt, ?_⟩
  intro x hx
  exact Memory.readByte_writeWord_outside _ 64 _ x (by omega)

/-- Convenience corollary: `BytesObs` at offset `r ≥ 96` is preserved by `allocBlock`. -/
theorem bytesObs_of_allocBlock_frame {m m' : Memory} {r : Nat} {bs : List Nat}
    (hr : 96 ≤ r)
    (hframe : ∀ x, (x < 64 ∨ 96 ≤ x) → m'.readByte x = m.readByte x)
    (ho : BytesObs m r bs) : BytesObs m' r bs :=
  bytesObs_congr (fun k _ => by rw [hframe (r + k) (Or.inr (by omega))]) ho

end VeritySolidCore.Direct.Bytes
