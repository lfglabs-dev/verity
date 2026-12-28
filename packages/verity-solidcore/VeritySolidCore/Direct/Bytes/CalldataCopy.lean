import VeritySolidCore.Direct.Bytes.ByteObs

/-!
# Calldata correspondence and `msg.data` memory-copy loop (`CalldataCopy`)

Proves the statement-level execution rule for the importer's `msg.data` copy `forEach` loop:
- `modelCdByte` and `CalldataAgrees` relating Verity's word-based calldata view
  (`world.selector`, `world.calldata`, `world.calldataSize`) to SolidCore's `ctx.calldata`.
- Digit lemmas for word 0 (`calldataload(0) | shr(32, calldataload(4))`) and word `k ≥ 1`
  (`calldataload(32*k)`, the `r = 28` unaligned offset branch).
- `forEach_calldataCopy`: establishes `BytesObs st'.world.byteMemory P ctx.calldata`,
  frame outside `[P, P + 32 * ((ctx.calldata.length + 31) / 32))`, and
  `PhysicalMemory.Coherent st'.world`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Direct
open Verity.Core
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_other
  lookupValue_bindValue_same)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil)

/-! ## Calldata correspondence -/

/-- Byte `i` of the calldata denoted by the model's `(selector, calldata)` word view. -/
def modelCdByte (sel : Nat) (ws : List Nat) (i : Nat) : Nat :=
  if i < 4 then sel / 256 ^ (3 - i) % 256
  else (ws.getD ((i - 4) / 32) 0 % 2 ^ 256) / 256 ^ (31 - (i - 4) % 32) % 256

/-- Calldata correspondence between a Verity `ContractState` and SolidCore `Context`. -/
structure CalldataAgrees (world : Verity.ContractState) (ctx : Context) : Prop where
  size : ctx.calldata.length = world.calldataSize.val
  bytes : ∀ i (h : i < ctx.calldata.length),
    ctx.calldata[i] = modelCdByte world.selector world.calldata i
  zeroPast : ∀ i, world.calldataSize.val ≤ i → i < 4 + 32 * world.calldata.length →
    modelCdByte world.selector world.calldata i = 0
  small : world.calldataSize.val < 2 ^ 32

/-! ## Digit lemmas for word 0 and word `k ≥ 1` (`r = 28` branch) -/

/-- Bitwise OR of `a * 2^k` and `b < 2^k` equals addition. -/
theorem or_mul_two_pow {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k ||| b) = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm a, Nat.testBit_two_pow_mul_add a hb]
  by_cases hi : k ≤ i
  · have : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, this]
  · simp [hi]

/-- `2 ^ 32 * 2 ^ 224 = 2 ^ 256` without unfolding `2 ^ 256`. -/
private theorem pow32_mul_pow224 : (2 : Nat) ^ 32 * 2 ^ 224 = 2 ^ 256 :=
  (Nat.pow_add 2 32 224).symm.trans (congrArg (2 ^ ·) (by decide))

/-- Combined word `(hi % 2^32) * 2^224 + lo / 2^32` (`lo < 2^256`) has base-256 digit
    `31 - j` equal to byte `j` of `hi` (for `j < 4`) or byte `j - 4` of `lo` (for `4 ≤ j < 32`). -/
theorem combined_word_dig {hi lo j : Nat} (hlo : lo < 2 ^ 256) (hj : j < 32) :
    dig ((hi % 2 ^ 32) * 2 ^ 224 + lo / 2 ^ 32) (31 - j) =
      if j < 4 then hi / 256 ^ (3 - j) % 256
      else lo / 256 ^ (35 - j) % 256 := by
  have h224 : (2 : Nat) ^ 224 = 256 ^ 28 :=
    (congrArg (2 ^ ·) (by decide : 224 = 8 * 28)).trans (Nat.pow_mul 2 8 28)
  have h32 : (2 : Nat) ^ 32 = 256 ^ 4 := by norm_num
  have hlo' : lo / 256 ^ 4 < 256 ^ 28 := by
    rw [← h32, ← h224]; exact Nat.div_lt_of_lt_mul (by rw [pow32_mul_pow224]; exact hlo)
  rw [h224, h32]
  by_cases hj4 : j < 4
  · rw [if_pos hj4, show 31 - j = 28 + (3 - j) by omega]
    unfold dig
    rw [div_split hlo']
    rw [show (4 : Nat) = (3 - j) + (j + 1) by omega, Nat.pow_add,
      Nat.mod_mul_right_div_self, Nat.pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right 256 _)]
  · rw [if_neg hj4, dig_low hlo' (by omega)]
    unfold dig
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2; congr 1; omega

/-- Word `i` written by the model's `msg.data` copy loop. -/
def cdWord (sel : Nat) (ws : List Nat) (i : Nat) : Nat :=
  if i = 0 then
    (Uint256.or (Uint256.ofNat (calldataloadWord sel ws 0))
      (Uint256.ofNat (Uint256.shr (Uint256.ofNat 32)
        (Uint256.ofNat (calldataloadWord sel ws 4))).val)).val
  else
    calldataloadWord sel ws (i * 32)

/-- Helper: `2 ^ 256 > 0`. -/
private theorem pow256_two_pos : 0 < (2 : Nat) ^ 256 := Nat.pow_pos (by decide)

/-- Helper: `(a % 2^32) * 2^224 + (b % 2^256) / 2^32 < 2^256`. -/
private theorem combined_lt_pow256 (a b : Nat) :
    (a % 2 ^ 32) * 2 ^ 224 + (b % 2 ^ 256) / 2 ^ 32 < 2 ^ 256 := by
  have h4lt : b % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ pow256_two_pos
  have hlo : (b % 2 ^ 256) / 2 ^ 32 < 2 ^ 224 :=
    Nat.div_lt_of_lt_mul (by rw [pow32_mul_pow224]; exact h4lt)
  have hs : a % 2 ^ 32 + 1 ≤ 2 ^ 32 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  calc (a % 2 ^ 32) * 2 ^ 224 + (b % 2 ^ 256) / 2 ^ 32
      < (a % 2 ^ 32) * 2 ^ 224 + 2 ^ 224 := Nat.add_lt_add_left hlo _
    _ = (a % 2 ^ 32 + 1) * 2 ^ 224 := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ 32 * 2 ^ 224 := Nat.mul_le_mul_right _ hs
    _ = 2 ^ 256 := pow32_mul_pow224

private theorem combine_zero (sel w : Nat) :
    (Uint256.or (Uint256.ofNat ((sel % 2 ^ 32) * 2 ^ 224))
      (Uint256.ofNat (Uint256.shr (Uint256.ofNat 32)
        (Uint256.ofNat (w % 2 ^ 256))).val)).val =
      (sel % 2 ^ 32) * 2 ^ 224 + (w % 2 ^ 256) / 2 ^ 32 := by
  have h4lt : w % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ pow256_two_pos
  have hlo : (w % 2 ^ 256) / 2 ^ 32 < 2 ^ 224 :=
    Nat.div_lt_of_lt_mul (by rw [pow32_mul_pow224]; exact h4lt)
  have hsum := combined_lt_pow256 sel w
  have hlt0 : (sel % 2 ^ 32) * 2 ^ 224 < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum
  have h32lt : 32 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by decide))
  have hlol : (w % 2 ^ 256) / 2 ^ 32 < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h4lt
  unfold Uint256.or Uint256.shr
  rw [Uint256.val_ofNat, Uint256.val_ofNat, Uint256.val_ofNat, Uint256.val_ofNat,
    Uint256.val_ofNat, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt h4lt, Nat.mod_eq_of_lt h32lt,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlol, Nat.mod_eq_of_lt hlol]
  change ((sel % 2 ^ 32) * 2 ^ 224 ||| (w % 2 ^ 256) / 2 ^ 32) % 2 ^ 256 = _
  rw [or_mul_two_pow hlo, Nat.mod_eq_of_lt hsum]

/-- `cdWord sel ws 0` equals `(sel % 2^32) * 2^224 + (ws.getD 0 0 % 2^256) / 2^32`. -/
theorem cdWord_zero (sel : Nat) (ws : List Nat) :
    cdWord sel ws 0 = (sel % 2 ^ 32) * 2 ^ 224 + (ws.getD 0 0 % 2 ^ 256) / 2 ^ 32 := by
  unfold cdWord
  rw [if_pos rfl]
  have h0 : calldataloadWord sel ws 0 = (sel % 2 ^ 32) * 2 ^ 224 := by
    rw [calldataloadWord, if_pos rfl, selectorWord, Compiler.Constants.selectorModulus, Compiler.Constants.selectorShift]
  have h4 : calldataloadWord sel ws 4 = ws.getD 0 0 % 2 ^ 256 := by
    rw [calldataloadWord, if_neg (by decide : (4 : Nat) ≠ 0), if_neg (by decide : ¬ (4 : Nat) < 4)]
    dsimp only
    rw [if_pos (by decide : (4 - 4 : Nat) % 32 = 0)]
  rw [h0, h4]
  exact combine_zero sel (ws.getD 0 0)

/-- `cdWord sel ws (k + 1)` equals the `r = 28` combination of word `k` and word `k + 1`. -/
theorem cdWord_succ (sel : Nat) (ws : List Nat) (k : Nat) :
    cdWord sel ws (k + 1) =
      ((ws.getD k 0 % 2 ^ 256) % 2 ^ 32) * 2 ^ 224 + (ws.getD (k + 1) 0 % 2 ^ 256) / 2 ^ 32 := by
  have hne0 : (k + 1) * 32 ≠ 0 := by omega
  have hge4 : ¬ (k + 1) * 32 < 4 := by omega
  have hq : ((k + 1) * 32 - 4) / 32 = k := by omega
  have hr : ((k + 1) * 32 - 4) % 32 = 28 := by omega
  have hsum := combined_lt_pow256 (ws.getD k 0 % 2 ^ 256) (ws.getD (k + 1) 0)
  unfold cdWord calldataloadWord
  rw [if_neg (Nat.succ_ne_zero k), if_neg hne0, if_neg hge4]
  dsimp only
  rw [hq, hr, if_neg (by decide : ¬ (28 : Nat) = 0)]
  rw [show 32 - 28 = 4 by decide, show 8 * 4 = 32 by decide, show 8 * 28 = 224 by decide]
  exact Nat.mod_eq_of_lt hsum

/-- Every `cdWord` is strictly less than `2 ^ 256`. -/
theorem cdWord_lt (sel : Nat) (ws : List Nat) (i : Nat) : cdWord sel ws i < 2 ^ 256 := by
  cases i with
  | zero => rw [cdWord_zero]; exact combined_lt_pow256 _ _
  | succ k => rw [cdWord_succ]; exact combined_lt_pow256 _ _

/-- Every byte `j < 32` of `cdWord sel ws i` equals `modelCdByte sel ws (32 * i + j)`. -/
theorem cdWord_dig (sel : Nat) (ws : List Nat) (i j : Nat) (hj : j < 32) :
    dig (cdWord sel ws i) (31 - j) = modelCdByte sel ws (32 * i + j) := by
  cases i with
  | zero =>
      rw [cdWord_zero, combined_word_dig (Nat.mod_lt _ pow256_two_pos) hj]
      unfold modelCdByte
      rw [Nat.mul_zero, Nat.zero_add]
      by_cases hj4 : j < 4
      · rw [if_pos hj4, if_pos hj4]
      · rw [if_neg hj4, if_neg hj4, show (j - 4) / 32 = 0 by omega,
          show 31 - (j - 4) % 32 = 35 - j by omega]
  | succ k =>
      rw [cdWord_succ, combined_word_dig (Nat.mod_lt _ pow256_two_pos) hj]
      unfold modelCdByte
      rw [if_neg (by omega : ¬ 32 * (k + 1) + j < 4)]
      by_cases hj4 : j < 4
      · rw [if_pos hj4, show (32 * (k + 1) + j - 4) / 32 = k by omega,
          show 31 - (32 * (k + 1) + j - 4) % 32 = 3 - j by omega]
      · rw [if_neg hj4, show (32 * (k + 1) + j - 4) / 32 = k + 1 by omega,
          show 31 - (32 * (k + 1) + j - 4) % 32 = 35 - j by omega]

/-! ## Memory-level and statement-level `msg.data` copy loop -/

/-- Memory-level model of `n` iterations of the `msg.data` copy loop at offset `P`. -/
def cdCopyMem (m0 : Memory) (sel : Nat) (ws : List Nat) (P : Nat) : Nat → Memory
  | 0 => m0
  | i + 1 => (cdCopyMem m0 sel ws P i).writeWord (P + i * 32)
      (valueWord (Uint256.ofNat (cdWord sel ws i)))

/-- Byte-level characterization of `cdCopyMem`. -/
theorem cdCopyMem_readByte (m0 : Memory) (sel : Nat) (ws : List Nat) (P : Nat) :
    ∀ n x, ((cdCopyMem m0 sel ws P n).readByte x).val =
      if P ≤ x ∧ x < P + 32 * n then modelCdByte sel ws (x - P) else (m0.readByte x).val
  | 0, x => by simp [cdCopyMem]
  | i + 1, x => by
      simp only [cdCopyMem]
      by_cases hin : P + i * 32 ≤ x ∧ x < P + i * 32 + 32
      · obtain ⟨j, rfl⟩ : ∃ j, x = P + i * 32 + j := ⟨x - (P + i * 32), by omega⟩
        have hr := Memory.readByte_writeWord_at (cdCopyMem m0 sel ws P i) (P + i * 32)
          (valueWord (Uint256.ofNat (cdWord sel ws i))) ⟨j, by omega⟩
        simp only at hr
        rw [hr, if_pos (by omega)]
        show (Uint256.ofNat (cdWord sel ws i)).val / 256 ^ (31 - j) % 256 = _
        rw [Uint256.val_ofNat, modulus_eq, Nat.mod_eq_of_lt (cdWord_lt sel ws i)]
        have hd := cdWord_dig sel ws i j (by omega)
        unfold dig at hd
        rw [hd]; congr 1; omega
      · rw [Memory.readByte_writeWord_outside _ _ _ _ (by omega), cdCopyMem_readByte m0 sel ws P i x]
        by_cases hprev : P ≤ x ∧ x < P + 32 * i
        · rw [if_pos hprev, if_pos (by omega)]
        · rw [if_neg hprev, if_neg (by omega)]

/-- The importer's `msg.data` copy loop body. -/
def cdCopyBody (iv pv : String) : List Compiler.CompilationModel.Stmt :=
  [.ite (.eq (.localVar iv) (.literal 0))
    [.mstore (.localVar pv) (.bitOr (.calldataload (.literal 0))
      (.shr (.literal 32) (.calldataload (.literal 4))))]
    [.mstore (.add (.localVar pv) (.mul (.localVar iv) (.literal 32)))
      (.calldataload (.mul (.localVar iv) (.literal 32)))]]

section Exec

variable {oracle : DenoteOracle} {fields : List Field}

/-- Evaluation step for `Expr.calldatasize`. -/
theorem eval_calldatasize (d : DenoteState) :
    evalExpr oracle fields d .calldatasize = some d.world.calldataSize.val := rfl

/-- Evaluation step for `Expr.bitOr`. -/
theorem eval_bitOr {d : DenoteState} {a b : Compiler.CompilationModel.Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.bitOr a b) = some (Uint256.or va vb).val := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- Evaluation step for `Expr.eq`. -/
theorem eval_eq' {d : DenoteState} {a b : Compiler.CompilationModel.Expr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb) :
    evalExpr oracle fields d (.eq a b) = some (Denote.boolWord (decide (va = vb))) := by
  unfold evalExpr; rw [ha, hb]; rfl

/-- One iteration of `cdCopyBody` writes `cdWord st.selector st.world.calldata i` at `P + i * 32`. -/
theorem cdCopyBody_exec (st : DenoteState) {iv pv : String} {P i : Nat}
    (hiv : lookupValue st.bindings iv = i) (hpv : lookupValue st.bindings pv = P)
    (hbound : P + (i + 1) * 32 < 2 ^ 256) :
    execStmtList oracle fields st (cdCopyBody iv pv) =
      .continue { st with
        world := st.world.installPhysicalMemory (st.world.byteMemory.writeWord (P + i * 32)
          (valueWord (Uint256.ofNat (cdWord st.selector st.world.calldata i)))) } := by
  have hI : evalExpr oracle fields st (.localVar iv) = some i := by rw [eval_localVar, hiv]
  have hP : evalExpr oracle fields st (.localVar pv) = some P := by rw [eval_localVar, hpv]
  have h0 : evalExpr oracle fields st (.literal 0) = some 0 := lit_small (by decide)
  have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
  have heq := eval_eq' (oracle := oracle) (fields := fields) hI h0
  cases i with
  | zero =>
      have h4 : evalExpr oracle fields st (.literal 4) = some 4 := lit_small (by decide)
      have hcd0 := VeritySolidCore.Direct.eval_calldataload (oracle := oracle) (fields := fields) h0
      have hcd4 := VeritySolidCore.Direct.eval_calldataload (oracle := oracle) (fields := fields) h4
      have hval := eval_bitOr hcd0 (eval_shr h32 hcd4)
      simp only [cdCopyBody, execStmtList_cons, exec_ite heq, Denote.boolWord, decide_true,
        bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true, ite_true,
        exec_mstore hP hval, execStmtList_nil, Nat.zero_mul, Nat.add_zero]
      unfold cdWord; rw [if_pos rfl]; rfl
  | succ k =>
      have hmul := eval_mul hI h32
      have hk1 : (k + 1) * 32 < 2 ^ 256 := Nat.lt_of_le_of_lt (by omega) hbound
      have hk2 : k + 1 < 2 ^ 256 := Nat.lt_of_le_of_lt (by omega) hbound
      rw [u_mul hk1 hk2 (by decide)] at hmul
      have haddr := eval_add hP hmul
      rw [u_add (Nat.lt_of_le_of_lt (by omega) hbound)] at haddr
      have hcd := VeritySolidCore.Direct.eval_calldataload (oracle := oracle) (fields := fields) hmul
      simp only [cdCopyBody, execStmtList_cons, exec_ite heq, Denote.boolWord,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, bne_self_eq_false,
        Bool.false_eq_true, ite_false, exec_mstore haddr hcd, execStmtList_nil]
      unfold cdWord; rw [if_neg (Nat.succ_ne_zero k)]; rfl

/-- Induction on the remaining `n` iterations of `cdCopyBody`. -/
theorem cdCopyLoop_exec {iv pv : String} {P N : Nat}
    (W : Verity.ContractState) (base : Env)
    (hpv : lookupValue base pv = P) (hne : pv ≠ iv) (hbound : P + 32 * N < 2 ^ 256) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.selector = W.selector →
      st.world = W.installPhysicalMemory (cdCopyMem W.byteMemory W.selector W.calldata P k) →
      (∀ y, y ≠ iv → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv (fun ls => execStmtList oracle fields ls (cdCopyBody iv pv))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory
              (cdCopyMem W.byteMemory W.selector W.calldata P (k + n)) } ∧
        ∀ y, y ≠ iv → lookupValue bs y = lookupValue base y
  | 0, k, st, _, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hsel, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]; show k % Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := cdCopyBody_exec (oracle := oracle) (fields := fields) ls
        hkiv (by rw [hlsb _ hne, hb _ hne, hpv]) (by omega)
      obtain ⟨bs, hrest, hbs⟩ := cdCopyLoop_exec W base hpv hne hbound n (k + 1)
        { ls with world := (ls.world.installPhysicalMemory (ls.world.byteMemory.writeWord
            (P + k * 32) (valueWord (Uint256.ofNat (cdWord ls.selector ls.world.calldata k))))) }
        (by omega) hsel
        (by rw [show ls.world = st.world from rfl, hw, show ls.selector = W.selector from hsel]; rfl)
        (fun y hy => by rw [hlsb y hy, hb y hy])
      refine ⟨bs, ?_, hbs⟩
      rw [execForEachLoop]; dsimp only; rw [hstep]; dsimp only
      rw [hrest, show k + 1 + n = k + (n + 1) by omega]

/-- **Calldata copy loop rule**: the importer's `msg.data` copy `forEach` loop establishes
    `BytesObs st'.world.byteMemory P ctx.calldata`, frames all bytes outside
    `[P, P + 32 * ((ctx.calldata.length + 31) / 32))`, and preserves `PhysicalMemory.Coherent`. -/
theorem forEach_calldataCopy (st : DenoteState) (ctx : Context) {iv pv : String} {P : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcd : CalldataAgrees st.world ctx) (hsel : st.selector = st.world.selector)
    (hpv : lookupValue st.bindings pv = P) (hne : pv ≠ iv)
    (hbound : P + 32 * ((ctx.calldata.length + 31) / 32) < 2 ^ 64) :
    ∃ st', execStmt oracle fields st (.forEach iv
        (.div (.add .calldatasize (.literal 31)) (.literal 32)) (cdCopyBody iv pv)) =
        .continue st' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent st'.world ∧
      BytesObs st'.world.byteMemory P ctx.calldata ∧
      (∀ x, (x < P ∨ P + 32 * ((ctx.calldata.length + 31) / 32) ≤ x) →
        st'.world.byteMemory.readByte x = st.world.byteMemory.readByte x) := by
  set nw := (ctx.calldata.length + 31) / 32
  have hcnt : evalExpr oracle fields st
      (.div (.add .calldatasize (.literal 31)) (.literal 32)) = some nw := by
    have hcds := eval_calldatasize (oracle := oracle) (fields := fields) st
    have h31 : evalExpr oracle fields st (.literal 31) = some 31 := lit_small (by decide)
    have h32 : evalExpr oracle fields st (.literal 32) = some 32 := lit_small (by decide)
    have hadd := eval_add hcds h31
    rw [u_add (by have := hcd.small; omega)] at hadd
    rw [eval_div hadd h32, u_div (by have := hcd.small; omega) (by decide) (by decide), ← hcd.size]
  obtain ⟨bs, hl, _⟩ := cdCopyLoop_exec (oracle := oracle) (fields := fields) (N := nw)
    st.world st.bindings hpv hne (by omega) nw 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega) hsel
    (by show st.world = _; simp only [cdCopyMem]; exact (install_self _ hcoh).symm)
    (fun y hy => lookupValue_bindValue_other _ _ hy)
  set st' : DenoteState := { st with
    bindings := bs
    world := st.world.installPhysicalMemory
      (cdCopyMem st.world.byteMemory st.world.selector st.world.calldata P nw) }
  refine ⟨st', ?_, coherent_install _ _, ?_, ?_⟩
  · unfold execStmt; rw [hcnt]; simpa using hl
  · intro k hk
    change ((cdCopyMem st.world.byteMemory st.world.selector st.world.calldata P nw).readByte
      (P + k)).val = _
    rw [cdCopyMem_readByte, if_pos (by omega), show P + k - P = k by omega, hcd.bytes k hk]
  · intro x hx
    apply Fin.ext
    change ((cdCopyMem st.world.byteMemory st.world.selector st.world.calldata P nw).readByte x).val = _
    rw [cdCopyMem_readByte, if_neg (by omega)]

end Exec

end VeritySolidCore.Direct.Bytes
