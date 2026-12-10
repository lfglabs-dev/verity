import VeritySolidCore.Direct.Bytes.ValueCallRuleE3
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayCall

/-!
# Rule E3c (Part 1): Byte-level memory & model proofs for `SafeERC20` (`SafeERC20MemE3c`)

Proves:
- Calldata `BytesObs` for `safeTransfer` (68 bytes) and `safeTransferFrom` (100 bytes) written via
  scratch-space `mstore`s (`0, 4, 36[, 68]`).
- Exact 256-bit word equality (`safeERC20_w0_eq`) between Verity's `mload 0` after `YulMemoryCall`
  (`outOffset = 0, outSize = 32`) and SolidCore's `__solidcore_yul_w0` reconstruction for EVERY
  `ret : List UInt8`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

set_option autoImplicit false

/-- Kind of `SafeERC20` transfer call: 2-arg `transfer` (68B) or 3-arg `transferFrom` (100B). -/
inductive SafeERC20Kind where
  | transfer
  | transferFrom
  deriving Repr, BEq, DecidableEq

/-- 4-byte function selector as a `Nat < 2 ^ 32`. -/
def SafeERC20Kind.sel : SafeERC20Kind → Nat
  | .transfer => 2835717307      -- 0xa9059cbb
  | .transferFrom => 599290589   -- 0x23b872dd

/-- Calldata byte length: 68 for `transfer`, 100 for `transferFrom`. -/
def SafeERC20Kind.inSize : SafeERC20Kind → Nat
  | .transfer => 68
  | .transferFrom => 100

theorem SafeERC20Kind.sel_lt (k : SafeERC20Kind) : k.sel < 2 ^ 32 := by
  cases k <;> decide

/-! ## Pure byte-level helpers: `initW0`, calldata `BytesObs`, and `w0` equality -/

/-- The initial 256-bit word at `mem[0..32)` before the external call: `(sel << 224) | (a0 >> 32)`. -/
def safeERC20InitW0 (sel a0 : Nat) : Nat :=
  (sel * 2 ^ 224) ||| (a0 / 2 ^ 32)

/-- SolidCore's `__solidcore_yul_w0` value for return bytes `ret` and pre-call scratch word `initW0`. -/
def safeERC20ScW0 (sel a0 : Nat) (ret : List UInt8) : Nat :=
  let w0 := bytesToWordBE (((ret.map (fun b : UInt8 => b.toNat) ++ List.replicate 32 0).take 32).map normByte)
  if ret.length < 32 then
    let mask := if ret.length == 0 then 2 ^ 256 - 1 else (1 <<< (8 * (32 - ret.length))) - 1
    w0 ||| (safeERC20InitW0 sel a0 &&& mask)
  else w0

private theorem testBit_false_of_lt {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem shift_add_or {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, show a * 2 ^ k = a <<< k from (Nat.shiftLeft_eq a k).symm, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
    have hmod : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i), Nat.mul_add_div (Nat.pow_pos (by decide))]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hmod]
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ']
    rw [h2, show a * (2 * 2 ^ (k - i - 1)) = 2 * (a * 2 ^ (k - i - 1)) by ring,
      Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mul_add_mod]
  · have hge : k ≤ i := by omega
    have hbi : b.testBit i = false := testBit_false_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp only [hge, decide_true, Bool.true_and, hbi, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a _, Nat.mul_add_div (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hdiv]

theorem safeERC20InitW0_eq_add {sel a0 : Nat} (ha0 : a0 < 2 ^ 160) :
    safeERC20InitW0 sel a0 = sel * 2 ^ 224 + a0 / 2 ^ 32 :=
  shift_add_or (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha0 (by decide)))

theorem safeERC20InitW0_lt {sel a0 : Nat} (hsel : sel < 2 ^ 32) (ha0 : a0 < 2 ^ 160) :
    safeERC20InitW0 sel a0 < 2 ^ 256 := by
  rw [safeERC20InitW0_eq_add ha0]
  have h1 : a0 / 2 ^ 32 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by omega)
  have h2 : sel * 2 ^ 224 + 2 ^ 128 ≤ (2 ^ 32 - 1) * 2 ^ 224 + 2 ^ 128 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  omega

private theorem sel_w32_take4 {sel : Nat} :
    (w32 (sel * 2 ^ 224)).take 4 = wordToBytesBE 4 sel := by
  apply List.ext_getElem (by rw [List.length_take, length_w32, length_wordToBytesBE]; decide)
  intro k hk1 hk2
  rw [List.getElem_take]
  change (wordToBytesBE 32 (sel * 2 ^ 224))[k]'(by rw [length_wordToBytesBE]; rw [length_wordToBytesBE] at hk2; omega) = _
  rw [getElem_wordToBytesBE, getElem_wordToBytesBE]
  have hk4 : k < 4 := by rwa [length_wordToBytesBE] at hk2
  have hpow : 256 ^ (32 - 1 - k) = 2 ^ 224 * 256 ^ (4 - 1 - k) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

private theorem bytesObs_initW0 {m : DenoteMemory.Memory} {sel a0 : Nat}
    (_hsel : sel < 2 ^ 32) (ha0 : a0 < 2 ^ 160)
    (h4 : BytesObs m 0 (wordToBytesBE 4 sel))
    (h28 : BytesObs m 4 ((w32 a0).take 28)) :
    BytesObs m 0 (w32 (safeERC20InitW0 sel a0)) := by
  have h256p : ∀ n, 256 ^ n = 2 ^ (8 * n) := fun n => by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  have heq : w32 (safeERC20InitW0 sel a0) = wordToBytesBE 4 sel ++ (w32 a0).take 28 := by
    apply List.ext_getElem (by rw [length_w32, List.length_append, length_wordToBytesBE, List.length_take, length_w32]; decide)
    intro k hk1 hk2
    have hk32 : k < 32 := by rw [length_w32] at hk1; exact hk1
    change (wordToBytesBE 32 (safeERC20InitW0 sel a0))[k]'(by rw [length_wordToBytesBE]; omega) = _
    rw [getElem_wordToBytesBE, h256p, safeERC20InitW0_eq_add ha0]
    by_cases hlt : k < 4
    · rw [List.getElem_append_left (by rw [length_wordToBytesBE]; omega), getElem_wordToBytesBE, h256p]
      have hpow : 2 ^ (8 * (32 - 1 - k)) = 2 ^ 224 * 2 ^ (8 * (4 - 1 - k)) := by rw [← Nat.pow_add]; congr 1; omega
      have hq : a0 / 2 ^ 32 < 2 ^ 224 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha0 (by decide))
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm sel _, Nat.mul_add_div (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hq, Nat.add_zero]
    · rw [List.getElem_append_right (by rw [length_wordToBytesBE]; omega), List.getElem_take]
      have hidx : k - (wordToBytesBE 4 sel).length = k - 4 := by rw [length_wordToBytesBE]
      simp only [hidx]
      change _ = (wordToBytesBE 32 a0)[k - 4]'(by rw [length_wordToBytesBE]; omega)
      rw [getElem_wordToBytesBE, h256p]
      have h1 : 2 ^ 224 = 2 ^ (8 * (32 - 1 - k)) * 2 ^ (224 - 8 * (32 - 1 - k)) := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (sel * 2 ^ 224 + a0 / 2 ^ 32) / 2 ^ (8 * (32 - 1 - k)) =
          sel * 2 ^ (224 - 8 * (32 - 1 - k)) + a0 / 2 ^ (8 * (32 - 1 - (k - 4))) := by
        rw [h1, show sel * (2 ^ (8 * (32 - 1 - k)) * 2 ^ (224 - 8 * (32 - 1 - k))) =
          2 ^ (8 * (32 - 1 - k)) * (sel * 2 ^ (224 - 8 * (32 - 1 - k))) by ring,
          Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 3; omega
      obtain ⟨q, hq⟩ : 2 ^ 8 ∣ 2 ^ (224 - 8 * (32 - 1 - k)) := Nat.pow_dvd_pow 2 (by omega)
      rw [hdiv, hq, show sel * (2 ^ 8 * q) = 256 * (sel * q) by ring, Nat.mul_add_mod]
  rw [heq]; exact bytesObs_append h4 (by rwa [show 0 + (wordToBytesBE 4 sel).length = 4 by rw [length_wordToBytesBE]])

private theorem testBit_byte_eq {x b : Nat} :
    ((x / 2 ^ (8 * (b / 8))) % 256).testBit (b % 8) = x.testBit b := by
  rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow,
    show decide (b % 8 < 8) = true from decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and,
    Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (b / 8) + b % 8 = b by omega]

private theorem eq_of_bytes_eq {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (h : ∀ i < 32, (x / 2 ^ (8 * i)) % 256 = (y / 2 ^ (8 * i)) % 256) : x = y := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 256
  · rw [← testBit_byte_eq (x := x), ← testBit_byte_eq (x := y), h (b / 8) (by omega)]
  · rw [testBit_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      testBit_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem bytesToWordBE_getByte {bs : List Nat} (hlen : bs.length = 32)
    (h256 : ∀ b ∈ bs, b < 256) (i : Nat) (hi : i < 32) :
    (bytesToWordBE bs / 2 ^ (8 * i)) % 256 = bs[31 - i]'(by omega) := by
  have hfold : ∀ (l : List Nat), (∀ b ∈ l, b < 256) →
      l.foldl (fun acc b => acc * 256 + b) 0 < 2 ^ (8 * l.length) := by
    intro l; induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l x ih =>
        intro hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
        have hl := ih (fun b hb => hx b (List.mem_append_left _ hb))
        have hx1 := hx x (List.mem_append_right _ (by simp))
        have hpow : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by rw [Nat.mul_add, Nat.pow_add]
        rw [hpow]; omega
  have hmod : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a b => a * 256 + b) acc = acc * 256 ^ l.length + l.foldl (fun a b => a * 256 + b) 0 := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]; rw [ih (acc * 256 + x), ih x]; ring
  have hbw : bytesToWordBE bs = bs.foldl (fun a b => a * 256 + b) 0 := by
    have hnorm : ∀ (l : List Nat), (∀ b ∈ l, b < 256) →
        l.foldl (fun a b => a * 256 + normByte b) 0 = l.foldl (fun a b => a * 256 + b) 0 := by
      intro l; induction l using List.reverseRecOn with
      | nil => intro _; rfl
      | append_singleton l x ih =>
          intro hx; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ih (fun b hb => hx b (List.mem_append_left _ hb))]
          simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt (hx x (List.mem_append_right _ (by simp)))]
    unfold bytesToWordBE SolidCore.Solidity.Shared.norm SolidCore.Solidity.Shared.wordModulus EvmYul.UInt256.size
    rw [hnorm bs h256, Nat.mod_eq_of_lt (by simpa [hlen] using hfold bs h256)]
  have hdiv_all : bs.foldl (fun a b => a * 256 + b) 0 / 2 ^ (8 * i) = (bs.take (32 - i)).foldl (fun a b => a * 256 + b) 0 := by
    have hlenD : (bs.drop (32 - i)).length = i := by simp [hlen]; omega
    have h256p : 256 ^ i = 2 ^ (8 * i) := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    have hltD : (bs.drop (32 - i)).foldl (fun a b => a * 256 + b) 0 < 2 ^ (8 * i) := by
      simpa [hlenD] using hfold (bs.drop (32 - i)) (fun b hb => h256 b (List.mem_of_mem_drop hb))
    conv_lhs => rw [← List.take_append_drop (32 - i) bs]
    rw [List.foldl_append, hmod, hlenD, h256p, Nat.mul_comm _ (2 ^ (8 * i)),
      Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hltD, Nat.add_zero]
  rw [hbw, hdiv_all]
  have htake : bs.take (32 - i) = bs.take (31 - i) ++ [bs[31 - i]'(by omega)] := by
    rw [show 32 - i = (31 - i) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.mul_comm _ 256, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (h256 _ (List.getElem_mem _))]

private theorem mod_div_byte_eq {x i m : Nat} (hle : 8 * (i + 1) ≤ m) :
    ((x % 2 ^ m) / 2 ^ (8 * i)) % 256 = (x / 2 ^ (8 * i)) % 256 := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 8
  · have hi : (8 * i + b) / 8 = i := by omega
    have hb' : (8 * i + b) % 8 = b := by omega
    have hL := testBit_byte_eq (x := x % 2 ^ m) (b := 8 * i + b)
    have hR := testBit_byte_eq (x := x) (b := 8 * i + b)
    rw [hi, hb'] at hL hR
    rw [hL, hR, Nat.testBit_mod_two_pow]
    simp [show 8 * i + b < m by omega]
  · simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
      (Nat.pow_le_pow_right (by decide) (show 8 ≤ b by omega)))]

private theorem scW0_ret_props (ret : List UInt8) :
    let bsRet := ((ret.map (fun b : UInt8 => b.toNat) ++ List.replicate 32 0).take 32).map normByte
    bsRet.length = 32 ∧ (∀ b ∈ bsRet, b < 256) ∧
    (∀ k (hk : k < 32), bsRet[k]'(by simp [bsRet]; omega) =
      if hkL : k < ret.length then (ret[k]'hkL).toNat else 0) ∧
    (ret.length < 32 → 2 ^ (8 * (32 - ret.length)) ∣ bytesToWordBE bsRet) := by
  intro bsRet
  have hlenR : bsRet.length = 32 := by simp [bsRet]
  have h256R : ∀ b ∈ bsRet, b < 256 := by
    intro b hb; simp only [bsRet, List.mem_map] at hb; obtain ⟨x, _, rfl⟩ := hb; exact Nat.mod_lt _ (by decide)
  have hretB : ∀ k (hk : k < 32), bsRet[k]'(by omega) = if hkL : k < ret.length then (ret[k]'hkL).toNat else 0 := by
    intro k hk; simp only [bsRet, List.getElem_map, List.getElem_take]
    by_cases hkL : k < ret.length
    · rw [List.getElem_append_left (by simp [hkL]), List.getElem_map]
      simp [hkL, normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt (ret[k]'hkL).toNat_lt]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      simp [hkL, normByte, SolidCore.Solidity.Shared.Account.byte]
  refine ⟨hlenR, h256R, hretB, fun hlt => ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]; apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
  by_cases hb : b < 8 * (32 - ret.length)
  · simp only [hb, decide_true, Bool.true_and]
    have hbr0 : (bytesToWordBE bsRet / 2 ^ (8 * (b / 8))) % 256 = 0 := by
      rw [bytesToWordBE_getByte hlenR h256R (b / 8) (by omega), hretB (31 - b / 8) (by omega)]
      simp [show ¬ (31 - b / 8 < ret.length) by omega]
    rw [← testBit_byte_eq, hbr0, Nat.zero_testBit]
  · simp [hb]

private theorem safeERC20_scW0_dig {sel a0 : Nat} {ret : List UInt8}
    (hlt : ret.length < 32) (i : Nat) (hi : i < 32) :
    (safeERC20ScW0 sel a0 ret / 2 ^ (8 * i)) % 256 =
      if hk : 31 - i < ret.length then (ret[31 - i]'hk).toNat
      else (safeERC20InitW0 sel a0 / 2 ^ (8 * i)) % 256 := by
  set initW0 := safeERC20InitW0 sel a0
  obtain ⟨hlenR, h256R, hretB, hdvd⟩ := scW0_ret_props ret
  set bsRet := ((ret.map (fun b : UInt8 => b.toNat) ++ List.replicate 32 0).take 32).map normByte
  set w0 := bytesToWordBE bsRet
  unfold safeERC20ScW0; simp only [hlt, ↓reduceIte]
  set mask := if ret.length == 0 then 2 ^ 256 - 1 else (1 <<< (8 * (32 - ret.length))) - 1
  have hmask : mask = 2 ^ (8 * (32 - ret.length)) - 1 := by
    by_cases hz : ret.length = 0 <;> simp [mask, hz, Nat.shiftLeft_eq]
  have hand : initW0 &&& mask = initW0 % 2 ^ (8 * (32 - ret.length)) := by rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨q, hq⟩ := hdvd hlt
  have hor : w0 ||| (initW0 &&& mask) = q * 2 ^ (8 * (32 - ret.length)) + initW0 % 2 ^ (8 * (32 - ret.length)) := by
    rw [hand, hq, Nat.mul_comm (2 ^ _), shift_add_or (Nat.mod_lt _ (Nat.pow_pos (by omega)))]
  rw [hor]
  by_cases hk : 31 - i < ret.length
  · have hle : 8 * (32 - ret.length) ≤ 8 * i := by omega
    have hdiv : (q * 2 ^ (8 * (32 - ret.length)) + initW0 % 2 ^ (8 * (32 - ret.length))) / 2 ^ (8 * i) = w0 / 2 ^ (8 * i) := by
      rw [show 2 ^ (8 * i) = 2 ^ (8 * (32 - ret.length)) * 2 ^ (8 * i - 8 * (32 - ret.length)) by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hle],
        ← Nat.div_div_eq_div_mul, Nat.mul_comm q _, Nat.mul_add_div (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),
        Nat.add_zero, hq, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
    rw [hdiv, bytesToWordBE_getByte hlenR h256R i hi, hretB (31 - i) (by omega)]; simp [hk]
  · have hlti : 8 * (i + 1) ≤ 8 * (32 - ret.length) := by omega
    have h1 : 2 ^ (8 * (32 - ret.length)) = 2 ^ (8 * i) * (256 * 2 ^ (8 * (32 - ret.length) - 8 * i - 8)) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hdiv : (q * 2 ^ (8 * (32 - ret.length)) + initW0 % 2 ^ (8 * (32 - ret.length))) / 2 ^ (8 * i) =
        256 * (q * 2 ^ (8 * (32 - ret.length) - 8 * i - 8)) + (initW0 % 2 ^ (8 * (32 - ret.length))) / 2 ^ (8 * i) := by
      rw [h1, show q * (2 ^ (8 * i) * (256 * 2 ^ (8 * (32 - ret.length) - 8 * i - 8))) =
        2 ^ (8 * i) * (256 * (q * 2 ^ (8 * (32 - ret.length) - 8 * i - 8))) by ring,
        Nat.mul_add_div (Nat.pow_pos (by decide))]
    rw [hdiv, Nat.mul_add_mod, mod_div_byte_eq hlti]; simp [hk]

/-- **Exact 256-bit word equality for `SafeERC20` `mload(0)` vs `__solidcore_yul_w0`**,
    for EVERY `ret : List UInt8`, `sel < 2 ^ 32`, and `a0 < 2 ^ 160`. -/
theorem safeERC20_w0_eq {m : DenoteMemory.Memory} {sel a0 : Nat} {ret : List UInt8}
    (hsel : sel < 2 ^ 32) (ha0 : a0 < 2 ^ 160)
    (h0 : BytesObs m 0 (w32 (safeERC20InitW0 sel a0))) :
    (DenoteMemory.wordValue ((m.copyFrom (rawPhysicalByte ret) 0 0 (Nat.min 32 ret.length)).readWord 0)).val =
      safeERC20ScW0 sel a0 ret := by
  have hinitLt : safeERC20InitW0 sel a0 < 2 ^ 256 := safeERC20InitW0_lt hsel ha0
  have hscLt : safeERC20ScW0 sel a0 ret < 2 ^ 256 := by
    unfold safeERC20ScW0; dsimp only; by_cases hlt : ret.length < 32 <;> simp only [hlt, ↓reduceIte]
    · exact Nat.or_lt_two_pow (bytesToWordBE_lt_256 _) (Nat.lt_of_le_of_lt Nat.and_le_left hinitLt)
    · exact bytesToWordBE_lt_256 _
  apply eq_of_bytes_eq (by simpa using wordValue_lt _) hscLt; intro i hi
  have hdig := wordValue_dig ((m.copyFrom (rawPhysicalByte ret) 0 0 (Nat.min 32 ret.length)).readWord 0) ⟨31 - i, by omega⟩
  have h31 : 31 - (31 - i) = i := by omega
  have hpow : 256 ^ i = 2 ^ (8 * i) := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  rw [← hpow]; change dig _ i = _; rw [← h31, hdig]; dsimp only [DenoteMemory.Memory.readWord]
  have hmem : ((m.copyFrom (rawPhysicalByte ret) 0 0 (Nat.min 32 ret.length)).readByte (0 + (31 - i))).val =
      if hk : 31 - i < ret.length then (ret[31 - i]'hk).toNat else (safeERC20InitW0 sel a0 / 2 ^ (8 * i)) % 256 := by
    by_cases hk : 31 - i < ret.length
    · rw [readByte_copyFrom_in _ _ ⟨Nat.zero_le _, by simpa using Nat.lt_min.mpr ⟨by omega, hk⟩⟩]; simp [rawPhysicalByte, hk]
    · rw [readByte_copyFrom_out _ _ (fun ⟨_, h⟩ => hk (Nat.lt_of_lt_of_le (by simpa using h) (Nat.min_le_right _ _)))]
      have h2 := h0 (31 - i) (by rw [length_w32]; omega)
      change (m.readByte (0 + (31 - i))).val = (wordToBytesBE 32 (safeERC20InitW0 sel a0))[31 - i]'(by rw [length_wordToBytesBE]; omega) at h2
      rw [getElem_wordToBytesBE] at h2
      simpa [hk, show 32 - 1 - (31 - i) = i by omega, hpow] using h2
  rw [hmem, h31, hpow]
  by_cases hlt : ret.length < 32
  · exact (safeERC20_scW0_dig hlt i hi).symm
  · have hk : 31 - i < ret.length := by omega
    unfold safeERC20ScW0; simp only [hlt, ↓reduceIte, hk, ↓reduceDIte]
    set bsRet := ((ret.map (fun b : UInt8 => b.toNat) ++ List.replicate 32 0).take 32).map normByte
    have hlenR : bsRet.length = 32 := by simp [bsRet]
    have h256R : ∀ b ∈ bsRet, b < 256 := by
      intro b hb; simp only [bsRet, List.mem_map] at hb; obtain ⟨x, _, rfl⟩ := hb; exact Nat.mod_lt _ (by decide)
    rw [bytesToWordBE_getByte hlenR h256R i hi]
    simp only [bsRet, List.getElem_map, List.getElem_take]
    rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
    simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt (ret[31 - i]'hk).toNat_lt]

/-! ## Calldata `BytesObs` after scratch-space `mstore`s -/

/-- After `mstore 0 (sel << 224)`, `mstore 4 dst`, `mstore 36 amt`, scratch memory `0..68` holds
    the ABI-encoded `transfer(dst, amt)` calldata AND `0..32` holds `w32 (safeERC20InitW0 sel dst)`. -/
theorem safeTransfer_scratch_obs (m : DenoteMemory.Memory) {sel dst amt : Nat}
    (hsel : sel < 2 ^ 32) (hdst : dst < 2 ^ 160) (hamt : amt < 2 ^ 256) :
    let m1 := m.writeWord 0 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))
    let m2 := m1.writeWord 4 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat dst))
    let m3 := m2.writeWord 36 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat amt))
    BytesObs m3 0 (wordToBytesBE 4 sel ++ w32 dst ++ w32 amt) ∧
    BytesObs m3 0 (w32 (safeERC20InitW0 sel dst)) := by
  intro m1 m2 m3
  have hs256 : sel * 2 ^ 224 < 2 ^ 256 := by omega
  have hdst256 : dst < 2 ^ 256 := Nat.lt_trans hdst (by decide)
  have h1_4 : BytesObs m1 0 (wordToBytesBE 4 sel) :=
    sel_w32_take4 ▸ bytesObs_take 4 (bytesObs_writeWord m 0 (sel * 2 ^ 224) hs256)
  have h2_4 : BytesObs m2 0 (wordToBytesBE 4 sel) :=
    bytesObs_writeWord_outside (m := m1) 4 _ (Or.inr (by simp [length_wordToBytesBE])) h1_4
  have h2_dst : BytesObs m2 4 (w32 dst) := bytesObs_writeWord m1 4 dst hdst256
  have h3_4 : BytesObs m3 0 (wordToBytesBE 4 sel) :=
    bytesObs_writeWord_outside (m := m2) 36 _ (Or.inr (by simp [length_wordToBytesBE])) h2_4
  have h3_dst : BytesObs m3 4 (w32 dst) :=
    bytesObs_writeWord_outside (m := m2) 36 _ (Or.inr (by simp [length_w32])) h2_dst
  have h3_amt : BytesObs m3 36 (w32 amt) := bytesObs_writeWord m2 36 amt hamt
  have h3_da : BytesObs m3 4 (w32 dst ++ w32 amt) := by
    have h := bytesObs_append h3_dst (by rwa [show 4 + (w32 dst).length = 36 by rw [length_w32]])
    exact h
  have h3_all : BytesObs m3 0 (wordToBytesBE 4 sel ++ (w32 dst ++ w32 amt)) :=
    bytesObs_append h3_4 (by rwa [show 0 + (wordToBytesBE 4 sel).length = 4 by rw [length_wordToBytesBE]])
  exact ⟨by rwa [List.append_assoc], bytesObs_initW0 hsel hdst h3_4 (bytesObs_take 28 h3_dst)⟩

/-- After `mstore 0 (sel << 224)`, `mstore 4 frm`, `mstore 36 dst`, `mstore 68 amt`, scratch memory
    `0..100` holds the ABI-encoded `transferFrom(frm, dst, amt)` calldata AND `0..32` holds
    `w32 (safeERC20InitW0 sel frm)`. -/
theorem safeTransferFrom_scratch_obs (m : DenoteMemory.Memory) {sel frm dst amt : Nat}
    (hsel : sel < 2 ^ 32) (hfrm : frm < 2 ^ 160) (hdst : dst < 2 ^ 160) (hamt : amt < 2 ^ 256) :
    let m1 := m.writeWord 0 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))
    let m2 := m1.writeWord 4 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat frm))
    let m3 := m2.writeWord 36 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat dst))
    let m4 := m3.writeWord 68 (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat amt))
    BytesObs m4 0 (wordToBytesBE 4 sel ++ w32 frm ++ w32 dst ++ w32 amt) ∧
    BytesObs m4 0 (w32 (safeERC20InitW0 sel frm)) := by
  intro m1 m2 m3 m4
  obtain ⟨h3cd, h3w0⟩ := safeTransfer_scratch_obs m hsel hfrm (Nat.lt_trans hdst (by decide))
  have hlen68 : (wordToBytesBE 4 sel ++ w32 frm ++ w32 dst).length = 68 := by
    simp [length_wordToBytesBE, w32, SolidCore.Solidity.Source.wordBytes]
  have h4cd1 : BytesObs m4 0 (wordToBytesBE 4 sel ++ w32 frm ++ w32 dst) :=
    bytesObs_writeWord_outside (m := m3) 68 _ (Or.inr (by omega)) h3cd
  have h4w0 : BytesObs m4 0 (w32 (safeERC20InitW0 sel frm)) :=
    bytesObs_writeWord_outside (m := m3) 68 _ (Or.inr (by rw [length_w32]; omega)) h3w0
  have h4amt : BytesObs m4 68 (w32 amt) := bytesObs_writeWord m3 68 amt hamt
  exact ⟨bytesObs_append h4cd1 (by rwa [show 0 + (wordToBytesBE 4 sel ++ w32 frm ++ w32 dst).length = 68 by omega]), h4w0⟩

end VeritySolidCore.Direct.Bytes
