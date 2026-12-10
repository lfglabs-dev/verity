-- Generic library content. See README.md, section "v8 layer".
import VscExt.CallRet2
import VscExt.Downcast

/-!
# Signed error agreement, sign-extension, and signed-local layer (`VscExt.SignedCore`)

Provides the core infrastructure for **R3** (signed `SafeCast.toIntN` and signed delta arithmetic):
* **`ErrorAgreesInt` & `errorAgrees_u8_i256`**: exact byte-level agreement between Verity model
  `customErrorBytes` for `E(uint8, int256)` and SolidCore `ABI.Contract.encodeRevertData?` for
  `RevertData.custom E [.word bits, .int val]` (`d.fields = [.uint256, .int256]`);
* **`errWidthsOKN`**: extends `errWidthsOK` to accept `ParamType.int256` and `ParamType.intN`;
* **`signExtW`, `signedValue_eq`, `intCast_eq_signExtW`, `intCleanup_id_of_signed`**: exact
  equivalence between Verity `Uint256.signextend`, SolidCore `intCast?`, and `intCleanup?`;
* **`IntLink`, `IRel`, `SRelN`, `OutRelN`, `StmtOKN`, `StmtListOKN`**: byte-level judgment extending
  `StmtOKM` (`VscExt.MemStruct`) with signed `Value.int` locals `I`, together with `StmtOKN.forgetI`,
  `StmtOKN.toStmtOKAE`, `stmtOKN_liftM`, container rules (`block`, `captureVoid`, `nil`, `cons`),
  and signed local operations (`intDeclEmpty`, `intDeclAlias`, `intAssignAlias`).
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## Signed error agreement: `E(uint8, int256)` vs SolidCore `E(uint256, int256)` -/

/-- Exact byte-level revert agreement for custom error `name(uint8, int256)` where SolidCore
    carries `Value.word a` (`a < 2^8`) and `Value.int b` (`b < 2^256`). -/
def ErrorAgreesInt (X : DCtx) (name : String) : Prop :=
  ∀ a b, a < 2 ^ 8 → b < 2 ^ 256 →
    ∃ bytes, customErrorBytes X.oracle X.errs name [a, b] = some bytes ∧
      RevertAgrees X.P bytes (RevertData.custom name [.word a, .int b])

/-- The model's bytes for `E(a, b)` with `E(uint8, int256)` and `a < 2^8`, `b < 2^256`. -/
theorem customErrorBytes_u8_i256 {X : DCtx} {name : String} {a b : Nat}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.uintN 8, .int256]⟩])
    (ha : a < 2 ^ 8) (hb : b < 2 ^ 256) :
    customErrorBytes X.oracle X.errs name [a, b] =
      some ((wordBytes (oracleBytesHash X.oracle (name ++ "(uint8,int256)").toUTF8.data.toList)).take 4 ++
        (wordBytes a ++ wordBytes b)) := by
  have hcb : customErrorArgWord .int256 b = b := Nat.mod_eq_of_lt hb
  have hsig : name ++ "(" ++ String.intercalate "," ["uint8", "int256"] ++ ")" =
      name ++ "(uint8,int256)" := by
    rw [show String.intercalate "," ["uint8", "int256"] = "uint8,int256" from rfl,
      String.append_assoc, String.append_assoc]; rfl
  have hmap : [ParamType.uintN 8, .int256].mapM customErrorScalarType = some ["uint8", "int256"] := rfl
  simp only [customErrorBytes, hm, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, if_false, hmap, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, customErrorArgWord_u8 ha, hcb, oracleBytesHash]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, hsig]

/-- SolidCore's bytes for `E(a, b)` with `E(uint256, int256)` (selector `sel`). -/
theorem encodeRevert_u256_i256 {X : DCtx} {name : String} {sel a b : Nat} {d : ErrorDecl}
    (hd : ABI.Contract.findErrorDecl? X.P name = some d) (hsel : d.selector = sel)
    (hf : d.fields = [Ty.uint256, Ty.int256])
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle (name ++ "(uint8,int256)") sel) :
    RevertAgrees X.P ((wordBytes (oracleBytesHash X.oracle
        (name ++ "(uint8,int256)").toUTF8.data.toList)).take 4 ++ (wordBytes a ++ wordBytes b))
      (RevertData.custom name [.word a, .int b]) := by
  show ABI.Contract.encodeRevertData? X.P (RevertData.custom name [.word a, .int b]).untagFixedBytes = _
  have huntag : (RevertData.custom name [.word a, .int b]).untagFixedBytes =
      RevertData.custom name [.word a, .int b] := by
    simp [RevertData.untagFixedBytes, Value.untagFixedBytes]
  have henc : ABI.encodeValues? [Ty.uint256, Ty.int256] [.word a, .int b] =
      some (ABI.encodeWord a ++ ABI.encodeWord b) := by
    simp [ABI.encodeValues?, ABI.encodeValuesAux?, ABI.Ty.listAbiHeadWords?,
      ABI.Ty.abiHeadWords?, ABI.Ty.isDynamicAbi, ABI.Ty.staticAbiHeadWords?, ABI.encodeStaticValue?]
  rw [huntag, ABI.Contract.encodeRevertData?, hd]
  simp only [Option.bind_eq_bind, Option.bind_some, hf, henc, hsel]
  unfold VeritySolidCore.Bridge.ErrorSelectorAgrees at hSel
  rw [← hSel, List.map_append, List.map_append, ← encodeWord_wordBytes a, ← encodeWord_wordBytes b]

/-- **Signed downcast error agreement**: model `E(uint8, int256)` and SolidCore `E(uint256, int256)`
    encode every `(a, b)` with `a < 2^8`, `b < 2^256` to identical revert bytes. -/
theorem errorAgrees_u8_i256 {X : DCtx} {name : String} {sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.uintN 8, .int256]⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d) (hsel : d.selector = sel)
    (hf : d.fields = [Ty.uint256, Ty.int256])
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle (name ++ "(uint8,int256)") sel) :
    ErrorAgreesInt X name := fun _ _ ha hb =>
  ⟨_, customErrorBytes_u8_i256 hm ha hb, encodeRevert_u256_i256 hd hsel hf hSel⟩

/-- Extended error-parameter width function supporting signed integer types. -/
def errParamBitsN : ParamType → Option Nat
  | .uint256 | .bytes32 | .int256 => some 256
  | .uint8 => some 8
  | .uint16 => some 16
  | .uintN n | .intN n => some n
  | .address => some 160
  | .bool => some 1
  | _ => none

/-- Extended `errWidthsOK` accepting contracts with signed error parameters. -/
def errWidthsOKN (errs : List ErrorDef) (A : DAssume) : Bool :=
  A.errors.all fun e =>
    match errs.filter (·.name == e.1) with
    | [d] => d.params.mapM errParamBitsN == some e.2
    | _ => false

/-! ## Sign-extension, `signedValue`, & `intCast?` / `intCleanup?` equivalence -/

/-- Sign-extend a 256-bit word from `bits` bits (byte-aligned `0 < bits < 256`, `bits % 8 = 0`),
    matching `Verity.Core.Uint256.signextend (bits / 8 - 1) w`. -/
def signExtW (bits w : Nat) : Nat :=
  ((Verity.Core.Uint256.ofNat (bits / 8 - 1)).signextend (Verity.Core.Uint256.ofNat w)).val

theorem signExtW_lt (bits w : Nat) : signExtW bits w < 2 ^ 256 :=
  ((Verity.Core.Uint256.ofNat (bits / 8 - 1)).signextend (Verity.Core.Uint256.ofNat w)).isLt

private theorem testBit_false_of_lt {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; decide

private theorem two_mul_or_add {x y r : Nat} (hr : r < 2) :
    2 * (x ||| y) + r = (2 * x) ||| (2 * y + r) := by
  have hr2 : r = 0 ∨ r = 1 := by omega
  rcases hr2 with rfl | rfl <;> (apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j => rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2),
        Nat.mul_div_right _ (by decide : 0 < 2)]; simp [Nat.testBit_or])

private theorem xor_allOnes_add {k : Nat} : ∀ {w : Nat}, w < 2 ^ k →
    w + Nat.xor (2 ^ k - 1) w = 2 ^ k - 1 := by
  induction k with
  | zero =>
      intro w hw
      have h0 : w = 0 := by omega
      rw [h0]; rfl
  | succ k ih =>
      intro w hw
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv_lt : w / 2 < 2 ^ k := by omega
      have hhi : (Nat.xor (2 ^ (k + 1) - 1) w) / 2 = Nat.xor (2 ^ k - 1) (w / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ]
        change ((2 ^ (k + 1) - 1) ^^^ w).testBit (i + 1) = ((2 ^ k - 1) ^^^ (w / 2)).testBit i
        simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two]
        have : decide (i + 1 < k + 1) = decide (i < k) := by
          by_cases h : i < k <;> simp [h, show (i + 1 < k + 1) ↔ i < k by omega]
        rw [this]
      have hlo : (Nat.xor (2 ^ (k + 1) - 1) w) % 2 = 1 - w % 2 := by
        change ((2 ^ (k + 1) - 1) ^^^ w) % 2 = 1 - w % 2
        have htb : ((2 ^ (k + 1) - 1) ^^^ w).testBit 0 = !(w.testBit 0) := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
          simp only [Nat.zero_lt_succ, decide_true, Bool.true_xor]
        simp only [Nat.testBit_zero] at htb
        have h1 : ((2 ^ (k + 1) - 1) ^^^ w) % 2 = 0 ∨ ((2 ^ (k + 1) - 1) ^^^ w) % 2 = 1 := by omega
        have h2 : w % 2 = 0 ∨ w % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at htb ⊢
      have hih := ih hdiv_lt
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/-- Exact two's-complement formula for `SolidCore.Solidity.Shared.signedValue w` when `w < 2^256`. -/
theorem signedValue_eq {w : Nat} (hw : w < 2 ^ 256) :
    SolidCore.Solidity.Shared.signedValue w =
      if w < 2 ^ 255 then (w : Int) else (w : Int) - (2 ^ 256 : Int) := by
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  have hsz : EvmYul.UInt256.size = 2 ^ 256 := rfl
  have hto : (SolidCore.Solidity.Shared.toEvmWord w).toNat = w := by
    simp only [SolidCore.Solidity.Shared.toEvmWord, SolidCore.Solidity.Shared.norm, hwm,
      EvmYul.UInt256.toNat, EvmYul.UInt256.ofNat, Nat.mod_eq_of_lt hw]
    exact Nat.mod_eq_of_lt (hsz ▸ hw)
  have hval : (SolidCore.Solidity.Shared.toEvmWord w).val.val = w := hto
  unfold SolidCore.Solidity.Shared.signedValue EvmYul.UInt256.fromSigned
  rw [hto]
  change (if w < 2 ^ 255 then ((SolidCore.Solidity.Shared.toEvmWord w).val.val : Int)
      else -(Nat.xor (2 ^ 256 - 1) (SolidCore.Solidity.Shared.toEvmWord w).val.val : Int) - 1) = _
  rw [hval]
  have hxor := xor_allOnes_add hw
  split <;> omega

private theorem mul_two_pow_add_eq_or {N : Nat} : ∀ {a b : Nat}, b < 2 ^ N →
    a * 2 ^ N + b = (a * 2 ^ N) ||| b := by
  induction N with
  | zero =>
      intro a b hb
      have h0 : b = 0 := by omega
      rw [h0]; simp
  | succ N ih =>
      intro a b hb
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : a * 2 ^ (N + 1) = 2 * (a * 2 ^ N) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
      have h2 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have hih := ih (a := a) (b := b / 2) (by omega)
      calc a * 2 ^ (N + 1) + b = 2 * (a * 2 ^ N + b / 2) + b % 2 := by omega
        _ = 2 * ((a * 2 ^ N) ||| (b / 2)) + b % 2 := by rw [hih]
        _ = (2 * (a * 2 ^ N)) ||| (2 * (b / 2) + b % 2) := two_mul_or_add (Nat.mod_lt b (by decide))
        _ = (a * 2 ^ (N + 1)) ||| b := by rw [← h1, ← h2]

private theorem lor_high_ones {w N : Nat} (hN : N < 256) (hw : w < 2 ^ 256) :
    w ||| (2 ^ 256 - 2 ^ N) = (2 ^ 256 - 2 ^ N) + w % 2 ^ N := by
  have hpow : 2 ^ N < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hN
  have hmod : w % 2 ^ N < 2 ^ N := Nat.mod_lt w (Nat.two_pow_pos N)
  have hmul : 2 ^ 256 - 2 ^ N = (2 ^ (256 - N) - 1) * 2 ^ N := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hN)]
  have hsh : 2 ^ 256 - 2 ^ N = (2 ^ (256 - N) - 1) <<< N := by
    rw [Nat.shiftLeft_eq, ← hmul]
  have hdisj : (2 ^ 256 - 2 ^ N) + w % 2 ^ N = (2 ^ 256 - 2 ^ N) ||| (w % 2 ^ N) := by
    rw [hmul]; exact mul_two_pow_add_eq_or hmod
  rw [hdisj]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < N
  · have hhi : (2 ^ 256 - 2 ^ N).testBit i = false := by
      rw [hsh, Nat.testBit_shiftLeft]; simp only [Nat.not_le.mpr hi, decide_false, Bool.false_and]
    simp only [hi, decide_true, Bool.true_and, hhi, Bool.or_false, Bool.false_or]
  · by_cases hi256 : i < 256
    · have hhi : (2 ^ 256 - 2 ^ N).testBit i = true := by
        rw [hsh, Nat.testBit_shiftLeft]
        have hge : N ≤ i := Nat.le_of_not_lt hi
        have hlt : i - N < 256 - N := by omega
        simp only [hge, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, hlt]
      simp only [hi, decide_false, Bool.false_and, hhi, Bool.or_true, Bool.true_or]
    · have hge256 : 256 ≤ i := Nat.le_of_not_lt hi256
      have h1 := testBit_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hge256))
      have h2 := testBit_false_of_lt (lt_of_lt_of_le (show 2 ^ 256 - 2 ^ N < 2 ^ 256 by omega)
        (Nat.pow_le_pow_right (by decide) hge256))
      simp only [hi, decide_false, Bool.false_and, h1, h2, Bool.or_false]

private theorem signBit_ne_zero_iff {w N : Nat} (hN : 0 < N) :
    (w &&& 2 ^ (N - 1) ≠ 0) ↔ 2 ^ (N - 1) ≤ w % 2 ^ N := by
  have h1 : (w &&& 2 ^ (N - 1) ≠ 0) ↔ w.testBit (N - 1) = true := by
    constructor
    · intro hne; by_contra hf
      apply hne; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : N - 1 = i
      · subst hi; simp [Bool.eq_false_iff.mpr hf]
      · simp [hi]
    · intro ht heq
      have := congrArg (·.testBit (N - 1)) heq
      simp [Nat.testBit_and, ht] at this
  rw [h1]
  have hpow : 2 ^ N = 2 ^ (N - 1) * 2 := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
  have hdiv : (w % 2 ^ N) / 2 ^ (N - 1) = (w / 2 ^ (N - 1)) % 2 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← hdiv, decide_eq_true_eq]
  have hlt : w % 2 ^ N < 2 ^ (N - 1) * 2 := hpow ▸ Nat.mod_lt w (Nat.two_pow_pos N)
  have hpos : 0 < 2 ^ (N - 1) := Nat.two_pow_pos (N - 1)
  constructor
  · intro h; by_contra hge
    have hlt' : w % 2 ^ N < 2 ^ (N - 1) := Nat.lt_of_not_ge hge
    rw [Nat.div_eq_of_lt hlt'] at h; cases h
  · intro hge
    have hq1 : 1 ≤ (w % 2 ^ N) / 2 ^ (N - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hq2 : (w % 2 ^ N) / 2 ^ (N - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega

/-- **Exact equivalence**: Verity's `signExtW` equals SolidCore's `intCast?` for all byte-aligned
    signed widths `0 < N < 256`, `N % 8 = 0`, and all `w < 2^256`. -/
theorem signExtW_eq_cast {N w : Nat} (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hw : w < 2 ^ 256) :
    signExtW N w = if 2 ^ (N - 1) ≤ w % 2 ^ N then 2 ^ 256 - 2 ^ N + w % 2 ^ N else w % 2 ^ N := by
  have hb31 : ¬ (N / 8 - 1 ≥ 31) := by omega
  have hb256 : N / 8 - 1 < 2 ^ 256 := by omega
  have hbp : (N / 8 - 1) * 8 + 7 = N - 1 := by omega
  have hN1 : N - 1 + 1 = N := by omega
  have hsub : 2 ^ 256 - 1 - (2 ^ N - 1) = 2 ^ 256 - 2 ^ N := by
    have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide); omega
  have hofw : (Verity.Core.Uint256.ofNat w).val = w := Nat.mod_eq_of_lt hw
  have hofb : (Verity.Core.Uint256.ofNat (N / 8 - 1)).val = N / 8 - 1 := Nat.mod_eq_of_lt hb256
  simp only [signExtW, Verity.Core.Uint256.signextend, hofb, hofw, hb31, ↓reduceIte, hbp, hN1]
  by_cases hsb : w &&& 2 ^ (N - 1) ≠ 0
  · have hge : 2 ^ (N - 1) ≤ w % 2 ^ N := (signBit_ne_zero_iff h0).mp hsb
    rw [if_pos hsb, if_pos hge]
    change (w ||| (2 ^ 256 - 1 - (2 ^ N - 1))) % 2 ^ 256 = 2 ^ 256 - 2 ^ N + w % 2 ^ N
    rw [hsub, lor_high_ones h256 hw]
    have hlt : (2 ^ 256 - 2 ^ N) + w % 2 ^ N < 2 ^ 256 := by
      have hpow : 2 ^ N < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) h256
      have := Nat.mod_lt w (Nat.two_pow_pos N); omega
    exact Nat.mod_eq_of_lt hlt
  · have hlt' : ¬ (2 ^ (N - 1) ≤ w % 2 ^ N) := mt (signBit_ne_zero_iff h0).mpr hsb
    rw [if_neg hsb, if_neg hlt']
    change (w &&& (2 ^ N - 1)) % 2 ^ 256 = w % 2 ^ N
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hlt : w % 2 ^ N < 2 ^ 256 := lt_trans (Nat.mod_lt w (Nat.two_pow_pos N)) (Nat.pow_lt_pow_right (by decide) h256)
    exact Nat.mod_eq_of_lt hlt

theorem intCast_eq_signExtW {N w : Nat} (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hw : w < 2 ^ 256) :
    intCast? N (.int w) = .ok (.int (signExtW N w)) := by
  have hle : N ≤ 256 := Nat.le_of_lt h256
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  have hwm' : wordModulus = 2 ^ 256 := rfl
  have hnw : SolidCore.Solidity.Shared.norm w = w := Nat.mod_eq_of_lt hw
  have hlow_lt : w % 2 ^ N < 2 ^ N := Nat.mod_lt w (Nat.two_pow_pos N)
  have hpow : 2 ^ N < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) h256
  rw [signExtW_eq_cast h0 h256 h8 hw]
  simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, h0, hle, decide_true, Bool.and_self,
    ↓reduceIte, hnw, bind, Except.bind]
  by_cases hge : 2 ^ (N - 1) ≤ w % 2 ^ N
  · rw [if_pos hge, if_pos hge]
    have hlt : 2 ^ 256 - 2 ^ N + w % 2 ^ N < 2 ^ 256 := by omega
    simp only [SolidCore.Solidity.Shared.norm, hwm, hwm', Nat.mod_eq_of_lt hlt]
  · rw [if_neg hge, if_neg hge]
    have hlt : w % 2 ^ N < 2 ^ 256 := lt_trans hlow_lt hpow
    simp only [SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt hlt]

theorem signExtW_idemp {N w : Nat} (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hw : w < 2 ^ 256) :
    signExtW N (signExtW N w) = signExtW N w := by
  have hlt := signExtW_lt N w
  rw [signExtW_eq_cast h0 h256 h8 hlt, signExtW_eq_cast h0 h256 h8 hw]
  have hlow : w % 2 ^ N < 2 ^ N := Nat.mod_lt w (Nat.two_pow_pos N)
  have hdiv : 2 ^ N ∣ 2 ^ 256 - 2 ^ N := by
    refine ⟨2 ^ (256 - N) - 1, ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt h256)]
  split
  · rename_i hge
    have hm : (2 ^ 256 - 2 ^ N + w % 2 ^ N) % 2 ^ N = w % 2 ^ N := by
      obtain ⟨k, hk⟩ := hdiv; rw [hk, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlow]
    simp only [hm, hge, ↓reduceIte]
  · rename_i hlt'
    rw [Nat.mod_eq_of_lt hlow]; simp only [hlt', ↓reduceIte]

theorem intCleanup_256_id {checked : Bool} {w : Nat} (hw : w < 2 ^ 256) :
    intCleanup? checked 256 (.int w) = .ok (.int w) := by
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  have hwm' : wordModulus = 2 ^ 256 := rfl
  have hnw : SolidCore.Solidity.Shared.norm w = w := Nat.mod_eq_of_lt hw
  have hsv : -((2 ^ 255 : Nat) : Int) ≤ SolidCore.Solidity.Shared.signedValue w ∧
      SolidCore.Solidity.Shared.signedValue w ≤ ((2 ^ 255 - 1 : Nat) : Int) := by
    rw [signedValue_eq hw]; split <;> omega
  have hok : (decide (SolidCore.Solidity.Shared.signedValue w < -Int.ofNat (2 ^ (256 - 1))) ||
      decide (Int.ofNat (2 ^ (256 - 1) - 1) < SolidCore.Solidity.Shared.signedValue w)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have h1 : 2 ^ (256 - 1) = 2 ^ 255 := rfl; rw [h1]; omega
  simp only [intCleanup?, Value.forceAbiLazy, Value.asStorageWord?, bind, Except.bind,
    show (decide (0 < 256) && decide (256 ≤ 256)) = true by decide, ↓reduceIte, hnw, hok, Bool.and_false,
    Bool.false_eq_true]
  simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, bind, Except.bind,
    show (decide (0 < 256) && decide (256 ≤ 256)) = true by decide, ↓reduceIte,
    SolidCore.Solidity.Shared.norm, hwm, hwm', Nat.mod_eq_of_lt hw, Nat.sub_self, Nat.zero_add, ite_self]

theorem intCleanup_id_of_signed {checked : Bool} {N w : Nat} (h0 : 0 < N) (h256 : N < 256)
    (h8 : N % 8 = 0) (hw : w < 2 ^ 256) (hs : signExtW N w = w) :
    intCleanup? checked N (.int w) = .ok (.int w) := by
  have hnw : SolidCore.Solidity.Shared.norm w = w := Nat.mod_eq_of_lt hw
  have hpow : 2 ^ N < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) h256
  have hhalf : 2 ^ (N - 1) * 2 = 2 ^ N := by
    conv_rhs => rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
  have hle : N ≤ 256 := Nat.le_of_lt h256
  have hcast := signExtW_eq_cast h0 h256 h8 hw
  rw [hs] at hcast
  have hsv : -((2 ^ (N - 1) : Nat) : Int) ≤ SolidCore.Solidity.Shared.signedValue w ∧
      SolidCore.Solidity.Shared.signedValue w ≤ ((2 ^ (N - 1) - 1 : Nat) : Int) := by
    rw [signedValue_eq hw]
    split at hcast
    · rename_i hge
      have hnotlt : ¬ (w < 2 ^ 255) := by
        have : 2 ^ N ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.mod_lt w (Nat.two_pow_pos N); omega
      simp only [hnotlt, ↓reduceIte]; have := Nat.mod_lt w (Nat.two_pow_pos N); omega
    · rename_i hlt'
      have hlt255 : w < 2 ^ 255 := by
        have : 2 ^ (N - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega); omega
      simp only [hlt255, ↓reduceIte]; omega
  have hok : (decide (SolidCore.Solidity.Shared.signedValue w < -Int.ofNat (2 ^ (N - 1))) ||
      decide (Int.ofNat (2 ^ (N - 1) - 1) < SolidCore.Solidity.Shared.signedValue w)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [intCleanup?, Value.forceAbiLazy, Value.asStorageWord?, bind, Except.bind,
    h0, hle, decide_true, Bool.and_self, ↓reduceIte, hnw, hok, Bool.and_false, Bool.false_eq_true]
  rw [intCast_eq_signExtW h0 h256 h8 hw, hs]

/-! ## Signed local scope (`IntLink`, `IRel`, `SRelN`, `StmtOKN`) -/

/-- A live signed integer local link: either constant `0` (`m = none`) or model 256-bit
    two's-complement local `some name`, linked to SolidCore `Value.int` local `c` of byte-aligned
    signed width `bits` (`0 < bits ≤ 256`). -/
structure IntLink where
  m : Option String
  c : String
  bits : Nat
  deriving Repr

def IntLink.val (d : DenoteState) (l : IntLink) : Nat :=
  match l.m with
  | none => 0
  | some nm => lookupValue d.bindings nm

def intCnames (I : List IntLink) : List String := I.map (·.c)
def intMnames (I : List IntLink) : List String := I.filterMap (·.m)
def intFind? (I : List IntLink) (c : String) : Option IntLink := I.find? (·.c == c)
def intReplace (I : List IntLink) (c : String) (l' : IntLink) : List IntLink :=
  I.map fun l => if l.c == c then l' else l
def intFilterC (I : List IntLink) (ds : List String) : List IntLink :=
  I.filter fun l => !ds.contains l.c

/-- Agreement for one signed local link `l`. -/
def IntLinkAt (d : DenoteState) (rt : Runtime) (l : IntLink) : Prop :=
  0 < l.bits ∧ l.bits ≤ 256 ∧ l.bits % 8 = 0 ∧
  l.val d < 2 ^ 256 ∧
  rt.lookupLocal? l.c = some (.int (l.val d)) ∧
  (l.bits < 256 → signExtW l.bits (l.val d) = l.val d)

/-- Scope invariant for signed `Value.int` locals `I`. -/
def IRel (I : List IntLink) (d : DenoteState) (rt : Runtime) : Prop :=
  (I.map (·.c)).Nodup ∧ ∀ l ∈ I, IntLinkAt d rt l

theorem IRel.nil (d : DenoteState) (rt : Runtime) : IRel [] d rt :=
  ⟨List.nodup_nil, nofun⟩

theorem IRel.pushScope {I : List IntLink} {d : DenoteState} {rt : Runtime} (hI : IRel I d rt) :
    IRel I d rt.pushScope :=
  ⟨hI.1, fun l hl => let h := hI.2 l hl; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

theorem IRel.popScope {I : List IntLink} {d : DenoteState} {rt rt' : Runtime} {D : List String}
    (hI : IRel I d rt') (hSh : Shape D rt.pushScope.locals rt'.locals) :
    IRel (intFilterC I D) d rt'.popScope := by
  refine ⟨hI.1.sublist (List.Sublist.map _ (List.filter_sublist)), fun l hl => ?_⟩
  obtain ⟨hl', hnot⟩ := List.mem_filter.mp hl
  have h := hI.2 l hl'
  have hcD : l.c ∉ D := not_mem_of_contains_false (by simpa using hnot)
  have hlu : rt'.popScope.lookupLocal? l.c = rt'.lookupLocal? l.c := by
    cases hrl : rt'.locals with
    | nil =>
        have hlu0 := h.2.2.2.2.1
        simp [Runtime.lookupLocal?, LocalEnv.lookup?, hrl] at hlu0
    | cons f rest =>
        have hf0 : Frame.lookup? f l.c = none := by
          have := hSh.2 0 l.c (fun _ => hcD) (by simp [Runtime.pushScope, frameLookup, Frame.lookup?])
          simpa [frameLookup, hrl] using this
        simp [Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, hrl, hf0]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hlu.trans h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem IRel.frame {I : List IntLink} {d d' : DenoteState} {rt rt' : Runtime}
    (hI : IRel I d rt) (hlook : ∀ l ∈ I, rt'.lookupLocal? l.c = rt.lookupLocal? l.c)
    (hval : ∀ l ∈ I, l.val d' = l.val d) :
    IRel I d' rt' :=
  ⟨hI.1, fun l hl => by
    have h := hI.2 l hl; have hv := hval l hl
    exact ⟨h.1, h.2.1, h.2.2.1, hv ▸ h.2.2.2.1, (hlook l hl).trans (hv ▸ h.2.2.2.2.1),
      fun hlt => by rw [hv]; exact h.2.2.2.2.2 hlt⟩⟩

/-- Byte-level state relation extended with memory structs `M` and signed locals `I`. -/
def SRelN (X : DCtx) (A : Adv) (gas cap : Nat) (noAlias sv : List String)
    (S : DScope) (M : List MemLinkSpec) (I : List IntLink) (d0 d : DenoteState) (rt : Runtime) : Prop :=
  SRelM X A gas cap noAlias sv S M d0 d rt ∧ IRel I d rt

/-- Byte-level outcome relation extended with `M` and `I`. -/
def OutRelN (X : DCtx) (A : Adv) (gas cap' : Nat) (keepE : Bool) (noAlias sv : List String)
    (S' : DScope) (M' : List MemLinkSpec) (I' : List IntLink) (d0 : DenoteState) (D : List String)
    (ft rv : Bool) (md : Mode) (rt : Runtime) (o : StmtOutcome) (r : Result) : Prop :=
  OutRelM X A gas cap' keepE noAlias sv S' M' d0 D ft rv md rt o r ∧
  match o, r with
  | .continue d', .normal rt' => IRel I' d' rt'
  | _, _ => True

/-- Statement judgment at v8 (`S`, `M`, `I`), matching `StmtOKM` parameter order. -/
def StmtOKN (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool) (cap cap' : Nat)
    (noAlias sv : List String) (S : DScope) (M : List MemLinkSpec) (I : List IntLink)
    (S' : DScope) (M' : List MemLinkSpec) (I' : List IntLink) (ft rv : Bool) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Prop :=
  ∀ d0 d rt, SRelN X A gas cap noAlias sv S M I d0 d rt →
    ∃ r, StmtEvalsA ans X.table X.ctx rt cs r ∧
      OutRelN X A gas cap' keepE noAlias sv S' M' I' d0 (declsOfM cs) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

/-- Statement-list judgment at v8 (`S`, `M`, `I`), matching `StmtListOKM` parameter order. -/
def StmtListOKN (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool) (cap cap' : Nat)
    (noAlias sv : List String) (S : DScope) (M : List MemLinkSpec) (I : List IntLink)
    (S' : DScope) (M' : List MemLinkSpec) (I' : List IntLink) (ft rv : Bool) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (css : List CStmt) : Prop :=
  ∀ d0 d rt, SRelN X A gas cap noAlias sv S M I d0 d rt →
    ∃ r, StmtListEvalsA ans X.table X.ctx rt css r ∧
      OutRelN X A gas cap' keepE noAlias sv S' M' I' d0 (declsOfListM css) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

/-- Forget `I'` when starting from `I = []`, recovering `StmtOKM`. -/
theorem StmtOKN.forgetI {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope}
    {M M' : List MemLinkSpec} {I' : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    (h : StmtOKN X A gas ans keepE cap cap' noAlias sv S M [] S' M' I' ft rv md ms cs) :
    StmtOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft rv md ms cs :=
  fun d0 d rt hRM => let ⟨r, hr, hON⟩ := h d0 d rt ⟨hRM, IRel.nil d rt⟩; ⟨r, hr, hON.1⟩

/-- List version of `StmtOKN.forgetI`. -/
theorem StmtListOKN.forgetI {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope}
    {M M' : List MemLinkSpec} {I' : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {css : List CStmt}
    (h : StmtListOKN X A gas ans keepE cap cap' noAlias sv S M [] S' M' I' ft rv md ms css) :
    StmtListOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft rv md ms css :=
  fun d0 d rt hRM => let ⟨r, hr, hON⟩ := h d0 d rt ⟨hRM, IRel.nil d rt⟩; ⟨r, hr, hON.1⟩

/-- Forget `(M', I')` when starting from `M = []`, `I = []` and `declsOfM cs = declsOf cs`. -/
theorem StmtOKN.toStmtOKAE {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope}
    {M' : List MemLinkSpec} {I' : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    (hD : declsOfM cs = declsOf cs)
    (h : StmtOKN X A gas ans keepE cap cap' noAlias sv S [] [] S' M' I' ft rv md ms cs) :
    StmtOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md ms cs :=
  h.forgetI.toStmtOKAE hD

/-! ## Lifting `StmtOKM` across live signed locals `I` + Container rules -/

/-- **Lift ANY `StmtOKM` across live signed locals `I`** via `frameS` + L4 (or trivially when `I = []`). -/
theorem stmtOKN_liftM {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv sp : List String} {S S' : DScope}
    {M M' : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    (hM : StmtOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft rv md ms cs)
    (hIcase : I = [] ∨ (frameS X.table (intCnames I ++ sp) sp fuel cs = true ∧
      (∀ y ∈ sp, y ∈ S.ptrs.map (·.c)) ∧
      ∀ nm ∈ intMnames I, nm ∉ stmtListAssignedVars ms)) :
    StmtOKN X A gas ans keepE cap cap' noAlias sv S M I S' M' I ft rv md ms cs := by
  intro d0 d rt ⟨hRM, hI⟩
  obtain ⟨r, hev, hOM⟩ := hM d0 d rt hRM
  refine ⟨r, hev, hOM, ?_⟩
  cases hx : execStmtList X.oracle X.fields d ms <;> cases r <;> try exact trivial
  rename_i d' rt'
  rcases hIcase with rfl | ⟨hfr, hsp, hl4⟩
  · exact IRel.nil d' rt'
  · have hSP : SPInv sp rt := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hsp y hy)
      exact ⟨.storageSlotRef (p.slotAt d) p.layout, (hRM.1.base.srel.ptrs p hp).1, rfl⟩
    have hK := frameS_kept_sp hfr (fun y hy => List.mem_append_right _ hy) hSP hRM.1.base.srel.frames hev
    exact hI.frame
      (fun l hl => (hK.2.2 l.c (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))).lookup)
      (fun l hl => by
        cases hlm : l.m with
        | none => simp [IntLink.val, hlm]
        | some nm =>
            simp only [IntLink.val, hlm]
            exact execStmtList_preserves_unwritten_binding
              (hl4 nm (List.mem_filterMap.mpr ⟨l, hl, hlm⟩)) hx)

theorem stmtListOKN_nil {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode} :
    StmtListOKN X A gas ans true cap cap noAlias sv S M I S M I true false md [] [] := by
  intro d0 d rt ⟨hRM, hI⟩
  obtain ⟨r, hev, hOM⟩ := stmtListOKM_nil (X := X) (A := A) (gas := gas) (cap := cap) (ans := ans)
    (noAlias := noAlias) (sv := sv) (S := S) (M := M) (md := md) d0 d rt hRM
  refine ⟨r, hev, hOM, ?_⟩
  rw [execStmtList_nil]; cases r <;> try exact trivial
  rw [execStmtList_nil] at hOM
  cases hev with | intro n hn =>
    have h0 := hn (n + 1) (by omega)
    simp only [Stmt.evalList, pure, Pure.pure, EvmCompiler.Simulation.Interaction.pure, runAns] at h0
    cases h0; exact hI

theorem stmtListOKN_cons {X : DCtx} {A : Adv} {gas cap cap1 cap2 : Nat} {ans : Answerer}
    {keepE2 ft2 rv2 : Bool} {noAlias sv : List String} {S S1 S2 : DScope}
    {M M1 M2 : List MemLinkSpec} {I I1 I2 : List IntLink} {md : Mode}
    {ms1 ms2 : List VeritySolidCore.Direct.MStmt} {c : CStmt} {cs : List CStmt}
    (h1 : StmtOKN X A gas ans true cap cap1 noAlias sv S M I S1 M1 I1 true false md ms1 c)
    (h2 : StmtListOKN X A gas ans keepE2 cap1 cap2 noAlias sv S1 M1 I1 S2 M2 I2 ft2 rv2 md ms2 cs) :
    StmtListOKN X A gas ans keepE2 cap cap2 noAlias sv S M I S2 M2 I2 ft2 rv2 md (ms1 ++ ms2) (c :: cs) := by
  intro d0 d rt hRN
  obtain ⟨r1, h1ev, h1M, h1I⟩ := h1 d0 d rt hRN
  rw [Proofs.ModularCalls.execStmtList_append]
  cases hx1 : execStmtList X.oracle X.fields d ms1 with
  | «continue» d1 =>
      rw [hx1] at h1M h1I; dsimp only
      cases r1 with
      | normal rt1 =>
          have hRN1 : SRelN X A gas cap1 noAlias sv S1 M1 I1 d0 d1 rt1 :=
            ⟨⟨⟨h1M.1.1.2 rfl, (h1M.1.2 rfl).1, (h1M.1.2 rfl).2.1, (h1M.1.2 rfl).2.2⟩, h1M.2⟩, h1I⟩
          obtain ⟨r2, h2ev, h2M, h2I⟩ := h2 d0 d1 rt1 hRN1
          refine ⟨r2, stmtListEvalsA_cons_normal h1ev h2ev, ?_, h2I⟩
          cases hx2 : execStmtList X.oracle X.fields d1 ms2 with
          | «continue» d2 =>
              rw [hx2] at h2M
              cases r2 with
              | normal rt2 =>
                  exact ⟨⟨⟨⟨h2M.1.1.1.1, h2M.1.1.1.2.1, h1M.1.1.1.2.2.trans h2M.1.1.1.2.2⟩,
                    h2M.1.1.2⟩, h2M.1.2⟩, h2M.2⟩
              | returned rt2 vs =>
                  cases md with
                  | entry _ => cases h2M.1.1.1
                  | callee _ => exact h2M
                  | calleePtr _ _ _ =>
                      exact ⟨⟨⟨⟨h2M.1.1.1.1, h2M.1.1.1.2.1, h2M.1.1.1.2.2.1, h2M.1.1.1.2.2.2.1,
                        h2M.1.1.1.2.2.2.2.1, h1M.1.1.1.2.2.trans h2M.1.1.1.2.2.2.2.2⟩,
                        h2M.1.1.2⟩, h2M.1.2⟩, h2M.2⟩
              | _ => cases h2M.1.1.1
          | stop _ | revertWithData _ =>
              rw [hx2] at h2M
              cases r2 <;> (try cases h2M.1.1.1)
              exact ⟨⟨⟨h2M.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩
          | «return» _ _ | revert => rw [hx2] at h2M; cases r2 <;> cases h2M.1.1.1
      | returned _ _ => cases md <;> (try cases h1M.1.1.1) <;> exact absurd h1M.1.1.1.1 (by decide)
      | _ => cases h1M.1.1.1
  | revertWithData _ =>
      rw [hx1] at h1M; dsimp only
      cases r1 <;> (try cases h1M.1.1.1)
      exact ⟨_, stmtListEvalsA_cons_abrupt h1ev (fun _ h => by cases h),
        ⟨⟨⟨h1M.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, trivial⟩
  | stop _ =>
      rw [hx1] at h1M; dsimp only
      cases r1 <;> (try cases h1M.1.1.1)
      exact ⟨_, stmtListEvalsA_cons_abrupt h1ev (fun _ h => by cases h),
        ⟨⟨⟨h1M.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, trivial⟩
  | «return» _ _ | revert => rw [hx1] at h1M; cases r1 <;> cases h1M.1.1.1

private theorem noAlias_popScopeN {noAlias : List String} {rt : Runtime}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) rt.popScope.locals := by
  cases hl : rt.locals with
  | nil => simp [Runtime.popScope, hl]; intro _ hf; cases hf
  | cons _ fs =>
      intro f hf kv hkv hx; simp only [Runtime.popScope, hl] at hf
      exact h f (hl ▸ List.mem_cons_of_mem _ hf) kv hkv hx

private theorem sRelEA_popBlockN {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias sv : List String}
    {S' : DScope} {d0 d : DenoteState} {rt rt' : Runtime} {D : List String}
    (hR : SRelEA X A gas cap noAlias sv S' d0 d rt') (hsh : Shape D rt.pushScope.locals rt'.locals)
    (hfr : rt.locals ≠ []) :
    SRelEA X A gas cap noAlias sv (S'.filterC D) d0 d rt'.popScope ∧ Shape [] rt.locals rt'.popScope.locals := by
  obtain ⟨hE, hsh'⟩ := hR.base.popScope hsh (DScope.filterC_le S' D) (DScope.filterC_fresh S' D) hfr
  exact ⟨⟨hE, hR.svOK, noAlias_popScopeN hR.naOK, hR.code256⟩, hsh'⟩

theorem stmtOKN_block {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope}
    {M M' : List MemLinkSpec} {I I' : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {ss : List CStmt} (hmd : ModeOK md rv)
    (h : StmtListOKN X A gas ans keepE cap cap' noAlias sv S M I S' M' I' ft rv md ms ss) :
    StmtOKN X A gas ans keepE cap cap' noAlias sv S M I
      (S'.filterC (declsOfListM ss)) (memFilterC M' (declsOfListM ss)) (intFilterC I' (declsOfListM ss))
      ft rv md ms (.block ss) := by
  intro d0 d rt ⟨hRM, hI⟩
  have hpush : SRelN X A gas cap noAlias sv S M I d0 d rt.pushScope :=
    ⟨⟨⟨hRM.1.base.pushScope, hRM.1.svOK, noAlias_pushScope hRM.1.naOK, hRM.1.code256⟩, hRM.2.pushScope⟩, hI.pushScope⟩
  obtain ⟨r, hev, hOM, hI'⟩ := h d0 d rt.pushScope hpush
  refine ⟨r.mapRuntime Runtime.popScope, stmtEvalsA_block hev, ?_, ?_⟩
  · cases hm : execStmtList X.oracle X.fields d ms with
    | «continue» d' =>
        rw [hm] at hOM
        cases r with
        | normal rt' =>
            have hsh := hOM.1.1.1.2.2
            have hpopS := hOM.1.1.1.2.1.popBlock hsh (DScope.filterC_le S' _) (DScope.filterC_fresh S' _) hRM.1.base.srel.frames
            refine ⟨⟨⟨⟨hOM.1.1.1.1, hpopS.1, hpopS.2⟩, fun hk => ?_⟩, fun hk => ?_⟩, MRel.popScope hOM.2 hsh⟩
            · obtain ⟨hsv, hna, hc⟩ := hOM.1.2 hk
              exact (sRelEA_popBlockN ⟨hOM.1.1.2 hk, hsv, hna, hc⟩ hsh hRM.1.base.srel.frames).1.base
            · obtain ⟨hsv, hna, hc⟩ := hOM.1.2 hk
              have hEA := (sRelEA_popBlockN ⟨hOM.1.1.2 hk, hsv, hna, hc⟩ hsh hRM.1.base.srel.frames).1
              exact ⟨hEA.svOK, hEA.naOK, hEA.code256⟩
        | returned rt' vs =>
            cases md with
            | entry _ => cases hOM.1.1.1
            | callee _ =>
                refine ⟨⟨⟨hOM.1.1.1, fun hk => ?_⟩, fun hk => hOM.1.2 hk⟩, trivial⟩
                have h := hOM.1.1.2 hk; exact ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩
            | calleePtr r' m' lay => exact absurd rfl (hmd r' m' lay)
        | _ => cases hOM.1.1.1
    | stop _ => rw [hm] at hOM; cases r <;> (try cases hOM.1.1.1); exact ⟨hOM.1, trivial⟩
    | revertWithData _ => rw [hm] at hOM; cases r <;> (try cases hOM.1.1.1); exact ⟨hOM.1, trivial⟩
    | «return» _ _ | revert => rw [hm] at hOM; cases r <;> cases hOM.1.1.1
  · cases hm : execStmtList X.oracle X.fields d ms <;> rw [hm] at hOM hI' <;> cases r <;> try exact trivial
    exact IRel.popScope hI' hOM.1.1.1.2.2

theorem stmtOKN_captureVoid {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias sv outs : List String} {S S' : DScope}
    {M M' : List MemLinkSpec} {I I' : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {body : CStmt}
    (h : StmtOKN X A gas ans keepE cap cap' noAlias sv S M I S' M' I' ft false (.callee []) ms body)
    (hD : declsOfM body = []) :
    StmtOKN X A gas ans keepE cap cap' noAlias sv S M I S' M' I' ft false md ms (.captureReturn outs body) := by
  intro d0 d rt hRN
  obtain ⟨r, hev, hOM, hI'⟩ := h d0 d rt hRN
  have hev' : StmtEvalsA ans X.table X.ctx rt (.captureReturn outs body) r := by
    obtain ⟨n, hn⟩ := hev; refine ⟨n + 1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ k =>
        rw [Stmt.eval, runAns_bind, hn k (by omega)]
        cases r with
        | returned _ _ =>
            cases hm' : execStmtList X.oracle X.fields d ms <;> rw [hm'] at hOM
            · exact absurd hOM.1.1.1.1 (by decide)
            all_goals exact absurd hOM.1.1.1 (by simp [OutRel])
        | _ => rfl
  refine ⟨r, hev', ?_, hI'⟩
  cases hm' : execStmtList X.oracle X.fields d ms <;> rw [hm'] at hOM <;> cases r <;> try exact hOM
  · rw [hD] at hOM; exact hOM
  · exact absurd hOM.1.1.1.1 (by decide)
  · cases hOM.1.1.1

/-! ## Signed local statement rules (`intDeclEmpty`, `intDeclAlias`, `intAssignAlias`) -/

private theorem eval_intOptClean {ctx : Context} {rt : Runtime} {l : IntLink} {d : DenoteState}
    {cleanB : Option Nat} (hAt : IntLinkAt d rt l)
    (hcl : match cleanB with | none => True | some b => b = l.bits ∨ b = 256) :
    let e : CExpr := match cleanB with | none => .var l.c | some b => .castOp .intCleanup b (.var l.c)
    Expr.eval ctx rt e = pure (.int (l.val d), rt) := by
  intro e
  have hlu : rt.lookupLocal? l.c = some (.int (l.val d)) := hAt.2.2.2.2.1
  have hsb : rt.lookupStorageBase? l.c = none := by simp [Runtime.lookupStorageBase?, hlu]
  have hderef : rt.derefMemoryValue (.int (l.val d)) = .ok (.int (l.val d)) := rfl
  have hvar : ∀ k, Expr.evalFuel (k + 1) ctx rt (.var l.c) = pure (.int (l.val d), rt) := fun k => by
    simp only [Expr.evalFuel, hsb, hlu, hderef]; rfl
  cases cleanB with
  | none =>
      show Expr.evalFuel (Expr.orderFuel (.var l.c)) ctx rt (.var l.c) = _
      exact hvar _
  | some b =>
      have hc : intCleanup? ctx.checked b (.int (l.val d)) = .ok (.int (l.val d)) := by
        rcases hcl with rfl | rfl
        · by_cases hlt : l.bits < 256
          · exact intCleanup_id_of_signed hAt.1 hlt hAt.2.2.1 hAt.2.2.2.1 (hAt.2.2.2.2.2 hlt)
          · have hle := hAt.2.1; have hEq : l.bits = 256 := by omega
            rw [hEq]; exact intCleanup_256_id hAt.2.2.2.1
        · exact intCleanup_256_id hAt.2.2.2.1
      show (do
        let __discr ← Expr.evalFuel 1 ctx rt (.var l.c)
        let casted ← liftM (intCleanup? ctx.checked b __discr.1)
        pure (casted, __discr.2)) = _
      rw [hvar 0]; simp only [pure, Pure.pure, bind, Bind.bind, EvmCompiler.Simulation.Interaction.pure,
        EvmCompiler.Simulation.Interaction.bind, hc]; rfl

/-- Declare an uninitialized `int256` local `x` (`varDecl .int256 x none`, empty model slice),
    binding `x` to constant `0` in `I`. -/
theorem stmtOKN_intDeclEmpty {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {x : String} (hxS : x ∉ S.cnames) (hxM : x ∉ memCnames M) (hxI : x ∉ intCnames I) :
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M (⟨none, x, 256⟩ :: I) true false md
      [] (.varDecl .int256 x none) := by
  intro d0 d rt ⟨hRM, hI⟩
  set rt' : Runtime := rt.declareLocal x (.int 0)
  have hev : StmtEvalsA ans X.table X.ctx rt (.varDecl .int256 x none) (.normal rt') := by
    refine ⟨1, fun k hk => ?_⟩
    cases k with | zero => omega | succ _ => simp only [Stmt.eval, Ty.defaultValue]; rfl
  have hoth : ∀ c, c ≠ x → rt'.lookupLocal? c = rt.lookupLocal? c := fun c hne =>
    lookup_declare_ne hne
  have hR' := sRelEA_relocal (rt' := rt') hRM.1
    (fun c hc => hoth c (fun e => hxS (e ▸ hc))) rfl (declare_ne_nil _ _ _)
    (noAlias_declare_nonRef (v := .int 0) trivial hRM.1.naOK)
  have hM' : MRel M d rt' := hRM.2.frame (MemFrame.of_eq rfl rfl)
    (fun l hl => hoth l.c (fun e => hxM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) (fun _ _ _ _ => rfl)
  have hI' : IRel (⟨none, x, 256⟩ :: I) d rt' := by
    refine ⟨List.nodup_cons.mpr ⟨hxI, hI.1⟩, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · refine ⟨(by dsimp only; decide), Nat.le_refl _, (by show 256 % 8 = 0; decide), by simp [IntLink.val], ?_,
        fun h => absurd h (Nat.lt_irrefl _)⟩
      simpa [IntLink.val, rt', Runtime.lookupLocal?, Runtime.declareLocal] using
        lookup_declare_self_val rt.locals x (.int 0)
    · exact (hI.frame (fun l' hl'' => hoth l'.c (fun e => hxI (e ▸ List.mem_map.mpr ⟨l', hl'', rfl⟩)))
        (fun _ _ => rfl)).2 l hl'
  refine ⟨.normal rt', hev, ⟨⟨⟨⟨rfl, hR'.base.srel,
    Shape.declare _ List.mem_cons_self hRM.1.base.srel.frames⟩, fun _ => hR'.base⟩,
    fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩, hM'⟩, hI'⟩

/-- Declare a signed `int256` local `x` initialized from existing `y ∈ I` (with optional `intCleanup b`,
    empty model slice). -/
theorem stmtOKN_intDeclAlias {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {x y : String} {ly : IntLink} {cleanB : Option Nat}
    (hly : ly ∈ I) (hlyc : ly.c = y)
    (hcl : match cleanB with | none => True | some b => b = ly.bits ∨ b = 256)
    (hxS : x ∉ S.cnames) (hxM : x ∉ memCnames M) (hxI : x ∉ intCnames I) :
    let e : CExpr := match cleanB with | none => .var y | some b => .castOp .intCleanup b (.var y)
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M ({ ly with c := x } :: I) true false md
      [] (.varDecl .int256 x (some e)) := by
  intro e d0 d rt ⟨hRM, hI⟩
  have hAt := hI.2 ly hly
  have hevE : Expr.eval X.ctx rt e = pure (.int (ly.val d), rt) := by
    subst hlyc; exact eval_intOptClean hAt hcl
  set rt' : Runtime := rt.declareLocal x (.int (ly.val d))
  have hev : StmtEvalsA ans X.table X.ctx rt (.varDecl .int256 x (some e)) (.normal rt') := by
    refine ⟨1, fun k hk => ?_⟩
    cases k with | zero => omega | succ _ =>
      rw [Stmt.eval]; dsimp only; rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hevE]; rfl)]
      simp [Ty.coerceValue?, rt']; rfl
  have hoth : ∀ c, c ≠ x → rt'.lookupLocal? c = rt.lookupLocal? c := fun c hne =>
    lookup_declare_ne hne
  have hR' := sRelEA_relocal (rt' := rt') hRM.1
    (fun c hc => hoth c (fun e' => hxS (e' ▸ hc))) rfl (declare_ne_nil _ _ _)
    (noAlias_declare_nonRef (v := .int _) trivial hRM.1.naOK)
  have hM' : MRel M d rt' := hRM.2.frame (MemFrame.of_eq rfl rfl)
    (fun l hl => hoth l.c (fun e' => hxM (e' ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) (fun _ _ _ _ => rfl)
  have hI' : IRel ({ ly with c := x } :: I) d rt' := by
    refine ⟨List.nodup_cons.mpr ⟨hxI, hI.1⟩, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, lookup_declare_self_val rt.locals x _, hAt.2.2.2.2.2⟩
    · exact (hI.frame (fun l' hl'' => hoth l'.c (fun e' => hxI (e' ▸ List.mem_map.mpr ⟨l', hl'', rfl⟩)))
        (fun _ _ => rfl)).2 l hl'
  refine ⟨.normal rt', hev, ⟨⟨⟨⟨rfl, hR'.base.srel,
    Shape.declare _ List.mem_cons_self hRM.1.base.srel.frames⟩, fun _ => hR'.base⟩,
    fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩, hM'⟩, hI'⟩

private theorem eval_assign_int_var {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {z : String} {v0 v1 : Nat} {e : CExpr}
    (hluZ : rt.lookupLocal? z = some (.int v0))
    (hevE : Expr.eval ctx rt e = pure (.int v1, rt))
    (hnsb : ∀ y, e = .var y → rt.lookupStorageBase? y = none)
    (hnmr : ∀ y, e = .var y → rt.lookupMemoryRef? y = none)
    (hass : rt.assignLocalRaw? z (.int v1) = some rt') :
    StmtEvalsA ans table ctx rt (.assign (.var z) e) (.normal rt') := by
  have hmrZ : rt.lookupMemoryRef? z = none := by simp [Runtime.lookupMemoryRef?, hluZ]
  have hsbZ : rt.lookupStorageBase? z = none := by simp [Runtime.lookupStorageBase?, hluZ]
  have hwants : (LValue.var z).wantsMemoryRefRhs rt = false := by
    simp [LValue.wantsMemoryRefRhs, hmrZ]
  have hres : (LValue.var z).resolveWithRuntime ctx rt = pure (.local z, rt) := by
    simp [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.resolveLValueFuel, hsbZ, hluZ]
  have hwr : ResolvedLValue.write ctx rt (.local z) (.int v1) = .ok rt' := by
    unfold Runtime.assignLocalRaw? at hass
    cases hL : rt.locals.assign? z (.int v1) with
    | none => simp [hL] at hass
    | some L' =>
        simp only [hL, Option.some.injEq] at hass; subst hass
        simp [ResolvedLValue.write, Runtime.assignLocal?, hluZ, Value.coerceLike?, hL]
  refine ⟨1, fun k hk => ?_⟩
  cases k with | zero => omega | succ _ =>
    rw [Stmt.eval]; dsimp only
    cases e with
    | var y =>
        simp only [hmrZ, hnmr y rfl, hwants, Bool.false_eq_true, ↓reduceIte, hnsb y rfl, Option.isSome_none]
        rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hevE]; rfl)]
        dsimp only; rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hres]; rfl)]
        simp [hwr]; rfl
    | castOp ck b a =>
        simp only [hwants, Bool.false_eq_true, ↓reduceIte]
        rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hevE]; rfl)]
        dsimp only; rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hres]; rfl)]
        simp [hwr]; rfl
    | _ =>
        simp only [hwants, Bool.false_eq_true, ↓reduceIte]
        rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hevE]; rfl)]
        dsimp only; rw [runAns_bind, runAns_caught_ok ans _ _ (by rw [hres]; rfl)]
        simp [hwr]; rfl

/-- Assign a signed `int256` local `z ∈ I` from existing `y ∈ I` (with optional `intCleanup b`,
    empty model slice); covers both `intAssignAlias` (`z ≠ y`) and `intCleanupSelf` (`z = y`). -/
theorem stmtOKN_intAssignAlias {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {z y : String} {lz ly : IntLink} {cleanB : Option Nat}
    (hlz : lz ∈ I) (hlzc : lz.c = z) (hly : ly ∈ I) (hlyc : ly.c = y)
    (hcl : match cleanB with | none => True | some b => b = ly.bits ∨ b = 256)
    (hzS : z ∉ S.cnames) (hzM : z ∉ memCnames M) :
    let e : CExpr := match cleanB with | none => .var y | some b => .castOp .intCleanup b (.var y)
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M (intReplace I z { ly with c := z }) true false md
      [] (.assign (.var z) e) := by
  intro e d0 d rt ⟨hRM, hI⟩
  have hAtY := hI.2 ly hly; have hAtZ := hI.2 lz hlz
  have hevE : Expr.eval X.ctx rt e = pure (.int (ly.val d), rt) := by
    subst hlyc; exact eval_intOptClean hAtY hcl
  have hluZ : rt.lookupLocal? z = some (.int (lz.val d)) := hlzc ▸ hAtZ.2.2.2.2.1
  have hluY : rt.lookupLocal? y = some (.int (ly.val d)) := hlyc ▸ hAtY.2.2.2.2.1
  obtain ⟨rt', hass, hluz, hluo, hst, hmem, hnx, hsh⟩ := assignLocalRaw_of_lookup (w := .int (ly.val d)) hluZ
  have hne : rt'.locals ≠ [] := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i hL'; exact assign_ne_nil hL'
  have hna' : NoStorageAliasIn (fun w => noAlias.contains w = true) rt'.locals := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i hL'; exact noAlias_assign_nonRef (v := .int _) trivial hL' hRM.1.naOK
  have hev : StmtEvalsA ans X.table X.ctx rt (.assign (.var z) e) (.normal rt') :=
    eval_assign_int_var hluZ hevE
      (fun w hw => by dsimp only [e] at hw; cases cleanB <;> cases hw; simp [Runtime.lookupStorageBase?, hluY])
      (fun w hw => by dsimp only [e] at hw; cases cleanB <;> cases hw; simp [Runtime.lookupMemoryRef?, hluY]) hass
  have hR' := sRelEA_relocal hRM.1 (fun c hc => hluo c (fun e' => hzS (e' ▸ hc))) hst hne hna'
  have hM' : MRel M d rt' := hRM.2.frame ⟨hnx ▸ Nat.le_refl _, fun id _ => by simp [Runtime.loadMemory?, hmem]⟩
    (fun l hl => hluo l.c (fun e' => hzM (e' ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) (fun _ _ _ _ => rfl)
  have hmapC : (intReplace I z { ly with c := z }).map (·.c) = I.map (·.c) := by
    rw [intReplace, List.map_map]; apply List.map_congr_left; intro a _
    simp only [Function.comp_apply]; split
    · rename_i he; exact (beq_iff_eq.mp he).symm
    · rfl
  have hI' : IRel (intReplace I z { ly with c := z }) d rt' := by
    refine ⟨hmapC ▸ hI.1, fun l hl => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    split
    · exact ⟨hAtY.1, hAtY.2.1, hAtY.2.2.1, hAtY.2.2.2.1, hluz, hAtY.2.2.2.2.2⟩
    · rename_i hneZ; have hac : a.c ≠ z := fun e' => hneZ (beq_iff_eq.mpr e')
      have hAa := hI.2 a ha
      exact ⟨hAa.1, hAa.2.1, hAa.2.2.1, hAa.2.2.2.1, (hluo a.c hac).trans hAa.2.2.2.2.1, hAa.2.2.2.2.2⟩
  refine ⟨.normal rt', hev, ⟨⟨⟨⟨rfl, hR'.base.srel, hsh⟩, fun _ => hR'.base⟩,
    fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩, hM'⟩, hI'⟩

end VscExt
