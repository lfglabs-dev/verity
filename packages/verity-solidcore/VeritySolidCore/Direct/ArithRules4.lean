import VeritySolidCore.Direct.ArithRules3
import VeritySolidCore.Direct.CoreArith2

/-!
# Direct rules: wrapping arithmetic, exponentiation, shifts

The operators that are pure on both sides, each one `BinSpec` (so they compose through
`exprOK_binary` with the evaluation-order side condition):

* inside `unchecked`: `+`, `-`, `*` (the model's `Uint256` ring operations against SolidCore's
  wrapping `addWord`/`subWord`/`mulWord`), and `**` (the model's reserved `exp` builtin,
  `externalCall builtinExpName [b, e]`, against SolidCore's `natPowMod`); these require the
  SolidCore context to be unchecked (`X.ctx.checked = false`);
* in any mode: `<<` and `>>` by any amount (the model's `shl(s, v)`/`shr(s, v)` against the EVM
  shifts; zero from 256 on, on both sides).

Plus the unchecked narrow cleanup: SolidCore's `uintCleanup n` in unchecked mode truncates,
against the model's mask `x & (2^n - 1)` (`exprOK_cleanupWrap`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## The model's word operations on in-range operands -/

theorem u256_ofNat_val {a : Nat} (ha : a < 2 ^ 256) : (Verity.Core.Uint256.ofNat a).val = a :=
  Nat.mod_eq_of_lt ha

theorem u256_ofNat_val' (a : Nat) : (Verity.Core.Uint256.ofNat a).val = a % 2 ^ 256 := rfl

theorem u256_add_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = (a + b) % 2 ^ 256 :=
  uint256_add_val ha hb

theorem u256_mul_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a * Verity.Core.Uint256.ofNat b).val = a * b % 2 ^ 256 := by
  show (Verity.Core.Uint256.ofNat (_ * _)).val = _
  rw [u256_ofNat_val ha, u256_ofNat_val hb]; rfl

theorem u256_sub_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a - Verity.Core.Uint256.ofNat b).val = (2 ^ 256 - b + a) % 2 ^ 256 := by
  show (Verity.Core.Uint256.sub _ _).val = _
  unfold Verity.Core.Uint256.sub
  rw [u256_ofNat_val ha, u256_ofNat_val hb]
  split
  · rename_i h
    rw [u256_ofNat_val' , Nat.mod_eq_of_lt (by omega),
      show 2 ^ 256 - b + a = (a - b) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    rw [u256_ofNat_val', show Verity.Core.Uint256.modulus = 2 ^ 256 from rfl,
      show 2 ^ 256 - b + a = 2 ^ 256 - (b - a) by omega]

theorem u256_pow_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.powEff (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val =
      a ^ b % 2 ^ 256 := by
  rw [Verity.Core.Uint256.powEff_eq_pow]
  show (Verity.Core.Uint256.ofNat (_ ^ _)).val = _
  rw [u256_ofNat_val ha, u256_ofNat_val hb]; rfl

theorem u256_shl_val {s v : Nat} (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    (Verity.Core.Uint256.shl (Verity.Core.Uint256.ofNat s) (Verity.Core.Uint256.ofNat v)).val =
      v * 2 ^ s % 2 ^ 256 := by
  show (Verity.Core.Uint256.ofNat (_ <<< _)).val = _
  rw [u256_ofNat_val hs, u256_ofNat_val hv, Nat.shiftLeft_eq]; rfl

theorem u256_shr_val {s v : Nat} (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    (Verity.Core.Uint256.shr (Verity.Core.Uint256.ofNat s) (Verity.Core.Uint256.ofNat v)).val =
      v / 2 ^ s := by
  show (Verity.Core.Uint256.ofNat (_ >>> _)).val = _
  rw [u256_ofNat_val hs, u256_ofNat_val hv, Nat.shiftRight_eq_div_pow, u256_ofNat_val' ,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

/-! ## The operators -/

/-- The operators that are pure on both sides. `uadd`, `usub`, `umul`, `uexp` wrap (unchecked
    mode only); `shl`, `shr` are mode-independent. -/
inductive ArK where
  | uadd | usub | umul | uexp | shl | shr
  deriving Repr, DecidableEq

/-- The model expression (the shifts take the amount first). -/
def ArK.mk : ArK → MExpr → MExpr → MExpr
  | .uadd => .add | .usub => .sub | .umul => .mul
  | .uexp => fun a b => .externalCall builtinExpName [a, b]
  | .shl => fun a b => .shl b a
  | .shr => fun a b => .shr b a

def ArK.op : ArK → BinaryOp
  | .uadd => .add | .usub => .sub | .umul => .mul | .uexp => .exp | .shl => .shl | .shr => .shr

def ArK.isOp : ArK → BinaryOp → Bool
  | .uadd, .add | .usub, .sub | .umul, .mul | .uexp, .exp | .shl, .shl | .shr, .shr => true
  | _, _ => false

theorem ArK.isOp_eq {k : ArK} {op : BinaryOp} (h : k.isOp op = true) : op = k.op := by
  cases k <;> cases op <;> simp_all [ArK.isOp, ArK.op]

/-- The operator wraps: valid in unchecked mode only. -/
def ArK.wraps : ArK → Bool
  | .shl | .shr => false
  | _ => true

/-- The model's operator, on any naturals. -/
def ArK.mf : ArK → Nat → Nat → Nat
  | .uadd, a, b => (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val
  | .usub, a, b => (Verity.Core.Uint256.ofNat a - Verity.Core.Uint256.ofNat b).val
  | .umul, a, b => (Verity.Core.Uint256.ofNat a * Verity.Core.Uint256.ofNat b).val
  | .uexp, a, b =>
      (Verity.Core.Uint256.powEff (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val
  | .shl, a, b => (Verity.Core.Uint256.shl (Verity.Core.Uint256.ofNat b)
      (Verity.Core.Uint256.ofNat a)).val
  | .shr, a, b => (Verity.Core.Uint256.shr (Verity.Core.Uint256.ofNat b)
      (Verity.Core.Uint256.ofNat a)).val

/-- The result width: a word, or the shifted value's width for `>>`. -/
def ArK.bo : ArK → Nat → Nat
  | .shr, bl => bl
  | _, _ => 256

theorem ArK.eval (k : ArK) {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (k.mk a b) = some (k.mf va vb) := by
  cases k <;> (simp only [ArK.mk, ArK.mf]; unfold Denote.evalExpr; simp only [ha, hb]; rfl)

/-- SolidCore's result is the model's, on words. -/
theorem ArK.core (k : ArK) {checked : Bool} (hc : k.wraps = true → checked = false) {a b : Nat}
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked k.op (Value.word a) (Value.word b) = .ok (Value.word (k.mf a b)) := by
  cases k
  · rw [hc rfl]; simp only [ArK.op, ArK.mf, u256_add_val ha hb]
    exact binaryApply_add_word_unchecked ha hb
  · rw [hc rfl]; simp only [ArK.op, ArK.mf, u256_sub_val ha hb]; exact binaryApply_sub_wrap ha hb
  · rw [hc rfl]; simp only [ArK.op, ArK.mf, u256_mul_val ha hb]; exact binaryApply_mul_wrap ha hb
  · rw [hc rfl]; simp only [ArK.op, ArK.mf, u256_pow_val ha hb]; exact binaryApply_exp_wrap ha hb
  · simp only [ArK.op, ArK.mf, u256_shl_val hb ha]; exact binaryApply_shl ha hb
  · simp only [ArK.op, ArK.mf, u256_shr_val hb ha]; exact binaryApply_shr ha hb

theorem ArK.range (k : ArK) {bl br : Nat} (hl : bl ≤ 256) {a b : Nat} (ha : a < 2 ^ bl)
    (hb : b < 2 ^ br) (hr : br ≤ 256) : k.mf a b < 2 ^ k.bo bl := by
  have ha' := pow_mono_lt ha hl
  have hb' := pow_mono_lt hb hr
  cases k
  · exact (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).isLt
  · exact (Verity.Core.Uint256.ofNat a - Verity.Core.Uint256.ofNat b).isLt
  · exact (Verity.Core.Uint256.ofNat a * Verity.Core.Uint256.ofNat b).isLt
  · exact (Verity.Core.Uint256.powEff _ _).isLt
  · exact (Verity.Core.Uint256.shl _ _).isLt
  · simp only [ArK.mf, ArK.bo, u256_shr_val hb' ha']
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha

theorem ArK.spec (k : ArK) {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256)
    (hc : k.wraps = true → X.ctx.checked = false) :
    BinSpec X k.mk k.op bl br (k.bo bl) k.mf where
  noAnd := by cases k <;> nofun
  noOr := by cases k <;> nofun
  model _ _ _ _ _ ha hb := k.eval ha hb
  core va vb ha hb := k.core hc (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range va vb ha hb := k.range hl ha hb hr

/-! ## Unchecked narrow cleanup -/

theorem exprEvals_uintCleanup_unchecked {ctx : Context} {rt rt' : Runtime} {e : CExpr}
    {v : Nat} {n : Nat} (hc : ctx.checked = false) (h0 : 0 < n) (hn : n ≤ 256)
    (hv : v < 2 ^ 256) (h : ExprEvals ctx rt e (Value.word v) rt') :
    ExprEvals ctx rt (Expr.castOp CastKind.uintCleanup n e) (Value.word (v % 2 ^ n)) rt' := by
  refine exprEvals_uintCleanup h ?_
  rw [hc]; exact uintCleanup_unchecked h0 hn hv

/-- **Unchecked `uintN` cleanup** (a narrow wrapping result) against the model's mask. -/
theorem exprOK_cleanupWrap {pre : List MStmt} {e : MExpr} {ce : CExpr} {b n : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (h0 : 0 < n) (hn : n ≤ 256) (hb : b ≤ 256)
    (hc : X.ctx.checked = false) :
    ExprOK X S pre (.bitAnd e (.literal (2 ^ n - 1))) (.castOp CastKind.uintCleanup n ce) n nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hv256 : v < 2 ^ 256 := pow_mono_lt hvb hb
    have hm : 2 ^ n - 1 < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) hn)
    refine Or.inl ⟨d', hx, hR', v % 2 ^ n, ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
      exprEvals_uintCleanup_unchecked hc h0 hn hv256 hce⟩
    rw [eval_bitAnd hv (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hv256 hm,
      Nat.and_two_pow_sub_one_eq_mod]
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_castOp hrev, hrel⟩

/-! ## Bitwise NOT (`~x`) -/

theorem uint256_not_val {v : Nat} (hv : v < 2 ^ 256) :
    (Verity.Core.Uint256.not (Verity.Core.Uint256.ofNat v)).val = (2 ^ 256 - 1) - v := by
  show (Verity.Core.Uint256.ofNat (Verity.Core.MAX_UINT256 -
    (Verity.Core.Uint256.ofNat v).val)).val = _
  rw [u256_ofNat_val hv]
  have hm : Verity.Core.MAX_UINT256 = 2 ^ 256 - 1 := rfl
  rw [hm, u256_ofNat_val (by omega)]

theorem notWord_eq {a : Nat} (ha : a < 2 ^ 256) :
    SolidCore.Solidity.Shared.notWord a = 2 ^ 256 - 1 - a := by
  have hmax : 2 ^ 256 - 1 < 2 ^ 256 := by decide
  have h : SolidCore.Solidity.Shared.notWord a =
      SolidCore.Solidity.Shared.subWord (2 ^ 256 - 1) a := by
    simp only [SolidCore.Solidity.Shared.notWord, SolidCore.Solidity.Shared.subWord,
      SolidCore.Solidity.Shared.liftEvmUnary, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.toEvmWord, norm_of_lt hmax, EvmYul.UInt256.lnot]
    rfl
  rw [h, subWord_wrap hmax ha, show 2 ^ 256 - a + (2 ^ 256 - 1) = (2 ^ 256 - 1 - a) + 2 ^ 256 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem exprEvals_unaryBitNot {ctx : Context} {rt : Runtime} {e : CExpr} {w : Word}
    (he : ExprEvals ctx rt e (Value.word w) rt) (hw : w < 2 ^ 256) :
    ExprEvals ctx rt (.unary .bitNot e) (Value.word ((2 ^ 256 - 1) - w)) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, he g (by simp [Expr.orderFuel] at hf; omega)]
  simp [UnaryOp.apply, notWord_eq hw, solidcore_simps]

theorem exprReverts_unaryBitNot {ctx : Context} {rt : Runtime} {e : CExpr} {rd : RevertData}
    (he : ExprReverts ctx rt e rd) : ExprReverts ctx rt (.unary .bitNot e) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, he g (by simp [Expr.orderFuel] at hf; omega)]; rfl

/-- **`~e`** (256-bit bitwise complement) on both sides. -/
theorem exprOK_bitNot {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hb : b ≤ 256) :
    ExprOK X S pre (.bitNot e) (.unary .bitNot ce) 256 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hv256 : v < 2 ^ 256 := pow_mono_lt hvb hb
    refine Or.inl ⟨d', hx, hR', (2 ^ 256 - 1) - v, ?_, by omega,
      exprEvals_unaryBitNot hce hv256⟩
    rw [eval_bitNot hv, uint256_not_val hv256]
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_unaryBitNot hrev, hrel⟩

/-! ## General ternary (`c ? a : b`) against `let t := 0; ite c [pa; t := ea] [pb; t := eb]` -/

theorem exprEvals_ternary {ctx : Context} {rt : Runtime} {c a b : CExpr} {vc : Word} {v : Value}
    (hc : ExprEvals ctx rt c (Value.word vc) rt) (hvc : vc < 2 ^ 256)
    (hb : ExprEvals ctx rt (if vc = 0 then b else a) v rt) :
    ExprEvals ctx rt (Expr.ternary c a b) v rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, hc g (by simp [Expr.orderFuel] at hf; omega)]
  by_cases h0 : vc = 0
  · subst h0; simp only [ite_true] at hb
    simp [hb g (by simp [Expr.orderFuel] at hf; omega), normWord_of_lt hvc,
      expectWord_of_lt hvc, wordTruthy_of_lt hvc, solidcore_simps]
  · simp only [if_neg h0] at hb
    simp [hb g (by simp [Expr.orderFuel] at hf; omega), normWord_of_lt hvc,
      expectWord_of_lt hvc, wordTruthy_of_lt hvc, h0, solidcore_simps]

theorem exprReverts_ternary_cond {ctx : Context} {rt : Runtime} {c a b : CExpr} {rd : RevertData}
    (hc : ExprReverts ctx rt c rd) : ExprReverts ctx rt (Expr.ternary c a b) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, hc g (by simp [Expr.orderFuel] at hf; omega)]; rfl

theorem exprReverts_ternary_branch {ctx : Context} {rt : Runtime} {c a b : CExpr} {vc : Word}
    {rd : RevertData} (hc : ExprEvals ctx rt c (Value.word vc) rt) (hvc : vc < 2 ^ 256)
    (hb : ExprReverts ctx rt (if vc = 0 then b else a) rd) :
    ExprReverts ctx rt (Expr.ternary c a b) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, hc g (by simp [Expr.orderFuel] at hf; omega)]
  by_cases h0 : vc = 0
  · subst h0; simp only [ite_true] at hb
    simp [hb g (by simp [Expr.orderFuel] at hf; omega), normWord_of_lt hvc,
      expectWord_of_lt hvc, wordTruthy_of_lt hvc, solidcore_simps]
  · simp only [if_neg h0] at hb
    simp [hb g (by simp [Expr.orderFuel] at hf; omega), normWord_of_lt hvc,
      expectWord_of_lt hvc, wordTruthy_of_lt hvc, h0, solidcore_simps]

theorem exprOK_ternary_branch {rt : Runtime} {t : String} {p : List MStmt} {e : MExpr}
    {c a b ce : CExpr} {vc bits b0 : Nat} {nb : Bool}
    (hcc : ExprEvals X.ctx rt c (Value.word vc) rt) (hvc : vc < 2 ^ 256)
    (hce_eq : ce = if vc = 0 then b else a) (hbb : b0 ≤ bits) (ht : t ∉ S.mnames)
    (hbr : ExprOK X S p e ce b0 nb) {d0 d : DenoteState} (hR : SRel X S d0 d rt) :
    (∃ d', execStmtList X.oracle X.fields d (p ++ [.assignVar t e]) = .continue d' ∧
      SRel X S d0 d' rt ∧ ∃ v, evalExpr X.oracle X.fields d' (.localVar t) = some v ∧
      v < 2 ^ bits ∧ ExprEvals X.ctx rt (.ternary c a b) (Value.word v) rt) ∨
    (nb = false ∧ ∃ bytes rd,
      execStmtList X.oracle X.fields d (p ++ [.assignVar t e]) = .revertWithData bytes ∧
      ExprReverts X.ctx rt (.ternary c a b) rd ∧ RevertAgrees X.P bytes rd) := by
  rcases hbr d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hcv⟩ | ⟨hn, bytes, rd, hx, hrev, hrel⟩
  · refine Or.inl ⟨_, ?_, hR'.bind v ht, v, by rw [eval_localVar, lookupValue_bindValue_eq],
      pow_mono_lt hvb hbb, exprEvals_ternary hcc hvc (hce_eq ▸ hcv)⟩
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_assignVar hv]
  · exact Or.inr ⟨hn, bytes, rd, execStmtList_append_revertWithData _ hx,
      exprReverts_ternary_branch hcc hvc (hce_eq ▸ hrev), hrel⟩

/-- **`c ? a : b`** against `pc ++ [let t := 0, ite ec (pa ++ [t := ea]) (pb ++ [t := eb])]`. -/
theorem exprOK_ternary {pc pa pb : List MStmt} {t : String} {ec ea eb : MExpr} {cc ca cb : CExpr}
    {bc ba bb : Nat} {nc na nb : Bool}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (ha : ExprOK X S pa ea ca ba na) (hb : ExprOK X S pb eb cb bb nb)
    (ht : t ∉ S.mnames)
    (hec : Compiler.Proofs.SolidityImport.SolAST.CertChecker.exprOnlyEnvAndUnwrittenLocals [t] ec = true) :
    ExprOK X S (pc ++ [.letVar t (.literal 0),
        .ite ec (pa ++ [.assignVar t ea]) (pb ++ [.assignVar t eb])])
      (.localVar t) (.ternary cc ca cb) (max ba bb) (nc && na && nb) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx1, hR1, vc, hvc, hvcb, hcc⟩ | ⟨hn, bytes, rd, hx1, hrev, hrel⟩
  · have hvc256 := pow_mono_lt hvcb hbc
    have hR2 : SRel X S d0 { d1 with bindings := bindValue d1.bindings t (wordNormalize 0) } rt :=
      hR1.bind _ ht
    have hec2 : Denote.evalExpr X.oracle X.fields
        { d1 with bindings := bindValue d1.bindings t (wordNormalize 0) } ec = some vc := by
      have hx_let : execStmtList X.oracle X.fields d1 [.letVar t (.literal 0)] =
          .continue { d1 with bindings := bindValue d1.bindings t (wordNormalize 0) } := by
        rw [execStmtList_singleton, exec_letVar (eval_literal 0)]
      exact (eval_stable hR1 hR2 hx_let (by simpa using hec)).trans hvc
    have hstep : execStmtList X.oracle X.fields d
        (pc ++ [.letVar t (.literal 0),
          .ite ec (pa ++ [.assignVar t ea]) (pb ++ [.assignVar t eb])]) =
        execStmtList X.oracle X.fields
          { d1 with bindings := bindValue d1.bindings t (wordNormalize 0) }
          (if vc != 0 then pa ++ [.assignVar t ea] else pb ++ [.assignVar t eb]) := by
      rw [execStmtList_append_continue _ hx1, execStmtList_cons, exec_letVar (eval_literal 0)]
      dsimp only
      rw [execStmtList_singleton, exec_ite hec2]
      split <;> rfl
    rw [hstep]
    by_cases h0 : vc = 0
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rcases exprOK_ternary_branch (a := ca) (b := cb) hcc hvc256 (by simp [h0])
          (Nat.le_max_right ba bb) ht hb hR2
        with h1 | ⟨hn2, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by cases nc <;> cases na <;> cases nb <;> simp_all, h2⟩
    · have hne : (vc != 0) = true := bne_iff_ne.mpr h0
      simp only [hne, ↓reduceIte]
      rcases exprOK_ternary_branch (a := ca) (b := cb) hcc hvc256 (by simp [h0])
          (Nat.le_max_left ba bb) ht ha hR2
        with h1 | ⟨hn2, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by cases nc <;> cases na <;> cases nb <;> simp_all, h2⟩
  · exact Or.inr ⟨by rw [hn]; rfl, bytes, rd, execStmtList_append_revertWithData _ hx1,
      exprReverts_ternary_cond hrev, hrel⟩

end VeritySolidCore.Direct
