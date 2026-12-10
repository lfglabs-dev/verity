-- Generic library content. See README.md, section W2.
import VscExt.MulP
import VeritySolidCore.Direct.CertStmtSound
import VeritySolidCore.Direct.D15b.Cert2Sound

/-!
# W2 checker: expression certificates with checked `*` (`VscExt.CertMul`)

`EX` extends the library's expression certificates (`ECert`, checked by `chkExpr`):

* `lib c`: a library certificate. Its `nr` flag gives mode `0` (never reverts) or `2` (any revert);
* `cleanup c`: `uintCleanup n` around a value below `2 ^ n`;
* `mul nl cl cr`: checked uint256 `*` (model `mulTail`), operands by `cl` / `cr`;
* `mulN n nl dbl cl cr`: checked `uintN` `*` (model `mulNTail n`, one or two cleanup casts);
* `letT c`: a model temporary `let t := e` copying the value (as the library's `letT`);
* `sub nl cl cr`: checked uint256 `-` (model `checkedSubTail`), so that a `*` operand may be a
  checked difference (also failing with `Panic(0x11)`).

`chkEX` returns `(bits, mode)` (`ExprOKM`). For `*`, the operand modes combine by `mulMode`, which
encodes the **operand-order side condition**. The left-to-right model and the right-to-left
SolidCore agree on the observed failure iff at most one operand is effectful (mode `2` beside a
mode `0`), or both operands can only fail with the same `Panic(0x11)` (modes `≤ 1`).

`stmtOKStep_declBindX` lifts `T x = e;` (model `pre ++ [letVar m e]`) to the step judgment used by
the byte-level lift `stmtOKStep_to_AE`. That lift needs no `stateEnvSafeCStmtE`, so it also
covers expressions with `Expr.ternary` / `Expr.env` leaves.
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.D15b

open private unMulNTail_sound unCheckedSubTail2_sound from VeritySolidCore.Direct.D15b.Cert2Sound

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Mode lemmas -/

theorem exprOKM_cleanup {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits n m : Nat}
    (h : ExprOKM X S pre e ce bits m) (h0 : 0 < n) (hn : n ≤ 256) (hb : bits ≤ n) :
    ExprOKM X S pre e (Expr.castOp CastKind.uintCleanup n ce) bits m := by
  match m with
  | 0 => exact exprOK_cleanup h h0 hn hb
  | 1 => exact exprOKP_cleanup h h0 hn hb
  | _ + 2 => exact exprOK_cleanup h h0 hn hb

theorem exprOKM_let {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits m : Nat} {t : String}
    (h : ExprOKM X S pre e ce bits m) (ht : t ∉ S.mnames) :
    ExprOKM X S (pre ++ [.letVar t e]) (.localVar t) ce bits m := by
  match m with
  | 0 => exact exprOK_let h ht
  | 1 => exact exprOKP_let h ht
  | _ + 2 => exact exprOK_let h ht

/-! ## The certificate language -/

/-- Expression certificates with checked `*` over effectful operands. -/
inductive EX where
  | lib (c : ECert)
  | cleanup (c : EX)
  | mul (nl : Nat) (cl cr : EX)
  | mulN (n nl : Nat) (dbl : Bool) (cl cr : EX)
  | sub (nl : Nat) (cl cr : EX)
  | letT (c : EX)
  deriving Repr

/-- `l * r` (SolidCore). -/
def unMulC : CExpr → Option (CExpr × CExpr)
  | .binary .mul a b => some (a, b)
  | _ => none

theorem unMulC_eq {ce a b : CExpr} (h : unMulC ce = some (a, b)) : ce = .binary .mul a b := by
  unfold unMulC at h; split at h <;> simp_all

/-- `l - r` (SolidCore). -/
def unSubC : CExpr → Option (CExpr × CExpr)
  | .binary .sub a b => some (a, b)
  | _ => none

theorem unSubC_eq {ce a b : CExpr} (h : unSubC ce = some (a, b)) : ce = .binary .sub a b := by
  unfold unSubC at h; split at h <;> simp_all

/-- `cleanN n dbl (l * r)` (SolidCore). -/
def unCleanN (n : Nat) (dbl : Bool) (ce : CExpr) : Option (CExpr × CExpr) := do
  let (n1, x) ← CV.cleanup? ce
  if n1 != n then none else
  if dbl then
    let (n2, y) ← CV.cleanup? x
    if n2 != n then none else unMulC y
  else unMulC x

theorem unCleanN_eq {n : Nat} {dbl : Bool} {ce a b : CExpr} (h : unCleanN n dbl ce = some (a, b)) :
    ce = cleanN n dbl (.binary .mul a b) := by
  simp only [unCleanN, obind_eq_some] at h
  obtain ⟨⟨n1, x⟩, h1, hr⟩ := h
  rw [CV.cleanup?_eq h1]
  split at hr; · cases hr
  rename_i hn1; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hn1; subst hn1
  cases dbl
  · simp only [Bool.false_eq_true, if_false] at hr
    try dsimp only at hr
    rw [unMulC_eq hr]; rfl
  · simp only [if_true, obind_eq_some] at hr
    obtain ⟨⟨n2, y⟩, h2, hr⟩ := hr
    split at hr; · cases hr
    rename_i hn2; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hn2; subst hn2
    dsimp only at hr
    rw [CV.cleanup?_eq h2, unMulC_eq hr]; rfl

/-- Side conditions of a checked-`*` node (as the library's `.tail` case). -/
def mulSide (st : DStatic) (S : DScope) (body : List MStmt) (nl : Nat) (t : String)
    (el er : MExpr) (bl br : Nat) : Bool :=
  decide (bl ≤ 256) && decide (br ≤ 256) &&
    exprOnlyEnvAndUnwrittenLocals (asgL (body.drop nl)) el && !(S.mnames.contains t) &&
    exprOnlyEnvAndUnwrittenLocals [t] el && exprOnlyEnvAndUnwrittenLocals [t] er && st.checked

theorem mulSide_sound {st : DStatic} {A : DAssume} (hX : Conforms X st A) {body : List MStmt}
    {nl : Nat} {t : String} {el er : MExpr} {bl br : Nat}
    (h : mulSide st S body nl t el er bl br = true) :
    bl ≤ 256 ∧ br ≤ 256 ∧
      exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars (body.drop nl)) el = true ∧
      t ∉ S.mnames ∧ exprOnlyEnvAndUnwrittenLocals [t] el = true ∧
      exprOnlyEnvAndUnwrittenLocals [t] er = true ∧ X.ctx.checked = true := by
  simp only [mulSide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hbl, hbr⟩, hst⟩, ht⟩, hsl⟩, hsr⟩, hchk⟩ := h
  exact ⟨hbl, hbr, asgL_eq _ ▸ hst, not_mem_of_false ht, hsl, hsr, hX.chkT hchk⟩

/-- **The W2 expression checker**: `(bits, mode)`. -/
def chkEX (st : DStatic) (A : DAssume) (S : DScope) :
    EX → List MStmt → MExpr → CExpr → Option (Nat × Nat)
  | .lib c, pre, e, ce => (chkExpr st A S c pre e ce).map fun r => (r.1, if r.2 then 0 else 2)
  | .cleanup c, pre, e, ce => do
      let (n, ce') ← CV.cleanup? ce
      let (b, m) ← chkEX st A S c pre e ce'
      if decide (0 < n) && decide (n ≤ 256) && decide (b ≤ n) then some (b, m) else none
  | .mul nl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (el, er) ← unMulTail t (pre.drop (pre.length - 2))
      let (a, b) ← unMulC ce
      let body := pre.take (pre.length - 2)
      let (bl, ml) ← chkEX st A S cl (body.take nl) el a
      let (br, mr) ← chkEX st A S cr (body.drop nl) er b
      let m ← mulMode ml mr
      if mulSide st S body nl t el er bl br then some (256, m) else none
  | .mulN n nl dbl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (t', el, er) ← unMulNTail? n (pre.drop (pre.length - 2))
      let (a, b) ← unCleanN n dbl ce
      let body := pre.take (pre.length - 2)
      let (bl, ml) ← chkEX st A S cl (body.take nl) el a
      let (br, mr) ← chkEX st A S cr (body.drop nl) er b
      let m ← mulMode ml mr
      if t' == t && decide (0 < n) && decide (n < 256) && mulSide st S body nl t el er bl br then
        some (n, m)
      else none
  | .letT c, pre, e, ce => do
      let t ← MV.lvar? e
      let last ← pre.getLast?
      let (t', e') ← MSV.letVar? last
      let (b, m) ← chkEX st A S c pre.dropLast e' ce
      if t == t' && !(S.mnames.contains t) then some (b, m) else none
  | .sub nl cl cr, pre, e, ce => do
      let t ← MV.lvar? e
      let (el, er) ← unCheckedSubTail2 t (pre.drop (pre.length - 2))
      let (a, b) ← unSubC ce
      let body := pre.take (pre.length - 2)
      let (bl, ml) ← chkEX st A S cl (body.take nl) el a
      let (br, mr) ← chkEX st A S cr (body.drop nl) er b
      let m ← mulMode ml mr
      if mulSide st S body nl t el er bl br then some (bl, m) else none

theorem pre_split_tail {pre tail : List MStmt} (nl : Nat)
    (h : pre.drop (pre.length - 2) = tail) :
    pre = ((pre.take (pre.length - 2)).take nl ++ (pre.take (pre.length - 2)).drop nl) ++ tail := by
  rw [List.take_append_drop, ← h, List.take_append_drop]

/-- **W2 soundness** of the expression checker. -/
theorem chkEX_sound {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    ∀ (c : EX) {pre : List MStmt} {e : MExpr} {ce : CExpr} {b m : Nat},
      chkEX st A S c pre e ce = some (b, m) → ExprOKM X S pre e ce b m
  | .lib c, pre, e, ce, b, m, h => by
      simp only [chkEX, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', nr⟩, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact exprOKM_any (chkExpr_sound hX c hc)
  | .cleanup c, pre, e, ce, b, m, h => by
      simp only [chkEX, obind_eq_some] at h
      obtain ⟨⟨n, ce'⟩, hcl, ⟨b', m'⟩, hc, hr⟩ := h
      split at hr; swap; · cases hr
      rename_i hcond; cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [CV.cleanup?_eq hcl]
      exact exprOKM_cleanup (chkEX_sound hX c hc) hcond.1.1 hcond.1.2 hcond.2
  | .mul nl cl cr, pre, e, ce, b, m, h => by
      simp only [chkEX, obind_eq_some] at h
      obtain ⟨t, ht, ⟨el, er⟩, htl, ⟨a, b'⟩, hab, ⟨bl, ml⟩, h1, ⟨br, mr⟩, h2, m', hm, hr⟩ := h
      split at hr; swap; · cases hr
      rename_i hc; cases hr
      obtain ⟨hbl, hbr, hst, ht', hsl, hsr, hchk⟩ := mulSide_sound hX hc
      rw [pre_split_tail nl (unMulTail_eq htl), MV.lvar?_eq ht, unMulC_eq hab]
      exact exprOKM_tail (cnode_binary nofun nofun) (tailOKP_mul hbl hbr ht' hsl hsr hchk)
        (chkEX_sound hX cl h1) (chkEX_sound hX cr h2) hm hst
  | .mulN n nl dbl cl cr, pre, e, ce, b, m, h => by
      simp only [chkEX, obind_eq_some] at h
      obtain ⟨t, ht, ⟨t', el, er⟩, htl, ⟨a, b'⟩, hab, ⟨bl, ml⟩, h1, ⟨br, mr⟩, h2, m', hm, hr⟩ := h
      split at hr; swap; · cases hr
      rename_i hc; cases hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hn0⟩, hn⟩, hside⟩ := hc
      obtain ⟨hbl, hbr, hst, ht', hsl, hsr, hchk⟩ := mulSide_sound hX hside
      rw [pre_split_tail nl (unMulNTail_sound htl), MV.lvar?_eq ht, unCleanN_eq hab]
      exact exprOKM_tail (cnode_cleanN n dbl) (tailOKP_mulN dbl hchk hn0 hn hbl hbr ht' hsl hsr)
        (chkEX_sound hX cl h1) (chkEX_sound hX cr h2) hm hst
  | .letT c, pre, e, ce, b, m, h => by
      simp only [chkEX, obind_eq_some] at h
      obtain ⟨t, ht, last, hlast, ⟨t', e'⟩, hl, ⟨b', m'⟩, hs, hr⟩ := h
      split at hr; swap; · cases hr
      rename_i hc; cases hr
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨rfl, hfresh⟩ := hc
      rw [split_last hlast, MSV.letVar?_eq hl, MV.lvar?_eq ht]
      exact exprOKM_let (chkEX_sound hX c hs) (not_mem_of_false hfresh)
  | .sub nl cl cr, pre, e, ce, b, m, h => by
      simp only [chkEX, obind_eq_some] at h
      obtain ⟨t, ht, ⟨el, er⟩, htl, ⟨a, b'⟩, hab, ⟨bl, ml⟩, h1, ⟨br, mr⟩, h2, m', hm, hr⟩ := h
      split at hr; swap; · cases hr
      rename_i hc; cases hr
      obtain ⟨hbl, hbr, hst, ht', hsl, hsr, hchk⟩ := mulSide_sound hX hc
      rw [pre_split_tail nl (unCheckedSubTail2_sound htl), MV.lvar?_eq ht, unSubC_eq hab]
      exact exprOKM_tail (cnode_binary nofun nofun) (tailOKP_sub hbl hbr ht' hsl hsr hchk)
        (chkEX_sound hX cl h1) (chkEX_sound hX cr h2) hm hst

/-! ## The declaration step -/

/-- `T x = e;` against `pre ++ [letVar m e]`, with SolidCore's step (state unchanged). -/
theorem stmtOKStep_declBindX {md : Mode} {ty : Ty} {x m : String} {pre : List MStmt} {e : MExpr}
    {ce : CExpr} {bits : Nat} {nr : Bool} (h : ExprOK X S pre e ce bits nr)
    (hty : tyFits ty bits = true) (hm : m ∉ (S.dropC x).mnames) :
    StmtOKStep X S ((S.dropC x).addLocal ⟨m, x, bits, false⟩) true false md (pre ++ [.letVar m e])
      (.varDecl ty x (some ce)) := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · refine ⟨_, stmtEvals_varDecl_some hce (tyFits_coerce hty hvb), ?_, ?_⟩
    · rw [execStmtList_append_continue _ hx1, execStmtList_singleton, exec_letVar hv]
      exact ⟨rfl, declBind_cont (hR1.mono (S.dropC_le x)) hm (S.not_mem_cnames_dropC x) hvb,
        shape_declareLocal _ hR1.frames⟩
    · unfold RunStep
      refine ⟨fun rt' h => ?_, fun _ _ h => by cases h⟩
      cases h
      exact ⟨fun hWF => StateEnvStep.refl hWF, fun _ hna => noAlias_declareWord_pub hna⟩
  · refine ⟨_, stmtEvals_varDecl_reverts hrev, ?_, ?_⟩
    · rw [execStmtList_append_revertWithData _ hx1]; exact hrel
    · unfold RunStep; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

end VeritySolidCore.Direct.Ext
