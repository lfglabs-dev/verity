import VeritySolidCore.Direct.ArithRules4
import VeritySolidCore.Direct.UncheckedRules
import VeritySolidCore.Direct.CallRules3
import VeritySolidCore.Direct.Round6Rules
import VeritySolidCore.Direct.D15b.CallManyRules

/-!
# D15c: Checked-Subtraction Declaration, Bool-to-Uint, and Branchless Ternary Rules

Soundness rules for pure arithmetic/library idioms:
- `stmtOK_declCheckedSub`: `varDecl ty cv (some (uintCleanup^k (cl - cr)))` against
  `pl ++ pr ++ checkedSubTail t el er ++ [letVar mv (.localVar t)]` (supports any `MExpr`,
  including `block.timestamp`).
- `stmtOK_boolToUint`: `SafeCast.toUint(bool)`'s `ifElse` body against
  `[letVar mv (.logicalNot (.logicalNot (.localVar mb)))]`.
- `stmtOK_branchlessTernary`: `Math.ternary`'s `unchecked` body (`b ^ ((a ^ b) * toUint(cond))`)
  against `[letVar mx (a ^ b), letVar mu (!!c), letVar mp (mx * mu), letVar mr (b ^ mp)]`.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- Wrap a Core expression in `n` `uintCleanup 256` casts. -/
def wrapCleanup256 : Nat → CExpr → CExpr
  | 0, ce => ce
  | n + 1, ce => .castOp .uintCleanup 256 (wrapCleanup256 n ce)

private theorem exprOK_wrapCleanup256 {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat}
    {nl : Bool} (n : Nat) (h : ExprOK X S pre e ce b nl) (hb : b ≤ 256) :
    ExprOK X S pre e (wrapCleanup256 n ce) b nl := by
  induction n with
  | zero => exact h
  | succ k ih => exact exprOK_cleanup ih (by omega) (by omega) hb

/-- **Checked-subtraction local declaration** (any `MExpr` operands, including `block.timestamp`). -/
theorem stmtOK_declCheckedSub {md : Mode} {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr}
    {bl br : Nat} {nl nr : Bool} {t mv cv : String} {ty : Ty} {k : Nat}
    (hl : ExprOK X S pl el cl bl nl) (hr : ExprOK X S pr er cr br nr)
    (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames) (hmv : mv ∉ (S.dropC cv).mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hchk : X.ctx.checked = true) (hty : tyFits ty bl = true) :
    StmtOK X S ((S.dropC cv).addLocal ⟨mv, cv, bl, false⟩) true false md
      (((pl ++ pr) ++ checkedSubTail t el er) ++ [.letVar mv (.localVar t)])
      (.varDecl ty cv (some (wrapCleanup256 k (.binary .sub cl cr)))) :=
  stmtOK_declBind (exprOK_wrapCleanup256 k
    (exprOK_checkedSub hl hr hord hst hbl hbr ht hsl hsr hchk) hbl) hty hmv

/-- Core `ifElse` condition of `SafeCast.toUint(bool)`: `(((b ? 1 : 0) == 0) ? 1 : 0) == 0`. -/
def boolToUintCond (cb : String) : CExpr :=
  .binary .eq
    (.ternary (.binary .eq (.ternary (.var cb) (.word 1) (.word 0)) (.word 0)) (.word 1) (.word 0))
    (.word 0)

/-- Core `ifElse` body of `SafeCast.toUint(bool)`. -/
def boolToUintStmt (cb cu : String) : CStmt :=
  .ifElse (boolToUintCond cb) (.assign (.var cu) (.word 1)) (.assign (.var cu) (.word 0))

private theorem eval_boolToUintCond {ctx : Context} {rt : Runtime} {cb : String} {v : Nat}
    (hlk : rt.lookupLocal? cb = some (Value.word v)) (hv : v < 2 ^ 256) :
    ExprEvals ctx rt (boolToUintCond cb) (Value.word (if v ≠ 0 then 1 else 0)) rt := by
  have hvar : ExprEvals ctx rt (.var cb) (Value.word v) rt := exprEvals_var_word hlk
  have h1 : ExprEvals ctx rt (.ternary (.var cb) (.word 1) (.word 0))
      (Value.word (if v ≠ 0 then 1 else 0)) rt :=
    exprEvals_ternary hvar hv (by by_cases h0 : v = 0 <;> simp [h0] <;> exact exprEvals_word _ _ _)
  have h2 : ExprEvals ctx rt (.binary .eq (.ternary (.var cb) (.word 1) (.word 0)) (.word 0))
      (Value.word (if v = 0 then 1 else 0)) rt := by
    have hlt : (if v ≠ 0 then 1 else 0) < 2 ^ 256 := by split <;> decide
    have hba := binaryApply_eq_word (checked := ctx.checked) hlt (by decide : 0 < 2 ^ 256)
    have hEq : (if (if v ≠ 0 then 1 else 0) = 0 then 1 else 0) = (if v = 0 then 1 else 0) := by
      by_cases h0 : v = 0 <;> simp [h0]
    rw [hEq] at hba
    exact exprEvals_binary nofun nofun (exprEvals_word ctx rt 0) h1 hba
  have hlt2 : (if v = 0 then 1 else 0) < 2 ^ 256 := by split <;> decide
  have h3 : ExprEvals ctx rt (.ternary (.binary .eq (.ternary (.var cb) (.word 1) (.word 0)) (.word 0))
      (.word 1) (.word 0)) (Value.word (if v = 0 then 1 else 0)) rt :=
    exprEvals_ternary h2 hlt2 (by by_cases h0 : v = 0 <;> simp [h0] <;> exact exprEvals_word _ _ _)
  have hba2 := binaryApply_eq_word (checked := ctx.checked) hlt2 (by decide : 0 < 2 ^ 256)
  have hEq2 : (if (if v = 0 then 1 else 0) = 0 then 1 else 0) = (if v ≠ 0 then 1 else 0) := by
    by_cases h0 : v = 0 <;> simp [h0]
  rw [hEq2] at hba2
  exact exprEvals_binary nofun nofun (exprEvals_word ctx rt 0) h3 hba2

private theorem eval_doubleNot {d : DenoteState} {m : String} {v : Nat}
    (hm : lookupValue d.bindings m = v) :
    Denote.evalExpr X.oracle X.fields d (.logicalNot (.logicalNot (.localVar m))) =
      some (if v ≠ 0 then 1 else 0) := by
  simp only [Denote.evalExpr, hm]
  by_cases h0 : v = 0 <;> simp [h0, Denote.boolWord]

private theorem stmtEvals_boolToUint {ctx : Context} {rt : Runtime} {cb cu : String}
    {v w0 : Nat} {L' : LocalEnv}
    (hlk : rt.lookupLocal? cb = some (Value.word v)) (hv : v < 2 ^ 256)
    (hw0 : rt.lookupLocal? cu = some (Value.word w0))
    (hL : LocalEnv.assign? rt.locals cu (Value.word (if v ≠ 0 then 1 else 0)) = some L') :
    StmtEvals X.table ctx rt (boolToUintStmt cb cu) (.normal { rt with locals := L' }) := by
  have hcond := eval_boolToUintCond (ctx := ctx) hlk hv
  by_cases h0 : v = 0
  · have hL0 : LocalEnv.assign? rt.locals cu (Value.word 0) = some L' := by simpa [h0] using hL
    have hc0 : ExprEvals ctx rt (boolToUintCond cb) (Value.word 0) rt := by simpa [h0] using hcond
    exact stmtEvals_ifElse_false hc0 (expectWord_of_lt (by decide : 0 < 2 ^ 256))
      (wordTruthy_of_lt (by decide : 0 < 2 ^ 256))
      (stmtEvals_assign_local nofun nofun hw0 (exprEvals_word ctx rt 0) hL0)
  · have hL1 : LocalEnv.assign? rt.locals cu (Value.word 1) = some L' := by simpa [h0] using hL
    have hc1 : ExprEvals ctx rt (boolToUintCond cb) (Value.word 1) rt := by simpa [h0] using hcond
    exact stmtEvals_ifElse_true hc1 (expectWord_of_lt (by decide : 1 < 2 ^ 256))
      (by simp [wordTruthy_of_lt (by decide : 1 < 2 ^ 256)])
      (stmtEvals_assign_local nofun nofun hw0 (exprEvals_word ctx rt 1) hL1)

private theorem wn_of_lt {w : Nat} (hw : w < 2 ^ 256) : wordNormalize w = w := by
  simp only [wordNormalize]
  exact Nat.mod_eq_of_lt hw

/-- **`SafeCast.toUint(bool)` body**: `boolToUintStmt cb cu` against `[letVar mv (!!mb)]`. -/
theorem stmtOK_boolToUint {md : Mode} {l : LocalLink} {mv cu : String}
    (hl : l ∈ S.locals) (hfb : l.fb32 = false) (hb : l.bits ≤ 1)
    (hmv : mv ∉ S.mnames) (hcu : S.holdsWord cu = true) :
    StmtOK X S ((S.dropC cu).addLocal ⟨mv, cu, 1, false⟩) true false md
      [.letVar mv (.logicalNot (.logicalNot (.localVar l.m)))] (boolToUintStmt l.c cu) := by
  intro d0 d rt hR
  have hlk := (hR.locals l hl).1
  simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hlk
  have hv : lookupValue d.bindings l.m < 2 ^ 256 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (hR.locals l hl).2 (Nat.pow_le_pow_right (by omega) hb)) (by decide)
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hcu
  set u : Nat := if lookupValue d.bindings l.m ≠ 0 then 1 else 0
  have hu : u < 2 := by dsimp [u]; split <;> omega
  have hme := eval_doubleNot (X := X) (d := d) (m := l.m) rfl
  obtain ⟨L', hL, hx, hlk'⟩ := localEnv_assign (v := Value.word u) hw0
  refine ⟨_, stmtEvals_boolToUint (X := X) hlk hv hw0 hL, ?_⟩
  simp only [execStmtList_cons, exec_letVar hme, execStmtList_nil, OutRel]
  have hwu : wordNormalize u = u := wn_of_lt (Nat.lt_trans hu (by decide))
  have hR' : SRel X (S.dropC cu) d0 { d with bindings := bindValue d.bindings mv (wordNormalize u) }
      { rt with locals := L' } := (hR.bind (wordNormalize u) hmv).assignC hL hlk'
  refine ⟨trivial, ?_, Shape.assign hL⟩
  have hR'' := hR'.addLocal (l := ⟨mv, cu, 1, false⟩)
    (by simp [Runtime.lookupLocal?, LocalLink.val, hx, hwu])
    (by rw [lookupValue_bindValue_eq, hwu]; exact hu)
  rw [hwu] at hR''; exact hR''

/-- Core return expression of `Math.ternary`: `b ^ ((a ^ b) * h)` with standard `uintCleanup`/`uintCast` wrappers. -/
def mathTernaryRetExpr (ca cb ch : String) : CExpr :=
  .castOp .uintCleanup 256
    (.binary .bitXor
      (.castOp .uintCleanup 256 (.var cb))
      (.castOp .uintCleanup 256
        (.castOp .uintCleanup 256
          (.binary .mul
            (.castOp .uintCleanup 256
              (.binary .bitXor
                (.castOp .uintCleanup 256 (.var ca))
                (.castOp .uintCleanup 256 (.var cb))))
            (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.var ch)))))))

private theorem eval_mathTernaryRetExpr {ctx : Context} {rt : Runtime} {ca cb ch : String} {va vb vu : Nat}
    (hchk : ctx.checked = false)
    (ha : rt.lookupLocal? ca = some (Value.word va)) (hva : va < 2 ^ 256)
    (hb : rt.lookupLocal? cb = some (Value.word vb)) (hvb : vb < 2 ^ 256)
    (hh : rt.lookupLocal? ch = some (Value.word vu)) (hvu : vu < 2 ^ 256) :
    ExprEvals ctx rt (mathTernaryRetExpr ca cb ch)
      (Value.word (vb ^^^ (((va ^^^ vb) * vu) % 2 ^ 256))) rt := by
  have ea := exprEvals_uintCleanup (ctx := ctx) (exprEvals_var_word (ctx := ctx) ha)
    (uintCleanup_word_of_lt (by omega) (by omega) hva)
  have eb := exprEvals_uintCleanup (ctx := ctx) (exprEvals_var_word (ctx := ctx) hb)
    (uintCleanup_word_of_lt (by omega) (by omega) hvb)
  have eh0 : ExprEvals ctx rt (.castOp .uintCast 256 (.var ch)) (Value.word vu) rt := by
    have hc := uintCast_word (n := 256) (by omega) (by omega) hvu
    rw [Nat.mod_eq_of_lt hvu] at hc
    exact exprEvals_uintCast (exprEvals_var_word (ctx := ctx) hh) hc
  have eh := exprEvals_uintCleanup eh0 (uintCleanup_word_of_lt (by omega) (by omega) hvu)
  have hsz : EvmYul.UInt256.size = 2 ^ 256 := rfl
  have hbx : ∀ a b, a < 2 ^ 256 → b < 2 ^ 256 →
      BinaryOp.bitXor.apply ctx.checked (Value.word a) (Value.word b) = .ok (Value.word (a ^^^ b)) := by
    intro a b ha' hb'
    simp [BinaryOp.apply, BinaryOp.applyWord, BinaryOp.preservesFixedBytesWidth, Value.forceAbiLazy,
      SolidCore.Solidity.Shared.xorWord, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
      SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
      EvmYul.UInt256.xor, EvmYul.UInt256.ofNat, Fin.xor, hsz, solidcore_simps]
    have ha'' : a % 2 ^ 256 = a := Nat.mod_eq_of_lt ha'
    have hb'' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hb'
    have hab'' : (a ^^^ b) % 2 ^ 256 = a ^^^ b := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha' hb')
    change (a % 2 ^ 256 ^^^ b % 2 ^ 256) % 2 ^ 256 = a ^^^ b
    rw [ha'', hb'', hab'']
  have hxor1 := exprEvals_uintCleanup (exprEvals_binary (op := .bitXor) nofun nofun eb ea (hbx va vb hva hvb))
    (uintCleanup_word_of_lt (by omega) (by omega) (Nat.xor_lt_two_pow hva hvb))
  have hmul0 : BinaryOp.mul.apply ctx.checked (Value.word (va ^^^ vb)) (Value.word vu) =
      .ok (Value.word (((va ^^^ vb) * vu) % 2 ^ 256)) := by
    simp [BinaryOp.apply, BinaryOp.applyWord, SolidCore.Solidity.Source.checkedMul,
      SolidCore.Solidity.Shared.mulWord, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
      SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
      EvmYul.UInt256.mul, EvmYul.UInt256.ofNat, hsz,
      BinaryOp.preservesFixedBytesWidth, Value.forceAbiLazy, hchk, solidcore_simps]
  have hmul := exprEvals_uintCleanup (exprEvals_uintCleanup
    (exprEvals_binary (op := .mul) nofun nofun eh hxor1 hmul0)
    (uintCleanup_word_of_lt (by omega) (by omega) (Nat.mod_lt _ (by decide))))
    (uintCleanup_word_of_lt (by omega) (by omega) (Nat.mod_lt _ (by decide)))
  exact exprEvals_uintCleanup
    (exprEvals_binary (op := .bitXor) nofun nofun hmul eb (hbx vb _ hvb (Nat.mod_lt _ (by decide))))
    (uintCleanup_word_of_lt (by omega) (by omega) (Nat.xor_lt_two_pow hvb (Nat.mod_lt _ (by decide))))

/-- Core unchecked body of `Math.ternary(bool condition, uint256 a, uint256 b)`. -/
def mathTernaryBody (cc ca cb ch carg cret g : String) : CStmt :=
  .unchecked (.block [
    .varDecl .uint256 ch none,
    .block [
      .varDecl .bool carg (some (.var cc)),
      .varDecl .uint256 cret none,
      .captureReturn [cret] (.internalCall [cret] g [.var carg]),
      .assign (.var ch) (.var cret)],
    .returnValues [mathTernaryRetExpr ca cb ch]])

private theorem uint256_xor_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.xor (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val = a ^^^ b := by
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  simp only [Verity.Core.Uint256.xor, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hM,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)

private theorem uint256_mul_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.mul (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val = (a * b) % 2 ^ 256 := by
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  simp only [Verity.Core.Uint256.mul, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hM,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem mathTernary_model {d : DenoteState} {ma mb mc mx mu mp mr : String}
    {va vb vc : Nat} (ha : lookupValue d.bindings ma = va) (hva : va < 2 ^ 256)
    (hb : lookupValue d.bindings mb = vb) (hvb : vb < 2 ^ 256)
    (hc : lookupValue d.bindings mc = vc)
    (hmx : mx ≠ ma ∧ mx ≠ mb ∧ mx ≠ mc) (hmu : mu ≠ mx ∧ mu ≠ mb) (hmp : mp ≠ mb) :
    let u := if vc ≠ 0 then 1 else 0
    ∃ d4, execStmtList X.oracle X.fields d
      [.letVar mx (.bitXor (.localVar ma) (.localVar mb)),
       .letVar mu (.logicalNot (.logicalNot (.localVar mc))),
       .letVar mp (.mul (.localVar mx) (.localVar mu)),
       .letVar mr (.bitXor (.localVar mb) (.localVar mp))] = .continue d4 ∧
      lookupValue d4.bindings mr = vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256) ∧
      d4.world = d.world ∧ d4.errors = d.errors ∧ d4.immutable = d.immutable := by
  intro u
  have hu : u < 2 := by dsimp [u]; split <;> omega
  have h256 : 2 < 2 ^ 256 := by decide
  have hx1 : Denote.evalExpr X.oracle X.fields d (.bitXor (.localVar ma) (.localVar mb)) = some (va ^^^ vb) := by
    simp [Denote.evalExpr, ha, hb, uint256_xor_eq hva hvb]
  set d1 : DenoteState := { d with bindings := bindValue d.bindings mx (va ^^^ vb) }
  have hx2 : Denote.evalExpr X.oracle X.fields d1 (.logicalNot (.logicalNot (.localVar mc))) = some u :=
    eval_doubleNot (X := X) (d := d1) (by simp [d1, lookupValue_bindValue_ne _ _ hmx.2.2.symm, hc])
  set d2 : DenoteState := { d1 with bindings := bindValue d1.bindings mu u }
  have hx3 : Denote.evalExpr X.oracle X.fields d2 (.mul (.localVar mx) (.localVar mu)) =
      some (((va ^^^ vb) * u) % 2 ^ 256) := by
    have hmx2 : lookupValue d2.bindings mx = va ^^^ vb := by
      simp only [d2, d1, lookupValue_bindValue_ne _ _ hmu.1.symm, lookupValue_bindValue_eq]
    have hmu2 : lookupValue d2.bindings mu = u := by
      simp only [d2, lookupValue_bindValue_eq]
    simp [Denote.evalExpr, hmx2, hmu2]
    exact uint256_mul_eq (Nat.xor_lt_two_pow hva hvb) (Nat.lt_trans hu h256)
  set d3 : DenoteState := { d2 with bindings := bindValue d2.bindings mp (((va ^^^ vb) * u) % 2 ^ 256) }
  have hx4 : Denote.evalExpr X.oracle X.fields d3 (.bitXor (.localVar mb) (.localVar mp)) =
      some (vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256)) := by
    have hlb3 : lookupValue d3.bindings mb = vb := by
      simp only [d3, d2, d1, lookupValue_bindValue_ne _ _ hmp.symm,
        lookupValue_bindValue_ne _ _ hmu.2.symm, lookupValue_bindValue_ne _ _ hmx.2.1.symm, hb]
    have hmp3 : lookupValue d3.bindings mp = ((va ^^^ vb) * u) % 2 ^ 256 := by
      simp only [d3, lookupValue_bindValue_eq]
    simp [Denote.evalExpr, hlb3, hmp3]
    exact uint256_xor_eq hvb (Nat.mod_lt _ (by decide))
  refine ⟨{ d3 with bindings := bindValue d3.bindings mr (vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256)) }, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [execStmtList_cons, exec_letVar hx1, exec_letVar hx2, exec_letVar hx3, exec_letVar hx4, execStmtList_nil, d1, d2, d3]
  · rw [lookupValue_bindValue_eq]

private theorem boolToUint_callee {ctxU : Context} {rt4 : Runtime} {pb pu : String}
    {G : InternalFunction} {vc : Nat} (hvc : vc < 2) (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]]) :
    let u := if vc ≠ 0 then 1 else 0
    StmtEvals X.table ctxU { rt4 with locals := [[(pb, Value.word vc), (pu, Value.word 0)]] }
      G.body (.normal { rt4 with locals := [[(pb, Value.word vc), (pu, Value.word u)]] }) := by
  intro u
  rw [hGb]
  let fr0 : Frame := [(pb, Value.word vc), (pu, Value.word 0)]
  let fr1 : Frame := [(pb, Value.word vc), (pu, Value.word u)]
  have hGs : StmtEvals X.table { ctxU with checked := false } { rt4 with locals := [] :: [] :: [] :: [fr0] }
      (boolToUintStmt pb pu) (.normal { rt4 with locals := [] :: [] :: [] :: [fr1] }) :=
    stmtEvals_boolToUint (X := X) (w0 := 0)
      (by simp [fr0, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (Nat.lt_trans hvc (by decide))
      (by simp [fr0, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hGne])
      (by
        have hEq : (if vc ≠ 0 then 1 else 0) = u := rfl
        rw [hEq]; simp [LocalEnv.assign?, Frame.assign?, fr0, fr1, hGne])
  have h1 := stmtEvals_block (rt := { rt4 with locals := [] :: [] :: [fr0] })
    (stmtListEvals_cons_normal hGs (stmtListEvals_nil _ _ _))
  have h2 := stmtEvals_block (rt := { rt4 with locals := [] :: [fr0] })
    (stmtListEvals_cons_normal (stmtEvals_unchecked h1) (stmtListEvals_nil _ _ _))
  have h3 := stmtEvals_block (rt := { rt4 with locals := [fr0] })
    (stmtListEvals_cons_normal (stmtEvals_skip _ _ _)
      (stmtListEvals_cons_normal (stmtEvals_skip _ _ _) (stmtListEvals_cons_normal h2 (stmtListEvals_nil _ _ _))))
  simpa [Runtime.pushScope, Runtime.popScope, Result.mapRuntime] using h3

private theorem mathTernary_innerBlock {rt : Runtime} {cc ch carg cret g pb pu : String}
    {G : InternalFunction} {vc : Nat}
    (hc : rt.lookupLocal? cc = some (Value.word vc)) (hvc : vc < 2)
    (hcarg : carg ≠ cret) (hcarg_ch : carg ≠ ch) (hcret_ch : cret ≠ ch) (hch_c : ch ≠ cc)
    (hG : X.table.lookup? g = some G)
    (hGp : G.params = [⟨pb, .bool, false⟩]) (hGr : G.returns = [⟨pu, .uint256, false⟩])
    (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]]) :
    let u := if vc ≠ 0 then 1 else 0
    let ctxU : Context := { X.ctx with checked := false }
    let rt0 : Runtime := rt.pushScope
    StmtEvals X.table ctxU (rt0.declareLocal ch (Value.word 0))
      (.block [.varDecl .bool carg (some (.var cc)), .varDecl .uint256 cret none,
        .captureReturn [cret] (.internalCall [cret] g [.var carg]), .assign (.var ch) (.var cret)])
      (.normal (rt0.declareLocal ch (Value.word u))) := by
  intro u ctxU rt0
  have hu : u < 2 := by dsimp [u]; by_cases h0 : vc = 0 <;> simp [h0]
  let rt1 := rt0.declareLocal ch (Value.word 0); let rt2 := rt1.pushScope
  let rt3 := rt2.declareLocal carg (Value.word vc); let rt4 := rt3.declareLocal cret (Value.word 0)
  let rt5 := rt3.declareLocal cret (Value.word u); let rt6 := rt0.declareLocal ch (Value.word u)
  have hlkc2 : rt2.lookupLocal? cc = some (Value.word vc) := by
    simp only [rt2, rt1, rt0, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?,
      LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]; rw [if_neg hch_c]; exact hc
  have harg : Expr.evalRefArgList ctxU rt4 [.var carg] = pure ([Value.word vc], rt4) := by
    have hlk : rt4.lookupLocal? carg = some (Value.word vc) := by
      simp [rt4, rt3, rt2, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hcarg.symm]
    simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.evalRefArg,
      Expr.eval, Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, Runtime.derefMemoryValue, hlk, solidcore_simps]
  have hfr : G.initialFrame? [Value.word vc] = some [(pb, Value.word vc), (pu, Value.word 0)] := by
    have hcb : Ty.bool.coerceValue? (Value.word vc) = some (Value.word vc) := tyFits_coerce (ty := .bool) (bits := 1) rfl hvc
    simp [InternalFunction.initialFrame?, hGp, hGr, InternalFunction.returnDefaultBindings,
      BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, BindingDecl.defaultBinding, hcb, Ty.defaultValue]
  have hGfin : internalCallFinish G [cret] rt4.locals (.normal { rt4 with locals := [[(pb, Value.word vc), (pu, Value.word u)]] }) = pure (.normal rt5) := by
    have hlkpu : ({ rt4 with locals := [[(pb, Value.word vc), (pu, Value.word u)]] } : Runtime).lookupLocal? pu = some (Value.word u) := by simp [Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hGne]
    have hcu : Ty.uint256.coerceValue? (Value.word u) = some (Value.word u) := tyFits_coerce (ty := .uint256) (bits := 256) rfl (Nat.lt_trans hu (by decide))
    have hlkc4 : rt4.lookupLocal? cret = some (Value.word 0) := by simp [rt4, rt3, rt2, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
    have hass : LocalEnv.assign? rt4.locals cret (Value.word u) = some rt5.locals := by simp [rt5, rt4, rt3, rt2, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, LocalEnv.assign?, Frame.assign?]
    simp only [internalCallFinish, hGr, collectReturnBindingsRef, collectReturnBindingsRef.collect,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlkpu, derefDeep_word, hcu,
      internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Value.coerceLike?, Runtime.assignLocal?, hlkc4, hass, solidcore_simps]; rfl
  have hblk0 := stmtEvals_block (stmtListEvals_cons_normal
    (stmtEvals_varDecl_some (exprEvals_var_word (ctx := ctxU) hlkc2) (tyFits_coerce (ty := .bool) (bits := 1) rfl hvc))
    (stmtListEvals_cons_normal (show StmtEvals X.table ctxU rt3 (.varDecl .uint256 cret none) (.normal rt4) from by simpa [rt4, Ty.defaultValue] using stmtEvals_varDecl_none X.table ctxU rt3 .uint256 cret)
      (stmtListEvals_cons_normal (stmtEvals_captureReturn (ts := [cret]) (stmtEvals_internalCall harg hG hfr (boolToUint_callee hvc hGne hGb) hGfin) nofun)
        (stmtListEvals_cons_normal (stmtEvals_assign_var_var (x := ch) (y := cret)
          (by show rt5.lookupLocal? ch = some (Value.word 0); simp [rt5, rt3, rt2, rt1, rt0, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hcret_ch, hcarg_ch])
          (by show rt5.lookupLocal? cret = some (Value.word u); simp [rt5, rt3, rt2, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
          (by show LocalEnv.assign? rt5.locals ch (Value.word u) = some ([(cret, Value.word u), (carg, Value.word vc)] :: rt6.locals); simp [rt6, rt5, rt3, rt2, rt1, rt0, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, LocalEnv.assign?, Frame.assign?, hcret_ch, hcarg_ch]))
          (stmtListEvals_nil _ _ _)))))
  simpa [rt6, rt5, rt3, rt2, rt1, Runtime.pushScope, Runtime.popScope, Runtime.declareLocal, Result.mapRuntime] using hblk0

private theorem mathTernary_core {rt : Runtime} {ca cb cc ch carg cret g pb pu : String}
    {G : InternalFunction} {va vb vc : Nat}
    (ha : rt.lookupLocal? ca = some (Value.word va)) (hva : va < 2 ^ 256)
    (hb : rt.lookupLocal? cb = some (Value.word vb)) (hvb : vb < 2 ^ 256)
    (hc : rt.lookupLocal? cc = some (Value.word vc)) (hvc : vc < 2)
    (hcarg : carg ≠ cret) (hcarg_ch : carg ≠ ch) (hcret_ch : cret ≠ ch)
    (hch_a : ch ≠ ca) (hch_b : ch ≠ cb) (hch_c : ch ≠ cc)
    (hG : X.table.lookup? g = some G)
    (hGp : G.params = [⟨pb, .bool, false⟩]) (hGr : G.returns = [⟨pu, .uint256, false⟩])
    (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]]) :
    let u := if vc ≠ 0 then 1 else 0
    ∃ rt', StmtEvals X.table X.ctx rt (mathTernaryBody cc ca cb ch carg cret g)
      (.returned rt' [Value.word (vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256))]) ∧
      rt'.state = rt.state := by
  intro u
  have hu : u < 2 := by dsimp [u]; by_cases h0 : vc = 0 <;> simp [h0]
  let ctxU : Context := { X.ctx with checked := false }
  let rt0 : Runtime := rt.pushScope
  let rt1 : Runtime := rt0.declareLocal ch (Value.word 0)
  let rt6 : Runtime := rt0.declareLocal ch (Value.word u)
  have hblk := mathTernary_innerBlock (X := X) hc hvc hcarg hcarg_ch hcret_ch hch_c hG hGp hGr hGne hGb
  have hlka6 : rt6.lookupLocal? ca = some (Value.word va) := by
    simp only [rt6, rt0, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
    rw [if_neg hch_a]; exact ha
  have hlkb6 : rt6.lookupLocal? cb = some (Value.word vb) := by
    simp only [rt6, rt0, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
    rw [if_neg hch_b]; exact hb
  have hlkh6 : rt6.lookupLocal? ch = some (Value.word u) := by
    simp [rt6, rt0, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
  have hret := stmtEvals_returnValues (table := X.table) (exprReturnListEvals_cons (by intro x h; cases h)
    (eval_mathTernaryRetExpr (ctx := ctxU) rfl hlka6 hva hlkb6 hvb hlkh6 (Nat.lt_trans hu (by decide)))
    (exprReturnListEvals_nil ctxU rt6))
  have hTop0 := stmtEvals_block (rt := rt) (stmtListEvals_cons_normal
    (show StmtEvals X.table ctxU rt0 (.varDecl .uint256 ch none) (.normal rt1) from
      by simpa [rt1, Ty.defaultValue] using stmtEvals_varDecl_none X.table ctxU rt0 .uint256 ch)
    (stmtListEvals_cons_normal hblk (stmtListEvals_cons_abrupt (ss := []) hret nofun)))
  exact ⟨rt6.popScope, stmtEvals_unchecked hTop0, rfl⟩

/-- **`Math.ternary` unchecked body**: commutes `a ^ b` past `SafeCast.toUint(condition)` and returns `b ^ ((a ^ b) * u)`. -/
theorem stmtOK_branchlessTernary {la lb lc : LocalLink} {mx mu mp mr ch carg cret g : String}
    {G : InternalFunction} {pb pu : String} {k : Nat}
    (hla : la ∈ S.locals) (hfba : la.fb32 = false) (hba : la.bits ≤ 256)
    (hlb : lb ∈ S.locals) (hfbb : lb.fb32 = false) (hbb : lb.bits ≤ 256)
    (hlc : lc ∈ S.locals) (hfbc : lc.fb32 = false) (hbc : lc.bits ≤ 1)
    (hk : k = 256) (hcarg : carg ≠ cret) (hcarg_ch : carg ≠ ch) (hcret_ch : cret ≠ ch)
    (hch_a : ch ≠ la.c) (hch_b : ch ≠ lb.c) (hch_c : ch ≠ lc.c)
    (hG : X.table.lookup? g = some G)
    (hGp : G.params = [⟨pb, .bool, false⟩]) (hGr : G.returns = [⟨pu, .uint256, false⟩])
    (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]])
    (hmx : mx ≠ la.m ∧ mx ≠ lb.m ∧ mx ≠ lc.m)
    (hmu : mu ≠ mx ∧ mu ≠ lb.m) (hmp : mp ≠ lb.m) :
    StmtOK X S S false true (.callee [(.localVar mr, k)])
      [.letVar mx (.bitXor (.localVar la.m) (.localVar lb.m)),
       .letVar mu (.logicalNot (.logicalNot (.localVar lc.m))),
       .letVar mp (.mul (.localVar mx) (.localVar mu)),
       .letVar mr (.bitXor (.localVar lb.m) (.localVar mp))]
      (mathTernaryBody lc.c la.c lb.c ch carg cret g) := by
  intro d0 d rt hR
  have hlka := (hR.locals la hla).1; simp only [LocalLink.val, hfba, Bool.false_eq_true, ↓reduceIte] at hlka
  have hlkb := (hR.locals lb hlb).1; simp only [LocalLink.val, hfbb, Bool.false_eq_true, ↓reduceIte] at hlkb
  have hlkc := (hR.locals lc hlc).1; simp only [LocalLink.val, hfbc, Bool.false_eq_true, ↓reduceIte] at hlkc
  have hva := pow_mono_lt (hR.locals la hla).2 hba
  have hvb := pow_mono_lt (hR.locals lb hlb).2 hbb
  have hvc : lookupValue d.bindings lc.m < 2 := Nat.lt_of_lt_of_le (hR.locals lc hlc).2 (Nat.pow_le_pow_right (by omega) hbc)
  obtain ⟨d4, hMod, hmr, hw4, he4, hi4⟩ := mathTernary_model (X := X) rfl hva rfl hvb rfl hmx hmu hmp
  obtain ⟨rt', hCore, hst'⟩ := mathTernary_core (X := X) hlka hva hlkb hvb hlkc hvc
    hcarg hcarg_ch hcret_ch hch_a hch_b hch_c hG hGp hGr hGne hGb
  refine ⟨_, hCore, ?_⟩
  rw [hMod]; simp only [OutRel]
  set u := if lookupValue d.bindings lc.m ≠ 0 then 1 else 0
  have hreslt : lookupValue d.bindings lb.m ^^^ (((lookupValue d.bindings la.m ^^^ lookupValue d.bindings lb.m) * u) % 2 ^ 256) < 2 ^ 256 :=
    Nat.xor_lt_two_pow hvb (Nat.mod_lt _ (by decide))
  refine ⟨trivial, ⟨[lookupValue d.bindings lb.m ^^^ (((lookupValue d.bindings la.m ^^^ lookupValue d.bindings lb.m) * u) % 2 ^ 256)], ?_, rfl, ⟨hk ▸ hreslt, trivial⟩⟩,
    hw4 ▸ hst' ▸ hR.storage, ?_, he4 ▸ hR.errors, hst' ▸ hR.imm.1, ?_,
    hw4 ▸ hR.cleanBool, hw4 ▸ hR.smallArr⟩
  · simp [Denote.evalExprList, Denote.evalExpr, hmr]
  · rcases hR.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨hw4 ▸ h1, hw4 ▸ h2, hw4 ▸ h3, hw4 ▸ h4, hw4 ▸ h5, hw4 ▸ h6, hw4 ▸ h7, hw4 ▸ h8, hw4 ▸ h9, fun n => hi4 ▸ h10 n⟩
  · simpa [LogsRel, hw4, hst'] using hR.logs

/-- Evaluating a list of `Expr.var` ref-arguments does not depend on `ctx.checked`. -/
private theorem evalRefArgListFuel_vars_checked {ctx : Context} {rt : Runtime} {b : Bool} :
    ∀ {f : Nat} {as : List String},
      Expr.evalRefArgListFuel f { ctx with checked := b } rt (as.map Expr.var) =
      Expr.evalRefArgListFuel f ctx rt (as.map Expr.var)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | f + 1, a :: as => by
      simp only [List.map_cons, Expr.evalRefArgListFuel, Expr.evalRefArg, Expr.eval, Expr.evalFuel]
      cases rt.lookupStorageBase? a <;> simp [evalRefArgListFuel_vars_checked (f := f) (as := as)]

/-- Internal calls reset `checked := true`, so any call rule proved under `checked := true` holds for any `X.ctx.checked`. -/
theorem stmtOK_call_anyChecked {S' : DScope} {ft rv : Bool} {md : Mode}
    {ts as : List String} {g : String} {ms : List MStmt}
    (h : StmtOK { X with ctx := { X.ctx with checked := true } } S S' ft rv md ms (callStmt ts g as)) :
    StmtOK X S S' ft rv md ms (callStmt ts g as) := by
  intro d0 d rt hR
  have hR' : SRel { X with ctx := { X.ctx with checked := true } } S d0 d rt := by
    obtain ⟨a, b, c, e, f, g1, h1, i, j, k, l, m, n, o, p, q⟩ := hR
    exact ⟨a, b, c, e, f, g1, h1, i, j, k, l, m, n, o, p, q⟩
  obtain ⟨r, hr, ho⟩ := h d0 d rt hR'
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hr
    refine ⟨n, ?_⟩
    cases n with
    | zero => simp only [Stmt.eval] at hn ⊢; exact hn
    | succ k =>
      cases k with
      | zero => simp only [callStmt, Stmt.eval] at hn ⊢; exact hn
      | succ m =>
        simp only [callStmt, Stmt.eval] at hn ⊢
        rw [Expr.evalRefArgList, ← evalRefArgListFuel_vars_checked (b := true)]
        exact hn
  · revert ho
    cases execStmtList X.oracle X.fields d ms <;> cases r <;> intro ho
    case «continue».normal d' rt' =>
      obtain ⟨hft, hR2, hsh⟩ := ho
      obtain ⟨a, b, c, e, f, g1, h1, i, j, k, l, m, n, o, p, q⟩ := hR2
      exact ⟨hft, ⟨a, b, c, e, f, g1, h1, i, j, k, l, m, n, o, p, q⟩, hsh⟩
    all_goals exact ho

/-! ## Checked local compound assignment (`x += rhs` / `x -= rhs`) -/

/-- Drop all local, const, and pointer links whose model variable name is `m`. -/
def dropMLocal (S : DScope) (m : String) : DScope :=
  { S with
    locals := S.locals.filter (·.m != m)
    consts := S.consts.filter (·.1 != m)
    ptrs := S.ptrs.filter (·.src != some m) }

/-- Model `ite` statement for checked `mx += er` (`isSub = false`) or `mx -= er` (`isSub = true`). -/
def compoundLocalIte (isSub : Bool) (mx : String) (er : MExpr) (t : String) : MStmt :=
  if isSub then
    .ite (.lt (.localVar mx) er) [.panic .arithmeticOverflow]
      [.assignVar t (.sub (.localVar mx) er)]
  else
    .ite (.lt (.add (.localVar mx) er) (.localVar mx)) [.panic .arithmeticOverflow]
      [.assignVar t (.add (.localVar mx) er)]

private theorem binaryApply_checked_ok {isSub : Bool} {vx vr : Nat}
    (hvx : vx < 2 ^ 256)
    (hok : if isSub then vr ≤ vx else vx + vr < 2 ^ 256) :
    BinaryOp.apply true (if isSub then BinaryOp.sub else BinaryOp.add)
      (Value.word vx) (Value.word vr) = .ok (Value.word (if isSub then vx - vr else vx + vr)) := by
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact binaryApply_add_word hok
  · simp only [↓reduceIte] at hok ⊢
    exact binaryApply_sub_word hvx hok

private theorem binaryApply_checked_ovf {isSub : Bool} {vx vr : Nat}
    (hvx : vx < 2 ^ 256) (hvr : vr < 2 ^ 256)
    (hovf : if isSub then vx < vr else 2 ^ 256 ≤ vx + vr) :
    BinaryOp.apply true (if isSub then BinaryOp.sub else BinaryOp.add)
      (Value.word vx) (Value.word vr) = .error (RevertData.panic 0x11) := by
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hovf ⊢
    exact binaryApply_add_word_overflow hvx hvr hovf
  · simp only [↓reduceIte] at hovf ⊢
    exact binaryApply_sub_word_underflow hvx hvr hovf

private theorem eval_assign_local_eq (ctx : Context) (rt : Runtime) (op : BinaryOp)
    (cx : String) (rhs : CExpr) :
    Expr.eval ctx rt (.assignment (some op) (some (ValueCleanup.uint 256)) (.var cx) rhs) =
      Expr.evalFuel (Expr.orderFuel (.var cx) + Expr.orderFuel rhs + 1 + 1) ctx rt
        (.assignment (some op) (some (ValueCleanup.uint 256)) (.var cx) rhs) := by
  simp [Expr.eval, Expr.orderFuel]

private theorem stmtEvals_compoundLocal_ok {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {cx : String} {rhs : CExpr} {vx vr : Nat} {L' : LocalEnv}
    (hchk : ctx.checked = true) (hlk : rt.lookupLocal? cx = some (Value.word vx))
    (hr : ExprEvals ctx rt rhs (Value.word vr) rt) (hvx : vx < 2 ^ 256)
    (hok : if isSub then vr ≤ vx else vx + vr < 2 ^ 256)
    (hL : LocalEnv.assign? rt.locals cx (Value.word (if isSub then vx - vr else vx + vr)) = some L') :
    StmtEvals table ctx rt (compoundWrap isSub (.var cx) rhs)
      (.normal { rt with locals := L' }) := by
  have hres : (if isSub then vx - vr else vx + vr) < 2 ^ 256 := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
  have hnb : rt.lookupStorageBase? cx = none := by
    simp [Runtime.lookupStorageBase?, Runtime.lookupLocal?] at hlk ⊢; simp [hlk]
  refine ⟨1, ?_⟩
  simp only [compoundWrap, Stmt.eval]
  rw [eval_assign_local_eq, Expr.evalFuel]
  have hrf := hr (Expr.orderFuel (.var cx) + Expr.orderFuel rhs + 1) (by omega)
  have hba := binaryApply_checked_ok hvx hok
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hba hres hL ⊢ <;>
    simp [hrf, hchk, Expr.resolveLValueFuel, hnb, ResolvedLValue.read, ResolvedLValue.readRaw,
      Runtime.derefMemoryValue, ResolvedLValue.write, hlk, hba, uintCleanup_256 hres,
      Value.coerceLike?, Runtime.assignLocal?, hL, solidcore_simps]

private theorem stmtEvals_compoundLocal_ovf {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {cx : String} {rhs : CExpr} {vx vr : Nat}
    (hchk : ctx.checked = true) (hlk : rt.lookupLocal? cx = some (Value.word vx))
    (hr : ExprEvals ctx rt rhs (Value.word vr) rt) (hvx : vx < 2 ^ 256) (hvr : vr < 2 ^ 256)
    (hovf : if isSub then vx < vr else 2 ^ 256 ≤ vx + vr) :
    StmtEvals table ctx rt (compoundWrap isSub (.var cx) rhs)
      (.reverted rt (RevertData.panic 0x11)) := by
  have hnb : rt.lookupStorageBase? cx = none := by
    simp [Runtime.lookupStorageBase?, Runtime.lookupLocal?] at hlk ⊢; simp [hlk]
  refine ⟨1, ?_⟩
  simp only [compoundWrap, Stmt.eval]
  rw [eval_assign_local_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel (.var cx) + Expr.orderFuel rhs + 1) (by omega), hchk,
    Expr.resolveLValueFuel, hnb, ResolvedLValue.read, ResolvedLValue.readRaw,
    Runtime.derefMemoryValue, hlk, binaryApply_checked_ovf hvx hvr hovf, solidcore_simps]

private theorem dropMLocal_le (S : DScope) (m : String) : (dropMLocal S m).Le S :=
  ⟨fun _ h => (List.mem_filter.mp h).1,
   fun _ h => (List.mem_filter.mp h).1,
   fun _ h => (List.mem_filter.mp h).1,
   fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem compoundLocal_srel {S : DScope} {d0 d1 : DenoteState} {rt : Runtime}
    {l : LocalLink} {res : Nat} {L' : LocalEnv} (hR1 : SRel X S d0 d1 rt)
    (hL : LocalEnv.assign? rt.locals l.c (Value.word res) = some L')
    (hlk : L'.lookup? l.c = some (Value.word res))
    (hoth : ∀ y, y ≠ l.c → L'.lookup? y = rt.locals.lookup? y) (hres : res < 2 ^ 256) :
    SRel X ((dropMLocal (S.dropC l.c) l.m).addLocal ⟨l.m, l.c, 256, false⟩) d0
      { d1 with bindings := bindValue d1.bindings l.m res } { rt with locals := L' } := by
  have hnm : l.m ∉ (dropMLocal (S.dropC l.c) l.m).mnames := by
    simp only [dropMLocal, DScope.dropC, DScope.mnames, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_filterMap, bne_iff_ne, ne_eq, not_or, not_exists, not_and]
    exact ⟨⟨fun _ ⟨⟨_, _⟩, h⟩ h' => h h', fun _ ⟨_, h⟩ h' => h h'⟩,
      fun _ ⟨⟨_, _⟩, h⟩ h' => h h'⟩
  have h1 : SRel X (dropMLocal (S.dropC l.c) l.m) d0 d1 { rt with locals := L' } :=
    (hR1.assignC hL hoth).mono (dropMLocal_le (S.dropC l.c) l.m)
  exact (h1.bind res hnm).addLocal (by simp [Runtime.lookupLocal?, LocalLink.val, hlk])
    (by rw [lookupValue_bindValue_eq]; exact hres)

private theorem compoundLocal_model_ok {S : DScope} {d0 d1 : DenoteState} {rt : Runtime}
    {isSub : Bool} {mx t : String} {er : MExpr} {vx vr : Nat}
    (hR1 : SRel X S d0 d1 rt) (ht : t ∉ S.mnames) (hvx : vx < 2 ^ 256) (hvr : vr < 2 ^ 256)
    (hok : if isSub then vr ≤ vx else vx + vr < 2 ^ 256)
    (hmx1 : lookupValue d1.bindings mx = vx) (her1 : Denote.evalExpr X.oracle X.fields d1 er = some vr)
    (ht_er : exprOnlyEnvAndUnwrittenLocals [t] er = true) (ht_l : t ≠ mx) :
    let res := if isSub then vx - vr else vx + vr
    execStmtList X.oracle X.fields d1
      [.letVar t (.literal 0), compoundLocalIte isSub mx er t, .assignVar mx (.localVar t)] =
      .continue { d1 with bindings := bindValue (bindValue (bindValue d1.bindings t 0) t res) mx res } := by
  intro res
  have hres256 : res < 2 ^ 256 := by dsimp [res]; cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
  have h0 : Denote.evalExpr X.oracle X.fields d1 (.literal 0) = some 0 := by simp [Denote.evalExpr, wordNormalize]
  set d1' : DenoteState := { d1 with bindings := bindValue d1.bindings t 0 }
  have hstep0 : execStmtList X.oracle X.fields d1 [.letVar t (.literal 0)] = .continue d1' := by
    simp [execStmtList_cons, exec_letVar h0, execStmtList_nil, d1']
  have hmx1' : lookupValue d1'.bindings mx = vx := by
    simp [d1', lookupValue_bindValue_ne _ _ ht_l.symm, hmx1]
  have her1' : Denote.evalExpr X.oracle X.fields d1' er = some vr :=
    (eval_stable hR1 (hR1.bind 0 ht) hstep0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using ht_er)).trans her1
  have hcond : Denote.evalExpr X.oracle X.fields d1'
      (if isSub then .lt (.localVar mx) er else .lt (.add (.localVar mx) er) (.localVar mx)) = some 0 := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    · simp [Denote.evalExpr, hmx1', her1', u256_add_val hvx hvr, Denote.boolWord]; omega
    · simp [Denote.evalExpr, hmx1', her1', Denote.boolWord]; omega
  have hbody : Denote.evalExpr X.oracle X.fields d1'
      (if isSub then .sub (.localVar mx) er else .add (.localVar mx) er) = some res := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte, res] at hok ⊢
    · simp [Denote.evalExpr, hmx1', her1', u256_add_val hvx hvr]; exact hok
    · rw [eval_sub (va := vx) (by simp [Denote.evalExpr, hmx1']) her1', u256_sub_val hvx hvr]
      congr 1; omega
  rw [execStmtList_cons, exec_letVar h0]; dsimp only; rw [execStmtList_cons]
  cases isSub <;> simp only [compoundLocalIte, Bool.false_eq_true, ↓reduceIte] at hcond hbody ⊢ <;>
    (rw [exec_ite hcond]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      execStmtList_cons, exec_assignVar hbody, execStmtList_nil];
     simp [execStmt, Denote.evalExpr, d1'])

private theorem compoundLocal_model_ovf {S : DScope} {d0 d1 : DenoteState} {rt : Runtime}
    {isSub : Bool} {mx t : String} {er : MExpr} {vx vr : Nat}
    (hR1 : SRel X S d0 d1 rt) (ht : t ∉ S.mnames) (hvx : vx < 2 ^ 256) (hvr : vr < 2 ^ 256)
    (hovf : if isSub then vx < vr else 2 ^ 256 ≤ vx + vr)
    (hmx1 : lookupValue d1.bindings mx = vx) (her1 : Denote.evalExpr X.oracle X.fields d1 er = some vr)
    (ht_er : exprOnlyEnvAndUnwrittenLocals [t] er = true) (ht_l : t ≠ mx) :
    execStmtList X.oracle X.fields d1
      [.letVar t (.literal 0), compoundLocalIte isSub mx er t, .assignVar mx (.localVar t)] =
      .revertWithData (panicBytes 0x11) := by
  have h0 : Denote.evalExpr X.oracle X.fields d1 (.literal 0) = some 0 := by simp [Denote.evalExpr, wordNormalize]
  set d1' : DenoteState := { d1 with bindings := bindValue d1.bindings t 0 }
  have hstep0 : execStmtList X.oracle X.fields d1 [.letVar t (.literal 0)] = .continue d1' := by
    simp [execStmtList_cons, exec_letVar h0, execStmtList_nil, d1']
  have hmx1' : lookupValue d1'.bindings mx = vx := by
    simp [d1', lookupValue_bindValue_ne _ _ ht_l.symm, hmx1]
  have her1' : Denote.evalExpr X.oracle X.fields d1' er = some vr :=
    (eval_stable hR1 (hR1.bind 0 ht) hstep0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using ht_er)).trans her1
  have hcond : Denote.evalExpr X.oracle X.fields d1'
      (if isSub then .lt (.localVar mx) er else .lt (.add (.localVar mx) er) (.localVar mx)) = some 1 := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hovf ⊢
    · have hmod : (vx + vr) % 2 ^ 256 < vx := by
        have : vx + vr = 2 ^ 256 + (vx + vr - 2 ^ 256) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      simp [Denote.evalExpr, hmx1', her1', u256_add_val hvx hvr, Denote.boolWord]; exact hmod
    · simp [Denote.evalExpr, hmx1', her1', Denote.boolWord]; exact hovf
  rw [execStmtList_cons, exec_letVar h0]; dsimp only; rw [execStmtList_cons]
  cases isSub <;> simp only [compoundLocalIte, Bool.false_eq_true, ↓reduceIte] at hcond ⊢ <;>
    simp [execStmt, hcond, execStmtList_cons, d1', panicBytes]

/-- Checked local compound assignment `cx += rhs` / `cx -= rhs`. -/
theorem stmtOK_compoundLocal {S : DScope} {md : Mode} {isSub : Bool} {l : LocalLink}
    {pre : List MStmt} {er : MExpr} {rhs : CExpr} {br : Nat} {nr : Bool} {t : String}
    (hchk : X.ctx.checked = true) (hmem : l ∈ S.locals) (hfb : l.fb32 = false) (hlb : l.bits ≤ 256)
    (hbr : br ≤ 256) (hr : ExprOK X S pre er rhs br nr)
    (ht : t ∉ S.mnames) (ht_er : exprOnlyEnvAndUnwrittenLocals [t] er = true) (ht_l : t ≠ l.m)
    (hmx_pre : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pre) (.localVar l.m) = true) :
    StmtOK X S ((dropMLocal (S.dropC l.c) l.m).addLocal ⟨l.m, l.c, 256, false⟩) true false md
      (pre ++ [.letVar t (.literal 0), compoundLocalIte isSub l.m er t, .assignVar l.m (.localVar t)])
      (compoundWrap isSub (.var l.c) rhs) := by
  intro d0 d rt hR
  obtain ⟨hvx_c, hvx_lt⟩ := hR.locals l hmem
  set vx := lookupValue d.bindings l.m
  have hvx256 : vx < 2 ^ 256 := pow_mono_lt hvx_lt hlb
  have hvx_c' : rt.lookupLocal? l.c = some (Value.word vx) := by
    simpa [LocalLink.val, hfb] using hvx_c
  rcases hr d0 d rt hR with ⟨d1, hpre, hR1, vr, hvr_m, hvr_lt, hce⟩ | ⟨_, bytes, rd, hpre, hrev, hrel⟩
  · have hvr256 : vr < 2 ^ 256 := pow_mono_lt hvr_lt hbr
    have hmx1 : lookupValue d1.bindings l.m = vx := by
      have := eval_stable hR hR1 hpre hmx_pre
      simpa [Denote.evalExpr, vx] using this
    by_cases hok : (if isSub then vr ≤ vx else vx + vr < 2 ^ 256)
    · set res := if isSub then vx - vr else vx + vr
      have hres256 : res < 2 ^ 256 := by
        dsimp [res]; cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
      obtain ⟨L', hL, hlk', hoth⟩ := localEnv_assign (v := Value.word res) hvx_c'
      refine ⟨_, stmtEvals_compoundLocal_ok hchk hvx_c' hce hvx256 hok hL, ?_⟩
      rw [Proofs.ModularCalls.execStmtList_append, hpre]; dsimp only
      rw [compoundLocal_model_ok hR1 ht hvx256 hvr256 hok hmx1 hvr_m ht_er ht_l]
      exact ⟨rfl, compoundLocal_srel ((hR1.bind 0 ht).bind res ht) hL hlk' hoth hres256,
        Shape.assign hL⟩
    · have hovf : if isSub then vx < vr else 2 ^ 256 ≤ vx + vr := by
        cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
      refine ⟨_, stmtEvals_compoundLocal_ovf hchk hvx_c' hce hvx256 hvr256 hovf, ?_⟩
      rw [Proofs.ModularCalls.execStmtList_append, hpre]; dsimp only
      rw [compoundLocal_model_ovf hR1 ht hvx256 hvr256 hovf hmx1 hvr_m ht_er ht_l]
      exact revertAgrees_panic X.P (by decide)
  · refine ⟨_, stmtEvals_compoundWrap_rhs_reverts hrev, ?_⟩
    rw [Proofs.ModularCalls.execStmtList_append, hpre]; exact hrel

/-- Local literal assignment `x = k` with no model statements, binding `x` to `EnvW.lit k`. -/
theorem stmtOK_assignLit {S : DScope} {md : Mode} {x : String} {k : Nat}
    (hx : S.holdsWord x = true) (hk : k < 2 ^ 256) :
    StmtOK X S ((S.dropC x).addEnv (x, .lit k)) true false md
      [] (.assign (.var x) (.word k)) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hx
  have hnk : normWord k = k := by
    simp [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq]; exact hk
  have hw := exprEvals_word X.ctx rt k; rw [hnk] at hw
  obtain ⟨L', hL, hlk', hoth⟩ := localEnv_assign (v := Value.word k) hw0
  refine ⟨_, stmtEvals_assign_local nofun nofun hw0 hw hL, ?_⟩
  simp only [execStmtList_nil, OutRel]
  refine ⟨trivial, (hR.assignC hL hoth).addEnv (by simp [Runtime.lookupLocal?, hlk', EnvW.val]),
    Shape.assign hL⟩

/-- 1-return callee `return ce;` against `pre ++ [letVar r e]` when `md = .callee [(.localVar r, k)]`. -/
theorem stmtOK_retCalleeLet {S : DScope} {pre : List MStmt} {r : String} {e : MExpr}
    {ce : CExpr} {b k : Nat} {nr : Bool}
    (he : ExprOK X S pre e ce b nr) (hb : b ≤ k)
    (hVar : ∀ x, ce = .var x → False) :
    StmtOK X S S false true (.callee [(.localVar r, k)])
      (pre ++ [.letVar r e]) (.returnValues [ce]) := by
  intro d0 d rt hR
  rcases he d0 d rt hR with ⟨d1, hpre, hR1, v, hvm, hvlt, hce⟩ | ⟨_, bytes, rd, hpre, hrev, hrel⟩
  · have hvk : v < 2 ^ k := pow_mono_lt hvlt hb
    have hret : StmtEvals X.table X.ctx rt (.returnValues [ce]) (.returned rt [Value.word v]) :=
      stmtEvals_returnValues (exprReturnListEvals_cons (fun x hx => (hVar x hx).elim)
        hce (exprReturnListEvals_nil _ _))
    refine ⟨_, hret, ?_⟩
    rw [Proofs.ModularCalls.execStmtList_append, hpre]; dsimp only
    rw [execStmtList_singleton, exec_letVar hvm]
    refine ⟨rfl, ⟨[v], ?_, rfl, ⟨hvk, trivial⟩⟩, hR1.storage,
      by rcases hR1.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
      hR1.errors, hR1.imm.1, hR1.logs, hR1.cleanBool, hR1.smallArr⟩
    simp [denoteEvalExprList_cons, denoteEvalExprList_nil, Denote.evalExpr]
  · refine ⟨_, stmtEvals_returnValues_reverts hVar hrev, ?_⟩
    rw [Proofs.ModularCalls.execStmtList_append, hpre]; exact hrel

/-! ## 6. Narrow checked `uint(n)` multiplication (`stmtOK_retCalleeMulN`) -/

/-- Model tail for narrow checked `uint(n)` multiplication (`0 < n < 256`). -/
def mulNTail (n : Nat) (t : String) (el er : MExpr) : List MStmt :=
  let chkN : List MStmt :=
    [.ite (.lt (.literal (2 ^ n - 1)) (.mul el er))
      [.panic .arithmeticOverflow]
      [.assignVar t (.mul el er)]]
  [.letVar t (.literal 0),
   .ite (.eq el (.literal 0)) chkN
     [.ite (.eq (.div (.mul el er) el) er) chkN [.panic .arithmeticOverflow]]]

private theorem exprReverts_uintCleanup_prop {ctx : Context} {rt : Runtime} {n : Nat} {e : CExpr} {rd : RevertData}
    (h : ExprReverts ctx rt e rd) :
    ExprReverts ctx rt (.castOp .uintCleanup n e) rd := by
  intro f hf
  cases f with
  | zero => simp [Expr.orderFuel] at hf
  | succ k =>
    have hk : Expr.orderFuel e < k := by simp [Expr.orderFuel] at hf ⊢; omega
    simp [Expr.evalFuel, h k hk, solidcore_simps]

private theorem eval_mul_word {d : DenoteState} {el er : MExpr} {va vb : Nat}
    (ha : evalExpr X.oracle X.fields d el = some va) (hb : evalExpr X.oracle X.fields d er = some vb)
    (hva : va < 2 ^ 256) (hvb : vb < 2 ^ 256) :
    evalExpr X.oracle X.fields d (.mul el er) = some ((va * vb) % 2 ^ 256) := by
  unfold Denote.evalExpr; rw [ha, hb]
  exact congrArg some (uint256_mul_eq hva hvb)

private theorem eval_div_word {d : DenoteState} {el er : MExpr} {va vb : Nat}
    (ha : evalExpr X.oracle X.fields d el = some va) (hb : evalExpr X.oracle X.fields d er = some vb)
    (hva : va < 2 ^ 256) (hvb : vb < 2 ^ 256) (hb0 : vb ≠ 0) :
    evalExpr X.oracle X.fields d (.div el er) = some (va / vb) := by
  have hsz : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  have hq : va / vb < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  unfold Denote.evalExpr; rw [ha, hb]
  apply congrArg some
  simp only [HDiv.hDiv, Div.div, Verity.Core.Uint256.div, Verity.Core.Uint256.ofNat,
    Verity.Core.Uint256.modulus, hsz, Nat.mod_eq_of_lt hva, Nat.mod_eq_of_lt hvb, if_neg hb0]
  exact Nat.mod_eq_of_lt hq

private theorem eval_lit_of_lt {d : DenoteState} {k : Nat} (hk : k < 2 ^ 256) :
    evalExpr X.oracle X.fields d (.literal k) = some k := by
  have hsz : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  simp only [Denote.evalExpr, wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    hsz, Nat.mod_eq_of_lt hk]

private theorem mulNTail_exec_ok {d0 d : DenoteState} {rt : Runtime} {n : Nat} {t : String}
    {el er : MExpr} {va vb : Nat} (hR : SRel X S d0 d rt) (hn : n < 256)
    (ht : t ∉ S.mnames) (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va) (hvb : evalExpr X.oracle X.fields d er = some vb)
    (hva256 : va < 2 ^ 256) (hvb256 : vb < 2 ^ 256) (hok : va * vb < 2 ^ n) :
    ∃ d', execStmtList X.oracle X.fields d (mulNTail n t el er) = .continue d' ∧
      lookupValue d'.bindings t = va * vb ∧ SRel X S d0 d' rt := by
  have h256 : va * vb < 2 ^ 256 := Nat.lt_trans hok (Nat.pow_lt_pow_right (by decide) hn)
  have hM : 2 ^ n - 1 < 2 ^ 256 := by have := Nat.pow_lt_pow_right (a := 2) (by decide) hn; omega
  have h0 : evalExpr X.oracle X.fields d (.literal 0) = some 0 := by simp [Denote.evalExpr, wordNormalize]
  set d1 : DenoteState := { d with bindings := bindValue d.bindings t 0 }
  have hx0 : execStmtList X.oracle X.fields d [.letVar t (.literal 0)] = .continue d1 := by
    simp [exec_letVar h0, d1]
  have hR1 : SRel X S d0 d1 rt := hR.bind 0 ht
  have hva1 : evalExpr X.oracle X.fields d1 el = some va :=
    (eval_stable hR hR1 hx0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using hsl)).trans hva
  have hvb1 : evalExpr X.oracle X.fields d1 er = some vb :=
    (eval_stable hR hR1 hx0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using hsr)).trans hvb
  have hmul1 : evalExpr X.oracle X.fields d1 (.mul el er) = some (va * vb) := by
    rw [eval_mul_word hva1 hvb1 hva256 hvb256, Nat.mod_eq_of_lt h256]
  have hlt1 : evalExpr X.oracle X.fields d1 (.lt (.literal (2 ^ n - 1)) (.mul el er)) = some 0 := by
    have hnot : ¬(2 ^ n - 1 < va * vb) := by omega
    unfold Denote.evalExpr; rw [eval_lit_of_lt hM, hmul1]; simp [hnot, Denote.boolWord]
  have hchk : execStmtList X.oracle X.fields d1
      [.ite (.lt (.literal (2 ^ n - 1)) (.mul el er)) [.panic .arithmeticOverflow] [.assignVar t (.mul el er)]] =
      .continue { d1 with bindings := bindValue d1.bindings t (va * vb) } := by
    rw [execStmtList_singleton, exec_ite hlt1, if_neg (by decide), execStmtList_singleton, exec_assignVar hmul1]
  refine ⟨{ d1 with bindings := bindValue d1.bindings t (va * vb) }, ?_, by simp, hR1.bind (va * vb) ht⟩
  unfold mulNTail; rw [execStmtList_cons, exec_letVar h0]; dsimp only
  have heq0 : evalExpr X.oracle X.fields d1 (.eq el (.literal 0)) = some (Denote.boolWord (decide (va = 0))) := by
    simp [Denote.evalExpr, hva1, wordNormalize]
  rw [execStmtList_singleton, exec_ite heq0]
  by_cases ha0 : va = 0
  · subst ha0; simpa [Denote.boolWord] using hchk
  · have hdiv1 : evalExpr X.oracle X.fields d1 (.div (.mul el er) el) = some vb := by
      rw [eval_div_word hmul1 hva1 h256 hva256 ha0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]
    have heq1 : evalExpr X.oracle X.fields d1 (.eq (.div (.mul el er) el) er) = some 1 := by
      unfold Denote.evalExpr; rw [hdiv1, hvb1]; simp [Denote.boolWord]
    simp only [ha0, decide_false, Denote.boolWord, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    rw [execStmtList_singleton, exec_ite heq1, if_pos (by decide)]; exact hchk

private theorem mulNTail_exec_ovf {d0 d : DenoteState} {rt : Runtime} {n : Nat} {t : String}
    {el er : MExpr} {va vb : Nat} (hR : SRel X S d0 d rt) (hn : n < 256)
    (ht : t ∉ S.mnames) (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va) (hvb : evalExpr X.oracle X.fields d er = some vb)
    (hva256 : va < 2 ^ 256) (hvb256 : vb < 2 ^ 256) (hovf : 2 ^ n ≤ va * vb) :
    execStmtList X.oracle X.fields d (mulNTail n t el er) = .revertWithData (panicBytes 0x11) := by
  have hM : 2 ^ n - 1 < 2 ^ 256 := by have := Nat.pow_lt_pow_right (a := 2) (by decide) hn; omega
  have ha0 : va ≠ 0 := by intro h; subst h; have := Nat.one_le_two_pow (n := n); omega
  have h0 : evalExpr X.oracle X.fields d (.literal 0) = some 0 := by simp [Denote.evalExpr, wordNormalize]
  set d1 : DenoteState := { d with bindings := bindValue d.bindings t 0 }
  have hx0 : execStmtList X.oracle X.fields d [.letVar t (.literal 0)] = .continue d1 := by
    simp [exec_letVar h0, d1]
  have hR1 : SRel X S d0 d1 rt := hR.bind 0 ht
  have hva1 : evalExpr X.oracle X.fields d1 el = some va :=
    (eval_stable hR hR1 hx0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using hsl)).trans hva
  have hvb1 : evalExpr X.oracle X.fields d1 er = some vb :=
    (eval_stable hR hR1 hx0 (by simpa [stmtListAssignedVars, stmtAssignedVars] using hsr)).trans hvb
  have hmul1 : evalExpr X.oracle X.fields d1 (.mul el er) = some ((va * vb) % 2 ^ 256) :=
    eval_mul_word hva1 hvb1 hva256 hvb256
  have hdiv1 : evalExpr X.oracle X.fields d1 (.div (.mul el er) el) = some (((va * vb) % 2 ^ 256) / va) :=
    eval_div_word hmul1 hva1 (Nat.mod_lt _ (by decide)) hva256 ha0
  have heq0 : evalExpr X.oracle X.fields d1 (.eq el (.literal 0)) = some 0 := by
    simp [Denote.evalExpr, hva1, wordNormalize, ha0, Denote.boolWord]
  unfold mulNTail; rw [execStmtList_cons, exec_letVar h0]; dsimp only
  rw [execStmtList_singleton, exec_ite heq0, if_neg (by decide), execStmtList_singleton]
  by_cases h256 : va * vb < 2 ^ 256
  · have heq : ((va * vb) % 2 ^ 256) / va = vb := (mul_guard_iff ha0 (by decide)).mpr h256
    have heq1 : evalExpr X.oracle X.fields d1 (.eq (.div (.mul el er) el) er) = some 1 := by
      unfold Denote.evalExpr; rw [hdiv1, hvb1, heq]; simp [Denote.boolWord]
    have hlt1 : evalExpr X.oracle X.fields d1 (.lt (.literal (2 ^ n - 1)) (.mul el er)) = some 1 := by
      have hgt : 2 ^ n - 1 < va * vb := by have := Nat.one_le_two_pow (n := n); omega
      unfold Denote.evalExpr; rw [eval_lit_of_lt hM, hmul1, Nat.mod_eq_of_lt h256]; simp [hgt, Denote.boolWord]
    rw [exec_ite heq1, if_pos (by decide), execStmtList_singleton, exec_ite hlt1, if_pos (by decide),
      execStmtList_singleton]; simp [execStmt, panicBytes]
  · have hne : ((va * vb) % 2 ^ 256) / va ≠ vb := fun h => h256 ((mul_guard_iff ha0 (by decide)).mp h)
    have heq1 : evalExpr X.oracle X.fields d1 (.eq (.div (.mul el er) el) er) = some 0 := by
      unfold Denote.evalExpr; rw [hdiv1, hvb1]
      simp only [Bind.bind, Option.bind, Pure.pure, Denote.boolWord, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [exec_ite heq1, if_neg (by decide), execStmtList_singleton]; simp [execStmt, panicBytes]

/-- Narrow checked `uint(n)` multiplication expression (`0 < n < 256`), wrapped in one or two
    `uintCleanup n` casts (with pure LHS `nrl = true`). -/
theorem exprOK_narrowMul {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr} {bl br n : Nat}
    {nrr doubleClean : Bool} {t : String}
    (hchk : X.ctx.checked = true) (hn0 : 0 < n) (hn : n < 256)
    (hl : ExprOK X S pl el cl bl true) (hr : ExprOK X S pr er cr br nrr)
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (hpr : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    (ht : t ∉ S.mnames) (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    ExprOK X S (pl ++ pr ++ mulNTail n t el er) (.localVar t)
      (let e0 := SolidCore.Solidity.Source.Expr.castOp .uintCleanup n (.binary .mul cl cr)
       if doubleClean then SolidCore.Solidity.Source.Expr.castOp .uintCleanup n e0 else e0) n false := by
  intro d0 d rt hR
  rcases hl d0 d rt hR with ⟨d1, hpl, hR1, va, hva, hvab, hcl⟩ | ⟨habs, _⟩
  · rcases hr d0 d1 rt hR1 with ⟨d2, hprx, hR2, vb, hvb, hvbb, hcr⟩ | ⟨_, bytes, rd, hprx, hrev, hrel⟩
    · have hva256 : va < 2 ^ 256 := pow_mono_lt hvab hbl
      have hvb256 : vb < 2 ^ 256 := pow_mono_lt hvbb hbr
      have hva2 : evalExpr X.oracle X.fields d2 el = some va := (eval_stable hR1 hR2 hprx hpr).trans hva
      by_cases hok : va * vb < 2 ^ n
      · have h256 : va * vb < 2 ^ 256 := Nat.lt_trans hok (Nat.pow_lt_pow_right (by decide) hn)
        obtain ⟨d3, hxt, hlk, hR3⟩ := mulNTail_exec_ok hR2 hn ht hsl hsr hva2 hvb hva256 hvb256 hok
        have hm := exprEvals_binary (op := .mul) nofun nofun hcr hcl (binaryApply_mul_ok hva256 hvb256 h256)
        have hc1 := exprEvals_uintCleanup hm (uintCleanup_word_of_lt hn0 (by omega) hok)
        refine Or.inl ⟨d3, by rw [List.append_assoc, execStmtList_append_continue _ hpl, execStmtList_append_continue _ hprx, hxt],
          hR3, va * vb, by simp [Denote.evalExpr, hlk], hok, ?_⟩
        cases doubleClean <;> [exact hc1; exact exprEvals_uintCleanup hc1 (uintCleanup_word_of_lt hn0 (by omega) hok)]
      · have hovf : 2 ^ n ≤ va * vb := by omega
        have hxt := mulNTail_exec_ovf hR2 hn ht hsl hsr hva2 hvb hva256 hvb256 hovf
        have hrev1 : ExprReverts X.ctx rt (.castOp .uintCleanup n (.binary .mul cl cr)) RevertData.overflow := by
          by_cases h256 : va * vb < 2 ^ 256
          · exact exprReverts_uintCleanup (exprEvals_binary (op := .mul) nofun nofun hcr hcl
              (binaryApply_mul_ok hva256 hvb256 h256)) (hchk ▸ uintCleanup_overflow hn0 (by omega) h256 hovf)
          · exact exprReverts_uintCleanup_prop (exprReverts_binary (op := .mul) nofun nofun hcr hcl
              (hchk ▸ binaryApply_mul_overflow hva256 hvb256 (by omega)))
        refine Or.inr ⟨rfl, panicBytes 0x11, RevertData.overflow,
          by rw [List.append_assoc, execStmtList_append_continue _ hpl, execStmtList_append_continue _ hprx, hxt], ?_,
          revertAgrees_panic X.P (by decide)⟩
        cases doubleClean <;> [exact hrev1; exact exprReverts_uintCleanup_prop hrev1]
    · refine Or.inr ⟨rfl, bytes, rd, by rw [List.append_assoc, execStmtList_append_continue _ hpl, execStmtList_append_revertWithData _ hprx], ?_, hrel⟩
      have hr1 := exprReverts_uintCleanup_prop (n := n) (exprReverts_binary_rhs (op := .mul) (lhs := cl) nofun nofun hrev)
      cases doubleClean <;> [exact hr1; exact exprReverts_uintCleanup_prop hr1]
  · cases habs

end VeritySolidCore.Direct.D15b
