-- Generic library content. See README.md, section W3.
import VscExt.IncDec
import VeritySolidCore.Direct.D15b.MathRules
import Batteries.Tactic.OpenPrivate

/-!
# W3 — branchless ternary at the byte level (`VscExt.Ternary`)

`Math.ternary(c, a, b)` compiles (SolidCore) to `mathTernaryBody` — an unchecked block calling
`SafeCast.toUint(c)` and returning `b ^ ((a ^ b) * u)` — and the model inlines it as four
`letVar`s. The library's `stmtOK_branchlessTernary` relates the two when `a` and `b` are model
locals. Two gaps kept it out of the byte-level checker:

1. its operands are model *locals*; after inlining, a constant argument (`Math.min(x, K)`) is a
   model *literal* bound, on the SolidCore side, to a callee parameter holding `K`;
2. the generic byte-level lift (`mutPure`) needs `stateEnvSafeCStmtE`, which rejects the
   `SafeCast.toUint` body (its condition uses `Expr.ternary`).

Here: `Opnd` (a model local linked to a SolidCore local, or a model literal held by a SolidCore
local as an environment constant), `stmtOK_branchlessTernaryX` (operand-general), and
`stmtOKStepR_to_AE`, a byte-level lift for statements that may *return*, using SolidCore's actual
step (the body returns with the state unchanged).
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.D15b

open private mathTernary_core uint256_xor_eq uint256_mul_eq eval_doubleNot
  from VeritySolidCore.Direct.D15b.MathRules
open private outRel_returned_storage from VeritySolidCore.Direct.Bytes.MutSafeRulesE

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Operands -/

/-- A model operand: a model local, or a literal. -/
inductive Opnd where
  | loc (m : String)
  | lit (k : Nat)
  deriving Repr, DecidableEq

def Opnd.expr : Opnd → MExpr
  | .loc m => .localVar m
  | .lit k => .literal k

def Opnd.names : Opnd → List String
  | .loc m => [m]
  | .lit _ => []

def Opnd.val (b : Env) : Opnd → Nat
  | .loc m => lookupValue b m
  | .lit k => k

theorem Opnd.val_bind_ne {b : Env} {x : String} {v : Nat} (o : Opnd) (h : x ∉ o.names) :
    o.val (bindValue b x v) = o.val b := by
  cases o with
  | loc m => exact lookupValue_bindValue_ne _ _ (fun he => h (by simp [Opnd.names, he]))
  | lit k => rfl

theorem Opnd.eval {d : DenoteState} (o : Opnd) (h : o.val d.bindings < 2 ^ 256) :
    evalExpr X.oracle X.fields d o.expr = some (o.val d.bindings) := by
  cases o with
  | loc m => exact eval_localVar m
  | lit k =>
    simp only [Opnd.val] at h ⊢
    rw [Opnd.expr, eval_literal, wordNormalize_eq_of_lt h]

/-- The SolidCore local `c` holds the operand's value, a `bits`-bit word. -/
def OpndOK (X : DCtx) (S : DScope) (o : Opnd) (c : String) (bits : Nat) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt →
    rt.lookupLocal? c = some (Value.word (o.val d.bindings)) ∧ o.val d.bindings < 2 ^ bits

/-- Checker for `OpndOK`: a linked word local, or an environment constant. -/
def opndB (S : DScope) (o : Opnd) (c : String) (bits : Nat) : Bool :=
  match o with
  | .loc m => S.locals.any fun l => l.m == m && l.c == c && !l.fb32 && decide (l.bits ≤ bits)
  | .lit k => S.envs.contains (c, .lit k) && decide (k < 2 ^ bits)

theorem opndB_sound {o : Opnd} {c : String} {bits : Nat} (h : opndB S o c bits = true) :
    OpndOK X S o c bits := by
  intro d0 d rt hR
  cases o with
  | loc m =>
    simp only [opndB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨l, hl, ⟨⟨⟨rfl, rfl⟩, hfb⟩, hb⟩⟩ := h
    obtain ⟨hlk, hlt⟩ := hR.locals l hl
    simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hlk
    exact ⟨hlk, pow_mono_lt hlt hb⟩
  | lit k =>
    simp only [opndB, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact ⟨hR.envs _ h.1, h.2⟩

/-! ## Model side -/

/-- The model's inlined `ternary(c, a, b)`: `mr := b ^ ((a ^ b) * !!c)`. -/
def ternaryModel (ea eb : Opnd) (mc mx mu mp mr : String) : List MStmt :=
  [.letVar mx (.bitXor ea.expr eb.expr),
   .letVar mu (.logicalNot (.logicalNot (.localVar mc))),
   .letVar mp (.mul (.localVar mx) (.localVar mu)),
   .letVar mr (.bitXor eb.expr (.localVar mp))]

/-- Freshness of the model temporaries against the operands. -/
def TernaryFresh (ea eb : Opnd) (mc mx mu mp : String) : Prop :=
  mx ∉ ea.names ∧ mx ∉ eb.names ∧ mx ≠ mc ∧ mu ≠ mx ∧ mu ∉ eb.names ∧ mp ∉ eb.names

theorem ternaryModel_exec {d : DenoteState} {ea eb : Opnd} {mc mx mu mp mr : String}
    (hva : ea.val d.bindings < 2 ^ 256) (hvb : eb.val d.bindings < 2 ^ 256)
    (hfr : TernaryFresh ea eb mc mx mu mp) :
    let va := ea.val d.bindings
    let vb := eb.val d.bindings
    let u := if lookupValue d.bindings mc ≠ 0 then 1 else 0
    ∃ d4, execStmtList X.oracle X.fields d (ternaryModel ea eb mc mx mu mp mr) = .continue d4 ∧
      lookupValue d4.bindings mr = vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256) ∧
      d4.world = d.world ∧ d4.errors = d.errors ∧ d4.immutable = d.immutable := by
  intro va vb u
  obtain ⟨hxa, hxb, hxc, hux, hub, hpb⟩ := hfr
  have hu : u < 2 := by dsimp only [u]; split <;> omega
  have hx1 : evalExpr X.oracle X.fields d (.bitXor ea.expr eb.expr) = some (va ^^^ vb) := by
    simp [Denote.evalExpr, Opnd.eval (X := X) ea hva, Opnd.eval (X := X) eb hvb, va, vb,
      uint256_xor_eq hva hvb]
  set d1 : DenoteState := { d with bindings := bindValue d.bindings mx (va ^^^ vb) }
  have hx2 := eval_doubleNot (X := X) (d := d1) (m := mc)
    (show lookupValue d1.bindings mc = lookupValue d.bindings mc from
      lookupValue_bindValue_ne _ _ (Ne.symm hxc))
  set d2 : DenoteState := { d1 with bindings := bindValue d1.bindings mu u }
  have hx3 : evalExpr X.oracle X.fields d2 (.mul (.localVar mx) (.localVar mu)) =
      some (((va ^^^ vb) * u) % 2 ^ 256) := by
    have hmx2 : lookupValue d2.bindings mx = va ^^^ vb := by
      simp only [d2, d1, lookupValue_bindValue_ne _ _ (Ne.symm hux), lookupValue_bindValue_eq]
    have hmu2 : lookupValue d2.bindings mu = u := by simp only [d2, lookupValue_bindValue_eq]
    simp [Denote.evalExpr, hmx2, hmu2]
    rw [Nat.mul_comm (va ^^^ vb) u]
    exact uint256_mul_eq (Nat.lt_trans hu (by decide)) (Nat.xor_lt_two_pow hva hvb)
  set d3 : DenoteState := { d2 with bindings := bindValue d2.bindings mp (((va ^^^ vb) * u) % 2 ^ 256) }
  have hb3 : eb.val d3.bindings = vb := by
    simp only [d3, d2, d1, Opnd.val_bind_ne eb hpb, Opnd.val_bind_ne eb hub, Opnd.val_bind_ne eb hxb, vb]
  have hx4 : evalExpr X.oracle X.fields d3 (.bitXor eb.expr (.localVar mp)) =
      some (vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256)) := by
    have hmp3 : lookupValue d3.bindings mp = ((va ^^^ vb) * u) % 2 ^ 256 := by
      simp only [d3, lookupValue_bindValue_eq]
    have he := Opnd.eval (X := X) (d := d3) eb (by rw [hb3]; exact hvb)
    rw [hb3] at he
    simp [Denote.evalExpr, he, hmp3]
    exact uint256_xor_eq hvb (Nat.mod_lt _ (by decide))
  refine ⟨{ d3 with bindings := bindValue d3.bindings mr (vb ^^^ (((va ^^^ vb) * u) % 2 ^ 256)) },
    ?_, ?_, rfl, rfl, rfl⟩
  · simp only [ternaryModel, execStmtList_cons, exec_letVar hx1, exec_letVar hx2, exec_letVar hx3,
      exec_letVar hx4, execStmtList_nil, d1, d2, d3, u]
  · rw [lookupValue_bindValue_eq]

/-! ## Direct judgment with SolidCore's step -/

/-- A run that never leaves the state other than by a `StateEnvStep`, normal or returning. -/
def RunStepR (rt : Runtime) (r : Result) : Prop :=
  (∀ rt', r = .normal rt' → (StorageMap.WF rt.state.storage → StateEnvStep rt.state rt'.state) ∧
    ∀ noAlias : List String, NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals →
      NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals) ∧
  (∀ rt' vs, r = .returned rt' vs →
    StorageMap.WF rt.state.storage → StateEnvStep rt.state rt'.state)

def StmtOKStepR (X : DCtx) (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt)
    (cs : CStmt) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt → ∃ r, StmtEvals X.table X.ctx rt cs r ∧
    OutRel X S' d0 (declsOf cs) ft rv md rt (execStmtList X.oracle X.fields d ms) r ∧ RunStepR rt r

/-- **`Math.ternary` body, operand-general**: SolidCore's unchecked `b ^ ((a ^ b) * toUint(c))`
    against the model's four inlined `letVar`s, the model operands being locals or literals. -/
theorem stepR_branchlessTernaryX {ea eb : Opnd} {lc : LocalLink} {ca cb : String}
    {mx mu mp mr ch carg cret g : String} {G : InternalFunction} {pb pu : String} {k : Nat}
    (hoa : OpndOK X S ea ca 256) (hob : OpndOK X S eb cb 256)
    (hlc : lc ∈ S.locals) (hfbc : lc.fb32 = false) (hbc : lc.bits ≤ 1)
    (hk : k = 256) (hcarg : carg ≠ cret) (hcarg_ch : carg ≠ ch) (hcret_ch : cret ≠ ch)
    (hch_a : ch ≠ ca) (hch_b : ch ≠ cb) (hch_c : ch ≠ lc.c)
    (hG : X.table.lookup? g = some G)
    (hGp : G.params = [⟨pb, .bool, false⟩]) (hGr : G.returns = [⟨pu, .uint256, false⟩])
    (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]])
    (hfr : TernaryFresh ea eb lc.m mx mu mp) :
    StmtOKStepR X S S false true (.callee [(.localVar mr, k)])
      (ternaryModel ea eb lc.m mx mu mp mr) (mathTernaryBody lc.c ca cb ch carg cret g) := by
  intro d0 d rt hR
  obtain ⟨hlka, hva⟩ := hoa d0 d rt hR
  obtain ⟨hlkb, hvb⟩ := hob d0 d rt hR
  have hlkc := (hR.locals lc hlc).1
  simp only [LocalLink.val, hfbc, Bool.false_eq_true, ↓reduceIte] at hlkc
  have hvc : lookupValue d.bindings lc.m < 2 :=
    Nat.lt_of_lt_of_le (hR.locals lc hlc).2 (Nat.pow_le_pow_right (by omega) hbc)
  obtain ⟨d4, hMod, hmr, hw4, he4, hi4⟩ := ternaryModel_exec (X := X) (mr := mr) hva hvb hfr
  obtain ⟨rt', hCore, hst'⟩ := mathTernary_core (X := X) hlka hva hlkb hvb hlkc hvc
    hcarg hcarg_ch hcret_ch hch_a hch_b hch_c hG hGp hGr hGne hGb
  refine ⟨_, hCore, ?_, ?_⟩
  swap
  · unfold RunStepR
    exact ⟨fun _ h => (by cases h), fun _ _ h hWF => by cases h; rw [hst']; exact StateEnvStep.refl hWF⟩
  rw [hMod]; simp only [OutRel]
  refine ⟨trivial, ⟨[_], ?_, rfl, ⟨by subst hk; exact Nat.xor_lt_two_pow hvb (Nat.mod_lt _ (by decide)),
    trivial⟩⟩,
    hw4 ▸ hst' ▸ hR.storage, ?_, he4 ▸ hR.errors, hst' ▸ hR.imm.1, ?_,
    hw4 ▸ hR.cleanBool, hw4 ▸ hR.smallArr⟩
  · simp [Denote.evalExprList, Denote.evalExpr, hmr]
  · rcases hR.env with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨hw4 ▸ h1, hw4 ▸ h2, hw4 ▸ h3, hw4 ▸ h4, hw4 ▸ h5, hw4 ▸ h6, hw4 ▸ h7, hw4 ▸ h8, hw4 ▸ h9,
      fun n => hi4 ▸ h10 n⟩
  · simpa [LogsRel, hw4, hst'] using hR.logs

/-! ## Byte-level lift for statements that may return -/

theorem stmtOKStepR_to_AE {A : Adv} {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOKStepR X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hfrSV : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms) :
    StmtOKAE X A gas ans true cap cap noAlias sv S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, hN, hRet⟩ := h d0 d rt hR.base.srel
  refine ⟨r, stmtEvals_to_A ans hev, ⟨ho, fun _ => ?_⟩, fun _ => ?_⟩ <;>
  cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;> rw [hxm] at ho <;>
    try exact trivial
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    have hst := (hN rt' rfl).1 hR.base.wf
    exact ⟨ho.2.1, hst.1, worldRel_of_stateEnvStep hR.base.wr hR.base.srel.storage ho.2.1.storage hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.base.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.base.adv, hg.trans hR.base.gasEq, hcoh, hfmp ▸ hR.base.fmp⟩
  · rename_i d' rt' vs
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    have hst := hRet rt' vs rfl hR.base.wf
    exact ⟨hst.1, worldRel_of_stateEnvStep hR.base.wr hR.base.srel.storage (outRel_returned_storage ho) hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.base.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.base.adv, hg.trans hR.base.gasEq, hcoh, hfmp ▸ hR.base.fmp⟩
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    exact ⟨fun v hv => by
        rw [execStmtList_preserves_unwritten_binding (hfrSV v hv) hxm,
          ho.2.1.env.this.trans hR.base.srel.env.this.symm]
        exact hR.svOK v hv,
      (hN rt' rfl).2 noAlias hR.naOK, fun a => by rw [hc]; exact hR.code256 a⟩
  · obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    exact fun a => by rw [hc]; exact hR.code256 a

/-- **W3 at the byte level**: the `Math.ternary` body, any tracked non-alias set. -/
theorem stmtOKAE_branchlessTernaryX {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {ea eb : Opnd} {lc : LocalLink} {ca cb : String}
    {mx mu mp mr ch carg cret g : String} {G : InternalFunction} {pb pu : String} {k : Nat}
    (hoa : OpndOK X S ea ca 256) (hob : OpndOK X S eb cb 256)
    (hlc : lc ∈ S.locals) (hfbc : lc.fb32 = false) (hbc : lc.bits ≤ 1)
    (hk : k = 256) (hcarg : carg ≠ cret) (hcarg_ch : carg ≠ ch) (hcret_ch : cret ≠ ch)
    (hch_a : ch ≠ ca) (hch_b : ch ≠ cb) (hch_c : ch ≠ lc.c)
    (hG : X.table.lookup? g = some G)
    (hGp : G.params = [⟨pb, .bool, false⟩]) (hGr : G.returns = [⟨pu, .uint256, false⟩])
    (hGne : pb ≠ pu)
    (hGb : G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]])
    (hfr : TernaryFresh ea eb lc.m mx mu mp)
    (hsv : ∀ v ∈ sv, v ∉ stmtListAssignedVars (ternaryModel ea eb lc.m mx mu mp mr)) :
    StmtOKAE X A gas ans true cap cap noAlias sv S S false true (.callee [(.localVar mr, k)])
      (ternaryModel ea eb lc.m mx mu mp mr) (mathTernaryBody lc.c ca cb ch carg cret g) :=
  stmtOKStepR_to_AE (stepR_branchlessTernaryX hoa hob hlc hfbc hbc hk hcarg hcarg_ch hcret_ch
    hch_a hch_b hch_c hG hGp hGr hGne hGb hfr) rfl hsv

end VeritySolidCore.Direct.Ext
