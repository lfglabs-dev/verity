import VeritySolidCore.Direct.StmtRules
import VeritySolidCore.Direct.ArithRules2

/-!
# Direct statement rules: `require` with a custom error, `if`, `return`, storage writes
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Argument lists of atoms -/

/-- Model argument expressions against SolidCore ones, each prelude-free and never reverting. -/
def ArgsOK (X : DCtx) (S : DScope) : List MExpr → List CExpr → List Nat → Prop
  | [], [], [] => True
  | e :: es, ce :: ces, b :: bs => ExprOK X S [] e ce b true ∧ ArgsOK X S es ces bs
  | _, _, _ => False

theorem ArgsOK.eval : ∀ {es : List MExpr} {ces : List CExpr} {bs : List Nat},
    ArgsOK X S es ces bs → ∀ {d0 d : DenoteState} {rt : Runtime}, SRel X S d0 d rt →
    ∃ ws, evalExprList X.oracle X.fields d es = some ws ∧ WordsFit bs ws ∧
      ExprListEvals X.ctx rt ces (ws.map Value.word) rt
  | [], [], [], _, _, _, _, _ => ⟨[], rfl, trivial, exprListEvals_nil _ _⟩
  | e :: es, ce :: ces, b :: bs, ⟨he, hs⟩, d0, d, rt, hR => by
      obtain ⟨d', hx, _, v, hv, hb, hce⟩ := he.cont hR
      rw [execStmtList_nil] at hx; cases hx
      obtain ⟨ws, hws, hfit, hces⟩ := hs.eval hR
      refine ⟨v :: ws, ?_, ⟨hb, hfit⟩, exprListEvals_cons hce hces⟩
      rw [denoteEvalExprList_cons, hv, hws]
  | [], [], _ :: _, h, _, _, _, _ | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _
  | _ :: _, _ :: _, [], h, _, _, _, _ => h.elim

/-- The custom error `name`, raised at words of the given widths, has the same bytes on both
    sides. Discharged per error from the selector's Keccak fact
    (`errorAgrees_uint256` below). -/
def ErrorAgrees (X : DCtx) (name : String) (bits : List Nat) : Prop :=
  ∀ ws, WordsFit bits ws → ∃ bytes, customErrorBytes X.oracle X.errs name ws = some bytes ∧
    RevertAgrees X.P bytes (RevertData.custom name (ws.map Value.word))

theorem expectWord_of_lt {v : Nat} (hv : v < 2 ^ 256) : (Value.word v).expectWord = .ok v := by
  simp [Value.expectWord, norm_of_lt hv]

theorem wordTruthy_of_lt {v : Nat} (hv : v < 2 ^ 256) : wordTruthy v = decide (v ≠ 0) := by
  unfold wordTruthy
  rw [norm_of_lt hv]
  by_cases h : v = 0 <;> simp [h]

/-! ## `require(c, E(args))` -/

theorem require_cont {md : Mode} {pc : List MStmt} {ec : MExpr} {cc : CExpr} {bc : Nat}
    {name : String} {args : List MExpr} {cargs : List CExpr} {bits : List Nat}
    (hbc : bc ≤ 256) (hargs : ArgsOK X S args cargs bits) (hE : ErrorAgrees X name bits)
    {d0 d d1 : DenoteState} {rt : Runtime} {v : Nat}
    (hx : execStmtList X.oracle X.fields d pc = .continue d1) (hR1 : SRel X S d0 d1 rt)
    (hv : evalExpr X.oracle X.fields d1 ec = some v) (hvb : v < 2 ^ bc)
    (hcc : ExprEvals X.ctx rt cc (Value.word v) rt) :
    ∃ r, StmtEvals X.table X.ctx rt (.requireCustom cc name cargs) r ∧
      OutRel X S d0 [] true false md rt
        (execStmtList X.oracle X.fields d (pc ++ [.requireError ec name args])) r := by
  have hv256 := pow_mono_lt hvb hbc
  obtain ⟨ws, hws, hfit, hces⟩ := hargs.eval hR1
  rw [execStmtList_append_continue _ hx, execStmtList_singleton]
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨bytes, hb, hrel⟩ := hE ws hfit
    refine ⟨_, stmtEvals_requireCustom_false hcc hces (expectWord_of_lt hv256)
      (by rw [wordTruthy_of_lt hv256]; rfl) (materializeForValueUseList_words _ _ ws), ?_⟩
    rw [exec_requireError_false hv hws (by rw [hR1.errors]; exact hb)]
    exact hrel
  · refine ⟨_, stmtEvals_requireCustom_true hcc hces (expectWord_of_lt hv256)
      (by rw [wordTruthy_of_lt hv256]; simp [h0]), ?_⟩
    rw [exec_requireError_true hv h0]
    exact ⟨rfl, hR1, Shape.refl _ _⟩

/-- **`require(c, E(args))`** against SolidCore's `requireCustom`. -/
theorem stmtOK_requireCustom {md : Mode} {pc : List MStmt} {ec : MExpr} {cc : CExpr}
    {bc : Nat} {nc : Bool} {name : String} {args : List MExpr} {cargs : List CExpr}
    {bits : List Nat} (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (hargs : ArgsOK X S args cargs bits) (hE : ErrorAgrees X name bits) :
    StmtOK X S S true false md (pc ++ [.requireError ec name args])
      (.requireCustom cc name cargs) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · exact require_cont hbc hargs hE hx hR1 hv hvb hcc
  · exact ⟨_, stmtEvals_requireCustom_cond_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

/-! ## `if` -/

/-- **`if c then t else e`**. -/
theorem stmtOK_ifElse {S' : DScope} {ft1 ft2 rv1 rv2 : Bool} {md : Mode} {pc : List MStmt}
    {ec : MExpr} {cc : CExpr} {bc : Nat} {nc : Bool} {mt me : List MStmt} {ct ce : CStmt}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) (ht : StmtOK X S S' ft1 rv1 md mt ct)
    (he : StmtOK X S S' ft2 rv2 md me ce) :
    StmtOK X S S' (ft1 || ft2) (rv1 || rv2) md (pc ++ [.ite ec mt me]) (.ifElse cc ct ce) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hv256 := pow_mono_lt hvb hbc
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_ite hv]
    by_cases h0 : v = 0
    · obtain ⟨r, hr, ho⟩ := he d0 d1 rt hR1
      refine ⟨r, stmtEvals_ifElse_false hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]) hr, ?_⟩
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ((ho.mono (by simp_all)).mono_rv (by simp_all)).shapeMono
        fun c h => List.mem_append_right _ h
    · obtain ⟨r, hr, ho⟩ := ht d0 d1 rt hR1
      refine ⟨r, stmtEvals_ifElse_true hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]) hr, ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact ((ho.mono (by simp_all)).mono_rv (by simp_all)).shapeMono
        fun c h => List.mem_append_left _ h
  · exact ⟨_, stmtEvals_ifElse_cond_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

/-- **`if (!c) t else e`** against `ite c e t` (importer branch flip). -/
theorem stmtOK_ifElseNot {S' : DScope} {ft1 ft2 rv1 rv2 : Bool} {md : Mode} {pc : List MStmt}
    {ec : MExpr} {cc : CExpr} {bc : Nat} {nc : Bool} {mt me : List MStmt} {ct ce : CStmt}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) (ht : StmtOK X S S' ft1 rv1 md me ct)
    (he : StmtOK X S S' ft2 rv2 md mt ce) :
    StmtOK X S S' (ft1 || ft2) (rv1 || rv2) md (pc ++ [.ite ec mt me])
      (.ifElse (.unary .logicalNot cc) ct ce) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hv256 := pow_mono_lt hvb hbc
    have hnot := exprEvals_unaryLogicalNot hcc hv256
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_ite hv]
    by_cases h0 : v = 0
    · obtain ⟨r, hr, ho⟩ := ht d0 d1 rt hR1
      simp only [h0, ↓reduceIte] at hnot
      refine ⟨r, stmtEvals_ifElse_true hnot (expectWord_of_lt (by decide))
        (by rw [wordTruthy_of_lt (by decide)]; decide) hr, ?_⟩
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ((ho.mono (by simp_all)).mono_rv (by simp_all)).shapeMono
        fun c h => List.mem_append_left _ h
    · obtain ⟨r, hr, ho⟩ := he d0 d1 rt hR1
      simp only [if_neg h0] at hnot
      refine ⟨r, stmtEvals_ifElse_false hnot (expectWord_of_lt (by decide))
        (by rw [wordTruthy_of_lt (by decide)]; decide) hr, ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact ((ho.mono (by simp_all)).mono_rv (by simp_all)).shapeMono
        fun c h => List.mem_append_right _ h
  · exact ⟨_, stmtEvals_ifElse_cond_reverts (exprReverts_unaryLogicalNot hrev),
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

/-! ## `return e` -/

/-- **`return e`** of one word-typed value. -/
theorem stmtOK_return1 {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) (hb : bits ≤ 256) (hVar : ∀ x, ce = Expr.var x → False) :
    StmtOK X S S false false (.entry [(bits, 0)]) (pre ++ [.returnValues [e]])
      (.returnValues [ce]) := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hl : evalExprList X.oracle X.fields d1 [e] = some [v] := by
      rw [denoteEvalExprList_cons, hv, denoteEvalExprList_nil]
    refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_cons (fun x hx => (hVar x hx).elim)
      hce (exprReturnListEvals_nil _ _)), ?_⟩
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_returnValues hl]
    refine ⟨rfl, [v], [v], ?_, rfl, ⟨hvb, by simp, trivial⟩, hR1.storage, hR1.logs⟩
    simp [wordNormalize_eq_of_lt (pow_mono_lt hvb hb)]
  · exact ⟨_, stmtEvals_returnValues_reverts hVar hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

/-! ## Top-level storage writes -/

theorem writeUintFieldSlots_scalar {fields : List Field} {name : String} {f : Field}
    {fslot : Nat} {w : Verity.ContractState} {v : Nat}
    (hf : findFieldWithResolvedSlot fields name = some (f, fslot)) (hp : f.packedBits = none)
    (ht : f.isTransient = false) :
    writeUintFieldSlots fields name w [fslot] v =
      w.writePhysicalSlots [wordNormalize fslot] (Verity.Core.Uint256.ofNat v) := by
  simp [writeUintFieldSlots, hf, hp, ht, writeUintSlots]

theorem storageAgrees_write {w : Verity.ContractState} {cs : State} {slot v : Nat}
    (h : StorageAgrees w cs) (hs : slot < 2 ^ 256) (hv : v < 2 ^ 256) :
    StorageAgrees (w.writePhysicalSlots [slot] (Verity.Core.Uint256.ofNat v))
      (cs.storeSlot slot v) := by
  intro q hq
  rw [loadSlot_storeSlot, norm_of_lt hs, norm_of_lt hq, norm_of_lt hv]
  simp only [Verity.ContractState.writePhysicalSlots, List.contains_cons, List.contains_nil,
    Bool.or_false, beq_iff_eq]
  by_cases hqs : q = slot
  · subst hqs
    simp only [↓reduceIte, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
    exact (Nat.mod_eq_of_lt hv).symm
  · rw [if_neg (Ne.symm hqs), if_neg hqs]; exact h q hq

/-- **`f = e`** for a top-level unpacked `uint256` state variable. -/
theorem stmtOK_setStorage {md : Mode} {pre : List MStmt} {e : MExpr} {ce : CExpr}
    {nr : Bool} {name : String} {f : Field} {fslot : Nat} {cf : StorageField}
    (h : ExprOK X S pre e ce 256 nr)
    (hVar : ∀ x, ce ≠ Expr.var x) (hStor : ∀ m n i, ce ≠ Expr.storageRead m n i)
    (hf : findFieldWithResolvedSlot X.fields name = some (f, fslot)) (hp : f.packedBits = none)
    (ht : f.isTransient = false) (hws : findFieldWriteSlots X.fields name = some [fslot])
    (hslot : fslot < 2 ^ 256) (hF : X.ctx.storageField? name = some cf)
    (hs : VeritySolidCore.Bridge.ScalarU256At cf ⟨fslot, hslot⟩)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    StmtOK X S S true false md (pre ++ [.setStorage name e])
      (.assign (LValue.storage name) ce) := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · refine ⟨_, stmtEvals_assign hVar hStor (by simp [LValue.wantsMemoryRefRhs]) hce
      (resolve_storage _ _ _) (write_storage_scalar_uint256 hF hs.layout hvb), ?_⟩
    rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_setStorage hws hv,
      writeUintFieldSlots_scalar hf hp ht, wordNormalize_eq_of_lt hslot]
    refine ⟨rfl, ⟨?_, hR1.locals, hR1.ptrs, hR1.consts, hR1.envs, ?_, hR1.ctxEnv, hR1.errors,
      hR1.frames, hR1.refs, hR1.fb, ⟨by rw [immutables_storeFieldWord]; exact hR1.imm.1, hR1.imm.2⟩,
      hR1.logs.congr rfl (events_storeFieldWord _ _ _), hR1.fmp,
      (fun hc => by rw [hcb] at hc; cases hc), (fun s hsm => by rw [hsa] at hsm; cases hsm)⟩,
      Shape.refl _ _⟩
    · rw [VeritySolidCore.Bridge.storeFieldWord_scalarU256 hs]
      exact storageAgrees_write hR1.storage hslot hvb
    · obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR1.env
      exact ⟨a, b, c, e, f, g, i, j, k, m⟩
  · exact ⟨_, stmtEvals_assign_rhs_reverts hVar hStor (by simp [LValue.wantsMemoryRefRhs]) hrev,
      by rw [execStmtList_append_revertWithData _ hx]; exact hrel⟩

end VeritySolidCore.Direct
