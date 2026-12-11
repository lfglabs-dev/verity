import VeritySolidCore.Direct.GetterRule
import VeritySolidCore.Direct.CoreLocals

/-!
# Direct rules for local variables

SolidCore declares locals (`varDecl`) in the head frame and assigns them in place; the
lowering introduces many (argument temporaries `_ic_arg_i`, hoists `_sol_hoist_i`, return
slots `_ret_…`). The model has no scopes: it binds fresh names (`letVar`) or rebinds
(`assignVar`). A declaration or assignment adds a link to the scope:

* to a model binding (`addLocal`), when the model binds the value (`letVar m e`, or
  `assignVar m e`) or already holds it (an alias of a linked binding);
* to an environment word (`addEnv`): `msg.sender`, `address(this)`, or a constant (a local
  declared without initialiser holds `0`).

An assignment first drops every link on the assigned SolidCore name (`dropC`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Scope operations -/

def DScope.addLocal (S : DScope) (l : LocalLink) : DScope := { S with locals := l :: S.locals }
def DScope.addEnv (S : DScope) (e : String × EnvW) : DScope := { S with envs := e :: S.envs }
def DScope.addFB (S : DScope) (x : String × Nat × Nat) : DScope := { S with fb := x :: S.fb }
def DScope.dropC (S : DScope) (x : String) : DScope :=
  { locals := S.locals.filter (·.c != x), ptrs := S.ptrs.filter (·.c != x), consts := S.consts,
    envs := S.envs.filter (·.1 != x), refs := S.refs.filter (· != x),
    fb := S.fb.filter (·.1 != x), fmp := S.fmp, smallArr := S.smallArr }

theorem DScope.dropC_le (S : DScope) (x : String) : (S.dropC x).Le S :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1, fun _ h => h,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => h, fun _ h => h⟩

theorem DScope.not_mem_cnames_dropC (S : DScope) (x : String) : x ∉ (S.dropC x).cnames := by
  simp [DScope.cnames, DScope.dropC]

theorem DScope.mnames_dropC {S : DScope} {x m : String} (h : m ∉ (S.dropC x).mnames) :
    ∀ l ∈ S.locals, l.m = m → l.c = x := by
  intro l hl hm
  by_contra hc
  exact h (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hc⟩, hm⟩)))

/-! ## The relation under changes of SolidCore's locals -/

/-- The relation only reads the constrained SolidCore names. -/
theorem SRel.relocal {d0 d : DenoteState} {rt rt' : Runtime} (h : SRel X S d0 d rt)
    (hlk : ∀ c ∈ S.cnames, rt'.lookupLocal? c = rt.lookupLocal? c) (hst : rt'.state = rt.state)
    (hne : rt'.locals ≠ []) : SRel X S d0 d rt' := by
  refine ⟨hst ▸ h.storage, fun l hl => ?_, fun p hp => ?_, h.consts, fun e he => ?_, h.env,
    h.ctxEnv, h.errors, hne, fun c hc => ?_, fun x hx => ?_, hst ▸ h.imm,
    h.logs.congr rfl (by rw [hst]), h.fmp, h.cleanBool, h.smallArr⟩
  · rw [hlk _ (mem_cnames_local hl)]; exact h.locals l hl
  · rw [hlk _ (mem_cnames_ptr hp)]; exact h.ptrs p hp
  · rw [hlk _ (mem_cnames_env he)]; exact h.envs e he
  · rw [hlk _ (mem_cnames_ref hc)]; exact h.refs c hc
  · rw [hlk _ (mem_cnames_fb hx)]; exact h.fb x hx

theorem declare_ne_nil (L : LocalEnv) (x : String) (v : Value) : LocalEnv.declare L x v ≠ [] := by
  cases L <;> simp [LocalEnv.declare]

theorem SRel.declare {d0 d : DenoteState} {rt : Runtime} {x : String} (v : Value)
    (h : SRel X S d0 d rt) (hx : x ∉ S.cnames) : SRel X S d0 d (rt.declareLocal x v) :=
  h.relocal (fun c hc => lookup_declare_ne (fun he => hx (he ▸ hc))) rfl (declare_ne_nil _ _ _)

theorem assign_ne_nil {L L' : LocalEnv} {x : String} {v : Value}
    (h : LocalEnv.assign? L x v = some L') : L' ≠ [] := by
  cases L with
  | nil => simp [LocalEnv.assign?] at h
  | cons f L =>
      simp only [LocalEnv.assign?] at h
      split at h
      · cases h; simp
      · split at h <;> first | (cases h; simp) | cases h

theorem SRel.addLocal {d0 d : DenoteState} {rt : Runtime} {l : LocalLink} (h : SRel X S d0 d rt)
    (hl : rt.lookupLocal? l.c = some (l.val (lookupValue d.bindings l.m)))
    (hb : lookupValue d.bindings l.m < 2 ^ l.bits) : SRel X (S.addLocal l) d0 d rt := by
  refine ⟨h.storage, fun l' hl' => ?_, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors,
    h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_cons.mp hl' with rfl | hl'
  · exact ⟨hl, hb⟩
  · exact h.locals l' hl'

theorem SRel.addEnv {d0 d : DenoteState} {rt : Runtime} {e : String × EnvW} (h : SRel X S d0 d rt)
    (he : rt.lookupLocal? e.1 = some (Value.word (e.2.val d0))) :
    SRel X (S.addEnv e) d0 d rt := by
  refine ⟨h.storage, h.locals, h.ptrs, h.consts, fun e' he' => ?_, h.env, h.ctxEnv, h.errors,
    h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_cons.mp he' with rfl | he'
  · exact he
  · exact h.envs e' he'

theorem SRel.addFB {d0 d : DenoteState} {rt : Runtime} {x : String × Nat × Nat} (h : SRel X S d0 d rt)
    (hx : rt.lookupLocal? x.1 = some (Value.fixedBytes x.2.1 x.2.2)) :
    SRel X (S.addFB x) d0 d rt := by
  refine ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors,
    h.frames, h.refs, fun x' hx' => ?_, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_cons.mp hx' with rfl | hx'
  · exact hx
  · exact h.fb x' hx'

/-! ## Environment words -/

def EnvW.mexpr : EnvW → MExpr
  | .sender => .caller
  | .self => .contractAddress
  | .lit k => .literal k
  | .imm n => .immutable n

def EnvW.cexpr : EnvW → CExpr
  | .sender => .caller
  | .self => .self
  | .lit k => .word k
  | .imm n => .immutable n

def EnvW.bits : EnvW → Nat
  | .sender | .self => 160
  | .lit k => k.log2 + 1
  | .imm _ => 256

/-- A constant must be a word. -/
def EnvW.ok : EnvW → Bool
  | .lit k => decide (k < 2 ^ 256)
  | _ => true

def EnvW.isImm : EnvW → Bool
  | .imm _ => true
  | _ => false

theorem EnvW.eval {d0 d : DenoteState} (hE : EnvFixed d0 d) {w : EnvW} (hw : w.ok = true) :
    evalExpr X.oracle X.fields d w.mexpr = some (w.val d0) := by
  cases w with
  | sender => exact congrArg some hE.sender
  | self => exact congrArg some hE.this
  | lit k =>
      simp only [EnvW.ok, decide_eq_true_eq] at hw
      rw [EnvW.mexpr, eval_literal, wordNormalize_eq_of_lt hw]; rfl
  | imm n => exact congrArg some (hE.imm n)

theorem EnvW.val_lt (d0 : DenoteState) {w : EnvW} (hw : w.ok = true) : w.val d0 < 2 ^ w.bits := by
  cases w with
  | sender => exact d0.world.sender.isLt
  | self => exact d0.world.thisAddress.isLt
  | lit k => exact Nat.lt_log2_self
  | imm n => exact (d0.immutable n).isLt

theorem EnvW.core {d0 d : DenoteState} {rt : Runtime} (h : SRel X S d0 d rt) {w : EnvW}
    (hw : w.ok = true) (hi : w.isImm = false) :
    ExprEvals X.ctx rt w.cexpr (Value.word (w.val d0)) rt := by
  cases w with
  | sender => rw [EnvW.cexpr, EnvW.val, ← h.ctxEnv.1]; exact exprEvals_caller _ _
  | self => rw [EnvW.cexpr, EnvW.val, ← h.ctxEnv.2.1]; exact exprEvals_self _ _
  | lit k =>
      simp only [EnvW.ok, decide_eq_true_eq] at hw
      have := exprEvals_word X.ctx rt k
      rwa [normWord_of_lt hw] at this
  | imm _ => simp [EnvW.isImm] at hi

/-- **An environment word** read on both sides. -/
theorem exprOK_env {w : EnvW} (hw : w.ok = true) (hi : w.isImm = false) :
    ExprOK X S [] w.mexpr w.cexpr w.bits true :=
  fun d0 d rt h => Or.inl ⟨d, execStmtList_nil _ _ _, h, _, EnvW.eval h.env hw,
    EnvW.val_lt d0 hw, EnvW.core h hw hi⟩

/-- **`block.timestamp`** read on both sides (when `X.usesTime = true`). -/
theorem exprOK_blockTimestamp (ht : X.usesTime = true) :
    ExprOK X S [] .blockTimestamp (.env .blockTimestamp) 256 true := fun d0 d rt h => by
  have hts : X.ctx.blockEnv.timestamp = d0.world.blockTimestamp.val := h.ctxEnv.2.2 ht
  refine Or.inl ⟨d, execStmtList_nil _ _ _, h, d0.world.blockTimestamp.val,
    by rw [eval_blockTimestamp, h.env.ts], d0.world.blockTimestamp.isLt, ?_⟩
  rw [← hts]
  exact exprEvals_blockTimestamp X.ctx rt (hts ▸ d0.world.blockTimestamp.isLt)

/-- **An environment word** read by the model, against the SolidCore local holding it. -/
theorem exprOK_envLocal {c : String} {w : EnvW} (he : (c, w) ∈ S.envs) (hw : w.ok = true) :
    ExprOK X S [] w.mexpr (Expr.var c) w.bits true :=
  fun d0 d rt h => Or.inl ⟨d, execStmtList_nil _ _ _, h, _, EnvW.eval h.env hw,
    EnvW.val_lt d0 hw, exprEvals_var_word (h.envs _ he)⟩

/-- **A model binding known to hold an environment word**, against SolidCore's read of it. -/
theorem exprOK_constEnv {m : String} {w : EnvW} (hk : (m, w) ∈ S.consts) (hw : w.ok = true)
    (hi : w.isImm = false) :
    ExprOK X S [] (.localVar m) w.cexpr w.bits true :=
  fun d0 d rt h => Or.inl ⟨d, execStmtList_nil _ _ _, h, _, by rw [eval_localVar, h.consts _ hk],
    EnvW.val_lt d0 hw, EnvW.core h hw hi⟩

/-! ## Declarations -/

/-- SolidCore word types (a word is stored as it is, the default is `0`). -/
def isWordTyC : Ty → Bool
  | .uint256 | .address => true
  | _ => false

theorem isWordTyC_coerce {ty : Ty} (h : isWordTyC ty = true) (w : Word) :
    ty.coerceValue? (Value.word w) = some (Value.word w) := by
  cases ty <;> simp_all [isWordTyC] <;> rfl

theorem isWordTyC_default {ty : Ty} (h : isWordTyC ty = true) : ty.defaultValue = Value.word 0 := by
  cases ty <;> simp_all [isWordTyC, Ty.defaultValue]

/-- A declared type holds a word of this width unchanged: `uint256`/`address`, or `bool`
    for a bit. -/
def tyFits (ty : Ty) (bits : Nat) : Bool :=
  isWordTyC ty || (match ty with | .bool => decide (bits ≤ 1) | _ => false)

theorem tyFits_coerce {ty : Ty} {bits w : Nat} (h : tyFits ty bits = true) (hw : w < 2 ^ bits) :
    ty.coerceValue? (Value.word w) = some (Value.word w) := by
  unfold tyFits at h
  cases hc : isWordTyC ty
  · rw [hc, Bool.false_or] at h
    cases ty <;> simp_all
    have h2 : w < 2 := Nat.lt_of_lt_of_le hw (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this)
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl
  · exact isWordTyC_coerce hc w

theorem tyFits_default {ty : Ty} {bits : Nat} (h : tyFits ty bits = true) :
    ty.defaultValue = Value.word 0 := by
  unfold tyFits at h
  cases ty <;> simp_all [isWordTyC, Ty.defaultValue]

theorem declsOf_varDecl (ty : Ty) (x : String) (e : Option CExpr) :
    declsOf (.varDecl ty x e) = [x] := rfl

theorem lookup_declareLocal (rt : Runtime) (x : String) (v : Value) :
    (rt.declareLocal x v).lookupLocal? x = some v := lookup_declare_eq _ _ _

theorem shape_declareLocal {rt : Runtime} {x : String} (v : Value) (hne : rt.locals ≠ []) :
    Shape [x] rt.locals (rt.declareLocal x v).locals :=
  Shape.declare v (List.mem_singleton_self x) hne

/-- `T x;` holds `0` (shadowing any previous binding of `x`). -/
theorem stmtOK_varDeclNone {md : Mode} {ty : Ty} {x : String} {bits : Nat}
    (hty : tyFits ty bits = true) :
    StmtOK X S ((S.dropC x).addEnv (x, .lit 0)) true false md [] (.varDecl ty x none) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_varDecl_none _ _ _ _ _, ?_⟩
  rw [execStmtList_nil, tyFits_default hty]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addEnv
    (lookup_declareLocal _ _ _), shape_declareLocal _ hR.frames⟩

/-- After a SolidCore declaration of `x := v`, with the model binding `m := v`. -/
theorem declBind_cont {d0 d : DenoteState} {rt : Runtime} {m x : String} {bits v : Nat}
    (hR : SRel X S d0 d rt) (hm : m ∉ S.mnames) (hx : x ∉ S.cnames) (hv : v < 2 ^ bits) :
    SRel X (S.addLocal ⟨m, x, bits, false⟩) d0 { d with bindings := bindValue d.bindings m v }
      (rt.declareLocal x (Value.word v)) :=
  ((hR.bind v hm).declare _ hx).addLocal
    (by rw [lookup_declareLocal]; simp [LocalLink.val, lookupValue_bindValue_eq])
    (by simpa [lookupValue_bindValue_eq] using hv)

/-- **`T x = e;`**, the model binding a fresh name to the same value (allows shadowing `x`). -/
theorem stmtOK_declBind {md : Mode} {ty : Ty} {x m : String} {pre : List MStmt} {e : MExpr}
    {ce : CExpr} {bits : Nat} {nr : Bool} (h : ExprOK X S pre e ce bits nr)
    (hty : tyFits ty bits = true) (hm : m ∉ (S.dropC x).mnames) :
    StmtOK X S ((S.dropC x).addLocal ⟨m, x, bits, false⟩) true false md (pre ++ [.letVar m e])
      (.varDecl ty x (some ce)) := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · refine ⟨_, stmtEvals_varDecl_some hce (tyFits_coerce hty hvb), ?_⟩
    rw [execStmtList_append_continue _ hx1, execStmtList_singleton, exec_letVar hv]
    exact ⟨rfl, declBind_cont (hR1.mono (S.dropC_le x)) hm (S.not_mem_cnames_dropC x) hvb,
      shape_declareLocal _ hR1.frames⟩
  · exact ⟨_, stmtEvals_varDecl_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx1]; exact hrel⟩

/-- A model atom reading a binding. -/
def MReads (e : MExpr) (m : String) : Prop := e = .localVar m ∨ e = .param m

theorem MReads.eval {e : MExpr} {m : String} (h : MReads e m) (d : DenoteState) :
    evalExpr X.oracle X.fields d e = some (lookupValue d.bindings m) := by
  rcases h with rfl | rfl
  · exact eval_localVar _
  · exact eval_param _

/-- **`T x = y;`** (an alias): the model already holds the value in `m` (allows shadowing `x`). -/
theorem stmtOK_declAlias {md : Mode} {ty : Ty} {x m : String} {e : MExpr} {ce : CExpr}
    {bits : Nat} (h : ExprOK X S [] e ce bits true) (he : MReads e m)
    (hty : tyFits ty bits = true) :
    StmtOK X S ((S.dropC x).addLocal ⟨m, x, bits, false⟩) true false md []
      (.varDecl ty x (some ce)) := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ := h.cont hR
  rw [execStmtList_nil] at hx1; cases hx1
  rw [he.eval] at hv; cases hv
  refine ⟨_, stmtEvals_varDecl_some hce (tyFits_coerce hty hvb), ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addLocal
    (lookup_declareLocal _ _ _) hvb, shape_declareLocal _ hR.frames⟩

/-- **`T x = msg.sender;`** (or another environment word, allows shadowing `x`). -/
theorem stmtOK_declEnv {md : Mode} {ty : Ty} {x : String} {w : EnvW} {ce : CExpr} {bits : Nat}
    (h : ExprOK X S [] w.mexpr ce bits true) (hw : w.ok = true) (hty : tyFits ty bits = true) :
    StmtOK X S ((S.dropC x).addEnv (x, w)) true false md [] (.varDecl ty x (some ce)) := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ := h.cont hR
  rw [execStmtList_nil] at hx1; cases hx1
  rw [EnvW.eval hR.env hw] at hv; cases hv
  refine ⟨_, stmtEvals_varDecl_some hce (tyFits_coerce hty hvb), ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addEnv
    (lookup_declareLocal _ _ _), shape_declareLocal _ hR.frames⟩

/-! ## Assignments -/

/-- `x` holds a word, by a link of the scope. -/
def DScope.holdsWord (S : DScope) (x : String) : Bool :=
  S.locals.any (fun l => l.c == x && !l.fb32) || S.envs.any (·.1 == x)

theorem SRel.word_of_holds {d0 d : DenoteState} {rt : Runtime} {x : String}
    (h : SRel X S d0 d rt) (hx : S.holdsWord x = true) : ∃ w, rt.lookupLocal? x = some (Value.word w) := by
  simp only [DScope.holdsWord, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hx
  rcases hx with ⟨l, hl, rfl, hfb⟩ | ⟨e, he, rfl⟩
  · have h1 := (h.locals l hl).1
    simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at h1
    exact ⟨_, h1⟩
  · exact ⟨_, h.envs e he⟩

theorem declsOf_assign (lv : LValue) (e : CExpr) : declsOf (.assign lv e) = [] := rfl

/-- After assigning `x`, the relation without the links on `x`. -/
theorem SRel.assignC {d0 d : DenoteState} {rt : Runtime} {x : String} {v : Value} {L' : LocalEnv}
    (h : SRel X S d0 d rt) (hL : LocalEnv.assign? rt.locals x v = some L')
    (hlk : ∀ c, c ≠ x → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c) :
    SRel X (S.dropC x) d0 d { rt with locals := L' } := by
  refine (h.mono (S.dropC_le x)).relocal (fun c hc => ?_) rfl (assign_ne_nil hL)
  have hcx : c ≠ x := fun he => S.not_mem_cnames_dropC x (he ▸ hc)
  exact hlk c hcx

/-- After assigning a word to `x` and binding `m` on the model side. -/
theorem assignBind_cont {d0 d : DenoteState} {rt : Runtime} {m x : String} {bits v : Nat}
    {L' : LocalEnv} (hR : SRel X S d0 d rt) (hm : m ∉ (S.dropC x).mnames)
    (hL : LocalEnv.assign? rt.locals x (Value.word v) = some L')
    (hx' : LocalEnv.lookup? L' x = some (Value.word v))
    (hlk : ∀ c, c ≠ x → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c)
    (hv : v < 2 ^ bits) :
    SRel X ((S.dropC x).addLocal ⟨m, x, bits, false⟩) d0 { d with bindings := bindValue d.bindings m v }
      { rt with locals := L' } :=
  ((hR.assignC hL hlk).bind v hm).addLocal (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx')
    (by simpa [lookupValue_bindValue_eq] using hv)

/-- The model's binding statement: a fresh `letVar` or a rebinding `assignVar`. -/
def MBinds (s : MStmt) (m : String) (e : MExpr) : Prop := s = .letVar m e ∨ s = .assignVar m e

theorem MBinds.exec {s : MStmt} {m : String} {e : MExpr} (h : MBinds s m e) {d : DenoteState}
    {v : Nat} (hv : evalExpr X.oracle X.fields d e = some v) :
    execStmt X.oracle X.fields d s = .continue { d with bindings := bindValue d.bindings m v } := by
  rcases h with rfl | rfl
  · exact exec_letVar hv
  · exact exec_assignVar hv

/-- **`x = e;`**, the model binding `m` to the same value. -/
theorem stmtOK_assignBind {md : Mode} {x m : String} {pre : List MStmt} {s : MStmt} {e : MExpr}
    {ce : CExpr} {bits : Nat} {nr : Bool} (h : ExprOK X S pre e ce bits nr) (hs : MBinds s m e)
    (hVar : ∀ y, ce ≠ Expr.var y) (hStor : ∀ a n i, ce ≠ Expr.storageRead a n i)
    (hxw : S.holdsWord x = true) (hm : m ∉ (S.dropC x).mnames) :
    StmtOK X S ((S.dropC x).addLocal ⟨m, x, bits, false⟩) true false md (pre ++ [s])
      (.assign (LValue.var x) ce) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hxw
  rcases h d0 d rt hR with ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨w1, hw1⟩ := hR1.word_of_holds hxw
    obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word v) hw1
    refine ⟨_, stmtEvals_assign_local hVar hStor hw1 hce hL, ?_⟩
    rw [execStmtList_append_continue _ hx1, execStmtList_singleton, hs.exec hv, declsOf_assign]
    exact ⟨rfl, assignBind_cont hR1 hm hL hx' hlk hvb, Shape.assign hL⟩
  · exact ⟨_, stmtEvals_assign_local_reverts hVar hStor hw0 hrev,
      by rw [execStmtList_append_revertWithData _ hx1]; exact hrel⟩

/-- **`x = y;`** between SolidCore locals, the model doing nothing: `x` takes `y`'s link. -/
theorem stmtOK_assignAliasLocal {md : Mode} {x : String} {l : LocalLink} (hl : l ∈ S.locals)
    (hfb : l.fb32 = false) (hxy : x ≠ l.c) (hxw : S.holdsWord x = true) :
    StmtOK X S ((S.dropC x).addLocal ⟨l.m, x, l.bits, false⟩) true false md []
      (.assign (LValue.var x) (Expr.var l.c)) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hxw
  obtain ⟨hy, hb⟩ := hR.locals l hl
  simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hy
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (lookupValue d.bindings l.m)) hw0
  refine ⟨_, stmtEvals_assign_var_var hw0 hy hL, ?_⟩
  rw [execStmtList_nil, declsOf_assign]
  exact ⟨rfl, (hR.assignC hL hlk).addLocal (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx') hb,
    Shape.assign hL⟩

/-- **`x = y;`** where `y` holds an environment word. -/
theorem stmtOK_assignAliasEnv {md : Mode} {x y : String} {w : EnvW} (he : (y, w) ∈ S.envs)
    (hxy : x ≠ y) (hxw : S.holdsWord x = true) :
    StmtOK X S ((S.dropC x).addEnv (x, w)) true false md []
      (.assign (LValue.var x) (Expr.var y)) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hxw
  have hy := hR.envs _ he
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (w.val d0)) hw0
  refine ⟨_, stmtEvals_assign_var_var hw0 hy hL, ?_⟩
  rw [execStmtList_nil, declsOf_assign]
  exact ⟨rfl, (hR.assignC hL hlk).addEnv (by simpa [Runtime.lookupLocal?] using hx'),
    Shape.assign hL⟩

end VeritySolidCore.Direct
