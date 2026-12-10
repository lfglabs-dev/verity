import VeritySolidCore.Direct.LocalRules
import VeritySolidCore.Direct.CoreCalls

/-!
# Direct rule for internal calls

The importer inlines every internal call; SolidCore keeps most of them as framed calls
`captureReturn ts (internalCall ts g [var a₁, …])` (argument temporaries are declared just
before). The rule relates the model's inlined slice `msG` to the callee's body in a fresh
callee scope:

* each callee parameter is linked to what the caller's argument local is linked to (a model
  binding, or an environment word);
* the callee body is checked in callee mode: its SolidCore `return e` is the model's slice
  continuing, with the returned word the value of the model expression `cr`;
* the inlined slice must not write any binding the caller's scope constrains (a static check
  on `stmtListAssignedVars`), so the caller's links survive the call;
* after the call the caller's locals are restored (`internalCallFinish`) and the returned
  word is written into the target local, which is then linked to the model binding holding
  the returned value.

Non-recursive callees only: the callee's certificate is part of the caller's, so a
certificate is a finite unfolding of the call graph.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-- What a callee parameter is linked to: a caller link to a model binding, an environment
    word, or (a `T storage` parameter) a caller's linked storage pointer. -/
inductive ArgSrc where
  | loc (l : LocalLink)
  | env (w : EnvW)
  | ptr (p : PtrLink)
  deriving Repr

/-- The callee's scope: its parameters, linked as the caller's arguments. -/
def calleeScope (ps : List BindingDecl) (srcs : List ArgSrc) (fmp : Option Nat := none)
    (smallArr : List Nat := []) (consts : List (String × EnvW) := []) : DScope where
  locals := (ps.zip srcs).filterMap fun q => match q.2 with
    | .loc l => some ⟨l.m, q.1.name, l.bits, l.fb32⟩
    | .env _ | .ptr _ => none
  ptrs := (ps.zip srcs).filterMap fun q => match q.2 with
    | .ptr p => some { p with c := q.1.name }
    | .loc _ | .env _ => none
  consts := consts
  envs := (ps.zip srcs).filterMap fun q => match q.2 with
    | .loc _ | .ptr _ => none
    | .env w => some (q.1.name, w)
  fmp := fmp
  smallArr := smallArr

/-- The caller's argument locals carry these sources. -/
def ArgsLinked (S : DScope) : List String → List ArgSrc → Prop
  | [], [] => True
  | a :: as, .loc l :: ss => l ∈ S.locals ∧ l.c = a ∧ ArgsLinked S as ss
  | a :: as, .env w :: ss => (a, w) ∈ S.envs ∧ w.ok = true ∧ ArgsLinked S as ss
  | a :: as, .ptr p :: ss => p ∈ S.ptrs ∧ p.c = a ∧ ArgsLinked S as ss
  | _, _ => False

/-- The word a source carries (`0` for a pointer). -/
def ArgSrc.val (d0 d : DenoteState) : ArgSrc → Nat
  | .loc l => lookupValue d.bindings l.m
  | .env w => w.val d0
  | .ptr _ => 0

/-- The SolidCore value a source passes: its word (or `fixedBytes 32`), or the pointer. -/
def ArgSrc.cv (d0 d : DenoteState) : ArgSrc → Value
  | .loc l => l.val (lookupValue d.bindings l.m)
  | .env w => Value.word (w.val d0)
  | .ptr p => Value.storageSlotRef (p.slotAt d) p.layout

theorem argVals_of {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∀ {as : List String} {srcs : List ArgSrc}, ArgsLinked S as srcs →
      ArgVals X.ctx rt as (srcs.map (ArgSrc.cv d0 d))
  | [], [], _ => trivial
  | a :: as, .loc l :: ss, ⟨hl, hc, hs⟩ => by
      have hloc := hc ▸ (hR.locals l hl).1
      refine ⟨?_, argVals_of hR hs⟩
      cases hfb : l.fb32 <;> simp only [ArgSrc.cv, LocalLink.val, hfb] at hloc ⊢
      · exact evalRefArg_word hloc
      · exact evalRefArg_fb hloc
  | a :: as, .env w :: ss, ⟨he, _, hs⟩ => ⟨evalRefArg_word (hR.envs _ he), argVals_of hR hs⟩
  | a :: as, .ptr p :: ss, ⟨hp, hc, hs⟩ =>
      ⟨evalRefArg_slot (hc ▸ hR.ptr_base hp), argVals_of hR hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem argsLinked_length : ∀ {as : List String} {srcs : List ArgSrc}, ArgsLinked S as srcs →
    as.length = srcs.length
  | [], [], _ => rfl
  | _ :: _, .loc _ :: _, ⟨_, _, h⟩ | _ :: _, .env _ :: _, ⟨_, _, h⟩
  | _ :: _, .ptr _ :: _, ⟨_, _, h⟩ => by
      simp [argsLinked_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem argPtr_mem : ∀ {as : List String} {srcs : List ArgSrc}, ArgsLinked S as srcs →
    ∀ p, ArgSrc.ptr p ∈ srcs → p ∈ S.ptrs
  | [], [], _, _, h => by cases h
  | _ :: as, s :: ss, h, p, hp => by
      rcases List.mem_cons.mp hp with he | hm
      · subst he; exact h.1
      · cases s with
        | loc _ => exact argPtr_mem h.2.2 p hm
        | env _ => exact argPtr_mem h.2.2 p hm
        | ptr _ => exact argPtr_mem h.2.2 p hm
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- A lookup in a frame built from a list with distinct keys. -/
theorem frame_lookup_map {α : Type} {L : List α} {key : α → String} {v : α → Value}
    (rest : Frame) (hnd : (L.map key).Nodup) {q : α} (hq : q ∈ L) :
    Frame.lookup? (L.map (fun q => (key q, v q)) ++ rest) (key q) = some (v q) := by
  induction L with
  | nil => cases hq
  | cons a L ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [Frame.lookup?]
      · have hne : key a ≠ key q := fun h => hnd.1 (h ▸ List.mem_map_of_mem hq)
        simp only [List.map_cons, List.cons_append, Frame.lookup?, hne, ↓reduceIte]
        exact ih hnd.2 hq

theorem zip_fst_nodup {ps : List BindingDecl} {srcs : List ArgSrc} (hlen : ps.length = srcs.length)
    (hnd : (ps.map (·.name)).Nodup) : ((ps.zip srcs).map (·.1.name)).Nodup := by
  have : (ps.zip srcs).map (·.1) = ps := List.map_fst_zip (by omega)
  have h2 : (ps.zip srcs).map (·.1.name) = ((ps.zip srcs).map (·.1)).map (·.name) := by simp
  rw [h2, this]; exact hnd

theorem argVal_lt {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∀ {as : List String} {srcs : List ArgSrc}, ArgsLinked S as srcs →
      ∀ l ∈ srcs, ∀ ll, l = .loc ll → lookupValue d.bindings ll.m < 2 ^ ll.bits
  | [], [], _, _, h, _, _ => by cases h
  | a :: as, s :: ss, h, l, hl, ll, he => by
      rcases List.mem_cons.mp hl with h1 | h2
      · subst h1; subst he; exact (hR.locals ll h.1).2
      · cases s with
        | loc _ => exact argVal_lt hR h.2.2 l h2 ll he
        | env _ => exact argVal_lt hR h.2.2 l h2 ll he
        | ptr _ => exact argVal_lt hR h.2.2 l h2 ll he
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

/-- The relation in the callee's fresh frame. -/
theorem SRel.callee {d0 d : DenoteState} {rt : Runtime} {ps : List BindingDecl}
    {as : List String} {srcs : List ArgSrc} (hR : SRel X S d0 d rt)
    (hl : ArgsLinked S as srcs) (hlen : ps.length = srcs.length) (hnd : (ps.map (·.name)).Nodup)
    (rest : Frame) :
    SRel X (calleeScope ps srcs S.fmp S.smallArr S.consts) d0 d
      { rt with locals := [((ps.zip srcs).map fun q => (q.1.name, q.2.cv d0 d)) ++ rest] } := by
  have hnd' := zip_fst_nodup hlen hnd
  refine ⟨hR.storage, fun l' hl' => ?_, fun p' hp' => ?_,
    hR.consts, fun e he => ?_, hR.env, hR.ctxEnv, hR.errors,
    List.cons_ne_nil _ _, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, hR.imm, hR.logs, hR.fmp, hR.cleanBool, hR.smallArr⟩
  · obtain ⟨q, hq, hql⟩ := List.mem_filterMap.mp hl'
    obtain ⟨p, s⟩ := q
    cases s with
    | env _ | ptr _ => cases hql
    | loc ll =>
        cases hql
        have hk := frame_lookup_map (key := fun q : BindingDecl × ArgSrc => q.1.name)
          (v := fun q => q.2.cv d0 d) rest hnd' hq
        refine ⟨by simp only [Runtime.lookupLocal?, LocalEnv.lookup?]; rw [hk]; rfl,
          argVal_lt hR hl _ (List.of_mem_zip hq).2 ll rfl⟩
  · obtain ⟨q, hq, hql⟩ := List.mem_filterMap.mp hp'
    obtain ⟨p, s⟩ := q
    cases s with
    | loc _ | env _ => cases hql
    | ptr pp =>
        cases hql
        have hk := frame_lookup_map (key := fun q : BindingDecl × ArgSrc => q.1.name)
          (v := fun q => q.2.cv d0 d) rest hnd' hq
        refine ⟨by simp only [Runtime.lookupLocal?, LocalEnv.lookup?]; rw [hk]; rfl,
          (hR.ptrs pp (argPtr_mem hl pp (List.of_mem_zip hq).2)).2⟩
  · obtain ⟨q, hq, hql⟩ := List.mem_filterMap.mp he
    obtain ⟨p, s⟩ := q
    cases s with
    | loc _ | ptr _ => cases hql
    | env w =>
        cases hql
        have hk := frame_lookup_map (key := fun q : BindingDecl × ArgSrc => q.1.name)
          (v := fun q => q.2.cv d0 d) rest hnd' hq
        simp only [Runtime.lookupLocal?, LocalEnv.lookup?]; rw [hk]; rfl

/-- A source that is a `bool` word: a link of width at most 1, or the constant 0 or 1. -/
def ArgSrc.boolOK : ArgSrc → Bool
  | .loc l => decide (l.bits ≤ 1)
  | .env (.lit k) => decide (k < 2)
  | .env _ => false
  | .ptr _ => false

/-- A parameter type against an argument source: a word type, `bool` from a `bool` word,
    `bytes32` from a `fb32` local, or a pointer (which `bindArgRef?` keeps). -/
def ArgSrc.paramOK (p : BindingDecl) : ArgSrc → Prop
  | .ptr _ => True
  | .loc l => if l.fb32 then p.ty = Ty.fixedBytes 32 ∧ l.bits ≤ 256
      else (p.ty = Ty.uint256 ∨ p.ty = Ty.address) ∨ (p.ty = Ty.bool ∧ (ArgSrc.loc l).boolOK = true)
  | s => (p.ty = Ty.uint256 ∨ p.ty = Ty.address) ∨ (p.ty = Ty.bool ∧ s.boolOK = true)

/-- Parameter types against argument sources. -/
def ParamSrcs : List BindingDecl → List ArgSrc → Prop
  | [], [] => True
  | p :: ps, s :: ss => s.paramOK p ∧ ParamSrcs ps ss
  | _, _ => False

/-- A word source binds to a parameter of a type that keeps it. -/
theorem paramOK_word {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt)
    {p : BindingDecl} {s : ArgSrc} (hp : s.paramOK p) (hnp : ∀ q, s ≠ .ptr q)
    (hnf : ∀ l, s = .loc l → l.fb32 = false) (hl : ∀ l, s = .loc l → l ∈ S.locals) :
    (p.ty = Ty.uint256 ∨ p.ty = Ty.address) ∨ (p.ty = Ty.bool ∧ s.val d0 d < 2) := by
  cases s with
  | ptr q => exact absurd rfl (hnp q)
  | loc l =>
      have hf := hnf l rfl
      simp only [ArgSrc.paramOK, hf, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hp with hp | ⟨hb, hs⟩
      · exact Or.inl hp
      · refine Or.inr ⟨hb, ?_⟩
        have h1 := (hR.locals l (hl l rfl)).2
        simp only [ArgSrc.boolOK, decide_eq_true_eq] at hs
        exact Nat.lt_of_lt_of_le h1 (by simpa using Nat.pow_le_pow_right (by decide) hs)
  | env w =>
      rcases hp with hp | ⟨hb, hs⟩
      · exact Or.inl hp
      · refine Or.inr ⟨hb, ?_⟩
        cases w with
        | lit k => simpa [ArgSrc.boolOK, ArgSrc.val, EnvW.val] using hs
        | sender => simp [ArgSrc.boolOK] at hs
        | self => simp [ArgSrc.boolOK] at hs
        | imm _ => simp [ArgSrc.boolOK] at hs

theorem bindArgsRef_srcs {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∀ {ps : List BindingDecl} {as : List String} {srcs : List ArgSrc}, ParamSrcs ps srcs →
      ArgsLinked S as srcs → BindingDecl.bindArgsRef? ps (srcs.map (ArgSrc.cv d0 d)) =
        some ((ps.zip srcs).map fun q => (q.1.name, q.2.cv d0 d))
  | [], [], [], _, _ => rfl
  | p :: ps, a :: as, .ptr q :: ss, ⟨_, hps⟩, ⟨_, _, hl⟩ => by
      simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, ArgSrc.cv,
        bindArgsRef_srcs hR hps hl]
  | p :: ps, a :: as, .loc l :: ss, ⟨hp, hps⟩, ⟨hm, hc, hl⟩ => by
      cases hfb : l.fb32 with
      | false =>
          have hf := coerce_fit (paramOK_word hR hp (fun _ h => nomatch h)
            (fun _ h => by cases h; exact hfb) (fun _ h => by cases h; exact hm))
          simp only [ArgSrc.val] at hf
          simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, ArgSrc.cv,
            LocalLink.val, hfb, hf, bindArgsRef_srcs hR hps hl]
      | true =>
          simp only [ArgSrc.paramOK, hfb, ↓reduceIte] at hp
          have hw256 := pow_mono_lt (hR.locals l hm).2 hp.2
          simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, ArgSrc.cv,
            LocalLink.val, hfb, hp.1, Ty.coerceValue?, normWord_of_lt hw256,
            bindArgsRef_srcs hR hps hl]
  | p :: ps, a :: as, .env w :: ss, ⟨hp, hps⟩, ⟨hm, hc, hl⟩ => by
      have hf := coerce_fit (paramOK_word hR hp (fun _ h => nomatch h)
        (fun _ h => nomatch h) (fun _ h => nomatch h))
      simp only [ArgSrc.val] at hf
      simp [BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, ArgSrc.cv,
        hf, bindArgsRef_srcs hR hps hl]
  | [], [], _ :: _, h, _ => h.elim
  | [], _ :: _, [], _, hl => hl.elim
  | [], _ :: _, _ :: _, h, _ => h.elim
  | _ :: _, [], [], h, _ => h.elim
  | _ :: _, [], s :: _, _, hl => by cases s <;> exact hl.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

/-- The callee's frame. -/
theorem calleeFrame {G : InternalFunction} {srcs : List ArgSrc} {as : List String}
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) (hps : ParamSrcs G.params srcs)
    (hl : ArgsLinked S as srcs) :
    G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) =
      some (((G.params.zip srcs).map fun q => (q.1.name, q.2.cv d0 d)) ++
        G.returnDefaultBindings) := by
  rw [InternalFunction.initialFrame?, bindArgsRef_srcs hR hps hl]

/-- The caller's relation after a callee whose slice wrote none of the caller's names. -/
theorem SRel.restore {d0 d d' : DenoteState} {rt rt' : Runtime} {msG : List MStmt}
    (hR : SRel X S d0 d rt) (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hst : StorageAgrees d'.world rt'.state) (hE : EnvFixed d0 d') (herr : d'.errors = X.errs)
    (himm : rt'.state.immutables = X.imm0) (hlog : LogsRel X d' rt')
    (hcb : X.cleanBoolSlots = true → CleanBoolSlots d'.world)
    (fmp' : Option Nat := none)
    (hfmp : ∀ fp, fmp' = some fp → (d'.world.memory 64).val = fp ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent d'.world := by intro _ h; cases h)
    (sa' : List Nat := []) (hsa : ∀ s ∈ sa', SmallArraySlot d'.world s := by intro _ h; cases h) :
    SRel X { S with fmp := fmp', smallArr := sa' } d0 d' { rt' with locals := rt.locals } := by
  have hb : ∀ n ∈ S.mnames, lookupValue d'.bindings n = lookupValue d.bindings n :=
    fun n hn => execStmtList_preserves_unwritten_binding (hfresh n hn) hx
  have hs : ∀ p ∈ S.ptrs, p.slotAt d' = p.slotAt d := fun p hp => by
    unfold PtrLink.slotAt
    cases hq : p.src with
    | none => rfl
    | some m =>
        dsimp only
        rw [hb m (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hq⟩))]
  refine ⟨hst, fun l hl => ?_, fun p hp => ?_, fun k hk => ?_, fun e he => hR.envs e he,
    hE, hR.ctxEnv, herr, hR.frames, fun c hc => hR.refs c hc, fun x hx => hR.fb x hx,
    ⟨himm, hR.imm.2⟩, hlog, hfmp, hcb, hsa⟩
  · rw [hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hl)))]
    exact hR.locals l hl
  · rw [hs p hp]; exact hR.ptrs p hp
  · rw [hb _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk)))]
    exact hR.consts k hk

/-- The statement shape of a call. -/
def callStmt (ts : List String) (g : String) (as : List String) : CStmt :=
  .captureReturn ts (.internalCall ts g (as.map Expr.var))

/-- Entering the callee: the argument words, the frame, and the relation in it. -/
theorem call_enter {d0 d : DenoteState} {rt : Runtime} {as : List String}
    {G : InternalFunction} {srcs : List ArgSrc} (hR : SRel X S d0 d rt)
    (hps : ParamSrcs G.params srcs) (hnd : (G.params.map (·.name)).Nodup)
    (hlen : G.params.length = srcs.length) (hl : ArgsLinked S as srcs) :
    ∃ frame, Expr.evalRefArgList X.ctx rt (as.map Expr.var) =
        pure (srcs.map (ArgSrc.cv d0 d), rt) ∧
      G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some frame ∧
      SRel X (calleeScope G.params srcs S.fmp S.smallArr S.consts) d0 d { rt with locals := [frame] } :=
  ⟨_, evalRefArgList_vals (argVals_of hR hl), calleeFrame hR hps hl, hR.callee hl hlen hnd _⟩

/-- The static side conditions of a call. -/
structure CallOK (X : DCtx) (S : DScope) (g : String) (as : List String) (G : InternalFunction)
    (srcs : List ArgSrc) (msG : List MStmt) : Prop where
  lookup : X.table.lookup? g = some G
  params : ParamSrcs G.params srcs
  nodup : (G.params.map (·.name)).Nodup
  len : G.params.length = srcs.length
  links : ArgsLinked S as srcs
  checked : X.ctx.checked = true
  fresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG

theorem declsOf_call (ts : List String) (g : String) (as : List String) :
    declsOf (callStmt ts g as) = [] := rfl

/-- **A call to a void callee**, its slice inlined by the model. -/
theorem stmtOK_callVoid {md : Mode} {g : String} {as : List String} {G : InternalFunction}
    {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {ftG rvG : Bool}
    (hc : CallOK X S g as G srcs msG) (hG : G.returns = [])
    (hbody : StmtOK X (calleeScope G.params srcs S.fmp S.smallArr S.consts) SG' ftG rvG (.callee []) msG G.body) :
    StmtOK X S { S with fmp := if rvG then none else SG'.fmp, smallArr := SG'.smallArr }
      true false md msG (callStmt [] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_normal_void hG _ _)) nofun, rfl, ?_, Shape.refl _ _⟩
    exact hR.restore hx hc.fresh ho.2.1.storage ho.2.1.env ho.2.1.errors ho.2.1.imm.1
      ho.2.1.logs ho.2.1.cleanBool (if rvG then none else SG'.fmp)
      (fun fp hfp => by cases rvG with | true => cases hfp | false => exact ho.2.1.fmp fp hfp)
      SG'.smallArr ho.2.1.smallArr
  case «continue».returned d' rt' vs =>
    obtain ⟨hrv, ⟨ws, hws, hvs, _⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [] := by
      simp only [List.map_nil, denoteEvalExprList_nil, Option.some.injEq] at hws; exact hws.symm
    subst hw; subst hvs; subst hrv
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_void hG _ _)) nofun, rfl,
      hR.restore hx hc.fresh hst hE herr himm hlog hcb none (by intro _ h; cases h) SG'.smallArr hsa,
      Shape.refl _ _⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩

theorem calleeScope_le_fmp (ps : List BindingDecl) (srcs : List ArgSrc) (fmp : Option Nat)
    (sa : List Nat := []) (cs : List (String × EnvW) := []) :
    (calleeScope ps srcs none sa []).Le (calleeScope ps srcs fmp sa cs) :=
  ⟨fun _ h => h, fun _ h => h, (fun _ h => by cases h), fun _ h => h, fun _ h => h, fun _ h => h,
   (fun _ h => by cases h), fun _ h => h⟩

theorem calleeScope_le_fmp_consts (ps : List BindingDecl) (srcs : List ArgSrc) (fmp : Option Nat)
    (sa : List Nat := []) (cs : List (String × EnvW) := []) :
    (calleeScope ps srcs none sa cs).Le (calleeScope ps srcs fmp sa cs) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   (fun _ h => by cases h), fun _ h => h⟩

/-- **A call returning one word** into the target local `t`, which then holds the model
    binding `m` the inlined slice computed. -/
theorem stmtOK_callOne {md : Mode} {g t m : String} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {rvG : Bool}
    {bits : Nat} (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) (ht : S.holdsWord t = true)
    (hbody : StmtOK X (calleeScope G.params srcs none S.smallArr S.consts) SG' false rvG
      (.callee [(.localVar m, bits)]) msG G.body) :
    StmtOK X S { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ (hRG.mono (calleeScope_le_fmp_consts _ _ _ _ _))
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  obtain ⟨w0, hw0⟩ := hR.word_of_holds ht
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [lookupValue d'.bindings m] := by
      simp only [List.map_cons, List.map_nil] at hws
      rw [denoteEvalExprList_cons, eval_localVar, denoteEvalExprList_nil] at hws
      simp at hws
      exact hws.symm
    subst hw; subst hvs
    obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m)) hw0
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_one hG hb hw0 hL)) nofun, rfl, ?_, Shape.assign hL⟩
    have hR' := hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb none
      (by intro _ h; cases h) SG'.smallArr hsa
    exact (hR'.assignC (rt := { rt' with locals := rt.locals }) hL hlk).addLocal
      (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx') hfit.1
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' => exact absurd ho.1 Bool.false_ne_true

/-! ## Returns inside a callee -/

/-- **`return e;`** inside a callee: SolidCore returns the word, the model's inlined slice
    continues with the value in `e`. -/
theorem stmtOK_retCallee {pre : List MStmt} {e : MExpr} {ce : CExpr}
    {bits bitsR : Nat} {nr : Bool} (h : ExprOK X S pre e ce bits nr) (hb : bits ≤ bitsR)
    (hVar : ∀ x, ce = Expr.var x → False) :
    StmtOK X S S false true (.callee [(e, bitsR)]) pre (.returnValues [ce]) := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hce⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_cons (fun x hx => (hVar x hx).elim)
      hce (exprReturnListEvals_nil _ _)), ?_⟩
    rw [hx]
    refine ⟨rfl, ⟨⟨[v], ?_, rfl, ⟨pow_mono_lt hvb hb, trivial⟩⟩, hR1.storage, hR1.env, hR1.errors, hR1.imm.1,
      hR1.logs, hR1.cleanBool, hR1.smallArr⟩⟩
    simp [denoteEvalExprList_cons, hv]
  · exact ⟨_, stmtEvals_returnValues_reverts hVar hrev, by rw [hx]; exact hrel⟩

/-- **`return;`** inside a void callee. -/
theorem stmtOK_retVoid : StmtOK X S S false true (.callee []) [] (.returnValues []) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_nil _ _), ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, ⟨⟨[], rfl, rfl, trivial⟩, hR.storage, hR.env, hR.errors, hR.imm.1, hR.logs,
    hR.cleanBool, hR.smallArr⟩⟩

/-! ## Returning a local -/

theorem memRef_none_of_holds {d0 d : DenoteState} {rt : Runtime} {c : String}
    (hR : SRel X S d0 d rt) (hc : S.holdsWord c = true) :
    ∀ x, Expr.var c = Expr.var x → rt.lookupMemoryRef? x = none := by
  intro x hx
  cases hx
  obtain ⟨w, hw⟩ := hR.word_of_holds hc
  exact lookupMemoryRef_word hw

/-- **`return x;`** of a SolidCore local holding a word (entry function). -/
theorem stmtOK_return1Var {pre : List MStmt} {e : MExpr} {c : String} {bits : Nat}
    (h : ExprOK X S pre e (.var c) bits true) (hb : bits ≤ 256) (hc : S.holdsWord c = true) :
    StmtOK X S S false false (.entry [(bits, 0)]) (pre ++ [.returnValues [e]]) (.returnValues [.var c]) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, v, hv, hvb, hce⟩ := h.cont hR
  have hl : evalExprList X.oracle X.fields d1 [e] = some [v] := by
    rw [denoteEvalExprList_cons, hv, denoteEvalExprList_nil]
  refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_cons (memRef_none_of_holds hR hc)
    hce (exprReturnListEvals_nil _ _)), ?_⟩
  rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_returnValues hl]
  refine ⟨rfl, [v], [v], ?_, rfl, ⟨hvb, by simp, trivial⟩, hR1.storage, hR1.logs⟩
  simp [wordNormalize_eq_of_lt (pow_mono_lt hvb hb)]

/-- **`return x;`** of a SolidCore local inside a callee. -/
theorem stmtOK_retCalleeVar {pre : List MStmt} {e : MExpr} {c : String}
    {bits bitsR : Nat} (h : ExprOK X S pre e (.var c) bits true) (hb : bits ≤ bitsR)
    (hc : S.holdsWord c = true) :
    StmtOK X S S false true (.callee [(e, bitsR)]) pre (.returnValues [.var c]) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, v, hv, hvb, hce⟩ := h.cont hR
  refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_cons (memRef_none_of_holds hR hc)
    hce (exprReturnListEvals_nil _ _)), ?_⟩
  rw [hx]
  refine ⟨rfl, ⟨⟨[v], ?_, rfl, ⟨pow_mono_lt hvb hb, trivial⟩⟩, hR1.storage, hR1.env, hR1.errors, hR1.imm.1,
      hR1.logs, hR1.cleanBool, hR1.smallArr⟩⟩
  simp [denoteEvalExprList_cons, hv]

end VeritySolidCore.Direct
