-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemStruct

/-!
# Memory-struct internal call rules (`VscExt.MemCalls`)

Proves soundness of the two internal-call rules over `StmtOKM`:
* **L5 consumer call (`stmtOKM_memCallCons`)**: void internal call passing scalar and/or flat
  memory-struct arguments (`MemArgSrc`), where every memory-struct parameter enters **frozen**,
  `memParamsOK G` + `frameS` guarantee `MemFrame rt rt'` (no-escape, no mutation of caller memory),
  and L4 (`asgL`) guarantees unwritten model fields survive.
* **L6 producer call (`stmtOKM_memCallProd`)**: internal call returning a single flat value-field
  memory struct (`G.returns = [b]`, `producerOK st.table fuel G = true`), whose body splits as
  `pre ++ [.memoryLocalize ty' b.name] ++ rest` (either fallthrough or trailing `returnValues [.var b.name]`).
  `producer_fresh_sound` gives `MemFrame rt rt'` and `rt.nextMemory ≤ id < rt'.nextMemory`, so the
  caller target `h` receives an **unfrozen**, provably unique link while all other caller links survive.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## Mixed scalar + memory-struct argument sources (`MemArgSrc`) -/

/-- Source for one argument of an internal call in the memory-struct layer:
    either a non-pointer scalar `ArgSrc` or a live memory-struct local `c` in `M`. -/
inductive MemArgSrc where
  | scalar (a : ArgSrc)
  | mem (c : String)
  deriving Repr

/-- Boolean check that caller argument variables `as` match `srcs` in `(S, M)`. -/
def mArgsLinkedB (S : DScope) (M : List MemLinkSpec) : List String → List MemArgSrc → Bool
  | [], [] => true
  | a :: as, .scalar s :: ss =>
      argsLinkedB S [a] [s] && argSrcNonPtr s && mArgsLinkedB S M as ss
  | a :: as, .mem c :: ss =>
      c == a && (memFind? M c).isSome && mArgsLinkedB S M as ss
  | _, _ => false

/-- Boolean check that callee parameters `ps` match argument sources `srcs`. -/
def mParamSrcsB : List BindingDecl → List MemArgSrc → Bool
  | [], [] => true
  | p :: ps, .scalar s :: ss =>
      paramSrcsB [p] [s] && !p.isStorageRef && mParamSrcsB ps ss
  | p :: ps, .mem _ :: ss =>
      flatTy p.ty && !p.isStorageRef && mParamSrcsB ps ss
  | _, _ => false

/-- Callee scalar scope built from mixed argument sources. -/
def calleeScopeM (ps : List BindingDecl) (srcs : List MemArgSrc) (fmp : Option Nat := none)
    (smallArr : List Nat := []) (consts : List (String × EnvW) := []) : DScope where
  locals := (ps.zip srcs).filterMap fun q => match q.2 with
    | .scalar (.loc l) => some ⟨l.m, q.1.name, l.bits, l.fb32⟩
    | _ => none
  ptrs := []
  consts := consts
  envs := (ps.zip srcs).filterMap fun q => match q.2 with
    | .scalar (.env w) => some (q.1.name, w)
    | _ => none
  fmp := fmp
  smallArr := smallArr

/-- Callee memory-struct scope built from mixed argument sources: every passed memory struct
    enters **frozen** (`frozen := true`). -/
def calleeMemLinks (M : List MemLinkSpec) (ps : List BindingDecl) (srcs : List MemArgSrc) :
    List MemLinkSpec :=
  (ps.zip srcs).filterMap fun q => match q.2 with
    | .mem c => (memFind? M c).map fun l => { l with c := q.1.name, frozen := true }
    | .scalar _ => none

/-! ## Argument evaluation, frame binding, and callee entry -/

private theorem evalRefArg_memRef {ctx : Context} {rt : Runtime} {a : String} {id : Nat}
    (h : rt.lookupLocal? a = some (.memoryRef id)) :
    Expr.evalRefArg ctx rt (.var a) = pure (.memoryRef id, rt) := by
  simp [Expr.evalRefArg, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, h]

private theorem notStorageRef_of_nonPtr {d0 d : DenoteState} {s : ArgSrc}
    (h : argSrcNonPtr s = true) : NotStorageRefVal (s.cv d0 d) := by
  cases s with
  | loc l => cases hfb : l.fb32 <;> simp [ArgSrc.cv, LocalLink.val, hfb, NotStorageRefVal]
  | env _ => simp [ArgSrc.cv, NotStorageRefVal]
  | ptr _ => simp [argSrcNonPtr] at h

private theorem frame_lookup_of_mem_nodup {bs rest : Frame} {k : String} {v : Value}
    (hnd : (bs.map (·.1)).Nodup) (hm : (k, v) ∈ bs) :
    Frame.lookup? (bs ++ rest) k = some v := by
  induction bs with
  | nil => cases hm
  | cons p tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp [Frame.lookup?]
      · have hne : p.1 ≠ k := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(k, v), hm', rfl⟩)
        simp only [List.cons_append, Frame.lookup?, hne, ↓reduceIte]
        exact ih hnd.2 hm'

private theorem frame_lookup_append_right {bs rest : Frame} {k : String}
    (hnot : k ∉ bs.map (·.1)) : Frame.lookup? (bs ++ rest) k = Frame.lookup? rest k := by
  induction bs with
  | nil => rfl
  | cons p tl ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.cons_append, Frame.lookup?, Ne.symm hnot.1, ↓reduceIte]
      exact ih hnot.2

private theorem mArgs_eval_and_bind {X : DCtx} {S : DScope} {M : List MemLinkSpec}
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) (hM : MRel M d rt) :
    ∀ {ps : List BindingDecl} {as : List String} {srcs : List MemArgSrc},
      mParamSrcsB ps srcs = true → mArgsLinkedB S M as srcs = true →
      ∃ vs bs,
        ArgVals X.ctx rt as vs ∧
        BindingDecl.bindArgsRef? ps vs = some bs ∧
        bs.map (·.1) = ps.map (·.name) ∧
        (∀ kv ∈ bs, NotStorageRefVal kv.2) ∧
        (∀ p s, (p, s) ∈ ps.zip srcs →
          match s with
          | .scalar a => (p.name, a.cv d0 d) ∈ bs ∧ (∀ l, a = .loc l → l ∈ S.locals)
          | .mem c => ∃ l id, memFind? M c = some l ∧ l ∈ M ∧ l.c = c ∧
              rt.lookupLocal? c = some (.memoryRef id) ∧ (p.name, .memoryRef id) ∈ bs)
  | [], [], [], _, _ => ⟨[], [], trivial, rfl, rfl, nofun, fun _ _ h => by cases h⟩
  | p :: ps, a :: as, .scalar s :: ss, hp, hl => by
      simp only [mParamSrcsB, mArgsLinkedB, Bool.and_eq_true] at hp hl
      obtain ⟨vs, bs, hav, hba, hmap, hns, hmem⟩ := mArgs_eval_and_bind hR hM hp.2 hl.2
      have hL1 : ArgsLinked S [a] [s] := argsLinkedB_sound hl.1.1
      have hP1 : ParamSrcs [p] [s] := paramSrcsB_sound hp.1.1
      have h1ev : Expr.evalRefArg X.ctx rt (.var a) = pure (s.cv d0 d, rt) := (argVals_of hR hL1).1
      have h1b : p.bindArgRef? (s.cv d0 d) = some (p.name, s.cv d0 d) := by
        have hba1 := bindArgsRef_srcs hR hP1 hL1
        simp only [BindingDecl.bindArgsRef?, List.map_cons, List.map_nil, List.zip_cons_cons,
          List.zip_nil_right] at hba1
        cases hbd : p.bindArgRef? (s.cv d0 d) with
        | none => simp [hbd] at hba1
        | some b1 => simp [hbd] at hba1; exact hba1 ▸ rfl
      refine ⟨s.cv d0 d :: vs, (p.name, s.cv d0 d) :: bs, ⟨h1ev, hav⟩,
        bindArgsRef?_cons h1b hba, by simp [hmap], ?_, ?_⟩
      · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hkv'
        · exact notStorageRef_of_nonPtr hl.1.2
        · exact hns kv hkv'
      · intro p' s' hps; rcases List.mem_cons.mp hps with hEq | htl
        · cases hEq; refine ⟨List.mem_cons_self, fun l hlEq => ?_⟩
          subst hlEq; exact hL1.1
        · have hm := hmem p' s' htl
          cases s' with
          | scalar a' => exact ⟨List.mem_cons_of_mem _ hm.1, hm.2⟩
          | mem c' => obtain ⟨l, id, hf, hlm, hlc, hlu, hmb⟩ := hm
                      exact ⟨l, id, hf, hlm, hlc, hlu, List.mem_cons_of_mem _ hmb⟩
  | p :: ps, a :: as, .mem c :: ss, hp, hl => by
      simp only [mParamSrcsB, mArgsLinkedB, Bool.and_eq_true, beq_iff_eq] at hp hl
      obtain ⟨vs, bs, hav, hba, hmap, hns, hmem⟩ := mArgs_eval_and_bind hR hM hp.2 hl.2
      obtain ⟨l, hfind⟩ := Option.isSome_iff_exists.mp hl.1.2
      have hlm : l ∈ M := List.mem_of_find?_eq_some hfind
      have hlc : l.c = c := beq_iff_eq.mp (List.find?_some (p := fun x : MemLinkSpec => x.c == c) hfind)
      obtain ⟨id, _, hlu, _, _⟩ := hM.2.1 l hlm
      rw [hlc] at hlu
      have h1ev : Expr.evalRefArg X.ctx rt (.var a) = pure (.memoryRef id, rt) :=
        evalRefArg_memRef (hl.1.1 ▸ hlu)
      refine ⟨.memoryRef id :: vs, (p.name, .memoryRef id) :: bs, ⟨h1ev, hav⟩,
        bindArgsRef?_cons rfl hba, by simp [hmap], ?_, ?_⟩
      · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hkv'
        · trivial
        · exact hns kv hkv'
      · intro p' s' hps; rcases List.mem_cons.mp hps with hEq | htl
        · cases hEq; exact ⟨l, id, hfind, hlm, hlc, hlu, List.mem_cons_self⟩
        · have hm := hmem p' s' htl
          cases s' with
          | scalar a' => exact ⟨List.mem_cons_of_mem _ hm.1, hm.2⟩
          | mem c' => obtain ⟨l', id', hf', hlm', hlc', hlu', hmb'⟩ := hm
                      exact ⟨l', id', hf', hlm', hlc', hlu', List.mem_cons_of_mem _ hmb'⟩
  | [], _ :: _, [], _, hl => by simp [mArgsLinkedB] at hl
  | [], _ :: _, _ :: _, hp, _ => by simp [mParamSrcsB] at hp
  | _ :: _, [], [], hp, _ => by simp [mParamSrcsB] at hp
  | _ :: _, [], _ :: _, _, hl => by simp [mArgsLinkedB] at hl
  | [], [], _ :: _, hp, _ => by simp [mParamSrcsB] at hp
  | _ :: _, _ :: _, [], hp, _ => by simp [mParamSrcsB] at hp

private theorem calleeMemLinks_mapC_sublist (M : List MemLinkSpec) :
    ∀ (ps : List BindingDecl) (srcs : List MemArgSrc),
      ((calleeMemLinks M ps srcs).map (·.c)).Sublist (ps.map (·.name))
  | [], _ => .slnil
  | _ :: _, [] => List.nil_sublist _
  | p :: ps, .scalar _ :: ss =>
      List.Sublist.cons p.name (calleeMemLinks_mapC_sublist M ps ss)
  | p :: ps, .mem c :: ss => by
      unfold calleeMemLinks; simp only [List.zip_cons_cons, List.filterMap_cons]
      cases h : memFind? M c with
      | none => exact List.Sublist.cons p.name (calleeMemLinks_mapC_sublist M ps ss)
      | some l => exact List.Sublist.cons_cons p.name (calleeMemLinks_mapC_sublist M ps ss)

private theorem callee_sRelM {X : DCtx} {S : DScope} {M : List MemLinkSpec}
    {d0 d : DenoteState} {rt : Runtime} {ps : List BindingDecl} {srcs : List MemArgSrc}
    {bs rest : Frame} (hR : SRel X S d0 d rt) (hM : MRel M d rt)
    (hnd : (ps.map (·.name)).Nodup) (hmap : bs.map (·.1) = ps.map (·.name))
    (hmem : ∀ p s, (p, s) ∈ ps.zip srcs →
      match s with
      | .scalar a => (p.name, a.cv d0 d) ∈ bs ∧ (∀ l, a = .loc l → l ∈ S.locals)
      | .mem c => ∃ l id, memFind? M c = some l ∧ l ∈ M ∧ l.c = c ∧
          rt.lookupLocal? c = some (.memoryRef id) ∧ (p.name, .memoryRef id) ∈ bs) :
    SRel X (calleeScopeM ps srcs S.fmp S.smallArr S.consts) d0 d { rt with locals := [bs ++ rest] } ∧
    MRel (calleeMemLinks M ps srcs) d { rt with locals := [bs ++ rest] } := by
  have hndB : (bs.map (·.1)).Nodup := hmap ▸ hnd
  refine ⟨⟨hR.storage, fun l' hl' => ?_, nofun, hR.consts, fun e he => ?_, hR.env, hR.ctxEnv,
    hR.errors, List.cons_ne_nil _ _, nofun, nofun, hR.imm, hR.logs, hR.fmp, hR.cleanBool, hR.smallArr⟩,
    ⟨hnd.sublist (calleeMemLinks_mapC_sublist M ps srcs), fun l' hl' => ?_, fun l₁ h1 _ _ _ _ _ hfr _ _ => ?_⟩⟩
  · obtain ⟨⟨p, s⟩, hps, hql⟩ := List.mem_filterMap.mp hl'
    cases s with
    | mem _ => cases hql
    | scalar a =>
        cases a with
        | env _ | ptr _ => cases hql
        | loc ll =>
            cases hql; obtain ⟨hmb, hll⟩ := hmem p (.scalar (.loc ll)) hps
            refine ⟨by simp [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_of_mem_nodup hndB hmb, ArgSrc.cv, LocalLink.val],
              (hR.locals ll (hll ll rfl)).2⟩
  · obtain ⟨⟨p, s⟩, hps, hql⟩ := List.mem_filterMap.mp he
    cases s with
    | mem _ => cases hql
    | scalar a =>
        cases a with
        | loc _ | ptr _ => cases hql
        | env w =>
            cases hql; obtain ⟨hmb, _⟩ := hmem p (.scalar (.env w)) hps
            simp [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_of_mem_nodup hndB hmb]; rfl
  · obtain ⟨⟨p, s⟩, hps, hql⟩ := List.mem_filterMap.mp hl'
    cases s with
    | scalar _ => cases hql
    | mem c =>
        obtain ⟨l, hfl, rfl⟩ := Option.map_eq_some_iff.mp hql
        obtain ⟨l0, id, hf0, hlm, hlc, hlu, hmb⟩ := hmem p (.mem c) hps
        rw [hfl] at hf0; cases hf0
        obtain ⟨id0, hlt, hlu0, hld, hb⟩ := hM.2.1 l hlm
        rw [hlc] at hlu0; rw [hlu] at hlu0; cases hlu0
        exact ⟨id, hlt, by simp [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_of_mem_nodup hndB hmb], hld, hb⟩
  · obtain ⟨⟨p, s⟩, _, hql⟩ := List.mem_filterMap.mp h1
    cases s with
    | scalar _ => cases hql
    | mem c => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hql; cases hfr

private theorem noAlias_callee_frame {noAlias : List String} {bs rest : Frame}
    (hbs : ∀ kv ∈ bs, NotStorageRefVal kv.2) (hrest : ∀ kv ∈ rest, NotStorageRefVal kv.2) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) [bs ++ rest] := by
  intro f hf kv hkv _; simp only [List.mem_singleton] at hf; subst hf
  rcases List.mem_append.mp hkv with h1 | h2
  · exact hbs kv h1
  · exact hrest kv h2

private theorem notStorageRef_wordFlat_default {b : BindingDecl}
    (hwf : wordFlatTy b.ty = true) (hns : b.isStorageRef = false) :
    NotStorageRefVal b.defaultBinding.2 := by
  unfold BindingDecl.defaultBinding; simp only [hns, Bool.false_eq_true, ↓reduceIte]
  cases hty : b.ty <;> simp [wordFlatTy, hty] at hwf
  simp [Ty.defaultValue, NotStorageRefVal]

/-! ## L5: Read-only memory-struct consumer call -/

/-- **L5 (consumer internal call, bare `internalCall [] g args`)**:
    void internal call whose memory-struct arguments enter **frozen** and whose body passes
    `memParamsOK G` + `frameS` (guaranteeing `MemFrame rt rt'`, no-escape) and L4 (`asgL`). -/
private theorem mField_kept_of_not_asg {oracle : DenoteOracle} {fields : List Field}
    {d d' : DenoteState} {ms : List VeritySolidCore.Direct.MStmt} {f : MemField}
    (hx : execStmtList oracle fields d ms = .continue d')
    (h : ∀ nm, f.m = some nm → nm ∉ stmtListAssignedVars ms) : f.val d' = f.val d := by
  cases hfm : f.m with
  | none => simp [MemField.val, hfm]
  | some nm => simp only [MemField.val, hfm]; exact execStmtList_preserves_unwritten_binding (h nm hfm) hx

theorem stmtOKM_memCallCons_raw {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {g : String} {as : List String} {G : InternalFunction} {srcs : List MemArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [])
    (hnd : (G.params.map (·.name)).Nodup) (hp : mParamSrcsB G.params srcs = true)
    (hl : mArgsLinkedB S M as srcs = true) (_hmp : memParamsOK G = true)
    (hfrS : frameS X.table [] [] fuel G.body = true)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hfreshM : ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs)
      SG' MG' ft false (.callee []) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M { S with fmp := SG'.fmp, smallArr := SG'.smallArr }
      M ft false md msG (.internalCall [] g (as.map Expr.var)) := by
  intro d0 d rt ⟨hR, hM⟩
  obtain ⟨vs, bs, hav, hba, hmap, hns, hmem⟩ := mArgs_eval_and_bind hR.base.srel hM hp hl
  have hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (vs, rt) := evalRefArgList_vals hav
  have hfr : G.initialFrame? vs = some (bs ++ G.returnDefaultBindings) := initialFrame?_of_bindArgsRef hba
  obtain ⟨hRG, hMG⟩ := callee_sRelM hR.base.srel hM hnd hmap hmem
  have hnaC : NoStorageAliasIn (fun x => noAliasC.contains x = true) [bs ++ G.returnDefaultBindings] :=
    noAlias_callee_frame hns (by simp [InternalFunction.returnDefaultBindings, hret])
  have hRGC : SRelM X.chk A gas cap noAliasC [] (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
      (calleeMemLinks M G.params srcs) d0 d { rt with locals := [bs ++ G.returnDefaultBindings] } :=
    ⟨⟨⟨hRG.chk, hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
      nofun, hnaC, hR.code256⟩, hMG⟩
  obtain ⟨r, hr, hOM⟩ := hbody d0 d _ hRGC
  dsimp only [DCtx.chk] at hr hOM
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;>
    unfold OutRelM at hOM <;> rw [hx] at hOM <;> try exact False.elim hOM.1.1.1
  case «continue».normal d' rt' =>
    obtain ⟨⟨⟨⟨hft, hS', _⟩, hE⟩, hXtra⟩, _⟩ := hOM
    have hcallEv : StmtEvalsA ans X.table X.ctx rt (.internalCall [] g (as.map Expr.var)) (.normal { rt' with locals := rt.locals }) :=
      stmtEvalsA_internalCall_void (by rw [hargs]; rfl) hlk hret hfr hr
    have hmf := (l5_consumer (by simp [List.all_map]; exact fun _ _ => rfl) hlk hfrS hR.base.srel.frames hcallEv).1
    have hR' := hR.base.srel.restore (rt' := rt') hx hfreshS hS'.storage hS'.env hS'.errors
      hS'.imm.1 hS'.logs hS'.cleanBool SG'.fmp hS'.fmp SG'.smallArr hS'.smallArr
    have hM' : MRel M d' { rt' with locals := rt.locals } := hM.frame hmf (fun _ _ => rfl)
      (fun l hl' f hf => mField_kept_of_not_asg hx fun nm hnm =>
        hfreshM nm (List.mem_flatMap.mpr ⟨l, hl', List.mem_filterMap.mpr ⟨f, hf, hnm⟩⟩))
    refine ⟨_, hcallEv, by unfold OutRelM; exact ⟨⟨⟨⟨hft, hR', Shape.refl _ _⟩, fun hk =>
      let hEk := hE hk; ⟨hR', hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩⟩,
      fun hk => ⟨nofun, hR.naOK, (hXtra hk).2.2⟩⟩, hM'⟩⟩
  case «continue».returned => exact absurd hOM.1.1.1.1 (by decide)
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvalsA_internalCall_revert (targets := []) (by rw [hargs]; rfl) hlk hfr hr,
      by unfold OutRelM; exact ⟨⟨⟨hOM.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩⟩

/-- **L5 (consumer internal call, wrapped in `captureReturn []`)**. -/
theorem stmtOKM_memCallCons {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {g : String} {as : List String} {G : InternalFunction} {srcs : List MemArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [])
    (hnd : (G.params.map (·.name)).Nodup)
    (hp : mParamSrcsB G.params srcs = true) (hl : mArgsLinkedB S M as srcs = true)
    (hmp : memParamsOK G = true) (hfrS : frameS X.table [] [] fuel G.body = true)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hfreshM : ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
      (calleeMemLinks M G.params srcs) SG' MG' ft false (.callee []) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { S with fmp := SG'.fmp, smallArr := SG'.smallArr } M ft false md msG
      (callStmt [] g as) :=
  stmtOKM_captureVoid (stmtOKM_memCallCons_raw hlk hret hnd hp hl hmp hfrS hfreshS hfreshM hbody) rfl

/-! ## L6: Fresh & unique memory-struct producer call -/

private theorem stmtEvalsA_returnMemVar {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {r : String} {id : Nat} (h : rt.lookupLocal? r = some (.memoryRef id)) :
    StmtListEvalsA ans table ctx rt [.returnValues [.var r]] (.returned rt [.memoryRef id]) := by
  have hev : Expr.evalReturnList ctx rt [.var r] = pure ([.memoryRef id], rt) := by
    simp only [Expr.evalReturnList, Expr.listEvalFuel, Expr.evalReturnListFuel,
      Expr.evalReturnValue, Runtime.lookupMemoryRef?, h, bind, Bind.bind, pure, Pure.pure,
      EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure]
  refine ⟨1, fun m hm => ?_⟩
  cases m with
  | zero => omega
  | succ _ =>
      rw [Stmt.evalList, Stmt.eval, runAns_bind, runAns_bind]
      rw [hev, runAns_caught_ok ans _ _ rfl]; rfl

private theorem mRel_localize_fresh {M : List MemLinkSpec} {d : DenoteState} {rt rt' : Runtime}
    {r : String} {ts ts' : List Ty}
    (hM : MRel M d rt) (h : wordFlatTy (.tuple ts) = true) (h' : wordFlatTy (.tuple ts') = true)
    (hlen : ts'.length = ts.length) (hr : rt.lookupLocal? r = some (Ty.tuple ts).defaultValue)
    (hloc : rt.localizeMemoryLocal (.tuple ts') r = some rt') (hrM : r ∉ memCnames M) :
    rt'.nextMemory = rt.nextMemory + 1 ∧ MemFrame rt rt' ∧
    (∀ c, c ≠ r → rt'.lookupLocal? c = rt.lookupLocal? c) ∧
    rt'.state = rt.state ∧ rt'.locals ≠ [] ∧
    MRel (⟨r, List.replicate ts.length ⟨none, 0⟩, false⟩ :: M) d rt' := by
  obtain ⟨hnext, hmf, hlu, hld, _, _⟩ := localizeMemoryLocal_fresh h h' hlen hr hloc
  have hloc' := hloc
  unfold Runtime.localizeMemoryLocal at hloc'
  rw [hr] at hloc'
  have hdef : (Ty.tuple ts).defaultValue = .tuple (ts.map Ty.defaultValue) := by simp [Ty.defaultValue]
  simp only [wordFlatTy, Bool.and_eq_true] at h h'
  have hco : (Ty.tuple ts').coerceValue? (.tuple (ts.map Ty.defaultValue)) =
      some (.tuple (List.replicate ts.length (.word 0))) := by
    simpa [Ty.defaultValue] using wordFlatTy_coerce_default h.2 h'.2 hlen
  rw [hdef] at hloc'; dsimp only at hloc'; rw [hco] at hloc'
  simp only [bind, Option.bind, storedValue_tuple_zeros, Runtime.allocMemory, Runtime.assignLocalRaw?] at hloc'
  cases hL' : LocalEnv.assign? rt.locals r (.memoryRef rt.nextMemory) with
  | none => simp [hL'] at hloc'
  | some L' =>
      simp only [hL', Option.some.injEq] at hloc'
      have hother : ∀ c, c ≠ r → rt'.lookupLocal? c = rt.lookupLocal? c := fun c hne => by
        rw [← hloc']; exact (env_assign_keeps hne.symm hL').lookup
      have hneL : rt'.locals ≠ [] := by rw [← hloc']; exact assign_ne_nil hL'
      have hst : rt'.state = rt.state := by rw [← hloc']
      have hld' : rt'.loadMemory? rt.nextMemory =
          some (.tuple ((List.replicate ts.length (⟨none, 0⟩ : MemField)).map fun f => .word (f.val d))) := by
        rw [hld, List.map_replicate]; rfl
      have hnew : MemLinkAt d rt' ⟨r, List.replicate ts.length ⟨none, 0⟩, false⟩ rt.nextMemory :=
        ⟨by omega, hlu, hld', fun f hf => by cases List.eq_of_mem_replicate hf; exact ⟨by simp [MemField.val], Nat.zero_le _⟩⟩
      exact ⟨hnext, hmf, hother, hst, hneL,
        mRel_add_fresh hM hrM hmf (fun l hl => hother l.c (fun e => hrM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) hnew⟩

private theorem noAlias_localize_fresh {noAlias : List String} {rt rt' : Runtime}
    {r : String} {ts ts' : List Ty}
    (h : wordFlatTy (.tuple ts) = true) (h' : wordFlatTy (.tuple ts') = true)
    (hlen : ts'.length = ts.length) (hr : rt.lookupLocal? r = some (Ty.tuple ts).defaultValue)
    (hloc : rt.localizeMemoryLocal (.tuple ts') r = some rt')
    (hna : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals := by
  unfold Runtime.localizeMemoryLocal at hloc; rw [hr] at hloc
  have hdef : (Ty.tuple ts).defaultValue = .tuple (ts.map Ty.defaultValue) := by simp [Ty.defaultValue]
  simp only [wordFlatTy, Bool.and_eq_true] at h h'
  have hco : (Ty.tuple ts').coerceValue? (.tuple (ts.map Ty.defaultValue)) =
      some (.tuple (List.replicate ts.length (.word 0))) := by
    simpa [Ty.defaultValue] using wordFlatTy_coerce_default h.2 h'.2 hlen
  rw [hdef] at hloc; dsimp only at hloc; rw [hco] at hloc; simp only [bind, Option.bind, storedValue_tuple_zeros] at hloc
  unfold Runtime.assignLocalRaw? at hloc; split at hloc <;> cases hloc
  rename_i L' hL'
  exact noAlias_assign_nonRef (v := .memoryRef rt.nextMemory) trivial hL'
    (by simpa [Runtime.allocMemory] using hna)

private theorem mRel_replace_fresh {M : List MemLinkSpec} {d d' : DenoteState} {rt rt' rtOut : Runtime}
    {h : String} {lb : MemLinkSpec} {id : Nat}
    (hM : MRel M d rt) (hmf : MemFrame rt rt')
    (hge : rt.nextMemory ≤ id) (hlt : id < rt'.nextMemory)
    (hld : rt'.loadMemory? id = some (.tuple (lb.fields.map fun f => .word (f.val d'))))
    (hbd : ∀ f ∈ lb.fields, f.val d' < 2 ^ f.bits ∧ f.bits ≤ 256)
    (hlookh : rtOut.lookupLocal? h = some (.memoryRef id))
    (hlooko : ∀ c, c ≠ h → rtOut.lookupLocal? c = rt.lookupLocal? c)
    (hmem : rtOut.memory = rt'.memory) (hnext : rtOut.nextMemory = rt'.nextMemory)
    (hL4 : ∀ l ∈ M, l.c ≠ h → ∀ f ∈ l.fields, f.val d' = f.val d) :
    MRel (memReplace M h { lb with c := h, frozen := false }) d' rtOut := by
  have hmapC : (memReplace M h { lb with c := h, frozen := false }).map (·.c) = M.map (·.c) := by
    rw [memReplace, List.map_map]; apply List.map_congr_left; intro a _
    simp only [Function.comp_apply]; split
    · rename_i he; exact (beq_iff_eq.mp he).symm
    · rfl
  refine ⟨hmapC ▸ hM.1, fun l hl => ?_, fun l₁ h1 l₂ h2 id₁ id₂ hne12 hfr k1 k2 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    split
    · exact ⟨id, hnext ▸ hlt, hlookh, by simp only [Runtime.loadMemory?, hmem]; exact hld, hbd⟩
    · rename_i hneH
      have hac : a.c ≠ h := fun e => hneH (beq_iff_eq.mpr e)
      obtain ⟨ida, h1, h2, h3, h4⟩ := hM.2.1 a ha
      refine ⟨ida, hnext ▸ Nat.lt_of_lt_of_le h1 hmf.1, (hlooko a.c hac).trans h2, ?_, ?_⟩
      · have hld' : rtOut.loadMemory? ida = rt'.loadMemory? ida := by simp only [Runtime.loadMemory?, hmem]
        rw [hld', hmf.2 ida h1, h3]; congr 2
        exact List.map_congr_left fun f hf => by rw [hL4 a ha hac f hf]
      · intro f hf; rw [hL4 a ha hac f hf]; exact h4 f hf
  · obtain ⟨a1, ha1, rfl⟩ := List.mem_map.mp h1; obtain ⟨a2, ha2, rfl⟩ := List.mem_map.mp h2
    split at k1
    · rename_i he1; split at k2
      · rename_i he2; simp only [he1, he2, ↓reduceIte] at hne12; exact absurd rfl hne12
      · rename_i hne2
        have ha2c : a2.c ≠ h := fun e => hne2 (beq_iff_eq.mpr e)
        have hid1 : id₁ = id := by rw [hlookh] at k1; cases k1; rfl
        obtain ⟨id2', hlt2, hlu2, _, _⟩ := hM.2.1 a2 ha2
        have hid2 : id₂ = id2' := by rw [hlooko a2.c ha2c, hlu2] at k2; cases k2; rfl
        omega
    · rename_i hne1; have ha1c : a1.c ≠ h := fun e => hne1 (beq_iff_eq.mpr e)
      split at k2
      · have hid2 : id₂ = id := by rw [hlookh] at k2; cases k2; rfl
        obtain ⟨id1', hlt1, hlu1, _, _⟩ := hM.2.1 a1 ha1
        have hid1 : id₁ = id1' := by rw [hlooko a1.c ha1c, hlu1] at k1; cases k1; rfl
        omega
      · rename_i hne2; have ha2c : a2.c ≠ h := fun e => hne2 (beq_iff_eq.mpr e)
        simp only [beq_eq_false_iff_ne.mpr ha1c] at hfr hne12
        simp only [beq_eq_false_iff_ne.mpr ha2c] at hne12
        exact hM.2.2 a1 ha1 a2 ha2 id₁ id₂ hne12 hfr
          ((hlooko a1.c ha1c).symm.trans k1) ((hlooko a2.c ha2c).symm.trans k2)

private theorem assignNamedValuesRef_memRef {rt rt' : Runtime} {h : String} {id0 id : Nat}
    (hl : rt.lookupLocal? h = some (.memoryRef id0))
    (ha : rt.assignLocalRaw? h (.memoryRef id) = some rt') :
    rt.assignNamedValuesRef? [h] [.memoryRef id] = some rt' := by
  simp [Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?, hl, ha]

private theorem localize_fresh_exists {rt1 : Runtime} {ts ts' : List Ty} {r : String}
    (hwf : wordFlatTy (.tuple ts) = true) (hwf' : wordFlatTy (.tuple ts') = true)
    (hlen : ts'.length = ts.length) (hb1 : rt1.lookupLocal? r = some (Ty.tuple ts).defaultValue) :
    ∃ rt2, rt1.localizeMemoryLocal (.tuple ts') r = some rt2 := by
  obtain ⟨rt2, h2, _⟩ := assignLocalRaw_of_lookup
    (rt := (rt1.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1)
    (w := .memoryRef rt1.nextMemory) (by simpa [Runtime.allocMemory, Runtime.lookupLocal?] using hb1)
  refine ⟨rt2, ?_⟩
  unfold Runtime.localizeMemoryLocal; rw [hb1]
  have hdef : (Ty.tuple ts).defaultValue = .tuple (ts.map Ty.defaultValue) := by simp [Ty.defaultValue]
  simp only [wordFlatTy, Bool.and_eq_true] at hwf hwf'
  have hco : (Ty.tuple ts').coerceValue? (.tuple (ts.map Ty.defaultValue)) =
      some (.tuple (List.replicate ts.length (.word 0))) := by
    simpa [Ty.defaultValue] using wordFlatTy_coerce_default hwf.2 hwf'.2 hlen
  rw [hdef]; dsimp only; rw [hco]; simp only [bind, Option.bind, storedValue_tuple_zeros]; exact h2

private theorem lookup_popScope_eq_of_shape {rt2 rt3 : Runtime} {D : List String} {r : String} {v : Value}
    (hne2 : rt2.locals ≠ []) (hne3 : rt3.locals ≠ []) (hSh : Shape D rt2.locals rt3.locals)
    (hf0 : frameAt rt2.locals 0 r = none) (hrD : r ∉ D) (hlu : rt3.lookupLocal? r = some v) :
    rt3.popScope.lookupLocal? r = some v := by
  cases hrl2 : rt2.locals with
  | nil => exact absurd hrl2 hne2
  | cons f2 r2L =>
      cases hrl3 : rt3.locals with
      | nil => exact absurd hrl3 hne3
      | cons f3 r3L =>
          have hf0' : frameLookup rt2.locals 0 r = none := by
            simp only [frameAt, hrl2] at hf0; simpa [frameLookup, hrl2] using hf0
          have hf03 : Frame.lookup? f3 r = none := by
            have := hSh.2 0 r (fun _ => hrD) hf0'; simpa [frameLookup, hrl3] using this
          simp only [Runtime.lookupLocal?, hrl3, LocalEnv.lookup?, hf03] at hlu
          simp [Runtime.popScope, Runtime.lookupLocal?, hrl3, hlu]

private def ProdBodyPost (X : DCtx) (A : Adv) (gas cap2 : Nat) (keepE ft explicitRet : Bool)
    (S2 : DScope) (b : BindingDecl) (lb : MemLinkSpec) (d0 d : DenoteState)
    (ms : List VeritySolidCore.Direct.MStmt) (r : Result) : Prop :=
  match execStmtList X.oracle X.fields d ms, r with
  | .continue d', .normal rtEnd =>
      explicitRet = false ∧ ft = true ∧
      ∃ id, rtEnd.lookupLocal? b.name = some (.memoryRef id) ∧
        rtEnd.loadMemory? id = some (.tuple (lb.fields.map fun f => .word (f.val d'))) ∧
        (∀ f ∈ lb.fields, f.val d' < 2 ^ f.bits ∧ f.bits ≤ 256) ∧
        ∃ rt3, rtEnd = rt3.popScope ∧ SRel X.chk S2 d0 d' rt3 ∧
        (keepE = true → SRelE X.chk A gas cap2 S2 d0 d' rt3 ∧
          (∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256))
  | .continue d', .returned rtEnd vs =>
      explicitRet = true ∧ ft = true ∧
      ∃ id, vs = [.memoryRef id] ∧
        rtEnd.loadMemory? id = some (.tuple (lb.fields.map fun f => .word (f.val d'))) ∧
        (∀ f ∈ lb.fields, f.val d' < 2 ^ f.bits ∧ f.bits ≤ 256) ∧
        ∃ rt3, rtEnd = rt3.popScope ∧ SRel X.chk S2 d0 d' rt3 ∧
        (keepE = true → SRelE X.chk A gas cap2 S2 d0 d' rt3 ∧
          (∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256))
  | .revertWithData bytes, .reverted _ rd =>
      RevertAgrees X.P bytes rd
  | _, _ => False

private theorem block_of_evalList {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rtIn : Runtime} {pre rest : List CStmt} {loc : CStmt} {r : Result}
    (h : StmtListEvalsA ans table ctx rtIn.pushScope (pre ++ ([loc] ++ rest)) r) :
    StmtEvalsA ans table ctx rtIn (.block (pre ++ [loc] ++ rest)) (r.mapRuntime Runtime.popScope) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, fun m hm => by
    cases m with | zero => omega | succ m =>
      rw [Stmt.eval, List.append_assoc, runAns_bind, hn m (by omega)]; rfl⟩

private theorem prodBody_after_loc {X : DCtx} {A : Adv} {gas cap1 cap2 : Nat} {ans : Answerer}
    {keepE ft explicitRet : Bool} {noAliasC : List String} {S1 S2 : DScope}
    {M1 M2 : List MemLinkSpec} {b : BindingDecl} {pre restBody : List CStmt}
    {ts ts' : List Ty} {ms1 ms2 : List VeritySolidCore.Direct.MStmt}
    {d0 d d1 : DenoteState} {rtIn rt1 rt2 : Runtime} {lb : MemLinkSpec}
    (hx1 : execStmtList X.oracle X.fields d ms1 = .continue d1)
    (h1ev : StmtListEvalsA ans X.table X.chk.ctx rtIn.pushScope pre (.normal rt1))
    (hloc2 : rt1.localizeMemoryLocal (.tuple ts') b.name = some rt2)
    (hneL2 : rt2.locals ≠ []) (hf02 : frameAt rt2.locals 0 b.name = none)
    (hlb : lb ∈ M2) (hlbc : lb.c = b.name) (hbNotD : b.name ∉ declsOfListM restBody)
    (hR2 : SRelM X.chk A gas cap1 noAliasC [] S1
      (⟨b.name, List.replicate ts.length ⟨none, 0⟩, false⟩ :: M1) d0 d1 rt2)
    (hRest : StmtListOKM X.chk A gas ans keepE cap1 cap2 noAliasC [] S1
      (⟨b.name, List.replicate ts.length ⟨none, 0⟩, false⟩ :: M1) S2 M2 ft false (.callee []) ms2 restBody) :
    let rest := if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody
    ∃ r, StmtEvalsA ans X.table X.chk.ctx rtIn
        (.block (pre ++ [.memoryLocalize (.tuple ts') b.name] ++ rest)) r ∧
      ProdBodyPost X A gas cap2 keepE ft explicitRet S2 b lb d0 d (ms1 ++ ms2) r := by
  intro rest
  obtain ⟨r2, h2ev, hOM2⟩ := hRest d0 d1 rt2 hR2
  dsimp only [DCtx.chk] at h2ev hOM2
  have hlocEv : StmtListEvalsA ans X.table X.chk.ctx rt1 [.memoryLocalize (.tuple ts') b.name] (.normal rt2) :=
    ⟨1, fun m hm => by cases m with | zero => omega | succ _ => simp [Stmt.evalList, Stmt.eval, hloc2]; rfl⟩
  simp only [ProdBodyPost, Proofs.ModularCalls.execStmtList_append, hx1]
  cases hx2 : execStmtList X.oracle X.fields d1 ms2 <;> cases r2 <;>
    unfold OutRelM at hOM2 <;> rw [hx2] at hOM2 <;> try exact False.elim hOM2.1.1.1
  case «continue».returned => exact absurd hOM2.1.1.1.1 (by decide)
  case revertWithData.reverted bytes rt3 rd =>
    have htail : StmtListEvalsA ans X.table X.chk.ctx rt2 rest (.reverted rt3 rd) := by
      cases explicitRet with
      | false => exact h2ev
      | true => exact stmtListEvalsA_append_abrupt_pub h2ev (fun _ h => by cases h)
    exact ⟨.reverted rt3.popScope rd,
      block_of_evalList (stmtListEvalsA_append_normal_pub h1ev (stmtListEvalsA_append_normal_pub hlocEv htail)), hOM2.1.1.1⟩
  case «continue».normal d2 rt3 =>
    obtain ⟨⟨⟨⟨hft2, hS2, hSh2⟩, hE2⟩, hX2⟩, hM2'⟩ := hOM2
    obtain ⟨id, _, hlu3, hld3, hbd3⟩ := hM2'.2.1 lb hlb; rw [hlbc] at hlu3
    cases explicitRet with
    | false =>
        exact ⟨.normal rt3.popScope,
          block_of_evalList (stmtListEvalsA_append_normal_pub h1ev (stmtListEvalsA_append_normal_pub hlocEv h2ev)),
          rfl, hft2, id, lookup_popScope_eq_of_shape hneL2 hS2.frames hSh2 hf02 hbNotD hlu3,
          by simpa [Runtime.popScope, Runtime.loadMemory?] using hld3, hbd3,
          rt3, rfl, hS2, fun hk => ⟨hE2 hk, (hX2 hk).2.2⟩⟩
    | true =>
        exact ⟨.returned rt3.popScope [.memoryRef id],
          block_of_evalList (stmtListEvalsA_append_normal_pub h1ev (stmtListEvalsA_append_normal_pub hlocEv
            (stmtListEvalsA_append_normal_pub h2ev (stmtEvalsA_returnMemVar hlu3)))),
          rfl, hft2, id, rfl, by simpa [Runtime.popScope, Runtime.loadMemory?] using hld3, hbd3,
          rt3, rfl, hS2, fun hk => ⟨hE2 hk, (hX2 hk).2.2⟩⟩

private theorem prodBody_eval_ok {X : DCtx} {A : Adv} {gas cap cap1 cap2 fuel : Nat} {ans : Answerer}
    {keepE ft explicitRet : Bool} {noAliasC : List String} {S0 S1 S2 : DScope}
    {M0 M1 M2 : List MemLinkSpec} {b : BindingDecl} {pre restBody : List CStmt}
    {ty' : Ty} {ms1 ms2 : List VeritySolidCore.Direct.MStmt}
    {d0 d : DenoteState} {rtIn : Runtime} {lb : MemLinkSpec}
    (hwf : wordFlatTy b.ty = true) (hwf' : wordFlatTy ty' = true)
    (har : tupleArity ty' = tupleArity b.ty)
    (hb0 : rtIn.lookupLocal? b.name = some b.ty.defaultValue)
    (hpreF : frameLWith (fun P' sp' s => frameS X.table P' sp' fuel s) [b.name] [] pre = true)
    (hbNotS1 : b.name ∉ S1.cnames) (hbNotM1 : b.name ∉ memCnames M1)
    (hlb : lb ∈ M2) (hlbc : lb.c = b.name) (hbNotD : b.name ∉ declsOfListM restBody)
    (hR0 : SRelM X.chk A gas cap noAliasC [] S0 M0 d0 d rtIn)
    (hPre : StmtListOKM X.chk A gas ans true cap cap1 noAliasC [] S0 M0 S1 M1 true false (.callee []) ms1 pre)
    (hRest : StmtListOKM X.chk A gas ans keepE cap1 cap2 noAliasC [] S1
      (⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩ :: M1) S2 M2 ft false (.callee []) ms2 restBody) :
    let rest := if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody
    ∃ r, StmtEvalsA ans X.table X.chk.ctx rtIn (.block (pre ++ [.memoryLocalize ty' b.name] ++ rest)) r ∧
      ProdBodyPost X A gas cap2 keepE ft explicitRet S2 b lb d0 d (ms1 ++ ms2) r := by
  intro rest
  have hpushR : SRelM X.chk A gas cap noAliasC [] S0 M0 d0 d rtIn.pushScope :=
    ⟨sRelEA_relocal hR0.1 (fun _ _ => rfl) rfl (List.cons_ne_nil _ _) (noAlias_pushScope hR0.1.naOK), hR0.2.pushScope⟩
  obtain ⟨r1, h1ev, hOM1⟩ := hPre d0 d rtIn.pushScope hpushR
  dsimp only [DCtx.chk] at h1ev hOM1
  cases hx1 : execStmtList X.oracle X.fields d ms1 <;> cases r1 <;>
    unfold OutRelM at hOM1 <;> rw [hx1] at hOM1 <;> try exact False.elim hOM1.1.1.1
  case «continue».returned => exact absurd hOM1.1.1.1.1 (by decide)
  case revertWithData.reverted bytes rt1 rd =>
    exact ⟨.reverted rt1.popScope rd,
      block_of_evalList (loc := .memoryLocalize ty' b.name)
        (stmtListEvalsA_append_abrupt_pub (cs2 := [.memoryLocalize ty' b.name] ++ rest) h1ev (fun _ h => by cases h)),
      by simp [ProdBodyPost, Proofs.ModularCalls.execStmtList_append, hx1]; exact hOM1.1.1.1⟩
  case «continue».normal d1 rt1 =>
    obtain ⟨⟨⟨_, hE1⟩, hX1⟩, hM1⟩ := hOM1
    have hE1' := hE1 rfl; have hX1' := hX1 rfl; obtain ⟨n1, hn1⟩ := h1ev
    have hKept1 := frameL_eval hpreF (fun _ h => by cases h) (SPInv.nil _) (List.cons_ne_nil _ _) (hn1 n1 (Nat.le_refl _))
    have hb1 : rt1.lookupLocal? b.name = some b.ty.defaultValue :=
      ((hKept1.2.2 b.name List.mem_cons_self).lookup).trans (by simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hb0)
    cases hty : b.ty with
    | tuple ts =>
        cases hty' : ty' with
        | tuple ts' =>
            rw [hty] at hwf hb1 har hRest; rw [hty'] at hwf' har; simp only [tupleArity] at har hRest
            obtain ⟨rt2, hloc2⟩ := localize_fresh_exists hwf hwf' har hb1
            obtain ⟨_, _, hoth2, hst2, hneL2, hM2⟩ := mRel_localize_fresh hM1 hwf hwf' har hb1 hloc2 hbNotM1
            have hf02 := (localizeMemoryLocal_fresh hwf hwf' har hb1 hloc2).2.2.2.2.2 ((hKept1.2.2 b.name List.mem_cons_self).2 0)
            exact prodBody_after_loc hx1 ⟨n1, hn1⟩ hloc2 hneL2 hf02 hlb hlbc hbNotD
              ⟨sRelEA_relocal ⟨hE1', hX1'.1, hX1'.2.1, hX1'.2.2⟩ (fun c hc => hoth2 c (fun e => hbNotS1 (e ▸ hc)))
                hst2 hneL2 (noAlias_localize_fresh hwf hwf' har hb1 hloc2 hX1'.2.1), hM2⟩ hRest
        | _ => simp [wordFlatTy, hty'] at hwf'
    | _ => simp [wordFlatTy, hty] at hwf

private theorem prod_caller_finish {X : DCtx} {A : Adv} {gas cap cap2 : Nat}
    {keepE : Bool} {noAlias : List String} {S S2 : DScope} {M : List MemLinkSpec} {md : Mode}
    {h : String} {lb : MemLinkSpec} {d0 d d' : DenoteState} {rt rtEnd rt3 : Runtime}
    {msG : List VeritySolidCore.Direct.MStmt} {id id0 : Nat}
    (hR : SRelEA X A gas cap noAlias [] S d0 d rt) (hM : MRel M d rt)
    (hhS : h ∉ S.cnames) (hluh : rt.lookupLocal? h = some (.memoryRef id0))
    (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hfreshM : ∀ l ∈ M, l.c ≠ h → ∀ n ∈ l.mnames, n ∉ stmtListAssignedVars msG)
    (hmf : MemFrame rt rtEnd) (hge : rt.nextMemory ≤ id) (hlt : id < rtEnd.nextMemory)
    (hld : rtEnd.loadMemory? id = some (.tuple (lb.fields.map fun f => .word (f.val d'))))
    (hbd : ∀ f ∈ lb.fields, f.val d' < 2 ^ f.bits ∧ f.bits ≤ 256)
    (hPop : rtEnd = rt3.popScope) (hS2 : SRel X.chk S2 d0 d' rt3)
    (hE2 : keepE = true → SRelE X.chk A gas cap2 S2 d0 d' rt3 ∧
      (∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256)) :
    ∃ rtOut, ({ rtEnd with locals := rt.locals } : Runtime).assignNamedValuesRef? [h] [.memoryRef id] = some rtOut ∧
      OutRelM X A gas cap2 keepE noAlias [] { S with fmp := S2.fmp, smallArr := S2.smallArr }
        (memReplace M h { lb with c := h, frozen := false }) d0 [] true false md rt (execStmtList X.oracle X.fields d msG) (.normal rtOut) := by
  have hluh' : ({ rtEnd with locals := rt.locals } : Runtime).lookupLocal? h = some (.memoryRef id0) := hluh
  obtain ⟨rtOut, hass, hlookh, hlooko, hst, hmem, hnext, hsh⟩ :=
    assignLocalRaw_of_lookup (rt := { rtEnd with locals := rt.locals }) (w := .memoryRef id) hluh'
  have hna' : NoStorageAliasIn (fun w => noAlias.contains w = true) rtOut.locals := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i L' hL'; exact noAlias_assign_nonRef (v := .memoryRef id) trivial hL' hR.naOK
  have hneL' : rtOut.locals ≠ [] := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i hL'; exact assign_ne_nil hL'
  have hR' := hR.base.srel.restore (rt' := rt3) hx hfreshS hS2.storage hS2.env hS2.errors
    hS2.imm.1 hS2.logs hS2.cleanBool S2.fmp hS2.fmp S2.smallArr hS2.smallArr
  have hStEq : rtOut.state = rt3.state := by rw [hst, hPop]; rfl
  have hSR : SRel X { S with fmp := S2.fmp, smallArr := S2.smallArr } d0 d' rtOut :=
    hR'.relocal (rt' := rtOut) (fun c hc => hlooko c (fun e => hhS (e ▸ hc))) hStEq hneL'
  have hM' := mRel_replace_fresh hM hmf hge hlt hld hbd hlookh hlooko hmem hnext
    (fun l hl hne f hf => by
      cases hfm : f.m with
      | none => simp [MemField.val, hfm]
      | some nm =>
          simp only [MemField.val, hfm]
          exact execStmtList_preserves_unwritten_binding
            (hfreshM l hl hne nm (List.mem_filterMap.mpr ⟨f, hf, hfm⟩)) hx)
  refine ⟨rtOut, assignNamedValuesRef_memRef hluh' hass, ?_⟩
  unfold OutRelM; rw [hx]
  refine ⟨⟨⟨⟨rfl, hSR, hsh⟩, fun hk => ?_⟩, fun hk => ⟨(fun _ h => by cases h), hna', (hE2 hk).2⟩⟩, hM'⟩
  have hEk := (hE2 hk).1
  exact ⟨hSR, hStEq ▸ hEk.wf, hStEq ▸ hEk.wr, hStEq ▸ hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩

private theorem prod_call_enter {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias noAliasC : List String}
    {S : DScope} {M : List MemLinkSpec} {d0 d : DenoteState} {rt : Runtime}
    {as : List String} {G : InternalFunction} {b : BindingDecl} {srcs : List MemArgSrc}
    (hR : SRelEA X A gas cap noAlias [] S d0 d rt) (hM : MRel M d rt)
    (hret : G.returns = [b]) (hwf : wordFlatTy b.ty = true) (hnsB : b.isStorageRef = false)
    (hbNotP : (G.params.map (·.name)).contains b.name = false)
    (hnd : (G.params.map (·.name)).Nodup)
    (hp : mParamSrcsB G.params srcs = true) (hl : mArgsLinkedB S M as srcs = true) :
    ∃ vs frame,
      Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (vs, rt) ∧
      G.initialFrame? vs = some frame ∧
      ({ rt with locals := [frame] } : Runtime).lookupLocal? b.name = some b.ty.defaultValue ∧
      SRelM X.chk A gas cap noAliasC []
        (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
        (calleeMemLinks M G.params srcs) d0 d { rt with locals := [frame] } := by
  obtain ⟨vs, bs, hav, hba, hmap, hns, hmem⟩ := mArgs_eval_and_bind hR.base.srel hM hp hl
  obtain ⟨hRG, hMG⟩ := callee_sRelM hR.base.srel hM hnd hmap hmem
  have hnaC : NoStorageAliasIn (fun x => noAliasC.contains x = true) [bs ++ G.returnDefaultBindings] :=
    noAlias_callee_frame hns (fun kv hkv => by
      simp only [InternalFunction.returnDefaultBindings, hret, List.map_cons, List.map_nil, List.mem_singleton] at hkv
      rw [hkv]; exact notStorageRef_wordFlat_default hwf hnsB)
  have hb0 : ({ rt with locals := [bs ++ G.returnDefaultBindings] } : Runtime).lookupLocal? b.name =
      some b.ty.defaultValue := by
    simp only [Runtime.lookupLocal?, LocalEnv.lookup?]
    rw [frame_lookup_append_right (by rw [hmap]; exact not_mem_of_contains_false hbNotP)]
    simp [InternalFunction.returnDefaultBindings, hret, BindingDecl.defaultBinding, hnsB, Frame.lookup?]
  exact ⟨vs, bs ++ G.returnDefaultBindings, evalRefArgList_vals hav, initialFrame?_of_bindArgsRef hba, hb0,
    ⟨⟨⟨hRG.chk, hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
      nofun, hnaC, hR.code256⟩, hMG⟩⟩

/-- **L6 (fresh & unique producer internal call, bare `internalCall [h] g args`)**:
    internal call to a `producerOK` callee returning a single flat value-field memory struct `b`,
    certified by `pre ++ [.memoryLocalize ty' b.name] ++ rest` (either fallthrough or trailing
    `returnValues [.var b.name]`). `h` becomes **UNFROZEN** in the caller while all other caller
    memory links survive via `MemFrame` + L4. -/
theorem stmtOKM_memCallProd_raw {X : DCtx} {A : Adv} {gas cap cap1 cap2 fuel : Nat} {ans : Answerer}
    {keepE ft explicitRet : Bool} {noAlias noAliasC : List String} {S S1 S2 : DScope}
    {M M1 M2 : List MemLinkSpec} {md : Mode} {h g : String} {as : List String}
    {G : InternalFunction} {b : BindingDecl} {srcs : List MemArgSrc} {pre restBody : List CStmt}
    {ty' : Ty} {ms1 ms2 : List VeritySolidCore.Direct.MStmt} {lh lb : MemLinkSpec}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b]) (hprod : producerOK X.table fuel G = true)
    (hbodyEq : G.body = .block (pre ++ [.memoryLocalize ty' b.name] ++ (if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody)))
    (hsp : splitLocalize? b.name (pre ++ [.memoryLocalize ty' b.name] ++ (if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody)) =
      some (pre, ty', if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody))
    (hnd : (G.params.map (·.name)).Nodup) (hp : mParamSrcsB G.params srcs = true) (hl : mArgsLinkedB S M as srcs = true)
    (hlh : lh ∈ M) (hlhc : lh.c = h) (hhS : h ∉ S.cnames) (hbNotS1 : b.name ∉ S1.cnames) (hbNotM1 : b.name ∉ memCnames M1)
    (hlb : lb ∈ M2) (hlbc : lb.c = b.name) (hbNotD : b.name ∉ declsOfListM restBody)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ms1 ++ ms2))
    (hfreshM : ∀ l ∈ M, l.c ≠ h → ∀ n ∈ l.mnames, n ∉ stmtListAssignedVars (ms1 ++ ms2))
    (hPre : StmtListOKM X.chk A gas ans true cap cap1 noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs) S1 M1 true false (.callee []) ms1 pre)
    (hRest : StmtListOKM X.chk A gas ans keepE cap1 cap2 noAliasC [] S1
      (⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩ :: M1) S2 M2 ft false (.callee []) ms2 restBody) :
    StmtOKM X A gas ans keepE cap cap2 noAlias [] S M { S with fmp := S2.fmp, smallArr := S2.smallArr }
      (memReplace M h { lb with c := h, frozen := false }) ft false md (ms1 ++ ms2) (.internalCall [h] g (as.map Expr.var)) := by
  intro d0 d rt ⟨hR, hM⟩
  have hprod0 := hprod
  simp only [producerOK, hret, hbodyEq, hsp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hprod0
  obtain ⟨_, ⟨⟨⟨hwf, hnsB⟩, hbNotP⟩, ⟨⟨⟨⟨hwf', har⟩, _⟩, hpreF⟩, _⟩⟩⟩ := hprod0
  obtain ⟨vs, frame, hargs, hfr, hb0, hRGC⟩ := prod_call_enter hR hM hret hwf hnsB hbNotP hnd hp hl
  obtain ⟨r, ⟨n, hn⟩, hpost⟩ := prodBody_eval_ok hwf hwf' har hb0 hpreF hbNotS1 hbNotM1 hlb hlbc hbNotD hRGC hPre hRest
  have hPF := producer_fresh_sound hprod hret hb0 (by rw [hbodyEq]; exact hn n (Nat.le_refl _))
  obtain ⟨id0, _, hluh, _, _⟩ := hM.2.1 lh hlh; rw [hlhc] at hluh
  have hbodyEv : StmtEvalsA ans X.table X.chk.ctx { rt with locals := [frame] } G.body r := by rw [hbodyEq]; exact ⟨n, hn⟩
  cases hx : execStmtList X.oracle X.fields d (ms1 ++ ms2) <;> cases r <;> simp only [ProdBodyPost, hx] at hpost <;> try contradiction
  case «continue».normal d' rtEnd =>
    obtain ⟨_, hft, id, hluE, hldE, hbdE, rt3, hPop, hS2, hE2⟩ := hpost
    obtain ⟨hmf, _, hge, hlt, hlu'⟩ := hPF; rw [hluE] at hlu'; cases hlu'
    obtain ⟨rtOut, hass, hout⟩ := prod_caller_finish (md := md) hR hM hhS hluh hx hfreshS hfreshM hmf hge hlt hldE hbdE hPop hS2 hE2
    exact ⟨.normal rtOut, stmtEvalsA_internalCall (by rw [hargs]; rfl) hlk hfr hbodyEv
      (internalCallFinish_normal (by simp [collectReturnBindingsRef, hret, collectReturnBindingsRef.collect, hluE, bind, Except.bind])
        (internalCallAssign_ok (List.cons_ne_nil _ _) hass)), by rw [hx] at hout; rw [hft]; exact hout⟩
  case «continue».returned d' rtEnd vs' =>
    obtain ⟨_, hft, id, rfl, hldE, hbdE, rt3, hPop, hS2, hE2⟩ := hpost
    obtain ⟨hmf, _, hge, hlt, hvs'⟩ := hPF; cases hvs'
    obtain ⟨rtOut, hass, hout⟩ := prod_caller_finish (md := md) hR hM hhS hluh hx hfreshS hfreshM hmf hge hlt hldE hbdE hPop hS2 hE2
    exact ⟨.normal rtOut, stmtEvalsA_internalCall (by rw [hargs]; rfl) hlk hfr hbodyEv
      (internalCallFinish_returned (List.cons_ne_nil _ _)
        (by simp [coerceReturnBindingsRef, hret, coerceReturnBindingsRef.coerce, bind, Except.bind])
        (internalCallAssign_ok (List.cons_ne_nil _ _) hass)), by rw [hx] at hout; rw [hft]; exact hout⟩
  case revertWithData.reverted bytes rtEnd rd =>
    exact ⟨.reverted rtEnd rd, stmtEvalsA_internalCall_revert (targets := [h]) (by rw [hargs]; rfl) hlk hfr hbodyEv,
      by unfold OutRelM; exact ⟨⟨⟨hpost, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩⟩

/-- **L6 (fresh & unique producer internal call, wrapped in `captureReturn [h]`)**. -/
theorem stmtOKM_memCallProd {X : DCtx} {A : Adv} {gas cap cap1 cap2 fuel : Nat} {ans : Answerer}
    {keepE ft explicitRet : Bool} {noAlias noAliasC : List String} {S S1 S2 : DScope}
    {M M1 M2 : List MemLinkSpec} {md : Mode} {h g : String} {as : List String}
    {G : InternalFunction} {b : BindingDecl} {srcs : List MemArgSrc}
    {pre restBody : List CStmt} {ty' : Ty} {ms1 ms2 : List VeritySolidCore.Direct.MStmt}
    {lh lb : MemLinkSpec}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b])
    (hprod : producerOK X.table fuel G = true)
    (hbodyEq : G.body = .block (pre ++ [.memoryLocalize ty' b.name] ++
      (if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody)))
    (hsp : splitLocalize? b.name (pre ++ [.memoryLocalize ty' b.name] ++
      (if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody)) =
      some (pre, ty', if explicitRet then restBody ++ [.returnValues [.var b.name]] else restBody))
    (hnd : (G.params.map (·.name)).Nodup)
    (hp : mParamSrcsB G.params srcs = true) (hl : mArgsLinkedB S M as srcs = true)
    (hlh : lh ∈ M) (hlhc : lh.c = h) (hhS : h ∉ S.cnames)
    (hbNotS1 : b.name ∉ S1.cnames) (hbNotM1 : b.name ∉ memCnames M1)
    (hlb : lb ∈ M2) (hlbc : lb.c = b.name) (hbNotD : b.name ∉ declsOfListM restBody)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ms1 ++ ms2))
    (hfreshM : ∀ l ∈ M, l.c ≠ h → ∀ n ∈ l.mnames, n ∉ stmtListAssignedVars (ms1 ++ ms2))
    (hPre : StmtListOKM X.chk A gas ans true cap cap1 noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
      (calleeMemLinks M G.params srcs) S1 M1 true false (.callee []) ms1 pre)
    (hRest : StmtListOKM X.chk A gas ans keepE cap1 cap2 noAliasC [] S1
      (⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩ :: M1) S2 M2 ft false (.callee []) ms2 restBody) :
    StmtOKM X A gas ans keepE cap cap2 noAlias [] S M
      { S with fmp := S2.fmp, smallArr := S2.smallArr }
      (memReplace M h { lb with c := h, frozen := false }) ft false md (ms1 ++ ms2)
      (callStmt [h] g as) :=
  stmtOKM_captureVoid (stmtOKM_memCallProd_raw hlk hret hprod hbodyEq hsp hnd hp hl hlh hlhc hhS
    hbNotS1 hbNotM1 hlb hlbc hbNotD hfreshS hfreshM hPre hRest) rfl

end VscExt
