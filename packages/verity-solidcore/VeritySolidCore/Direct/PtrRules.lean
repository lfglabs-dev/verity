import VeritySolidCore.Direct.ScopeOps

/-!
# Direct rules for storage pointers held by locals

SolidCore keeps a `T storage` local as a pointer value: `storageAlias x t` declares one that
is not bound to a slot yet (a declared return target), `storageAliasFrom x y` copies one,
`storageAliasAssignFromPath r h [i₁, …]` re-points `r` at the slot the path `h[i₁]…` resolves
to (an accessor's `$ = s.m[k]`), and `return;` ends a callee whose named return holds the
pointer. The model inlines the accessor: it computes the slot in a binding `m` and reads
through it. A pointer link with `src = some m` relates the two.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Scope operations -/

def DScope.addPtr (S : DScope) (p : PtrLink) : DScope := { S with ptrs := p :: S.ptrs }
def DScope.addRef (S : DScope) (c : String) : DScope := { S with refs := c :: S.refs }

theorem SRel.addPtr {d0 d : DenoteState} {rt : Runtime} {p : PtrLink} (h : SRel X S d0 d rt)
    (hp : rt.lookupLocal? p.c = some (Value.storageSlotRef (p.slotAt d) p.layout))
    (hs : p.slotAt d < 2 ^ 256) : SRel X (S.addPtr p) d0 d rt := by
  refine ⟨h.storage, h.locals, fun q hq => ?_, h.consts, h.envs, h.env, h.ctxEnv, h.errors,
    h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨hp, hs⟩
  · exact h.ptrs q hq

theorem SRel.addRef {d0 d : DenoteState} {rt : Runtime} {c : String} (h : SRel X S d0 d rt)
    (hc : IsRef (rt.lookupLocal? c)) : SRel X (S.addRef c) d0 d rt := by
  refine ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors,
    h.frames, fun c' hc' => ?_, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact hc
  · exact h.refs c' hc'

/-! ## SolidCore steps -/

theorem stmtEvals_storageAlias (table : FunctionTable) (ctx : Context) (rt : Runtime)
    (x t : String) :
    StmtEvals table ctx rt (Stmt.storageAlias x t)
      (.normal (rt.declareLocal x (Value.storageRef t))) :=
  ⟨1, by simp [Stmt.eval, solidcore_simps]⟩

theorem stmtEvals_storageAliasFrom {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x y : String} {s : Word} {lay : StorageLayout}
    (h : rt.lookupStorageBase? y = some (StorageBase.slot s lay)) :
    StmtEvals table ctx rt (Stmt.storageAliasFrom x y)
      (.normal (rt.declareLocal x (Value.storageSlotRef s lay))) :=
  ⟨1, by simp [Stmt.eval, h, StorageBase.toRefValue, solidcore_simps]⟩

theorem caught_evalList {ctx : Context} {rt : Runtime} {es : List CExpr} {vs : List Value}
    (h : ExprListEvals ctx rt es vs rt) :
    (Expr.evalList ctx rt es).caught = pure (Except.ok (vs, rt)) := by
  rw [Expr.evalList, h _ (Nat.le_refl _)]; rfl

theorem bindStorageRef_slot {ctx : Context} {rt : Runtime} {s s' : Word}
    {lay lay' : StorageLayout} {vs : List Value}
    (h : State.resolveStoragePathSlot rt.state s lay vs = .ok (s', lay')) :
    rt.bindStorageRef ctx (StorageBase.slot s lay) vs = .ok (Value.storageSlotRef s' lay') := by
  simp [Runtime.bindStorageRef, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, h,
    solidcore_simps]

theorem stmtEvals_aliasAssignPath {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {r h : String} {idxs : List CExpr} {vs : List Value} {s s' : Word}
    {lay lay' : StorageLayout}
    (hb : rt.lookupStorageBase? h = some (StorageBase.slot s lay))
    (hi : ExprListEvals ctx rt idxs vs rt)
    (hres : State.resolveStoragePathSlot rt.state s lay vs = .ok (s', lay'))
    (ha : rt.assignStorageRefValue? r (Value.storageSlotRef s' lay') = some rt') :
    StmtEvals table ctx rt (Stmt.storageAliasAssignFromPath r h idxs) (.normal rt') :=
  ⟨1, by simp [Stmt.eval, hb, caught_evalList hi, bindStorageRef_slot hres, ha,
    solidcore_simps]⟩

theorem stmtEvals_aliasFromPath {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x h : String} {idxs : List CExpr} {vs : List Value} {s s' : Word}
    {lay lay' : StorageLayout}
    (hb : rt.lookupStorageBase? h = some (StorageBase.slot s lay))
    (hi : ExprListEvals ctx rt idxs vs rt)
    (hres : State.resolveStoragePathSlot rt.state s lay vs = .ok (s', lay')) :
    StmtEvals table ctx rt (Stmt.storageAliasFromPath x h idxs)
      (.normal (rt.declareLocal x (Value.storageSlotRef s' lay'))) :=
  ⟨1, by simp [Stmt.eval, hb, caught_evalList hi, bindStorageRef_slot hres, solidcore_simps]⟩

/-- Re-pointing a local that holds a pointer. -/
theorem assignStorageRef_of {rt : Runtime} {r : String} (hr : IsRef (rt.lookupLocal? r))
    (v : Value) : ∃ L', rt.assignStorageRefValue? r v = some { rt with locals := L' } ∧
      LocalEnv.assign? rt.locals r v = some L' ∧ LocalEnv.lookup? L' r = some v ∧
      ∀ c, c ≠ r → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c := by
  cases hv : rt.lookupLocal? r with
  | none => simp [IsRef, hv] at hr
  | some w =>
      obtain ⟨L', hL, hl, ho⟩ :=
        localEnv_assign (v := v) (show LocalEnv.lookup? rt.locals r = some w from hv)
      refine ⟨L', ?_, hL, hl, ho⟩
      rw [hv] at hr
      cases w <;> simp_all [IsRef, Runtime.assignStorageRefValue?]

/-! ## Pointer paths with atomic indices -/

/-- The SolidCore pointer path `h[i₁]…[iₖ]`. -/
def pathOf (h : String) (idxs : List CExpr) : CExpr := idxs.foldl Expr.index (.var h)

theorem pathOf_snoc (h : String) (idxs : List CExpr) (i : CExpr) :
    pathOf h (idxs ++ [i]) = Expr.index (pathOf h idxs) i := by
  simp [pathOf, List.foldl_append]

theorem pathResolves_pathOf {ctx : Context} {rt : Runtime} {h : String} {s : Word}
    {lay : StorageLayout} (hb : rt.lookupStorageBase? h = some (StorageBase.slot s lay))
    (av : CExpr → Value) :
    ∀ idxs : List CExpr, (∀ i ∈ idxs, ExprEvals ctx rt i (av i) rt) →
      PathResolves ctx rt (pathOf h idxs) s lay (idxs.map av) := by
  intro idxs
  induction idxs using List.reverseRecOn with
  | nil => intro _; exact pathResolves_var hb
  | append_singleton l i ih =>
      intro hi
      rw [pathOf_snoc, List.map_append]
      exact pathResolves_index (ih fun j hj => hi j (List.mem_append_left _ hj))
        (hi i (List.mem_append_right _ (List.mem_singleton_self _)))

theorem exprListEvals_atoms {ctx : Context} {rt : Runtime} (av : CExpr → Value) :
    ∀ idxs : List CExpr, (∀ i ∈ idxs, ExprEvals ctx rt i (av i) rt) →
      ExprListEvals ctx rt idxs (idxs.map av) rt
  | [], _ => exprListEvals_nil ctx rt
  | i :: is, h => exprListEvals_cons (h i (List.mem_cons_self ..))
      (exprListEvals_atoms av is fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem pathResolves_unique {ctx : Context} {rt : Runtime} {e : CExpr} {s : Word}
    {lay : StorageLayout} {a b : List Value} (ha : PathResolves ctx rt e s lay a)
    (hb : PathResolves ctx rt e s lay b) : a = b := by
  have h := (ha _ (Nat.le_refl _)).symm.trans (hb _ (Nat.le_refl _))
  simp only [pure, EvmCompiler.Simulation.Interaction.pure,
    EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Prod.mk.injEq,
    ResolvedLValue.storageSlotPath.injEq] at h
  exact h.1.2.2

/-- An index the checker accepts: a literal word, or a SolidCore local linked to a word. -/
def idxAtomB (S : DScope) : CExpr → Bool
  | .word k => decide (k < 2 ^ 256)
  | .var c => S.locals.any (·.c == c) || S.envs.any (·.1 == c)
  | _ => false

/-- The value of an atomic index in a runtime. -/
def atomVal (rt : Runtime) : CExpr → Value
  | .word k => Value.word k
  | .var c => (rt.lookupLocal? c).getD (Value.word 0)
  | _ => Value.word 0

theorem atom_evals {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) {i : CExpr}
    (h : idxAtomB S i = true) : ExprEvals X.ctx rt i (atomVal rt i) rt := by
  cases i with
  | word k =>
      have hk : k < 2 ^ 256 := by simpa [idxAtomB] using h
      simpa [atomVal, normWord, norm_of_lt hk] using exprEvals_word X.ctx rt k
  | var c =>
      simp only [idxAtomB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
      rcases h with ⟨l, hl, rfl⟩ | ⟨e, he, rfl⟩
      · have hloc := (hR.locals l hl).1
        cases hfb : l.fb32 <;> simp only [LocalLink.val, hfb] at hloc
        · simpa [atomVal, hloc] using exprEvals_var_word (ctx := X.ctx) hloc
        · simpa [atomVal, hloc] using exprEvals_var_fb (ctx := X.ctx) hloc
      · have hloc := hR.envs e he
        simpa [atomVal, hloc] using exprEvals_var_word (ctx := X.ctx) hloc
  | _ => simp [idxAtomB] at h

/-! ## Statement rules -/

theorem declsOf_storageAlias (x t : String) : declsOf (.storageAlias x t) = [x] := rfl
theorem declsOf_storageAliasFrom (x y : String) : declsOf (.storageAliasFrom x y) = [x] := rfl
theorem declsOf_storageAliasFromPath (x h : String) (is : List CExpr) :
    declsOf (.storageAliasFromPath x h is) = [x] := rfl

/-- **`T storage x;`** (a declared alias target): `x` holds a pointer, not yet a slot. -/
theorem stmtOK_aliasDecl {md : Mode} {x t : String} :
    StmtOK X S ((S.dropC x).addRef x) true false md [] (.storageAlias x t) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_storageAlias _ _ _ _ _, ?_⟩
  rw [execStmtList_nil, declsOf_storageAlias]
  refine ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addRef ?_,
    shape_declareLocal _ hR.frames⟩
  rw [lookup_declareLocal]; trivial

/-- **`T storage x = y;`**: a copy of the pointer `y`. -/
theorem stmtOK_aliasFrom {md : Mode} {x : String} {p : PtrLink} (hp : p ∈ S.ptrs) :
    StmtOK X S ((S.dropC x).addPtr { p with c := x }) true false md [] (.storageAliasFrom x p.c) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_storageAliasFrom (hR.ptr_base hp), ?_⟩
  rw [execStmtList_nil, declsOf_storageAliasFrom]
  exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addPtr
    (lookup_declareLocal _ _ _) (hR.ptrs p hp).2, shape_declareLocal _ hR.frames⟩

/-- The model's prelude and SolidCore's atomic path resolve to the same slot. -/
theorem slotOK_atoms {pre : List MStmt} {m h : String} {idxs : List CExpr} {p : PtrLink}
    {lay : StorageLayout} (hs : SlotOK X S pre (.localVar m) (pathOf h idxs) p lay)
    (hp : p ∈ S.ptrs) (hph : p.c = h) (hi : ∀ i ∈ idxs, idxAtomB S i = true)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∃ d', execStmtList X.oracle X.fields d pre = .continue d' ∧ SRel X S d0 d' rt ∧
      lookupValue d'.bindings m < 2 ^ 256 ∧
      rt.lookupStorageBase? h = some (StorageBase.slot (p.slotAt d) p.layout) ∧
      ExprListEvals X.ctx rt idxs (idxs.map (atomVal rt)) rt ∧
      State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout (idxs.map (atomVal rt)) =
        .ok (lookupValue d'.bindings m, lay) := by
  obtain ⟨d', s, idxs', hx, hR', hev, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  rw [eval_localVar, Option.some.injEq] at hev
  subst hev
  have hb := hR.ptr_base hp
  rw [hph] at hb
  have hav : ∀ i ∈ idxs, ExprEvals X.ctx rt i (atomVal rt i) rt := fun i hi' =>
    atom_evals hR (hi i hi')
  have he := pathResolves_unique hpr (pathResolves_pathOf hb _ idxs hav)
  subst he
  exact ⟨d', hx, hR', hs256, hb, exprListEvals_atoms _ idxs hav, hres⟩

/-- **`r = h[i₁]…[iₖ];`** for a local `r` holding a pointer (an accessor's named return): `r`
    now points at the slot the model's prelude binds to `m`. -/
theorem stmtOK_aliasAssignPath {md : Mode} {r h m : String} {idxs : List CExpr}
    {pre : List MStmt} {p : PtrLink} {lay : StorageLayout}
    (hs : SlotOK X S pre (.localVar m) (pathOf h idxs) p lay) (hp : p ∈ S.ptrs) (hph : p.c = h)
    (hi : ∀ i ∈ idxs, idxAtomB S i = true) (hr : r ∈ S.refs) :
    StmtOK X S ((S.dropC r).addPtr ⟨r, 0, lay, some m⟩) true false md pre
      (.storageAliasAssignFromPath r h idxs) := by
  intro d0 d rt hR
  obtain ⟨d', hx, hR', hlt, hb, hle, hres⟩ := slotOK_atoms hs hp hph hi hR
  obtain ⟨L', ha, hL, hl, ho⟩ := assignStorageRef_of (hR'.refs r hr)
    (Value.storageSlotRef (lookupValue d'.bindings m) lay)
  refine ⟨_, stmtEvals_aliasAssignPath hb hle hres ha, ?_⟩
  rw [hx]
  exact ⟨rfl, (hR'.assignC hL ho).addPtr (by simpa [Runtime.lookupLocal?, PtrLink.slotAt] using hl)
    hlt, Shape.assign hL⟩

/-- **`T storage x = h[i₁]…[iₖ];`**: a new pointer at the slot the model binds to `m`. -/
theorem stmtOK_aliasFromPath {md : Mode} {x h m : String} {idxs : List CExpr}
    {pre : List MStmt} {p : PtrLink} {lay : StorageLayout}
    (hs : SlotOK X S pre (.localVar m) (pathOf h idxs) p lay) (hp : p ∈ S.ptrs) (hph : p.c = h)
    (hi : ∀ i ∈ idxs, idxAtomB S i = true) :
    StmtOK X S ((S.dropC x).addPtr ⟨x, 0, lay, some m⟩) true false md pre
      (.storageAliasFromPath x h idxs) := by
  intro d0 d rt hR
  obtain ⟨d', hexec, hR', hlt, hb, hle, hres⟩ := slotOK_atoms hs hp hph hi hR
  refine ⟨_, stmtEvals_aliasFromPath hb hle hres, ?_⟩
  rw [hexec, declsOf_storageAliasFromPath]
  exact ⟨rfl, ((hR'.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addPtr
    (lookup_declareLocal _ _ _) hlt, shape_declareLocal _ hR.frames⟩

/-- **`return;`** of a callee whose named return `r` holds the pointer bound to `m`. -/
theorem stmtOK_retPtr {r m : String} {lay : StorageLayout} {p : PtrLink}
    (hp : p ∈ S.ptrs) (hc : p.c = r) (hsrc : p.src = some m) (hz : p.slot = 0)
    (hl : p.layout = lay) :
    StmtOK X S S false true (.calleePtr r m lay) [] (.returnValues []) := by
  intro d0 d rt hR
  refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_nil _ _), ?_⟩
  rw [execStmtList_nil]
  obtain ⟨h1, h2⟩ := hR.ptrs p hp
  simp only [PtrLink.slotAt, hsrc, hz, ↓reduceIte] at h1 h2
  rw [hc, hl] at h1
  exact ⟨rfl, rfl, ⟨⟨[], rfl, rfl, trivial⟩, hR.storage, hR.env, hR.errors, hR.imm.1, hR.logs,
    hR.cleanBool, hR.smallArr⟩, h1, h2, Shape.refl _ _⟩

/-! ## Calls returning a storage pointer -/

/-- The callee's scope when its named return `r` is a storage pointer. -/
def calleeScopeR (ps : List BindingDecl) (srcs : List ArgSrc) (r : String)
    (fmp : Option Nat := none) : DScope :=
  { calleeScope ps srcs fmp with refs := [r] }

theorem frame_lookup_append_none {L rest : Frame} {x : String} (h : Frame.lookup? L x = none) :
    Frame.lookup? (L ++ rest) x = Frame.lookup? rest x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨n, v⟩ := a
      simp only [Frame.lookup?] at h ⊢
      split at h
      · cases h
      · rename_i hn; simp only [List.cons_append, Frame.lookup?, hn, ↓reduceIte]; exact ih h

theorem frame_lookup_map_none {α : Type} {L : List α} {key : α → String} {v : α → Value}
    {x : String} (hx : ∀ q ∈ L, key q ≠ x) :
    Frame.lookup? (L.map fun q => (key q, v q)) x = none := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.map_cons, Frame.lookup?, hx a (List.mem_cons_self ..), ↓reduceIte]
      exact ih fun q hq => hx q (List.mem_cons_of_mem _ hq)

/-- Finishing a pointer-returning call: the named return's pointer re-points the target. -/
theorem finish_returned_ptr {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    {r' : Runtime} {s : Word} {lay : StorageLayout}
    (hl : r'.lookupLocal? b.name = some (Value.storageSlotRef s lay)) {L L' : LocalEnv}
    {t : String} (ht : IsRef (LocalEnv.lookup? L t))
    (hL : LocalEnv.assign? L t (Value.storageSlotRef s lay) = some L') :
    internalCallFinish G [t] L (.returned r' []) = pure (.normal { r' with locals := L' }) := by
  have ha : ({ r' with locals := L } : Runtime).assignStorageRefValue? t
      (Value.storageSlotRef s lay) = some { r' with locals := L' } := by
    unfold IsRef at ht
    split at ht <;> rename_i hv <;> first
      | exact ht.elim
      | simp [Runtime.assignStorageRefValue?, Runtime.lookupLocal?, hv, hL]
  simp [internalCallFinish, hG, collectReturnBindingsRef, collectReturnBindingsRef.collect, hl,
    internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, ha,
    solidcore_simps]

/-- The callee's relation, with its named pointer return holding its default pointer. -/
theorem call_enterR {d0 d : DenoteState} {rt : Runtime} {g : String} {as : List String}
    {msG : List MStmt} {G : InternalFunction} {b : BindingDecl} {srcs : List ArgSrc}
    (hR : SRel X S d0 d rt)
    (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b]) (hb : b.isStorageRef = true)
    (hbn : b.name ∉ G.params.map (·.name)) :
    ∃ frame, Expr.evalRefArgList X.ctx rt (as.map Expr.var) =
        pure (srcs.map (ArgSrc.cv d0 d), rt) ∧
      G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some frame ∧
      SRel X ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name) d0 d
        { rt with locals := [frame] } := by
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  refine ⟨frame, hargs, hfr, hRG.addRef ?_⟩
  rw [calleeFrame hR hc.params hc.links, Option.some.injEq] at hfr
  subst hfr
  have hnone : Frame.lookup? ((G.params.zip srcs).map fun q =>
      (q.1.name, q.2.cv d0 d)) b.name = none :=
    frame_lookup_map_none (key := fun q : BindingDecl × ArgSrc => q.1.name) fun q hq he =>
      hbn (he ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)
  simp only [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_append_none hnone,
    InternalFunction.returnDefaultBindings, hG, List.map_cons, List.map_nil,
    BindingDecl.defaultBinding, hb, ↓reduceIte, Frame.lookup?]
  trivial

theorem calleeScopeR_le (ps : List BindingDecl) (srcs : List ArgSrc) (r : String) :
    (calleeScope ps srcs).Le (calleeScopeR ps srcs r) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, (fun _ h => nomatch h), fun _ h => h,
   fun _ h => h, fun _ h => h⟩

/-- Finishing a pointer-returning callee that falls through. -/
theorem finish_normal_ptr {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    {r' : Runtime} {s : Word} {lay : StorageLayout}
    (hl : r'.lookupLocal? b.name = some (Value.storageSlotRef s lay)) {L L' : LocalEnv}
    {t : String} (ht : IsRef (LocalEnv.lookup? L t))
    (hL : LocalEnv.assign? L t (Value.storageSlotRef s lay) = some L') :
    internalCallFinish G [t] L (.normal r') = pure (.normal { r' with locals := L' }) := by
  have h := finish_returned_ptr hG hl ht hL
  simp only [internalCallFinish, List.isEmpty_nil, ↓reduceIte] at h ⊢
  exact h

/-- The caller after a pointer-returning call. -/
theorem callPtr_cont {d0 d d' : DenoteState} {rt rt' : Runtime} {t m : String}
    {lay : StorageLayout} {msG : List MStmt} {L' : LocalEnv} (hR : SRel X S d0 d rt)
    (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hst : StorageAgrees d'.world rt'.state) (hE : EnvFixed d0 d') (herr : d'.errors = X.errs)
    (himm : rt'.state.immutables = X.imm0) (hlog : LogsRel X d' rt')
    (hcb : X.cleanBoolSlots = true → CleanBoolSlots d'.world)
    (hlt : lookupValue d'.bindings m < 2 ^ 256)
    (hL : LocalEnv.assign? rt.locals t (Value.storageSlotRef (lookupValue d'.bindings m) lay) =
      some L')
    (hl' : LocalEnv.lookup? L' t = some (Value.storageSlotRef (lookupValue d'.bindings m) lay))
    (ho' : ∀ c, c ≠ t → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c)
    (fmp' : Option Nat := none)
    (hfmp : ∀ fp, fmp' = some fp → (d'.world.memory 64).val = fp ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent d'.world := by intro _ h; cases h)
    (sa' : List Nat := []) (hsa : ∀ s ∈ sa', SmallArraySlot d'.world s := by intro _ h; cases h)
    (cs' : List (String × EnvW))
    (hcs : ∀ c ∈ cs', lookupValue d'.bindings c.1 = c.2.val d0) :
    SRel X { (S.dropC t).addPtr ⟨t, 0, lay, some m⟩ with fmp := fmp', smallArr := sa', consts := cs' } d0 d'
      { rt' with locals := L' } :=
  { ((hR.restore (rt' := rt') hx hfresh hst hE herr himm hlog hcb fmp' hfmp sa' hsa).assignC
      (rt := { rt' with locals := rt.locals }) hL ho').addPtr (p := ⟨t, 0, lay, some m⟩)
      (by simpa [Runtime.lookupLocal?, PtrLink.slotAt] using hl') (by simpa [PtrLink.slotAt] using hlt)
    with consts := hcs }

/-- The named return of a fall-through, read off the callee's final scope. -/
def PtrRetIn (SG' : DScope) (r m : String) (lay : StorageLayout) : Prop :=
  ∃ p ∈ SG'.ptrs, p.c = r ∧ p.src = some m ∧ p.slot = 0 ∧ p.layout = lay

/-- **A call returning a storage pointer** (through the callee's named return, by `return;` or
    by falling through) into the pointer local `t`, which then points at the slot the inlined
    slice bound to `m`. -/
theorem stmtOK_callPtr {md : Mode} {g t m : String} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {ftG rvG : Bool}
    {lay : StorageLayout} (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b])
    (hb : b.isStorageRef = true) (hbn : b.name ∉ G.params.map (·.name)) (ht : t ∈ S.refs)
    (hbody : StmtOK X ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name) SG' ftG rvG
      (.calleePtr b.name m lay) msG G.body)
    (hfin : ftG = true → PtrRetIn SG' b.name m lay) :
    StmtOK X S { (S.dropC t).addPtr ⟨t, 0, lay, some m⟩ with
        fmp := if rvG then none else SG'.fmp, smallArr := SG'.smallArr,
        consts := if rvG then S.consts else SG'.consts }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enterR hR hc hG hb hbn
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».returned d' rt' vs =>
    obtain ⟨hrv, rfl, ⟨_, hst, hE, herr, himm, hlog, hcb, hsa⟩, hl, hlt, -⟩ := ho
    subst hrv
    obtain ⟨L', -, hL, hl', ho'⟩ := assignStorageRef_of (hR.refs t ht)
      (Value.storageSlotRef (lookupValue d'.bindings m) lay)
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_ptr hG hl (hR.refs t ht) hL)) nofun, rfl,
      callPtr_cont hR hx hc.fresh hst hE herr himm hlog hcb hlt hL hl' ho'
        none (by intro _ h; cases h) SG'.smallArr hsa S.consts
        (hR.restore (rt' := rt') hx hc.fresh hst hE herr himm hlog hcb).consts, Shape.assign hL⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩
  case «continue».normal d' rt' =>
    obtain ⟨hf, hRG', -⟩ := ho
    obtain ⟨p, hp, hpc, hps, hpz, hpl⟩ := hfin hf
    obtain ⟨hl, hlt⟩ := hRG'.ptrs p hp
    simp only [PtrLink.slotAt, hps, hpz, ↓reduceIte, hpc, hpl] at hl hlt
    obtain ⟨L', -, hL, hl', ho'⟩ := assignStorageRef_of (hR.refs t ht)
      (Value.storageSlotRef (lookupValue d'.bindings m) lay)
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_normal_ptr hG hl (hR.refs t ht) hL)) nofun, rfl,
      callPtr_cont hR hx hc.fresh hRG'.storage hRG'.env hRG'.errors hRG'.imm.1 hRG'.logs
        hRG'.cleanBool hlt hL hl' ho' (if rvG then none else SG'.fmp)
        (fun fp hfp => by cases rvG with | true => cases hfp | false => exact hRG'.fmp fp hfp)
        SG'.smallArr hRG'.smallArr (if rvG then S.consts else SG'.consts)
        (fun c hc' => by cases rvG with
          | true => exact (hR.restore (rt' := rt') hx hc.fresh hRG'.storage hRG'.env hRG'.errors
              hRG'.imm.1 hRG'.logs hRG'.cleanBool).consts c hc'
          | false => exact hRG'.consts c hc'),
      Shape.assign hL⟩

/-- **`$.slot := C`** for a pointer local `$` (a getter's named return), the model binding
    `m := C`. -/
theorem stmtOK_aliasAssignSlot {md : Mode} {r m : String} {C : Nat} {lay : StorageLayout}
    (hr : r ∈ S.refs) (hm : m ∉ (S.dropC r).mnames) (hC : C < 2 ^ 256) :
    StmtOK X S { (S.dropC r).addPtr ⟨r, 0, lay, some m⟩ with consts := (m, .lit C) :: S.consts }
      true false md [.letVar m (.literal C)] (.storageAliasAssignSlot r C lay) := by
  intro d0 d rt hR
  obtain ⟨L', ha, hL, hl, ho⟩ := assignStorageRef_of (hR.refs r hr) (Value.storageSlotRef C lay)
  refine ⟨.normal { rt with locals := L' }, ⟨1, by simp [Stmt.eval, ha, solidcore_simps]⟩, ?_⟩
  rw [execStmtList_singleton, exec_letVar (v := C)
    (by simp [evalExpr, Compiler.Proofs.SolidityImport.SolAST.wordNormalize_eq_of_lt hC])]
  have h1 := ((hR.assignC hL ho).bind C hm).addPtr (p := ⟨r, 0, lay, some m⟩)
    (by simpa [Runtime.lookupLocal?, PtrLink.slotAt, lookupValue_bindValue_eq] using hl)
    (by simpa [PtrLink.slotAt, lookupValue_bindValue_eq] using hC)
  refine ⟨rfl, { h1 with consts := fun k hk => ?_ }, Shape.assign hL⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [lookupValue_bindValue_eq, EnvW.val]
  · exact h1.consts k hk

end VeritySolidCore.Direct
