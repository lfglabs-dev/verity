import VeritySolidCore.Direct.CertFn

/-!
# ERC-7201 indirect-slot storage-pointer helper rule (`InitSlotPtrE`)

Certifies the OpenZeppelin 5 `Initializable` storage-pointer helper pattern:
- Model: `[letVar slotName (literal K), letVar rawSlotName (localVar slotName)]`
- SolidCore:
  `[storageAlias retVar _, captureReturn [retVar] (internalCall [retVar] fnName []), storageAliasFrom aliasVar retVar]`
where `fnName` calls a 0-arg `bytes32` constant getter `slotFn` (`return K`) and executes
`storageAliasAssignSlotOf res (.var sv) lay`.

Adds `(slotName, .lit K)`, `(rawSlotName, .lit K)` to `S.consts` and `⟨retVar, K, lay, none⟩`,
`⟨aliasVar, K, lay, none⟩` to `S.ptrs` while leaving `rt.state`, `world`, and `NoStorageAliasIn` unchanged.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (Interaction)

set_option autoImplicit false

/-- Check that `Gslot` is a 0-arg `bytes32` constant getter returning `K`. -/
def isConstBytes32Fn (K : Nat) (G : InternalFunction) : Bool :=
  G.params.isEmpty &&
  match G.returns, G.body with
  | [r], .block [.skip, .block [.returnValues [.word k]]] =>
      !r.isStorageRef && tyEqB r.ty (.fixedBytes 32) && k == K
  | _, _ => false

/-- Extract `(slotFn, lay)` from a 0-arg ERC-7201 storage-pointer getter `G`. -/
def extractSlotPtrHelperFn? (G : InternalFunction) : Option (String × StorageLayout) :=
  if !G.params.isEmpty then none
  else match G.returns, G.body with
  | [res],
    .block [
      .skip,
      .block [
        .varDecl (.fixedBytes 32) hv none,
        .block [
          .varDecl (.fixedBytes 32) rv none,
          .captureReturn [rv1] (.internalCall [rv2] sf []),
          .assign (.var hv1) (.var rv3)
        ],
        .varDecl (.fixedBytes 32) sv (some (.var hv2)),
        .storageAliasAssignSlotOf res1 (.var sv1) lay
      ]
    ] =>
      if res.isStorageRef && res1 == res.name &&
          hv1 == hv && hv2 == hv && rv1 == rv && rv2 == rv && rv3 == rv && sv1 == sv &&
          hv != rv && hv != res.name && rv != res.name && sv != res.name && sv != hv then
        some (sf, lay)
      else none
  | _, _ => none

private theorem eval_constBytes32Fn {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {K : Nat} {G : InternalFunction} (hK : K < 2 ^ 256) (hG : isConstBytes32Fn K G = true) :
    Stmt.eval 3 table ctx rt G.body = pure (.returned rt [.word K]) := by
  unfold isConstBytes32Fn at hG
  cases hp : G.params <;> simp only [hp, List.isEmpty_nil, List.isEmpty_cons, Bool.false_and, Bool.true_and, Bool.false_eq_true] at hG
  split at hG; swap; cases hG
  rename_i r k hr hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  obtain ⟨⟨_, _⟩, rfl⟩ := hG
  rw [hb]
  have hnw : normWord k = k := by simp [normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, Nat.mod_eq_of_lt hK]
  have hrl : ∀ r1 : Runtime, Expr.evalReturnList ctx r1 [.word k] = pure ([.word k], r1) := by
    intro r1; unfold Expr.evalReturnList
    simp [Expr.listEvalFuel, Expr.orderFuel, Expr.evalReturnListFuel, Expr.evalReturnValue,
      Expr.eval, Expr.evalFuel, hnw, Pure.pure, Interaction.pure, Bind.bind, Interaction.bind]
  simp [Stmt.eval, Stmt.evalList, hrl, SolI.caught, tryCatch, tryCatchThe,
    MonadExceptOf.tryCatch, Interaction.tryCatch, Pure.pure, Interaction.pure,
    Bind.bind, Interaction.bind, Functor.map, Interaction.map, Result.mapRuntime,
    Runtime.popScope, Runtime.pushScope]

private theorem eval_slotPtr_callBlock {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {slotFn hv rv : String} {K : Nat} {Gslot : InternalFunction} {f0 : Frame} {fs : LocalEnv}
    (hK : K < 2 ^ 256) (hSl : table.lookup? slotFn = some Gslot) (hGsl : isConstBytes32Fn K Gslot = true)
    (hLoc : rt.locals = ((hv, .fixedBytes 32 0) :: f0) :: fs) (h1 : hv ≠ rv) :
    Stmt.eval 6 table ctx rt
      (.block [.varDecl (.fixedBytes 32) rv none,
        .captureReturn [rv] (.internalCall [rv] slotFn []),
        .assign (.var hv) (.var rv)]) =
      pure (.normal { rt with locals := ((hv, .fixedBytes 32 K) :: f0) :: fs }) := by
  have hGslP : Gslot.params = [] := by
    unfold isConstBytes32Fn at hGsl; cases h : Gslot.params <;> simp [h] at hGsl; rfl
  obtain ⟨r0, hr0, hty0, hns0⟩ : ∃ r0, Gslot.returns = [r0] ∧ r0.ty = .fixedBytes 32 ∧ r0.isStorageRef = false := by
    unfold isConstBytes32Fn at hGsl; rw [hGslP] at hGsl; simp only [List.isEmpty_nil, Bool.true_and] at hGsl
    split at hGsl; swap; cases hGsl
    rename_i r _ hr _; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGsl
    exact ⟨r, hr, tyEqB_eq hGsl.1.2, hGsl.1.1⟩
  have hfb : Ty.coerceValue? (.fixedBytes 32) (.word K) = some (.fixedBytes 32 K) := by
    simp [Ty.coerceValue?]
  have hne : (rv == hv) = false := beq_false_of_ne h1.symm
  have hne' : (hv == rv) = false := beq_false_of_ne h1
  rw [Stmt.eval]; dsimp only
  rw [Stmt.evalList, Stmt.eval]
  simp only [Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Ty.defaultValue, hLoc,
    Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  rw [Stmt.evalList, Stmt.eval, Stmt.eval]
  simp only [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel,
    SolI.caught, tryCatch, tryCatchThe,
    MonadExceptOf.tryCatch, Interaction.tryCatch, Pure.pure, Interaction.pure,
    Bind.bind, Interaction.bind, Functor.map, Interaction.map, hSl,
    internalCallEnter?, InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings,
    BindingDecl.bindArgsRef?, BindingDecl.defaultBinding, hGslP, hr0, hty0, hns0,
    List.map, List.nil_append, ↓reduceIte, Bool.false_eq_true]
  rw [eval_constBytes32Fn hK hGsl]
  simp [Stmt.evalList, Stmt.eval, internalCallFinish, coerceReturnBindingsRef,
    coerceReturnBindingsRef.coerce, internalCallAssign, hr0, hty0, hns0, hfb,
    Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
    Runtime.assignLocal?, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?,
    Frame.lookup?, Runtime.assignLocalRaw?, LocalEnv.assign?, Frame.assign?,
    Runtime.derefMemoryValue, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    Runtime.lookupMemoryRef?, Value.coerceLike?, Ty.coerceValue?,
    normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
    Nat.mod_eq_of_lt hK,
    Except.bind, liftM, MonadLift.monadLift, MonadLiftT.monadLift, SolI.ofExcept,
    Expr.eval, Expr.evalFuel, Expr.orderFuel, LValue.resolveWithRuntime, LValue.toExpr,
    LValue.wantsMemoryRefRhs,
    Expr.resolveLValue, Expr.resolveLValueFuel, ResolvedLValue.write, Runtime.popScope,
    Result.mapRuntime, hne, hne', h1, h1.symm, SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Interaction.tryCatch, Pure.pure, Interaction.pure, Bind.bind, Interaction.bind,
    Functor.map, Interaction.map]

private theorem eval_slotPtr_tail {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {hv sv resName : String} {K : Nat} {lay : StorageLayout}
    (hK : K < 2 ^ 256) (h2 : hv ≠ resName) (h4 : sv ≠ resName) (h5 : sv ≠ hv) :
    Stmt.evalList 6 table ctx
      { rt with locals := [(hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] }
      [.varDecl (.fixedBytes 32) sv (some (.var hv)),
       .storageAliasAssignSlotOf resName (.var sv) lay] =
      pure (.normal { rt with locals := [(sv, .fixedBytes 32 K), (hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageSlotRef K lay)]] }) := by
  have hwn : wordNormalize K = K := Nat.mod_eq_of_lt hK
  have h2' : (hv == resName) = false := beq_false_of_ne h2
  have h4' : (sv == resName) = false := beq_false_of_ne h4
  have h5' : (sv == hv) = false := beq_false_of_ne h5
  rw [Stmt.evalList, Stmt.eval]; dsimp only
  have hev1 : Expr.eval ctx
      { rt with locals := [(hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] }
      (.var hv) = pure (.fixedBytes 32 K,
        { rt with locals := [(hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] }) := by
    unfold Expr.eval Expr.orderFuel
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?,
      Frame.lookup?, Runtime.derefMemoryValue, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
      SolI.ofExcept, Pure.pure, Interaction.pure, Bind.bind, Interaction.bind]
  have hev2 : Expr.eval ctx
      { rt with locals := [(sv, .fixedBytes 32 K), (hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] }
      (.var sv) = pure (.fixedBytes 32 K,
        { rt with locals := [(sv, .fixedBytes 32 K), (hv, .fixedBytes 32 K)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] }) := by
    unfold Expr.eval Expr.orderFuel
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?,
      Frame.lookup?, Runtime.derefMemoryValue, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
      SolI.ofExcept, Pure.pure, Interaction.pure, Bind.bind, Interaction.bind]
  simp [Stmt.evalList, Stmt.eval, hev1, hev2, Ty.coerceValue?, Runtime.declareLocal,
    LocalEnv.declare, hwn, Value.expectWord, Runtime.assignStorageRefValue?,
    Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
    Runtime.assignLocalRaw?, LocalEnv.assign?, Frame.assign?, h2', h4', h5', h2, h4, h5,
    normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
    Nat.mod_eq_of_lt hK, SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Interaction.tryCatch, Pure.pure, Interaction.pure, Bind.bind, Interaction.bind,
    Functor.map, Interaction.map]

private theorem eval_slotPtrHelper_inner {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {slotFn hv rv sv resName : String} {K : Nat} {lay : StorageLayout} {Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hSl : table.lookup? slotFn = some Gslot) (hGsl : isConstBytes32Fn K Gslot = true)
    (hRes : rt.locals = [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]])
    (h1 : hv ≠ rv) (h2 : hv ≠ resName) (h3 : rv ≠ resName) (h4 : sv ≠ resName) (h5 : sv ≠ hv) :
    Stmt.eval 8 table ctx rt
      (.block [.skip, .block [
        .varDecl (.fixedBytes 32) hv none,
        .block [.varDecl (.fixedBytes 32) rv none,
          .captureReturn [rv] (.internalCall [rv] slotFn []),
          .assign (.var hv) (.var rv)],
        .varDecl (.fixedBytes 32) sv (some (.var hv)),
        .storageAliasAssignSlotOf resName (.var sv) lay]]) =
      pure (.normal { rt with locals := [[(resName, .storageSlotRef K lay)]] }) := by
  have h1s := eval_slotPtr_callBlock (table := table) (ctx := ctx)
    (rt := { rt with locals := [(hv, .fixedBytes 32 0)] :: [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]] })
    (f0 := []) (fs := [] :: [[(resName, .storageRef "__solidcore_uninitialized_storage_return")]])
    hK hSl hGsl rfl h1
  have htail := eval_slotPtr_tail (table := table) (ctx := ctx) (rt := rt) (lay := lay) hK h2 h4 h5
  rw [Stmt.eval]; dsimp only; rw [Stmt.evalList, Stmt.eval]
  simp only [Runtime.pushScope, hRes, Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  rw [Stmt.evalList, Stmt.eval]; dsimp only; rw [Stmt.evalList, Stmt.eval]
  simp only [Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Ty.defaultValue,
    Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  rw [Stmt.evalList, h1s]; simp only [Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  rw [htail]
  simp [Stmt.evalList, Runtime.popScope, Result.mapRuntime, Pure.pure, Interaction.pure, Bind.bind]

theorem stmtListEvals_callSlotPtr {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {retVar aliasVar fnName slotFn : String} {K : Nat} {lay : StorageLayout}
    {G Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hFn : table.lookup? fnName = some G) (hSl : table.lookup? slotFn = some Gslot)
    (hG : extractSlotPtrHelperFn? G = some (slotFn, lay)) (hGsl : isConstBytes32Fn K Gslot = true) :
    StmtListEvals table ctx rt
      [.storageAlias retVar "__solidcore_uninitialized_storage_return",
       .captureReturn [retVar] (.internalCall [retVar] fnName []),
       .storageAliasFrom aliasVar retVar]
      (.normal ((rt.declareLocal retVar (.storageSlotRef K lay)).declareLocal aliasVar (.storageSlotRef K lay))) := by
  unfold extractSlotPtrHelperFn? at hG
  cases hp : G.params with
  | cons _ _ => simp [hp] at hG
  | nil =>
  simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hG
  split at hG; swap; · exact absurd hG (by simp)
  rename_i res hv rv rv1 rv2 sf hv1 rv3 sv hv2 res1 sv1 lay1 hr hb
  split at hG; swap; · exact absurd hG (by simp)
  rename_i hc; cases hG
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hresSR, hres1⟩, hhv1⟩, hhv2⟩, hrv1⟩, hrv2⟩, hrv3⟩, hsv1⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  subst hres1 hhv1 hhv2 hrv1 hrv2 hrv3 hsv1
  refine ⟨10, ?_⟩
  have h1' : Stmt.eval 8 table { ctx with checked := true }
      { (rt.declareLocal retVar (.storageRef "__solidcore_uninitialized_storage_return")) with
        locals := [[(res.name, .storageRef "__solidcore_uninitialized_storage_return")]] } G.body =
      pure (.normal { (rt.declareLocal retVar (.storageRef "__solidcore_uninitialized_storage_return")) with
        locals := [[(res.name, .storageSlotRef K lay)]] }) := by
    rw [hb]; exact eval_slotPtrHelper_inner hK hSl hGsl rfl h1 h2 h3 h4 h5
  rw [Stmt.evalList, Stmt.eval]
  simp only [Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  rw [Stmt.evalList, Stmt.eval, Stmt.eval]
  simp only [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel,
    SolI.caught, tryCatch, tryCatchThe,
    MonadExceptOf.tryCatch, Interaction.tryCatch, Pure.pure, Interaction.pure,
    Bind.bind, Interaction.bind, Functor.map, Interaction.map, hFn,
    internalCallEnter?, InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings,
    BindingDecl.bindArgsRef?, BindingDecl.defaultBinding, uninitializedStorageReturnTarget,
    hp, hr, hresSR, List.map, List.nil_append, ↓reduceIte]
  rw [h1']
  simp only [Bind.bind, Interaction.bind, Pure.pure, Interaction.pure, internalCallFinish,
    collectReturnBindingsRef, collectReturnBindingsRef.collect, internalCallAssign, Except.bind, hr,
    Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, ↓reduceIte,
    Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?]
  cases hl : rt.locals <;>
    simp [Stmt.evalList, Stmt.eval, Runtime.declareLocal, LocalEnv.declare,
      Runtime.assignStorageRefValue?, Runtime.lookupLocal?,
      LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?,
      Runtime.lookupStorageBase?, StorageBase.toRefValue, hl, Bind.bind, Pure.pure, Interaction.pure]

private theorem lookupLocal_declareLocal_eq' (rt : Runtime) (x : String) (v : Value) :
    (rt.declareLocal x v).lookupLocal? x = some v := by
  cases hl : rt.locals <;> simp [Runtime.declareLocal, LocalEnv.declare, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hl]

private theorem lookupLocal_declareLocal_ne' {rt : Runtime} {x y : String} {v : Value} (h : y ≠ x) :
    (rt.declareLocal x v).lookupLocal? y = rt.lookupLocal? y := by
  cases hl : rt.locals <;> simp [Runtime.declareLocal, LocalEnv.declare, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hl, h.symm]

theorem declareLocal_locals_len {rt : Runtime} {x : String} {v : Value} (hne : rt.locals ≠ []) :
    (rt.declareLocal x v).locals.length = rt.locals.length := by
  cases hl : rt.locals with
  | nil => exact absurd hl hne
  | cons _ _ => simp [Runtime.declareLocal, LocalEnv.declare, hl]

theorem declareLocal_locals_ne_nil (rt : Runtime) (x : String) (v : Value) :
    (rt.declareLocal x v).locals ≠ [] := by
  cases hl : rt.locals <;> simp [Runtime.declareLocal, LocalEnv.declare, hl]

private theorem sRel_callSlotPtr_ptrs {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {slotName rawSlotName retVar aliasVar : String} {K : Nat} {lay : StorageLayout}
    (hR : SRel X S d0 d rt) (hK : K < 2 ^ 256)
    (hm1 : slotName ∉ S.mnames) (hm2 : rawSlotName ∉ S.mnames)
    (hc1 : retVar ∉ S.cnames) (hc2 : aliasVar ∉ S.cnames) (hne : retVar ≠ aliasVar) :
    let d' : DenoteState := { d with bindings := bindValue (bindValue d.bindings slotName K) rawSlotName K }
    let rt' : Runtime := (rt.declareLocal retVar (.storageSlotRef K lay)).declareLocal aliasVar (.storageSlotRef K lay)
    ∀ p ∈ (⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs),
      rt'.lookupLocal? p.c = some (Value.storageSlotRef (p.slotAt d') p.layout) ∧ p.slotAt d' < 2 ^ 256 := by
  intro d' rt' p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | hp'
  · exact ⟨by simp [rt', PtrLink.slotAt, lookupLocal_declareLocal_eq'], hK⟩
  · exact ⟨by simp [rt', PtrLink.slotAt, lookupLocal_declareLocal_ne' hne, lookupLocal_declareLocal_eq'], hK⟩
  · have hc1' : p.c ≠ retVar := fun he => hc1 (by simp [DScope.cnames]; exact Or.inr (Or.inl ⟨p, hp', he⟩))
    have hc2' : p.c ≠ aliasVar := fun he => hc2 (by simp [DScope.cnames]; exact Or.inr (Or.inl ⟨p, hp', he⟩))
    have hsrc : p.slotAt d' = p.slotAt d := by
      unfold PtrLink.slotAt; cases hs : p.src with
      | none => rfl
      | some m =>
          have hm1' : m ≠ slotName := fun he => hm1 (by simp [DScope.mnames]; exact Or.inr (Or.inr ⟨p, hp', he ▸ hs⟩))
          have hm2' : m ≠ rawSlotName := fun he => hm2 (by simp [DScope.mnames]; exact Or.inr (Or.inr ⟨p, hp', he ▸ hs⟩))
          simp [d', lookupValue_bindValue_ne _ _ hm2', lookupValue_bindValue_ne _ _ hm1']
    rw [lookupLocal_declareLocal_ne' hc2', lookupLocal_declareLocal_ne' hc1', hsrc]; exact hR.ptrs p hp'

theorem sRel_callSlotPtr {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {slotName rawSlotName retVar aliasVar : String} {K : Nat} {lay : StorageLayout}
    (hR : SRel X S d0 d rt) (hK : K < 2 ^ 256)
    (hm1 : slotName ∉ S.mnames) (hm2 : rawSlotName ∉ S.mnames)
    (hc1 : retVar ∉ S.cnames) (hc2 : aliasVar ∉ S.cnames) (hne : retVar ≠ aliasVar) :
    let d' : DenoteState := { d with bindings := bindValue (bindValue d.bindings slotName K) rawSlotName K }
    let rt' : Runtime := (rt.declareLocal retVar (.storageSlotRef K lay)).declareLocal aliasVar (.storageSlotRef K lay)
    let S' : DScope := { S with
      consts := (rawSlotName, .lit K) :: (slotName, .lit K) :: S.consts
      ptrs := ⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs }
    SRel X S' d0 d' rt' := by
  intro d' rt' S'
  have hlkOther : ∀ x, x ≠ retVar → x ≠ aliasVar → rt'.lookupLocal? x = rt.lookupLocal? x := by
    intro x hx1 hx2; simp only [rt', lookupLocal_declareLocal_ne' hx2, lookupLocal_declareLocal_ne' hx1]
  have hlkB : ∀ m, m ≠ slotName → m ≠ rawSlotName → lookupValue d'.bindings m = lookupValue d.bindings m := by
    intro m hm1' hm2'
    rw [show d'.bindings = bindValue (bindValue d.bindings slotName K) rawSlotName K from rfl,
      lookupValue_bindValue_ne _ _ hm2', lookupValue_bindValue_ne _ _ hm1']
  refine { hR with
    env := by cases hR.env; constructor <;> assumption
    locals := fun l hl => by
      have hm1' : l.m ≠ slotName := fun he => hm1 (by simp [DScope.mnames]; exact Or.inl ⟨l, hl, he⟩)
      have hm2' : l.m ≠ rawSlotName := fun he => hm2 (by simp [DScope.mnames]; exact Or.inl ⟨l, hl, he⟩)
      have hc1' : l.c ≠ retVar := fun he => hc1 (by simp [DScope.cnames]; exact Or.inl ⟨l, hl, he⟩)
      have hc2' : l.c ≠ aliasVar := fun he => hc2 (by simp [DScope.cnames]; exact Or.inl ⟨l, hl, he⟩)
      obtain ⟨h1, h2⟩ := hR.locals l hl
      exact ⟨by rw [hlkOther l.c hc1' hc2', h1]; unfold LocalLink.val; cases l.fb32 <;> simp [hlkB l.m hm1' hm2'],
             by simpa [hlkB l.m hm1' hm2'] using h2⟩
    ptrs := sRel_callSlotPtr_ptrs hR hK hm1 hm2 hc1 hc2 hne
    consts := fun c hc => by
      simp only [S', List.mem_cons] at hc
      rcases hc with rfl | rfl | hc'
      · exact lookupValue_bindValue_eq _ _ _
      · by_cases heq : slotName = rawSlotName
        · subst heq; exact lookupValue_bindValue_eq _ _ _
        · dsimp only [d', EnvW.val]; rw [lookupValue_bindValue_ne _ _ heq, lookupValue_bindValue_eq]
      · have hm1' : c.1 ≠ slotName := fun he => hm1 (by simp [DScope.mnames]; exact Or.inr (Or.inl ⟨c.2, he ▸ hc'⟩))
        have hm2' : c.1 ≠ rawSlotName := fun he => hm2 (by simp [DScope.mnames]; exact Or.inr (Or.inl ⟨c.2, he ▸ hc'⟩))
        simpa [hlkB c.1 hm1' hm2'] using hR.consts c hc'
    envs := fun e he => by
      rw [hlkOther e.1 (fun heq => hc1 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inl ⟨e.2, heq ▸ he⟩))))
        (fun heq => hc2 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inl ⟨e.2, heq ▸ he⟩))))]; exact hR.envs e he
    frames := declareLocal_locals_ne_nil _ _ _
    refs := fun r hr => by
      rw [hlkOther r (fun heq => hc1 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inl (heq ▸ hr))))))
        (fun heq => hc2 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inl (heq ▸ hr))))))]; exact hR.refs r hr
    fb := fun fb hfb => by
      rw [hlkOther fb.1 (fun heq => hc1 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fb.2.1, fb.2.2, heq ▸ hfb⟩)))))
        (fun heq => hc2 (by simp [DScope.cnames]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fb.2.1, fb.2.2, heq ▸ hfb⟩)))))]; exact hR.fb fb hfb }

/-- `StmtListOK` for the ERC-7201 indirect-slot storage-pointer helper call. -/
theorem stmtListOK_callSlotPtr {X : DCtx} {S : DScope} {md : Mode}
    {slotName rawSlotName retVar aliasVar fnName slotFn : String} {K : Nat} {lay : StorageLayout}
    {G Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hFn : X.table.lookup? fnName = some G) (hSl : X.table.lookup? slotFn = some Gslot)
    (hG : extractSlotPtrHelperFn? G = some (slotFn, lay)) (hGsl : isConstBytes32Fn K Gslot = true)
    (hm1 : slotName ∉ S.mnames) (hm2 : rawSlotName ∉ S.mnames)
    (hc1 : retVar ∉ S.cnames) (hc2 : aliasVar ∉ S.cnames) (hne : retVar ≠ aliasVar) :
    let S' : DScope := { S with
      consts := (rawSlotName, .lit K) :: (slotName, .lit K) :: S.consts
      ptrs := ⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs }
    StmtListOK X S S' true false md
      [.letVar slotName (.literal K), .letVar rawSlotName (.localVar slotName)]
      [.storageAlias retVar "__solidcore_uninitialized_storage_return",
       .captureReturn [retVar] (.internalCall [retVar] fnName []),
       .storageAliasFrom aliasVar retVar] := by
  intro S' d0 d rt hR
  refine ⟨_, stmtListEvals_callSlotPtr hK hFn hSl hG hGsl, ?_⟩
  have hwn : wordNormalize K = K := Nat.mod_eq_of_lt hK
  have hxm : execStmtList X.oracle X.fields d
      [.letVar slotName (.literal K), .letVar rawSlotName (.localVar slotName)] =
      .continue { d with bindings := bindValue (bindValue d.bindings slotName K) rawSlotName K } := by
    simp [execStmtList, execStmt, evalExpr, hwn]
  rw [hxm]
  refine ⟨rfl, sRel_callSlotPtr hR hK hm1 hm2 hc1 hc2 hne, ?_⟩
  refine ⟨(declareLocal_locals_len (declareLocal_locals_ne_nil _ _ _)).trans (declareLocal_locals_len hR.frames),
    fun i x hx hnone => ?_⟩
  cases hl : rt.locals with
  | nil => exact absurd hl hR.frames
  | cons f fs =>
      cases i with
      | zero =>
          have hx1 : x ≠ retVar := fun he => hx rfl (by simp [declsOfList, declsOf, he])
          have hx2 : x ≠ aliasVar := fun he => hx rfl (by simp [declsOfList, declsOf, he])
          simp [Runtime.declareLocal, LocalEnv.declare, frameLookup, Frame.lookup?, hl, hx1.symm, hx2.symm] at hnone ⊢
          exact hnone
      | succ j =>
          simpa [Runtime.declareLocal, LocalEnv.declare, frameLookup, hl] using hnone

/-! ## OpenZeppelin 5 `_isInitializing()` and `_checkInitializing()` (`onlyInitializing`) -/

/-- The standard OZ 5 `InitializableStorage` struct layout (`uint64 _initialized; bool _initializing;`). -/
abbrev initStorageLayout : StorageLayout :=
  .struct [.packedScalar 0 8 false .uint256, .packedScalar 8 1 false .bool]

/-- Recognizes a 0-arg `bool`-returning `_isInitializing()` helper calling `fnPtr` and returning `$[1]`. -/
def extractIsInitFn? (G : InternalFunction) : Option String :=
  if G.params.isEmpty && G.returns.length == 1 then
    match G.returns with
    | [⟨_, .bool, false⟩] =>
        match G.body with
        | .block [.skip, .block [
            .storageAlias ret1 "__solidcore_uninitialized_storage_return",
            .captureReturn [ret2] (.internalCall [ret3] fnPtr []),
            .storageAliasFrom al1 ret4,
            .returnValues [.index (.var al2) (.word 1)]]] =>
            if ret1 == ret2 && ret2 == ret3 && ret3 == ret4 && al1 == al2 then some fnPtr else none
        | _ => none
    | _ => none
  else none

/-- Recognizes a 0-arg void `_checkInitializing()` helper calling `fnIsInit` and reverting `errName` if false. -/
def extractCheckInitFn? (G : InternalFunction) : Option (String × String) :=
  if G.params.isEmpty && G.returns.isEmpty then
    match G.body with
    | .block [.block [
        .varDecl .bool hv1 none,
        .block [
          .varDecl .bool rv1 none,
          .captureReturn [rv2] (.internalCall [rv3] fnIsInit []),
          .assign (.var hv2) (.var rv4)],
        .ifElse (.unary .logicalNot (.var hv3)) (.block [.revert errName []]) .skip]] =>
        if hv1 == hv2 && hv2 == hv3 && rv1 == rv2 && rv2 == rv3 && rv3 == rv4 && hv1 != rv1 then
          some (fnIsInit, errName)
        else none
    | _ => none
  else none

/-- True iff `ctx.errorDecl? errName` is a 0-field custom error. -/
def isErrorDecl0 (P : Contract) (errName : String) : Bool :=
  match P.errorDecls.find? (fun d => d.name == errName) with
  | some d => d.fields.isEmpty
  | none => false

private theorem extractIsInitFn?_spec {G : InternalFunction} {fnPtr : String}
    (h : extractIsInitFn? G = some fnPtr) :
    G.params = [] ∧ ∃ rn ret1 al1, G.returns = [⟨rn, .bool, false⟩] ∧
      G.body = .block [.skip, .block [
        .storageAlias ret1 "__solidcore_uninitialized_storage_return",
        .captureReturn [ret1] (.internalCall [ret1] fnPtr []),
        .storageAliasFrom al1 ret1,
        .returnValues [.index (.var al1) (.word 1)]]] := by
  unfold extractIsInitFn? at h
  split at h; swap; cases h; rename_i hpr
  split at h; swap; cases h; rename_i rn hret
  split at h; swap; cases h; rename_i ret1 ret2 ret3 fnP al1 ret4 al2 hbd
  split at h; swap; cases h; rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.some.injEq] at hpr hc h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc; subst h
  exact ⟨hpr.1, rn, ret1, al1, hret, hbd⟩

private theorem extractCheckInitFn?_spec {G : InternalFunction} {fnIsInit errName : String}
    (h : extractCheckInitFn? G = some (fnIsInit, errName)) :
    G.params = [] ∧ G.returns = [] ∧ ∃ hv1 rv1, hv1 ≠ rv1 ∧
      G.body = .block [.block [
        .varDecl .bool hv1 none,
        .block [
          .varDecl .bool rv1 none,
          .captureReturn [rv1] (.internalCall [rv1] fnIsInit []),
          .assign (.var hv1) (.var rv1)],
        .ifElse (.unary .logicalNot (.var hv1)) (.block [.revert errName []]) .skip]] := by
  unfold extractCheckInitFn? at h
  split at h; swap; cases h; rename_i hpr
  split at h; swap; cases h; rename_i hv1 rv1 rv2 rv3 fnI hv2 rv4 hv3 en hbd
  split at h; swap; cases h; rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff, Option.some.injEq, Prod.mk.injEq] at hpr hc h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne⟩ := hc; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hpr.1, hpr.2, hv1, rv1, hne, hbd⟩

private theorem eval_isInit_read (ctx : Context) (rt : Runtime) (K : Nat) (al : String)
    (hK : K < 2 ^ 256) (hraw : rt.state.loadSlot K < 2 ^ 256)
    (hlk : rt.lookupLocal? al = some (.storageSlotRef K initStorageLayout)) :
    ExprEvals ctx rt (.index (.var al) (.word 1))
      (.word (if laneOf (rt.state.loadSlot K) 8 1 = 0 then 0 else 1)) rt := by
  have hb : rt.lookupStorageBase? al = some (.slot K initStorageLayout) := by
    simp [Runtime.lookupStorageBase?, hlk]
  have hw1 : ExprEvals ctx rt (.word 1) (.word 1) rt := by
    simpa [normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus] using exprEvals_word ctx rt 1
  have hpr : PathResolves ctx rt (.index (.var al) (.word 1)) K initStorageLayout [.word 1] :=
    pathResolves_index (pathResolves_var hb) hw1
  have hres : State.resolveStoragePathSlot rt.state K initStorageLayout [.word 1] =
      .ok (K, .packedScalar 8 1 false .bool) := by
    have h0 := resolveStoragePathSlot_struct rt.state (slot := K)
      (ls := [.packedScalar 0 8 false .uint256, .packedScalar 8 1 false .bool])
      (ord := 1) (off := 0) (lay := .packedScalar 8 1 false .bool) (by decide)
      (by simp [StorageLayouts.fieldOffsetAndLayout?, StorageLayouts.fieldOffsetAndLayoutFrom?,
        StorageLayout.cursorStep, SolidCore.Solidity.Source.wordBytes])
    have hK' : normWord (SolidCore.Solidity.Shared.norm K) = K := by
      simp [normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
        EvmYul.UInt256.size]; omega
    simpa [initStorageLayout, hK'] using h0
  have hload := loadStorageBasePath_slot (ctx := ctx) hres
  rw [loadStorageLayoutAt_packed (by decide) (by decide) hraw] at hload
  have hlt8 : laneOf (rt.state.loadSlot K) 8 1 < 2 ^ 8 := laneOf_lt _ 8 1
  have hlt256 : laneOf (rt.state.loadSlot K) 8 1 < 2 ^ 256 := lt_trans hlt8 (by decide)
  have hty : Ty.bool.storageValueFromWord? (laneOf (rt.state.loadSlot K) 8 1) =
      some (.word (if laneOf (rt.state.loadSlot K) 8 1 = 0 then 0 else 1)) := by
    by_cases hz : laneOf (rt.state.loadSlot K) 8 1 = 0 <;>
      simp [Ty.storageValueFromWord?, hz, SolidCore.Solidity.Source.boolWord, wordTruthy,
        SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, EvmYul.UInt256.size,
        Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt (show laneOf (rt.state.loadSlot K) 8 1 < 256 from hlt8)]
  rw [hty] at hload
  exact exprEvals_ptrPathRead (PtrPath.index PtrPath.var) hb hpr hload
    (by simp [Runtime.derefMemoryValue, Runtime.derefMemoryValueWithFuel])

private theorem stmtListEvals_append_any {table : FunctionTable} {ctx : Context}
    {cs1 cs2 : List CStmt} {rt rt1 : Runtime} {r : Result}
    (h1 : StmtListEvals table ctx rt cs1 (.normal rt1))
    (h2 : StmtListEvals table ctx rt1 cs2 r) :
    StmtListEvals table ctx rt (cs1 ++ cs2) r := by
  induction cs1 generalizing rt with
  | nil =>
      obtain ⟨n, hn⟩ := h1; simp [Stmt.evalList, Pure.pure, Interaction.pure] at hn
      cases hn; exact h2
  | cons c cs ih =>
      obtain ⟨n, hn⟩ := h1; rw [Stmt.evalList] at hn
      cases hc : Stmt.eval n table ctx rt c with
      | request _ _ => simp [hc, Bind.bind, Interaction.bind, Pure.pure, Interaction.pure] at hn
      | done e =>
          cases e with
          | error _ => simp [hc, Bind.bind, Interaction.bind, Pure.pure, Interaction.pure] at hn
          | ok r1 =>
              cases r1 with
              | normal rt' =>
                  simp only [hc, Bind.bind, Interaction.bind] at hn
                  exact stmtListEvals_cons_normal ⟨n, hc⟩ (ih ⟨n, hn⟩)
              | _ => simp [hc, Bind.bind, Interaction.bind, Pure.pure, Interaction.pure] at hn

private theorem eval_isInit_body {table : FunctionTable} {ctx : Context} {rt0 : Runtime}
    {fnPtr slotFn : String} {K : Nat} {Gis Gptr Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hraw : rt0.state.loadSlot K < 2 ^ 256)
    (hPtr : table.lookup? fnPtr = some Gptr) (hSl : table.lookup? slotFn = some Gslot)
    (hGis : extractIsInitFn? Gis = some fnPtr)
    (hGptr : extractSlotPtrHelperFn? Gptr = some (slotFn, initStorageLayout))
    (hGsl : isConstBytes32Fn K Gslot = true) :
    let b := if laneOf (rt0.state.loadSlot K) 8 1 = 0 then 0 else 1
    StmtEvals table ctx rt0 Gis.body (.returned rt0 [.word b]) := by
  intro b
  obtain ⟨_, _, ret1, al1, _, hbd⟩ := extractIsInitFn?_spec hGis
  let rt1 := (rt0.pushScope.pushScope.declareLocal ret1 (.storageSlotRef K initStorageLayout)).declareLocal
    al1 (.storageSlotRef K initStorageLayout)
  have hpre := stmtListEvals_callSlotPtr (ctx := ctx) (rt := rt0.pushScope.pushScope)
    (retVar := ret1) (aliasVar := al1) hK hPtr hSl hGptr hGsl
  have hidx := eval_isInit_read ctx rt1 K al1 hK hraw (lookupLocal_declareLocal_eq' _ _ _)
  have hret : StmtEvals table ctx rt1 (.returnValues [.index (.var al1) (.word 1)]) (.returned rt1 [.word b]) := by
    refine ⟨1, ?_⟩
    have hev : Expr.eval ctx rt1 (.index (.var al1) (.word 1)) = pure (.word b, rt1) :=
      hidx (Expr.orderFuel (.index (.var al1) (.word 1)) + 1) (Nat.lt_succ_self _)
    simp only [Stmt.eval, Expr.evalReturnList, Expr.evalReturnListFuel, Expr.evalReturnValue,
      Expr.listEvalFuel, hev, SolI.caught, tryCatch, tryCatchThe,
      MonadExceptOf.tryCatch, Interaction.tryCatch, Functor.map, Interaction.map,
      Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
      Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
  have hinner := stmtListEvals_append_any hpre (stmtListEvals_singleton hret)
  have hblk1 := stmtEvals_block hinner
  have hblk2 := stmtEvals_block (stmtListEvals_cons_normal (stmtEvals_skip table ctx rt0.pushScope)
    (stmtListEvals_singleton hblk1))
  rw [hbd]
  simpa [rt1, Result.mapRuntime, Runtime.popScope, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare] using hblk2

private theorem stmtEvals_isInit_call {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {rv fnIsInit fnPtr slotFn : String} {K : Nat} {Gis Gptr Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hraw : rt.state.loadSlot K < 2 ^ 256)
    (hIs : table.lookup? fnIsInit = some Gis)
    (hPtr : table.lookup? fnPtr = some Gptr) (hSl : table.lookup? slotFn = some Gslot)
    (hGis : extractIsInitFn? Gis = some fnPtr)
    (hGptr : extractSlotPtrHelperFn? Gptr = some (slotFn, initStorageLayout))
    (hGsl : isConstBytes32Fn K Gslot = true) :
    let b := if laneOf (rt.state.loadSlot K) 8 1 = 0 then 0 else 1
    StmtEvals table ctx (rt.pushScope.declareLocal rv (.word 0))
      (.captureReturn [rv] (.internalCall [rv] fnIsInit []))
      (.normal (rt.pushScope.declareLocal rv (.word b))) := by
  intro b
  obtain ⟨hpe, rn, _, _, hret, _⟩ := extractIsInitFn?_spec hGis
  let rt0 : Runtime := { rt with locals := [[(rn, .word 0)]] }
  obtain ⟨n1, hn1⟩ := eval_isInit_body (ctx := { ctx with checked := true }) (rt0 := rt0)
    hK hraw hPtr hSl hGis hGptr hGsl
  refine ⟨n1 + 2, ?_⟩
  rw [Stmt.eval, Stmt.eval]
  simp only [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel,
    SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Interaction.tryCatch,
    Pure.pure, Interaction.pure, Bind.bind, Interaction.bind, Functor.map, Interaction.map,
    hIs, internalCallEnter?, InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings,
    BindingDecl.bindArgsRef?, BindingDecl.defaultBinding, Ty.defaultValue, hpe, hret,
    List.map, List.nil_append, ↓reduceIte, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare]
  change (Interaction.bind (Stmt.eval n1 table { ctx with checked := true } rt0 Gis.body) _).bind _ = _
  rw [hn1]
  have hcoe : Value.coerceLike? (.word 0) (.word b) = some (.word b) := by
    dsimp [b]; split_ifs <;>
      simp [Value.coerceLike?, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus]
  simp [Bind.bind, Interaction.bind, Pure.pure, Interaction.pure, internalCallFinish,
    internalCallAssign, Except.bind, hret, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
    collectReturnBindingsRef, collectReturnBindingsRef.collect, hcoe, rt0,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
    Ty.coerceTupleValues?, Ty.coerceValue?, SolidCore.Solidity.Source.boolWord, wordTruthy,
    SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, EvmYul.UInt256.size,
    Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocalRaw?,
    LocalEnv.assign?, Frame.assign?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
  by_cases hz : laneOf (rt.state.loadSlot K) 8 1 = 0 <;>
    simp [b, hz, wordEq, SolidCore.Solidity.Source.boolWord, wordTruthy,
      SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, EvmYul.UInt256.size,
      Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
      Runtime.assignLocalRaw?, Value.coerceLike?, LocalEnv.assign?, Frame.assign?,
      Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Interaction.bind]

private theorem eval_checkInit_innerBlk {table : FunctionTable} {ctx : Context} {rt0 : Runtime}
    {hv1 rv1 fnIsInit fnPtr slotFn : String} {K : Nat} {Gis Gptr Gslot : InternalFunction}
    (hne : hv1 ≠ rv1) (hK : K < 2 ^ 256) (hraw : rt0.state.loadSlot K < 2 ^ 256)
    (hIs : table.lookup? fnIsInit = some Gis) (hPtr : table.lookup? fnPtr = some Gptr)
    (hSl : table.lookup? slotFn = some Gslot) (hGis : extractIsInitFn? Gis = some fnPtr)
    (hGptr : extractSlotPtrHelperFn? Gptr = some (slotFn, initStorageLayout))
    (hGsl : isConstBytes32Fn K Gslot = true) :
    let b := if laneOf (rt0.state.loadSlot K) 8 1 = 0 then 0 else 1
    StmtEvals table ctx (rt0.pushScope.pushScope.declareLocal hv1 (.word 0))
      (.block [.varDecl .bool rv1 none, .captureReturn [rv1] (.internalCall [rv1] fnIsInit []), .assign (.var hv1) (.var rv1)])
      (.normal (rt0.pushScope.pushScope.declareLocal hv1 (.word b))) := by
  intro b
  let rt1 := rt0.pushScope.pushScope.declareLocal hv1 (.word 0)
  let rt2 := rt1.pushScope.declareLocal rv1 (.word b)
  let rt3 := rt0.pushScope.pushScope.declareLocal hv1 (.word b)
  have hdecl2 : StmtEvals table ctx rt1.pushScope (.varDecl .bool rv1 none) (.normal (rt1.pushScope.declareLocal rv1 (.word 0))) :=
    ⟨1, by simp [Stmt.eval, Ty.defaultValue, Pure.pure, Interaction.pure]⟩
  have hcall := stmtEvals_isInit_call (ctx := ctx) (rt := rt1) (rv := rv1) hK hraw hIs hPtr hSl hGis hGptr hGsl
  have hrv : ExprEvals ctx rt2 (.var rv1) (.word b) rt2 :=
    exprEvals_var (by simp [Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
      Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt2])
      (by simp [Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt2]) rfl
  have hasg : StmtEvals table ctx rt2 (.assign (.var hv1) (.var rv1)) (.normal (rt3.pushScope.declareLocal rv1 (.word b))) := by
    have hev : Expr.eval ctx rt2 (.var rv1) = pure (.word b, rt2) := hrv (Expr.orderFuel (.var rv1) + 1) (Nat.lt_succ_self _)
    have hnr : (LValue.var hv1).wantsMemoryRefRhs rt2 = false := by
      simp [LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?,
        Frame.lookup?, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt1, rt2, hne.symm]
    refine ⟨1, ?_⟩; rw [Stmt.eval]; simp only [hnr, Bool.false_eq_true, ↓reduceIte, hev]
    simp [SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Interaction.tryCatch,
      Functor.map, Interaction.map, LValue.resolveWithRuntime, LValue.toExpr,
      Expr.resolveLValue, Expr.resolveLValueFuel, Expr.orderFuel, ResolvedLValue.write,
      Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, Runtime.lookupLocal?,
      LocalEnv.lookup?, Frame.lookup?, Runtime.assignLocal?, Runtime.assignLocalRaw?,
      Value.coerceLike?, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus,
      EvmYul.UInt256.size, LocalEnv.assign?, Frame.assign?, Runtime.pushScope, Runtime.declareLocal,
      LocalEnv.declare, hne.symm, rt1, rt2, rt3, Bind.bind, Pure.pure, Interaction.pure]
  simpa [Result.mapRuntime, Runtime.popScope, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt1, rt3] using
    stmtEvals_block (stmtListEvals_cons_normal hdecl2 (stmtListEvals_cons_normal hcall (stmtListEvals_singleton hasg)))

private theorem eval_checkInit_body {table : FunctionTable} {ctx : Context} {rt0 : Runtime}
    {fnIsInit fnPtr slotFn errName : String} {K : Nat}
    {Gchk Gis Gptr Gslot : InternalFunction} {decl : ErrorDecl}
    (hK : K < 2 ^ 256) (hraw : rt0.state.loadSlot K < 2 ^ 256)
    (hIs : table.lookup? fnIsInit = some Gis)
    (hPtr : table.lookup? fnPtr = some Gptr) (hSl : table.lookup? slotFn = some Gslot)
    (hGchk : extractCheckInitFn? Gchk = some (fnIsInit, errName))
    (hGis : extractIsInitFn? Gis = some fnPtr)
    (hGptr : extractSlotPtrHelperFn? Gptr = some (slotFn, initStorageLayout))
    (hGsl : isConstBytes32Fn K Gslot = true)
    (hErr : ctx.errorDecl? errName = some decl) (hErr0 : decl.fields = []) :
    StmtEvals table ctx rt0 Gchk.body
      (if laneOf (rt0.state.loadSlot K) 8 1 = 0 then .reverted rt0 (.custom errName []) else .normal rt0) := by
  obtain ⟨_, _, hv1, rv1, hne, hbd⟩ := extractCheckInitFn?_spec hGchk
  let b := if laneOf (rt0.state.loadSlot K) 8 1 = 0 then 0 else 1
  let rt1 := rt0.pushScope.pushScope.declareLocal hv1 (.word 0)
  let rt3 := rt0.pushScope.pushScope.declareLocal hv1 (.word b)
  have hdecl1 : StmtEvals table ctx rt0.pushScope.pushScope (.varDecl .bool hv1 none) (.normal rt1) :=
    ⟨1, by simp [Stmt.eval, Ty.defaultValue, Pure.pure, Interaction.pure, rt1]⟩
  have hinnerBlk := eval_checkInit_innerBlk (ctx := ctx) (rt0 := rt0) hne hK hraw hIs hPtr hSl hGis hGptr hGsl
  have hhv : ExprEvals ctx rt3 (.var hv1) (.word b) rt3 :=
    exprEvals_var (by simp [Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt3])
      (by simp [Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt3]) rfl
  have hnot : ExprEvals ctx rt3 (.unary .logicalNot (.var hv1)) (.word (if b = 0 then 1 else 0)) rt3 := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    have hv := hhv g (by simp [Expr.orderFuel] at hf ⊢; omega)
    rw [Expr.evalFuel.eq_def]; simp only [hv, Bind.bind]
    by_cases hz : laneOf (rt0.state.loadSlot K) 8 1 = 0 <;>
      simp [b, hz, UnaryOp.apply, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, Interaction.pure,
        Interaction.bind, SolidCore.Solidity.Source.boolWord, wordTruthy,
        SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, EvmYul.UInt256.size, Pure.pure]
  have hif : StmtEvals table ctx rt3
      (.ifElse (.unary .logicalNot (.var hv1)) (.block [.revert errName []]) .skip)
      (if laneOf (rt0.state.loadSlot K) 8 1 = 0 then .reverted rt3 (.custom errName []) else .normal rt3) := by
    by_cases hz : laneOf (rt0.state.loadSlot K) 8 1 = 0
    · have hrev : StmtEvals table ctx rt3 (.block [.revert errName []]) (.reverted rt3 (.custom errName [])) := by
        refine ⟨2, ?_⟩
        simp [Stmt.eval, Stmt.evalList, Expr.evalList, Expr.evalListFuel, Expr.listEvalFuel,
          Runtime.materializeForValueUseList, hErr, hErr0, Ty.coerceTupleValues?,
          Result.mapRuntime, Runtime.popScope, Runtime.pushScope, SolI.caught, tryCatch,
          tryCatchThe, MonadExceptOf.tryCatch, Interaction.tryCatch, Functor.map, Interaction.map,
          Bind.bind, Interaction.bind, Pure.pure, Interaction.pure]
      simpa [hz, b] using stmtEvals_ifElse_true (by simpa [hz, b] using hnot) rfl (by decide) hrev
    · simpa [hz, b] using stmtEvals_ifElse_false (by simpa [hz, b] using hnot) rfl rfl (stmtEvals_skip table ctx rt3)
  have hfull := stmtEvals_block (stmtListEvals_singleton (stmtEvals_block
    (stmtListEvals_cons_normal hdecl1 (stmtListEvals_cons_normal hinnerBlk (stmtListEvals_singleton hif)))))
  rw [hbd]; by_cases hz : laneOf (rt0.state.loadSlot K) 8 1 = 0 <;>
    simpa [hz, Result.mapRuntime, Runtime.popScope, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, rt3] using hfull

/-- Evaluates `_checkInitializing()` in SolidCore: returns `.normal rt` iff `laneOf (loadSlot K) 8 1 ≠ 0`,
    and reverts with `.custom errName []` otherwise. -/
theorem stmtEvals_checkInitializing {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {fnCheck fnIsInit fnPtr slotFn errName : String} {K : Nat}
    {Gchk Gis Gptr Gslot : InternalFunction} {decl : ErrorDecl}
    (hK : K < 2 ^ 256) (hraw : rt.state.loadSlot K < 2 ^ 256)
    (hChk : table.lookup? fnCheck = some Gchk)
    (hIs : table.lookup? fnIsInit = some Gis) (hPtr : table.lookup? fnPtr = some Gptr)
    (hSl : table.lookup? slotFn = some Gslot)
    (hGchk : extractCheckInitFn? Gchk = some (fnIsInit, errName))
    (hGis : extractIsInitFn? Gis = some fnPtr)
    (hGptr : extractSlotPtrHelperFn? Gptr = some (slotFn, initStorageLayout))
    (hGsl : isConstBytes32Fn K Gslot = true)
    (hErr : ctx.errorDecl? errName = some decl) (hErr0 : decl.fields = []) :
    StmtEvals table ctx rt (.captureReturn [] (.internalCall [] fnCheck []))
      (if laneOf (rt.state.loadSlot K) 8 1 = 0 then .reverted { rt with locals := [[]] } (.custom errName []) else .normal rt) := by
  obtain ⟨hpe, hre, _, _, _, _⟩ := extractCheckInitFn?_spec hGchk
  let rt0 : Runtime := { rt with locals := [[]] }
  have hErr' : ({ ctx with checked := true }).errorDecl? errName = some decl := hErr
  obtain ⟨n1, hn1⟩ := eval_checkInit_body (ctx := { ctx with checked := true }) (rt0 := rt0)
    hK hraw hIs hPtr hSl hGchk hGis hGptr hGsl hErr' hErr0
  refine ⟨n1 + 2, ?_⟩
  rw [Stmt.eval, Stmt.eval]
  simp only [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel,
    SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Interaction.tryCatch,
    Pure.pure, Interaction.pure, Bind.bind, Interaction.bind, Functor.map, Interaction.map,
    hChk, internalCallEnter?, InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings,
    BindingDecl.bindArgsRef?, hpe, hre, List.map, List.nil_append]
  have h1' : Stmt.eval n1 table { ctx with checked := true }
      { state := rt.state, locals := [[]], memory := rt.memory,
        nextMemory := rt.nextMemory, nextMemoryByte := rt.nextMemoryByte, returnData := rt.returnData }
      Gchk.body = pure (if laneOf (rt.state.loadSlot K) 8 1 = 0 then .reverted rt0 (.custom errName []) else .normal rt0) := hn1
  rw [h1']
  by_cases hz : laneOf (rt.state.loadSlot K) 8 1 = 0 <;>
    simp [hz, Pure.pure, Interaction.pure, internalCallFinish, collectReturnBindingsRef,
      collectReturnBindingsRef.collect, internalCallAssign, hre, rt0]

end VeritySolidCore.Direct.Bytes
