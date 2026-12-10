import Compiler.Proofs.SolidityImport.SolAST.StateBridge

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (Address Account WorldState TransactionJournal SolcoreFrameSnapshot SolcoreExecState)
open Compiler.Proofs.SolidityImport.SolAST

variable {errs : List ErrorDef}

/-!
# Stage 2 Proof Library (`WP-2D`): Modular Internal Calls, Modifiers, Dead-Temp Framing & `DecodedCall` Entry Bridging

Provides mechanized compositional refinement theorems connecting modular `SolAST`
constructs (`SolExpr.internalCall`, `SolModifier` / `.placeholder`, and `evalEntry`)
to Verity's flat `CompilationModel.Denote` execution (`execStmtList` and
`Transactions.executeBody`), without flattening `SolAST`:

1. **Dead-Temp Framing & `LocalMap` Algebra**:
   `VerityWritesDisjointFrom`, conservative assigned-variable collectors
   `stmtAssignedVars` / `stmtListAssignedVars`, `execStmtList_preserves_unwritten_binding`
   (for `.continue`, `.stop`, and `.return`), `solStateRefinesDenote_restore_caller_locals`,
   and `deadTemp_letVar_preserves` / `deadTemp_assignVar_preserves`.
2. **Non-Recursive `internalCall` Inlining Soundness**:
   `bindCalleeFrame_refines`, `evalInternalCall_inlined_refines`,
   `evalExpr_internalCall_refines`, and `internalCall_inlined_refines`.
3. **Modifier Wrapping & `.placeholder` (`_`) Splicing Soundness**:
   Fuel monotonicity of `SolAST` evaluation, `substPlaceholder_sound`,
   `modifier_single_wrap_refines`, `modifier_guarded_placeholder_refines`,
   `modifierParamDecls_refines`, and `prepareModifiedBody_refines`.
4. **External Entry-Point & Storage-Invariant Bridging**:
   `evalEntry_refines_executeBody` (connecting `InitialWorldAligned`,
   `DecodedCall`, nonpayable guard alignment, and modified body refinement to
   `Transactions.executeBody` + `SolOutcomeRefinesFrameResult`) and
   `evalEntry_preserves_storageInvariant_of_executeBody`.
-/

/-! ## 1. Dead-Temp Framing & `LocalMap` Algebra -/

/-- Every Verity variable name in `writtenNames` is outside the image of `localMap`
    (e.g. alpha-renamed callee locals `__inlined_fn_*` or compiler temps `__sol_tmp_*`). -/
def VerityWritesDisjointFrom (localMap : LocalMap) (writtenNames : List String) : Prop :=
  ∀ v ∈ writtenNames, localMap.disjointTarget v

@[simp] theorem verityWritesDisjointFrom_nil (localMap : LocalMap) :
    VerityWritesDisjointFrom localMap [] ↔ True := by
  simp [VerityWritesDisjointFrom]

@[simp] theorem verityWritesDisjointFrom_cons (localMap : LocalMap) (v : String) (vs : List String) :
    VerityWritesDisjointFrom localMap (v :: vs) ↔
      (localMap.disjointTarget v ∧ VerityWritesDisjointFrom localMap vs) := by
  unfold VerityWritesDisjointFrom
  constructor
  · intro h
    exact ⟨h v (List.Mem.head vs), fun x hx => h x (List.Mem.tail v hx)⟩
  · rintro ⟨hv, hvs⟩ x hx
    cases hx with
    | head => exact hv
    | tail _ hMem => exact hvs x hMem

theorem verityWritesDisjointFrom_append (localMap : LocalMap) (xs ys : List String) :
    VerityWritesDisjointFrom localMap (xs ++ ys) ↔
      (VerityWritesDisjointFrom localMap xs ∧ VerityWritesDisjointFrom localMap ys) := by
  unfold VerityWritesDisjointFrom
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left ys hx),
           fun y hy => h y (List.mem_append_right xs hy)⟩
  · rintro ⟨hx, hy⟩ z hz
    rcases List.mem_append.mp hz with hL | hR
    · exact hx z hL
    · exact hy z hR

theorem VerityWritesDisjointFrom.not_mem_of_some
    {localMap : LocalMap} {writtenNames : List String} {solName verName : String}
    (hDisj : VerityWritesDisjointFrom localMap writtenNames)
    (hMap : localMap solName = some verName) :
    verName ∉ writtenNames := by
  intro hMem
  exact hDisj verName hMem solName hMap

theorem VerityWritesDisjointFrom.empty (writtenNames : List String) :
    VerityWritesDisjointFrom LocalMap.empty writtenNames := by
  intro v _
  exact LocalMap.disjointTarget_empty v

/-- Variable names bound by closed ECM byte transports in `Denote.execStmt`. -/
def byteTransportAssignedVars : Option Compiler.ECM.ByteTransport → List String
  | some (.staticUint256 r _ _)
  | some (.staticBool r _ _)
  | some (.staticBytesUint256 r _)
  | some (.staticBytesBool r _)
  | some (.create2 r)
  | some (.optionalBoolCall r _ _)
  | some (.callBytesUint256 r _)
  | some (.callBytesBool r _)
  | some (.extCodeSize r)
  | some (.extCodeHash r)
  | some (.extCodeCopy r)
  | some (.yulMemoryCall _ r)
  | some (.yulMemoryValueCall r)
  | some (.yulMemoryDelegateCall r) => [r]
  | _ => []

mutual
/-- Conservative list of all local variable names bound or assigned by a Verity `Stmt`. -/
def stmtAssignedVars : Stmt → List String
  | .letVar name _ => [name]
  | .assignVar name _ => [name]
  | .ite _ thenBranch elseBranch =>
      stmtListAssignedVars thenBranch ++ stmtListAssignedVars elseBranch
  | .forEach varName _ body =>
      varName :: stmtListAssignedVars body
  | .forEachSetBit varName _ body =>
      varName :: stmtListAssignedVars body
  | .forEachWhile varName _ _ body =>
      varName :: stmtListAssignedVars body
  | .externalCallBind resultVars _ _ =>
      resultVars
  | .tryExternalCallBind successVar resultVars _ _ =>
      successVar :: resultVars
  | .ecm mod _ =>
      mod.resultVars ++ byteTransportAssignedVars mod.byteTransport
  | .internalCallAssign names _ _ =>
      names
  | .unsafeBlock _ body =>
      stmtListAssignedVars body
  | .matchAdt _ _ branches =>
      stmtBranchesAssignedVars branches
  | _ => []
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

/-- Conservative list of all local variable names bound or assigned by a Verity `List Stmt`. -/
def stmtListAssignedVars : List Stmt → List String
  | [] => []
  | s :: rest => stmtAssignedVars s ++ stmtListAssignedVars rest
termination_by ss => sizeOf ss
decreasing_by all_goals simp_wf; all_goals omega

/-- Helper collecting bound and body-assigned variables across `Stmt.matchAdt` branches. -/
def stmtBranchesAssignedVars : List (String × List String × List Stmt) → List String
  | [] => []
  | (_, boundVars, body) :: rest =>
      boundVars ++ stmtListAssignedVars body ++ stmtBranchesAssignedVars rest
termination_by bs => sizeOf bs
decreasing_by all_goals simp_wf; all_goals omega
end

@[simp] theorem stmtListAssignedVars_nil :
    stmtListAssignedVars [] = [] := by
  rw [stmtListAssignedVars]

@[simp] theorem stmtListAssignedVars_cons (s : Stmt) (rest : List Stmt) :
    stmtListAssignedVars (s :: rest) = stmtAssignedVars s ++ stmtListAssignedVars rest := by
  rw [stmtListAssignedVars]

@[simp] theorem stmtListAssignedVars_append (s1 s2 : List Stmt) :
    stmtListAssignedVars (s1 ++ s2) = stmtListAssignedVars s1 ++ stmtListAssignedVars s2 := by
  induction s1 with
  | nil => simp
  | cons s rest ih => simp [ih, List.append_assoc]

@[simp] theorem stmtAssignedVars_letVar (name : String) (val : Expr) :
    stmtAssignedVars (.letVar name val) = [name] := by
  rw [stmtAssignedVars]

@[simp] theorem stmtAssignedVars_assignVar (name : String) (val : Expr) :
    stmtAssignedVars (.assignVar name val) = [name] := by
  rw [stmtAssignedVars]

@[simp] theorem stmtAssignedVars_ite (cond : Expr) (t e : List Stmt) :
    stmtAssignedVars (.ite cond t e) = stmtListAssignedVars t ++ stmtListAssignedVars e := by
  rw [stmtAssignedVars]

@[simp] theorem stmtAssignedVars_forEach (varName : String) (cnt : Expr) (body : List Stmt) :
    stmtAssignedVars (.forEach varName cnt body) = varName :: stmtListAssignedVars body := by
  rw [stmtAssignedVars]

/-! ### `Denote.bindValue` / `Denote.bindValues` Lookup Lemmas -/

theorem lookupValue_bindValue_same (bindings : Env) (name : String) (val : Nat) :
    Denote.lookupValue (Denote.bindValue bindings name val) name = val := by
  simp [Denote.lookupValue, Denote.bindValue]

theorem lookupValue_bindValue_other (bindings : Env) {written query : String} (val : Nat)
    (hNe : query ≠ written) :
    Denote.lookupValue (Denote.bindValue bindings written val) query =
      Denote.lookupValue bindings query := by
  have hBeq : (written == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = written) && decide (a.1 = query))) =
      (fun a => a.1 == query) := by
    funext a
    by_cases h : a.1 = query <;> simp [h, hNe]
  simp [Denote.lookupValue, Denote.bindValue, hBeq, List.find?_filter, hPred]

theorem lookupValue_bindValues_not_mem :
    ∀ (bindings : Env) (names : List String) (vals : List Nat) {query : String},
      query ∉ names →
      Denote.lookupValue (Denote.bindValues bindings names vals) query =
        Denote.lookupValue bindings query
  | bindings, [], _, _, _ => rfl
  | bindings, _ :: _, [], _, _ => rfl
  | bindings, n :: ns, v :: vs, query, hNotMem => by
      have hNe : query ≠ n := fun hEq => hNotMem (hEq ▸ List.Mem.head ns)
      have hTail : query ∉ ns := fun hMem => hNotMem (List.Mem.tail n hMem)
      unfold Denote.bindValues
      rw [lookupValue_bindValues_not_mem _ ns vs hTail,
          lookupValue_bindValue_other bindings v hNe]

/-! ### `Denote` ECM & Loop Frame Preservation Helpers -/

private theorem except_bind_eq_ok {ε α β : Type} {ma : Except ε α} {f : α → Except ε β} {b : β}
    (h : (ma >>= f) = .ok b) : ∃ a, ma = .ok a ∧ f a = .ok b := by
  cases ma with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem unless_eq_ok {c : Prop} [Decidable c] {ε α : Type}
    {jp : PUnit → Except ε α} {e : ε} {v : α}
    (h : (if c then (pure PUnit.unit >>= jp) else (MonadExcept.throw e >>= jp)) = Except.ok v) :
    jp PUnit.unit = Except.ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact h
  · simp only [hc, ↓reduceIte] at h
    cases h

private theorem ite_return_eq_ok {c : Prop} [Decidable c] {ε α : Type}
    {early v : α} {jp : PUnit → Except ε α}
    (h : (if c then pure early else (pure PUnit.unit >>= jp)) = Except.ok v) :
    early = v ∨ jp PUnit.unit = Except.ok v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    injection h with hEq
    exact Or.inl hEq
  · simp only [hc, ↓reduceIte] at h
    exact Or.inr h

private theorem byteStaticArgumentStores_preserves_bindings_and_errors
    (oracle : DenoteOracle) (fields : List Field) (pointer : Nat) :
    ∀ (state : DenoteState) (idx : Nat) (args : List Expr)
      (final : DenoteState) (reads : List (DenoteState × Expr)),
      Denote.byteStaticArgumentStores oracle fields pointer state idx args = some (final, reads) →
      final.bindings = state.bindings ∧ final.errors = state.errors
  | state, _, [], final, _, h => by
      simp only [Denote.byteStaticArgumentStores, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨rfl, rfl⟩
  | state, idx, arg :: rest, final, reads, h => by
      unfold Denote.byteStaticArgumentStores at h
      cases he : Denote.evalExpr oracle fields state arg with
      | none => rw [he] at h; cases h
      | some val =>
          let nextWorld := state.world.writePhysicalMemoryValue
            (Denote.wordNormalize (pointer + 4 + idx * 32)) (Verity.Core.Uint256.ofNat val)
          let next : DenoteState := { state with world := nextWorld }
          rw [he] at h
          dsimp only [bind, Option.bind] at h
          cases hs : Denote.byteStaticArgumentStores oracle fields pointer next (idx + 1) rest with
          | none => rw [hs] at h; cases h
          | some pair =>
              rcases pair with ⟨fin', reads'⟩
              rw [hs] at h
              dsimp only [pure] at h
              injection h with hPair
              rcases Prod.mk.inj hPair with ⟨rfl, _⟩
              exact byteStaticArgumentStores_preserves_bindings_and_errors
                oracle fields pointer next (idx + 1) rest fin' reads' hs

private theorem prepareByteWordCall_preserves
    {kind : ByteExternalCall.Kind} {oracle : DenoteOracle} {fields : List Field}
    {state : DenoteState} {resultVar : String} {selector numStaticArgs : Nat}
    {args : List Expr} {bumpBeforeCall : Bool} {prep : Denote.ByteStaticPreparation}
    (hPrep : Denote.prepareByteWordCall kind oracle fields state resultVar
      selector numStaticArgs args bumpBeforeCall = .ok prep)
    {verName : String} (hNe : verName ≠ resultVar) :
    Denote.lookupValue prep.frame.bindings verName = Denote.lookupValue state.bindings verName ∧
    prep.frame.errors = state.errors := by
  unfold Denote.prepareByteWordCall at hPrep
  replace hPrep := unless_eq_ok hPrep; try dsimp only at hPrep
  replace hPrep := unless_eq_ok hPrep; try dsimp only at hPrep
  cases hGas : state.byteCallGas with
  | none => rw [hGas] at hPrep; cases hPrep
  | some gas =>
      rw [hGas] at hPrep; try dsimp only at hPrep
      cases hHead : args.head? with
      | none => rw [hHead] at hPrep; cases hPrep
      | some targetExpr =>
          rw [hHead] at hPrep; try dsimp only at hPrep
          let ptr := (state.world.memory 64).val
          let initSt : DenoteState :=
            { state with bindings := Denote.bindValue state.bindings resultVar 0, byteCallGas := some gas }
          let selWorld := initSt.world.writePhysicalMemoryValue ptr (Verity.Core.Uint256.ofNat (selector * 2 ^ 224))
          let selSt : DenoteState := { initSt with world := selWorld }
          cases hStores : Denote.byteStaticArgumentStores oracle fields ptr selSt 0 (args.drop 1) with
          | none => rw [hStores] at hPrep; cases hPrep
          | some pair =>
              rcases pair with ⟨stored, reads⟩
              rw [hStores] at hPrep; try dsimp only at hPrep
              have ⟨hBindEq, hErrEq⟩ :=
                byteStaticArgumentStores_preserves_bindings_and_errors
                  oracle fields ptr selSt 0 (args.drop 1) stored reads hStores
              let bumped := stored.world.writePhysicalMemoryValue 64
                (Verity.Core.Uint256.ofNat (ptr + ((4 + numStaticArgs * 32 + 31) / 32) * 32))
              let prepared : DenoteState := if bumpBeforeCall then { stored with world := bumped } else stored
              have hPB : prepared.bindings = stored.bindings := by cases bumpBeforeCall <;> rfl
              have hPE : prepared.errors = stored.errors := by cases bumpBeforeCall <;> rfl
              cases hTgt : Denote.evalExpr oracle fields prepared targetExpr with
              | none => rw [hTgt] at hPrep; cases hPrep
              | some target =>
                  rw [hTgt] at hPrep; try dsimp only at hPrep
                  injection hPrep with hEq
                  subst hEq
                  exact ⟨by rw [hPB, hBindEq]; exact lookupValue_bindValue_other _ _ hNe,
                    by rw [hPE, hErrEq]⟩

private theorem prepareByteStaticBytesCall_preserves
    {oracle : DenoteOracle} {fields : List Field}
    {state : DenoteState} {resultVar : String} {selector : Nat}
    {args : List Expr} {prep : Denote.ByteStaticPreparation}
    (hPrep : Denote.prepareByteStaticBytesCall oracle fields state resultVar selector args = .ok prep)
    {verName : String} (hNe : verName ≠ resultVar) :
    Denote.lookupValue prep.frame.bindings verName = Denote.lookupValue state.bindings verName ∧
    prep.frame.errors = state.errors := by
  unfold Denote.prepareByteStaticBytesCall at hPrep
  replace hPrep := unless_eq_ok hPrep; try dsimp only at hPrep
  rcases args with _ | ⟨targetExpr, _ | ⟨offsetExpr, _ | ⟨sizeExpr, _ | _⟩⟩⟩ <;>
    try (cases hPrep; done)
  try dsimp only at hPrep
  cases hGas : state.byteCallGas with
  | none => rw [hGas] at hPrep; cases hPrep
  | some gas =>
      rw [hGas] at hPrep; try dsimp only at hPrep
      let initSt : DenoteState :=
        { state with bindings := Denote.bindValue state.bindings resultVar 0, byteCallGas := some gas }
      cases hOff : Denote.evalExpr oracle fields initSt offsetExpr with
      | none => rw [hOff] at hPrep; cases hPrep
      | some payloadOffset =>
          rw [hOff] at hPrep; try dsimp only at hPrep
          cases hSz : Denote.evalExpr oracle fields initSt sizeExpr with
          | none => rw [hSz] at hPrep; cases hPrep
          | some payloadSize =>
              rw [hSz] at hPrep; try dsimp only at hPrep
              let ptr := (state.world.memory 64).val
              let selWorld := initSt.world.writePhysicalMemoryValue
                ptr (Verity.Core.Uint256.ofNat (selector * 2 ^ 224))
              let copiedWorld := selWorld.copyPhysicalMemory
                (fun idx => initSt.world.physicalByte (payloadOffset + idx)) (ptr + 4) 0 payloadSize
              let bumped := copiedWorld.writePhysicalMemoryValue 64
                (Verity.Core.Uint256.ofNat (ptr + ((4 + payloadSize + 31) / 32) * 32))
              let prepared : DenoteState := { initSt with world := bumped }
              cases hTgt : Denote.evalExpr oracle fields prepared targetExpr with
              | none => rw [hTgt] at hPrep; cases hPrep
              | some target =>
                  rw [hTgt] at hPrep; try dsimp only at hPrep
                  injection hPrep with hEq
                  subst hEq
                  exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩

private theorem prepareByteBytesCall_preserves
    {oracle : DenoteOracle} {fields : List Field}
    {state : DenoteState} {resultVar : String} {selector : Nat}
    {args : List Expr} {prep : Denote.ByteStaticPreparation}
    (hPrep : Denote.prepareByteBytesCall oracle fields state resultVar selector args = .ok prep)
    {verName : String} (hNe : verName ≠ resultVar) :
    Denote.lookupValue prep.frame.bindings verName = Denote.lookupValue state.bindings verName ∧
    prep.frame.errors = state.errors := by
  unfold Denote.prepareByteBytesCall at hPrep
  replace hPrep := unless_eq_ok hPrep; try dsimp only at hPrep
  rcases args with _ | ⟨targetExpr, _ | ⟨offsetExpr, _ | ⟨sizeExpr, _ | _⟩⟩⟩ <;>
    try (cases hPrep; done)
  try dsimp only at hPrep
  cases hGas : state.byteCallGas with
  | none => rw [hGas] at hPrep; cases hPrep
  | some gas =>
      rw [hGas] at hPrep; try dsimp only at hPrep
      let initSt : DenoteState :=
        { state with bindings := Denote.bindValue state.bindings resultVar 0, byteCallGas := some gas }
      cases hOff : Denote.evalExpr oracle fields initSt offsetExpr with
      | none => rw [hOff] at hPrep; cases hPrep
      | some payloadOffset =>
          rw [hOff] at hPrep; try dsimp only at hPrep
          cases hSz : Denote.evalExpr oracle fields initSt sizeExpr with
          | none => rw [hSz] at hPrep; cases hPrep
          | some payloadSize =>
              rw [hSz] at hPrep; try dsimp only at hPrep
              let ptr := (state.world.memory 64).val
              let selWorld := initSt.world.writePhysicalMemoryValue
                ptr (Verity.Core.Uint256.ofNat (selector * 2 ^ 224))
              let copiedWorld := selWorld.copyPhysicalMemory
                (fun idx => initSt.world.physicalByte (payloadOffset + idx)) (ptr + 4) 0 payloadSize
              let bumped := copiedWorld.writePhysicalMemoryValue 64
                (Verity.Core.Uint256.ofNat (ptr + ((4 + payloadSize + 31) / 32) * 32))
              let prepared : DenoteState := { initSt with world := bumped }
              cases hTgt : Denote.evalExpr oracle fields prepared targetExpr with
              | none => rw [hTgt] at hPrep; cases hPrep
              | some target =>
                  rw [hTgt] at hPrep; try dsimp only at hPrep
                  injection hPrep with hEq
                  subst hEq
                  exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩

/-- Unified post-state predicate on `Denote.StmtOutcome` tracking an unwritten
    binding `verName` and preservation of `errors`. -/
def StmtOutcomePreservesVarAndErrors (dState : DenoteState) (verName : String) :
    Denote.StmtOutcome → Prop
  | .continue dState' =>
      Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName ∧
      dState'.errors = dState.errors
  | .stop dState' =>
      Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName ∧
      dState'.errors = dState.errors
  | .return _ dState' =>
      Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName ∧
      dState'.errors = dState.errors
  | .revert | .revertWithData _ => True

private theorem stmtOutcomePreserves_trans
    {d₀ d₁ : DenoteState} {verName : String} {out : Denote.StmtOutcome}
    (h₀₁ : Denote.lookupValue d₁.bindings verName = Denote.lookupValue d₀.bindings verName ∧
           d₁.errors = d₀.errors)
    (h₁₂ : StmtOutcomePreservesVarAndErrors d₁ verName out) :
    StmtOutcomePreservesVarAndErrors d₀ verName out := by
  cases out with
  | «continue» d₂ => exact ⟨h₁₂.1.trans h₀₁.1, h₁₂.2.trans h₀₁.2⟩
  | stop d₂ => exact ⟨h₁₂.1.trans h₀₁.1, h₁₂.2.trans h₀₁.2⟩
  | «return» _ d₂ => exact ⟨h₁₂.1.trans h₀₁.1, h₁₂.2.trans h₀₁.2⟩
  | revert | revertWithData _ => trivial

private theorem execForEachLoop_preserves
    {varName verName : String} {runBody : DenoteState → Denote.StmtOutcome}
    (hNe : verName ≠ varName)
    (hBody : ∀ st, StmtOutcomePreservesVarAndErrors st verName (runBody st)) :
    ∀ (st : DenoteState) (idx rem : Nat),
      StmtOutcomePreservesVarAndErrors st verName
        (Denote.execForEachLoop varName runBody st idx rem)
  | st, _, 0 => ⟨rfl, rfl⟩
  | st, idx, rem + 1 => by
      unfold Denote.execForEachLoop
      dsimp only
      have hStep0 :
          Denote.lookupValue (Denote.bindValue st.bindings varName (Denote.wordNormalize idx)) verName =
            Denote.lookupValue st.bindings verName ∧
          ({ st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) }).errors =
            st.errors :=
        ⟨lookupValue_bindValue_other st.bindings _ hNe, rfl⟩
      have hB := hBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) }
      cases hRun : runBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) } with
      | «continue» next =>
          rw [hRun] at hB
          exact stmtOutcomePreserves_trans hStep0
            (stmtOutcomePreserves_trans hB (execForEachLoop_preserves hNe hBody next (idx + 1) rem))
      | stop next =>
          rw [hRun] at hB
          exact stmtOutcomePreserves_trans hStep0 hB
      | «return» val next =>
          rw [hRun] at hB
          exact stmtOutcomePreserves_trans hStep0 hB
      | revert | revertWithData _ => exact True.intro

private theorem execForEachSetBitLoop_preserves
    {varName verName : String} {runBody : DenoteState → Denote.StmtOutcome}
    (hNe : verName ≠ varName)
    (hBody : ∀ st, StmtOutcomePreservesVarAndErrors st verName (runBody st)) :
    ∀ (fuel : Nat) (st : DenoteState) (bitmap : Nat),
      StmtOutcomePreservesVarAndErrors st verName
        (Denote.execForEachSetBitLoop varName runBody fuel st bitmap)
  | 0, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, st, bitmap => by
      unfold Denote.execForEachSetBitLoop
      by_cases hb : bitmap = 0
      · simp [hb, StmtOutcomePreservesVarAndErrors]
      · simp only [hb, ↓reduceIte]
        have hStep0 :
            Denote.lookupValue
                (Denote.bindValue st.bindings varName (Denote.wordNormalize (Denote.msbIndex bitmap))) verName =
              Denote.lookupValue st.bindings verName ∧
            ({ st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize (Denote.msbIndex bitmap)) }).errors =
              st.errors :=
          ⟨lookupValue_bindValue_other st.bindings _ hNe, rfl⟩
        have hB := hBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize (Denote.msbIndex bitmap)) }
        cases hRun : runBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize (Denote.msbIndex bitmap)) } with
        | «continue» next =>
            rw [hRun] at hB
            exact stmtOutcomePreserves_trans hStep0
              (stmtOutcomePreserves_trans hB
                (execForEachSetBitLoop_preserves hNe hBody fuel next (Denote.clearMsb bitmap)))
        | stop next =>
            rw [hRun] at hB
            exact stmtOutcomePreserves_trans hStep0 hB
        | «return» val next =>
            rw [hRun] at hB
            exact stmtOutcomePreserves_trans hStep0 hB
        | revert | revertWithData _ => exact True.intro

private theorem execForEachWhileLoop_preserves
    {varName verName : String}
    {evalGuard : DenoteState → Option Nat}
    {runBody : DenoteState → Denote.StmtOutcome}
    (hNe : verName ≠ varName)
    (hBody : ∀ st, StmtOutcomePreservesVarAndErrors st verName (runBody st)) :
    ∀ (st : DenoteState) (idx rem : Nat),
      StmtOutcomePreservesVarAndErrors st verName
        (Denote.execForEachWhileLoop varName evalGuard runBody st idx rem)
  | st, _, 0 => by
      unfold Denote.execForEachWhileLoop
      cases evalGuard st <;> simp [StmtOutcomePreservesVarAndErrors]
  | st, idx, rem + 1 => by
      unfold Denote.execForEachWhileLoop
      cases evalGuard st with
      | none => exact True.intro
      | some gv =>
          by_cases hg : gv = 0
          · simp [hg, StmtOutcomePreservesVarAndErrors]
          · simp only [hg, ↓reduceIte]
            have hStep0 :
                Denote.lookupValue (Denote.bindValue st.bindings varName (Denote.wordNormalize idx)) verName =
                  Denote.lookupValue st.bindings verName ∧
                ({ st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) }).errors =
                  st.errors :=
              ⟨lookupValue_bindValue_other st.bindings _ hNe, rfl⟩
            have hB := hBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) }
            cases hRun : runBody { st with bindings := Denote.bindValue st.bindings varName (Denote.wordNormalize idx) } with
            | «continue» next =>
                rw [hRun] at hB
                exact stmtOutcomePreserves_trans hStep0
                  (stmtOutcomePreserves_trans hB
                    (execForEachWhileLoop_preserves hNe hBody next (idx + 1) rem))
            | stop next =>
                rw [hRun] at hB
                exact stmtOutcomePreserves_trans hStep0 hB
            | «return» val next =>
                rw [hRun] at hB
                exact stmtOutcomePreserves_trans hStep0 hB
            | revert | revertWithData _ => exact True.intro

private def yulMemoryCallWithKindSpec (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (kind : ByteExternalCall.Kind)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  let some adversary := state.byteCallAdversary | throw "Yul memory call adversary missing"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let some [target, inOffset, inSize, outOffset, outSize] :=
      Denote.evalExprList oracle fields state args
    | throw "Yul memory call argument evaluation unsupported"
  if (inSize != 0 && Denote.yulMemoryCallRangeLimit < inOffset + inSize) ||
      (outSize != 0 && Denote.yulMemoryCallRangeLimit < outOffset + outSize) then
    return (.revertWithData [], [])
  let request : ByteExternalCall.Request :=
    { kind,
      caller := if kind == .delegatecall then state.world.sender.val else state.world.thisAddress.val,
      target := target % 2^160,
      value := if kind == .delegatecall then state.world.msgValue.val else 0,
      gas,
      calldata := (List.range inSize).map fun index =>
        UInt8.ofNat (state.world.physicalByte (inOffset + index)).val }
  let observed ← ByteExternalCall.executeChecked adversary request state.world
  let copied := Nat.min outSize observed.returndata.length
  let world := observed.world.copyPhysicalMemory (Denote.rawPhysicalByte observed.returndata)
    outOffset 0 copied
  return (.continue { state with
    world := { world with rawReturndata := Option.some observed.returndata }
    bindings := Denote.bindValue state.bindings resultVar (if observed.success then 1 else 0)
    byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

private def executeByteYulMemoryCallSpec (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (isStatic : Bool)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryCall.module isStatic resultVar do
    throw "closed Yul memory call metadata differs"
  yulMemoryCallWithKindSpec oracle fields state
    (if isStatic then .staticcall else .call) resultVar args

private def executeByteYulMemoryDelegateCallSpec (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryDelegateCall.module resultVar do
    throw "closed Yul memory delegatecall metadata differs"
  yulMemoryCallWithKindSpec oracle fields state .delegatecall resultVar args

private theorem yulMemoryCallWithKindSpec_preserves
    {oracle : DenoteOracle} {fields : List Field} {state : DenoteState}
    {kind : ByteExternalCall.Kind} {r : String} {args : List Expr}
    {out : Denote.StmtOutcome} {touched : List Verity.StorageKey} {verName : String}
    (hNe : verName ≠ r)
    (hRun : yulMemoryCallWithKindSpec oracle fields state kind r args = .ok (out, touched)) :
    StmtOutcomePreservesVarAndErrors state verName out := by
  unfold yulMemoryCallWithKindSpec at hRun
  cases hAdv : state.byteCallAdversary with
  | none => rw [hAdv] at hRun; cases hRun
  | some adv =>
      rw [hAdv] at hRun; try dsimp only at hRun
      cases hGas : state.byteCallGas with
      | none => rw [hGas] at hRun; cases hRun
      | some gas =>
          rw [hGas] at hRun; try dsimp only at hRun
          cases hArgs : Denote.evalExprList oracle fields state args with
          | none => rw [hArgs] at hRun; cases hRun
          | some vals =>
              rw [hArgs] at hRun
              rcases vals with _ | ⟨t, _ | ⟨io, _ | ⟨is, _ | ⟨oo, _ | ⟨os, _ | _⟩⟩⟩⟩⟩ <;>
                try (cases hRun; done)
              try dsimp only at hRun
              rcases ite_return_eq_ok hRun with hEarly | hRun
              · rcases Prod.mk.inj hEarly with ⟨rfl, _⟩
                exact True.intro
              · try dsimp only at hRun
                rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                injection hRun with hEq
                rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩

private theorem execEcm_preserves
    (oracle : DenoteOracle) (fields : List Field) (state : DenoteState)
    (mod : Compiler.ECM.ExternalCallModule) (args : List Expr)
    {verName : String}
    (hNotMem : verName ∉ mod.resultVars ++ byteTransportAssignedVars mod.byteTransport) :
    StmtOutcomePreservesVarAndErrors state verName (Denote.execStmt oracle fields state (.ecm mod args)) := by
  have hNotRes : verName ∉ mod.resultVars := fun h => hNotMem (List.mem_append_left _ h)
  have hNotBt : verName ∉ byteTransportAssignedVars mod.byteTransport :=
    fun h => hNotMem (List.mem_append_right _ h)
  rw [Denote.execStmt]
  cases hBt : mod.byteTransport with
  | none =>
      try dsimp only
      cases Denote.evalExprList oracle fields state args with
      | none => exact True.intro
      | some _ =>
          by_cases hSucc : state.externalCallSucceeded state.externalCallIndex = true
          · simp only [hSucc, ↓reduceIte]
            by_cases hLen : ((state.externalCallReturnValues state.externalCallIndex).length != mod.resultVars.length) = true
            · simp only [hLen, ↓reduceIte]; exact True.intro
            · simp only [hLen, Bool.false_eq_true, ↓reduceIte]
              exact ⟨lookupValue_bindValues_not_mem _ _ _ hNotRes, rfl⟩
          · simp only [hSucc, Bool.false_eq_true, ↓reduceIte]; exact True.intro
  | some transport =>
      rw [hBt] at hNotBt
      cases transport with
      | staticUint256 r sel nArgs =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteStaticCall oracle fields state mod r sel nArgs args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteStaticCall at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteWordCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  rcases ite_return_eq_ok hRun with hEarly | hRun
                  · rcases Prod.mk.inj hEarly with ⟨rfl, _⟩; exact True.intro
                  · try dsimp only at hRun
                    rcases ite_return_eq_ok hRun with hEarly | hRun
                    · rcases Prod.mk.inj hEarly with ⟨rfl, _⟩; exact True.intro
                    · try dsimp only at hRun
                      injection hRun with hEq
                      rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                      exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | staticBool r sel nArgs =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteStaticBoolCall oracle fields state mod r sel nArgs args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteStaticBoolCall at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteWordCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyStaticBoolCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | staticBytesUint256 r sel =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteStaticBytesUint256Call oracle fields state mod r sel args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteStaticBytesUint256Call at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteStaticBytesCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyStaticWordCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | staticBytesBool r sel =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteStaticBytesBoolCall oracle fields state mod r sel args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteStaticBytesBoolCall at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteStaticBytesCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyStaticBoolCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | create2 r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteCreate2 oracle fields state mod r args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteCreate2 at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hGas : state.byteCallGas with
              | none => rw [hGas] at hRun; cases hRun
              | some gas =>
                  rw [hGas] at hRun; try dsimp only at hRun
                  cases hArgs : Denote.evalExprList oracle fields state args with
                  | none => rw [hArgs] at hRun; cases hRun
                  | some vals =>
                      rw [hArgs] at hRun
                      rcases vals with _ | ⟨v, _ | ⟨off, _ | ⟨sz, _ | ⟨salt, _ | _⟩⟩⟩⟩ <;>
                        try (cases hRun; done)
                      try dsimp only at hRun
                      rcases except_bind_eq_ok hRun with ⟨res, _, hRun⟩
                      cases hCtrl : res.control with
                      | outOfGas =>
                          rw [hCtrl] at hRun; try dsimp only at hRun
                          injection hRun with hEq; subst hEq; exact True.intro
                      | creation ctrl =>
                          rw [hCtrl] at hRun
                          cases ctrl <;> try dsimp only at hRun <;>
                            injection hRun with hEq <;> subst hEq <;>
                            first | exact True.intro | exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
      | log eventName topicCount =>
          try dsimp only
          cases hRun : Denote.executeByteLog oracle fields state mod eventName topicCount args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteLog at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun; try dsimp only at hRun
                  rcases hDrop : vals.drop topicCount with _ | ⟨off, _ | ⟨sz, _ | _⟩⟩ <;>
                    rw [hDrop] at hRun <;> try (cases hRun; done)
                  try dsimp only at hRun
                  replace hRun := unless_eq_ok hRun; try dsimp only at hRun
                  injection hRun with hEq; subst hEq
                  exact ⟨rfl, rfl⟩
      | optionalBoolCall r sel nArgs =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteOptionalBoolCall oracle fields state mod r sel nArgs args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteOptionalBoolCall at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteWordCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyOptionalBoolCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | callBytesUint256 r sel =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteCallBytesUint256 oracle fields state mod r sel args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteCallBytesUint256 at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteBytesCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyStaticWordCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | callBytesBool r sel =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteCallBytesBool oracle fields state mod r sel args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteCallBytesBool at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  rcases except_bind_eq_ok hRun with ⟨prep, hPrep, hRun⟩
                  have ⟨hPB, hPE⟩ := prepareByteBytesCall_preserves hPrep hNe
                  rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                  cases hCls : Denote.classifyStaticBoolCall obs.success obs.returndata <;>
                    rw [hCls] at hRun <;> try dsimp only at hRun
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact True.intro
                  · injection hRun with hEq; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                    exact ⟨(lookupValue_bindValue_other _ _ hNe).trans hPB, hPE⟩
      | extCodeSize r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteExtCodeSize oracle fields state mod r args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteExtCodeSize at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun
                  rcases vals with _ | ⟨_, _ | _⟩ <;> try (cases hRun; done)
                  try dsimp only at hRun
                  injection hRun with hEq; subst hEq
                  exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
      | extCodeHash r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteExtCodeHash oracle fields state mod r args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteExtCodeHash at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun
                  rcases vals with _ | ⟨_, _ | _⟩ <;> try (cases hRun; done)
                  try dsimp only at hRun
                  injection hRun with hEq; subst hEq
                  exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
      | extCodeCopy r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteExtCodeCopy oracle fields state mod r args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteExtCodeCopy at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun
                  rcases vals with _ | ⟨acc, _ | _⟩ <;> try (cases hRun; done)
                  try dsimp only at hRun
                  rcases ite_return_eq_ok hRun with rfl | hRun
                  · exact True.intro
                  · try dsimp only at hRun
                    rcases ite_return_eq_ok hRun with rfl | hRun
                    · exact True.intro
                    · try dsimp only at hRun
                      injection hRun with hEq; subst hEq
                      exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
      | returnMemory =>
          try dsimp only
          cases hRun : Denote.executeByteReturnMemory oracle fields state mod args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteReturnMemory at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun
                  rcases vals with _ | ⟨off, _ | ⟨sz, _ | _⟩⟩ <;> try (cases hRun; done)
                  try dsimp only at hRun
                  replace hRun := unless_eq_ok hRun; try dsimp only at hRun
                  injection hRun with hEq; subst hEq
                  exact ⟨rfl, rfl⟩
      | revertMemory =>
          try dsimp only
          cases hRun : Denote.executeByteRevertMemory oracle fields state mod args with
          | error _ => exact True.intro
          | ok out =>
              try dsimp only
              unfold Denote.executeByteRevertMemory at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hArgs : Denote.evalExprList oracle fields state args with
              | none => rw [hArgs] at hRun; cases hRun
              | some vals =>
                  rw [hArgs] at hRun
                  rcases vals with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try (cases hRun; done)
                  try dsimp only at hRun
                  injection hRun with hEq; subst hEq
                  exact True.intro
      | yulMemoryCall isStatic r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteYulMemoryCall oracle fields state mod isStatic r args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, touched⟩; try dsimp only
              have hDef : Denote.executeByteYulMemoryCall oracle fields state mod isStatic r args =
                  executeByteYulMemoryCallSpec oracle fields state mod isStatic r args := rfl
              rw [hDef] at hRun
              unfold executeByteYulMemoryCallSpec at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              exact yulMemoryCallWithKindSpec_preserves hNe hRun
      | yulMemoryValueCall r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteYulMemoryValueCall oracle fields state mod r args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, _⟩; try dsimp only
              unfold Denote.executeByteYulMemoryValueCall at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              cases hAdv : state.byteCallAdversary with
              | none => rw [hAdv] at hRun; cases hRun
              | some adv =>
                  rw [hAdv] at hRun; try dsimp only at hRun
                  cases hGas : state.byteCallGas with
                  | none => rw [hGas] at hRun; cases hRun
                  | some gas =>
                      rw [hGas] at hRun; try dsimp only at hRun
                      cases hArgs : Denote.evalExprList oracle fields state args with
                      | none => rw [hArgs] at hRun; cases hRun
                      | some vals =>
                          rw [hArgs] at hRun
                          rcases vals with _ | ⟨t, _ | ⟨val, _ | ⟨io, _ | ⟨is, _ | ⟨oo, _ | ⟨os, _ | _⟩⟩⟩⟩⟩⟩ <;>
                            try (cases hRun; done)
                          try dsimp only at hRun
                          rcases ite_return_eq_ok hRun with hEarly | hRun
                          · rcases Prod.mk.inj hEarly with ⟨rfl, _⟩; exact True.intro
                          · try dsimp only at hRun
                            rcases ite_return_eq_ok hRun with hEarly | hRun
                            · rcases Prod.mk.inj hEarly with ⟨rfl, _⟩
                              exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
                            · try dsimp only at hRun
                              rcases except_bind_eq_ok hRun with ⟨obs, _, hRun⟩
                              injection hRun with hEq
                              rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                              exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
      | yulMemoryDelegateCall r =>
          try dsimp only
          have hNe : verName ≠ r := fun hEq => hNotBt (by simp [byteTransportAssignedVars, hEq])
          cases hRun : Denote.executeByteYulMemoryDelegateCall oracle fields state mod r args with
          | error _ => exact True.intro
          | ok pair =>
              rcases pair with ⟨out, touched⟩; try dsimp only
              have hDef : Denote.executeByteYulMemoryDelegateCall oracle fields state mod r args =
                  executeByteYulMemoryDelegateCallSpec oracle fields state mod r args := rfl
              rw [hDef] at hRun
              unfold executeByteYulMemoryDelegateCallSpec at hRun
              replace hRun := unless_eq_ok hRun; try dsimp only at hRun
              exact yulMemoryCallWithKindSpec_preserves hNe hRun

mutual
/-- Core frame theorem on `Denote.execStmt`: any binding `verName ∉ stmtAssignedVars s`
    and `dState.errors` are preserved across `.continue`, `.stop`, and `.return`. -/
theorem execStmt_outcome_preserves_unwritten_binding
    (oracle : DenoteOracle) (fields : List Field)
    (dState : DenoteState) :
    ∀ (s : Stmt) {verName : String},
      verName ∉ stmtAssignedVars s →
      StmtOutcomePreservesVarAndErrors dState verName (Denote.execStmt oracle fields dState s)
  | .letVar name value, verName, hNotMem => by
      rw [stmtAssignedVars_letVar] at hNotMem
      have hNe : verName ≠ name := fun hEq => hNotMem (by simp [hEq])
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState value with
      | none => exact True.intro
      | some resolved => exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
  | .assignVar name value, verName, hNotMem => by
      rw [stmtAssignedVars_assignVar] at hNotMem
      have hNe : verName ≠ name := fun hEq => hNotMem (by simp [hEq])
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState value with
      | none => exact True.intro
      | some resolved => exact ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
  | .ite cond thenBr elseBr, verName, hNotMem => by
      rw [stmtAssignedVars_ite] at hNotMem
      have hNotThen : verName ∉ stmtListAssignedVars thenBr :=
        fun h => hNotMem (List.mem_append_left _ h)
      have hNotElse : verName ∉ stmtListAssignedVars elseBr :=
        fun h => hNotMem (List.mem_append_right _ h)
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState cond with
      | none => exact True.intro
      | some v =>
          by_cases hv : (v != 0) = true
          · simp only [hv, ↓reduceIte]
            exact execStmtList_outcome_preserves_unwritten_binding oracle fields dState thenBr hNotThen
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            exact execStmtList_outcome_preserves_unwritten_binding oracle fields dState elseBr hNotElse
  | .forEach varName count body, verName, hNotMem => by
      rw [stmtAssignedVars_forEach] at hNotMem
      have hNe : verName ≠ varName := fun hEq => hNotMem (hEq ▸ List.Mem.head _)
      have hNotBody : verName ∉ stmtListAssignedVars body :=
        fun h => hNotMem (List.Mem.tail varName h)
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState count with
      | none => exact True.intro
      | some bound =>
          have hInit :
              Denote.lookupValue (Denote.bindValue dState.bindings varName (Denote.wordNormalize 0)) verName =
                Denote.lookupValue dState.bindings verName ∧
              ({ dState with bindings := Denote.bindValue dState.bindings varName (Denote.wordNormalize 0) }).errors =
                dState.errors :=
            ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
          exact stmtOutcomePreserves_trans hInit
            (execForEachLoop_preserves hNe
              (fun st => execStmtList_outcome_preserves_unwritten_binding oracle fields st body hNotBody)
              { dState with bindings := Denote.bindValue dState.bindings varName (Denote.wordNormalize 0) } 0 bound)
  | .forEachSetBit varName bitmap body, verName, hNotMem => by
      rw [stmtAssignedVars] at hNotMem
      have hNe : verName ≠ varName := fun hEq => hNotMem (hEq ▸ List.Mem.head _)
      have hNotBody : verName ∉ stmtListAssignedVars body :=
        fun h => hNotMem (List.Mem.tail varName h)
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState bitmap with
      | none => exact True.intro
      | some bits =>
          exact execForEachSetBitLoop_preserves hNe
            (fun st => execStmtList_outcome_preserves_unwritten_binding oracle fields st body hNotBody)
            256 dState bits
  | .forEachWhile varName count guard body, verName, hNotMem => by
      rw [stmtAssignedVars] at hNotMem
      have hNe : verName ≠ varName := fun hEq => hNotMem (hEq ▸ List.Mem.head _)
      have hNotBody : verName ∉ stmtListAssignedVars body :=
        fun h => hNotMem (List.Mem.tail varName h)
      rw [Denote.execStmt]
      cases Denote.evalExpr oracle fields dState count with
      | none => exact True.intro
      | some bound =>
          have hInit :
              Denote.lookupValue (Denote.bindValue dState.bindings varName (Denote.wordNormalize 0)) verName =
                Denote.lookupValue dState.bindings verName ∧
              ({ dState with bindings := Denote.bindValue dState.bindings varName (Denote.wordNormalize 0) }).errors =
                dState.errors :=
            ⟨lookupValue_bindValue_other _ _ hNe, rfl⟩
          exact stmtOutcomePreserves_trans hInit
            (execForEachWhileLoop_preserves hNe
              (fun st => execStmtList_outcome_preserves_unwritten_binding oracle fields st body hNotBody)
              { dState with bindings := Denote.bindValue dState.bindings varName (Denote.wordNormalize 0) } 0 bound)
  | .externalCallBind resultVars _ args, verName, hNotMem => by
      rw [stmtAssignedVars] at hNotMem
      rw [Denote.execStmt]
      cases Denote.evalExprList oracle fields dState args with
      | none => exact True.intro
      | some _ =>
          by_cases hSucc : dState.externalCallSucceeded dState.externalCallIndex = true
          · simp only [hSucc, ↓reduceIte]
            by_cases hLen : ((dState.externalCallReturnValues dState.externalCallIndex).length != resultVars.length) = true
            · simp only [hLen, ↓reduceIte]; exact True.intro
            · simp only [hLen, Bool.false_eq_true, ↓reduceIte]
              exact ⟨lookupValue_bindValues_not_mem _ _ _ hNotMem, rfl⟩
          · simp only [hSucc, Bool.false_eq_true, ↓reduceIte]; exact True.intro
  | .tryExternalCallBind successVar resultVars _ args, verName, hNotMem => by
      rw [stmtAssignedVars] at hNotMem
      have hNe : verName ≠ successVar := fun hEq => hNotMem (hEq ▸ List.Mem.head _)
      have hNotRes : verName ∉ resultVars := fun h => hNotMem (List.Mem.tail successVar h)
      rw [Denote.execStmt]
      cases Denote.evalExprList oracle fields dState args with
      | none => exact True.intro
      | some _ =>
          by_cases hSucc : dState.externalCallSucceeded dState.externalCallIndex = true
          · simp only [hSucc, ↓reduceIte]
            by_cases hLen : ((dState.externalCallReturnValues dState.externalCallIndex).length != resultVars.length) = true
            · simp only [hLen, ↓reduceIte]; exact True.intro
            · simp only [hLen, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, rfl⟩
              rw [lookupValue_bindValues_not_mem _ _ _ hNotRes,
                  lookupValue_bindValue_other _ _ hNe]
          · simp only [hSucc, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, rfl⟩
            rw [lookupValue_bindValues_not_mem _ _ _ hNotRes,
                lookupValue_bindValue_other _ _ hNe]
  | .ecm mod args, _, hNotMem => by
      rw [stmtAssignedVars] at hNotMem
      exact execEcm_preserves oracle fields dState mod args hNotMem
  | .returnArray _, _, _ | .returnStorageWords _, _, _ | .returnCodeData _, _, _
  | .internalCall _ _, _, _ | .internalCallAssign _ _ _, _, _ | .rawLog _ _ _, _, _
  | .unsafeBlock _ _, _, _ | .unsafeYul _, _, _ | .matchAdt _ _ _, _, _ => by
      simp [Denote.execStmt, StmtOutcomePreservesVarAndErrors]
  | .setStorage _ _, _, _ | .setStorageWord _ _ _, _, _ | .setMapping _ _ _, _, _
  | .setMappingWord _ _ _ _, _, _ | .setMappingPackedWord _ _ _ _ _, _, _
  | .setStructMember _ _ _ _, _, _ | .setMapping2 _ _ _ _, _, _
  | .setMapping2Word _ _ _ _ _, _, _ | .setStructMember2 _ _ _ _ _, _, _
  | .setMappingUint _ _ _, _, _ | .setMappingChain _ _ _, _, _
  | .storageArrayPush _ _, _, _ | .storageArrayPop _, _, _
  | .setStorageArrayElement _ _ _, _, _ | .setStorageAddr _ _, _, _ | .setImmutable _ _, _, _
  | .mstore _ _, _, _ | .tstore _ _, _, _ | .calldatacopy _ _ _, _, _
  | .returndataCopy _ _ _, _, _ | .require _ _, _, _ | .requireError _ _ _, _, _
  | .revertError _ _, _, _ | .panicCode _, _, _ | .panic _, _, _
  | .return _, _, _ | .stop, _, _ | .emit _ _, _, _ | .revertEmpty, _, _
  | .revertReturndata, _, _ | .revertMemory _ _, _, _
  | .returnValues _, _, _ | .returnBytes _, _, _ => by
      rw [Denote.execStmt]
      try split <;> try split <;> try split <;> try split
      all_goals first | exact True.intro | exact ⟨rfl, rfl⟩
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

/-- Core frame theorem on `Denote.execStmtList`: any binding `verName ∉ stmtListAssignedVars vStmts`
    and `dState.errors` are preserved across `.continue`, `.stop`, and `.return`. -/
theorem execStmtList_outcome_preserves_unwritten_binding
    (oracle : DenoteOracle) (fields : List Field) :
    ∀ (dState : DenoteState) (vStmts : List Stmt) {verName : String},
      verName ∉ stmtListAssignedVars vStmts →
      StmtOutcomePreservesVarAndErrors dState verName (Denote.execStmtList oracle fields dState vStmts)
  | dState, [], _, _ => by
      rw [Denote.execStmtList]
      exact ⟨rfl, rfl⟩
  | dState, s :: rest, verName, hNotMem => by
      rw [stmtListAssignedVars_cons] at hNotMem
      have hNotS : verName ∉ stmtAssignedVars s :=
        fun h => hNotMem (List.mem_append_left _ h)
      have hNotRest : verName ∉ stmtListAssignedVars rest :=
        fun h => hNotMem (List.mem_append_right _ h)
      rw [Denote.execStmtList]
      have hStep := execStmt_outcome_preserves_unwritten_binding oracle fields dState s hNotS
      cases hOut : Denote.execStmt oracle fields dState s with
      | «continue» next =>
          rw [hOut] at hStep
          exact stmtOutcomePreserves_trans hStep
            (execStmtList_outcome_preserves_unwritten_binding oracle fields next rest hNotRest)
      | stop next =>
          rw [hOut] at hStep; exact hStep
      | «return» val next =>
          rw [hOut] at hStep; exact hStep
      | revert | revertWithData _ => exact True.intro
termination_by _ vStmts => sizeOf vStmts
decreasing_by all_goals simp_wf; all_goals omega
end

/-- Frame theorem (`continue`): if `verName ∉ stmtListAssignedVars vStmts` and
    `execStmtList` produces `.continue dState'`, `Denote.lookupValue` at `verName` is unchanged. -/
theorem execStmtList_preserves_unwritten_binding
    {oracle : DenoteOracle} {fields : List Field}
    {dState dState' : DenoteState} {vStmts : List Stmt} {verName : String}
    (hNotMem : verName ∉ stmtListAssignedVars vStmts)
    (hExec : Denote.execStmtList oracle fields dState vStmts = .continue dState') :
    Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName := by
  have h := execStmtList_outcome_preserves_unwritten_binding oracle fields dState vStmts hNotMem
  rw [hExec] at h
  exact h.1

/-- Frame theorem (`stop`): if `verName ∉ stmtListAssignedVars vStmts` and
    `execStmtList` produces `.stop dState'`, `Denote.lookupValue` at `verName` is unchanged. -/
theorem execStmtList_stop_preserves_unwritten_binding
    {oracle : DenoteOracle} {fields : List Field}
    {dState dState' : DenoteState} {vStmts : List Stmt} {verName : String}
    (hNotMem : verName ∉ stmtListAssignedVars vStmts)
    (hExec : Denote.execStmtList oracle fields dState vStmts = .stop dState') :
    Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName := by
  have h := execStmtList_outcome_preserves_unwritten_binding oracle fields dState vStmts hNotMem
  rw [hExec] at h
  exact h.1

/-- Frame theorem (`return`): if `verName ∉ stmtListAssignedVars vStmts` and
    `execStmtList` produces `.return retVal dState'`, `Denote.lookupValue` at `verName` is unchanged. -/
theorem execStmtList_return_preserves_unwritten_binding
    {oracle : DenoteOracle} {fields : List Field}
    {dState dState' : DenoteState} {vStmts : List Stmt} {verName : String} {retVal : Nat}
    (hNotMem : verName ∉ stmtListAssignedVars vStmts)
    (hExec : Denote.execStmtList oracle fields dState vStmts = .return retVal dState') :
    Denote.lookupValue dState'.bindings verName = Denote.lookupValue dState.bindings verName := by
  have h := execStmtList_outcome_preserves_unwritten_binding oracle fields dState vStmts hNotMem
  rw [hExec] at h
  exact h.1

/-- `Denote.execStmtList` unconditionally preserves `dState.errors`. -/
theorem execStmtList_preserves_errors
    {oracle : DenoteOracle} {fields : List Field}
    {dState dState' : DenoteState} {vStmts : List Stmt}
    (hExec : Denote.execStmtList oracle fields dState vStmts = .continue dState') :
    dState'.errors = dState.errors := by
  let bound : Nat := List.foldr (fun (s : String) acc => s.toList.length + acc) 1 (stmtListAssignedVars vStmts)
  have hFresh : String.ofList (List.replicate bound 'a') ∉ stmtListAssignedVars vStmts := by
    intro hMem
    have hPos : ∀ ys : List String, 0 < List.foldr (fun (s : String) acc => s.toList.length + acc) 1 ys := by
      intro ys
      induction ys with
      | nil => exact Nat.zero_lt_one
      | cons y ys ihy =>
          simp only [List.foldr_cons]
          exact Nat.lt_add_left y.toList.length ihy
    have hLt : ∀ xs : List String, ∀ x ∈ xs,
        x.toList.length < List.foldr (fun (s : String) acc => s.toList.length + acc) 1 xs := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons y ys ih =>
          intro x hx
          cases hx with
          | head =>
              simp only [List.foldr_cons]
              exact Nat.lt_add_of_pos_right (hPos ys)
          | tail _ hTail =>
              simp only [List.foldr_cons]
              exact Nat.lt_of_lt_of_le (ih x hTail) (Nat.le_add_left _ y.toList.length)
    have hSelf := hLt (stmtListAssignedVars vStmts) _ hMem
    simp only [String.toList_ofList, List.length_replicate] at hSelf
    exact Nat.lt_irrefl bound hSelf
  have h := execStmtList_outcome_preserves_unwritten_binding oracle fields dState vStmts hFresh
  rw [hExec] at h
  exact h.2

/-- Caller-local frame restoration theorem:
    If an inlined Verity slice `vCallee` only assigns Verity temporaries/locals disjoint from
    `callerMap` (`VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCallee)`), and runs
    from `dIn` (whose `callerMap` lookups and `errors` agree with `dCaller`) to `.continue dEnd`
    with `WorldMatchesSolExec sEnd.exec dEnd.world`,
    `SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld`, and
    `TxEnvAligned sCaller.txEnv dEnd`, then restoring `sEnd` with `sCaller.exec.locals` and
    `sCaller.inUnchecked` re-establishes `SolStateRefinesDenote callerMap errors restoredSt dEnd initialWorld`. -/
theorem solStateRefinesDenote_restore_caller_locals
    {callerMap : LocalMap} {errors : List ErrorDef}
    {sCaller sEnd : SolState} {dCaller dIn dEnd : DenoteState}
    {initialWorld : Verity.ContractState}
    {oracle : DenoteOracle} {fields : List Field} {vCallee : List Stmt}
    (hCaller : SolStateRefinesDenote callerMap errors sCaller dCaller initialWorld)
    (hInBindings : ∀ solName verName, callerMap solName = some verName →
      Denote.lookupValue dIn.bindings verName = Denote.lookupValue dCaller.bindings verName)
    (hInErrors : dIn.errors = dCaller.errors)
    (hDisj : VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCallee))
    (hExec : Denote.execStmtList oracle fields dIn vCallee = .continue dEnd)
    (hWorld : WorldMatchesSolExec sEnd.exec dEnd.world)
    (hSnap : SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld)
    (hTx : TxEnvAligned sCaller.txEnv dEnd) :
    SolStateRefinesDenote callerMap errors
      { exec := { sEnd.exec with locals := sCaller.exec.locals }
        txEnv := sCaller.txEnv
        inUnchecked := sCaller.inUnchecked }
      dEnd
      initialWorld := by
  have hErrEnd : dEnd.errors = dIn.errors := execStmtList_preserves_errors hExec
  refine
    { storage_eq := hWorld.storage_eq
      transient_eq := hWorld.transient_eq
      locals_eq := fun solName verName hMap => ?_
      journal_len_eq := hWorld.journal_len_eq
      checkpoint_storage_eq := hSnap.storage_eq
      checkpoint_transient_eq := hSnap.transient_eq
      checkpoint_journal_len_eq := hSnap.journal_len_eq
      txEnv_aligned := hTx
      errors_eq := hCaller.errors_eq.trans (hInErrors.symm.trans hErrEnd.symm) }
  have hNotMem : verName ∉ stmtListAssignedVars vCallee := hDisj.not_mem_of_some hMap
  have hFrame := execStmtList_preserves_unwritten_binding hNotMem hExec
  rw [hFrame, hInBindings solName verName hMap]
  exact hCaller.locals_eq solName verName hMap

/-- Direct specialization of `solStateRefinesDenote_restore_caller_locals` when `vCallee`
    starts directly in `dCaller`. -/
theorem solStateRefinesDenote_restore_caller_locals_direct
    {callerMap : LocalMap} {errors : List ErrorDef}
    {sCaller sEnd : SolState} {dCaller dEnd : DenoteState}
    {initialWorld : Verity.ContractState}
    {oracle : DenoteOracle} {fields : List Field} {vCallee : List Stmt}
    (hCaller : SolStateRefinesDenote callerMap errors sCaller dCaller initialWorld)
    (hDisj : VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCallee))
    (hExec : Denote.execStmtList oracle fields dCaller vCallee = .continue dEnd)
    (hWorld : WorldMatchesSolExec sEnd.exec dEnd.world)
    (hSnap : SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld)
    (hTx : TxEnvAligned sCaller.txEnv dEnd) :
    SolStateRefinesDenote callerMap errors
      { exec := { sEnd.exec with locals := sCaller.exec.locals }
        txEnv := sCaller.txEnv
        inUnchecked := sCaller.inUnchecked }
      dEnd
      initialWorld :=
  solStateRefinesDenote_restore_caller_locals hCaller (fun _ _ _ => rfl) rfl hDisj hExec hWorld hSnap hTx

/-- Dead-temp insertion (`Stmt.letVar`): executing `Stmt.letVar tmp e` for an unmapped
    temporary `callerMap.disjointTarget tmp` preserves `SolStateRefinesDenote callerMap`. -/
theorem deadTemp_letVar_preserves
    {callerMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote callerMap errors sState dState initialWorld)
    {oracle : DenoteOracle} {fields : List Field}
    {tmp : String} {e : Expr} {val : Nat}
    (hDisj : callerMap.disjointTarget tmp)
    (hEval : Denote.evalExpr oracle fields dState e = some val) :
    Denote.execStmt oracle fields dState (.letVar tmp e) =
      .continue { dState with bindings := Denote.bindValue dState.bindings tmp val } ∧
    SolStateRefinesDenote callerMap errors sState
      { dState with bindings := Denote.bindValue dState.bindings tmp val }
      initialWorld := by
  refine ⟨?_, bindTemp_preserves_refines hRef val hDisj⟩
  rw [Denote.execStmt, hEval]

/-- Dead-temp mutation (`Stmt.assignVar`): executing `Stmt.assignVar tmp e` for an unmapped
    temporary `callerMap.disjointTarget tmp` preserves `SolStateRefinesDenote callerMap`. -/
theorem deadTemp_assignVar_preserves
    {callerMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote callerMap errors sState dState initialWorld)
    {oracle : DenoteOracle} {fields : List Field}
    {tmp : String} {e : Expr} {val : Nat}
    (hDisj : callerMap.disjointTarget tmp)
    (hEval : Denote.evalExpr oracle fields dState e = some val) :
    Denote.execStmt oracle fields dState (.assignVar tmp e) =
      .continue { dState with bindings := Denote.bindValue dState.bindings tmp val } ∧
    SolStateRefinesDenote callerMap errors sState
      { dState with bindings := Denote.bindValue dState.bindings tmp val }
      initialWorld := by
  refine ⟨?_, bindTemp_preserves_refines hRef val hDisj⟩
  rw [Denote.execStmt, hEval]

/-- Dead-temp prefix elimination for `Stmt.letVar` inside `SolOutcomeRefinesStmtOutcome`. -/
theorem deadTemp_letVar_cons_refines
    {callerMap localMapOut : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    {sOut : SolOutcome} {oracle : DenoteOracle} {fields : List Field}
    {tmp : String} {e : Expr} {val : Nat} {rest : List Stmt}
    (hRef : SolStateRefinesDenote callerMap errors sState dState initialWorld)
    (hDisj : callerMap.disjointTarget tmp)
    (hEval : Denote.evalExpr oracle fields dState e = some val)
    (hRest :
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errors initialWorld
        sOut
        (Denote.execStmtList oracle fields
          { dState with bindings := Denote.bindValue dState.bindings tmp val } rest)) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errors initialWorld
      sOut
      (Denote.execStmtList oracle fields dState (.letVar tmp e :: rest)) := by
  rcases deadTemp_letVar_preserves hRef hDisj hEval with ⟨hStep, _⟩
  rw [Denote.execStmtList, hStep]
  exact hRest

/-- Dead-temp prefix elimination for `Stmt.assignVar` inside `SolOutcomeRefinesStmtOutcome`. -/
theorem deadTemp_assignVar_cons_refines
    {callerMap localMapOut : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    {sOut : SolOutcome} {oracle : DenoteOracle} {fields : List Field}
    {tmp : String} {e : Expr} {val : Nat} {rest : List Stmt}
    (hRef : SolStateRefinesDenote callerMap errors sState dState initialWorld)
    (hDisj : callerMap.disjointTarget tmp)
    (hEval : Denote.evalExpr oracle fields dState e = some val)
    (hRest :
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errors initialWorld
        sOut
        (Denote.execStmtList oracle fields
          { dState with bindings := Denote.bindValue dState.bindings tmp val } rest)) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errors initialWorld
      sOut
      (Denote.execStmtList oracle fields dState (.assignVar tmp e :: rest)) := by
  rcases deadTemp_assignVar_preserves hRef hDisj hEval with ⟨hStep, _⟩
  rw [Denote.execStmtList, hStep]
  exact hRest

/-! ## 2. Non-Recursive `internalCall` Inlining Soundness -/

/-- Construct the `LocalMap` of a fresh callee frame by mapping named returns to
    `retVerNames` and named parameters to `paramVerNames`. -/
def calleeFrameLocalMap
    (returns : List SolParam) (retVerNames : List String)
    (params : List SolParam) (paramVerNames : List String) : LocalMap :=
  paramsLocalMap (paramsLocalMap LocalMap.empty returns retVerNames) params paramVerNames

/-- `initNamedReturns` paired with zero-initializing `retVerNames` in `Denote.bindValues`
    preserves `SolStateRefinesDenote`. -/
theorem initNamedReturns_bindValues_preserves_refines :
    ∀ (returns : List SolParam) (retVerNames : List String)
      {localMap : LocalMap} {errors : List ErrorDef}
      {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState},
      SolStateRefinesDenote localMap errors sState dState initialWorld →
      retVerNames.length = returns.length →
      (∀ i (hi : i < retVerNames.length),
        localMap.disjointTarget retVerNames[i] ∧
        ∀ j (hj : j < i), retVerNames[j] ≠ retVerNames[i]) →
      SolStateRefinesDenote (paramsLocalMap localMap returns retVerNames) errors
        { sState with exec := initNamedReturns sState.exec returns }
        { dState with bindings := Denote.bindValues dState.bindings retVerNames (List.replicate retVerNames.length 0) }
        initialWorld
  | [], [], _, _, _, _, _, hRef, _, _ => hRef
  | [], _ :: _, _, _, _, _, _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, _, _, _, _, _, hLen, _ => by cases hLen
  | r :: rs, vName :: vNames, localMap, errors, sState, dState, initialWorld,
      hRef, hLen, hFresh => by
      have hHeadFresh := hFresh 0 (Nat.zero_lt_succ _)
      have hDisj0 : localMap.disjointTarget vName := hHeadFresh.1
      have hTailLen : vNames.length = rs.length := Nat.succ.inj hLen
      by_cases hEmpty : r.name.isEmpty
      · simp only [initNamedReturns, paramsLocalMap, List.length_cons, List.replicate_succ,
          Denote.bindValues, hEmpty, ↓reduceIte]
        have hStep := bindTemp_preserves_refines hRef 0 hDisj0
        refine initNamedReturns_bindValues_preserves_refines rs vNames hStep hTailLen ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨hSucc.1, fun j hj => hSucc.2 (j + 1) (Nat.succ_lt_succ hj)⟩
      · simp only [initNamedReturns, paramsLocalMap, List.length_cons, List.replicate_succ,
          Denote.bindValues, hEmpty, Bool.false_eq_true, ↓reduceIte]
        have hStep := setLocal_insert_preserves_refines hRef r.name Word.zero hDisj0
        refine initNamedReturns_bindValues_preserves_refines rs vNames hStep hTailLen ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        have hNe0 : vName ≠ vNames[i] := hSucc.2 0 (Nat.zero_lt_succ i)
        exact ⟨LocalMap.disjointTarget_insert hSucc.1 hNe0,
          fun j hj => hSucc.2 (j + 1) (Nat.succ_lt_succ hj)⟩

/-- `bindParams` paired with `Denote.bindValues` on cleaned argument words preserves
    `SolStateRefinesDenote` (without requiring `paramsInRange`, matching `evalInternalCall`). -/
theorem bindParams_clean_bindValues_preserves_refines :
    ∀ (params : List SolParam) (verNames : List String) (argWords : List Word)
      {localMap : LocalMap} {errors : List ErrorDef}
      {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState},
      SolStateRefinesDenote localMap errors sState dState initialWorld →
      argWords.length = params.length →
      verNames.length = params.length →
      (∀ i (hi : i < verNames.length),
        localMap.disjointTarget verNames[i] ∧
        ∀ j (hj : j < i), verNames[j] ≠ verNames[i]) →
      SolStateRefinesDenote (paramsLocalMap localMap params verNames) errors
        { sState with exec := bindParams sState.exec params argWords }
        { dState with
            bindings :=
              Denote.bindValues dState.bindings verNames
                (List.zipWith (fun p w => (p.ty.clean w).val) params argWords) }
        initialWorld
  | [], [], [], _, _, _, _, _, hRef, _, _, _ => hRef
  | [], _ :: _, _, _, _, _, _, _, _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, _, _, _, _, _, _, _, hLen, _ => by cases hLen
  | _ :: _, _, [], _, _, _, _, _, _, hArgLen, _, _ => by cases hArgLen
  | [], [], _ :: _, _, _, _, _, _, _, hArgLen, _, _ => by cases hArgLen
  | p :: ps, vName :: vNames, w :: ws, localMap, errors, sState, dState, initialWorld,
      hRef, hArgLen, hVerLen, hFresh => by
      have hHeadFresh := hFresh 0 (Nat.zero_lt_succ _)
      have hDisj0 : localMap.disjointTarget vName := hHeadFresh.1
      have hTailArg : ws.length = ps.length := Nat.succ.inj hArgLen
      have hTailVer : vNames.length = ps.length := Nat.succ.inj hVerLen
      by_cases hEmpty : p.name.isEmpty
      · simp only [bindParams, paramsLocalMap, List.zipWith_cons_cons, Denote.bindValues,
          hEmpty, ↓reduceIte]
        have hStep := bindTemp_preserves_refines hRef (p.ty.clean w).val hDisj0
        refine bindParams_clean_bindValues_preserves_refines ps vNames ws hStep hTailArg hTailVer ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨hSucc.1, fun j hj => hSucc.2 (j + 1) (Nat.succ_lt_succ hj)⟩
      · simp only [bindParams, paramsLocalMap, List.zipWith_cons_cons, Denote.bindValues,
          hEmpty, Bool.false_eq_true, ↓reduceIte]
        have hStep := setLocal_insert_preserves_refines hRef p.name (p.ty.clean w) hDisj0
        refine bindParams_clean_bindValues_preserves_refines ps vNames ws hStep hTailArg hTailVer ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        have hNe0 : vName ≠ vNames[i] := hSucc.2 0 (Nat.zero_lt_succ i)
        exact ⟨LocalMap.disjointTarget_insert hSucc.1 hNe0,
          fun j hj => hSucc.2 (j + 1) (Nat.succ_lt_succ hj)⟩

private theorem paramsLocalMap_disjointTarget_of_not_mem :
    ∀ (m : LocalMap) (ps : List SolParam) (vNames : List String) {other : String},
      m.disjointTarget other →
      other ∉ vNames →
      (paramsLocalMap m ps vNames).disjointTarget other
  | m, [], _, _, hDisj, _ => hDisj
  | m, _ :: _, [], _, hDisj, _ => hDisj
  | m, p :: ps, v :: vs, other, hDisj, hNotMem => by
      have hNe : v ≠ other := fun hEq => hNotMem (hEq ▸ List.Mem.head vs)
      have hTail : other ∉ vs := fun hm => hNotMem (List.Mem.tail v hm)
      unfold paramsLocalMap
      by_cases hEmpty : p.name.isEmpty
      · simp only [hEmpty, ↓reduceIte]
        exact paramsLocalMap_disjointTarget_of_not_mem m ps vs hDisj hTail
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
        exact paramsLocalMap_disjointTarget_of_not_mem (m.insert p.name v) ps vs
          (LocalMap.disjointTarget_insert hDisj hNe) hTail

/-- Callee-frame initialization refinement (`bindCalleeFrame_refines`):
    Starting from `SolStateRefinesDenote callerMap errs sCaller dCaller initialWorld`,
    resetting `sCaller.exec.locals`, zero-initializing `returns` (`initNamedReturns`), and
    binding `params` to `argWords` (`bindParams`), paired with binding fresh alpha-renamed
    Verity locals `retVerNames` (to `0`) and `calleeParamNames` (to `p.ty.clean w`) in `dCaller`,
    produces `(calleeSt, dCallee)` satisfying:
    1. `SolStateRefinesDenote (calleeFrameLocalMap returns retVerNames params calleeParamNames) errs calleeSt dCallee initialWorld`
    2. Preservation of every `callerMap` binding in `dCallee.bindings`! -/
theorem bindCalleeFrame_refines
    {callerMap : LocalMap} {errors : List ErrorDef}
    {sCaller : SolState} {dCaller : DenoteState} {initialWorld : Verity.ContractState}
    {returns : List SolParam} {retVerNames : List String}
    {params : List SolParam} {calleeParamNames : List String}
    {argWords : List Word}
    (hCaller : SolStateRefinesDenote callerMap errors sCaller dCaller initialWorld)
    (hRetLen : retVerNames.length = returns.length)
    (hArgLen : argWords.length = params.length)
    (hParamLen : calleeParamNames.length = params.length)
    (hCallerDisj : VerityWritesDisjointFrom callerMap (retVerNames ++ calleeParamNames))
    (hRetNoDup : ∀ i (hi : i < retVerNames.length) j (hj : j < i),
      retVerNames[j] ≠ retVerNames[i])
    (hParamNoDup : ∀ i (hi : i < calleeParamNames.length) j (hj : j < i),
      calleeParamNames[j] ≠ calleeParamNames[i])
    (hCrossDisj : ∀ pName ∈ calleeParamNames, pName ∉ retVerNames) :
    let freshExec : SolcoreExecState := { sCaller.exec with locals := fun _ => none }
    let withReturns := initNamedReturns freshExec returns
    let withParams := bindParams withReturns params argWords
    let calleeSt : SolState := { exec := withParams, txEnv := sCaller.txEnv, inUnchecked := false }
    let bRets := Denote.bindValues dCaller.bindings retVerNames (List.replicate retVerNames.length 0)
    let bParams :=
      Denote.bindValues bRets calleeParamNames
        (List.zipWith (fun p w => (p.ty.clean w).val) params argWords)
    let dCallee : DenoteState := { dCaller with bindings := bParams }
    SolStateRefinesDenote (calleeFrameLocalMap returns retVerNames params calleeParamNames)
      errors calleeSt dCallee initialWorld ∧
    (∀ solName verName, callerMap solName = some verName →
      Denote.lookupValue dCallee.bindings verName = Denote.lookupValue dCaller.bindings verName) := by
  dsimp only
  have hReset := resetLocals_preserves_refines hCaller
  have hAfterRets := initNamedReturns_bindValues_preserves_refines returns retVerNames hReset hRetLen
    (fun i hi => ⟨LocalMap.disjointTarget_empty _, hRetNoDup i hi⟩)
  have hAfterParams := bindParams_clean_bindValues_preserves_refines params calleeParamNames argWords
    hAfterRets hArgLen hParamLen
    (fun i hi =>
      ⟨paramsLocalMap_disjointTarget_of_not_mem LocalMap.empty returns retVerNames
         (LocalMap.disjointTarget_empty _)
         (hCrossDisj calleeParamNames[i] (List.getElem_mem hi)),
       hParamNoDup i hi⟩)
  refine ⟨hAfterParams, fun solName verName hMap => ?_⟩
  have hNotAll : verName ∉ retVerNames ++ calleeParamNames := hCallerDisj.not_mem_of_some hMap
  have hNotRet : verName ∉ retVerNames := fun h => hNotAll (List.mem_append_left _ h)
  have hNotParam : verName ∉ calleeParamNames := fun h => hNotAll (List.mem_append_right _ h)
  rw [lookupValue_bindValues_not_mem _ _ _ hNotParam,
      lookupValue_bindValues_not_mem _ _ _ hNotRet]

/-- Relational contract for an inlined callee body `vCalleeBody` run from `(calleeSt, dCallee)`:
    - On `.cont sEnd`: `vCalleeBody` finishes with `.continue dEnd`, matching world/snapshot/txEnv,
      and `retVerNames` hold the `retTys`-cleaned named return words.
    - On `.ret vals sEnd`: `vCalleeBody` finishes with `.continue dEnd`, matching arity,
      world/snapshot/txEnv, and `retVerNames` hold the `retTys`-cleaned return words.
    - On `.rev bytes cp`: `vCalleeBody` reverts with `bytes` and matching rollback checkpoint.
    - Never `.outOfFuel`. -/
def InlinedCalleeBodyRefines
    (sCaller : SolState)
    (fn : SolFunction)
    (retTys : List SolType)
    (retVerNames : List String)
    (initialWorld : Verity.ContractState)
    (sCalleeOut : SolOutcome)
    (dCalleeOut : Denote.StmtOutcome) : Prop :=
  match sCalleeOut with
  | .cont sEnd =>
      ∃ dEnd,
        dCalleeOut = .continue dEnd ∧
        WorldMatchesSolExec sEnd.exec dEnd.world ∧
        SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld ∧
        TxEnvAligned sCaller.txEnv dEnd ∧
        retVerNames.map (Denote.lookupValue dEnd.bindings) =
          (List.zipWith SolType.clean retTys (collectNamedReturnWords sEnd.exec fn.returns)).map (·.val)
  | .ret vals sEnd =>
      let rawWords :=
        if vals.isEmpty && !fn.returns.isEmpty then
          collectNamedReturnWords sEnd.exec fn.returns
        else
          vals
      rawWords.length = retTys.length ∧
      ∃ dEnd,
        dCalleeOut = .continue dEnd ∧
        WorldMatchesSolExec sEnd.exec dEnd.world ∧
        SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld ∧
        TxEnvAligned sCaller.txEnv dEnd ∧
        retVerNames.map (Denote.lookupValue dEnd.bindings) =
          (List.zipWith SolType.clean retTys rawWords).map (·.val)
  | .rev bytes cp =>
      dCalleeOut = .revertWithData bytes ∧
      SnapshotMatchesWorld sCaller.exec.contractAddress cp initialWorld
  | .outOfFuel => False

/-- Outcome refinement between an `ExprOutcome` (such as `evalInternalCall` or
    `evalExpr (.internalCall ...)`) and an inlined Verity statement slice whose result
    words are deposited into `retVerNames`. -/
def ExprCallRefinesInlinedStmts
    (callerMap : LocalMap)
    (errors : List ErrorDef)
    (contractAddr : Address)
    (retVerNames : List String)
    (initialWorld : Verity.ContractState)
    (eOut : ExprOutcome)
    (dOut : Denote.StmtOutcome) : Prop :=
  match eOut with
  | .ok retWords restoredSt =>
      ∃ dEnd,
        dOut = .continue dEnd ∧
        SolStateRefinesDenote callerMap errors restoredSt dEnd initialWorld ∧
        retVerNames.map (Denote.lookupValue dEnd.bindings) = retWords.map (·.val)
  | .rev bytes cp =>
      dOut = .revertWithData bytes ∧
      SnapshotMatchesWorld contractAddr cp initialWorld
  | .outOfFuel => False

/-- Modular `evalInternalCall` inlining soundness (`evalInternalCall_inlined_refines`):
    Given a callee body refinement proof at `fuel` whose Verity writes are disjoint from
    `callerMap`, `evalInternalCall` refines `execStmtList oracle fields dCallee vCalleeBody`,
    automatically restoring all caller locals in `callerMap` on normal return and
    propagating exact revert payloads + checkpoint alignment on `.rev`. -/
theorem evalInternalCall_inlined_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {callerMap : LocalMap}
    {sCaller : SolState} {dCaller dCallee : DenoteState} {initialWorld : Verity.ContractState}
    {callee : String} {fn : SolFunction} {argWords : List Word} {retTys : List SolType}
    {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {retVerNames : List String} {vCalleeBody : List Stmt}
    (hCaller : SolStateRefinesDenote callerMap errs sCaller dCaller initialWorld)
    (hFind : c.findFn? callee = some fn)
    (hArgLen : argWords.length = fn.params.length)
    (hRetLen : fn.returns.length = retTys.length)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hCalleePreservesCaller : ∀ solName verName, callerMap solName = some verName →
      Denote.lookupValue dCallee.bindings verName = Denote.lookupValue dCaller.bindings verName)
    (hCalleeErrors : dCallee.errors = dCaller.errors)
    (hWritesDisj : VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCalleeBody))
    (hBody :
      let freshExec : SolcoreExecState := { sCaller.exec with locals := fun _ => none }
      let withReturns := initNamedReturns freshExec fn.returns
      let withParams := bindParams withReturns fn.params argWords
      let calleeSt : SolState := { exec := withParams, txEnv := sCaller.txEnv, inUnchecked := false }
      InlinedCalleeBodyRefines sCaller fn retTys retVerNames initialWorld
        (evalStmtList fuel c oracle assumed innerBody? calleeSt outerStmts)
        (Denote.execStmtList oracle fields dCallee vCalleeBody)) :
    ExprCallRefinesInlinedStmts callerMap errs sCaller.exec.contractAddress
      retVerNames initialWorld
      (evalInternalCall fuel c oracle assumed sCaller callee argWords retTys)
      (Denote.execStmtList oracle fields dCallee vCalleeBody) := by
  dsimp only at hBody
  have hBneArg : (argWords.length != fn.params.length) = false := bne_eq_false_iff_eq.mpr hArgLen
  have hBneRet : (fn.returns.length != retTys.length) = false := bne_eq_false_iff_eq.mpr hRetLen
  rw [evalInternalCall]
  simp only [hFind, hBneArg, hBneRet, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hPrep]
  let freshExec : SolcoreExecState := { sCaller.exec with locals := fun _ => none }
  let withReturns := initNamedReturns freshExec fn.returns
  let withParams := bindParams withReturns fn.params argWords
  let calleeSt : SolState := { exec := withParams, txEnv := sCaller.txEnv, inUnchecked := false }
  cases hOut : evalStmtList fuel c oracle assumed innerBody? calleeSt outerStmts with
  | cont sEnd =>
      rw [hOut] at hBody
      rcases hBody with ⟨dEnd, hExec, hWorld, hSnap, hTx, hRetVals⟩
      refine ⟨dEnd, hExec, ?_, hRetVals⟩
      exact solStateRefinesDenote_restore_caller_locals
        hCaller hCalleePreservesCaller hCalleeErrors hWritesDisj hExec hWorld hSnap hTx
  | ret vals sEnd =>
      rw [hOut] at hBody
      rcases hBody with ⟨hRawLen, dEnd, hExec, hWorld, hSnap, hTx, hRetVals⟩
      have hRawBne :
          ((if vals.isEmpty && !fn.returns.isEmpty then
              collectNamedReturnWords sEnd.exec fn.returns
            else vals).length != retTys.length) = false :=
        bne_eq_false_iff_eq.mpr hRawLen
      simp only [hRawBne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨dEnd, hExec, ?_, hRetVals⟩
      exact solStateRefinesDenote_restore_caller_locals
        hCaller hCalleePreservesCaller hCalleeErrors hWritesDisj hExec hWorld hSnap hTx
  | rev bytes cp =>
      rw [hOut] at hBody
      exact hBody
  | outOfFuel =>
      rw [hOut] at hBody
      exact False.elim hBody

/-- Compositional `Denote.execStmtList` concatenation rule. -/
@[simp] theorem execStmtList_append
    (oracle : DenoteOracle) (fields : List Field)
    (dState : DenoteState) (s1 s2 : List Stmt) :
    Denote.execStmtList oracle fields dState (s1 ++ s2) =
      match Denote.execStmtList oracle fields dState s1 with
      | .continue next => Denote.execStmtList oracle fields next s2
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := by
  induction s1 generalizing dState with
  | nil =>
      rw [List.nil_append, Denote.execStmtList]
  | cons s rest ih =>
      rw [List.cons_append, Denote.execStmtList, Denote.execStmtList]
      cases Denote.execStmt oracle fields dState s with
      | «continue» next => exact ih next
      | stop _ | «return» _ _ | revert | revertWithData _ => rfl

/-- Expression-level `SolExpr.internalCall` refinement (`evalExpr_internalCall_refines`):
    Wraps left-to-right `evalExprList (fuel + 1)` of `args` (refined by `vArgAndPrologueStmts`
    binding any argument/callee prologue locals into `dCallee`) followed by
    `evalInternalCall fuel` (refined by `vCalleeBody`). -/
theorem evalExpr_internalCall_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {callerMap : LocalMap}
    {sCaller : SolState} {dCaller : DenoteState} {initialWorld : Verity.ContractState}
    {callee : String} {fn : SolFunction} {args : List SolExpr} {retTys : List SolType}
    {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {retVerNames : List String}
    {vArgAndPrologueStmts vCalleeBody : List Stmt}
    (hFind : c.findFn? callee = some fn)
    (hRetLen : fn.returns.length = retTys.length)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hWritesDisj : VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCalleeBody))
    (hArgs :
      match evalExprList (fuel + 1) c oracle assumed sCaller args with
      | .ok argWords stArgs =>
          argWords.length = fn.params.length ∧
          stArgs.exec.contractAddress = sCaller.exec.contractAddress ∧
          ∃ dArgs dCallee,
            Denote.execStmtList oracle fields dCaller vArgAndPrologueStmts = .continue dCallee ∧
            SolStateRefinesDenote callerMap errs stArgs dArgs initialWorld ∧
            (∀ solName verName, callerMap solName = some verName →
              Denote.lookupValue dCallee.bindings verName = Denote.lookupValue dArgs.bindings verName) ∧
            dCallee.errors = dArgs.errors ∧
            (let freshExec : SolcoreExecState := { stArgs.exec with locals := fun _ => none }
             let withReturns := initNamedReturns freshExec fn.returns
             let withParams := bindParams withReturns fn.params argWords
             let calleeSt : SolState := { exec := withParams, txEnv := stArgs.txEnv, inUnchecked := false }
             InlinedCalleeBodyRefines stArgs fn retTys retVerNames initialWorld
               (evalStmtList fuel c oracle assumed innerBody? calleeSt outerStmts)
               (Denote.execStmtList oracle fields dCallee vCalleeBody))
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dCaller vArgAndPrologueStmts = .revertWithData bytes ∧
          SnapshotMatchesWorld sCaller.exec.contractAddress cp initialWorld
      | .outOfFuel => False) :
    ExprCallRefinesInlinedStmts callerMap errs sCaller.exec.contractAddress
      retVerNames initialWorld
      (evalExpr (fuel + 1) c oracle assumed sCaller (.internalCall callee args retTys))
      (Denote.execStmtList oracle fields dCaller (vArgAndPrologueStmts ++ vCalleeBody)) := by
  rw [evalExpr]
  rw [execStmtList_append]
  cases hEvalArgs : evalExprList (fuel + 1) c oracle assumed sCaller args with
  | ok argWords stArgs =>
      rw [hEvalArgs] at hArgs
      rcases hArgs with ⟨hArgLen, hAddrEq, dArgs, dCallee, hExecPro, hArgsRef, hPres, hErrEq, hBody⟩
      rw [hExecPro]
      have hCall := evalInternalCall_inlined_refines
        hArgsRef hFind hArgLen hRetLen hPrep hPres hErrEq hWritesDisj hBody
      rwa [hAddrEq] at hCall
  | rev bytes cp =>
      rw [hEvalArgs] at hArgs
      rcases hArgs with ⟨hRevPro, hSnap⟩
      rw [hRevPro]
      exact ⟨rfl, hSnap⟩
  | outOfFuel =>
      rw [hEvalArgs] at hArgs
      exact False.elim hArgs

/-- Alias `internalCall_inlined_refines` for `evalExpr_internalCall_refines`. -/
theorem internalCall_inlined_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {callerMap : LocalMap}
    {sCaller : SolState} {dCaller : DenoteState} {initialWorld : Verity.ContractState}
    {callee : String} {fn : SolFunction} {args : List SolExpr} {retTys : List SolType}
    {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {retVerNames : List String}
    {vArgAndPrologueStmts vCalleeBody : List Stmt}
    (hFind : c.findFn? callee = some fn)
    (hRetLen : fn.returns.length = retTys.length)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hWritesDisj : VerityWritesDisjointFrom callerMap (stmtListAssignedVars vCalleeBody))
    (hArgs :
      match evalExprList (fuel + 1) c oracle assumed sCaller args with
      | .ok argWords stArgs =>
          argWords.length = fn.params.length ∧
          stArgs.exec.contractAddress = sCaller.exec.contractAddress ∧
          ∃ dArgs dCallee,
            Denote.execStmtList oracle fields dCaller vArgAndPrologueStmts = .continue dCallee ∧
            SolStateRefinesDenote callerMap errs stArgs dArgs initialWorld ∧
            (∀ solName verName, callerMap solName = some verName →
              Denote.lookupValue dCallee.bindings verName = Denote.lookupValue dArgs.bindings verName) ∧
            dCallee.errors = dArgs.errors ∧
            (let freshExec : SolcoreExecState := { stArgs.exec with locals := fun _ => none }
             let withReturns := initNamedReturns freshExec fn.returns
             let withParams := bindParams withReturns fn.params argWords
             let calleeSt : SolState := { exec := withParams, txEnv := stArgs.txEnv, inUnchecked := false }
             InlinedCalleeBodyRefines stArgs fn retTys retVerNames initialWorld
               (evalStmtList fuel c oracle assumed innerBody? calleeSt outerStmts)
               (Denote.execStmtList oracle fields dCallee vCalleeBody))
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dCaller vArgAndPrologueStmts = .revertWithData bytes ∧
          SnapshotMatchesWorld sCaller.exec.contractAddress cp initialWorld
      | .outOfFuel => False) :
    ExprCallRefinesInlinedStmts callerMap errs sCaller.exec.contractAddress
      retVerNames initialWorld
      (evalExpr (fuel + 1) c oracle assumed sCaller (.internalCall callee args retTys))
      (Denote.execStmtList oracle fields dCaller (vArgAndPrologueStmts ++ vCalleeBody)) :=
  evalExpr_internalCall_refines hFind hRetLen hPrep hWritesDisj hArgs

/-! ## 3. Modifier Wrapping & `.placeholder` (`_`) Splicing Soundness -/

mutual
/-- Syntactic check whether a `SolStmt` contains `.placeholder` (`_`). -/
def stmtHasPlaceholder : SolStmt → Bool
  | .placeholder => true
  | .block ss => stmtListHasPlaceholder ss
  | .uncheckedBlock ss => stmtListHasPlaceholder ss
  | .ifStmt _ t e => stmtListHasPlaceholder t || stmtListHasPlaceholder e
  | _ => false

/-- Syntactic check whether a `List SolStmt` contains `.placeholder` (`_`). -/
def stmtListHasPlaceholder : List SolStmt → Bool
  | [] => false
  | s :: rest => stmtHasPlaceholder s || stmtListHasPlaceholder rest
end

@[simp] theorem stmtListHasPlaceholder_nil :
    stmtListHasPlaceholder [] = false := rfl

@[simp] theorem stmtListHasPlaceholder_cons (s : SolStmt) (rest : List SolStmt) :
    stmtListHasPlaceholder (s :: rest) = (stmtHasPlaceholder s || stmtListHasPlaceholder rest) := rfl

@[simp] theorem stmtListHasPlaceholder_append (s1 s2 : List SolStmt) :
    stmtListHasPlaceholder (s1 ++ s2) = (stmtListHasPlaceholder s1 || stmtListHasPlaceholder s2) := by
  induction s1 with
  | nil => simp
  | cons s rest ih => simp [ih, Bool.or_assoc]

mutual
/-- When `inner` has no `.placeholder`, `substPlaceholder inner s` has no `.placeholder`. -/
theorem stmtHasPlaceholder_substPlaceholder
    {inner : List SolStmt} (hInner : stmtListHasPlaceholder inner = false) :
    ∀ s : SolStmt, stmtHasPlaceholder (substPlaceholder inner s) = false
  | .placeholder => by simp [substPlaceholder, stmtHasPlaceholder, hInner]
  | .block ss => by
      simp [substPlaceholder, stmtHasPlaceholder,
        stmtListHasPlaceholder_substPlaceholderList hInner ss]
  | .uncheckedBlock ss => by
      simp [substPlaceholder, stmtHasPlaceholder,
        stmtListHasPlaceholder_substPlaceholderList hInner ss]
  | .ifStmt cond t e => by
      simp [substPlaceholder, stmtHasPlaceholder,
        stmtListHasPlaceholder_substPlaceholderList hInner t,
        stmtListHasPlaceholder_substPlaceholderList hInner e]
  | .skip | .declLocal _ _ _ | .assignLocal _ _ _ | .assignTuple _ _
  | .storageWrite _ _ _ _ | .reqString _ _ | .reqEmpty _ | .reqError _ _ _ | .revertError _ _
  | .assertStmt _ | .emitEvent _ _ | .exprStmt _ | .returnStmts _ | .assumedStmt _ _ _
  | .extCall _ _ _ _ => rfl

/-- When `inner` has no `.placeholder`, `substPlaceholderList inner ss` has no `.placeholder`. -/
theorem stmtListHasPlaceholder_substPlaceholderList
    {inner : List SolStmt} (hInner : stmtListHasPlaceholder inner = false) :
    ∀ ss : List SolStmt, stmtListHasPlaceholder (substPlaceholderList inner ss) = false
  | [] => rfl
  | s :: rest => by
      simp [substPlaceholderList, stmtHasPlaceholder_substPlaceholder hInner s,
        stmtListHasPlaceholder_substPlaceholderList hInner rest]
end

mutual
/-- If `s` contains no `.placeholder`, `substPlaceholder inner s = s`. -/
theorem substPlaceholder_eq_self_of_no_placeholder
    (inner : List SolStmt) :
    ∀ (s : SolStmt), stmtHasPlaceholder s = false → substPlaceholder inner s = s
  | .placeholder, h => by cases h
  | .block ss, h => by
      simp only [stmtHasPlaceholder] at h
      simp [substPlaceholder, substPlaceholderList_eq_self_of_no_placeholder inner ss h]
  | .uncheckedBlock ss, h => by
      simp only [stmtHasPlaceholder] at h
      simp [substPlaceholder, substPlaceholderList_eq_self_of_no_placeholder inner ss h]
  | .ifStmt cond t e, h => by
      simp only [stmtHasPlaceholder, Bool.or_eq_false_iff] at h
      simp [substPlaceholder,
        substPlaceholderList_eq_self_of_no_placeholder inner t h.1,
        substPlaceholderList_eq_self_of_no_placeholder inner e h.2]
  | .skip, _ | .declLocal _ _ _, _ | .assignLocal _ _ _, _ | .assignTuple _ _, _
  | .storageWrite _ _ _ _, _ | .reqString _ _, _ | .reqEmpty _, _ | .reqError _ _ _, _
  | .revertError _ _, _ | .assertStmt _, _ | .emitEvent _ _, _ | .exprStmt _, _ | .returnStmts _, _
  | .assumedStmt _ _ _, _ | .extCall _ _ _ _, _ => rfl

/-- If `ss` contains no `.placeholder`, `substPlaceholderList inner ss = ss`. -/
theorem substPlaceholderList_eq_self_of_no_placeholder
    (inner : List SolStmt) :
    ∀ (ss : List SolStmt), stmtListHasPlaceholder ss = false → substPlaceholderList inner ss = ss
  | [], _ => rfl
  | s :: rest, h => by
      simp only [stmtListHasPlaceholder_cons, Bool.or_eq_false_iff] at h
      simp [substPlaceholderList,
        substPlaceholder_eq_self_of_no_placeholder inner s h.1,
        substPlaceholderList_eq_self_of_no_placeholder inner rest h.2]
end

@[simp] theorem substPlaceholderList_append (inner s1 s2 : List SolStmt) :
    substPlaceholderList inner (s1 ++ s2) =
      substPlaceholderList inner s1 ++ substPlaceholderList inner s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih => simp [substPlaceholderList, ih]

theorem modifierParamDecls_no_placeholder
    {params : List SolParam} {args : List SolExpr} {decls : List SolStmt}
    (hDecls : modifierParamDecls params args = some decls) :
    stmtListHasPlaceholder decls = false := by
  unfold modifierParamDecls at hDecls
  split at hDecls
  · cases hDecls
  · injection hDecls with hEq
    subst hEq
    generalize params.zip args = pairs
    induction pairs with
    | nil => rfl
    | cons pa rest ih =>
        rcases pa with ⟨p, a⟩
        dsimp only [List.map]
        rw [stmtListHasPlaceholder_cons, ih, Bool.or_false]
        split <;> rfl

theorem inlineModifiers_no_placeholder
    (c : SolContract) :
    ∀ (mods : List SolModifierCall) {fnBody inlined : List SolStmt},
      stmtListHasPlaceholder fnBody = false →
      inlineModifiers c mods fnBody = some inlined →
      stmtListHasPlaceholder inlined = false
  | [], _, _, hFn, hInl => by
      simp only [inlineModifiers, Option.some.injEq] at hInl
      exact hInl ▸ hFn
  | mc :: rest, fnBody, inlined, hFn, hInl => by
      unfold inlineModifiers at hInl
      cases hInner : inlineModifiers c rest fnBody with
      | none => simp [hInner] at hInl
      | some inner =>
          cases hMod : c.findMod? mc.modName with
          | none => simp [hInner, hMod] at hInl
          | some modDef =>
              cases hDecls : modifierParamDecls modDef.params mc.args with
              | none => simp [hInner, hMod, hDecls] at hInl
              | some decls =>
                  rw [hInner] at hInl; dsimp only [bind, Option.bind] at hInl
                  rw [hMod] at hInl; dsimp only [bind, Option.bind] at hInl
                  rw [hDecls] at hInl; dsimp only [bind, Option.bind, pure] at hInl
                  injection hInl with hEq
                  subst hEq
                  have hInnerNoPh := inlineModifiers_no_placeholder c rest hFn hInner
                  simp [stmtListHasPlaceholder_append,
                    modifierParamDecls_no_placeholder hDecls,
                    stmtListHasPlaceholder_substPlaceholderList hInnerNoPh modDef.body]

mutual
/-- When `s` contains no `.placeholder`, `evalStmt` is independent of `innerBody`. -/
theorem evalStmt_innerBody_irrelevant
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (ib₁ ib₂ : Option (List SolStmt)) :
    ∀ (st : SolState) (s : SolStmt),
      stmtHasPlaceholder s = false →
      evalStmt fuel c oracle assumed ib₁ st s = evalStmt fuel c oracle assumed ib₂ st s
  | st, .placeholder, h => by cases h
  | st, .block ss, h => by
      simp only [stmtHasPlaceholder] at h
      rw [evalStmt, evalStmt]
      exact evalStmtList_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ st ss h
  | st, .uncheckedBlock ss, h => by
      simp only [stmtHasPlaceholder] at h
      rw [evalStmt, evalStmt,
        evalStmtList_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ _ ss h]
  | st, .ifStmt cond t e, h => by
      simp only [stmtHasPlaceholder, Bool.or_eq_false_iff] at h
      rw [evalStmt, evalStmt]
      cases (evalExpr fuel c oracle assumed st cond).toOne with
      | ok condWord st1 =>
          by_cases hc : condWord.val ≠ 0
          · simp [hc, evalStmtList_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ st1 t h.1]
          · simp [hc, evalStmtList_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ st1 e h.2]
      | rev _ _ | outOfFuel => rfl
  | _, .skip, _ | _, .declLocal _ _ none, _ | _, .declLocal _ _ (some _), _
  | _, .assignLocal _ _ _, _ | _, .assignTuple _ _, _
  | _, .storageWrite _ _ _ _, _ | _, .reqString _ _, _ | _, .reqEmpty _, _ | _, .reqError _ _ _, _
  | _, .revertError _ _, _ | _, .assertStmt _, _ | _, .emitEvent _ _, _
  | _, .exprStmt _, _ | _, .returnStmts _, _ | _, .assumedStmt _ _ _, _
  | _, .extCall _ _ _ _, _ => by
      rw [evalStmt, evalStmt]

/-- When `ss` contains no `.placeholder`, `evalStmtList` is independent of `innerBody`. -/
theorem evalStmtList_innerBody_irrelevant
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (ib₁ ib₂ : Option (List SolStmt)) :
    ∀ (st : SolState) (ss : List SolStmt),
      stmtListHasPlaceholder ss = false →
      evalStmtList fuel c oracle assumed ib₁ st ss = evalStmtList fuel c oracle assumed ib₂ st ss
  | _, [], _ => by simp
  | st, s :: rest, h => by
      simp only [stmtListHasPlaceholder_cons, Bool.or_eq_false_iff] at h
      rw [evalStmtList_cons, evalStmtList_cons,
        evalStmt_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ st s h.1]
      cases evalStmt fuel c oracle assumed ib₂ st s with
      | cont st1 => exact evalStmtList_innerBody_irrelevant fuel c oracle assumed ib₁ ib₂ st1 rest h.2
      | ret _ _ | rev _ _ | outOfFuel => rfl
end

/-! ### Fuel Monotonicity of `SolAST` Evaluators -/

private theorem toOne_ne_outOfFuel {out : ExprOutcome} (h : out.toOne ≠ .outOfFuel) :
    out ≠ .outOfFuel := by
  intro hEq; subst hEq; exact h rfl

mutual
private theorem evalExpr_fuel_mono_step
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂)
    (hCall : ∀ f₁ f₂ st callee argWords retTys,
      fuel₁ = f₁ + 1 → fuel₂ = f₂ + 1 →
      evalInternalCall f₁ c oracle assumed st callee argWords retTys ≠ .outOfFuel →
      evalInternalCall f₂ c oracle assumed st callee argWords retTys =
        evalInternalCall f₁ c oracle assumed st callee argWords retTys) :
    ∀ (st : SolState) (e : SolExpr),
      evalExpr fuel₁ c oracle assumed st e ≠ .outOfFuel →
      evalExpr fuel₂ c oracle assumed st e = evalExpr fuel₁ c oracle assumed st e
  | _, .lit _ _, _ | _, .var _ _, _ | _, .immutable _ _, _ | _, .env _, _
  | _, .erc7201Root _ _, _ | _, .topSlot _ _, _ => by
      rw [evalExpr, evalExpr]
  | st, .mapIndex base key _ _, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hB : (evalExpr fuel₁ c oracle assumed st base).toOne with
      | outOfFuel => rw [hB] at hOk; exact absurd rfl hOk
      | rev bytes cp =>
          have hEqB := evalExpr_fuel_mono_step hLe hCall st base (by intro h0; rw [h0] at hB; cases hB)
          rw [hEqB, hB]
      | ok slotWord st1 =>
          have hEqB := evalExpr_fuel_mono_step hLe hCall st base (by intro h0; rw [h0] at hB; cases hB)
          rw [hB] at hOk
          rw [hEqB, hB]
          dsimp only at hOk ⊢
          cases hK : (evalExpr fuel₁ c oracle assumed st1 key).toOne with
          | outOfFuel => rw [hK] at hOk; exact absurd rfl hOk
          | rev _ _ | ok _ _ =>
              have hEqK := evalExpr_fuel_mono_step hLe hCall st1 key (by intro h0; rw [h0] at hK; cases hK)
              rw [hEqK, hK]
  | st, .structFieldSlot base off _, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hB : (evalExpr fuel₁ c oracle assumed st base).toOne with
      | outOfFuel => rw [hB] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqB := evalExpr_fuel_mono_step hLe hCall st base (by intro h0; rw [h0] at hB; cases hB)
          rw [hEqB, hB]
  | st, .storageRead slotE packed ty, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hB : (evalExpr fuel₁ c oracle assumed st slotE).toOne with
      | outOfFuel => rw [hB] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqB := evalExpr_fuel_mono_step hLe hCall st slotE (by intro h0; rw [h0] at hB; cases hB)
          rw [hEqB, hB]
  | st, .unOp op ty checked arg, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hA : (evalExpr fuel₁ c oracle assumed st arg).toOne with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := evalExpr_fuel_mono_step hLe hCall st arg (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | st, .binOp .logAnd _ _ lhs rhs, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hL : (evalExpr fuel₁ c oracle assumed st lhs).toOne with
      | outOfFuel => rw [hL] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hEqL, hL]
      | ok wL st1 =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hL] at hOk
          rw [hEqL, hL]
          dsimp only at hOk ⊢
          by_cases hz : wL.val = 0
          · rw [if_pos hz, if_pos hz]
          · rw [if_neg hz] at hOk
            rw [if_neg hz, if_neg hz]
            cases hR : (evalExpr fuel₁ c oracle assumed st1 rhs).toOne with
            | outOfFuel => rw [hR] at hOk; exact absurd rfl hOk
            | rev _ _ | ok _ _ =>
                have hEqR := evalExpr_fuel_mono_step hLe hCall st1 rhs (by intro h0; rw [h0] at hR; cases hR)
                rw [hEqR, hR]
  | st, .binOp .logOr _ _ lhs rhs, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hL : (evalExpr fuel₁ c oracle assumed st lhs).toOne with
      | outOfFuel => rw [hL] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hEqL, hL]
      | ok wL st1 =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hL] at hOk
          rw [hEqL, hL]
          dsimp only at hOk ⊢
          by_cases hnz : wL.val ≠ 0
          · rw [if_pos hnz, if_pos hnz]
          · rw [if_neg hnz] at hOk
            rw [if_neg hnz, if_neg hnz]
            cases hR : (evalExpr fuel₁ c oracle assumed st1 rhs).toOne with
            | outOfFuel => rw [hR] at hOk; exact absurd rfl hOk
            | rev _ _ | ok _ _ =>
                have hEqR := evalExpr_fuel_mono_step hLe hCall st1 rhs (by intro h0; rw [h0] at hR; cases hR)
                rw [hEqR, hR]
  | st, .binOp .add ty checked lhs rhs, hOk
  | st, .binOp .sub ty checked lhs rhs, hOk
  | st, .binOp .mul ty checked lhs rhs, hOk
  | st, .binOp .div ty checked lhs rhs, hOk
  | st, .binOp .mod ty checked lhs rhs, hOk
  | st, .binOp .exp ty checked lhs rhs, hOk
  | st, .binOp .bitAnd ty checked lhs rhs, hOk
  | st, .binOp .bitOr ty checked lhs rhs, hOk
  | st, .binOp .bitXor ty checked lhs rhs, hOk
  | st, .binOp .shl ty checked lhs rhs, hOk
  | st, .binOp .shr ty checked lhs rhs, hOk
  | st, .binOp .eq ty checked lhs rhs, hOk
  | st, .binOp .neq ty checked lhs rhs, hOk
  | st, .binOp .lt ty checked lhs rhs, hOk
  | st, .binOp .le ty checked lhs rhs, hOk
  | st, .binOp .gt ty checked lhs rhs, hOk
  | st, .binOp .ge ty checked lhs rhs, hOk => by
      simp only [evalExpr] at hOk ⊢
      cases hL : (evalExpr fuel₁ c oracle assumed st lhs).toOne with
      | outOfFuel => rw [hL] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hEqL, hL]
      | ok wL st1 =>
          have hEqL := evalExpr_fuel_mono_step hLe hCall st lhs (by intro h0; rw [h0] at hL; cases hL)
          rw [hL] at hOk
          rw [hEqL, hL]
          dsimp only at hOk ⊢
          cases hR : (evalExpr fuel₁ c oracle assumed st1 rhs).toOne with
          | outOfFuel => rw [hR] at hOk; exact absurd rfl hOk
          | rev _ _ | ok _ _ =>
              have hEqR := evalExpr_fuel_mono_step hLe hCall st1 rhs (by intro h0; rw [h0] at hR; cases hR)
              rw [hEqR, hR]
  | st, .cast fromTy toTy arg, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hA : (evalExpr fuel₁ c oracle assumed st arg).toOne with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := evalExpr_fuel_mono_step hLe hCall st arg (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | st, .cond condE thenE elseE, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hC : (evalExpr fuel₁ c oracle assumed st condE).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqC := evalExpr_fuel_mono_step hLe hCall st condE (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
      | ok wC st1 =>
          have hEqC := evalExpr_fuel_mono_step hLe hCall st condE (by intro h0; rw [h0] at hC; cases hC)
          rw [hC] at hOk
          rw [hEqC, hC]
          dsimp only at hOk ⊢
          by_cases hc : wC.val ≠ 0
          · rw [if_pos hc] at hOk
            rw [if_pos hc, if_pos hc]
            exact evalExpr_fuel_mono_step hLe hCall st1 thenE hOk
          · rw [if_neg hc] at hOk
            rw [if_neg hc, if_neg hc]
            exact evalExpr_fuel_mono_step hLe hCall st1 elseE hOk
  | st, .internalCall callee args retTys, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hArgs : evalExprList fuel₁ c oracle assumed st args with
      | outOfFuel => rw [hArgs] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqA := evalExprList_fuel_mono_step hLe hCall st args (by intro h0; rw [h0] at hArgs; cases hArgs)
          rw [hEqA, hArgs]
      | ok argWords stArgs =>
          have hEqA := evalExprList_fuel_mono_step hLe hCall st args (by intro h0; rw [h0] at hArgs; cases hArgs)
          rw [hArgs] at hOk
          rw [hEqA, hArgs]
          cases hf₁ : fuel₁ with
          | zero => rw [hf₁] at hOk; exact absurd rfl hOk
          | succ f₁ =>
              rw [hf₁] at hOk
              cases hf₂ : fuel₂ with
              | zero => omega
              | succ f₂ =>
                  exact hCall f₁ f₂ stArgs callee argWords retTys hf₁ hf₂ hOk
  | st, .assumedExpr tag args retTys, hOk => by
      rw [evalExpr] at hOk ⊢
      rw [evalExpr]
      cases hArgs : evalExprList fuel₁ c oracle assumed st args with
      | outOfFuel => rw [hArgs] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := evalExprList_fuel_mono_step hLe hCall st args (by intro h0; rw [h0] at hArgs; cases hArgs)
          rw [hEqA, hArgs]
termination_by _ e => sizeOf e
decreasing_by all_goals simp_wf; all_goals omega

private theorem evalExprList_fuel_mono_step
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂)
    (hCall : ∀ f₁ f₂ st callee argWords retTys,
      fuel₁ = f₁ + 1 → fuel₂ = f₂ + 1 →
      evalInternalCall f₁ c oracle assumed st callee argWords retTys ≠ .outOfFuel →
      evalInternalCall f₂ c oracle assumed st callee argWords retTys =
        evalInternalCall f₁ c oracle assumed st callee argWords retTys) :
    ∀ (st : SolState) (es : List SolExpr),
      evalExprList fuel₁ c oracle assumed st es ≠ .outOfFuel →
      evalExprList fuel₂ c oracle assumed st es = evalExprList fuel₁ c oracle assumed st es
  | _, [], _ => by simp
  | st, e :: rest, hOk => by
      rw [evalExprList_cons] at hOk ⊢
      rw [evalExprList_cons]
      cases hE : (evalExpr fuel₁ c oracle assumed st e).toOne with
      | outOfFuel => rw [hE] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqE := evalExpr_fuel_mono_step hLe hCall st e (by intro h0; rw [h0] at hE; cases hE)
          rw [hEqE, hE]
      | ok w st1 =>
          have hEqE := evalExpr_fuel_mono_step hLe hCall st e (by intro h0; rw [h0] at hE; cases hE)
          rw [hE] at hOk
          rw [hEqE, hE]
          dsimp only at hOk ⊢
          cases hR : evalExprList fuel₁ c oracle assumed st1 rest with
          | outOfFuel => rw [hR] at hOk; exact absurd rfl hOk
          | rev _ _ | ok _ _ =>
              have hEqR := evalExprList_fuel_mono_step hLe hCall st1 rest (by intro h0; rw [h0] at hR; cases hR)
              rw [hEqR, hR]
termination_by _ es => sizeOf es
decreasing_by all_goals simp_wf; all_goals omega
end

mutual
private theorem evalStmt_fuel_mono_step
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂)
    (hExpr : ∀ st e, evalExpr fuel₁ c oracle assumed st e ≠ .outOfFuel →
      evalExpr fuel₂ c oracle assumed st e = evalExpr fuel₁ c oracle assumed st e)
    (hExprList : ∀ st es, evalExprList fuel₁ c oracle assumed st es ≠ .outOfFuel →
      evalExprList fuel₂ c oracle assumed st es = evalExprList fuel₁ c oracle assumed st es)
    (hPh : ∀ f₁ f₂ st body,
      fuel₁ = f₁ + 1 → fuel₂ = f₂ + 1 →
      evalStmtList f₁ c oracle assumed none st body ≠ .outOfFuel →
      evalStmtList f₂ c oracle assumed none st body =
        evalStmtList f₁ c oracle assumed none st body) :
    ∀ (ib : Option (List SolStmt)) (st : SolState) (s : SolStmt),
      evalStmt fuel₁ c oracle assumed ib st s ≠ .outOfFuel →
      evalStmt fuel₂ c oracle assumed ib st s = evalStmt fuel₁ c oracle assumed ib st s
  | _, _, .skip, _ => by rw [evalStmt, evalStmt]
  | ib, st, .block ss, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      exact evalStmtList_fuel_mono_step hLe hExpr hExprList hPh ib st ss hOk
  | ib, st, .uncheckedBlock ss, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hB : evalStmtList fuel₁ c oracle assumed ib { st with inUnchecked := true } ss with
      | outOfFuel => rw [hB] at hOk; exact absurd rfl hOk
      | cont _ | ret _ _ | rev _ _ =>
          have hEq := evalStmtList_fuel_mono_step hLe hExpr hExprList hPh ib
            { st with inUnchecked := true } ss (by intro h0; rw [h0] at hB; cases hB)
          rw [hEq, hB]
  | _, _, .declLocal _ _ none, _ => by rw [evalStmt, evalStmt]
  | ib, st, .declLocal name ty (some initE), hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hE : (evalExpr fuel₁ c oracle assumed st initE).toOne with
      | outOfFuel => rw [hE] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEq := hExpr st initE (by intro h0; rw [h0] at hE; cases hE)
          rw [hEq, hE]
  | ib, st, .assignLocal name ty rhs, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hE : (evalExpr fuel₁ c oracle assumed st rhs).toOne with
      | outOfFuel => rw [hE] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEq := hExpr st rhs (by intro h0; rw [h0] at hE; cases hE)
          rw [hEq, hE]
  | ib, st, .assignTuple names rhs, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hE : evalExpr fuel₁ c oracle assumed st rhs with
      | outOfFuel => rw [hE] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEq := hExpr st rhs (by intro h0; rw [h0] at hE; cases hE)
          rw [hEq, hE]
  | ib, st, .storageWrite slotE packed ty rhs, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hS : (evalExpr fuel₁ c oracle assumed st rhs).toOne with
      | outOfFuel => rw [hS] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqS := hExpr st rhs (by intro h0; rw [h0] at hS; cases hS)
          rw [hEqS, hS]
      | ok valW st1 =>
          have hEqS := hExpr st rhs (by intro h0; rw [h0] at hS; cases hS)
          rw [hS] at hOk
          rw [hEqS, hS]
          dsimp only at hOk ⊢
          cases hR : (evalExpr fuel₁ c oracle assumed st1 slotE).toOne with
          | outOfFuel => rw [hR] at hOk; exact absurd rfl hOk
          | rev _ _ | ok _ _ =>
              have hEqR := hExpr st1 slotE (by intro h0; rw [h0] at hR; cases hR)
              rw [hEqR, hR]
  | ib, st, .ifStmt cond thenBr elseBr, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hC : (evalExpr fuel₁ c oracle assumed st cond).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
      | ok condW st1 =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hC] at hOk
          rw [hEqC, hC]
          dsimp only at hOk ⊢
          by_cases hc : condW.val ≠ 0
          · rw [if_pos hc] at hOk
            rw [if_pos hc, if_pos hc]
            exact evalStmtList_fuel_mono_step hLe hExpr hExprList hPh ib st1 thenBr hOk
          · rw [if_neg hc] at hOk
            rw [if_neg hc, if_neg hc]
            exact evalStmtList_fuel_mono_step hLe hExpr hExprList hPh ib st1 elseBr hOk
  | ib, st, .reqString cond msg, hOk | ib, st, .reqEmpty cond, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hC : (evalExpr fuel₁ c oracle assumed st cond).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
  | ib, st, .reqError cond errName args, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hC : (evalExpr fuel₁ c oracle assumed st cond).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
      | ok condW st1 =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hC] at hOk
          rw [hEqC, hC]
          dsimp only at hOk ⊢
          cases hA : evalExprList fuel₁ c oracle assumed st1 args with
          | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
          | rev _ _ | ok _ _ =>
              have hEqA := hExprList st1 args (by intro h0; rw [h0] at hA; cases hA)
              rw [hEqA, hA]
  | ib, st, .revertError errName args, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hA : evalExprList fuel₁ c oracle assumed st args with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := hExprList st args (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | ib, st, .assertStmt cond, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hC : (evalExpr fuel₁ c oracle assumed st cond).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqC := hExpr st cond (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
  | ib, st, .emitEvent evName args, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hA : evalExprList fuel₁ c oracle assumed st args with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := hExprList st args (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | ib, st, .exprStmt e, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hE : evalExpr fuel₁ c oracle assumed st e with
      | outOfFuel => rw [hE] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEq := hExpr st e (by intro h0; rw [h0] at hE; cases hE)
          rw [hEq, hE]
  | ib, st, .returnStmts vals, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hA : evalExprList fuel₁ c oracle assumed st vals with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := hExprList st vals (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | ib, st, .placeholder, hOk => by
      rw [evalStmt.eq_def] at hOk
      rw [evalStmt.eq_def, evalStmt.eq_def]
      try dsimp only at hOk ⊢
      cases ib with
      | none => rfl
      | some body =>
          try dsimp only at hOk ⊢
          cases hf₁ : fuel₁ with
          | zero =>
              rw [hf₁] at hOk
              exact absurd rfl hOk
          | succ f₁ =>
              rw [hf₁] at hOk
              cases hf₂ : fuel₂ with
              | zero => omega
              | succ f₂ =>
                  try dsimp only at hOk ⊢
                  exact hPh f₁ f₂ st body hf₁ hf₂ hOk
  | ib, st, .assumedStmt tag args outLocals, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hA : evalExprList fuel₁ c oracle assumed st args with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := hExprList st args (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
  | ib, st, .extCall outs spec target args, hOk => by
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hA : evalExprList fuel₁ c oracle assumed st (target :: args) with
      | outOfFuel => rw [hA] at hOk; exact absurd rfl hOk
      | rev _ _ | ok _ _ =>
          have hEqA := hExprList st (target :: args) (by intro h0; rw [h0] at hA; cases hA)
          rw [hEqA, hA]
termination_by _ _ s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

private theorem evalStmtList_fuel_mono_step
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂)
    (hExpr : ∀ st e, evalExpr fuel₁ c oracle assumed st e ≠ .outOfFuel →
      evalExpr fuel₂ c oracle assumed st e = evalExpr fuel₁ c oracle assumed st e)
    (hExprList : ∀ st es, evalExprList fuel₁ c oracle assumed st es ≠ .outOfFuel →
      evalExprList fuel₂ c oracle assumed st es = evalExprList fuel₁ c oracle assumed st es)
    (hPh : ∀ f₁ f₂ st body,
      fuel₁ = f₁ + 1 → fuel₂ = f₂ + 1 →
      evalStmtList f₁ c oracle assumed none st body ≠ .outOfFuel →
      evalStmtList f₂ c oracle assumed none st body =
        evalStmtList f₁ c oracle assumed none st body) :
    ∀ (ib : Option (List SolStmt)) (st : SolState) (ss : List SolStmt),
      evalStmtList fuel₁ c oracle assumed ib st ss ≠ .outOfFuel →
      evalStmtList fuel₂ c oracle assumed ib st ss = evalStmtList fuel₁ c oracle assumed ib st ss
  | _, _, [], _ => by simp
  | ib, st, s :: rest, hOk => by
      rw [evalStmtList_cons] at hOk ⊢
      rw [evalStmtList_cons]
      cases hS : evalStmt fuel₁ c oracle assumed ib st s with
      | outOfFuel => rw [hS] at hOk; exact absurd rfl hOk
      | ret _ _ | rev _ _ =>
          have hEqS := evalStmt_fuel_mono_step hLe hExpr hExprList hPh ib st s
            (by intro h0; rw [h0] at hS; cases hS)
          rw [hEqS, hS]
      | cont st1 =>
          have hEqS := evalStmt_fuel_mono_step hLe hExpr hExprList hPh ib st s
            (by intro h0; rw [h0] at hS; cases hS)
          rw [hS] at hOk
          rw [hEqS, hS]
          exact evalStmtList_fuel_mono_step hLe hExpr hExprList hPh ib st1 rest hOk
termination_by _ _ ss => sizeOf ss
decreasing_by all_goals simp_wf; all_goals omega
end

private theorem evalAll_fuel_mono (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics) :
    ∀ (fuel₁ fuel₂ : Nat), fuel₁ ≤ fuel₂ →
      (∀ st e, evalExpr fuel₁ c oracle assumed st e ≠ .outOfFuel →
        evalExpr fuel₂ c oracle assumed st e = evalExpr fuel₁ c oracle assumed st e) ∧
      (∀ st es, evalExprList fuel₁ c oracle assumed st es ≠ .outOfFuel →
        evalExprList fuel₂ c oracle assumed st es = evalExprList fuel₁ c oracle assumed st es) ∧
      (∀ ib st s, evalStmt fuel₁ c oracle assumed ib st s ≠ .outOfFuel →
        evalStmt fuel₂ c oracle assumed ib st s = evalStmt fuel₁ c oracle assumed ib st s) ∧
      (∀ ib st ss, evalStmtList fuel₁ c oracle assumed ib st ss ≠ .outOfFuel →
        evalStmtList fuel₂ c oracle assumed ib st ss = evalStmtList fuel₁ c oracle assumed ib st ss) ∧
      (∀ st callee argWords retTys,
        evalInternalCall fuel₁ c oracle assumed st callee argWords retTys ≠ .outOfFuel →
        evalInternalCall fuel₂ c oracle assumed st callee argWords retTys =
          evalInternalCall fuel₁ c oracle assumed st callee argWords retTys)
  | 0, fuel₂, hLe => by
      have hCallVac : ∀ f₁ f₂ st callee argWords retTys,
          0 = f₁ + 1 → fuel₂ = f₂ + 1 →
          evalInternalCall f₁ c oracle assumed st callee argWords retTys ≠ .outOfFuel →
          evalInternalCall f₂ c oracle assumed st callee argWords retTys =
            evalInternalCall f₁ c oracle assumed st callee argWords retTys := by
        intro _ _ _ _ _ _ h0; cases h0
      have hPhVac : ∀ f₁ f₂ st body,
          0 = f₁ + 1 → fuel₂ = f₂ + 1 →
          evalStmtList f₁ c oracle assumed none st body ≠ .outOfFuel →
          evalStmtList f₂ c oracle assumed none st body =
            evalStmtList f₁ c oracle assumed none st body := by
        intro _ _ _ _ h0; cases h0
      have hE := fun st e hOk => evalExpr_fuel_mono_step hLe hCallVac st e hOk
      have hEL := fun st es hOk => evalExprList_fuel_mono_step hLe hCallVac st es hOk
      have hS := fun ib st s hOk => evalStmt_fuel_mono_step hLe hE hEL hPhVac ib st s hOk
      have hSL := fun ib st ss hOk => evalStmtList_fuel_mono_step hLe hE hEL hPhVac ib st ss hOk
      refine ⟨hE, hEL, hS, hSL, ?_⟩
      intro st callee argWords retTys hOk
      rw [evalInternalCall] at hOk ⊢
      rw [evalInternalCall]
      cases hFn : c.findFn? callee with
      | none => rfl
      | some fn =>
          rw [hFn] at hOk
          dsimp only at hOk ⊢
          by_cases hAr : (argWords.length != fn.params.length || fn.returns.length != retTys.length) = true
          · rw [if_pos hAr, if_pos hAr]
          · rw [if_neg hAr] at hOk
            rw [if_neg hAr, if_neg hAr]
            cases hPrep : prepareModifiedBody c fn.modifiers fn.body with
            | none => rfl
            | some pair =>
                rcases pair with ⟨outerStmts, innerBody?⟩
                rw [hPrep] at hOk
                try dsimp only at hOk ⊢
                cases hRun : evalStmtList 0 c oracle assumed innerBody? _ outerStmts with
                | outOfFuel => rw [hRun] at hOk; exact absurd rfl hOk
                | cont _ | ret _ _ | rev _ _ =>
                    have hEq := hSL innerBody? _ outerStmts (by intro h0; rw [h0] at hRun; cases hRun)
                    rw [hEq, hRun]
  | f₁ + 1, fuel₂, hLe => by
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
          have ih := evalAll_fuel_mono c oracle assumed f₁ f₂ (Nat.le_of_succ_le_succ hLe)
          have hCallIH : ∀ f₁' f₂' st callee argWords retTys,
              f₁ + 1 = f₁' + 1 → f₂ + 1 = f₂' + 1 →
              evalInternalCall f₁' c oracle assumed st callee argWords retTys ≠ .outOfFuel →
              evalInternalCall f₂' c oracle assumed st callee argWords retTys =
                evalInternalCall f₁' c oracle assumed st callee argWords retTys := by
            intro f₁' f₂' st callee argWords retTys he1 he2 hOk
            cases Nat.succ.inj he1
            cases Nat.succ.inj he2
            exact ih.2.2.2.2 st callee argWords retTys hOk
          have hPhIH : ∀ f₁' f₂' st body,
              f₁ + 1 = f₁' + 1 → f₂ + 1 = f₂' + 1 →
              evalStmtList f₁' c oracle assumed none st body ≠ .outOfFuel →
              evalStmtList f₂' c oracle assumed none st body =
                evalStmtList f₁' c oracle assumed none st body := by
            intro f₁' f₂' st body he1 he2 hOk
            cases Nat.succ.inj he1
            cases Nat.succ.inj he2
            exact ih.2.2.2.1 none st body hOk
          have hE := fun st e hOk => evalExpr_fuel_mono_step hLe hCallIH st e hOk
          have hEL := fun st es hOk => evalExprList_fuel_mono_step hLe hCallIH st es hOk
          have hS := fun ib st s hOk => evalStmt_fuel_mono_step hLe hE hEL hPhIH ib st s hOk
          have hSL := fun ib st ss hOk => evalStmtList_fuel_mono_step hLe hE hEL hPhIH ib st ss hOk
          refine ⟨hE, hEL, hS, hSL, ?_⟩
          intro st callee argWords retTys hOk
          rw [evalInternalCall] at hOk ⊢
          rw [evalInternalCall]
          cases hFn : c.findFn? callee with
          | none => rfl
          | some fn =>
              rw [hFn] at hOk
              dsimp only at hOk ⊢
              by_cases hAr : (argWords.length != fn.params.length || fn.returns.length != retTys.length) = true
              · rw [if_pos hAr, if_pos hAr]
              · rw [if_neg hAr] at hOk
                rw [if_neg hAr, if_neg hAr]
                cases hPrep : prepareModifiedBody c fn.modifiers fn.body with
                | none => rfl
                | some pair =>
                    rcases pair with ⟨outerStmts, innerBody?⟩
                    rw [hPrep] at hOk
                    try dsimp only at hOk ⊢
                    cases hRun : evalStmtList (f₁ + 1) c oracle assumed innerBody? _ outerStmts with
                    | outOfFuel => rw [hRun] at hOk; exact absurd rfl hOk
                    | cont _ | ret _ _ | rev _ _ =>
                        have hEq := hSL innerBody? _ outerStmts (by intro h0; rw [h0] at hRun; cases hRun)
                        rw [hEq, hRun]

theorem evalExpr_fuel_mono
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂) (st : SolState) (e : SolExpr)
    (hOk : evalExpr fuel₁ c oracle assumed st e ≠ .outOfFuel) :
    evalExpr fuel₂ c oracle assumed st e = evalExpr fuel₁ c oracle assumed st e :=
  (evalAll_fuel_mono c oracle assumed fuel₁ fuel₂ hLe).1 st e hOk

theorem evalExprList_fuel_mono
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂) (st : SolState) (es : List SolExpr)
    (hOk : evalExprList fuel₁ c oracle assumed st es ≠ .outOfFuel) :
    evalExprList fuel₂ c oracle assumed st es = evalExprList fuel₁ c oracle assumed st es :=
  (evalAll_fuel_mono c oracle assumed fuel₁ fuel₂ hLe).2.1 st es hOk

theorem evalStmt_fuel_mono
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂) (ib : Option (List SolStmt)) (st : SolState) (s : SolStmt)
    (hOk : evalStmt fuel₁ c oracle assumed ib st s ≠ .outOfFuel) :
    evalStmt fuel₂ c oracle assumed ib st s = evalStmt fuel₁ c oracle assumed ib st s :=
  (evalAll_fuel_mono c oracle assumed fuel₁ fuel₂ hLe).2.2.1 ib st s hOk

theorem evalStmtList_fuel_mono
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂) (ib : Option (List SolStmt)) (st : SolState) (ss : List SolStmt)
    (hOk : evalStmtList fuel₁ c oracle assumed ib st ss ≠ .outOfFuel) :
    evalStmtList fuel₂ c oracle assumed ib st ss = evalStmtList fuel₁ c oracle assumed ib st ss :=
  (evalAll_fuel_mono c oracle assumed fuel₁ fuel₂ hLe).2.2.2.1 ib st ss hOk

theorem evalInternalCall_fuel_mono
    {fuel₁ fuel₂ : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hLe : fuel₁ ≤ fuel₂) (st : SolState) (callee : String) (argWords : List Word) (retTys : List SolType)
    (hOk : evalInternalCall fuel₁ c oracle assumed st callee argWords retTys ≠ .outOfFuel) :
    evalInternalCall fuel₂ c oracle assumed st callee argWords retTys =
      evalInternalCall fuel₁ c oracle assumed st callee argWords retTys :=
  (evalAll_fuel_mono c oracle assumed fuel₁ fuel₂ hLe).2.2.2.2 st callee argWords retTys hOk

/-! ### `substPlaceholder_sound` and Compositional Modifier Theorems -/

mutual
/-- Statement-level `substPlaceholder` soundness:
    Evaluating `modStmt` at `fuel + 1` with `innerBody = some inner` (consuming 1 unit of fuel
    at `.placeholder`) yields the exact same `SolOutcome` as evaluating
    `substPlaceholder inner modStmt` at `fuel` with `innerBody = none`, whenever `inner`
    contains no `.placeholder` and `substPlaceholder inner modStmt` does not run out of fuel. -/
theorem substPlaceholder_stmt_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inner : List SolStmt} (hInner : stmtListHasPlaceholder inner = false) :
    ∀ (st : SolState) (s : SolStmt),
      evalStmt fuel c oracle assumed none st (substPlaceholder inner s) ≠ .outOfFuel →
      evalStmt (fuel + 1) c oracle assumed (some inner) st s =
        evalStmt fuel c oracle assumed none st (substPlaceholder inner s)
  | st, .placeholder => by
      intro _
      simp only [substPlaceholder]
      rw [evalStmt, evalStmt]
  | st, .block ss => by
      intro hOk
      simp only [substPlaceholder] at hOk ⊢
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      exact substPlaceholder_sound hInner st ss hOk
  | st, .uncheckedBlock ss => by
      intro hOk
      simp only [substPlaceholder] at hOk ⊢
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hB : evalStmtList fuel c oracle assumed none { st with inUnchecked := true }
          (substPlaceholderList inner ss) with
      | outOfFuel => rw [hB] at hOk; exact absurd rfl hOk
      | cont _ | ret _ _ | rev _ _ =>
          have hEq := substPlaceholder_sound hInner { st with inUnchecked := true } ss
            (by intro h0; rw [h0] at hB; cases hB)
          rw [hEq, hB]
  | st, .ifStmt cond t e => by
      intro hOk
      simp only [substPlaceholder] at hOk ⊢
      rw [evalStmt] at hOk ⊢
      rw [evalStmt]
      cases hC : (evalExpr fuel c oracle assumed st cond).toOne with
      | outOfFuel => rw [hC] at hOk; exact absurd rfl hOk
      | rev _ _ =>
          have hEqC := evalExpr_fuel_mono (Nat.le_succ fuel) st cond
            (by intro h0; rw [h0] at hC; cases hC)
          rw [hEqC, hC]
      | ok condW st1 =>
          have hEqC := evalExpr_fuel_mono (Nat.le_succ fuel) st cond
            (by intro h0; rw [h0] at hC; cases hC)
          rw [hC] at hOk
          rw [hEqC, hC]
          dsimp only at hOk ⊢
          by_cases hc : condW.val ≠ 0
          · rw [if_pos hc] at hOk
            rw [if_pos hc, if_pos hc]
            exact substPlaceholder_sound hInner st1 t hOk
          · rw [if_neg hc] at hOk
            rw [if_neg hc, if_neg hc]
            exact substPlaceholder_sound hInner st1 e hOk
  | st, .skip => fun hOk => by
      have hNoPh : stmtHasPlaceholder .skip = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .declLocal name ty init => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.declLocal name ty init) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .assignLocal name ty rhs => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.assignLocal name ty rhs) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .assignTuple names rhs => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.assignTuple names rhs) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .storageWrite slotE packed ty rhs => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.storageWrite slotE packed ty rhs) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .reqEmpty cond => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.reqEmpty cond) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .reqString cond msg => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.reqString cond msg) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .reqError cond errName args => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.reqError cond errName args) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .revertError errName args => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.revertError errName args) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .assertStmt cond => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.assertStmt cond) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .emitEvent evName args => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.emitEvent evName args) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .exprStmt e => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.exprStmt e) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .returnStmts vals => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.returnStmts vals) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .assumedStmt tag args outLocals => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.assumedStmt tag args outLocals) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
  | st, .extCall outs spec target args => fun hOk => by
      have hNoPh : stmtHasPlaceholder (.extCall outs spec target args) = false := rfl
      rw [substPlaceholder_eq_self_of_no_placeholder inner _ hNoPh] at hOk ⊢
      rw [evalStmt_innerBody_irrelevant (fuel + 1) c oracle assumed (some inner) none st _ hNoPh]
      exact evalStmt_fuel_mono (Nat.le_succ fuel) none st _ hOk
termination_by _ s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

/-- Statement-list `substPlaceholderList` soundness (`substPlaceholder_sound`):
    Evaluating `modBody` at `fuel + 1` with `innerBody = some inner` produces the exact same
    `SolOutcome` as evaluating `substPlaceholderList inner modBody` at `fuel` with
    `innerBody = none`, whenever `inner` contains no `.placeholder` and the spliced body
    does not run out of fuel. -/
theorem substPlaceholder_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inner : List SolStmt} (hInner : stmtListHasPlaceholder inner = false) :
    ∀ (st : SolState) (modBody : List SolStmt),
      evalStmtList fuel c oracle assumed none st (substPlaceholderList inner modBody) ≠ .outOfFuel →
      evalStmtList (fuel + 1) c oracle assumed (some inner) st modBody =
        evalStmtList fuel c oracle assumed none st (substPlaceholderList inner modBody)
  | _, [] => fun _ => by simp [substPlaceholderList]
  | st, s :: rest => fun hOk => by
      simp only [substPlaceholderList, evalStmtList_cons] at hOk ⊢
      cases hS : evalStmt fuel c oracle assumed none st (substPlaceholder inner s) with
      | outOfFuel => rw [hS] at hOk; exact absurd rfl hOk
      | ret _ _ | rev _ _ =>
          have hEqS := substPlaceholder_stmt_sound hInner st s (by intro h0; rw [h0] at hS; cases hS)
          rw [hEqS, hS]
      | cont st1 =>
          have hEqS := substPlaceholder_stmt_sound hInner st s (by intro h0; rw [h0] at hS; cases hS)
          rw [hS] at hOk
          rw [hEqS, hS]
          exact substPlaceholder_sound hInner st1 rest hOk
termination_by _ modBody => sizeOf modBody
decreasing_by all_goals simp_wf; all_goals omega
end

/-- Full `evalStmtList` concatenation rule across all four `SolOutcome` constructors. -/
@[simp] theorem evalStmtList_append
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (s1 s2 : List SolStmt) :
    evalStmtList fuel c oracle assumed innerBody st (s1 ++ s2) =
      match evalStmtList fuel c oracle assumed innerBody st s1 with
      | .cont st1 => evalStmtList fuel c oracle assumed innerBody st1 s2
      | .ret vals st1 => .ret vals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  induction s1 generalizing st with
  | nil => simp
  | cons s rest ih =>
      rw [List.cons_append, evalStmtList_cons, evalStmtList_cons]
      cases evalStmt fuel c oracle assumed innerBody st s with
      | cont st1 => exact ih st1
      | ret _ _ | rev _ _ | outOfFuel => rfl

/-- Compositional sequencing theorem for `evalStmtList` vs `Denote.execStmtList`. -/
theorem evalStmtList_seq_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {contractAddr : Address} {localMapMid localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {s1 s2 : List SolStmt} {v1 v2 : List Stmt}
    (h1 : SolOutcomeRefinesStmtOutcome contractAddr localMapMid errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState s1)
      (Denote.execStmtList oracle fields dState v1))
    (h2 : ∀ sMid dMid,
      SolStateRefinesDenote localMapMid errs sMid dMid initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
        (evalStmtList fuel c oracle assumed innerBody sMid s2)
        (Denote.execStmtList oracle fields dMid v2)) :
    SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState (s1 ++ s2))
      (Denote.execStmtList oracle fields dState (v1 ++ v2)) := by
  rw [evalStmtList_append, execStmtList_append]
  cases hS1 : evalStmtList fuel c oracle assumed innerBody sState s1 with
  | cont sMid =>
      rw [hS1] at h1
      rcases h1 with ⟨dMid, hD1, hRefMid⟩
      rw [hD1]
      exact h2 sMid dMid hRefMid
  | ret vals sMid =>
      rw [hS1] at h1
      rcases h1 with ⟨dMid, hExit, hWorld, hTx⟩
      rcases hExit with ⟨wWord, hVals, hD1⟩ | ⟨hD1, hStop⟩
      · rw [hD1]
        exact ⟨dMid, Or.inl ⟨wWord, hVals, rfl⟩, hWorld, hTx⟩
      · rw [hD1]
        exact ⟨dMid, Or.inr ⟨rfl, hStop⟩, hWorld, hTx⟩
  | rev bytes cp =>
      rw [hS1] at h1
      rcases h1 with ⟨hD1, hSnap⟩
      rw [hD1]
      exact ⟨rfl, hSnap⟩
  | outOfFuel =>
      rw [hS1] at h1
      exact False.elim h1

/-- Single-modifier linear `.placeholder` wrapping theorem (`modifier_single_wrap_refines`):
    If a modifier body splits as `modPrefix ++ [.placeholder] ++ modSuffix` with no
    `.placeholder` in `modPrefix` or `modSuffix`, and `modPrefix`, `innerBody` (at `fuel`),
    and `modSuffix` refine `vPrefix`, `vInner`, and `vSuffix` respectively (with early `.ret`
    and `.rev` handled automatically by `SolOutcomeRefinesStmtOutcome`), then
    `evalStmtList (fuel + 1) ... (some innerBody) sState (modPrefix ++ [.placeholder] ++ modSuffix)`
    refines `execStmtList oracle fields dState (vPrefix ++ vInner ++ vSuffix)`. -/
theorem modifier_single_wrap_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {contractAddr : Address}
    {localMapMid1 localMapMid2 localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {modPrefix innerBody modSuffix : List SolStmt}
    {vPrefix vInner vSuffix : List Stmt}
    (hNoPhPre : stmtListHasPlaceholder modPrefix = false)
    (hNoPhSuf : stmtListHasPlaceholder modSuffix = false)
    (hPre : SolOutcomeRefinesStmtOutcome contractAddr localMapMid1 errs initialWorld
      (evalStmtList (fuel + 1) c oracle assumed none sState modPrefix)
      (Denote.execStmtList oracle fields dState vPrefix))
    (hInner : ∀ sMid1 dMid1,
      SolStateRefinesDenote localMapMid1 errs sMid1 dMid1 initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapMid2 errs initialWorld
        (evalStmtList fuel c oracle assumed none sMid1 innerBody)
        (Denote.execStmtList oracle fields dMid1 vInner))
    (hSuf : ∀ sMid2 dMid2,
      SolStateRefinesDenote localMapMid2 errs sMid2 dMid2 initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
        (evalStmtList (fuel + 1) c oracle assumed none sMid2 modSuffix)
        (Denote.execStmtList oracle fields dMid2 vSuffix)) :
    SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
      (evalStmtList (fuel + 1) c oracle assumed (some innerBody) sState
        (modPrefix ++ [.placeholder] ++ modSuffix))
      (Denote.execStmtList oracle fields dState (vPrefix ++ vInner ++ vSuffix)) := by
  rw [List.append_assoc, List.append_assoc]
  refine evalStmtList_seq_refines (localMapMid := localMapMid1) ?_ ?_
  · rw [evalStmtList_innerBody_irrelevant (fuel + 1) c oracle assumed (some innerBody) none
      sState modPrefix hNoPhPre]
    exact hPre
  · intro sMid1 dMid1 hRef1
    refine evalStmtList_seq_refines (localMapMid := localMapMid2) ?_ ?_
    · simp only [evalStmtList_cons, evalStmtList_nil]
      have hPhStep : evalStmt (fuel + 1) c oracle assumed (some innerBody) sMid1 .placeholder =
          evalStmtList fuel c oracle assumed none sMid1 innerBody := by
        rw [evalStmt]
      rw [hPhStep]
      have hIn := hInner sMid1 dMid1 hRef1
      cases hRun : evalStmtList fuel c oracle assumed none sMid1 innerBody with
      | cont sMid2 => rw [hRun] at hIn; exact hIn
      | ret _ _ => rw [hRun] at hIn; exact hIn
      | rev _ _ => rw [hRun] at hIn; exact hIn
      | outOfFuel => rw [hRun] at hIn; exact False.elim hIn
    · intro sMid2 dMid2 hRef2
      rw [evalStmtList_innerBody_irrelevant (fuel + 1) c oracle assumed (some innerBody) none
        sMid2 modSuffix hNoPhSuf]
      exact hSuf sMid2 dMid2 hRef2

/-- Guarded-placeholder modifier theorem (`modifier_guarded_placeholder_refines`):
    Handles modifiers where `.placeholder` sits inside an `ifStmt` branch (such as
    `if (cond) { thenPrefix ++ [.placeholder] ++ thenSuffix } else { elseBr }`). -/
theorem modifier_guarded_placeholder_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {contractAddr : Address}
    {localMapCond localMapMid1 localMapMid2 localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {cond : SolExpr} {vCond : Expr}
    {thenPrefix innerBody thenSuffix elseBr : List SolStmt}
    {vThenPrefix vInner vThenSuffix vElse : List Stmt}
    (hNoPhPre : stmtListHasPlaceholder thenPrefix = false)
    (hNoPhSuf : stmtListHasPlaceholder thenSuffix = false)
    (hCond :
      match (evalExpr (fuel + 1) c oracle assumed sState cond).toOne with
      | .ok condWord sCond =>
          ∃ vCondVal,
            Denote.evalExpr oracle fields dState vCond = some vCondVal ∧
            ((condWord.val ≠ 0 ↔ vCondVal ≠ 0)) ∧
            SolStateRefinesDenote localMapCond errs sCond dState initialWorld
      | .rev _ _ => False
      | .outOfFuel => False)
    (hThenPre : ∀ sCond,
      SolStateRefinesDenote localMapCond errs sCond dState initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapMid1 errs initialWorld
        (evalStmtList (fuel + 1) c oracle assumed none sCond thenPrefix)
        (Denote.execStmtList oracle fields dState vThenPrefix))
    (hInner : ∀ sMid1 dMid1,
      SolStateRefinesDenote localMapMid1 errs sMid1 dMid1 initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapMid2 errs initialWorld
        (evalStmtList fuel c oracle assumed none sMid1 innerBody)
        (Denote.execStmtList oracle fields dMid1 vInner))
    (hThenSuf : ∀ sMid2 dMid2,
      SolStateRefinesDenote localMapMid2 errs sMid2 dMid2 initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
        (evalStmtList (fuel + 1) c oracle assumed none sMid2 thenSuffix)
        (Denote.execStmtList oracle fields dMid2 vThenSuffix))
    (hElse : ∀ sCond,
      SolStateRefinesDenote localMapCond errs sCond dState initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
        (evalStmtList (fuel + 1) c oracle assumed (some innerBody) sCond elseBr)
        (Denote.execStmtList oracle fields dState vElse)) :
    SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
      (evalStmt (fuel + 1) c oracle assumed (some innerBody) sState
        (.ifStmt cond (thenPrefix ++ [.placeholder] ++ thenSuffix) elseBr))
      (Denote.execStmt oracle fields dState
        (.ite vCond (vThenPrefix ++ vInner ++ vThenSuffix) vElse)) := by
  rw [evalStmt_ifStmt, Denote.execStmt]
  cases hC : (evalExpr (fuel + 1) c oracle assumed sState cond).toOne with
  | rev _ _ => rw [hC] at hCond; exact False.elim hCond
  | outOfFuel => rw [hC] at hCond; exact False.elim hCond
  | ok condW sCond =>
      rw [hC] at hCond
      rcases hCond with ⟨vCondVal, hVCond, hIff, hRefCond⟩
      rw [hVCond]
      dsimp only
      by_cases hc : condW.val ≠ 0
      · have hvc : (vCondVal != 0) = true := bne_iff_ne.mpr (hIff.mp hc)
        rw [if_pos hc, if_pos hvc]
        exact modifier_single_wrap_refines hNoPhPre hNoPhSuf
          (hThenPre sCond hRefCond) hInner hThenSuf
      · have hvc0 : vCondVal = 0 := Classical.not_not.mp (mt hIff.mpr hc)
        subst hvc0
        rw [if_neg hc]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hElse sCond hRefCond

/-- Modifier parameter declaration lowering refinement (`modifierParamDecls_refines`):
    Connects `modifierParamDecls params args = some decls` to a Verity statement prologue
    evaluating and binding fresh modifier parameter names in `LocalMap`. -/
theorem modifierParamDecls_zip_refines :
    ∀ (params : List SolParam) (args : List SolExpr) (verNames : List String)
      {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
      {fields : List Field} {innerBody : Option (List SolStmt)}
      {contractAddr : Address} {localMap : LocalMap} {initialWorld : Verity.ContractState}
      {sState : SolState} {dState : DenoteState} {vArgExprs : List Expr},
      SolStateRefinesDenote localMap errs sState dState initialWorld →
      args.length = params.length →
      verNames.length = params.length →
      vArgExprs.length = params.length →
      (∀ i (hi : i < params.length) (ha : i < args.length) (_hv : i < verNames.length)
         (he : i < vArgExprs.length) (sCur : SolState) (dCur : DenoteState) (mCur : LocalMap),
        SolStateRefinesDenote mCur errs sCur dCur initialWorld →
        ∃ w,
          (evalExpr fuel c oracle assumed sCur args[i]).toOne = .ok w sCur ∧
          (params[i].name.isEmpty = false →
            Denote.evalExpr oracle fields dCur vArgExprs[i] = some (params[i].ty.clean w).val)) →
      (∀ i (hi : i < verNames.length),
        localMap.disjointTarget verNames[i] ∧
        ∀ j (hj : j < i), verNames[j] ≠ verNames[i]) →
      ∃ decls,
        modifierParamDecls params args = some decls ∧
        SolOutcomeRefinesStmtOutcome contractAddr (paramsLocalMap localMap params verNames)
          errs initialWorld
          (evalStmtList fuel c oracle assumed innerBody sState decls)
          (Denote.execStmtList oracle fields dState
            (((params.zip verNames).zip vArgExprs).filterMap fun ((p, vName), vExpr) =>
              if p.name.isEmpty then none else some (Stmt.letVar vName vExpr)))
  | [], [], [], _, _, _, _, _, _, _, _, _, sState, dState, [], hRef, _, _, _, _, _ => by
      refine ⟨[], by simp [modifierParamDecls], ?_⟩
      rw [evalStmtList_nil]
      dsimp only [List.zip_nil_left, List.filterMap_nil]
      exact ⟨dState, by rw [Denote.execStmtList], hRef⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hArg, _, _, _, _ => by cases hArg
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hArg, _, _, _, _ => by cases hArg
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVer, _, _, _ => by cases hVer
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVer, _, _, _ => by cases hVer
  | _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, _, hVE, _, _ => by cases hVE
  | [], [], [], _, _, _, _, _, _, _, _, _, _, _, _ :: _, _, _, _, hVE, _, _ => by cases hVE
  | p :: ps, a :: as_, vName :: vNames, fuel, c, oracle, assumed, fields, innerBody,
      contractAddr, localMap, initialWorld, sState, dState, vExpr :: vExprs,
      hRef, hArgLen, hVerLen, hVELen, hEval, hFresh => by
      have hTailArg : as_.length = ps.length := Nat.succ.inj hArgLen
      have hTailVer : vNames.length = ps.length := Nat.succ.inj hVerLen
      have hTailVE : vExprs.length = ps.length := Nat.succ.inj hVELen
      have hNotNeLen : ((p :: ps).length != (a :: as_).length) = false :=
        bne_eq_false_iff_eq.mpr (congrArg Nat.succ hTailArg.symm)
      have hNotNeTail : (ps.length != as_.length) = false :=
        bne_eq_false_iff_eq.mpr hTailArg.symm
      rcases hEval 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        (Nat.zero_lt_succ _) sState dState localMap hRef with ⟨w0, hSol0, hVer0⟩
      dsimp only [List.getElem_cons_zero] at hSol0 hVer0
      have hDisj0 := (hFresh 0 (Nat.zero_lt_succ _)).1
      dsimp only [List.getElem_cons_zero] at hDisj0
      by_cases hEmpty : p.name.isEmpty
      · have hExprOk : evalExpr fuel c oracle assumed sState a = .ok [w0] sState := by
          cases hRaw : evalExpr fuel c oracle assumed sState a with
          | ok ws st' =>
              rw [hRaw] at hSol0
              rcases ws with _ | ⟨w', _ | _⟩ <;> simp [ExprOutcome.toOne] at hSol0
              rcases hSol0 with ⟨rfl, rfl⟩
              rfl
          | rev _ _ => rw [hRaw] at hSol0; cases hSol0
          | outOfFuel => rw [hRaw] at hSol0; cases hSol0
        have hStepRef := modifierParamDecls_zip_refines ps as_ vNames (vArgExprs := vExprs)
          (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) (fields := fields)
          (innerBody := innerBody) (contractAddr := contractAddr)
          hRef hTailArg hTailVer hTailVE
          (fun i hi ha hv he sCur dCur mCur hCur =>
            hEval (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ ha)
              (Nat.succ_lt_succ hv) (Nat.succ_lt_succ he) sCur dCur mCur hCur)
          (fun i hi =>
            let hs := hFresh (i + 1) (Nat.succ_lt_succ hi)
            ⟨hs.1, fun j hj => hs.2 (j + 1) (Nat.succ_lt_succ hj)⟩)
        rcases hStepRef with ⟨tailDecls, hTailDecls, hTailOut⟩
        unfold modifierParamDecls at hTailDecls
        rw [if_neg (by rw [hNotNeTail]; decide)] at hTailDecls
        injection hTailDecls with hTailMapEq
        refine ⟨.exprStmt a :: tailDecls, ?_, ?_⟩
        · unfold modifierParamDecls
          rw [if_neg (by rw [hNotNeLen]; decide)]
          simp only [List.zip_cons_cons, List.map_cons, hEmpty, ↓reduceIte, hTailMapEq]
        · simp only [paramsLocalMap, List.zip_cons_cons, List.filterMap_cons, hEmpty, ↓reduceIte,
            evalStmtList_cons]
          have hStepS : evalStmt fuel c oracle assumed innerBody sState (.exprStmt a) = .cont sState := by
            rw [evalStmt, hExprOk]
          rw [hStepS]
          exact hTailOut
      · have hEmptyFalse : p.name.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
        have hVerEval0 := hVer0 hEmptyFalse
        have hNextRef := setLocal_insert_preserves_refines hRef p.name (p.ty.clean w0) hDisj0
        have hStepRef := modifierParamDecls_zip_refines ps as_ vNames (vArgExprs := vExprs)
          (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) (fields := fields)
          (innerBody := innerBody) (contractAddr := contractAddr)
          hNextRef hTailArg hTailVer hTailVE
          (fun i hi ha hv he sCur dCur mCur hCur =>
            hEval (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ ha)
              (Nat.succ_lt_succ hv) (Nat.succ_lt_succ he) sCur dCur mCur hCur)
          (fun i hi =>
            let hs := hFresh (i + 1) (Nat.succ_lt_succ hi)
            have hNe0 : vName ≠ vNames[i] := hs.2 0 (Nat.zero_lt_succ i)
            ⟨LocalMap.disjointTarget_insert hs.1 hNe0,
             fun j hj => hs.2 (j + 1) (Nat.succ_lt_succ hj)⟩)
        rcases hStepRef with ⟨tailDecls, hTailDecls, hTailOut⟩
        unfold modifierParamDecls at hTailDecls
        rw [if_neg (by rw [hNotNeTail]; decide)] at hTailDecls
        injection hTailDecls with hTailMapEq
        refine ⟨.declLocal p.name p.ty (some a) :: tailDecls, ?_, ?_⟩
        · unfold modifierParamDecls
          rw [if_neg (by rw [hNotNeLen]; decide)]
          simp only [List.zip_cons_cons, List.map_cons, hEmptyFalse, Bool.false_eq_true, ↓reduceIte, hTailMapEq]
        · simp only [paramsLocalMap, List.zip_cons_cons, List.filterMap_cons,
            hEmptyFalse, Bool.false_eq_true, ↓reduceIte, evalStmtList_cons]
          rw [evalStmt_declLocal]
          dsimp only
          rw [hSol0]
          dsimp only
          rw [Denote.execStmtList, Denote.execStmt, hVerEval0]
          exact hTailOut

/-- Stacked modifier preparation soundness (`prepareModifiedBody_refines`):
    Connects `prepareModifiedBody c mods fnBody = some (outerStmts, innerBody?)` (for 0, 1,
    or arbitrarily many stacked modifiers) directly to `inlineModifiers c mods fnBody = some inlinedAll`:
    evaluating `(outerStmts, innerBody?)` at `fuel + 1` refines `vBody` whenever the spliced
    statement list `inlinedAll` at `fuel` refines `vBody` (and `fnBody` has no `.placeholder`). -/
theorem prepareModifiedBody_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {contractAddr : Address}
    {localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {mods : List SolModifierCall} {fnBody : List SolStmt} {vBody : List Stmt}
    {inlinedAll : List SolStmt}
    (hNoPhFn : stmtListHasPlaceholder fnBody = false)
    (hInlined : inlineModifiers c mods fnBody = some inlinedAll)
    (hRefInlined : SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
      (evalStmtList fuel c oracle assumed none sState inlinedAll)
      (Denote.execStmtList oracle fields dState vBody)) :
    ∃ outerStmts innerBody?,
      prepareModifiedBody c mods fnBody = some (outerStmts, innerBody?) ∧
      SolOutcomeRefinesStmtOutcome contractAddr localMapOut errs initialWorld
        (evalStmtList (fuel + 1) c oracle assumed innerBody? sState outerStmts)
        (Denote.execStmtList oracle fields dState vBody) := by
  have hNotOof : evalStmtList fuel c oracle assumed none sState inlinedAll ≠ .outOfFuel := by
    intro h0; rw [h0] at hRefInlined; exact hRefInlined
  cases mods with
  | nil =>
      simp only [inlineModifiers, Option.some.injEq] at hInlined
      subst hInlined
      refine ⟨fnBody, none, rfl, ?_⟩
      rw [evalStmtList_fuel_mono (Nat.le_succ fuel) none sState fnBody hNotOof]
      exact hRefInlined
  | cons mc rest =>
      unfold inlineModifiers at hInlined
      cases hInner : inlineModifiers c rest fnBody with
      | none => simp [hInner] at hInlined
      | some inner =>
          cases hMod : c.findMod? mc.modName with
          | none => simp [hInner, hMod] at hInlined
          | some modDef =>
              cases hDecls : modifierParamDecls modDef.params mc.args with
              | none => simp [hInner, hMod, hDecls] at hInlined
              | some decls =>
                  rw [hInner] at hInlined; dsimp only [bind, Option.bind] at hInlined
                  rw [hMod] at hInlined; dsimp only [bind, Option.bind] at hInlined
                  rw [hDecls] at hInlined; dsimp only [bind, Option.bind, pure] at hInlined
                  injection hInlined with hEq
                  subst hEq
                  refine ⟨decls ++ modDef.body, some inner, ?_, ?_⟩
                  · unfold prepareModifiedBody
                    dsimp only
                    rw [hInner]; dsimp only [bind, Option.bind]
                    rw [hMod]; dsimp only [bind, Option.bind]
                    rw [hDecls]; rfl
                  · have hInnerNoPh := inlineModifiers_no_placeholder c rest hNoPhFn hInner
                    have hDeclsNoPh := modifierParamDecls_no_placeholder hDecls
                    have hSpliceEq :
                        substPlaceholderList inner (decls ++ modDef.body) =
                          decls ++ substPlaceholderList inner modDef.body := by
                      rw [substPlaceholderList_append,
                        substPlaceholderList_eq_self_of_no_placeholder inner decls hDeclsNoPh]
                    rw [← hSpliceEq] at hNotOof hRefInlined
                    rw [substPlaceholder_sound hInnerNoPh sState (decls ++ modDef.body) hNotOof]
                    exact hRefInlined

/-! ## 4. Full External Entry-Point Theorem (`evalEntry_refines_executeBody`) -/

/-- Inverse of `StateBridge.decodedCall_of_bindSupportedParams` for scalar head parameter lists:
    `DecodedCall` is equivalent to `Denote.bindSupportedParams`. -/
theorem bindSupportedParams_of_decodedCall_scalar
    {fnSpec : FunctionSpec} {world : Verity.ContractState} {bindings : Env}
    (hScalar : ∀ param ∈ fnSpec.bindingParams, DynamicAbi.ScalarHeadParamType param.ty)
    (hDec : DecodedCall fnSpec world bindings) :
    Denote.bindSupportedParams fnSpec.bindingParams world.calldata = some bindings := by
  cases hBS : Denote.bindSupportedParams fnSpec.bindingParams world.calldata with
  | some bs =>
      have hDecBs := decodedCall_of_bindSupportedParams (fn := fnSpec) (world := world) hBS
      unfold DecodedCall at hDec hDecBs
      rw [hDecBs] at hDec
      injection hDec with hEq
      exact hEq ▸ rfl
  | none =>
      have hDynNone : DynamicAbi.bindSupportedParams fnSpec.bindingParams world.calldata = none := by
        rwa [← denote_bindSupportedParams_eq_dynamicAbi]
      have hExtNone := DynamicAbi.bindExternalParams_eq_none_of_bindSupportedParams_none
        world.selector hScalar hDynNone
      unfold DecodedCall Denote.bindExternalParams at hDec
      rw [hExtNone] at hDec
      cases hDec

/-- Normalize the raw body `SolOutcome` of `evalEntry` (converting `.cont` fall-through to
    cleaned named-return `.ret`, and cleaning/checking arity on explicit `.ret`). -/
def normalizeEntryOutcome (fn : SolFunction) : SolOutcome → SolOutcome
  | .cont stEnd =>
      let retTys := fn.returns.map (·.ty)
      let retWords := collectNamedReturnWords stEnd.exec fn.returns
      .ret (List.zipWith SolType.clean retTys retWords) stEnd
  | .ret vals stEnd =>
      let retTys := fn.returns.map (·.ty)
      let rawWords :=
        if vals.isEmpty && !fn.returns.isEmpty then
          collectNamedReturnWords stEnd.exec fn.returns
        else
          vals
      if rawWords.length != retTys.length then
        .rev [] stEnd.exec.checkpoint
      else
        .ret (List.zipWith SolType.clean retTys rawWords) stEnd
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

theorem normalizeEntryOutcome_ne_cont (fn : SolFunction) (sOut : SolOutcome) (st : SolState) :
    normalizeEntryOutcome fn sOut ≠ .cont st := by
  cases sOut with
  | cont _ => intro h; cases h
  | ret vals stEnd =>
      unfold normalizeEntryOutcome
      dsimp only
      by_cases hc :
          ((if vals.isEmpty && !fn.returns.isEmpty then collectNamedReturnWords stEnd.exec fn.returns else vals).length !=
            (fn.returns.map (·.ty)).length) = true
      · rw [if_pos hc]; intro h; cases h
      · rw [if_neg hc]; intro h; cases h
  | rev _ _ => intro h; cases h
  | outOfFuel => intro h; cases h

/-- Any non-`.cont` `SolOutcome` refining `dOut` under `SolOutcomeRefinesStmtOutcome`
    drives `Transactions.finishFrame` to `.ok frameRes` with `SolOutcomeRefinesFrameResult`. -/
theorem finishFrame_ok_of_solOutcomeRefinesStmtOutcome_nonCont
    {contractAddr : Address} {localMap : LocalMap} {errors : List ErrorDef}
    {initialWorld : Verity.ContractState}
    {sOut : SolOutcome} {dOut : Denote.StmtOutcome}
    (hNonCont : ∀ st, sOut ≠ .cont st)
    (hRef : SolOutcomeRefinesStmtOutcome contractAddr localMap errors initialWorld sOut dOut) :
    ∃ frameRes,
      finishFrame initialWorld dOut = .ok frameRes ∧
      SolOutcomeRefinesFrameResult contractAddr sOut frameRes := by
  cases sOut with
  | cont st => exact False.elim (hNonCont st rfl)
  | ret vals sSt =>
      rcases hRef with ⟨dSt, hExit, hWorld, _⟩
      rcases hExit with ⟨wWord, rfl, rfl⟩ | ⟨rfl, hStop⟩
      · refine ⟨⟨true, Denote.wordBytes wWord.val, dSt.world⟩, rfl, ?_⟩
        exact ⟨rfl, by simp, hWorld⟩
      · rcases hStop with ⟨rfl, hObsTrue⟩ | ⟨hObsFalse, hObsWords⟩
        · refine ⟨⟨true, [], dSt.world⟩, ?_, ⟨rfl, rfl, hWorld⟩⟩
          simp [finishFrame, hObsTrue]
        · refine ⟨⟨true, (vals.map (·.val)).flatMap Denote.wordBytes, dSt.world⟩, ?_, ⟨rfl, rfl, hWorld⟩⟩
          simp [finishFrame, hObsFalse, hObsWords]
  | rev bytes cp =>
      rcases hRef with ⟨rfl, hSnap⟩
      exact ⟨⟨false, bytes, initialWorld⟩, rfl, ⟨rfl, rfl, hSnap⟩⟩
  | outOfFuel => exact False.elim hRef

/-- Alignment of `fn.isPayable` between `SolFunction` and `FunctionSpec.body`:
    either the call has `fn.isPayable = true` / `world.msgValue.val = 0` (`verBody = coreBody`),
    or `fn.isPayable = false` and `verBody` starts with `nonpayableGuardStmt :: coreBody`. -/
inductive NonpayableAligned
    (fn : SolFunction) (world : Verity.ContractState) :
    List Stmt → List Stmt → Prop where
  | passOrPayable (coreBody : List Stmt)
      (h : fn.isPayable = true ∨ world.msgValue.val = 0) :
      NonpayableAligned fn world coreBody coreBody
  | guardedBody (coreBody : List Stmt)
      (hNonPayable : fn.isPayable = false) :
      NonpayableAligned fn world (nonpayableGuardStmt :: coreBody) coreBody

/-- Full external entry-point refinement theorem (`evalEntry_refines_executeBody`):
    Given:
    - `InitialWorldAligned sState world immutables`,
    - `DecodedCall fnSpec world bindings` (or parameter lookup alignment + `paramsInRange`),
    - `NonpayableAligned fn world fnSpec.body coreBody`,
    - `prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?)`, and
    - a body refinement proof from `(entrySt, dState0)` to `normalizeEntryOutcome fn` vs `coreBody`,
    `Transactions.executeBody` succeeds with `.ok frameRes` AND
    `SolOutcomeRefinesFrameResult sState.exec.contractAddress (evalEntry fuel c oracle assumed fn argWords sState) frameRes`! -/
theorem evalEntry_refines_executeBody
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {coreBody : List Stmt} {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {localMapEnd : LocalMap}
    (hInit : InitialWorldAligned sState world immutables)
    (_hDecoded : DecodedCall fnSpec world bindings)
    (hNonpayable : NonpayableAligned fn world fnSpec.body coreBody)
    (hRange : paramsInRange fn.params argWords = true)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hBody :
      let initial := beginTransaction world
      let freshExec : SolcoreExecState := { sState.exec with locals := fun _ => none }
      let withReturns := initNamedReturns freshExec fn.returns
      let withParams := bindParams withReturns fn.params argWords
      let entrySt : SolState := { exec := withParams, txEnv := sState.txEnv, inUnchecked := false }
      let dState0 : DenoteState :=
        { world := initial
          bindings := bindings
          errors := errs
          immutable := immutables
          selector := initial.selector
          byteCallAdversary := byteCalls.adversary
          byteCallGas := byteCalls.gas }
      (world.msgValue.val = 0 ∨ fn.isPayable = true) →
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapEnd errs initial
        (normalizeEntryOutcome fn (evalStmtList fuel c oracle assumed innerBody? entrySt outerStmts))
        (Denote.execStmtList oracle fields dState0 coreBody)) :
    ∃ frameRes,
      executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
        .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fuel c oracle assumed fn argWords sState)
        frameRes := by
  let initial := beginTransaction world
  let dState0 : DenoteState :=
    { world := initial
      bindings := bindings
      errors := errs
      immutable := immutables
      selector := initial.selector
      byteCallAdversary := byteCalls.adversary
      byteCallGas := byteCalls.gas }
  have hBaseRef := initialWorldAligned_refines_beginTransaction hInit bindings errs byteCalls
  generalize hVerBody : fnSpec.body = verBody at hNonpayable ⊢
  cases hNonpayable with
  | passOrPayable _ hPayOrZero =>
      have hGuardFalse : (!fn.isPayable && (sState.txEnv.msgValue != Word.zero)) = false := by
        rcases hPayOrZero with hPay | hZero
        · simp [hPay]
        · have hMsgZero : sState.txEnv.msgValue = Word.zero := by
            apply Fin.ext
            rw [hInit.msgValue_eq, hZero]
            rfl
          simp [hMsgZero]
      have hStepEntry :
          evalEntry fuel c oracle assumed fn argWords sState =
            normalizeEntryOutcome fn
              (evalStmtList fuel c oracle assumed innerBody?
                { exec := bindParams (initNamedReturns { sState.exec with locals := fun _ => none } fn.returns)
                    fn.params argWords
                  txEnv := sState.txEnv
                  inUnchecked := false }
                outerStmts) := by
        unfold evalEntry normalizeEntryOutcome
        simp only [hGuardFalse, Bool.false_eq_true, ↓reduceIte, hRange, Bool.not_true, hPrep]
        cases evalStmtList fuel c oracle assumed innerBody? _ outerStmts <;> rfl
      have hZeroOrPay : world.msgValue.val = 0 ∨ fn.isPayable = true :=
        hPayOrZero.elim Or.inr Or.inl
      have hStmtRef := hBody hZeroOrPay
      rw [← hStepEntry] at hStmtRef
      have hNonCont : ∀ st, evalEntry fuel c oracle assumed fn argWords sState ≠ .cont st := by
        rw [hStepEntry]
        exact normalizeEntryOutcome_ne_cont fn _
      unfold executeBody
      exact finishFrame_ok_of_solOutcomeRefinesStmtOutcome_nonCont hNonCont hStmtRef
  | guardedBody _ hNonPayable =>
      by_cases hValZero : world.msgValue.val = 0
      · have hMsgZero : sState.txEnv.msgValue = Word.zero := by
          apply Fin.ext
          rw [hInit.msgValue_eq, hValZero]
          rfl
        have hStepEntry :
            evalEntry fuel c oracle assumed fn argWords sState =
              normalizeEntryOutcome fn
                (evalStmtList fuel c oracle assumed innerBody?
                  { exec := bindParams (initNamedReturns { sState.exec with locals := fun _ => none } fn.returns)
                      fn.params argWords
                    txEnv := sState.txEnv
                    inUnchecked := false }
                  outerStmts) := by
          unfold evalEntry normalizeEntryOutcome
          simp only [hMsgZero, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            hRange, Bool.not_true, hPrep]
          cases evalStmtList fuel c oracle assumed innerBody? _ outerStmts <;> rfl
        have hGuardPass : Denote.execStmt oracle fields dState0 nonpayableGuardStmt = .continue dState0 :=
          nonpayable_guard_pass oracle fields dState0 (by simpa [dState0, initial] using hValZero)
        have hListEq :
            Denote.execStmtList oracle fields dState0 (nonpayableGuardStmt :: coreBody) =
              Denote.execStmtList oracle fields dState0 coreBody := by
          rw [Denote.execStmtList, hGuardPass]
        have hStmtRef := hBody (Or.inl hValZero)
        rw [← hStepEntry, ← hListEq] at hStmtRef
        have hNonCont : ∀ st, evalEntry fuel c oracle assumed fn argWords sState ≠ .cont st := by
          rw [hStepEntry]
          exact normalizeEntryOutcome_ne_cont fn _
        unfold executeBody
        exact finishFrame_ok_of_solOutcomeRefinesStmtOutcome_nonCont hNonCont hStmtRef
      · have hRevRef := nonpayable_guard_list_refines_revert
          hBaseRef fuel c oracle assumed fields fn argWords coreBody hNonPayable
          (by simpa [dState0, initial] using hValZero)
        have hSolNz : sState.txEnv.msgValue ≠ Word.zero := by
          intro hEq
          apply hValZero
          rw [← hInit.msgValue_eq, hEq]
          rfl
        have hNonCont : ∀ st, evalEntry fuel c oracle assumed fn argWords sState ≠ .cont st := by
          rw [evalEntry_nonpayable_nonzero_reverts fuel c oracle assumed fn argWords sState hNonPayable hSolNz]
          intro st h; cases h
        unfold executeBody
        exact finishFrame_ok_of_solOutcomeRefinesStmtOutcome_nonCont hNonCont hRevRef

/-- Direct scalar `DecodedCall` specialization of `evalEntry_refines_executeBody`:
    Automatically discharges parameter-frame setup (`SolStateRefinesDenote` on `entrySt`)
    from `DecodedCall fnSpec world bindings` via `bindSupportedParams_of_decodedCall_scalar`
    and `StateBridge.decodedCall_entryState_refines`. -/
theorem evalEntry_refines_executeBody_of_scalar_decodedCall
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {coreBody : List Stmt} {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {localMapEnd : LocalMap}
    (hInit : InitialWorldAligned sState world immutables)
    (hScalar : ∀ param ∈ fnSpec.bindingParams, DynamicAbi.ScalarHeadParamType param.ty)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hReturnsUnnamed : ∀ r ∈ fn.returns, r.name.isEmpty = true)
    (hNonpayable : NonpayableAligned fn world fnSpec.body coreBody)
    (hRange : paramsInRange fn.params argWords = true)
    (hParamLen : fnSpec.bindingParams.length = fn.params.length)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hVerNoDup : ∀ i (hi : i < fnSpec.bindingParams.length) j (hj : j < i),
      fnSpec.bindingParams[j].name ≠ fnSpec.bindingParams[i].name)
    (hSolNoDup : ∀ i (hi : i < fn.params.length),
      fn.params[i].name.isEmpty = false →
      ∀ j (hj : j < i), fn.params[j].name.isEmpty = false →
        fn.params[j].name ≠ fn.params[i].name)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hBodyFromRefinedEntry :
      let initial := beginTransaction world
      let freshExec : SolcoreExecState := { sState.exec with locals := fun _ => none }
      let withReturns := initNamedReturns freshExec fn.returns
      let withParams := bindParams withReturns fn.params argWords
      let entrySt : SolState := { exec := withParams, txEnv := sState.txEnv, inUnchecked := false }
      let dState0 : DenoteState :=
        { world := initial
          bindings := bindings
          errors := errs
          immutable := immutables
          selector := initial.selector
          byteCallAdversary := byteCalls.adversary
          byteCallGas := byteCalls.gas }
      (world.msgValue.val = 0 ∨ fn.isPayable = true) →
      SolStateRefinesDenote
        (paramsLocalMap LocalMap.empty fn.params (fnSpec.bindingParams.map (·.name)))
        errs entrySt dState0 initial →
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapEnd errs initial
        (normalizeEntryOutcome fn (evalStmtList fuel c oracle assumed innerBody? entrySt outerStmts))
        (Denote.execStmtList oracle fields dState0 coreBody)) :
    ∃ frameRes,
      executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
        .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fuel c oracle assumed fn argWords sState)
        frameRes := by
  have hBind := bindSupportedParams_of_decodedCall_scalar hScalar hDecoded
  have ⟨_, hEntryRef⟩ := decodedCall_entryState_refines
    (errors := errs) (byteCalls := byteCalls)
    hInit hBind hReturnsUnnamed hRange hParamLen hArgsEq hVerNoDup hSolNoDup
  exact evalEntry_refines_executeBody hInit hDecoded hNonpayable hRange hPrep
    (fun hPay => hBodyFromRefinedEntry hPay hEntryRef)

/-! ### Storage-Only Invariant Lifting Across `evalEntry` -/

/-- `P` is a 256-bit persistent storage invariant: it depends only on `world.readSlot slot.val`
    across `slot : Word`. -/
def StorageOnlyInvariant (P : Verity.ContractState → Prop) : Prop :=
  ∀ w₁ w₂ : Verity.ContractState,
    (∀ slot : Word, w₁.readSlot slot.val = w₂.readSlot slot.val) → P w₁ → P w₂

theorem StorageOnlyInvariant.beginTransaction_iff
    {P : Verity.ContractState → Prop} (hSlotOnly : StorageOnlyInvariant P)
    (world : Verity.ContractState) :
    P (beginTransaction world) ↔ P world := by
  constructor
  · exact hSlotOnly (beginTransaction world) world (fun _ => rfl)
  · exact hSlotOnly world (beginTransaction world) (fun _ => rfl)

/-- Lift a `Verity.ContractState` storage invariant `P` to `SolcoreExecState`. -/
def SolExecStorageInvariant (P : Verity.ContractState → Prop) (exec : SolcoreExecState) : Prop :=
  ∃ w : Verity.ContractState,
    (∀ slot : Word, (exec.sload slot).val = (w.readSlot slot.val).val) ∧ P w

/-- Lift a `Verity.ContractState` storage invariant `P` to a rollback `SolcoreFrameSnapshot`. -/
def SolSnapshotStorageInvariant
    (P : Verity.ContractState → Prop)
    (contractAddr : Address)
    (snap : SolcoreFrameSnapshot) : Prop :=
  ∃ w : Verity.ContractState,
    (∀ slot : Word, (snap.world.storageRead contractAddr slot).val = (w.readSlot slot.val).val) ∧ P w

/-- Outcome-level `SolAST` storage invariant preservation:
    - `.ret _ stEnd` satisfies `SolExecStorageInvariant P stEnd.exec`,
    - `.rev _ cp` satisfies `SolSnapshotStorageInvariant P contractAddr cp` (rollback state),
    - `.cont _` / `.outOfFuel` are excluded (`False`). -/
def SolOutcomePreservesStorageInvariant
    (P : Verity.ContractState → Prop)
    (contractAddr : Address)
    (sOut : SolOutcome) : Prop :=
  match sOut with
  | .ret _ stEnd => SolExecStorageInvariant P stEnd.exec
  | .rev _ cp => SolSnapshotStorageInvariant P contractAddr cp
  | .cont _ | .outOfFuel => False

theorem SolExecStorageInvariant.to_aligned_world
    {P : Verity.ContractState → Prop} {exec : SolcoreExecState} {world : Verity.ContractState}
    (hSlotOnly : StorageOnlyInvariant P)
    (hInv : SolExecStorageInvariant P exec)
    (hAlign : ∀ slot : Word, (exec.sload slot).val = (world.readSlot slot.val).val) :
    P world := by
  rcases hInv with ⟨w₀, hW₀, hPW₀⟩
  refine hSlotOnly w₀ world (fun slot => ?_) hPW₀
  apply Verity.Core.Uint256.ext
  exact (hW₀ slot).symm.trans (hAlign slot)

theorem SolSnapshotStorageInvariant.to_aligned_world
    {P : Verity.ContractState → Prop} {contractAddr : Address}
    {snap : SolcoreFrameSnapshot} {world : Verity.ContractState}
    (hSlotOnly : StorageOnlyInvariant P)
    (hInv : SolSnapshotStorageInvariant P contractAddr snap)
    (hAlign : ∀ slot : Word,
      (snap.world.storageRead contractAddr slot).val = (world.readSlot slot.val).val) :
    P world := by
  rcases hInv with ⟨w₀, hW₀, hPW₀⟩
  refine hSlotOnly w₀ world (fun slot => ?_) hPW₀
  apply Verity.Core.Uint256.ext
  exact (hW₀ slot).symm.trans (hAlign slot)

/-- Compositional Stage 3/4 hook (`evalEntry_preserves_storageInvariant_of_executeBody`):
    Given any storage-only invariant `P : Verity.ContractState → Prop`:
    if `Transactions.executeBody` preserves `P` and `evalEntry` refines `executeBody`,
    then `evalEntry` preserves the corresponding `SolAST` storage invariant across both
    `.ret` (committed storage) and `.rev` (rollback checkpoint storage)! -/
theorem evalEntry_preserves_storageInvariant_of_executeBody
    {P : Verity.ContractState → Prop}
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hSlotOnly : StorageOnlyInvariant P)
    (hInit : InitialWorldAligned sState world immutables)
    (hPre : SolExecStorageInvariant P sState.exec)
    (hExecPreserves : ∀ frameRes,
      executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
        .ok frameRes →
      P world → P frameRes.world)
    (hEntryRef :
      ∃ frameRes,
        executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
          .ok frameRes ∧
        SolOutcomeRefinesFrameResult sState.exec.contractAddress
          (evalEntry fuel c oracle assumed fn argWords sState)
          frameRes) :
    SolOutcomePreservesStorageInvariant P sState.exec.contractAddress
      (evalEntry fuel c oracle assumed fn argWords sState) := by
  have hPWorld : P world := hPre.to_aligned_world hSlotOnly hInit.storage_eq
  rcases hEntryRef with ⟨frameRes, hExecOk, hFrameRef⟩
  have hPPost : P frameRes.world := hExecPreserves frameRes hExecOk hPWorld
  cases hOut : evalEntry fuel c oracle assumed fn argWords sState with
  | ret vals stEnd =>
      rw [hOut] at hFrameRef
      rcases hFrameRef with ⟨_, _, hWorldMatch⟩
      exact ⟨frameRes.world, hWorldMatch.storage_eq, hPPost⟩
  | rev bytes cp =>
      rw [hOut] at hFrameRef
      rcases hFrameRef with ⟨_, _, hSnapMatch⟩
      exact ⟨frameRes.world, hSnapMatch.storage_eq, hPPost⟩
  | cont _ =>
      rw [hOut] at hFrameRef
      exact False.elim hFrameRef
  | outOfFuel =>
      rw [hOut] at hFrameRef
      exact False.elim hFrameRef

/-- Direct `AllEntryPointsPreserveWith` wrapper around `evalEntry_preserves_storageInvariant_of_executeBody`. -/
theorem evalEntry_preserves_storageInvariant_of_allEntryPointsPreserveWith
    {P : Verity.ContractState → Prop}
    {fuel : Nat} {c : SolContract} {model : CompilationModel}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {admits : FunctionSpec → Verity.ContractState → Prop}
    (hSlotOnly : StorageOnlyInvariant P)
    (hInit : InitialWorldAligned sState world immutables)
    (hAllPres : AllEntryPointsPreserveWith oracle byteCalls model P immutables admits)
    (hMem : fnSpec ∈ model.functions)
    (hPub : fnSpec.isInternal = false)
    (hErrModel : errs = model.errors)
    (hAdmit : admits fnSpec world)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hPre : SolExecStorageInvariant P sState.exec)
    (hEntryRef :
      ∃ frameRes,
        executeBody oracle (Denote.effectiveFields model) world bindings
          fnSpec.body errs byteCalls immutables = .ok frameRes ∧
        SolOutcomeRefinesFrameResult sState.exec.contractAddress
          (evalEntry fuel c oracle assumed fn argWords sState)
          frameRes) :
    SolOutcomePreservesStorageInvariant P sState.exec.contractAddress
      (evalEntry fuel c oracle assumed fn argWords sState) :=
  evalEntry_preserves_storageInvariant_of_executeBody hSlotOnly hInit hPre
    (fun frameRes hExec hPW => by
      rw [hErrModel] at hExec
      exact hAllPres fnSpec hMem hPub world bindings frameRes hAdmit hDecoded hPW hExec)
    hEntryRef

end Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
