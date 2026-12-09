import Compiler.Proofs.IRGeneration.GenericInduction.Storage

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-!
# Event emission semantic bridge

Proves that the compiled scalar `.emit` block (free-pointer scratch, signature
stores, `keccak256` topic0, unindexed head stores, `logN`) matches the source
event semantics, discharging `EventHeadStepSemanticBridgeCatalog.bridge`.
-/

namespace Compiler.Proofs.IRGeneration

open Compiler
open Compiler.CompilationModel
open Compiler.Yul




/-! ## Fuel arithmetic helpers -/

private theorem length_le_sizeOf (stmts : List YulStmt) :
    stmts.length ≤ sizeOf stmts := by
  induction stmts with
  | nil => simp
  | cons head tail ih =>
      simp only [List.length_cons, List.cons.sizeOf_spec]
      omega

private theorem eventSingletonBlock_sizeOf_slack (body : List YulStmt) :
    sizeOf [YulStmt.block body] - [YulStmt.block body].length = sizeOf body + 2 := by
  simp [YulStmt.block.sizeOf_spec]
  omega

private theorem eventExecIRStmts_single_block_of_continue
    (fuel : Nat)
    (state next : IRState)
    (body : List YulStmt)
    (hbody : execIRStmts fuel state body = .continue next) :
    execIRStmts (fuel + 2) state [YulStmt.block body] = .continue next := by
  have hblock :
      execIRStmt (fuel + 1) state (YulStmt.block body) = .continue next := by
    simpa [execIRStmt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hbody
  simpa [execIRStmts, hblock]

/-! ## Source expression-list evaluation -/

private theorem eventEvalExprList_eq_mapM
    (fields : List Field)
    (state : SourceSemantics.RuntimeState)
    (exprs : List Expr) :
    SourceSemantics.evalExprList fields state exprs =
      exprs.mapM (SourceSemantics.evalExpr fields state) := by
  induction exprs with
  | nil => rfl
  | cons expr rest ih =>
      simp [SourceSemantics.evalExprList, ih]

private theorem eventExprList_all_helperSurfaceClosed_of_contractSurfaceClosed
    {exprs : List Expr}
    (hsurface : exprs.any exprTouchesUnsupportedContractSurface = false) :
    exprs.all (fun expr => exprTouchesUnsupportedHelperSurface expr == false) = true := by
  induction exprs with
  | nil =>
      simp
  | cons expr rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hsurface
      have hhead :=
        exprTouchesUnsupportedHelperSurface_eq_false_of_contractSurfaceClosed hsurface.1
      simp only [List.all_cons, BEq.rfl, Bool.and_eq_true]
      exact ⟨by simpa [hhead], ih hsurface.2⟩

private theorem eventEvalExprListWithHelpers_eq_evalExprList_of_contractSurfaceClosed
    (spec : CompilationModel)
    (fields : List Field)
    (fuel : Nat)
    (state : SourceSemantics.RuntimeState)
    {exprs : List Expr}
    (hsurface : exprs.any exprTouchesUnsupportedContractSurface = false) :
    SourceSemantics.evalExprListWithHelpers spec fields fuel state exprs =
      SourceSemantics.evalExprList fields state exprs := by
  rw [SourceSemantics.evalExprListWithHelpers_eq_evalExprList_of_helperSurfaceClosed]
  · exact (eventEvalExprList_eq_mapM fields state exprs).symm
  · exact eventExprList_all_helperSurfaceClosed_of_contractSurfaceClosed hsurface

private theorem eventEvalExprList_values_lt
    {fields : List Field} {scope : List String}
    {runtime : SourceSemantics.RuntimeState} {state : IRState}
    {args : List Expr} {values : List Nat}
    (hcore : ∀ expr ∈ args, FunctionBody.ExprCompileCore expr)
    (hexact : FunctionBody.bindingsExactlyMatchIRVarsOnScope
      scope runtime.bindings state)
    (hinScope : ∀ expr ∈ args, FunctionBody.exprBoundNamesInScope expr scope)
    (hbounded : FunctionBody.bindingsBounded runtime.bindings)
    (hscope : FunctionBody.scopeNamesPresent scope runtime.bindings)
    (hruntime : FunctionBody.runtimeStateMatchesIR fields runtime state)
    (heval : SourceSemantics.evalExprList fields runtime args = some values) :
    ∀ value ∈ values, value < Compiler.Constants.evmModulus := by
  induction args generalizing values with
  | nil =>
      simp [SourceSemantics.evalExprList] at heval
      subst values
      simp
  | cons expr rest ih =>
      cases hhead : SourceSemantics.evalExpr fields runtime expr with
      | none =>
          simp [SourceSemantics.evalExprList, hhead] at heval
      | some headValue =>
          cases htail : SourceSemantics.evalExprList fields runtime rest with
          | none =>
              simp [SourceSemantics.evalExprList, hhead, htail] at heval
          | some tailValues =>
              simp [SourceSemantics.evalExprList, hhead, htail] at heval
              subst values
              simp only [List.mem_cons, forall_eq_or_imp]
              constructor
              · have hsrcLt := FunctionBody.evalExpr_lt_evmModulus_core_onExpr
                  (hcore expr (by simp))
                  (FunctionBody.bindingsExactlyMatchIRVarsOnScope_implies_onExpr
                    hexact (hinScope expr (by simp)))
                  hbounded
                  (FunctionBody.exprBoundNamesPresent_of_scope hscope
                    (hinScope expr (by simp)))
                  hruntime
                simpa [hhead] using hsrcLt
              · exact ih
                  (by intro e he; exact hcore e (by simp [he]))
                  (by intro e he; exact hinScope e (by simp [he]))
                  htail

private theorem eventExprList_compile_core_of_contractSurfaceClosed
    {exprs : List Expr}
    (hsurface : exprs.any exprTouchesUnsupportedContractSurface = false) :
    ∀ expr ∈ exprs, FunctionBody.ExprCompileCore expr := by
  intro expr hmem
  have hnotTrue :
      ¬ exprTouchesUnsupportedContractSurface expr = true :=
    (List.any_eq_false.mp hsurface) expr hmem
  have hclosed : exprTouchesUnsupportedContractSurface expr = false := by
    cases h : exprTouchesUnsupportedContractSurface expr <;> simp [h] at hnotTrue ⊢
  exact exprCompileCore_of_exprTouchesUnsupportedContractSurface_eq_false hclosed

private theorem eventEncodeEvents_snoc
    (events : List Verity.Event) (event : Verity.Event) :
    SourceSemantics.encodeEvents (events ++ [event]) =
      SourceSemantics.encodeEvents events ++ [SourceSemantics.encodeEvent event] := by
  simp [SourceSemantics.encodeEvents]

/-! ## Final-state-tracking statement continuation

`StmtsContinueFrom` (IRInterpreter.lean) only yields an existential final
state. The event bridge needs the exact final state, so we track it. -/

private def StmtsContinueFromTo (state : IRState) :
    List YulStmt → IRState → Prop
  | [], final => state = final
  | stmt :: rest, final =>
      ∃ state',
        (∀ extraFuel, execIRStmt (extraFuel + 1) state stmt = .continue state') ∧
        StmtsContinueFromTo state' rest final

private theorem execIRStmts_of_StmtsContinueFromTo
    {state final : IRState}
    {stmts : List YulStmt}
    (h : StmtsContinueFromTo state stmts final)
    (extraFuel : Nat) :
    execIRStmts (stmts.length + extraFuel + 1) state stmts = .continue final := by
  induction stmts generalizing state with
  | nil =>
      have hfinal : state = final := h
      subst hfinal
      simp [execIRStmts]
  | cons stmt rest ih =>
      obtain ⟨state', hstep, htail⟩ := h
      have hlen : (stmt :: rest).length + extraFuel + 1 =
          (rest.length + extraFuel + 1) + 1 := by
        simp [List.length_cons]
        omega
      rw [hlen]
      simp only [execIRStmts, hstep (rest.length + extraFuel)]
      exact ih htail

private theorem StmtsContinueFromTo_append
    {state mid final : IRState}
    {front back : List YulStmt}
    (hfront : StmtsContinueFromTo state front mid)
    (hback : StmtsContinueFromTo mid back final) :
    StmtsContinueFromTo state (front ++ back) final := by
  induction front generalizing state with
  | nil =>
      have hmid : state = mid := hfront
      subst hmid
      simpa using hback
  | cons stmt rest ih =>
      obtain ⟨state', hstep, htail⟩ := hfront
      exact ⟨state', hstep, ih htail⟩

/-! ## Atomic argument IR shapes

Compiling an atomic event argument yields a literal, a scope identifier, or a
zero-argument context builtin. These shapes evaluate independently of block
scratch bindings and memory writes. -/

private def AtomicArgIR (scope : List String) (exprIR : YulExpr) : Prop :=
  (∃ n, exprIR = YulExpr.lit n) ∨
  (∃ name, exprIR = YulExpr.ident name ∧ name ∈ scope) ∨
  (∃ func, exprIR = YulExpr.call func [])

private theorem compileExpr_atomic_shape
    {fields : List Field}
    {scope : List String}
    {expr : Expr}
    {exprIR : YulExpr}
    (hatomic : exprEventArgAtomic expr = true)
    (hinScope : FunctionBody.exprBoundNamesInScope expr scope)
    (hcompile : CompilationModel.compileExpr fields .calldata expr = Except.ok exprIR) :
    AtomicArgIR scope exprIR := by
  cases expr <;> simp [exprEventArgAtomic] at hatomic
  case literal n =>
      refine Or.inl ⟨n % CompilationModel.uint256Modulus, ?_⟩
      simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm
  case param name =>
      refine Or.inr (Or.inl ⟨name, ?_, ?_⟩)
      · simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm
      · exact hinScope name (by simp [FunctionBody.exprBoundNames])
  case localVar name =>
      refine Or.inr (Or.inl ⟨name, ?_, ?_⟩)
      · simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm
      · exact hinScope name (by simp [FunctionBody.exprBoundNames])
  case caller =>
      exact Or.inr (Or.inr ⟨"caller", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case contractAddress =>
      exact Or.inr (Or.inr ⟨"address", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case txOrigin =>
      exact Or.inr (Or.inr ⟨"origin", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case msgValue =>
      exact Or.inr (Or.inr ⟨"callvalue", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case blockTimestamp =>
      exact Or.inr (Or.inr ⟨"timestamp", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case blockNumber =>
      exact Or.inr (Or.inr ⟨"number", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case chainid =>
      exact Or.inr (Or.inr ⟨"chainid", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case blobbasefee =>
      exact Or.inr (Or.inr ⟨"blobbasefee", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)
  case calldatasize =>
      exact Or.inr (Or.inr ⟨"calldatasize", by simpa [CompilationModel.compileExpr, CompilationModel.compileExprWithInternals, pure, Except.pure] using hcompile.symm⟩)

private theorem eventExprCompileCore_of_exprEventArgAtomic
    {expr : Expr}
    (hatomic : exprEventArgAtomic expr = true) :
    FunctionBody.ExprCompileCore expr := by
  cases expr <;> simp [exprEventArgAtomic] at hatomic <;> constructor

private theorem eventCompileExprList_atomic_shapes
    {fields : List Field} {scope : List String}
    {args : List Expr} {argExprs : List YulExpr}
    (hatomic : args.all exprEventArgAtomic = true)
    (hinScope : ∀ arg ∈ args, FunctionBody.exprBoundNamesInScope arg scope)
    (hcompile :
      CompilationModel.compileExprList fields .calldata args = Except.ok argExprs) :
    List.Forall₂ (fun argExpr _ => AtomicArgIR scope argExpr) argExprs args := by
  induction args generalizing argExprs with
  | nil =>
      simp [CompilationModel.compileExprList, CompilationModel.compileExprListWithInternals,
        pure, Except.pure] at hcompile
      cases hcompile
      exact .nil
  | cons arg rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hatomic
      have hheadScope := hinScope arg (by simp)
      have htailScope :
          ∀ tailArg ∈ rest, FunctionBody.exprBoundNamesInScope tailArg scope := by
        intro tailArg hmem
        exact hinScope tailArg (by simp [hmem])
      have hcore : FunctionBody.ExprCompileCore arg :=
        eventExprCompileCore_of_exprEventArgAtomic hatomic.1
      rcases FunctionBody.compileExpr_core_ok (fields := fields) hcore with
        ⟨argIR, hargIR⟩
      have htailCore :
          ∀ tailArg ∈ rest, FunctionBody.ExprCompileCore tailArg := by
        intro tailArg hmem
        exact eventExprCompileCore_of_exprEventArgAtomic
          ((List.all_eq_true.mp hatomic.2) tailArg hmem)
      rcases compileExprList_core_ok (fields := fields) htailCore with
        ⟨restIRs, hrestIRs⟩
      have hargIRInternal :
          CompilationModel.compileExprWithInternals fields .calldata [] arg = Except.ok argIR := by
        simpa [CompilationModel.compileExprWithInternals_nil_eq] using hargIR
      have hrestIRsInternal :
          CompilationModel.compileExprListWithInternals fields .calldata [] rest =
            Except.ok restIRs := by
        simpa [CompilationModel.compileExprListWithInternals_nil_eq] using hrestIRs
      simp [CompilationModel.compileExprList, CompilationModel.compileExprListWithInternals,
        hargIRInternal, hrestIRsInternal, Bind.bind, Except.bind, pure, Except.pure] at hcompile
      subst hcompile
      exact .cons
        (compileExpr_atomic_shape hatomic.1 hheadScope hargIR)
        (ih hatomic.2 htailScope hrestIRs)

/-! ## Stability of atomic argument IR under scratch effects -/

private theorem evalIRCall_nil_setVar
    (state : IRState) (name : String) (value : Nat) (func : String) :
    evalIRCall (state.setVar name value) func [] = evalIRCall state func [] := by
  simp [evalIRCall, evalIRExprs, IRState.setVar]

private theorem evalIRCall_nil_memory
    (state : IRState) (mem : Nat → Nat) (bytes : DenoteMemory.Memory) (func : String) :
    evalIRCall { state with memory := mem, byteMemory := bytes } func [] =
      evalIRCall state func [] := by
  simp [evalIRCall, evalIRExprs]

private theorem evalIRExpr_atomic_setVar
    {scope : List String}
    {exprIR : YulExpr}
    (hshape : AtomicArgIR scope exprIR)
    {name : String}
    (hname : name ∉ scope)
    (state : IRState)
    (value : Nat) :
    evalIRExpr (state.setVar name value) exprIR = evalIRExpr state exprIR := by
  rcases hshape with ⟨n, rfl⟩ | ⟨varName, rfl, hmem⟩ | ⟨func, rfl⟩
  · simp [evalIRExpr]
  · have hne : varName ≠ name := fun h => hname (h ▸ hmem)
    simp only [evalIRExpr]
    exact FunctionBody.getVar_setVar_ne state name varName value hne
  · simp only [evalIRExpr]
    exact evalIRCall_nil_setVar state name value func

private theorem evalIRExpr_atomic_memory
    {scope : List String}
    {exprIR : YulExpr}
    (hshape : AtomicArgIR scope exprIR)
    (state : IRState)
    (mem : Nat → Nat) (bytes : DenoteMemory.Memory) :
    evalIRExpr { state with memory := mem, byteMemory := bytes } exprIR =
      evalIRExpr state exprIR := by
  rcases hshape with ⟨n, rfl⟩ | ⟨varName, rfl, hmem⟩ | ⟨func, rfl⟩
  · simp [evalIRExpr]
  · simp [evalIRExpr, IRState.getVar]
  · simp only [evalIRExpr]
    exact evalIRCall_nil_memory state mem bytes func

private theorem eventForall₂_eval_atomic_setVar
    {scope : List String} {state : IRState}
    {exprIRs : List YulExpr} {values : List Nat}
    (hshapes : List.Forall₂ (fun exprIR _ => AtomicArgIR scope exprIR)
      exprIRs values)
    (hevals : List.Forall₂ (fun exprIR value => evalIRExpr state exprIR = some value)
      exprIRs values)
    {name : String} (hname : name ∉ scope) (newValue : Nat) :
    List.Forall₂
      (fun exprIR argValue =>
        evalIRExpr (state.setVar name newValue) exprIR = some argValue)
      exprIRs values := by
  induction hshapes with
  | nil => cases hevals; exact .nil
  | cons hshape hshapeTail ih =>
      cases hevals with
      | cons heval hevalTail =>
          exact .cons
            (by
              rw [evalIRExpr_atomic_setVar hshape hname state newValue]
              exact heval)
            (ih hevalTail)

private theorem eventForall₂_eval_atomic_memory
    {scope : List String} {state : IRState}
    {exprIRs : List YulExpr} {values : List Nat}
    (hshapes : List.Forall₂ (fun exprIR _ => AtomicArgIR scope exprIR)
      exprIRs values)
    (hevals : List.Forall₂ (fun exprIR value => evalIRExpr state exprIR = some value)
      exprIRs values)
    (mem : Nat → Nat) (bytes : DenoteMemory.Memory) :
    List.Forall₂
      (fun exprIR value =>
        evalIRExpr { state with memory := mem, byteMemory := bytes } exprIR = some value)
      exprIRs values := by
  induction hshapes with
  | nil => cases hevals; exact .nil
  | cons hshape hshapeTail ih =>
      cases hevals with
      | cons heval hevalTail =>
          exact .cons
            (by
              rw [evalIRExpr_atomic_memory hshape state mem bytes]
              exact heval)
            (ih hevalTail)

private theorem eventForall₂_eval_atomic_setVar_of_args
    {scope : List String} {state : IRState}
    {exprIRs : List YulExpr} {args : List Expr} {values : List Nat}
    (hshapes : List.Forall₂ (fun exprIR _ => AtomicArgIR scope exprIR)
      exprIRs args)
    (hevals : List.Forall₂ (fun exprIR value => evalIRExpr state exprIR = some value)
      exprIRs values)
    {name : String} (hname : name ∉ scope) (newValue : Nat) :
    List.Forall₂
      (fun exprIR argValue =>
        evalIRExpr (state.setVar name newValue) exprIR = some argValue)
      exprIRs values := by
  induction hshapes generalizing values with
  | nil =>
      cases hevals
      exact .nil
  | cons hshape hshapeTail ih =>
      cases hevals with
      | cons heval hevalTail =>
          exact .cons
            (by
              rw [evalIRExpr_atomic_setVar hshape hname state newValue]
              exact heval)
            (ih hevalTail)

private theorem eventForall₂_eval_atomic_memory_of_args
    {scope : List String} {state : IRState}
    {exprIRs : List YulExpr} {args : List Expr} {values : List Nat}
    (hshapes : List.Forall₂ (fun exprIR _ => AtomicArgIR scope exprIR)
      exprIRs args)
    (hevals : List.Forall₂ (fun exprIR value => evalIRExpr state exprIR = some value)
      exprIRs values)
    (mem : Nat → Nat) (bytes : DenoteMemory.Memory) :
    List.Forall₂
      (fun exprIR value =>
        evalIRExpr { state with memory := mem, byteMemory := bytes } exprIR = some value)
      exprIRs values := by
  induction hshapes generalizing values with
  | nil =>
      cases hevals
      exact .nil
  | cons hshape hshapeTail ih =>
      cases hevals with
      | cons heval hevalTail =>
          exact .cons
            (by
              rw [evalIRExpr_atomic_memory hshape state mem bytes]
              exact heval)
            (ih hevalTail)

/-! ## Per-statement step lemmas -/

private theorem eventExecIRStmt_let_step
    {state : IRState} {valueIR : YulExpr} {value : Nat}
    (name : String)
    (heval : evalIRExpr state valueIR = some value)
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state (YulStmt.let_ name valueIR) =
      .continue (state.setVar name value) := by
  simp [execIRStmt, heval]

private theorem eventExecIRStmt_mstore_step
    {state : IRState} {offsetExpr valExpr : YulExpr} {offset val : Nat}
    (hoff : evalIRExpr state offsetExpr = some offset)
    (hval : evalIRExpr state valExpr = some val)
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state
        (YulStmt.exprStmt (YulExpr.call "mstore" [offsetExpr, valExpr])) =
      .continue (state.writePhysicalMemoryValue (offset % Compiler.Constants.evmModulus) val) := by
  simp [execIRStmt, hoff, hval]

private theorem eventExecIRStmt_log1_step
    {state : IRState} {args : List YulExpr} {offset size topic0 : Nat}
    (heval : evalIRExprs state args = some [offset, size, topic0])
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state (YulStmt.exprStmt (YulExpr.call "log1" args)) =
      .continue (state.appendYulLog offset size [topic0]) := by
  simp [execIRStmt, isYulLogName, heval]

private theorem eventExecIRStmt_log2_step
    {state : IRState} {args : List YulExpr} {offset size topic0 topic1 : Nat}
    (heval : evalIRExprs state args = some [offset, size, topic0, topic1])
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state (YulStmt.exprStmt (YulExpr.call "log2" args)) =
      .continue (state.appendYulLog offset size [topic0, topic1]) := by
  simp [execIRStmt, isYulLogName, heval]

private theorem eventExecIRStmt_log3_step
    {state : IRState} {args : List YulExpr} {offset size topic0 topic1 topic2 : Nat}
    (heval : evalIRExprs state args = some [offset, size, topic0, topic1, topic2])
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state (YulStmt.exprStmt (YulExpr.call "log3" args)) =
      .continue (state.appendYulLog offset size [topic0, topic1, topic2]) := by
  simp [execIRStmt, isYulLogName, heval]

private theorem eventExecIRStmt_log4_step
    {state : IRState} {args : List YulExpr}
    {offset size topic0 topic1 topic2 topic3 : Nat}
    (heval : evalIRExprs state args =
      some [offset, size, topic0, topic1, topic2, topic3])
    (extraFuel : Nat) :
    execIRStmt (extraFuel + 1) state (YulStmt.exprStmt (YulExpr.call "log4" args)) =
      .continue (state.appendYulLog offset size
        [topic0, topic1, topic2, topic3]) := by
  simp [execIRStmt, isYulLogName, heval]

/-! ## Event signature scratch stores -/

private theorem eventStorePtr_continue
    {state : IRState} {ptr : Nat}
    (hptr : state.memory Compiler.Constants.freeMemoryPointer = ptr) :
    StmtsContinueFromTo state
      [YulStmt.let_ "__evt_ptr"
        (YulExpr.call "mload" [YulExpr.lit Compiler.Constants.freeMemoryPointer])]
      (state.setVar "__evt_ptr" ptr) := by
  refine ⟨state.setVar "__evt_ptr" ptr, ?_, rfl⟩
  intro extraFuel
  apply eventExecIRStmt_let_step
  simp [evalIRExpr, evalIRExprs, evalIRCall, hptr]

private theorem eventLegacy_append
    {front back : List YulStmt}
    (hfront : LegacyCompatibleExternalStmtList front)
    (hback : LegacyCompatibleExternalStmtList back) :
    LegacyCompatibleExternalStmtList (front ++ back) := by
  induction front generalizing back with
  | nil =>
      cases hfront
      simpa using hback
  | cons stmt rest ih =>
      cases hfront with
      | comment msg _ hrest =>
          exact .comment msg (rest ++ back) (ih hrest hback)
      | let_ name value _ hrest =>
          exact .let_ name value (rest ++ back) (ih hrest hback)
      | assign name value _ hrest =>
          exact .assign name value (rest ++ back) (ih hrest hback)
      | exprStmt value _ hrest =>
          exact .exprStmt value (rest ++ back) (ih hrest hback)
      | if_ cond body _ hbody hrest =>
          exact .if_ cond body (rest ++ back) hbody (ih hrest hback)
      | block body _ hbody hrest =>
          exact .block body (rest ++ back) hbody (ih hrest hback)
      | for_ init cond post body _ hinit hpost hbody hrest =>
          exact .for_ init cond post body (rest ++ back) hinit hpost hbody
            (ih hrest hback)
      | funcDef name params rets body _ hbody hrest =>
          exact .funcDef name params rets body (rest ++ back) hbody
            (ih hrest hback)

private theorem eventLegacy_singleton_let (name : String) (value : YulExpr) :
    LegacyCompatibleExternalStmtList [YulStmt.let_ name value] :=
  .let_ name value [] .nil

private theorem eventLegacy_singleton_expr (value : YulExpr) :
    LegacyCompatibleExternalStmtList [YulStmt.exprStmt value] :=
  .exprStmt value [] .nil

private theorem eventIRState_set_memory_eq_self
    (state : IRState) {mem : Nat → Nat}
    (hmem : ∀ offset, mem offset = state.memory offset) :
    { state with memory := mem } = state := by
  cases state
  simp only
  congr
  funext offset
  exact hmem offset

/-- The IR state whose word view and physical carrier are those of a source
world; every other component is unchanged. -/
private def eventWithWorldMemory (state : IRState) (world : Verity.ContractState) : IRState :=
  { state with
      memory := fun offset => (world.memory offset).val
      byteMemory := world.byteMemory }

private theorem eventWithWorldMemory_self {state : IRState} {world : Verity.ContractState}
    (hmem : ∀ offset, state.memory offset = (world.memory offset).val)
    (hbytes : state.byteMemory = world.byteMemory) :
    eventWithWorldMemory state world = state := by
  cases state
  simp only [eventWithWorldMemory] at hbytes ⊢
  rw [← hbytes]
  congr
  funext offset
  exact (hmem offset).symm

@[simp] private theorem eventWithWorldMemory_twice (state : IRState)
    (first second : Verity.ContractState) :
    eventWithWorldMemory (eventWithWorldMemory state first) second =
      eventWithWorldMemory state second := rfl

@[simp] private theorem eventWithWorldMemory_getVar (state : IRState)
    (world : Verity.ContractState) (name : String) :
    (eventWithWorldMemory state world).getVar name = state.getVar name := rfl

private theorem eventWithWorldMemory_setVar (state : IRState)
    (world : Verity.ContractState) (name : String) (value : Nat) :
    (eventWithWorldMemory state world).setVar name value =
      eventWithWorldMemory (state.setVar name value) world := rfl

/-- An IR `mstore` on a carrier shared with a source world is the same
physical write on that world. -/
private theorem eventWithWorldMemory_write (state : IRState) (world : Verity.ContractState)
    (offset value : Nat) (hbytes : state.byteMemory = world.byteMemory) :
    state.writePhysicalMemoryValue offset value =
      eventWithWorldMemory state
        (world.writePhysicalMemoryValue offset (Verity.Core.Uint256.ofNat value)) := by
  unfold eventWithWorldMemory IRState.writePhysicalMemoryValue IRState.installPhysicalMemory
    Verity.ContractState.writePhysicalMemoryValue Verity.ContractState.writePhysicalMemoryWord
    Verity.ContractState.installPhysicalMemory
  rw [hbytes]

/-- The scratch stores only touch memory: every other world component is the
input's. -/
private theorem eventSignatureScratch_memory_update :
    ∀ (words : List Nat) (ptr idx : Nat) (world : Verity.ContractState),
      { world with
          memory := (SourceSemantics.writeEventSignatureScratchFrom words ptr idx world).memory
          byteMemory :=
            (SourceSemantics.writeEventSignatureScratchFrom words ptr idx world).byteMemory } =
        SourceSemantics.writeEventSignatureScratchFrom words ptr idx world
  | [], _, _, _ => rfl
  | word :: words, ptr, idx, world => by
      simp only [SourceSemantics.writeEventSignatureScratchFrom]
      rw [← eventSignatureScratch_memory_update words ptr (idx + 1)]
      rfl

private theorem eventWriteUnindexedScratch_memory_update :
    ∀ {params : List EventParam} {values : List Nat} {ptr idx : Nat}
      {world world' : Verity.ContractState},
      SourceSemantics.writeUnindexedEventScratchFrom params values ptr idx world = some world' →
      { world with memory := world'.memory, byteMemory := world'.byteMemory } = world'
  | [], [], _, _, _, _, hwrite => by
      simp only [SourceSemantics.writeUnindexedEventScratchFrom, Option.some.injEq] at hwrite
      subst hwrite
      rfl
  | param :: params, value :: values, ptr, idx, world, world', hwrite => by
      simp only [SourceSemantics.writeUnindexedEventScratchFrom] at hwrite
      have htail := eventWriteUnindexedScratch_memory_update hwrite
      rw [← htail]
      split <;> rfl
  | [], _ :: _, _, _, _, _, hwrite => by
      simp [SourceSemantics.writeUnindexedEventScratchFrom] at hwrite
  | _ :: _, [], _, _, _, _, hwrite => by
      simp [SourceSemantics.writeUnindexedEventScratchFrom] at hwrite

private def eventSignatureStoreStmtsFromWords :
    List Nat → Nat → List YulStmt
  | [], _ => []
  | word :: rest, startIdx =>
    YulStmt.exprStmt (YulExpr.call "mstore" [
      YulExpr.call "add" [
        YulExpr.ident "__evt_ptr",
        YulExpr.lit (startIdx * 32)
      ],
      YulExpr.hex word
    ]) :: eventSignatureStoreStmtsFromWords rest (startIdx + 1)

private def eventSignatureStoreStmtsFromChunks
    (chunks : List (List UInt8)) (startIdx : Nat) : List YulStmt :=
  (chunks.zipIdx startIdx).map fun (chunk, idx) =>
    YulStmt.exprStmt (YulExpr.call "mstore" [
      YulExpr.call "add" [
        YulExpr.ident "__evt_ptr",
        YulExpr.lit (idx * 32)
      ],
      YulExpr.hex (wordFromBytes chunk)
    ])

private theorem eventEvalIRExpr_evtPtr_add
    {state : IRState} {ptr idx : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr) :
    evalIRExpr state
        (YulExpr.call "add" [
          YulExpr.ident "__evt_ptr",
          YulExpr.lit (idx * 32)
        ]) =
      some ((ptr + idx * 32) % Compiler.Constants.evmModulus) := by
  exact FunctionBody.evalIRExpr_add_of_eval
    (state := state)
    (lhs := YulExpr.ident "__evt_ptr")
    (rhs := YulExpr.lit (idx * 32))
    (a := ptr)
    (b := idx * 32)
    (by simpa [evalIRExpr] using hptr)
    (by simp [evalIRExpr])

private theorem eventSignatureStoreStmtsFromWords_cons
    (word : Nat) (words : List Nat) (startIdx : Nat) :
    eventSignatureStoreStmtsFromWords (word :: words) startIdx =
      YulStmt.exprStmt (YulExpr.call "mstore" [
        YulExpr.call "add" [
          YulExpr.ident "__evt_ptr",
          YulExpr.lit (startIdx * 32)
        ],
        YulExpr.hex word
      ]) :: eventSignatureStoreStmtsFromWords words (startIdx + 1) := by
  rfl

private theorem eventSignatureStoreStmtsFromChunks_eq_words
    (chunks : List (List UInt8)) (startIdx : Nat) :
    eventSignatureStoreStmtsFromChunks chunks startIdx =
      eventSignatureStoreStmtsFromWords (chunks.map wordFromBytes) startIdx := by
  induction chunks generalizing startIdx with
  | nil =>
      simp [eventSignatureStoreStmtsFromChunks, eventSignatureStoreStmtsFromWords]
  | cons chunk rest ih =>
      simp [eventSignatureStoreStmtsFromChunks, eventSignatureStoreStmtsFromWords]
      exact ih (startIdx + 1)

private theorem eventSignatureStoreStmtsFromWords_legacy
    (words : List Nat) (startIdx : Nat) :
    LegacyCompatibleExternalStmtList
      (eventSignatureStoreStmtsFromWords words startIdx) := by
  induction words generalizing startIdx with
  | nil =>
      simp [eventSignatureStoreStmtsFromWords]
      exact .nil
  | cons word rest ih =>
      rw [eventSignatureStoreStmtsFromWords_cons]
      exact .exprStmt _ _ (ih (startIdx + 1))

private theorem eventSignatureStoreStmtsFromChunks_legacy
    (chunks : List (List UInt8)) (startIdx : Nat) :
    LegacyCompatibleExternalStmtList
      (eventSignatureStoreStmtsFromChunks chunks startIdx) := by
  rw [eventSignatureStoreStmtsFromChunks_eq_words]
  exact eventSignatureStoreStmtsFromWords_legacy _ _

private theorem eventSignatureScratchStores_continue {state : IRState}
    {world : Verity.ContractState} {ptr startIdx : Nat} {words : List Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (hmem : ∀ offset, state.memory offset = (world.memory offset).val)
    (hbytes : state.byteMemory = world.byteMemory) :
    StmtsContinueFromTo state (eventSignatureStoreStmtsFromWords words startIdx)
      (eventWithWorldMemory state
        (SourceSemantics.writeEventSignatureScratchFrom words ptr startIdx world)) := by
  induction words generalizing state world startIdx with
  | nil =>
      simpa only [eventSignatureStoreStmtsFromWords,
        SourceSemantics.writeEventSignatureScratchFrom, StmtsContinueFromTo] using
        (eventWithWorldMemory_self hmem hbytes).symm
  | cons word rest ih =>
      rw [eventSignatureStoreStmtsFromWords_cons]
      have hoff := eventEvalIRExpr_evtPtr_add (state := state) (ptr := ptr) (idx := startIdx) hptr
      have hval : evalIRExpr state (YulExpr.hex word) = some word := by simp [evalIRExpr]
      let world' := world.writePhysicalMemoryValue
        ((ptr + startIdx * 32) % Compiler.Constants.evmModulus) (word : Verity.Core.Uint256)
      refine ⟨eventWithWorldMemory state world', ?_, ?_⟩
      · intro extraFuel
        rw [eventExecIRStmt_mstore_step hoff hval extraFuel, Nat.mod_mod,
          eventWithWorldMemory_write state world _ word hbytes]
      · simpa [SourceSemantics.writeEventSignatureScratchFrom, world'] using
          ih (state := eventWithWorldMemory state world') (world := world')
            (startIdx := startIdx + 1) (by simpa using hptr) (fun _ => rfl) rfl

private theorem eventSignatureTopic_of_memorySliceWords_eq
    {eventDef : EventDef} {memory : Nat → Nat} {ptr : Nat}
    (hslice :
      memorySliceWords memory ptr (bytesFromString (eventSignature eventDef)).length =
        memorySliceWords (SourceSemantics.eventSignatureMemory eventDef) 0
          (bytesFromString (eventSignature eventDef)).length) :
    abstractKeccakMemorySlice memory ptr
        (bytesFromString (eventSignature eventDef)).length =
      SourceSemantics.eventSignatureTopic eventDef := by
  have hbytes :
      irMemorySliceBytesBE memory ptr (bytesFromString (eventSignature eventDef)).length =
        irMemorySliceBytesBE (SourceSemantics.eventSignatureMemory eventDef) 0
          (bytesFromString (eventSignature eventDef)).length := by
    simp only [irMemorySliceBytesBE]
    rw [hslice]
  unfold abstractKeccakMemorySlice SourceSemantics.eventSignatureTopic
  rw [hbytes]
  rfl

private theorem eventEvalIRExpr_topic0
    {state : IRState} {eventDef : EventDef} {ptr : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (hslice :
      memorySliceWords state.memory ptr (bytesFromString (eventSignature eventDef)).length =
        memorySliceWords (SourceSemantics.eventSignatureMemory eventDef) 0
          (bytesFromString (eventSignature eventDef)).length) :
    evalIRExpr state
        (YulExpr.call "keccak256" [
          YulExpr.ident "__evt_ptr",
          YulExpr.lit (bytesFromString (eventSignature eventDef)).length
        ]) =
      some (SourceSemantics.eventSignatureTopic eventDef) := by
  simp [evalIRExpr, evalIRCall, evalIRExprs, hptr,
    eventSignatureTopic_of_memorySliceWords_eq hslice]

/-! ## Word normalization bridge

The compiled `normalizeEventWord` masking matches the source-side
`normalizeEventValue` on every proof-supported scalar parameter type. -/

private theorem land_mod_evm_right (a b : Nat) :
    (a % Compiler.Constants.evmModulus) &&& (b % Compiler.Constants.evmModulus) =
      (a % Compiler.Constants.evmModulus) &&& b := by
  rw [show Compiler.Constants.evmModulus = 2 ^ 256 by rfl]
  rw [← Nat.and_two_pow_sub_one_eq_mod b 256, ← Nat.land_assoc,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by
    rw [Nat.land_comm]
    exact Nat.and_lt_two_pow b (Nat.mod_lt a (by positivity)))

private theorem uint256OfNat_mod_evm (n : Nat) :
    Verity.Core.Uint256.ofNat (n % Compiler.Constants.evmModulus) =
      Verity.Core.Uint256.ofNat n := by
  apply Verity.Core.Uint256.ext
  simp [Verity.Core.Uint256.modulus, Compiler.Constants.evmModulus,
    Verity.Core.UINT256_MODULUS, Nat.mod_mod]

private theorem eventEvalIRExpr_normalizeEventWord_uint8
    {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value) :
    evalIRExpr state (normalizeEventWord ParamType.uint8 exprIR) =
      some (SourceSemantics.normalizeEventValue ParamType.uint8 value) := by
  have h255 : (255 : Nat) % Compiler.Constants.evmModulus = 255 :=
    Nat.mod_eq_of_lt (by norm_num [Compiler.Constants.evmModulus])
  simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
    SourceSemantics.uint8Modulus, evalIRExpr, evalIRCall, evalIRExprs,
    Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
    heval, h255]

private theorem eventEvalIRExpr_normalizeEventWord_uint16
    {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value) :
    evalIRExpr state (normalizeEventWord ParamType.uint16 exprIR) =
      some (SourceSemantics.normalizeEventValue ParamType.uint16 value) := by
  have h65535 : (65535 : Nat) % Compiler.Constants.evmModulus = 65535 :=
    Nat.mod_eq_of_lt (by norm_num [Compiler.Constants.evmModulus])
  simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
    evalIRExpr, evalIRCall, evalIRExprs,
    Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
    heval, h65535]

private theorem eventEvalIRExpr_normalizeEventWord_address
    {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value) :
    evalIRExpr state (normalizeEventWord ParamType.address exprIR) =
      some (SourceSemantics.normalizeEventValue ParamType.address value) := by
  have hmask : Compiler.Constants.addressMask % Compiler.Constants.evmModulus =
      Compiler.Constants.addressMask :=
    Nat.mod_eq_of_lt
      (by norm_num [Compiler.Constants.addressMask, Compiler.Constants.evmModulus])
  simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
    evalIRExpr, evalIRCall, evalIRExprs,
    Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
    heval, hmask]

private theorem eventEvalIRExpr_normalizeEventWord_bool
    {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value) :
    evalIRExpr state (normalizeEventWord ParamType.bool exprIR) =
      some (SourceSemantics.normalizeEventValue ParamType.bool value) := by
  have hone : (1 : Nat) % Compiler.Constants.evmModulus = 1 :=
    Nat.mod_eq_of_lt (by norm_num [Compiler.Constants.evmModulus])
  by_cases hzero : value % Compiler.Constants.evmModulus = 0 <;>
    simp [normalizeEventWord, CompilationModel.yulToBool,
      SourceSemantics.normalizeEventValue, evalIRExpr, evalIRCall, evalIRExprs,
      Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
      heval, hzero, hone]

private theorem eventEvalIRExpr_normalizeEventWord_uintN
    (bits : Nat) {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value)
    (hlt : value < Compiler.Constants.evmModulus) :
    evalIRExpr state (normalizeEventWord (.uintN bits) exprIR) =
      some (SourceSemantics.normalizeEventValue (.uintN bits) value) := by
  have hvalue : value % Compiler.Constants.evmModulus = value := Nat.mod_eq_of_lt hlt
  simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
    evalIRExpr, evalIRCall, evalIRExprs,
    Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
    heval, hvalue]
  nth_rewrite 1 [← hvalue]
  rw [land_mod_evm_right, Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg (fun n => n % 2 ^ bits) hvalue

private theorem eventEvalIRExpr_normalizeEventWord_bytesN
    (bytes : Nat) {state : IRState} {exprIR : YulExpr} {value : Nat}
    (heval : evalIRExpr state exprIR = some value)
    (hlt : value < Compiler.Constants.evmModulus) :
    evalIRExpr state (normalizeEventWord (.bytesN bytes) exprIR) =
      some (SourceSemantics.normalizeEventValue (.bytesN bytes) value) := by
  have hvalue : value % Compiler.Constants.evmModulus = value := Nat.mod_eq_of_lt hlt
  simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
    evalIRExpr, evalIRCall, evalIRExprs,
    Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
    heval, hvalue]
  nth_rewrite 1 [← hvalue]
  rw [land_mod_evm_right, hvalue]

private theorem eventEvalIRExpr_normalizeEventWord :
    ∀ (ty : ParamType) {state : IRState} {exprIR : YulExpr} {value : Nat},
      eventParamScalarProofSupported ty = true →
      evalIRExpr state exprIR = some value →
      value < Compiler.Constants.evmModulus →
      evalIRExpr state (normalizeEventWord ty exprIR) =
        some (SourceSemantics.normalizeEventValue ty value)
  | .uint256, _, _, _, _, heval, hlt => by
      simpa [normalizeEventWord, SourceSemantics.normalizeEventValue,
        Nat.mod_eq_of_lt hlt] using heval
  | .int256, _, _, _, _, heval, hlt => by
      simpa [normalizeEventWord, SourceSemantics.normalizeEventValue,
        Nat.mod_eq_of_lt hlt] using heval
  | .bytes32, _, _, _, _, heval, hlt => by
      simpa [normalizeEventWord, SourceSemantics.normalizeEventValue,
        Nat.mod_eq_of_lt hlt] using heval
  | .uint8, _, _, _, _, heval, _ => eventEvalIRExpr_normalizeEventWord_uint8 heval
  | .uint16, _, _, _, _, heval, _ => eventEvalIRExpr_normalizeEventWord_uint16 heval
  | .uintN bits, _, _, _, _, heval, hlt =>
      eventEvalIRExpr_normalizeEventWord_uintN bits heval hlt
  | .bytesN bytes, _, _, _, _, heval, hlt =>
      eventEvalIRExpr_normalizeEventWord_bytesN bytes heval hlt
  | .intN _, _, _, _, _, heval, hlt => by
      simp [normalizeEventWord, SourceSemantics.normalizeEventValue,
        evalIRExpr, evalIRCall, evalIRExprs,
        Compiler.Proofs.YulGeneration.Backends.evalBuiltinCallWithEvmYulLeanContext,
        heval, Nat.mod_eq_of_lt hlt, uint256OfNat_mod_evm]
  | .address, _, _, _, _, heval, _ => eventEvalIRExpr_normalizeEventWord_address heval
  | .bool, _, _, _, _, heval, _ => eventEvalIRExpr_normalizeEventWord_bool heval
  | .newtypeOf _ baseType, _, _, _, hsupport, heval, hlt => by
      have hbase : eventParamScalarProofSupported baseType = true := by
        simpa [eventParamScalarProofSupported, eventParamScalarCompileSupported]
          using hsupport
      simpa [normalizeEventWord, SourceSemantics.normalizeEventValue]
        using eventEvalIRExpr_normalizeEventWord baseType hbase heval hlt
  | .string, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .tuple _, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .array _, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .fixedArray _ _, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .bytes, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .adt _ _, _, _, _, hsupport, _, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport

/-! ## Unindexed scalar scratch stores -/

private theorem eventNormalizeEventValue_lt_evmModulus :
    ∀ (ty : ParamType) (value : Nat),
      eventParamScalarProofSupported ty = true →
      value < Compiler.Constants.evmModulus →
      SourceSemantics.normalizeEventValue ty value < Compiler.Constants.evmModulus
  | .uint256, value, _, hlt => by
      simpa [SourceSemantics.normalizeEventValue,
        SourceSemantics.wordNormalize, Nat.mod_eq_of_lt hlt]
  | .int256, value, _, hlt => by
      simpa [SourceSemantics.normalizeEventValue,
        SourceSemantics.wordNormalize, Nat.mod_eq_of_lt hlt]
  | .bytes32, value, _, hlt => by
      simpa [SourceSemantics.normalizeEventValue,
        SourceSemantics.wordNormalize, Nat.mod_eq_of_lt hlt]
  | .uint8, value, _, _
  | .uint16, value, _, _
  | .address, value, _, _ => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .uintN _, value, _, _
  | .bytesN _, value, _, _ => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .intN _, value, _, _ => by
      exact (Verity.Core.Uint256.signextend
        (Verity.Core.Uint256.ofNat _) (Verity.Core.Uint256.ofNat _)).isLt
  | .bool, value, _, _ => by
      by_cases hzero :
          value % Compiler.Constants.evmModulus = 0 <;>
        simp [SourceSemantics.normalizeEventValue, hzero,
          SourceSemantics.wordNormalize, Compiler.Constants.evmModulus]
  | .newtypeOf _ baseType, value, hsupport, hlt => by
      have hbase : eventParamScalarProofSupported baseType = true := by
        simpa [eventParamScalarProofSupported, eventParamScalarCompileSupported]
          using hsupport
      simpa [SourceSemantics.normalizeEventValue]
        using eventNormalizeEventValue_lt_evmModulus baseType value hbase hlt
  | .string, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .tuple _, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .array _, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .fixedArray _ _, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .bytes, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport
  | .adt _ _, _, hsupport, _ => by
      simp [eventParamScalarProofSupported, eventParamScalarCompileSupported] at hsupport

private theorem eventNormalizeEventValue_lt_evmModulus_any :
    ∀ (ty : ParamType) (value : Nat),
      SourceSemantics.normalizeEventValue ty value < Compiler.Constants.evmModulus
  | .uint256, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .int256, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .bytes32, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .uint8, value => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .uint16, value => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .uintN _, value
  | .bytesN _, value => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .intN _, value => by
      exact (Verity.Core.Uint256.signextend
        (Verity.Core.Uint256.ofNat _) (Verity.Core.Uint256.ofNat _)).isLt
  | .address, value => by
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (FunctionBody.wordNormalize_lt_evmModulus value)
  | .bool, value => by
      by_cases hzero :
          value % Compiler.Constants.evmModulus = 0 <;>
        simp [SourceSemantics.normalizeEventValue, hzero,
          SourceSemantics.wordNormalize, Compiler.Constants.evmModulus]
  | .newtypeOf _ baseType, value => by
      simpa [SourceSemantics.normalizeEventValue]
        using eventNormalizeEventValue_lt_evmModulus_any baseType value
  | .string, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .tuple _, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .array _, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .fixedArray _ _, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .bytes, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value
  | .adt _ _, value => by
      exact FunctionBody.wordNormalize_lt_evmModulus value

private theorem eventUnindexedStore_one_continue
    {state : IRState} {world : Verity.ContractState}
    {ptr wordIdx value : Nat} {ty : ParamType} {argExpr : YulExpr}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (heval : evalIRExpr state argExpr = some value)
    (hsupport : eventParamScalarProofSupported ty = true)
    (hvalueLt : value < Compiler.Constants.evmModulus)
    (hbytes : state.byteMemory = world.byteMemory) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call "mstore" [
        YulExpr.call "add" [YulExpr.ident "__evt_ptr", YulExpr.lit (wordIdx * 32)],
        normalizeEventWord ty argExpr
      ])]
      (eventWithWorldMemory state
        (world.writePhysicalMemoryValue ((ptr + wordIdx * 32) % Compiler.Constants.evmModulus)
          (SourceSemantics.normalizeEventValue ty value : Verity.Core.Uint256))) := by
  have hoff := eventEvalIRExpr_evtPtr_add
    (state := state) (ptr := ptr) (idx := wordIdx) hptr
  have hval := eventEvalIRExpr_normalizeEventWord ty hsupport heval hvalueLt
  refine ⟨_, ?_, rfl⟩
  intro extraFuel
  rw [eventExecIRStmt_mstore_step hoff hval extraFuel, Nat.mod_mod,
    eventWithWorldMemory_write state world _ _ hbytes]

private def EventUnindexedEntryOk (scope : List String) (state : IRState) :
    (EventParam × Expr × YulExpr) → Nat → Prop
  | (param, _, argExpr), value =>
      evalIRExpr state argExpr = some value ∧
      eventParamScalarProofSupported param.ty = true ∧
      value < Compiler.Constants.evmModulus ∧
      AtomicArgIR scope argExpr ∧
      eventHeadWordSize param.ty = 32 ∧
      (param.kind == EventParamKind.unindexed) = true

private theorem eventUnindexedEntryOk_memory
    {scope : List String} {state : IRState} {world : Verity.ContractState}
    {entry : EventParam × Expr × YulExpr} {value : Nat}
    (hok : EventUnindexedEntryOk scope state entry value) :
    EventUnindexedEntryOk scope (eventWithWorldMemory state world) entry value := by
  rcases entry with ⟨param, srcExpr, argExpr⟩
  rcases hok with ⟨heval, hsupport, hlt, hshape, hsize, hkind⟩
  exact ⟨(evalIRExpr_atomic_memory hshape state _ _).trans heval,
    hsupport, hlt, hshape, hsize, hkind⟩

private theorem eventUnindexedEntriesOk_memory
    {scope : List String} {state : IRState} {world : Verity.ContractState}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hrel : List.Forall₂ (EventUnindexedEntryOk scope state) entries values) :
    List.Forall₂ (EventUnindexedEntryOk scope (eventWithWorldMemory state world))
      entries values := by
  induction hrel with
  | nil => exact .nil
  | cons hok htail ih =>
      exact .cons (eventUnindexedEntryOk_memory hok) ih

private theorem eventFoldl_add_start (xs : List Nat) (start : Nat) :
    xs.foldl (fun acc value => acc + value) start =
      start + xs.foldl (fun acc value => acc + value) 0 := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
      simp
      rw [ih (start + x), ih x]
      omega

private theorem eventUnindexedHeadSize_eq_values
    {scope : List String} {state : IRState}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hrel : List.Forall₂ (EventUnindexedEntryOk scope state) entries values) :
    eventUnindexedHeadSize entries = 32 * values.length := by
  induction hrel with
  | nil =>
      simp [eventUnindexedHeadSize]
  | cons hok htail ih =>
      rcases hok with ⟨_, _, _, _, hsize, _⟩
      simp only [eventUnindexedHeadSize] at ih ⊢
      simp only [List.map_cons, List.foldl_cons]
      rw [hsize, eventFoldl_add_start, ih]
      simp
      omega

private theorem eventScalarUnindexedStoresFrom_legacy
    (entries : List (EventParam × Expr × YulExpr)) (headOffset : Nat) :
    LegacyCompatibleExternalStmtList
      (scalarEventUnindexedStoresFrom entries headOffset) := by
  induction entries generalizing headOffset with
  | nil =>
      simp [scalarEventUnindexedStoresFrom]
      exact .nil
  | cons entry rest ih =>
      rcases entry with ⟨param, srcExpr, argExpr⟩
      simp [scalarEventUnindexedStoresFrom]
      exact .exprStmt _ _ (ih (headOffset + eventHeadWordSize param.ty))

theorem eventCompiledScalarEmit_legacy
    (eventDef : EventDef) (args : List Expr) (argExprs : List YulExpr) :
    LegacyCompatibleExternalStmtList
      (compileScalarEmitFromCompiledArgs eventDef args argExprs) := by
  let zipped := eventZippedWithSource eventDef args argExprs
  let unindexed := eventUnindexedArgs zipped
  let sigBytes := bytesFromString (eventSignature eventDef)
  let sigStores := eventSignatureStoreStmtsFromChunks (chunkBytes32 sigBytes) 0
  let topic0Store := YulStmt.let_ "__evt_topic0"
    (YulExpr.call "keccak256" [YulExpr.ident "__evt_ptr", YulExpr.lit sigBytes.length])
  let unindexedStores := scalarEventUnindexedStores unindexed
  let logStmt := YulStmt.exprStmt (YulExpr.call (eventLogFunction (eventIndexedArgs zipped).length)
    (eventLogArgs (YulExpr.lit (eventUnindexedHeadSize unindexed))
      (scalarEventIndexedTopicParts (eventIndexedArgs zipped))))
  have hbody : LegacyCompatibleExternalStmtList
      ([YulStmt.let_ "__evt_ptr"
        (YulExpr.call "mload" [YulExpr.lit Compiler.Constants.freeMemoryPointer])] ++
        sigStores ++ [topic0Store] ++ unindexedStores ++ [logStmt]) := by
    simpa [List.append_assoc] using (@eventLegacy_append
      [YulStmt.let_ "__evt_ptr"
        (YulExpr.call "mload" [YulExpr.lit Compiler.Constants.freeMemoryPointer])]
      (sigStores ++ ([topic0Store] ++ unindexedStores ++ [logStmt]))
      (eventLegacy_singleton_let _ _)
      (@eventLegacy_append sigStores
        ([topic0Store] ++ unindexedStores ++ [logStmt])
        (eventSignatureStoreStmtsFromChunks_legacy _ _)
        (@eventLegacy_append [topic0Store] (unindexedStores ++ [logStmt])
          (eventLegacy_singleton_let _ _)
          (@eventLegacy_append unindexedStores [logStmt]
            (eventScalarUnindexedStoresFrom_legacy _ _)
            (eventLegacy_singleton_expr _)))))
  simpa [compileScalarEmitFromCompiledArgs, scalarEventUnindexedStores,
    eventSignatureStoreStmtsFromChunks, zipped, unindexed, sigBytes, sigStores,
    topic0Store, unindexedStores, logStmt] using
    (LegacyCompatibleExternalStmtList.block _ _ hbody .nil)

private def eventUnindexedNextWorld
    (world : Verity.ContractState)
    (ptr wordIdx : Nat) (ty : ParamType) (value : Nat) : Verity.ContractState :=
  world.writePhysicalMemoryValue ((ptr + wordIdx * 32) % Compiler.Constants.evmModulus)
    (SourceSemantics.normalizeEventValue ty value : Verity.Core.Uint256)

private theorem eventUnindexedStores_cons_continue
    {scope : List String} {state : IRState}
    {srcWorld srcWorld' : Verity.ContractState}
    {ptr wordIdx value : Nat} {param : EventParam} {srcExpr : Expr}
    {argExpr : YulExpr} {rest : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (hbytes : state.byteMemory = srcWorld.byteMemory)
    (hok : EventUnindexedEntryOk scope state (param, srcExpr, argExpr) value)
    (hwriteTail : SourceSemantics.writeUnindexedEventScratchFrom
        (rest.map (fun entry => entry.1)) values ptr (wordIdx + 1)
        (eventUnindexedNextWorld srcWorld ptr wordIdx param.ty value) = some srcWorld')
    (htailContinue : StmtsContinueFromTo
        (eventWithWorldMemory state (eventUnindexedNextWorld srcWorld ptr wordIdx param.ty value))
        (scalarEventUnindexedStoresFrom rest ((wordIdx + 1) * 32))
        (eventWithWorldMemory state srcWorld')) :
    SourceSemantics.writeUnindexedEventScratchFrom
        (((param, srcExpr, argExpr) :: rest).map (fun entry => entry.1))
        (value :: values) ptr wordIdx srcWorld = some srcWorld' ∧
      StmtsContinueFromTo state
        (scalarEventUnindexedStoresFrom ((param, srcExpr, argExpr) :: rest)
          (wordIdx * 32))
        (eventWithWorldMemory state srcWorld') := by
  rcases hok with ⟨heval, hsupport, hlt, hshape, hsize, hkind⟩
  constructor
  · simpa [SourceSemantics.writeUnindexedEventScratchFrom, hkind,
      eventUnindexedNextWorld] using hwriteTail
  · have hstmt :
        scalarEventUnindexedStoresFrom ((param, srcExpr, argExpr) :: rest)
            (wordIdx * 32) =
          YulStmt.exprStmt (YulExpr.call "mstore" [
            YulExpr.call "add" [
              YulExpr.ident "__evt_ptr", YulExpr.lit (wordIdx * 32)],
            normalizeEventWord param.ty argExpr]) ::
          scalarEventUnindexedStoresFrom rest ((wordIdx + 1) * 32) := by
      have hoff : wordIdx * 32 + eventHeadWordSize param.ty =
          (wordIdx + 1) * 32 := by
        rw [hsize]
        omega
      simp [scalarEventUnindexedStoresFrom, hoff]
    rw [hstmt]
    exact StmtsContinueFromTo_append
      (eventUnindexedStore_one_continue
        (state := state) (world := srcWorld) (ptr := ptr)
        (wordIdx := wordIdx) (value := value)
        (ty := param.ty) (argExpr := argExpr)
        hptr heval hsupport hlt hbytes)
      htailContinue

private theorem eventUnindexedStores_continue
    {scope : List String} {state : IRState}
    {srcWorld : Verity.ContractState} {ptr wordIdx : Nat}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (hmem : ∀ offset, state.memory offset = (srcWorld.memory offset).val)
    (hbytes : state.byteMemory = srcWorld.byteMemory)
    (hrel : List.Forall₂ (EventUnindexedEntryOk scope state) entries values) :
    ∃ srcWorld',
      SourceSemantics.writeUnindexedEventScratchFrom
        (entries.map (fun entry => entry.1)) values ptr wordIdx srcWorld =
          some srcWorld' ∧
      StmtsContinueFromTo state
        (scalarEventUnindexedStoresFrom entries (wordIdx * 32))
        (eventWithWorldMemory state srcWorld') := by
  induction entries generalizing values state srcWorld wordIdx with
  | nil =>
      cases values with
      | nil =>
          refine ⟨srcWorld, ?_, ?_⟩
          · simp [SourceSemantics.writeUnindexedEventScratchFrom]
          · simpa only [scalarEventUnindexedStoresFrom, StmtsContinueFromTo] using
              (eventWithWorldMemory_self hmem hbytes).symm
      | cons value values => cases hrel
  | cons entry rest ih =>
      cases values with
      | nil => cases hrel
      | cons value values =>
          cases hrel with
          | cons hok htail =>
          rcases entry with ⟨param, srcExpr, argExpr⟩
          let nextWorld :=
            eventUnindexedNextWorld srcWorld ptr wordIdx param.ty value
          rcases ih (state := eventWithWorldMemory state nextWorld)
            (srcWorld := nextWorld)
            (wordIdx := wordIdx + 1) (values := values)
            (by simpa using hptr)
            (fun _ => rfl) rfl
            (eventUnindexedEntriesOk_memory htail) with
            ⟨srcWorld', hwriteTail, htailContinue⟩
          · have hcons := eventUnindexedStores_cons_continue
              (state := state) (srcWorld := srcWorld)
              (srcWorld' := srcWorld') (ptr := ptr) (wordIdx := wordIdx) (value := value)
              (param := param) (srcExpr := srcExpr) (argExpr := argExpr) (rest := rest)
              (values := values)
              hptr hbytes hok (by simpa [nextWorld] using hwriteTail)
              (by simpa [nextWorld] using htailContinue)
            exact ⟨srcWorld', hcons.1, hcons.2⟩

private def eventValuesForKind :
    EventParamKind → List EventParam → List Nat → List Nat
  | _, [], _ => []
  | _, _ :: _, [] => []
  | kind, param :: params, value :: values =>
      if param.kind == kind then
        value :: eventValuesForKind kind params values
      else
        eventValuesForKind kind params values

private theorem eventValuesForKind_unindexed_cons_true
    {param : EventParam} {params : List EventParam}
    {value : Nat} {values : List Nat}
    (hkind : (param.kind == EventParamKind.unindexed) = true) :
    eventValuesForKind EventParamKind.unindexed
        (param :: params) (value :: values) =
      value :: eventValuesForKind EventParamKind.unindexed params values := by
  simp [eventValuesForKind, hkind]

private theorem eventValuesForKind_unindexed_cons_false
    {param : EventParam} {params : List EventParam}
    {value : Nat} {values : List Nat}
    (hkind : (param.kind == EventParamKind.unindexed) = false) :
    eventValuesForKind EventParamKind.unindexed
        (param :: params) (value :: values) =
      eventValuesForKind EventParamKind.unindexed params values := by
  simp [eventValuesForKind, hkind]

private theorem eventWriteUnindexed_filter_unindexed
    {params : List EventParam} {values : List Nat}
    {ptr wordIdx : Nat} {world : Verity.ContractState}
    (hlen : values.length = params.length) :
    SourceSemantics.writeUnindexedEventScratchFrom
        (params.filter (fun param => param.kind == EventParamKind.unindexed))
        (eventValuesForKind EventParamKind.unindexed params values)
        ptr wordIdx world =
      SourceSemantics.writeUnindexedEventScratchFrom
        params values ptr wordIdx world := by
  induction params generalizing values wordIdx world with
  | nil =>
      cases values <;> simp [eventValuesForKind] at hlen ⊢
  | cons param params ih =>
      cases values with
      | nil => simp at hlen
      | cons value values =>
          have htail : values.length = params.length := by
            simpa using Nat.succ.inj hlen
          by_cases hkind : (param.kind == EventParamKind.unindexed) = true
          · simp [SourceSemantics.writeUnindexedEventScratchFrom, hkind,
              eventValuesForKind_unindexed_cons_true hkind, ih htail]
          · have hkindFalse :
                (param.kind == EventParamKind.unindexed) = false := by
              cases h : param.kind == EventParamKind.unindexed <;>
                simp [h] at hkind ⊢
            simp [SourceSemantics.writeUnindexedEventScratchFrom, hkindFalse,
              eventValuesForKind_unindexed_cons_false hkindFalse, ih htail]

private def eventEncodedValuesForKind :
    EventParamKind → List EventParam → List Nat → List Nat
  | _, [], _ => []
  | _, _ :: _, [] => []
  | kind, param :: params, value :: values =>
      if param.kind == kind then
        SourceSemantics.normalizeEventValue param.ty value ::
          eventEncodedValuesForKind kind params values
      else
        eventEncodedValuesForKind kind params values

private theorem eventEncodedValuesForKind_filter_self :
    ∀ {kind : EventParamKind} {params : List EventParam} {values : List Nat},
      values.length = params.length →
      eventEncodedValuesForKind kind
          (params.filter (fun param => param.kind == kind))
          (eventValuesForKind kind params values) =
        eventEncodedValuesForKind kind params values
  | _, [], [], _ => by
      simp [eventEncodedValuesForKind, eventValuesForKind]
  | kind, param :: params, value :: values, hlen => by
      have htail : values.length = params.length := by
        simpa using Nat.succ.inj hlen
      by_cases hkind : (param.kind == kind) = true
      · simp [eventEncodedValuesForKind, eventValuesForKind, hkind,
          eventEncodedValuesForKind_filter_self htail]
      · have hkindFalse : (param.kind == kind) = false := by
          cases h : param.kind == kind <;> simp [h] at hkind ⊢
        simp [eventEncodedValuesForKind, eventValuesForKind, hkindFalse,
          eventEncodedValuesForKind_filter_self htail]
  | _, [], _ :: _, hlen => by
      simp at hlen
  | _, _ :: _, [], hlen => by
      simp at hlen

private theorem eventKind_unindexed_true_of_not_indexed
    {kind : EventParamKind}
    (hindexed : ¬(kind == EventParamKind.indexed) = true) :
    (kind == EventParamKind.unindexed) = true := by
  cases kind
  · exact False.elim (hindexed rfl)
  · rfl

private theorem eventKind_indexed_false_of_unindexed_true
    {kind : EventParamKind}
    (hunindexed : (kind == EventParamKind.unindexed) = true) :
    (kind == EventParamKind.indexed) = false := by
  cases kind
  · cases hunindexed
  · rfl

private theorem eventKind_unindexed_false_of_indexed_true
    {kind : EventParamKind}
    (hindexed : (kind == EventParamKind.indexed) = true) :
    (kind == EventParamKind.unindexed) = false := by
  cases kind
  · rfl
  · cases hindexed

private theorem eventSplitEventArgsByParams_unindexed_encoded
    {params : List EventParam} {values : List Nat}
    {args indexedArgs : List Verity.Core.Uint256}
    (hsplit : SourceSemantics.splitEventArgsByParams params values =
      some (args, indexedArgs)) :
    args.map (fun value => value.val) =
        eventEncodedValuesForKind EventParamKind.unindexed params values := by
  induction params generalizing values args indexedArgs with
  | nil =>
      cases values with
      | nil =>
          simp [SourceSemantics.splitEventArgsByParams,
            eventEncodedValuesForKind] at hsplit
          rcases hsplit with ⟨hargs, _⟩
          subst args
          rfl
      | cons value values =>
          simp [SourceSemantics.splitEventArgsByParams] at hsplit
  | cons param params ih =>
      cases values with
      | nil =>
          simp [SourceSemantics.splitEventArgsByParams] at hsplit
      | cons value values =>
          simp only [SourceSemantics.splitEventArgsByParams] at hsplit
          cases htail :
              SourceSemantics.splitEventArgsByParams params values with
          | none => simp [htail] at hsplit
          | some pair =>
              rcases pair with ⟨tailArgs, tailIndexed⟩
              have htailEnc := ih htail
              by_cases hindexed : (param.kind == EventParamKind.indexed) = true
              · simp [htail, hindexed] at hsplit
                rcases hsplit with ⟨hargs, _⟩
                subst args
                have hunindexedFalse :
                    (param.kind == EventParamKind.unindexed) = false := by
                  exact eventKind_unindexed_false_of_indexed_true hindexed
                simp [eventEncodedValuesForKind, hindexed, hunindexedFalse, htailEnc]
              · have hunindexed := eventKind_unindexed_true_of_not_indexed hindexed
                have hindexedFalse :
                    (param.kind == EventParamKind.indexed) = false := by
                  exact eventKind_indexed_false_of_unindexed_true hunindexed
                simp [htail, hindexedFalse] at hsplit
                rcases hsplit with ⟨hargs, _⟩
                subst args
                have hnorm := eventNormalizeEventValue_lt_evmModulus_any
                  param.ty value
                simp [eventEncodedValuesForKind, hunindexed, htailEnc,
                  Nat.mod_eq_of_lt hnorm]

private theorem eventSplitEventArgsByParams_indexed_encoded
    {params : List EventParam} {values : List Nat}
    {args indexedArgs : List Verity.Core.Uint256}
    (hsplit :
      SourceSemantics.splitEventArgsByParams params values =
        some (args, indexedArgs)) :
    indexedArgs.map (fun value => value.val) =
        eventEncodedValuesForKind EventParamKind.indexed params values := by
  induction params generalizing values args indexedArgs with
  | nil =>
      cases values with
      | nil =>
          simp [SourceSemantics.splitEventArgsByParams,
            eventEncodedValuesForKind] at hsplit
          rcases hsplit with ⟨_, hindexedArgs⟩
          subst indexedArgs
          rfl
      | cons value values =>
          simp [SourceSemantics.splitEventArgsByParams] at hsplit
  | cons param params ih =>
      cases values with
      | nil => simp [SourceSemantics.splitEventArgsByParams] at hsplit
      | cons value values =>
          simp only [SourceSemantics.splitEventArgsByParams] at hsplit
          cases htail : SourceSemantics.splitEventArgsByParams params values with
          | none => simp [htail] at hsplit
          | some pair =>
              rcases pair with ⟨tailArgs, tailIndexed⟩
              have htailEnc := ih htail
              by_cases hindexed : (param.kind == EventParamKind.indexed) = true
              · simp [htail, hindexed] at hsplit
                rcases hsplit with ⟨_, hindexedArgs⟩
                subst indexedArgs
                have hnorm := eventNormalizeEventValue_lt_evmModulus_any
                  param.ty value
                simp [eventEncodedValuesForKind, hindexed, htailEnc,
                  Nat.mod_eq_of_lt hnorm]
              · have hunindexed := eventKind_unindexed_true_of_not_indexed hindexed
                have hindexedFalse :=
                  eventKind_indexed_false_of_unindexed_true hunindexed
                simp [htail, hindexedFalse] at hsplit
                rcases hsplit with ⟨_, hindexedArgs⟩
                subst indexedArgs
                simp [eventEncodedValuesForKind, hindexedFalse, htailEnc]

private theorem eventSplitEventArgsByParams_encoded
    {params : List EventParam} {values : List Nat}
    {args indexedArgs : List Verity.Core.Uint256}
    (hsplit :
      SourceSemantics.splitEventArgsByParams params values =
        some (args, indexedArgs)) :
    args.map (fun value => value.val) =
        eventEncodedValuesForKind EventParamKind.unindexed params values ∧
      indexedArgs.map (fun value => value.val) =
        eventEncodedValuesForKind EventParamKind.indexed params values := by
  exact ⟨eventSplitEventArgsByParams_unindexed_encoded hsplit,
    eventSplitEventArgsByParams_indexed_encoded hsplit⟩

private theorem eventKeccakFold_lt_evmModulus (words : List Nat) (acc : Nat) :
    words.foldl
        (fun acc word =>
          (acc * 16777619 + word) % Compiler.Constants.evmModulus)
        (acc % Compiler.Constants.evmModulus) <
      Compiler.Constants.evmModulus := by
  induction words generalizing acc with
  | nil =>
      exact Nat.mod_lt acc (by norm_num [Compiler.Constants.evmModulus])
  | cons word rest ih =>
      change rest.foldl
          (fun acc word =>
            (acc * 16777619 + word) % Compiler.Constants.evmModulus)
          (((acc % Compiler.Constants.evmModulus) * 16777619 + word) %
            Compiler.Constants.evmModulus) <
        Compiler.Constants.evmModulus
      exact ih ((acc % Compiler.Constants.evmModulus) * 16777619 + word)

private theorem eventSignatureTopic_lt_evmModulus (eventDef : EventDef) :
    SourceSemantics.eventSignatureTopic eventDef <
      Compiler.Constants.evmModulus := by
  unfold SourceSemantics.eventSignatureTopic abstractKeccakMemorySlice
  exact Nat.mod_lt _ (by norm_num [Compiler.Constants.evmModulus])

private theorem eventFromResolvedArgs?_encoded
    {events : List EventDef} {eventName : String} {values : List Nat}
    {eventDef : EventDef} {event : Verity.Event}
    (hfind : events.find? (·.name == eventName) = some eventDef)
    (hevent :
      SourceSemantics.eventFromResolvedArgs? events eventName values = some event) :
    SourceSemantics.encodeEvent event =
      SourceSemantics.eventSignatureTopic eventDef ::
        eventEncodedValuesForKind EventParamKind.indexed eventDef.params values ++
        eventEncodedValuesForKind EventParamKind.unindexed eventDef.params values := by
  simp only [SourceSemantics.eventFromResolvedArgs?, hfind] at hevent
  cases hsplit :
      SourceSemantics.splitEventArgsByParams eventDef.params values with
  | none => simp [hsplit] at hevent
  | some pair =>
      rcases pair with ⟨args, indexedArgs⟩
      simp [hsplit] at hevent
      cases hevent
      have henc := eventSplitEventArgsByParams_encoded hsplit
      have htopic := eventSignatureTopic_lt_evmModulus eventDef
      simp [SourceSemantics.encodeEvent, henc, List.map_append,
        Nat.mod_eq_of_lt htopic]

private def EventIndexedEntryOk (scope : List String) (state : IRState) :
    (EventParam × Expr × YulExpr) → Nat → Prop
  | (param, _, argExpr), value =>
      evalIRExpr state argExpr = some value ∧
      eventParamScalarProofSupported param.ty = true ∧
      value < Compiler.Constants.evmModulus ∧
      AtomicArgIR scope argExpr ∧
      (param.kind == EventParamKind.indexed) = true

private theorem eventIndexedTopicParts_eval
    {scope : List String} {state : IRState}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state) entries values) :
    evalIRExprs state ((scalarEventIndexedTopicParts entries).map (fun part => part.2)) =
      some (entries.zip values |>.map (fun (entry, value) =>
        SourceSemantics.normalizeEventValue entry.1.ty value)) := by
  induction hrel with
  | nil =>
      simp [scalarEventIndexedTopicParts, evalIRExprs]
  | cons hok htail ih =>
      rcases hok with ⟨heval, hsupport, hlt, _hshape, _hkind⟩
      have hnorm := eventEvalIRExpr_normalizeEventWord _ hsupport heval hlt
      have htailEval := by
        simpa [scalarEventIndexedTopicParts] using ih
      simp [evalIRExprs, scalarEventIndexedTopicParts, hnorm, htailEval]

private theorem eventIndexedTopicParts_eval_values
    {scope : List String} {state : IRState}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state) entries values) :
    evalIRExprs state ((scalarEventIndexedTopicParts entries).map (fun part => part.2)) =
      some (eventEncodedValuesForKind EventParamKind.indexed
        (entries.map (fun entry => entry.1)) values) := by
  induction hrel with
  | nil =>
      simp [scalarEventIndexedTopicParts, eventEncodedValuesForKind, evalIRExprs]
  | cons hok htail ih =>
      rcases hok with ⟨heval, hsupport, hlt, _hshape, hkind⟩
      have hnorm := eventEvalIRExpr_normalizeEventWord _ hsupport heval hlt
      have htailEval := by
        simpa [scalarEventIndexedTopicParts] using ih
      simp [evalIRExprs, scalarEventIndexedTopicParts, eventEncodedValuesForKind,
        hkind, hnorm, htailEval]

/-! ## Log data readback -/

private theorem eventScratchKey_injective_of_lt
    {ptr i j : Nat}
    (hi : i < eventScratchSizeLimit)
    (hj : j < eventScratchSizeLimit)
    (hkey :
      (ptr + i * 32) % Compiler.Constants.evmModulus =
        (ptr + j * 32) % Compiler.Constants.evmModulus) :
    i = j := by
  have hmodeqPtr :
      ptr + i * 32 ≡ ptr + j * 32 [MOD Compiler.Constants.evmModulus] := hkey
  have hmodeqMul :
      i * 32 ≡ j * 32 [MOD Compiler.Constants.evmModulus] :=
    Nat.ModEq.add_left_cancel' ptr hmodeqPtr
  have hmodeq :
      i ≡ j [MOD Compiler.Constants.evmModulus / Nat.gcd Compiler.Constants.evmModulus 32] :=
    Nat.ModEq.cancel_right_div_gcd
      (by norm_num [Compiler.Constants.evmModulus]) hmodeqMul
  have hdiv :
      Compiler.Constants.evmModulus / Nat.gcd Compiler.Constants.evmModulus 32 =
        2 ^ 251 := by
    decide
  have hi' : i < Compiler.Constants.evmModulus / Nat.gcd Compiler.Constants.evmModulus 32 := by
    rw [hdiv]
    exact lt_of_lt_of_le hi (by norm_num [eventScratchSizeLimit])
  have hj' : j < Compiler.Constants.evmModulus / Nat.gcd Compiler.Constants.evmModulus 32 := by
    rw [hdiv]
    exact lt_of_lt_of_le hj (by norm_num [eventScratchSizeLimit])
  exact Nat.ModEq.eq_of_lt_of_lt hmodeq hi' hj'

/-! ## Physical scratch stores

The compiled scratch stores are full 32-byte `mstore`s at
`(ptr + i * 32) mod 2^256`. Every such key has the residue of `ptr` modulo 32,
so distinct keys below the scratch limit address disjoint byte extents. -/

private theorem eventScratchKey_mod32 (ptr i : Nat) :
    (ptr + i * 32) % Compiler.Constants.evmModulus % 32 = ptr % 32 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ Compiler.Constants.evmModulus)]
  omega

private theorem eventScratchKey_disjoint {ptr i j a : Nat}
    (hi : i < eventScratchSizeLimit) (hj : j < eventScratchSizeLimit) (hne : i ≠ j)
    (ha : (ptr + i * 32) % Compiler.Constants.evmModulus ≤ a ∧
      a < (ptr + i * 32) % Compiler.Constants.evmModulus + 32) :
    a < (ptr + j * 32) % Compiler.Constants.evmModulus ∨
      (ptr + j * 32) % Compiler.Constants.evmModulus + 32 ≤ a := by
  have hkey : (ptr + i * 32) % Compiler.Constants.evmModulus ≠
      (ptr + j * 32) % Compiler.Constants.evmModulus :=
    fun h => hne (eventScratchKey_injective_of_lt hi hj h)
  have hri := eventScratchKey_mod32 ptr i
  have hrj := eventScratchKey_mod32 ptr j
  omega

private theorem eventSignatureScratch_byte_outside :
    ∀ (words : List Nat) (ptr idx : Nat) (world : Verity.ContractState) (a : Nat),
      (∀ j, j < words.length →
        a < (ptr + (idx + j) * 32) % Compiler.Constants.evmModulus ∨
          (ptr + (idx + j) * 32) % Compiler.Constants.evmModulus + 32 ≤ a) →
      (SourceSemantics.writeEventSignatureScratchFrom words ptr idx world).byteMemory.readByte a =
        world.byteMemory.readByte a
  | [], _, _, _, _, _ => rfl
  | word :: words, ptr, idx, world, a, houtside => by
      simp only [SourceSemantics.writeEventSignatureScratchFrom]
      rw [eventSignatureScratch_byte_outside words ptr (idx + 1) _ a (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          houtside (j + 1) (by simp; omega))]
      exact DenoteMemory.Memory.readByte_writeWord_outside _ _ _ a
        (by simpa using houtside 0 (by simp))

private theorem eventSignatureScratch_memory_of_write :
    ∀ (words : List Nat) (ptr idx : Nat) (world : Verity.ContractState)
      (offset : Nat) (value : Verity.Core.Uint256),
      (SourceSemantics.writeEventSignatureScratchFrom words ptr idx
          (world.writePhysicalMemoryValue offset value)).memory =
        fun query => DenoteMemory.wordValue
          ((SourceSemantics.writeEventSignatureScratchFrom words ptr idx
            (world.writePhysicalMemoryValue offset value)).byteMemory.readWord query)
  | [], _, _, _, _, _ => rfl
  | word :: words, ptr, idx, world, offset, value => by
      simp only [SourceSemantics.writeEventSignatureScratchFrom]
      exact eventSignatureScratch_memory_of_write words ptr (idx + 1) _ _ _

private theorem eventSignatureScratch_read_head
    {word : Nat} {words : List Nat} {ptr idx : Nat} {world : Verity.ContractState}
    (hlimit : idx + (word :: words).length ≤ eventScratchSizeLimit) :
    (SourceSemantics.writeEventSignatureScratchFrom (word :: words) ptr idx world).memory
        ((ptr + idx * 32) % Compiler.Constants.evmModulus) =
      (word : Verity.Core.Uint256) := by
  simp only [SourceSemantics.writeEventSignatureScratchFrom]
  rw [eventSignatureScratch_memory_of_write]
  beta_reduce
  have hword :
      (SourceSemantics.writeEventSignatureScratchFrom words ptr (idx + 1)
          (world.writePhysicalMemoryValue ((ptr + idx * 32) % Compiler.Constants.evmModulus)
            (word : Verity.Core.Uint256))).byteMemory.readWord
          ((ptr + idx * 32) % Compiler.Constants.evmModulus) =
        DenoteMemory.valueWord (word : Verity.Core.Uint256) := by
    funext index
    have hidx := index.isLt
    rw [DenoteMemory.Memory.readWord, eventSignatureScratch_byte_outside words ptr (idx + 1)
      _ _ (fun j hj => eventScratchKey_disjoint (i := idx) (j := idx + 1 + j)
        (by simp at hlimit; omega) (by simp at hlimit; omega) (by omega)
        ⟨by omega, by omega⟩)]
    exact DenoteMemory.Memory.readByte_writeWord_at _ _ _ index
  rw [hword, DenoteMemory.wordValue_valueWord]

private theorem eventSignatureScratch_read_getElem :
    ∀ {words : List Nat} {ptr idx : Nat} {world : Verity.ContractState},
      idx + words.length ≤ eventScratchSizeLimit →
      ∀ i (hi : i < words.length),
        (SourceSemantics.writeEventSignatureScratchFrom words ptr idx world).memory
            ((ptr + (idx + i) * 32) % Compiler.Constants.evmModulus) =
          (words[i] : Verity.Core.Uint256)
  | word :: words, ptr, idx, world, hlimit, i, hi => by
      cases i with
      | zero =>
          simpa using eventSignatureScratch_read_head
            (word := word) (words := words) (ptr := ptr) (idx := idx)
            (world := world) hlimit
      | succ i =>
          have htail := eventSignatureScratch_read_getElem
            (words := words) (ptr := ptr) (idx := idx + 1)
            (world := world.writePhysicalMemoryValue
              ((ptr + idx * 32) % Compiler.Constants.evmModulus) (word : Verity.Core.Uint256))
            (by simp at hlimit; omega) i (by simpa using hi)
          simpa [SourceSemantics.writeEventSignatureScratchFrom, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using htail
  | [], _, _, _, _, i, hi => by
      simp at hi

/-- With every parameter unindexed, the unindexed scratch stores are the
signature-style store sequence of the normalized values. -/
private theorem eventWriteUnindexedScratch_eq_signature :
    ∀ {params : List EventParam} {values : List Nat} {ptr wordIdx : Nat}
      {world : Verity.ContractState},
      (∀ param ∈ params, (param.kind == EventParamKind.unindexed) = true) →
      values.length = params.length →
      SourceSemantics.writeUnindexedEventScratchFrom params values ptr wordIdx world =
        some (SourceSemantics.writeEventSignatureScratchFrom
          (List.zipWith (fun param value => SourceSemantics.normalizeEventValue param.ty value)
            params values) ptr wordIdx world)
  | [], [], _, _, _, _, _ => rfl
  | param :: params, value :: values, ptr, wordIdx, world, hall, hlen => by
      have hkind : (param.kind == EventParamKind.unindexed) = true := hall param (by simp)
      simp only [SourceSemantics.writeUnindexedEventScratchFrom, hkind, ite_true,
        List.zipWith_cons_cons, SourceSemantics.writeEventSignatureScratchFrom]
      exact eventWriteUnindexedScratch_eq_signature
        (fun p hp => hall p (by simp [hp])) (by simpa using hlen)
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen => by simp at hlen

private theorem eventChunkBytes32_length (bs : List UInt8) :
    (chunkBytes32 bs).length = byteWordCount bs.length := by
  rw [chunkBytes32]
  cases bs with
  | nil =>
      simp [byteWordCount]
  | cons b rest =>
      simp
      have hrec := eventChunkBytes32_length (rest.drop 31)
      rw [hrec]
      simp [byteWordCount, List.length_drop]
      omega
termination_by bs.length

private theorem eventByteWordCount_le_self (n : Nat) :
    byteWordCount n ≤ n := by
  cases n with
  | zero =>
      simp [byteWordCount]
  | succ n =>
      simp [byteWordCount]
      omega

private theorem eventSignatureWords_length
    (sigBytes : List UInt8) :
    ((chunkBytes32 sigBytes).map wordFromBytes).length =
      byteWordCount sigBytes.length := by
  simp [eventChunkBytes32_length]

private theorem eventSignatureWords_length_le_scratch
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef) :
    ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length ≤
      eventScratchSizeLimit := by
  have hbounded := eventDefScratchBounded_of_eventEmissionProofSupported
    hsupport hfind
  unfold eventDefScratchBounded at hbounded
  simp [Bool.and_eq_true] at hbounded
  rw [eventSignatureWords_length]
  exact le_trans (eventByteWordCount_le_self _) hbounded.1

private theorem eventParams_length_le_scratch
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef) :
    eventDef.params.length ≤ eventScratchSizeLimit := by
  have hbounded := eventDefScratchBounded_of_eventEmissionProofSupported
    hsupport hfind
  unfold eventDefScratchBounded at hbounded
  simp [Bool.and_eq_true] at hbounded
  exact hbounded.2

private theorem eventUnindexedParams_length_le_scratch
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef) :
    (eventDef.params.filter
      (fun param => param.kind == EventParamKind.unindexed)).length ≤
        eventScratchSizeLimit := by
  exact le_trans
    (List.length_filter_le
      (fun param => param.kind == EventParamKind.unindexed) eventDef.params)
    (eventParams_length_le_scratch hsupport hfind)

private theorem eventFilteredZippedParams_length_le_scratch
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef} {argExprs : List YulExpr}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef)
    (kind : EventParamKind) :
    (((eventZippedWithSource eventDef args argExprs).filter
      (fun entry => entry.1.kind == kind)).map (fun entry => entry.1)).length ≤
        eventScratchSizeLimit := by
  have hfilter :
      ((eventZippedWithSource eventDef args argExprs).filter
        (fun entry => entry.1.kind == kind)).length ≤
          (eventZippedWithSource eventDef args argExprs).length :=
    List.length_filter_le _ _
  have hzipped :
      (eventZippedWithSource eventDef args argExprs).length ≤
        eventDef.params.length := by
    simp [eventZippedWithSource]
  simpa using le_trans (by simpa using hfilter)
    (le_trans hzipped (eventParams_length_le_scratch hsupport hfind))

private theorem eventChunkBytes32_mem_length_le :
    ∀ {bs chunk : List UInt8}, chunk ∈ chunkBytes32 bs → chunk.length ≤ 32
  | [], chunk, hmem => by
      unfold chunkBytes32 at hmem
      simp at hmem
  | b :: rest, chunk, hmem => by
      unfold chunkBytes32 at hmem
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst chunk
        exact List.length_take_le 32 (b :: rest)
      · exact eventChunkBytes32_mem_length_le (bs := (b :: rest).drop 32) htail
termination_by bs => bs.length
decreasing_by
  simp_wf
  omega

private theorem eventFoldBytes_bound (bs : List UInt8) (acc : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) acc <
      (acc + 1) * 256 ^ bs.length := by
  induction bs generalizing acc with
  | nil =>
      simp
  | cons b rest ih =>
      have hb : b.toNat < 256 := by exact UInt8.toNat_lt b
      have hstep : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
      have hmul := Nat.mul_le_mul_right (256 ^ rest.length) hstep
      have hrest := ih (acc * 256 + b.toNat)
      simp [List.foldl_cons, List.length_cons]
      exact lt_of_lt_of_le hrest (by simpa [Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm, pow_succ] using hmul)

private theorem eventWordFromBytes_lt_evmModulus_of_length_le
    {bs : List UInt8} (hlen : bs.length ≤ 32) :
    wordFromBytes bs < Compiler.Constants.evmModulus := by
  have hbound := eventFoldBytes_bound
    (bs ++ List.replicate (32 - bs.length) (0 : UInt8)) 0
  have hlenPadded :
      (bs ++ List.replicate (32 - bs.length) (0 : UInt8)).length = 32 := by
    simp [hlen]
  rw [hlenPadded] at hbound
  simpa [wordFromBytes, Compiler.Constants.evmModulus] using hbound

private theorem eventSignatureWords_bounded (eventDef : EventDef) :
    ∀ word ∈
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes),
      word < Compiler.Constants.evmModulus := by
  intro word hmem
  rcases List.mem_map.mp hmem with ⟨chunk, hchunk, rfl⟩
  exact eventWordFromBytes_lt_evmModulus_of_length_le
    (eventChunkBytes32_mem_length_le hchunk)

private theorem eventSignatureMemory_read_getElem
    {eventDef : EventDef} {i : Nat}
    (hi : i <
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length)
    (hlimit :
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length ≤
        eventScratchSizeLimit) :
    SourceSemantics.eventSignatureMemory eventDef
        ((0 + i * 32) % Compiler.Constants.evmModulus) =
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)[i] := by
  have hiLimit : i < eventScratchSizeLimit := lt_of_lt_of_le hi hlimit
  have hltMod : i * 32 < Compiler.Constants.evmModulus := by
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hiLimit (by norm_num))
      (by norm_num [eventScratchSizeLimit, Compiler.Constants.evmModulus])
  have hmod : (0 + i * 32) % Compiler.Constants.evmModulus = i * 32 := by
    simpa using Nat.mod_eq_of_lt hltMod
  have hmod' : i * 32 % Compiler.Constants.evmModulus = i * 32 := by
    simpa using Nat.mod_eq_of_lt hltMod
  have halign : (i * 32) % 32 = 0 := by simp [Nat.mul_comm]
  have hdiv : (i * 32) / 32 = i := by simp [Nat.mul_comm]
  have hichunk : i < (chunkBytes32 (bytesFromString (eventSignature eventDef))).length := by
    simpa using hi
  have hget :
      ((chunkBytes32 (bytesFromString (eventSignature eventDef)))[i]?) =
        some ((chunkBytes32 (bytesFromString (eventSignature eventDef)))[i]) := by
    simpa using List.getElem?_eq_getElem hichunk
  simp [SourceSemantics.eventSignatureMemory, hmod, hmod', halign, hdiv, hget]

private theorem eventSignatureScratch_read_getElem_val
    {eventDef : EventDef} {ptr i : Nat}
    {world : Verity.ContractState}
    (hi : i <
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length)
    (hlimit :
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length ≤
        eventScratchSizeLimit) :
    ((SourceSemantics.writeEventSignatureScratchFrom
        ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)
        ptr 0 world).memory ((ptr + i * 32) % Compiler.Constants.evmModulus)).val =
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)[i] := by
  have hwrite := eventSignatureScratch_read_getElem
    (words := (chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)
    (ptr := ptr) (idx := 0) (world := world) (by simpa using hlimit) i hi
  have hwordLt :
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)[i] <
        Compiler.Constants.evmModulus :=
    eventSignatureWords_bounded eventDef _
      (List.get_mem _ ⟨i, hi⟩)
  have hiChunk :
      i < (chunkBytes32 (bytesFromString (eventSignature eventDef))).length := by
    simpa using hi
  have hwordLt' :
      wordFromBytes ((chunkBytes32 (bytesFromString (eventSignature eventDef)))[i]'hiChunk) <
        Compiler.Constants.evmModulus := by
    simpa using hwordLt
  simpa [Nat.zero_add, Nat.mod_eq_of_lt hwordLt'] using
    (congrArg Verity.Core.Uint256.val hwrite)

private theorem eventSignatureScratch_memorySliceWords_eq
    {eventDef : EventDef} {ptr : Nat} {world : Verity.ContractState}
    (hlimit :
      ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length ≤
        eventScratchSizeLimit) :
    memorySliceWords
        (fun offset =>
          ((SourceSemantics.writeEventSignatureScratchFrom
            ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)
            ptr 0 world).memory offset).val)
        ptr (bytesFromString (eventSignature eventDef)).length =
      memorySliceWords (SourceSemantics.eventSignatureMemory eventDef) 0
        (bytesFromString (eventSignature eventDef)).length := by
  apply List.ext_getElem
  · simp [memorySliceWords]
  · intro i hleft hright
    have hiWords :
        i < ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes).length := by
      simpa [memorySliceWords, List.length_map, eventChunkBytes32_length] using hright
    have hwrite := eventSignatureScratch_read_getElem_val
      (eventDef := eventDef) (ptr := ptr) (world := world)
      hiWords hlimit
    have hsrc := eventSignatureMemory_read_getElem
      (eventDef := eventDef) (i := i) hiWords hlimit
    simpa [memorySliceWords] using
      (calc
        ((SourceSemantics.writeEventSignatureScratchFrom
            ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)
            ptr 0 world).memory ((ptr + i * 32) % Compiler.Constants.evmModulus)).val =
          ((chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes)[i] := hwrite
        _ = SourceSemantics.eventSignatureMemory eventDef ((0 + i * 32) % Compiler.Constants.evmModulus) :=
          hsrc.symm)

private theorem eventYulLogDataWords_eq_of_getElem
    {memory : Nat → Nat} {ptr : Nat} :
    ∀ {values : List Nat},
      (∀ i (hi : i < values.length),
        memory ((ptr + i * 32) % Compiler.Constants.evmModulus) =
          values[i]) →
      yulLogDataWords memory ptr (32 * values.length) = values
  | values, hread => by
      apply List.ext_getElem
      · simp [yulLogDataWords]
      · intro i hleft hright
        simpa [yulLogDataWords] using hread i hright

private theorem eventEncodedValuesForKind_unindexed_all_length :
    ∀ {params : List EventParam} {values : List Nat},
      (∀ param ∈ params, (param.kind == EventParamKind.unindexed) = true) →
      values.length = params.length →
      (eventEncodedValuesForKind EventParamKind.unindexed params values).length =
        values.length
  | [], [], _, _ => by
      simp [eventEncodedValuesForKind]
  | param :: params, value :: values, hall, hlen => by
      have hkind : (param.kind == EventParamKind.unindexed) = true := hall param (by simp)
      have htail := eventEncodedValuesForKind_unindexed_all_length
        (params := params) (values := values)
        (by intro p hp; exact hall p (by simp [hp]))
        (by simpa using Nat.succ.inj hlen)
      simp [eventEncodedValuesForKind, hkind, htail]
  | [], _ :: _, _, hlen => by
      simp at hlen
  | _ :: _, [], _, hlen => by
      simp at hlen

private theorem eventEncodedValuesForKind_unindexed_all_getElem :
    ∀ {params : List EventParam} {values : List Nat},
      (hall : ∀ param ∈ params,
        (param.kind == EventParamKind.unindexed) = true) →
      (hlen : values.length = params.length) →
      ∀ i (hi : i < values.length) (hpi : i < params.length)
        (hei : i <
          (eventEncodedValuesForKind EventParamKind.unindexed params values).length),
        (eventEncodedValuesForKind EventParamKind.unindexed params values)[i]'hei =
          SourceSemantics.normalizeEventValue (params[i]'hpi).ty values[i]
  | param :: params, value :: values, hall, hlen, i, hi, hpi, hei => by
      have hkind : (param.kind == EventParamKind.unindexed) = true := hall param (by simp)
      cases i with
      | zero =>
          simp [eventEncodedValuesForKind, hkind]
      | succ i =>
          have htail := eventEncodedValuesForKind_unindexed_all_getElem
            (params := params) (values := values)
            (by intro p hp; exact hall p (by simp [hp]))
            (by simpa using Nat.succ.inj hlen) i
            (by simpa using hi) (by simpa using hpi)
            (by simpa [eventEncodedValuesForKind, hkind] using hei)
          simpa [eventEncodedValuesForKind, hkind] using htail
  | [], [], _, _, i, hi, _, _ => by
      simp at hi
  | [], _ :: _, _, hlen, _, _, _, _ => by
      simp at hlen
  | _ :: _, [], _, _, _, hi, _, _ => by
      simp at hi

private theorem eventYulLogDataWords_of_writeUnindexedScratch
    {params : List EventParam} {values : List Nat}
    {ptr : Nat} {world world' : Verity.ContractState}
    (hwrite : SourceSemantics.writeUnindexedEventScratchFrom
        params values ptr 0 world = some world')
    (hall : ∀ param ∈ params,
      (param.kind == EventParamKind.unindexed) = true)
    (hlen : values.length = params.length)
    (hlimit : params.length ≤ eventScratchSizeLimit) :
    yulLogDataWords (fun offset => (world'.memory offset).val) ptr
        (32 * values.length) =
      eventEncodedValuesForKind EventParamKind.unindexed params values := by
  rw [eventWriteUnindexedScratch_eq_signature hall hlen] at hwrite
  cases hwrite
  have hencLen := eventEncodedValuesForKind_unindexed_all_length
    (params := params) (values := values) hall hlen
  have hread :
      ∀ i (hi : i <
          (eventEncodedValuesForKind EventParamKind.unindexed params values).length),
        ((SourceSemantics.writeEventSignatureScratchFrom
            (List.zipWith (fun param value => SourceSemantics.normalizeEventValue param.ty value)
              params values) ptr 0 world).memory
            ((ptr + i * 32) % Compiler.Constants.evmModulus)).val =
          (eventEncodedValuesForKind EventParamKind.unindexed params values)[i] := by
    intro i hi
    have hiv : i < values.length := by simpa [hencLen] using hi
    have hip : i < params.length := by omega
    have hiz : i < (List.zipWith (fun param value =>
        SourceSemantics.normalizeEventValue param.ty value) params values).length := by
      simp; omega
    have hmem := eventSignatureScratch_read_getElem
      (words := List.zipWith (fun param value =>
        SourceSemantics.normalizeEventValue param.ty value) params values)
      (ptr := ptr) (idx := 0) (world := world) (by simp; omega) i hiz
    have henc := eventEncodedValuesForKind_unindexed_all_getElem
      (params := params) (values := values) hall hlen i hiv hip hi
    have hnorm := eventNormalizeEventValue_lt_evmModulus_any (params[i]'hip).ty values[i]
    rw [henc]
    simpa [List.getElem_zipWith, Verity.Core.Uint256.val_ofNat,
      Nat.mod_eq_of_lt hnorm] using congrArg Verity.Core.Uint256.val hmem
  have hyul := eventYulLogDataWords_eq_of_getElem
    (memory := fun offset => ((SourceSemantics.writeEventSignatureScratchFrom
      (List.zipWith (fun param value => SourceSemantics.normalizeEventValue param.ty value)
        params values) ptr 0 world).memory offset).val) (ptr := ptr)
    (values := eventEncodedValuesForKind EventParamKind.unindexed params values) hread
  simpa [hencLen] using hyul

/-! ## Log statement execution -/

private theorem eventLogStmt_continue_zero
    {state : IRState} {ptr dataSize topic0 : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (htopic0 : state.getVar "__evt_topic0" = some topic0) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call (eventLogFunction ([] : List (EventParam × Expr × YulExpr)).length)
        (eventLogArgs (YulExpr.lit dataSize)
          (scalarEventIndexedTopicParts ([] : List (EventParam × Expr × YulExpr)))))]
      (state.appendYulLog ptr dataSize [topic0]) := by
  refine ⟨state.appendYulLog ptr dataSize [topic0], ?_, rfl⟩
  intro extraFuel
  apply eventExecIRStmt_log1_step
  simp [eventLogFunction, eventLogArgs, scalarEventIndexedTopicParts, evalIRExprs,
    evalIRExpr, hptr, htopic0]

private theorem eventLogStmt_continue_one
    {scope : List String} {state : IRState}
    {ptr dataSize topic0 : Nat}
    {p1 : EventParam × Expr × YulExpr} {v1 : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (htopic0 : state.getVar "__evt_topic0" = some topic0)
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state) [p1] [v1]) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call (eventLogFunction [p1].length)
        (eventLogArgs (YulExpr.lit dataSize)
          (scalarEventIndexedTopicParts [p1])))]
      (state.appendYulLog ptr dataSize
        [topic0, SourceSemantics.normalizeEventValue p1.1.ty v1]) := by
  rcases hrel with _ | ⟨hpv, _⟩
  rcases p1 with ⟨param1, src1, arg1⟩
  rcases hpv with ⟨heval1, hsupport1, hlt1, _hshape1, hkind1⟩
  have hnorm1 := eventEvalIRExpr_normalizeEventWord param1.ty hsupport1 heval1 hlt1
  refine ⟨state.appendYulLog ptr dataSize
      [topic0, SourceSemantics.normalizeEventValue param1.ty v1], ?_, rfl⟩
  intro extraFuel
  apply eventExecIRStmt_log2_step
  simp [eventLogFunction, eventLogArgs, scalarEventIndexedTopicParts,
    evalIRExprs, evalIRExpr, hptr, htopic0, hnorm1]

private theorem eventLogStmt_continue_two
    {scope : List String} {state : IRState}
    {ptr dataSize topic0 : Nat}
    {p1 p2 : EventParam × Expr × YulExpr} {v1 v2 : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (htopic0 : state.getVar "__evt_topic0" = some topic0)
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state) [p1, p2] [v1, v2]) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call (eventLogFunction [p1, p2].length)
        (eventLogArgs (YulExpr.lit dataSize)
          (scalarEventIndexedTopicParts [p1, p2])))]
      (state.appendYulLog ptr dataSize
        [topic0, SourceSemantics.normalizeEventValue p1.1.ty v1,
          SourceSemantics.normalizeEventValue p2.1.ty v2]) := by
  rcases hrel with _ | ⟨hpv1, hrelTail⟩
  rcases hrelTail with _ | ⟨hpv2, _⟩
  rcases p1 with ⟨param1, src1, arg1⟩
  rcases p2 with ⟨param2, src2, arg2⟩
  rcases hpv1 with ⟨heval1, hsupport1, hlt1, _hshape1, _hkind1⟩
  rcases hpv2 with ⟨heval2, hsupport2, hlt2, _hshape2, _hkind2⟩
  have hnorm1 := eventEvalIRExpr_normalizeEventWord param1.ty hsupport1 heval1 hlt1
  have hnorm2 := eventEvalIRExpr_normalizeEventWord param2.ty hsupport2 heval2 hlt2
  refine ⟨state.appendYulLog ptr dataSize
      [topic0, SourceSemantics.normalizeEventValue param1.ty v1,
        SourceSemantics.normalizeEventValue param2.ty v2], ?_, rfl⟩
  intro extraFuel
  apply eventExecIRStmt_log3_step
  simp [eventLogFunction, eventLogArgs, scalarEventIndexedTopicParts,
    evalIRExprs, evalIRExpr, hptr, htopic0, hnorm1, hnorm2]

private theorem eventLogStmt_continue_three
    {scope : List String} {state : IRState}
    {ptr dataSize topic0 : Nat}
    {p1 p2 p3 : EventParam × Expr × YulExpr} {v1 v2 v3 : Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (htopic0 : state.getVar "__evt_topic0" = some topic0)
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state)
      [p1, p2, p3] [v1, v2, v3]) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call (eventLogFunction [p1, p2, p3].length)
        (eventLogArgs (YulExpr.lit dataSize)
          (scalarEventIndexedTopicParts [p1, p2, p3])))]
      (state.appendYulLog ptr dataSize
        [topic0, SourceSemantics.normalizeEventValue p1.1.ty v1,
          SourceSemantics.normalizeEventValue p2.1.ty v2,
          SourceSemantics.normalizeEventValue p3.1.ty v3]) := by
  rcases hrel with _ | ⟨hpv1, hrelTail⟩
  rcases hrelTail with _ | ⟨hpv2, hrelTail⟩
  rcases hrelTail with _ | ⟨hpv3, _⟩
  rcases p1 with ⟨param1, src1, arg1⟩
  rcases p2 with ⟨param2, src2, arg2⟩
  rcases p3 with ⟨param3, src3, arg3⟩
  rcases hpv1 with ⟨heval1, hsupport1, hlt1, _hshape1, _hkind1⟩
  rcases hpv2 with ⟨heval2, hsupport2, hlt2, _hshape2, _hkind2⟩
  rcases hpv3 with ⟨heval3, hsupport3, hlt3, _hshape3, _hkind3⟩
  have hnorm1 := eventEvalIRExpr_normalizeEventWord param1.ty hsupport1 heval1 hlt1
  have hnorm2 := eventEvalIRExpr_normalizeEventWord param2.ty hsupport2 heval2 hlt2
  have hnorm3 := eventEvalIRExpr_normalizeEventWord param3.ty hsupport3 heval3 hlt3
  refine ⟨state.appendYulLog ptr dataSize
      [topic0, SourceSemantics.normalizeEventValue param1.ty v1,
        SourceSemantics.normalizeEventValue param2.ty v2,
        SourceSemantics.normalizeEventValue param3.ty v3], ?_, rfl⟩
  intro extraFuel
  apply eventExecIRStmt_log4_step
  simp [eventLogFunction, eventLogArgs, scalarEventIndexedTopicParts,
    evalIRExprs, evalIRExpr, hptr, htopic0, hnorm1, hnorm2, hnorm3]

private theorem eventRuntimeStateMatchesIR_updatePhysical
    {fields : List Field}
    {runtime : SourceSemantics.RuntimeState} {state : IRState}
    (hmatch : FunctionBody.runtimeStateMatchesIR fields runtime state)
    (memory : Nat → Verity.Core.Uint256) (bytes : DenoteMemory.Memory)
    (sourceEvents : List Verity.Event) (irEvents : List (List Nat))
    (hevents : irEvents = SourceSemantics.encodeEvents sourceEvents) :
    FunctionBody.runtimeStateMatchesIR fields
      { runtime with
          world := { runtime.world with
            memory := memory, byteMemory := bytes, events := sourceEvents } }
      { state with
          memory := fun offset => (memory offset).val
          byteMemory := bytes
          events := irEvents } := by
  obtain ⟨hstor, htrans, hsender, hmsgVal, hthis, hts, hbn, hcid, hblob, htx, hsel, hcd, hcds,
    -, hret, -, hcode, hrd, -, hrevertData, hrawRet, hrawCal⟩ := hmatch
  refine ⟨?_, htrans, hsender, hmsgVal, hthis, hts, hbn, hcid, hblob, htx, hsel, hcd, hcds,
    rfl, hret, hevents, hcode, hrd, rfl, hrevertData, hrawRet, hrawCal⟩
  rw [hstor]
  funext slot
  exact congrArg _ (SourceSemantics.encodeStorageAt_congr rfl rfl rfl)

private theorem eventRuntimeStateMatchesIR_setVar
    {fields : List Field} {runtime : SourceSemantics.RuntimeState}
    {state : IRState} {name : String} {value : Nat}
    (hmatch : FunctionBody.runtimeStateMatchesIR fields runtime state) :
    FunctionBody.runtimeStateMatchesIR fields runtime (state.setVar name value) := by
  simpa [FunctionBody.runtimeStateMatchesIR, IRState.setVar] using hmatch

private theorem eventRuntimeStateMatchesIR_after_emit_scratch
    {fields : List Field}
    {runtime : SourceSemantics.RuntimeState} {state : IRState}
    {sourceWorld : Verity.ContractState}
    {event : Verity.Event} {ptr dataSize topic0 : Nat}
    {topics : List Nat}
    (hmatch : FunctionBody.runtimeStateMatchesIR fields runtime state)
    (hworld : { runtime.world with
        memory := sourceWorld.memory, byteMemory := sourceWorld.byteMemory } = sourceWorld)
    (hlog :
      encodeYulLogEvent (fun offset => (sourceWorld.memory offset).val) ptr dataSize
          (topic0 :: topics) =
        SourceSemantics.encodeEvent event) :
    FunctionBody.runtimeStateMatchesIR fields
      { runtime with
          world := { sourceWorld with events := runtime.world.events ++ [event] } }
      ((eventWithWorldMemory ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0)
          sourceWorld).appendYulLog ptr dataSize (topic0 :: topics)) := by
  have hvars : FunctionBody.runtimeStateMatchesIR fields runtime
      ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0) :=
    eventRuntimeStateMatchesIR_setVar
      (eventRuntimeStateMatchesIR_setVar hmatch)
  have hstateEvents :
      ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0).events =
        SourceSemantics.encodeEvents runtime.world.events :=
    hvars.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase := eventRuntimeStateMatchesIR_updatePhysical
    hvars sourceWorld.memory sourceWorld.byteMemory (runtime.world.events ++ [event])
      (((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0).events ++
        [SourceSemantics.encodeEvent event])
      (by rw [hstateEvents, eventEncodeEvents_snoc])
  rw [← hworld]
  simpa [IRState.appendYulLog, eventWithWorldMemory, hlog] using hbase

private theorem eventBindingsExactlyMatch_after_emit
    {scope : List String} {bindings : List (String × Nat)} {state : IRState}
    {ptr topic0 : Nat} {irMemory : Nat → Nat}
    (hexact : FunctionBody.bindingsExactlyMatchIRVarsOnScope scope bindings state)
    (hfresh : "__evt_ptr" ∉ scope ∧ "__evt_topic0" ∉ scope) :
    FunctionBody.bindingsExactlyMatchIRVarsOnScope scope bindings
      { (state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0 with
          memory := irMemory
          events := ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0).events } := by
  have hexactPtr :
      FunctionBody.bindingsExactlyMatchIRVarsOnScope scope bindings
        (state.setVar "__evt_ptr" ptr) :=
    FunctionBody.bindingsExactlyMatchIRVarsOnScope_setVar_irrelevant hexact hfresh.1
  have hexactTopic :
      FunctionBody.bindingsExactlyMatchIRVarsOnScope scope bindings
        ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0) :=
    FunctionBody.bindingsExactlyMatchIRVarsOnScope_setVar_irrelevant hexactPtr hfresh.2
  intro name hname
  simpa [IRState.getVar] using hexactTopic name hname

theorem eventCompileStmt_emit_scalar_shape
    {fields : List Field} {spec : CompilationModel} {scope : List String}
    {eventName : String} {args : List Expr} {compiledIR : List YulStmt}
    (hsupport : eventEmissionProofSupported spec.events eventName args = true)
    (hsurface : args.any exprTouchesUnsupportedContractSurface = false)
    (hcompile :
      CompilationModel.compileStmt fields spec.events spec.errors .calldata
        [] false scope [] (Stmt.emit eventName args) = Except.ok compiledIR) :
    ∃ eventDef argExprs,
      spec.events.find? (·.name == eventName) = some eventDef ∧
      CompilationModel.compileExprList fields .calldata args = Except.ok argExprs ∧
      compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs := by
  have hcore := eventExprList_compile_core_of_contractSurfaceClosed hsurface
  rcases compileExprList_core_ok (fields := fields) hcore with ⟨argExprs, hargExprs⟩
  rcases exists_eventDef_of_eventEmissionProofSupported hsupport with
    ⟨eventDef, hfind, hscalar, hlen⟩
  have hindexedGuard :
      ¬ 3 < (eventIndexedArgs (eventZippedWithSource eventDef args argExprs)).length := by
    exact Nat.not_lt.mpr
      (eventEmissionProofSupported_eventIndexedArgs_length_le_three
        argExprs hsupport hfind)
  have hscalarCompile :
      eventDefScalarCompileSupported eventDef = true := by
    simpa [eventDefScalarProofSupported] using hscalar
  have hargExprsInternal :
      CompilationModel.compileExprListWithInternals fields .calldata [] args =
        Except.ok argExprs := by
    simpa [CompilationModel.compileExprListWithInternals_nil_eq] using hargExprs
  simp only [CompilationModel.compileStmt, CompilationModel.compileStmtWithFork,
    CompilationModel.compileEmit] at hcompile
  simp [hfind, hlen, hargExprsInternal, hindexedGuard, hscalarCompile,
    Bind.bind, Except.bind, pure, Except.pure] at hcompile
  exact ⟨eventDef, argExprs, hfind, hargExprs, hcompile.symm⟩

private theorem eventParams_supported_and_head_size
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef) :
    (∀ param ∈ eventDef.params, eventParamScalarProofSupported param.ty = true) ∧
      (∀ param ∈ eventDef.params, eventHeadWordSize param.ty = 32) := by
  constructor
  · intro param hparam
    exact eventParamScalarProofSupported_eq_true_of_eventEmissionProofSupported
      hsupport hfind hparam
  · intro param hparam
    exact eventEmissionProofSupported_param_eventHeadWordSize_eq_thirty_two
      hsupport hfind hparam

private theorem eventUnindexedEntriesOk_of_eval :
    ∀ {scope : List String} {state : IRState}
      {params : List EventParam} {args : List Expr}
      {argExprs : List YulExpr} {values : List Nat},
      List.Forall₂ (fun argExpr value => evalIRExpr state argExpr = some value)
        argExprs values →
      List.Forall₂ (fun argExpr _ => AtomicArgIR scope argExpr) argExprs args →
      (∀ param ∈ params, eventParamScalarProofSupported param.ty = true) →
      (∀ param ∈ params, eventHeadWordSize param.ty = 32) →
      (∀ value ∈ values, value < Compiler.Constants.evmModulus) →
      args.length = params.length →
      List.Forall₂ (EventUnindexedEntryOk scope state)
        (((params.zip args).zip argExprs |>.map
          (fun ((p, srcExpr), argExpr) => (p, srcExpr, argExpr))).filter
            (fun (p, _, _) => p.kind == EventParamKind.unindexed))
        (eventValuesForKind EventParamKind.unindexed params values)
  | _, _, [], [], [], [], _, _, _, _, _, _ => by
      simp [eventValuesForKind]
  | scope, state, param :: params, arg :: args, argExpr :: argExprs,
      value :: values, hevals, hshapes, hsupport, hsizes, hvaluesLt, hlen => by
      rcases hevals with _ | ⟨heval, hevalsTail⟩
      rcases hshapes with _ | ⟨hshape, hshapesTail⟩
      have htail := eventUnindexedEntriesOk_of_eval
        (scope := scope) (state := state) (params := params) (args := args)
        (argExprs := argExprs) (values := values) hevalsTail hshapesTail
        (by intro p hp; exact hsupport p (by simp [hp]))
        (by intro p hp; exact hsizes p (by simp [hp]))
        (by intro v hv; exact hvaluesLt v (by simp [hv]))
        (by simpa using Nat.succ.inj hlen)
      by_cases hkind : (param.kind == EventParamKind.unindexed) = true
      · simp [eventValuesForKind, hkind, htail, EventUnindexedEntryOk, heval,
          hshape, hsupport param (by simp), hsizes param (by simp)]
        exact hvaluesLt value (by simp)
      · have hkindFalse : (param.kind == EventParamKind.unindexed) = false := by
          cases h : param.kind == EventParamKind.unindexed <;> simp [h] at hkind ⊢
        simp [eventValuesForKind, hkindFalse, htail]
  | _, _, [], [], [], _ :: _, hevals, _, _, _, _, _ => by
      cases hevals
  | _, _, [], [], _ :: _, _, _, hshapes, _, _, _, _ => by
      cases hshapes
  | _, _, [], _ :: _, _, _, _, _, _, _, _, hlen => by
      simp at hlen
  | _, _, _ :: _, [], _, _, _, _, _, _, _, hlen => by
      simp at hlen
  | _, _, _ :: _, _ :: _, [], _, _, hshapes, _, _, _, _ => by
      cases hshapes
  | _, _, _ :: _, _ :: _, _ :: _, [], hevals, _, _, _, _, _ => by
      cases hevals

private theorem eventIndexedEntriesOk_of_eval :
    ∀ {scope : List String} {state : IRState}
      {params : List EventParam} {args : List Expr}
      {argExprs : List YulExpr} {values : List Nat},
      List.Forall₂ (fun argExpr value => evalIRExpr state argExpr = some value)
        argExprs values →
      List.Forall₂ (fun argExpr _ => AtomicArgIR scope argExpr) argExprs args →
      (∀ param ∈ params, eventParamScalarProofSupported param.ty = true) →
      (∀ value ∈ values, value < Compiler.Constants.evmModulus) →
      args.length = params.length →
      List.Forall₂ (EventIndexedEntryOk scope state)
        (((params.zip args).zip argExprs |>.map
          (fun ((p, srcExpr), argExpr) => (p, srcExpr, argExpr))).filter
            (fun (p, _, _) => p.kind == EventParamKind.indexed))
        (eventValuesForKind EventParamKind.indexed params values)
  | _, _, [], [], [], [], _, _, _, _, _ => by
      simp [eventValuesForKind]
  | scope, state, param :: params, arg :: args, argExpr :: argExprs,
      value :: values, hevals, hshapes, hsupport, hvaluesLt, hlen => by
      rcases hevals with _ | ⟨heval, hevalsTail⟩
      rcases hshapes with _ | ⟨hshape, hshapesTail⟩
      have htail := eventIndexedEntriesOk_of_eval
        (scope := scope) (state := state) (params := params) (args := args)
        (argExprs := argExprs) (values := values) hevalsTail hshapesTail
        (by intro p hp; exact hsupport p (by simp [hp]))
        (by intro v hv; exact hvaluesLt v (by simp [hv]))
        (by simpa using Nat.succ.inj hlen)
      by_cases hkind : (param.kind == EventParamKind.indexed) = true
      · simp [eventValuesForKind, hkind, htail, EventIndexedEntryOk, heval,
          hshape, hsupport param (by simp)]
        exact hvaluesLt value (by simp)
      · have hkindFalse : (param.kind == EventParamKind.indexed) = false := by
          cases h : param.kind == EventParamKind.indexed <;> simp [h] at hkind ⊢
        simp [eventValuesForKind, hkindFalse, htail]
  | _, _, [], [], [], _ :: _, hevals, _, _, _, _ => by
      cases hevals
  | _, _, [], [], _ :: _, _, _, hshapes, _, _, _ => by
      cases hshapes
  | _, _, [], _ :: _, _, _, _, _, _, _, hlen => by
      simp at hlen
  | _, _, _ :: _, [], _, _, _, _, _, _, hlen => by
      simp at hlen
  | _, _, _ :: _, _ :: _, [], _, _, hshapes, _, _, _ => by
      cases hshapes
  | _, _, _ :: _, _ :: _, _ :: _, [], hevals, _, _, _, _ => by
      cases hevals

private theorem eventZippedWithSource_filter_params_eq :
    ∀ {params : List EventParam} {args : List Expr} {argExprs : List YulExpr}
      {kind : EventParamKind},
      args.length = params.length →
      argExprs.length = params.length →
      (((params.zip args).zip argExprs |>.map
        (fun ((p, srcExpr), argExpr) => (p, srcExpr, argExpr))).filter
          (fun entry => entry.1.kind == kind)).map (fun entry => entry.1) =
        params.filter (fun param => param.kind == kind)
  | [], [], [], _, _, _ => by
      simp
  | param :: params, arg :: args, argExpr :: argExprs, kind, hargs, hirs => by
      have htail := eventZippedWithSource_filter_params_eq
        (params := params) (args := args) (argExprs := argExprs) (kind := kind)
        (by simpa using Nat.succ.inj hargs)
        (by simpa using Nat.succ.inj hirs)
      by_cases hkind : (param.kind == kind) = true
      · simp [hkind, htail]
      · have hkindFalse : (param.kind == kind) = false := by
          cases h : param.kind == kind <;> simp [h] at hkind ⊢
        simp [hkindFalse, htail]
  | [], _ :: _, _, _, hargs, _ => by
      simp at hargs
  | _ :: _, [], _, _, hargs, _ => by
      simp at hargs
  | [], [], _ :: _, _, _, hirs => by
      simp at hirs
  | _ :: _, _ :: _, [], _, _, hirs => by
      simp at hirs

private theorem eventUnindexedEntryParams_eq_filter
    {eventDef : EventDef} {args : List Expr} {argExprs : List YulExpr}
    (hargs : args.length = eventDef.params.length)
    (hirs : argExprs.length = eventDef.params.length) :
    (eventUnindexedArgs (eventZippedWithSource eventDef args argExprs)).map
        (fun entry => entry.1) =
      eventDef.params.filter (fun param => param.kind == EventParamKind.unindexed) := by
  simpa [eventZippedWithSource, eventUnindexedArgs] using
    eventZippedWithSource_filter_params_eq
      (params := eventDef.params) (args := args) (argExprs := argExprs)
      (kind := EventParamKind.unindexed) hargs hirs

private theorem eventCollectExprListNames_subset_scope
    {scope : List String} {args : List Expr}
    (hcore : ∀ expr ∈ args, FunctionBody.ExprCompileCore expr)
    (hinScope : ∀ expr ∈ args, FunctionBody.exprBoundNamesInScope expr scope) :
    ∀ name, name ∈ collectExprListNames args → name ∈ scope := by
  induction args with
  | nil =>
      intro name hmem
      simp [collectExprListNames] at hmem
  | cons arg rest ih =>
      intro name hmem
      simp [collectExprListNames] at hmem
      rcases hmem with hmem | hmem
      · exact hinScope arg (by simp) name
          (collectExprNames_mem_exprBoundNames_of_core
            (hcore arg (by simp)) name hmem)
      · exact ih
          (by intro expr hexpr; exact hcore expr (by simp [hexpr]))
          (by intro expr hexpr; exact hinScope expr (by simp [hexpr]))
          name hmem

private theorem eventStmtNextScope_emit_included
    {scope : List String} {eventName : String} {args : List Expr}
    (_hcore : ∀ expr ∈ args, FunctionBody.ExprCompileCore expr)
    (_hinScope : ∀ expr ∈ args, FunctionBody.exprBoundNamesInScope expr scope) :
    FunctionBody.scopeNamesIncluded
      (stmtNextScope scope (Stmt.emit eventName args)) scope := by
  intro name hmem
  simpa [stmtNextScope, collectStmtBindNames] using hmem

private theorem eventIndexedEntryParams_eq_filter
    {eventDef : EventDef} {args : List Expr} {argExprs : List YulExpr}
    (hargs : args.length = eventDef.params.length)
    (hirs : argExprs.length = eventDef.params.length) :
    (eventIndexedArgs (eventZippedWithSource eventDef args argExprs)).map
        (fun entry => entry.1) =
      eventDef.params.filter (fun param => param.kind == EventParamKind.indexed) := by
  simpa [eventZippedWithSource, eventIndexedArgs] using
    eventZippedWithSource_filter_params_eq
      (params := eventDef.params) (args := args) (argExprs := argExprs)
      (kind := EventParamKind.indexed) hargs hirs


section EventLogStmtContinueMacro
macro "event_log_stmt_continue_le_three_tac" : tactic => `(tactic| unhygienic (
  rename_i scope state ptr dataSize topic0 entries values hptr htopic0 hrel hlen
  cases entries with
  | nil =>
      cases values
      · simpa [eventEncodedValuesForKind] using eventLogStmt_continue_zero hptr htopic0
      · cases hrel
  | cons p1 rest =>
      cases rest with
      | nil =>
          cases values with
          | nil => cases hrel
          | cons v1 vs =>
              cases vs
              · have hkind1 : (p1.1.kind == EventParamKind.indexed) = true := by
                  rcases hrel with _ | ⟨hpv, _⟩
                  exact hpv.2.2.2.2
                simpa [eventEncodedValuesForKind, hkind1] using
                  eventLogStmt_continue_one hptr htopic0 hrel
              · cases hrel with
                | cons _ htail => cases htail
      | cons p2 rest =>
          cases rest with
          | nil =>
              cases values with
              | nil => cases hrel
              | cons v1 vs =>
                  cases vs with
                  | nil => cases hrel with | cons _ htail => cases htail
                  | cons v2 vs2 =>
                      cases vs2
                      · have hkind1 : (p1.1.kind == EventParamKind.indexed) = true := by
                          rcases hrel with _ | ⟨hpv, _⟩
                          exact hpv.2.2.2.2
                        have hkind2 : (p2.1.kind == EventParamKind.indexed) = true := by
                          rcases hrel with _ | ⟨_, htail⟩
                          rcases htail with _ | ⟨hpv, _⟩
                          exact hpv.2.2.2.2
                        simpa [eventEncodedValuesForKind, hkind1, hkind2] using
                          eventLogStmt_continue_two hptr htopic0 hrel
                      · cases hrel with
                        | cons _ htail => cases htail with
                          | cons _ htail2 => cases htail2
          | cons p3 rest =>
              cases rest with
              | nil =>
                  cases values with
                  | nil => cases hrel
                  | cons v1 vs =>
                      cases vs with
                      | nil => cases hrel with | cons _ htail => cases htail
                      | cons v2 vs2 =>
                          cases vs2 with
                          | nil => cases hrel with | cons _ htail => cases htail with
                            | cons _ htail2 => cases htail2
                          | cons v3 vs3 =>
                              cases vs3
                              · have hkind1 : (p1.1.kind == EventParamKind.indexed) = true := by
                                  rcases hrel with _ | ⟨hpv, _⟩
                                  exact hpv.2.2.2.2
                                have hkind2 : (p2.1.kind == EventParamKind.indexed) = true := by
                                  rcases hrel with _ | ⟨_, htail⟩
                                  rcases htail with _ | ⟨hpv, _⟩
                                  exact hpv.2.2.2.2
                                have hkind3 : (p3.1.kind == EventParamKind.indexed) = true := by
                                  rcases hrel with _ | ⟨_, htail⟩
                                  rcases htail with _ | ⟨_, htail2⟩
                                  rcases htail2 with _ | ⟨hpv, _⟩
                                  exact hpv.2.2.2.2
                                simpa [eventEncodedValuesForKind, hkind1, hkind2, hkind3] using
                                  eventLogStmt_continue_three hptr htopic0 hrel
                              · cases hrel with
                                | cons _ htail => cases htail with
                                  | cons _ htail2 => cases htail2 with
                                    | cons _ htail3 => cases htail3
              | cons _ _ =>
                  simp at hlen

))

end EventLogStmtContinueMacro

private theorem eventLogStmt_continue_le_three
    {scope : List String} {state : IRState}
    {ptr dataSize topic0 : Nat}
    {entries : List (EventParam × Expr × YulExpr)} {values : List Nat}
    (hptr : state.getVar "__evt_ptr" = some ptr)
    (htopic0 : state.getVar "__evt_topic0" = some topic0)
    (hrel : List.Forall₂ (EventIndexedEntryOk scope state) entries values)
    (hlen : entries.length ≤ 3) :
    StmtsContinueFromTo state
      [YulStmt.exprStmt (YulExpr.call (eventLogFunction entries.length)
        (eventLogArgs (YulExpr.lit dataSize)
          (scalarEventIndexedTopicParts entries)))]
      (state.appendYulLog ptr dataSize
        (topic0 :: eventEncodedValuesForKind EventParamKind.indexed
          (entries.map (fun entry => entry.1)) values)) := by
  event_log_stmt_continue_le_three_tac

private theorem eventExecIRStmts_single_event_block
    {state next : IRState} {body compiledIR : List YulStmt} {extraFuel : Nat}
    (hcompiled : compiledIR = [YulStmt.block body])
    (hslack : sizeOf compiledIR - compiledIR.length ≤ extraFuel)
    (hbody : StmtsContinueFromTo state body next) :
    execIRStmts (compiledIR.length + extraFuel + 1) state compiledIR =
      .continue next := by
  subst compiledIR
  have hslack' : sizeOf body + 2 ≤ extraFuel := by
    have hs : 1 + (1 + sizeOf body) ≤ extraFuel := by
      simpa [eventSingletonBlock_sizeOf_slack] using hslack
    omega
  let bodyExtra := extraFuel - body.length - 1
  have hbodyExec :
      execIRStmts (body.length + bodyExtra + 1) state body = .continue next :=
    execIRStmts_of_StmtsContinueFromTo hbody bodyExtra
  have hfuel :
      body.length + bodyExtra + 1 + 2 = [YulStmt.block body].length + extraFuel + 1 := by
    have hlen := length_le_sizeOf body
    simp [bodyExtra]
    omega
  rw [← hfuel]
  exact eventExecIRStmts_single_block_of_continue
    (body.length + bodyExtra + 1) state next body hbodyExec

/-- Signature words a scalar `.emit` writes to its scratch region. -/
private abbrev eventSigWords (eventDef : EventDef) : List Nat :=
  (chunkBytes32 (bytesFromString (eventSignature eventDef))).map wordFromBytes

/-- IR state after binding `__evt_ptr` and writing the signature scratch words. -/
private abbrev eventSigState (state : IRState) (world : Verity.ContractState)
    (eventDef : EventDef) (ptr : Nat) : IRState :=
  eventWithWorldMemory (state.setVar "__evt_ptr" ptr)
    (SourceSemantics.writeEventSignatureScratchFrom (eventSigWords eventDef) ptr 0 world)

/-- IR state after additionally binding `__evt_topic0` to the signature topic. -/
private abbrev eventTopicState (state : IRState) (world : Verity.ContractState)
    (eventDef : EventDef) (ptr : Nat) : IRState :=
  (eventSigState state world eventDef ptr).setVar "__evt_topic0"
    (SourceSemantics.eventSignatureTopic eventDef)

/-- The `let __evt_topic0 := keccak256(__evt_ptr, len)` statement of a scalar `.emit`. -/
private abbrev eventTopicStmt (eventDef : EventDef) : YulStmt :=
  YulStmt.let_ "__evt_topic0" (YulExpr.call "keccak256"
    [YulExpr.ident "__evt_ptr",
      YulExpr.lit (bytesFromString (eventSignature eventDef)).length])

/-- The pointer load, signature stores, and topic hash prefix of a scalar `.emit`. -/
private abbrev eventEmitPrefixStmts (eventDef : EventDef) : List YulStmt :=
  [YulStmt.let_ "__evt_ptr"
      (YulExpr.call "mload" [YulExpr.lit Compiler.Constants.freeMemoryPointer])] ++
    eventSignatureStoreStmtsFromWords (eventSigWords eventDef) 0 ++ [eventTopicStmt eventDef]

/-- Indexed (topic) entries of a scalar `.emit`. -/
private abbrev eventEmitIndexed (eventDef : EventDef) (args : List Expr)
    (argExprs : List YulExpr) : List (EventParam × Expr × YulExpr) :=
  eventIndexedArgs (eventZippedWithSource eventDef args argExprs)

/-- Unindexed (data) entries of a scalar `.emit`. -/
private abbrev eventEmitUnindexed (eventDef : EventDef) (args : List Expr)
    (argExprs : List YulExpr) : List (EventParam × Expr × YulExpr) :=
  eventUnindexedArgs (eventZippedWithSource eventDef args argExprs)

/-- The unindexed scratch stores and the final log statement of a scalar `.emit`. -/
private abbrev eventEmitSuffixStmts (eventDef : EventDef) (args : List Expr)
    (argExprs : List YulExpr) : List YulStmt :=
  scalarEventUnindexedStoresFrom (eventEmitUnindexed eventDef args argExprs) (0 * 32) ++
    [YulStmt.exprStmt (YulExpr.call
      (eventLogFunction (eventEmitIndexed eventDef args argExprs).length)
      (eventLogArgs
        (YulExpr.lit (eventUnindexedHeadSize (eventEmitUnindexed eventDef args argExprs)))
        (scalarEventIndexedTopicParts (eventEmitIndexed eventDef args argExprs))))]

/-- Conclusion of the scalar `.emit` semantic bridge: the source step and the
compiled IR step agree. -/
private abbrev EventEmitStepGoal (runtimeContract : IRContract) (spec : CompilationModel)
    (fields : List Field) (scope : List String) (eventName : String) (args : List Expr)
    (runtime : SourceSemantics.RuntimeState) (state : IRState) (compiledIR : List YulStmt)
    (helperFuel extraFuel : Nat) : Prop :=
  ∃ sourceResult irExec,
    SourceSemantics.execStmtWithHelpers spec fields helperFuel runtime
      (Stmt.emit eventName args) = sourceResult ∧
    execIRStmtsWithInternals runtimeContract
      (compiledIR.length + extraFuel + 1) state compiledIR = irExec ∧
    stmtStepMatchesIRExecWithInternals
      fields (stmtNextScope scope (Stmt.emit eventName args)) sourceResult irExec

/-- Shared hypotheses of the scalar `.emit` semantic bridge once the event
definition, the compiled arguments, and the argument values are fixed. -/
private structure EventEmitBridgeCtx (spec : CompilationModel) (fields : List Field)
    (scope : List String) (eventName : String) (args : List Expr)
    (runtime : SourceSemantics.RuntimeState) (state : IRState)
    (eventDef : EventDef) (argExprs : List YulExpr) (values : List Nat) : Prop where
  support : eventEmissionProofSupported spec.events eventName args = true
  find : spec.events.find? (·.name == eventName) = some eventDef
  core : ∀ expr ∈ args, FunctionBody.ExprCompileCore expr
  inScope : ∀ arg ∈ args, FunctionBody.exprBoundNamesInScope arg scope
  fresh : "__evt_ptr" ∉ scope ∧ "__evt_topic0" ∉ scope
  bindingsExact : FunctionBody.bindingsExactlyMatchIRVarsOnScope scope runtime.bindings state
  scopePresent : FunctionBody.scopeNamesPresent scope runtime.bindings
  bounded : FunctionBody.bindingsBounded runtime.bindings
  runtimeMatch : FunctionBody.runtimeStateMatchesIR fields runtime state
  irEval : List.Forall₂ (fun exprIR value => evalIRExpr state exprIR = some value)
    argExprs values
  shapes : List.Forall₂ (fun exprIR _ => AtomicArgIR scope exprIR) argExprs args
  valuesLt : ∀ value ∈ values, value < Compiler.Constants.evmModulus
  argsLen : args.length = eventDef.params.length
  argExprsLen : argExprs.length = eventDef.params.length
  valuesLen : values.length = eventDef.params.length

private theorem eventRuntimeMatch_memory_eq
    {fields : List Field} {runtime : SourceSemantics.RuntimeState} {state : IRState}
    (hmatch : FunctionBody.runtimeStateMatchesIR fields runtime state) :
    ∀ o, state.memory o = (runtime.world.memory o).val := by
  have hm := hmatch.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro o
  rw [hm]

private theorem eventTopicStmt_continue
    {state : IRState} {world : Verity.ContractState} {eventDef : EventDef} {ptr : Nat}
    (hsigLimit : (eventSigWords eventDef).length ≤ eventScratchSizeLimit) :
    StmtsContinueFromTo (eventSigState state world eventDef ptr) [eventTopicStmt eventDef]
      (eventTopicState state world eventDef ptr) := by
  have hslice :
      memorySliceWords (eventSigState state world eventDef ptr).memory ptr
          (bytesFromString (eventSignature eventDef)).length =
        memorySliceWords (SourceSemantics.eventSignatureMemory eventDef) 0
          (bytesFromString (eventSignature eventDef)).length := by
    simpa [eventSigState, eventSigWords, eventWithWorldMemory] using
      eventSignatureScratch_memorySliceWords_eq
        (eventDef := eventDef) (ptr := ptr) (world := world) hsigLimit
  refine ⟨eventTopicState state world eventDef ptr, ?_, rfl⟩
  intro fuel
  apply eventExecIRStmt_let_step
  exact eventEvalIRExpr_topic0 (state := eventSigState state world eventDef ptr)
    (eventDef := eventDef) (ptr := ptr)
    (by simp [eventSigState, IRState.getVar, IRState.setVar, eventWithWorldMemory]) hslice

private theorem eventEmitPrefix_continue
    {state : IRState} {world : Verity.ContractState} {eventDef : EventDef} {ptr : Nat}
    (hptr : state.memory Compiler.Constants.freeMemoryPointer = ptr)
    (hmem0 : ∀ o, state.memory o = (world.memory o).val)
    (hbytes0 : state.byteMemory = world.byteMemory)
    (hsigLimit : (eventSigWords eventDef).length ≤ eventScratchSizeLimit) :
    StmtsContinueFromTo state (eventEmitPrefixStmts eventDef)
      (eventTopicState state world eventDef ptr) := by
  have hsig := eventSignatureScratchStores_continue
    (state := state.setVar "__evt_ptr" ptr) (world := world)
    (ptr := ptr) (startIdx := 0) (words := eventSigWords eventDef)
    (by simp [IRState.getVar, IRState.setVar])
    (by intro o; simpa [IRState.setVar] using hmem0 o)
    (by simpa [IRState.setVar] using hbytes0)
  exact StmtsContinueFromTo_append
    (StmtsContinueFromTo_append (eventStorePtr_continue hptr) hsig)
    (eventTopicStmt_continue hsigLimit)

private theorem eventEmit_irEval_topic
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state : IRState} {eventDef : EventDef} {argExprs : List YulExpr} {values : List Nat}
    {world : Verity.ContractState} {ptr : Nat}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values) :
    List.Forall₂
      (fun exprIR value =>
        evalIRExpr (eventTopicState state world eventDef ptr) exprIR = some value)
      argExprs values :=
  eventForall₂_eval_atomic_setVar_of_args hctx.shapes
    (eventForall₂_eval_atomic_memory_of_args hctx.shapes
      (eventForall₂_eval_atomic_setVar_of_args hctx.shapes hctx.irEval hctx.fresh.1 ptr)
      (eventSigState state world eventDef ptr).memory
      (eventSigState state world eventDef ptr).byteMemory)
    hctx.fresh.2 (SourceSemantics.eventSignatureTopic eventDef)

private theorem eventEmit_unindexedRel
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state stateU : IRState} {eventDef : EventDef} {argExprs : List YulExpr}
    {values : List Nat}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hirEvalU : List.Forall₂ (fun exprIR value => evalIRExpr stateU exprIR = some value)
      argExprs values) :
    List.Forall₂ (EventUnindexedEntryOk scope stateU)
      (eventEmitUnindexed eventDef args argExprs)
      (eventValuesForKind EventParamKind.unindexed eventDef.params values) := by
  have hparams := eventParams_supported_and_head_size hctx.support hctx.find
  simpa [eventEmitUnindexed, eventZippedWithSource, eventUnindexedArgs] using
    eventUnindexedEntriesOk_of_eval
      hirEvalU hctx.shapes hparams.1 hparams.2 hctx.valuesLt hctx.argsLen

private theorem eventEmit_indexedRel
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state stateT : IRState} {eventDef : EventDef} {argExprs : List YulExpr}
    {values : List Nat} {world' : Verity.ContractState}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hirEvalT : List.Forall₂ (fun exprIR value => evalIRExpr stateT exprIR = some value)
      argExprs values) :
    List.Forall₂ (EventIndexedEntryOk scope (eventWithWorldMemory stateT world'))
      (eventEmitIndexed eventDef args argExprs)
      (eventValuesForKind EventParamKind.indexed eventDef.params values) := by
  have hparams := eventParams_supported_and_head_size hctx.support hctx.find
  have hirEvalFinal := eventForall₂_eval_atomic_memory_of_args hctx.shapes
    hirEvalT (fun o => (world'.memory o).val) world'.byteMemory
  simpa [eventEmitIndexed, eventZippedWithSource, eventIndexedArgs,
    eventWithWorldMemory] using
    eventIndexedEntriesOk_of_eval hirEvalFinal hctx.shapes hparams.1 hctx.valuesLt hctx.argsLen

private theorem eventEmit_sourceWorld_eq
    {events : List EventDef} {eventName : String} {args : List Expr}
    {eventDef : EventDef} {argExprs : List YulExpr} {values : List Nat}
    {world sourceWorld irSourceWorld : Verity.ContractState} {ptr : Nat}
    (hsupport : eventEmissionProofSupported events eventName args = true)
    (hfind : events.find? (·.name == eventName) = some eventDef)
    (hargsLen : args.length = eventDef.params.length)
    (hargExprsLen : argExprs.length = eventDef.params.length)
    (hvalueLen : values.length = eventDef.params.length)
    (hptrSrc : ptr = (world.memory Compiler.Constants.freeMemoryPointer).val)
    (hsourceWorld :
      SourceSemantics.eventScratchWorldAfterEmit? events eventName values world =
        some sourceWorld)
    (hirWrite : SourceSemantics.writeUnindexedEventScratchFrom
        ((eventEmitUnindexed eventDef args argExprs).map (fun entry => entry.1))
        (eventValuesForKind EventParamKind.unindexed eventDef.params values) ptr 0
        (SourceSemantics.writeEventSignatureScratchFrom (eventSigWords eventDef) ptr 0
          world) = some irSourceWorld) :
    sourceWorld = irSourceWorld := by
  have hscalar := eventDefScalarProofSupported_eq_true_of_eventEmissionProofSupported
    hsupport hfind
  rw [eventUnindexedEntryParams_eq_filter hargsLen hargExprsLen,
    eventWriteUnindexed_filter_unindexed hvalueLen] at hirWrite
  simp [SourceSemantics.eventScratchWorldAfterEmit?, hfind, hscalar,
    SourceSemantics.writeEventSignatureScratch] at hsourceWorld
  rw [← hptrSrc] at hsourceWorld
  change SourceSemantics.writeUnindexedEventScratch eventDef.params values ptr
    (SourceSemantics.writeEventSignatureScratchFrom (eventSigWords eventDef) ptr 0 world) =
      some sourceWorld at hsourceWorld
  rw [SourceSemantics.writeUnindexedEventScratch, hirWrite] at hsourceWorld
  cases hsourceWorld
  rfl

private theorem eventEmitBlock_exec
    {state mid final : IRState} {eventDef : EventDef} {args : List Expr}
    {argExprs : List YulExpr} {compiledIR : List YulStmt} {extraFuel : Nat}
    (hcompiled : compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs)
    (hslack : sizeOf compiledIR - compiledIR.length ≤ extraFuel)
    (hprefix : StmtsContinueFromTo state (eventEmitPrefixStmts eventDef) mid)
    (hsuffix : StmtsContinueFromTo mid (eventEmitSuffixStmts eventDef args argExprs) final) :
    execIRStmts (compiledIR.length + extraFuel + 1) state compiledIR = .continue final := by
  refine eventExecIRStmts_single_event_block ?_ hslack
    (StmtsContinueFromTo_append hprefix hsuffix)
  rw [hcompiled, eventEmitPrefixStmts, eventSigWords,
    ← eventSignatureStoreStmtsFromChunks_eq_words]
  simp [compileScalarEmitFromCompiledArgs, eventSignatureStoreStmtsFromChunks,
    scalarEventUnindexedStores]

private theorem eventEmit_execWithInternals_eq
    {runtimeContract : IRContract} {state final : IRState} {eventDef : EventDef}
    {args : List Expr} {argExprs : List YulExpr} {compiledIR : List YulStmt} {fuel : Nat}
    (hinternal : runtimeContract.internalFunctions = [])
    (hcompiled : compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs)
    (hplainIR : execIRStmts fuel state compiledIR = .continue final) :
    execIRStmtsWithInternals runtimeContract fuel state compiledIR =
      externalIRExecResultToWithInternals (.continue final) := by
  refine (execIRStmtsWithInternals_eq_execIRStmts_of_callsDisjoint runtimeContract
      fuel state compiledIR
      (YulStmtListCallsDisjointFromInternalTable_of_internalFunctions_nil
        runtimeContract hinternal compiledIR ?_)).trans ?_
  · rw [hcompiled]
    exact eventCompiledScalarEmit_legacy eventDef args argExprs
  · simp only [hplainIR, externalIRExecResultToWithInternals]

private theorem eventEmit_logData_eq
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state stateU : IRState} {eventDef : EventDef} {argExprs : List YulExpr}
    {values : List Nat} {ptr : Nat} {sigWorld world' : Verity.ContractState}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hunindexedRel : List.Forall₂ (EventUnindexedEntryOk scope stateU)
      (eventEmitUnindexed eventDef args argExprs)
      (eventValuesForKind EventParamKind.unindexed eventDef.params values))
    (hwrite : SourceSemantics.writeUnindexedEventScratchFrom
        ((eventEmitUnindexed eventDef args argExprs).map (fun entry => entry.1))
        (eventValuesForKind EventParamKind.unindexed eventDef.params values) ptr 0
        sigWorld = some world') :
    yulLogDataWords (fun o => (world'.memory o).val) ptr
        (eventUnindexedHeadSize (eventEmitUnindexed eventDef args argExprs)) =
      eventEncodedValuesForKind EventParamKind.unindexed eventDef.params values := by
  have hparams := eventUnindexedEntryParams_eq_filter hctx.argsLen hctx.argExprsLen
  have hvalLen :
      (eventValuesForKind EventParamKind.unindexed eventDef.params values).length =
        (eventDef.params.filter
          (fun param => param.kind == EventParamKind.unindexed)).length := by
    rw [← List.Forall₂.length_eq hunindexedRel]
    simpa using congrArg List.length hparams
  rw [eventUnindexedHeadSize_eq_values hunindexedRel,
    ← eventEncodedValuesForKind_filter_self (kind := EventParamKind.unindexed)
      hctx.valuesLen]
  rw [hparams] at hwrite
  exact eventYulLogDataWords_of_writeUnindexedScratch hwrite
    (by intro p hp; simpa using (List.mem_filter.mp hp).2) hvalLen
    (eventUnindexedParams_length_le_scratch hctx.support hctx.find)

private theorem eventEmit_log_eq
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state : IRState} {eventDef : EventDef} {argExprs : List YulExpr}
    {values : List Nat} {event : Verity.Event} {ptr : Nat} {world' : Verity.ContractState}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hevent : SourceSemantics.eventFromResolvedArgs? spec.events eventName values = some event)
    (hdata : yulLogDataWords (fun o => (world'.memory o).val) ptr
        (eventUnindexedHeadSize (eventEmitUnindexed eventDef args argExprs)) =
      eventEncodedValuesForKind EventParamKind.unindexed eventDef.params values) :
    encodeYulLogEvent (fun o => (world'.memory o).val) ptr
        (eventUnindexedHeadSize (eventEmitUnindexed eventDef args argExprs))
        (SourceSemantics.eventSignatureTopic eventDef ::
          eventEncodedValuesForKind EventParamKind.indexed
            ((eventEmitIndexed eventDef args argExprs).map (fun entry => entry.1))
            (eventValuesForKind EventParamKind.indexed eventDef.params values)) =
      SourceSemantics.encodeEvent event := by
  rw [eventIndexedEntryParams_eq_filter hctx.argsLen hctx.argExprsLen,
    eventEncodedValuesForKind_filter_self hctx.valuesLen,
    eventFromResolvedArgs?_encoded hctx.find hevent]
  simp [encodeYulLogEvent, hdata]

private theorem eventEmit_world_eq
    {world world' : Verity.ContractState} {words : List Nat} {ptr : Nat}
    {params : List EventParam} {values : List Nat}
    (hwrite : SourceSemantics.writeUnindexedEventScratchFrom params values ptr 0
      (SourceSemantics.writeEventSignatureScratchFrom words ptr 0 world) = some world') :
    { world with memory := world'.memory, byteMemory := world'.byteMemory } = world' := by
  have hsigUpdate := eventSignatureScratch_memory_update words ptr 0 world
  have hunindexedUpdate := eventWriteUnindexedScratch_memory_update hwrite
  calc { world with memory := world'.memory, byteMemory := world'.byteMemory }
      = { ({ world with
              memory := (SourceSemantics.writeEventSignatureScratchFrom words ptr 0 world).memory
              byteMemory :=
                (SourceSemantics.writeEventSignatureScratchFrom words ptr 0 world).byteMemory })
          with memory := world'.memory, byteMemory := world'.byteMemory } := rfl
    _ = { SourceSemantics.writeEventSignatureScratchFrom words ptr 0 world with
          memory := world'.memory, byteMemory := world'.byteMemory } := by
        rw [hsigUpdate]
    _ = world' := hunindexedUpdate

private theorem eventEmit_bindingsExact_next
    {scope : List String} {eventName : String} {args : List Expr}
    {bindings : List (String × Nat)} {state : IRState} {ptr topic0 : Nat}
    {irMemory : Nat → Nat}
    (hcore : ∀ expr ∈ args, FunctionBody.ExprCompileCore expr)
    (hinScope : ∀ expr ∈ args, FunctionBody.exprBoundNamesInScope expr scope)
    (hexact : FunctionBody.bindingsExactlyMatchIRVarsOnScope scope bindings state)
    (hfresh : "__evt_ptr" ∉ scope ∧ "__evt_topic0" ∉ scope) :
    FunctionBody.bindingsExactlyMatchIRVarsOnScope
      (stmtNextScope scope (Stmt.emit eventName args)) bindings
      { (state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0 with
          memory := irMemory
          events := ((state.setVar "__evt_ptr" ptr).setVar "__evt_topic0" topic0).events } := by
  have hincl := eventStmtNextScope_emit_included (eventName := eventName) hcore hinScope
  refine eventBindingsExactlyMatch_after_emit
    (fun name hname => hexact name (hincl name hname)) ⟨?_, ?_⟩
  · exact fun hmem => hfresh.1 (hincl "__evt_ptr" hmem)
  · exact fun hmem => hfresh.2 (hincl "__evt_topic0" hmem)

private theorem eventEmit_stepMatches
    {spec : CompilationModel} {fields : List Field} {scope : List String}
    {eventName : String} {args : List Expr} {runtime : SourceSemantics.RuntimeState}
    {state : IRState} {eventDef : EventDef} {argExprs : List YulExpr}
    {values : List Nat} {event : Verity.Event} {sigWorld world' : Verity.ContractState}
    {ptr dataSize topic0 : Nat} {topics : List Nat}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hworld : { runtime.world with
        memory := world'.memory, byteMemory := world'.byteMemory } = world')
    (hlog : encodeYulLogEvent (fun o => (world'.memory o).val) ptr dataSize
        (topic0 :: topics) = SourceSemantics.encodeEvent event) :
    stmtStepMatchesIRExecWithInternals fields (stmtNextScope scope (Stmt.emit eventName args))
      (.continue { runtime with
        world := { world' with events := runtime.world.events ++ [event] } })
      (externalIRExecResultToWithInternals (.continue
        ((eventWithWorldMemory
          ((eventWithWorldMemory (state.setVar "__evt_ptr" ptr) sigWorld).setVar
            "__evt_topic0" topic0) world').appendYulLog ptr dataSize (topic0 :: topics)))) := by
  simp [externalIRExecResultToWithInternals, stmtStepMatchesIRExecWithInternals]
  refine ⟨?_, ?_, hctx.bounded, ?_⟩
  · exact eventRuntimeStateMatchesIR_after_emit_scratch hctx.runtimeMatch hworld hlog
  · intro name hname
    simpa [IRState.appendYulLog, IRState.setVar, IRState.getVar, eventWithWorldMemory] using
      eventEmit_bindingsExact_next (ptr := ptr) (topic0 := topic0)
        (irMemory := fun o => (world'.memory o).val) hctx.core hctx.inScope
        hctx.bindingsExact hctx.fresh name hname
  · exact FunctionBody.scopeNamesPresent_of_included hctx.scopePresent
      (eventStmtNextScope_emit_included hctx.core hctx.inScope)

private theorem eventEmitBridge_of_scratch
    {runtimeContract : IRContract} {spec : CompilationModel} {fields : List Field}
    {scope : List String} {eventName : String} {args : List Expr}
    {runtime : SourceSemantics.RuntimeState} {state : IRState} {eventDef : EventDef}
    {argExprs : List YulExpr} {values : List Nat} {compiledIR : List YulStmt}
    {helperFuel extraFuel ptr : Nat} {event : Verity.Event} {world' : Verity.ContractState}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hptr : state.memory Compiler.Constants.freeMemoryPointer = ptr)
    (hcompiled : compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs)
    (hslack : sizeOf compiledIR - compiledIR.length ≤ extraFuel)
    (hinternal : runtimeContract.internalFunctions = [])
    (hevent : SourceSemantics.eventFromResolvedArgs? spec.events eventName values = some event)
    (hsource : SourceSemantics.execStmtWithHelpers spec fields helperFuel runtime
      (Stmt.emit eventName args) = .continue { runtime with
        world := { world' with events := runtime.world.events ++ [event] } })
    (hirWrite : SourceSemantics.writeUnindexedEventScratchFrom
      ((eventEmitUnindexed eventDef args argExprs).map (fun entry => entry.1))
      (eventValuesForKind EventParamKind.unindexed eventDef.params values) ptr 0
      (SourceSemantics.writeEventSignatureScratchFrom (eventSigWords eventDef) ptr 0
        runtime.world) = some world')
    (hunindexed : StmtsContinueFromTo (eventTopicState state runtime.world eventDef ptr)
      (scalarEventUnindexedStoresFrom (eventEmitUnindexed eventDef args argExprs) (0 * 32))
      (eventWithWorldMemory (eventTopicState state runtime.world eventDef ptr) world')) :
    EventEmitStepGoal runtimeContract spec fields scope eventName args runtime state
      compiledIR helperFuel extraFuel := by
  have hirEvalTopic := eventEmit_irEval_topic hctx (world := runtime.world) (ptr := ptr)
  have hlog := eventLogStmt_continue_le_three (ptr := ptr)
    (dataSize := eventUnindexedHeadSize (eventEmitUnindexed eventDef args argExprs))
    (topic0 := SourceSemantics.eventSignatureTopic eventDef)
    (by simp [eventTopicState, eventSigState, IRState.getVar, IRState.setVar,
      eventWithWorldMemory])
    (by simp [eventTopicState, IRState.getVar, IRState.setVar, eventWithWorldMemory])
    (eventEmit_indexedRel hctx (world' := world') hirEvalTopic)
    (eventEmissionProofSupported_eventIndexedArgs_length_le_three argExprs
      hctx.support hctx.find)
  have hplainIR := eventEmitBlock_exec hcompiled hslack
    (eventEmitPrefix_continue hptr (eventRuntimeMatch_memory_eq hctx.runtimeMatch)
      (FunctionBody.runtimeStateMatchesIR_byteMemory hctx.runtimeMatch).symm
      (eventSignatureWords_length_le_scratch hctx.support hctx.find))
    (StmtsContinueFromTo_append hunindexed hlog)
  refine ⟨_, _, hsource, eventEmit_execWithInternals_eq hinternal hcompiled hplainIR, ?_⟩
  exact eventEmit_stepMatches hctx (eventEmit_world_eq hirWrite)
    (eventEmit_log_eq hctx hevent
      (eventEmit_logData_eq hctx (eventEmit_unindexedRel hctx hirEvalTopic) hirWrite))

private theorem eventEmitBridge_of_ctx
    {runtimeContract : IRContract} {spec : CompilationModel} {fields : List Field}
    {scope : List String} {eventName : String} {args : List Expr}
    {runtime : SourceSemantics.RuntimeState} {state : IRState} {eventDef : EventDef}
    {argExprs : List YulExpr} {values : List Nat} {compiledIR : List YulStmt}
    {helperFuel extraFuel : Nat} {event : Verity.Event} {sourceWorld : Verity.ContractState}
    (hctx : EventEmitBridgeCtx spec fields scope eventName args runtime state eventDef
      argExprs values)
    (hcompiled : compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs)
    (hslack : sizeOf compiledIR - compiledIR.length ≤ extraFuel)
    (hinternal : runtimeContract.internalFunctions = [])
    (hevent : SourceSemantics.eventFromResolvedArgs? spec.events eventName values = some event)
    (hsourceWorld : SourceSemantics.eventScratchWorldAfterEmit? spec.events eventName values
      runtime.world = some sourceWorld)
    (hsource : SourceSemantics.execStmtWithHelpers spec fields helperFuel runtime
      (Stmt.emit eventName args) = .continue { runtime with
        world := { sourceWorld with events := runtime.world.events ++ [event] } }) :
    EventEmitStepGoal runtimeContract spec fields scope eventName args runtime state
      compiledIR helperFuel extraFuel := by
  have hirEvalTopic := eventEmit_irEval_topic hctx (world := runtime.world)
    (ptr := state.memory Compiler.Constants.freeMemoryPointer)
  rcases eventUnindexedStores_continue (wordIdx := 0)
      (ptr := state.memory Compiler.Constants.freeMemoryPointer)
      (srcWorld := SourceSemantics.writeEventSignatureScratchFrom (eventSigWords eventDef)
        (state.memory Compiler.Constants.freeMemoryPointer) 0 runtime.world)
      (by simp [eventTopicState, eventSigState, IRState.getVar, IRState.setVar,
        eventWithWorldMemory])
      (fun _ => rfl) rfl (eventEmit_unindexedRel hctx hirEvalTopic) with
    ⟨irSourceWorld, hirWrite, hunindexed⟩
  have hsrcEq := eventEmit_sourceWorld_eq hctx.support hctx.find hctx.argsLen
    hctx.argExprsLen hctx.valuesLen
    (eventRuntimeMatch_memory_eq hctx.runtimeMatch _) hsourceWorld hirWrite
  subst hsrcEq
  exact eventEmitBridge_of_scratch hctx rfl hcompiled hslack hinternal hevent hsource
    hirWrite hunindexed

private theorem eventEmitBridge_of_compiled
    {runtimeContract : IRContract} {spec : CompilationModel} {fields : List Field}
    {scope : List String} {eventName : String} {args : List Expr}
    {runtime : SourceSemantics.RuntimeState} {state : IRState} {eventDef : EventDef}
    {argExprs : List YulExpr} {compiledIR : List YulStmt} {helperFuel extraFuel : Nat}
    (hsupport : eventEmissionProofSupported spec.events eventName args = true)
    (hsurface : args.any exprTouchesUnsupportedContractSurface = false)
    (hfind : spec.events.find? (·.name == eventName) = some eventDef)
    (hargExprs : CompilationModel.compileExprList fields .calldata args = Except.ok argExprs)
    (hcompiled : compiledIR = compileScalarEmitFromCompiledArgs eventDef args argExprs)
    (hinScope : ∀ arg ∈ args, FunctionBody.exprBoundNamesInScope arg scope)
    (hfresh : "__evt_ptr" ∉ scope ∧ "__evt_topic0" ∉ scope)
    (hinternal : runtimeContract.internalFunctions = [])
    (hexact : FunctionBody.bindingsExactlyMatchIRVarsOnScope scope runtime.bindings state)
    (hscope : FunctionBody.scopeNamesPresent scope runtime.bindings)
    (hbounded : FunctionBody.bindingsBounded runtime.bindings)
    (hmatch : FunctionBody.runtimeStateMatchesIR fields runtime state)
    (hslack : sizeOf compiledIR - compiledIR.length ≤ extraFuel) :
    EventEmitStepGoal runtimeContract spec fields scope eventName args runtime state
      compiledIR helperFuel extraFuel := by
  have hcore := eventExprList_compile_core_of_contractSurfaceClosed hsurface
  rcases eval_compileExprList_core_of_scope hcore hexact hinScope hbounded hscope
      hmatch hargExprs with ⟨values, heval, hirEval⟩
  have hhelperEval :
      SourceSemantics.evalExprListWithHelpers spec fields helperFuel runtime args =
        some values := by
    rw [eventEvalExprListWithHelpers_eq_evalExprList_of_contractSurfaceClosed
      spec fields helperFuel runtime hsurface, heval]
  rcases SourceSemantics.execStmtWithHelpers_emit_supported_continues
      hhelperEval hsupport with ⟨event, sourceWorld, hevent, hsourceWorld, hsource⟩
  have hargsLen := eventEmissionProofSupported_args_length hsupport hfind
  have hvalueLen : values.length = eventDef.params.length := by
    simpa [hargsLen] using SourceSemantics.evalExprListWithHelpers_length_of_some hhelperEval
  refine eventEmitBridge_of_ctx ⟨hsupport, hfind, hcore, hinScope, hfresh, hexact, hscope,
      hbounded, hmatch, hirEval, ?_, ?_, hargsLen, ?_, hvalueLen⟩
    hcompiled hslack hinternal hevent hsourceWorld hsource
  · exact eventCompileExprList_atomic_shapes
      (args_all_atomic_of_eventEmissionProofSupported hsupport) hinScope hargExprs
  · exact eventEvalExprList_values_lt hcore hexact hinScope hbounded hscope hmatch heval
  · rw [List.Forall₂.length_eq hirEval, hvalueLen]

/-- Scalar `.emit` semantic bridge: the source event emission and the compiled
IR log block step in lockstep, preserving the generic state relations. -/
theorem eventEmitHeadStepSemanticBridge
    {runtimeContract : IRContract}
    {spec : CompilationModel}
    {fields : List Field} :
    ∀ {scope : List String} {eventName : String} {args : List Expr}
        {compiledIR : List YulStmt},
      eventEmissionProofSupported spec.events eventName args = true →
      args.any exprTouchesUnsupportedContractSurface = false →
      CompilationModel.compileStmt fields spec.events spec.errors .calldata
        [] false scope [] (Stmt.emit eventName args) = Except.ok compiledIR →
      (∀ arg ∈ args, FunctionBody.exprBoundNamesInScope arg scope) →
      ("__evt_ptr" ∉ scope ∧ "__evt_topic0" ∉ scope) →
      runtimeContract.internalFunctions = [] →
      ∀ (runtime : SourceSemantics.RuntimeState)
        (state : IRState)
        (helperFuel : Nat)
        (extraFuel : Nat),
        0 < helperFuel →
        FunctionBody.bindingsExactlyMatchIRVarsOnScope scope runtime.bindings state →
        FunctionBody.scopeNamesPresent scope runtime.bindings →
        FunctionBody.bindingsBounded runtime.bindings →
        FunctionBody.runtimeStateMatchesIR fields runtime state →
        sizeOf compiledIR - compiledIR.length ≤ extraFuel →
        ∃ sourceResult irExec,
          SourceSemantics.execStmtWithHelpers spec fields helperFuel runtime
            (Stmt.emit eventName args) = sourceResult ∧
          execIRStmtsWithInternals runtimeContract
            (compiledIR.length + extraFuel + 1) state compiledIR = irExec ∧
          stmtStepMatchesIRExecWithInternals
            fields (stmtNextScope scope (Stmt.emit eventName args))
            sourceResult irExec := by
  intro scope eventName args compiledIR hsupport hsurface hcompile hinScope
    hfresh hinternal runtime state helperFuel extraFuel _hfuel hexact hscope
    hbounded hmatch hslack
  rcases eventCompileStmt_emit_scalar_shape hsupport hsurface hcompile with
    ⟨eventDef, argExprs, hfind, hargExprs, hcompiled⟩
  exact eventEmitBridge_of_compiled hsupport hsurface hfind hargExprs hcompiled hinScope
    hfresh hinternal hexact hscope hbounded hmatch hslack

/-- Discharge the event-head semantic bridge catalog with the scalar `.emit`
bridge theorem, completing the evidence chain from the surface interface down
to the compiled-IR log semantics. -/
theorem eventHeadStepSemanticBridgeCatalog
    {runtimeContract : IRContract}
    {spec : CompilationModel}
    {fields : List Field} :
    EventHeadStepSemanticBridgeCatalog runtimeContract spec fields :=
  ⟨eventEmitHeadStepSemanticBridge⟩

end Compiler.Proofs.IRGeneration
