import Compiler.Proofs.SolidityImport.SolAST.Eval

set_option autoImplicit false

/-!
# Inlining internal calls on the SolAST side (`Inline`)

`solidity_import` inlines every internal call by substitution: the model contains the callee's
code with its parameters replaced by the caller's arguments and no call frame. To relate such a
model to a SolAST `internalCall`, the certificate checker inlines the call on the SolAST side
too, and certifies the result against the model.

This file defines that inlining for a restricted but common class of callees and proves that it
preserves SolAST evaluation exactly:

* `substExpr σ e` replaces each callee parameter `p` read as `.var p ty` by the caller variable
  `σ(p)` read at the same type. It is defined only on call-free expressions (no `internalCall`,
  no `assumedExpr`) whose variables are all parameters.
* `substExpr_sound`: evaluating `e` in the callee frame and `substExpr σ e` in the caller frame
  give the same words, revert data and checkpoint, when the two states differ only in their
  locals and every parameter holds the cleaned value of its caller variable (`FrameAgree`).
  Both evaluations leave their state unchanged.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.Inline

open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.CompilationModel.Denote (DenoteOracle)
open Compiler.Proofs.SolidityImport.SolAST

/-- A parameter substitution: callee parameter name, caller variable name, parameter type. -/
abbrev ParamSubst := List (String × String × SolType)

/-- Look up a callee parameter. -/
def substFind (σ : ParamSubst) (p : String) : Option (String × SolType) :=
  (σ.find? (·.1 == p)).map (·.2)

/-- Substitute callee parameters by caller variables in a call-free expression. -/
def substExpr (σ : ParamSubst) : SolExpr → Option SolExpr
  | .lit v ty => some (.lit v ty)
  | .var p ty =>
      match substFind σ p with
      | some (y, pty) => if ty = pty then some (.var y ty) else none
      | none => none
  | .immutable n ty => some (.immutable n ty)
  | .env v => some (.env v)
  | .erc7201Root s n => some (.erc7201Root s n)
  | .topSlot s ty => some (.topSlot s ty)
  | .mapIndex b k kt vt => do
      let b' ← substExpr σ b
      let k' ← substExpr σ k
      pure (.mapIndex b' k' kt vt)
  | .structFieldSlot b off ty => do
      let b' ← substExpr σ b
      pure (.structFieldSlot b' off ty)
  | .storageRead s pk ty => do
      let s' ← substExpr σ s
      pure (.storageRead s' pk ty)
  | .unOp op ty ch a => do
      let a' ← substExpr σ a
      pure (.unOp op ty ch a')
  | .binOp op ty ch l r => do
      let l' ← substExpr σ l
      let r' ← substExpr σ r
      pure (.binOp op ty ch l' r')
  | .cast f t a => do
      let a' ← substExpr σ a
      pure (.cast f t a')
  | .cond cd t e => do
      let cd' ← substExpr σ cd
      let t' ← substExpr σ t
      let e' ← substExpr σ e
      pure (.cond cd' t' e')
  | .internalCall _ _ _ => none
  | .assumedExpr _ _ _ => none

/-- The callee state `A` and the caller state `B` differ only in their locals, and every
    parameter of `σ` holds, after cleaning at its type, the value of its caller variable. -/
structure FrameAgree (σ : ParamSubst) (A B : SolState) : Prop where
  exec_eq : A.exec = { B.exec with locals := A.exec.locals }
  txEnv_eq : A.txEnv = B.txEnv
  unchecked_eq : A.inUnchecked = B.inUnchecked
  vars : ∀ p y ty, substFind σ p = some (y, ty) →
    ty.clean (A.exec.getLocal p) = ty.clean (B.exec.getLocal y)

theorem FrameAgree.sload {σ : ParamSubst} {A B : SolState} (h : FrameAgree σ A B)
    (slot : Word) : A.exec.sload slot = B.exec.sload slot := by
  rw [h.exec_eq]; rfl

theorem FrameAgree.checkpoint {σ : ParamSubst} {A B : SolState} (h : FrameAgree σ A B) :
    A.exec.checkpoint = B.exec.checkpoint := by
  rw [h.exec_eq]

/-- Agreement of the two evaluations: equal words with unchanged states, or equal reverts. -/
def OutcomeAgree (A B : SolState) : ExprOutcome → ExprOutcome → Prop
  | .ok v1 s1, .ok v2 s2 => v1 = v2 ∧ s1 = A ∧ s2 = B
  | .rev b1 c1, .rev b2 c2 => b1 = b2 ∧ c1 = c2
  | _, _ => False

/-- `OutcomeAgree` for single-word outcomes. -/
def WordAgree (A B : SolState) : ExprWordOutcome → ExprWordOutcome → Prop
  | .ok v1 s1, .ok v2 s2 => v1 = v2 ∧ s1 = A ∧ s2 = B
  | .rev b1 c1, .rev b2 c2 => b1 = b2 ∧ c1 = c2
  | _, _ => False

theorem OutcomeAgree.toOne {σ : ParamSubst} {A B : SolState} (hAg : FrameAgree σ A B)
    {x y : ExprOutcome} (h : OutcomeAgree A B x y) : WordAgree A B x.toOne y.toOne := by
  rcases x with ⟨vs, s1⟩ | ⟨b1, c1⟩ | _ <;> rcases y with ⟨ws, s2⟩ | ⟨b2, c2⟩ | _ <;>
    simp only [OutcomeAgree] at h
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases vs with _ | ⟨w, _ | ⟨w', rest⟩⟩ <;>
      simp [ExprOutcome.toOne, WordAgree, hAg.checkpoint]
  · rcases h with ⟨rfl, rfl⟩
    simp [ExprOutcome.toOne, WordAgree]

/-- Continue a single-word outcome (the shape of every sequencing step of `evalExpr`). -/
def wbind (x : ExprWordOutcome) (f : Word → SolState → ExprOutcome) : ExprOutcome :=
  match x with
  | .ok w s => f w s
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

/-- Sequencing: agreeing first steps followed by agreeing continuations agree. -/
theorem WordAgree.bind {A B : SolState} {x y : ExprWordOutcome} (h : WordAgree A B x y)
    {f g : Word → SolState → ExprOutcome} (hfg : ∀ w, OutcomeAgree A B (f w A) (g w B)) :
    OutcomeAgree A B (wbind x f) (wbind y g) := by
  rcases x with ⟨v1, s1⟩ | ⟨b1, c1⟩ | _ <;> rcases y with ⟨v2, s2⟩ | ⟨b2, c2⟩ | _ <;>
    simp only [WordAgree] at h
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact hfg v1
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩


section
variable (σ : ParamSubst) (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)

theorem outcomeAgree_unchanged {A B : SolState} (v : List Word) :
    OutcomeAgree A B (.ok v A) (.ok v B) := ⟨rfl, rfl, rfl⟩

/-- Substituting callee parameters by agreeing caller variables preserves evaluation. -/
theorem substExpr_sound : ∀ (e e' : SolExpr), substExpr σ e = some e' →
    ∀ (fuel fuel' : Nat) (A B : SolState), FrameAgree σ A B →
      OutcomeAgree A B (evalExpr fuel c o a A e) (evalExpr fuel' c o a B e')
  | .lit v ty, e', h, fuel, fuel', A, B, _ => by
      simp only [substExpr, Option.some.injEq] at h; subst h
      simp only [evalExpr]; exact outcomeAgree_unchanged _
  | .var p ty, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr] at h
      split at h
      · rename_i y pty hF
        split at h
        · rename_i hTy
          simp only [Option.some.injEq] at h; subst h
          subst hTy
          simp only [evalExpr]
          rw [hAg.vars p y ty hF]
          exact outcomeAgree_unchanged _
        · cases h
      · cases h
  | .immutable n ty, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.some.injEq] at h; subst h
      simp only [evalExpr]; rw [hAg.txEnv_eq]; exact outcomeAgree_unchanged _
  | .env v, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.some.injEq] at h; subst h
      simp only [evalExpr]; rw [hAg.txEnv_eq]; exact outcomeAgree_unchanged _
  | .erc7201Root sl n, e', h, fuel, fuel', A, B, _ => by
      simp only [substExpr, Option.some.injEq] at h; subst h
      simp only [evalExpr]; exact outcomeAgree_unchanged _
  | .topSlot sl ty, e', h, fuel, fuel', A, B, _ => by
      simp only [substExpr, Option.some.injEq] at h; subst h
      simp only [evalExpr]; exact outcomeAgree_unchanged _
  | .mapIndex b k kt vt, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b', hb, k', hk, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound b b' hb fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      refine WordAgree.bind ((substExpr_sound k k' hk fuel fuel' A B hAg).toOne hAg) ?_
      intro w2
      exact outcomeAgree_unchanged _
  | .structFieldSlot b off ty, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound b b' hb fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      exact outcomeAgree_unchanged _
  | .storageRead sl pk ty, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨sl', hs, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound sl sl' hs fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      try dsimp only
      rw [hAg.sload]
      exact outcomeAgree_unchanged _
  | .unOp op ty ch x, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x', hx, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound x x' hx fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      try dsimp only
      rw [hAg.unchecked_eq]
      cases evalPureUnOp op ty (ch && !B.inUnchecked) w with
      | ok r => exact outcomeAgree_unchanged _
      | error bytes => exact ⟨rfl, hAg.checkpoint⟩
  | .binOp op ty ch l r, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨l', hl, r', hr, rfl⟩ := h
      have ihl := (substExpr_sound l l' hl fuel fuel' A B hAg).toOne hAg
      have ihr := (substExpr_sound r r' hr fuel fuel' A B hAg).toOne hAg
      cases op
      case logAnd =>
        simp only [evalExpr]
        refine WordAgree.bind ihl ?_
        intro w
        try dsimp only
        split
        · exact outcomeAgree_unchanged _
        · refine WordAgree.bind ihr ?_
          intro w2
          exact outcomeAgree_unchanged _
      case logOr =>
        simp only [evalExpr]
        refine WordAgree.bind ihl ?_
        intro w
        try dsimp only
        split
        · exact outcomeAgree_unchanged _
        · refine WordAgree.bind ihr ?_
          intro w2
          exact outcomeAgree_unchanged _
      all_goals
        simp only [evalExpr]
        refine WordAgree.bind ihl ?_
        intro w
        refine WordAgree.bind ihr ?_
        intro w2
        try dsimp only
        rw [hAg.unchecked_eq]
        split
        · exact outcomeAgree_unchanged _
        · exact ⟨rfl, hAg.checkpoint⟩
  | .cast f t x, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x', hx, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound x x' hx fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      try dsimp only
      cases evalCast f t w with
      | ok r => exact outcomeAgree_unchanged _
      | error bytes => exact ⟨rfl, hAg.checkpoint⟩
  | .cond cd t el, e', h, fuel, fuel', A, B, hAg => by
      simp only [substExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨cd', hcd, t', ht, el', hel, rfl⟩ := h
      simp only [evalExpr]
      refine WordAgree.bind ((substExpr_sound cd cd' hcd fuel fuel' A B hAg).toOne hAg) ?_
      intro w
      try dsimp only
      split
      · exact substExpr_sound t t' ht fuel fuel' A B hAg
      · exact substExpr_sound el el' hel fuel fuel' A B hAg
  | .internalCall _ _ _, e', h, _, _, _, _, _ => by simp [substExpr] at h
  | .assumedExpr _ _ _, e', h, _, _, _, _, _ => by simp [substExpr] at h

end

/-! ## Inlining a call -/

/-- The substitution for a call whose arguments are caller variables read at the parameters'
    types (named parameters only). -/
def paramSubstOf : List SolParam → List SolExpr → Option ParamSubst
  | [], [] => some []
  | p :: ps, .var y ty :: as =>
      if ty = p.ty ∧ p.name ≠ "" then (paramSubstOf ps as).map ((p.name, y, p.ty) :: ·)
      else none
  | _, _ => none

/-- The callee shapes inlined as an expression, and their inlined form in the caller:
    `ret = e` becomes `e`; `if (cd) return x; ret = y` becomes `cd ? x : y`. -/
def inlineCallee (fn : SolFunction) (σ : ParamSubst) : Option SolExpr :=
  match fn.body with
  | [.assignLocal _ _ e] => substExpr σ e
  | [.ifStmt cd [.returnStmts [x]] [], .assignLocal _ _ y] => do
      let cd' ← substExpr σ cd
      let x' ← substExpr σ x
      let y' ← substExpr σ y
      pure (.cond cd' x' y')
  | _ => none

/-- The returned words of a call to `fn` come from the callee expressions listed here. -/
def calleeResultExprs (fn : SolFunction) : List SolExpr :=
  match fn.body with
  | [.assignLocal _ _ e] => [e]
  | [.ifStmt _ [.returnStmts [x]] [], .assignLocal _ _ y] => [x, y]
  | _ => []

/-- Structural conditions under which `inlineCallee` agrees with the call. -/
def inlineCallOk (fn : SolFunction) (retTys : List SolType) : Bool :=
  fn.modifiers.isEmpty && decide ((fn.params.map (·.name)).Nodup) &&
  match fn.returns, retTys, fn.body with
  | [r], [rt], [.assignLocal n ty _] => n == r.name && !r.name.isEmpty &&
      decide (ty = rt) && decide (r.ty = rt)
  | [r], [rt], [.ifStmt _ [.returnStmts [_]] [], .assignLocal n ty _] =>
      n == r.name && !r.name.isEmpty && decide (ty = rt) && decide (r.ty = rt)
  | _, _, _ => false

/-- `e` only produces words that are clean at `ty`. -/
def CleanFor (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics) (ty : SolType)
    (e : SolExpr) : Prop :=
  ∀ fuel st w st', (evalExpr fuel c o a st e).toOne = .ok w st' → ty.clean w = w

/-- A single-word outcome as an expression outcome. -/
def oneOutcome : ExprWordOutcome → ExprOutcome
  | .ok w s => .ok [w] s
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime

/-- The words a list of caller-variable arguments evaluates to. -/
def argWordsOf (B : SolState) : List SolExpr → List Word
  | [] => []
  | .var y ty :: as => ty.clean (B.exec.getLocal y) :: argWordsOf B as
  | _ :: as => Word.zero :: argWordsOf B as

theorem evalExprList_paramArgs (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
    (fuel : Nat) (B : SolState) :
    ∀ {params : List SolParam} {args : List SolExpr} {σ : ParamSubst},
      paramSubstOf params args = some σ →
      evalExprList fuel c o a B args = .ok (argWordsOf B args) B ∧
        (argWordsOf B args).length = params.length
  | [], [], σ, _ => by simp [argWordsOf]
  | p :: ps, .var y ty :: as, σ, h => by
      simp only [paramSubstOf] at h
      split at h
      · rcases Option.map_eq_some_iff.mp h with ⟨σ', h', _⟩
        have ih := evalExprList_paramArgs c o a fuel B h'
        simp only [evalExprList, evalExpr, ExprOutcome.toOne_ok_singleton, ih.1, argWordsOf,
          List.length_cons, ih.2]
        exact ⟨trivial, trivial⟩
      · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [paramSubstOf] at h
  | _ :: _, .lit _ _ :: _, _, h | _ :: _, .immutable _ _ :: _, _, h
  | _ :: _, .env _ :: _, _, h | _ :: _, .erc7201Root _ _ :: _, _, h
  | _ :: _, .topSlot _ _ :: _, _, h | _ :: _, .mapIndex _ _ _ _ :: _, _, h
  | _ :: _, .structFieldSlot _ _ _ :: _, _, h | _ :: _, .storageRead _ _ _ :: _, _, h
  | _ :: _, .unOp _ _ _ _ :: _, _, h | _ :: _, .binOp _ _ _ _ _ :: _, _, h
  | _ :: _, .cast _ _ _ :: _, _, h | _ :: _, .cond _ _ _ :: _, _, h
  | _ :: _, .internalCall _ _ _ :: _, _, h | _ :: _, .assumedExpr _ _ _ :: _, _, h => by
      simp [paramSubstOf] at h

theorem setLocal_with_locals (e : SolcoreExecState) (n : String) (v : Word)
    (L : String → Option Word) : { e.setLocal n v with locals := L } = { e with locals := L } :=
  rfl

theorem bindParams_with_locals (L : String → Option Word) :
    ∀ (e : SolcoreExecState) (ps : List SolParam) (ws : List Word),
      { bindParams e ps ws with locals := L } = { e with locals := L }
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | e, p :: ps, w :: ws => by
      simp only [bindParams]
      rw [bindParams_with_locals L _ ps ws]
      split <;> rfl

theorem initNamedReturns_with_locals (L : String → Option Word) :
    ∀ (e : SolcoreExecState) (rs : List SolParam),
      { initNamedReturns e rs with locals := L } = { e with locals := L }
  | _, [] => rfl
  | e, r :: rs => by
      simp only [initNamedReturns]
      rw [initNamedReturns_with_locals L _ rs]
      split <;> rfl

theorem getLocal_setLocal_ne (e : SolcoreExecState) {n m : String} (v : Word) (h : m ≠ n) :
    (e.setLocal n v).getLocal m = e.getLocal m := by
  simp [SolcoreExecState.setLocal, SolcoreExecState.getLocal, h]

theorem getLocal_setLocal_eq (e : SolcoreExecState) (n : String) (v : Word) :
    (e.setLocal n v).getLocal n = v := by
  simp [SolcoreExecState.setLocal, SolcoreExecState.getLocal]

theorem getLocal_bindParams_not_mem (m : String) :
    ∀ (e : SolcoreExecState) (ps : List SolParam) (ws : List Word), m ∉ ps.map (·.name) →
      (bindParams e ps ws).getLocal m = e.getLocal m
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | e, p :: ps, w :: ws, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [bindParams]
      rw [getLocal_bindParams_not_mem m _ ps ws h.2]
      split
      · rfl
      · exact getLocal_setLocal_ne e _ h.1

/-- Every parameter of the substitution holds the cleaned value of its caller variable. -/
theorem bindParams_paramSubst (B : SolState) :
    ∀ {params : List SolParam} {args : List SolExpr} {σ : ParamSubst} (e : SolcoreExecState),
      paramSubstOf params args = some σ → (params.map (·.name)).Nodup →
      ∀ p y ty, substFind σ p = some (y, ty) →
        ty.clean ((bindParams e params (argWordsOf B args)).getLocal p) =
          ty.clean (B.exec.getLocal y)
  | [], [], σ, e, h, _, p, y, ty, hF => by
      simp only [paramSubstOf, Option.some.injEq] at h
      subst h; simp [substFind] at hF
  | q :: ps, .var z tz :: as, σ, e, h, hND, p, y, ty, hF => by
      simp only [paramSubstOf] at h
      split at h
      · rename_i hCond
        rcases Option.map_eq_some_iff.mp h with ⟨σ', h', rfl⟩
        rcases hCond with ⟨hTz, hNe⟩
        simp only [List.map_cons, List.nodup_cons] at hND
        simp only [argWordsOf, bindParams]
        have hNe' : q.name.isEmpty = false := by simpa [String.isEmpty_iff] using hNe
        rw [hNe']
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hpq : q.name = p
        · subst hpq
          simp only [substFind, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hF
          rcases hF with ⟨rfl, rfl⟩
          rw [getLocal_bindParams_not_mem _ _ ps _ hND.1, getLocal_setLocal_eq, hTz]
          simp
        · have hF' : substFind σ' p = some (y, ty) := by
            simpa [substFind, List.find?_cons, hpq] using hF
          exact bindParams_paramSubst B _ h' hND.2 p y ty hF'
      · cases h
  | [], _ :: _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _ => by
      simp [paramSubstOf] at h
  | _ :: _, .lit _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .immutable _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .env _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .erc7201Root _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .topSlot _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .mapIndex _ _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .structFieldSlot _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .storageRead _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .unOp _ _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .binOp _ _ _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .cast _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .cond _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .internalCall _ _ _ :: _, _, _, h, _, _, _, _, _
  | _ :: _, .assumedExpr _ _ _ :: _, _, _, h, _, _, _, _, _ => by simp [paramSubstOf] at h

/-- The two callee shapes `inlineCallOk` accepts. -/
theorem inlineCallOk_cases {fn : SolFunction} {retTys : List SolType}
    (h : inlineCallOk fn retTys = true) :
    fn.modifiers = [] ∧ (fn.params.map (·.name)).Nodup ∧
      ∃ r rt, fn.returns = [r] ∧ retTys = [rt] ∧ r.name.isEmpty = false ∧ r.ty = rt ∧
        ((∃ e, fn.body = [.assignLocal r.name rt e]) ∨
         (∃ cd x y, fn.body = [.ifStmt cd [.returnStmts [x]] [], .assignLocal r.name rt y])) := by
  unfold inlineCallOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hMods, hND⟩, hShape⟩ := h
  refine ⟨hMods, hND, ?_⟩
  split at hShape
  · rename_i _ _ _ r rt n ty e hR hB
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hShape
    obtain ⟨⟨⟨hn, hE⟩, hty⟩, hrt⟩ := hShape
    subst hn hty
    exact ⟨r, ty, hR, rfl, hE, hrt, Or.inl ⟨e, hB⟩⟩
  · rename_i _ _ _ r rt cd x n ty y hR hB
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hShape
    obtain ⟨⟨⟨hn, hE⟩, hty⟩, hrt⟩ := hShape
    subst hn hty
    exact ⟨r, ty, hR, rfl, hE, hrt, Or.inr ⟨cd, x, y, hB⟩⟩
  · cases hShape

theorem exec_eq_of_with_locals {X Y : SolcoreExecState}
    (h : ∀ L, { X with locals := L } = { Y with locals := L }) :
    X = { Y with locals := X.locals } :=
  calc X = { X with locals := X.locals } := rfl
    _ = { Y with locals := X.locals } := h X.locals

/-- The callee frame of a call agrees with the caller frame. -/
theorem calleeFrame_agree {σ : ParamSubst} {B : SolState} {fn : SolFunction}
    {args : List SolExpr}
    (hσ : paramSubstOf fn.params args = some σ) (hND : (fn.params.map (·.name)).Nodup)
    (hUnch : B.inUnchecked = false) :
    FrameAgree σ
      { exec := bindParams (initNamedReturns { B.exec with locals := fun _ => none } fn.returns)
          fn.params (argWordsOf B args)
        txEnv := B.txEnv, inUnchecked := false } B where
  exec_eq := exec_eq_of_with_locals (fun L => by
    rw [bindParams_with_locals, initNamedReturns_with_locals])
  txEnv_eq := rfl
  unchecked_eq := hUnch.symm
  vars := bindParams_paramSubst B _ hσ hND

/-- Leaving the callee frame: the caller locals come back and nothing else differs. -/
theorem restored_eq {σ : ParamSubst} {A B : SolState} (hFA : FrameAgree σ A B)
    {e : SolcoreExecState}
    (he : { e with locals := B.exec.locals } = { A.exec with locals := B.exec.locals }) :
    ({ exec := { e with locals := B.exec.locals }, txEnv := B.txEnv,
       inUnchecked := B.inUnchecked } : SolState) = B := by
  have hA : { A.exec with locals := B.exec.locals } = B.exec := by
    rw [hFA.exec_eq]
  rw [he, hA]

/-- The callee frame `evalInternalCall` builds. -/
def calleeState (B : SolState) (fn : SolFunction) (ws : List Word) : SolState :=
  { exec := bindParams (initNamedReturns { B.exec with locals := fun _ => none } fn.returns)
      fn.params ws
    txEnv := B.txEnv
    inUnchecked := false }

/-- What `evalInternalCall` does with the callee body's outcome. -/
def finishCall (B : SolState) (fn : SolFunction) (retTys : List SolType) :
    SolOutcome → ExprOutcome
  | .cont stEnd =>
      .ok (List.zipWith SolType.clean retTys (collectNamedReturnWords stEnd.exec fn.returns))
        { exec := { stEnd.exec with locals := B.exec.locals }
          txEnv := B.txEnv
          inUnchecked := B.inUnchecked }
  | .ret vals stEnd =>
      let rawWords :=
        if vals.isEmpty && !fn.returns.isEmpty then
          collectNamedReturnWords stEnd.exec fn.returns
        else
          vals
      if rawWords.length != retTys.length then
        .rev [] stEnd.exec.checkpoint
      else
        .ok (List.zipWith SolType.clean retTys rawWords)
          { exec := { stEnd.exec with locals := B.exec.locals }
            txEnv := B.txEnv
            inUnchecked := B.inUnchecked }
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

theorem evalInternalCall_eq (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
    {n : Nat} {B : SolState} {f : String} {ws : List Word} {retTys : List SolType}
    {fn : SolFunction} (hFind : c.findFn? f = some fn) (hLen : ws.length = fn.params.length)
    (hRL : fn.returns.length = retTys.length) (hMods : fn.modifiers = []) :
    evalInternalCall n c o a B f ws retTys =
      finishCall B fn retTys (evalStmtList n c o a none (calleeState B fn ws) fn.body) := by
  simp only [evalInternalCall, hFind, hLen, hRL, bne_self_eq_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, hMods, prepareModifiedBody, calleeState]
  split <;> rename_i heq <;> simp only [heq, finishCall]

/-- A call to an inlinable callee evaluates as its inlined expression in the caller frame. -/
theorem evalExpr_internalCall_inline (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
    {f : String} {args : List SolExpr} {retTys : List SolType} {fn : SolFunction}
    {σ : ParamSubst} {e' : SolExpr} {n : Nat} {B : SolState}
    (hFind : c.findFn? f = some fn)
    (hOk : inlineCallOk fn retTys = true)
    (hσ : paramSubstOf fn.params args = some σ)
    (hInl : inlineCallee fn σ = some e')
    (hClean : ∀ x ∈ calleeResultExprs fn, ∀ rt ∈ retTys, CleanFor c o a rt x)
    (hUnch : B.inUnchecked = false) :
    evalExpr (n + 1) c o a B (.internalCall f args retTys) =
      oneOutcome (evalExpr (n + 1) c o a B e').toOne := by
  obtain ⟨hMods, hND, r, rt, hR, hT, hRn, hRty, hShape⟩ := inlineCallOk_cases hOk
  obtain ⟨hArgs, hLen⟩ := evalExprList_paramArgs c o a (n + 1) B hσ
  have hFA := calleeFrame_agree (fn := fn) hσ hND hUnch
  subst hT
  simp only [evalExpr, hArgs]
  rw [evalInternalCall_eq c o a hFind hLen (by rw [hR]; rfl) hMods]
  have hFA : FrameAgree σ (calleeState B fn (argWordsOf B args)) B :=
    calleeFrame_agree hσ hND hUnch
  generalize calleeState B fn (argWordsOf B args) = A at hFA ⊢
  rcases hShape with ⟨e, hB⟩ | ⟨cd, x, y, hB⟩
  · simp only [inlineCallee, hB] at hInl
    simp only [calleeResultExprs, hB, List.mem_singleton, forall_eq] at hClean
    have hW := (substExpr_sound σ c o a e e' hInl n (n + 1) A B hFA).toOne hFA
    rw [hB]
    rcases hx : (evalExpr n c o a A e).toOne with ⟨w1, s1⟩ | ⟨b1, c1⟩ | _ <;>
      rcases hy : (evalExpr (n + 1) c o a B e').toOne with ⟨w2, s2⟩ | ⟨b2, c2⟩ | _ <;>
      rw [hx, hy] at hW <;> simp only [WordAgree] at hW
    · obtain ⟨rfl, hs1, hs2⟩ := hW
      subst s1 s2
      have hc := hClean n A w1 A hx
      simp only [evalStmtList, evalStmt, hx, finishCall, oneOutcome, hR, collectNamedReturnWords,
        List.map_cons, List.map_nil, hRn, Bool.false_eq_true, ↓reduceIte, getLocal_setLocal_eq,
        hRty, hc, List.zipWith_cons_cons, List.zipWith_nil_left]
      congr 1
      exact restored_eq hFA rfl
    · obtain ⟨rfl, rfl⟩ := hW
      simp only [evalStmtList, evalStmt, hx, finishCall, oneOutcome]
  · simp only [inlineCallee, hB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hInl
    obtain ⟨cd', hcd, x', hx', y', hy', rfl⟩ := hInl
    simp only [calleeResultExprs, hB, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at hClean
    obtain ⟨hCx, hCy⟩ := hClean
    have hWc := (substExpr_sound σ c o a cd cd' hcd n (n + 1) A B hFA).toOne hFA
    have hWx := (substExpr_sound σ c o a x x' hx' n (n + 1) A B hFA).toOne hFA
    have hWy := (substExpr_sound σ c o a y y' hy' n (n + 1) A B hFA).toOne hFA
    rw [hB]
    simp only [evalExpr]
    rcases hc1 : (evalExpr n c o a A cd).toOne with ⟨w1, s1⟩ | ⟨b1, c1⟩ | _ <;>
      rcases hc2 : (evalExpr (n + 1) c o a B cd').toOne with ⟨w2, s2⟩ | ⟨b2, c2⟩ | _ <;>
      rw [hc1, hc2] at hWc <;> simp only [WordAgree] at hWc
    · obtain ⟨rfl, hs1, hs2⟩ := hWc
      subst s1 s2
      by_cases hz : w1.val ≠ 0
      · rcases hx1 : (evalExpr n c o a A x).toOne with ⟨v1, t1⟩ | ⟨b1, c1⟩ | _ <;>
          rcases hx2 : (evalExpr (n + 1) c o a B x').toOne with ⟨v2, t2⟩ | ⟨b2, c2⟩ | _ <;>
          rw [hx1, hx2] at hWx <;> simp only [WordAgree] at hWx
        · obtain ⟨rfl, ht1, ht2⟩ := hWx
          subst t1 t2
          have hc := hCx n A v1 A hx1
          simp only [evalStmtList, evalStmt, evalExprList, hc1, if_pos hz, hx1, ↓reduceIte, finishCall,
            oneOutcome, hx2, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
            List.length_singleton, bne_self_eq_false, List.zipWith_cons_cons,
            List.zipWith_nil_left, hc, ite_true]
          congr 1
          exact restored_eq hFA rfl
        · obtain ⟨rfl, rfl⟩ := hWx
          simp only [evalStmtList, evalStmt, evalExprList, hc1, if_pos hz, hx1, ↓reduceIte, finishCall,
            oneOutcome, hx2, ite_true]
      · rcases hy1 : (evalExpr n c o a A y).toOne with ⟨v1, t1⟩ | ⟨b1, c1⟩ | _ <;>
          rcases hy2 : (evalExpr (n + 1) c o a B y').toOne with ⟨v2, t2⟩ | ⟨b2, c2⟩ | _ <;>
          rw [hy1, hy2] at hWy <;> simp only [WordAgree] at hWy
        · obtain ⟨rfl, ht1, ht2⟩ := hWy
          subst t1 t2
          have hc := hCy n A v1 A hy1
          simp only [evalStmtList, evalStmt, hc1, if_neg hz, hy1, ↓reduceIte, finishCall, oneOutcome,
            hy2, hR, collectNamedReturnWords, List.map_cons, List.map_nil, hRn,
            Bool.false_eq_true, getLocal_setLocal_eq, hRty, hc, List.zipWith_cons_cons,
            List.zipWith_nil_left, ite_false]
          congr 1
          exact restored_eq hFA rfl
        · obtain ⟨rfl, rfl⟩ := hWy
          simp only [evalStmtList, evalStmt, hc1, if_neg hz, hy1, ↓reduceIte, finishCall, oneOutcome,
            hy2, ite_false]
    · obtain ⟨rfl, rfl⟩ := hWc
      simp only [evalStmtList, evalStmt, hc1, finishCall, oneOutcome, hc2, ExprOutcome.toOne_rev]

/-! ## Inlining a void call -/

/-- Substitute callee parameters in a callee statement; storage writes only. -/
def substStmt (σ : ParamSubst) : SolStmt → Option SolStmt
  | .storageWrite sl pk ty rhs => do
      let sl' ← substExpr σ sl
      let rhs' ← substExpr σ rhs
      pure (.storageWrite sl' pk ty rhs')
  | _ => none

def substStmts (σ : ParamSubst) : List SolStmt → Option (List SolStmt)
  | [] => some []
  | s :: rest => do
      let s' ← substStmt σ s
      let rest' ← substStmts σ rest
      pure (s' :: rest')

/-- Agreement of a callee statement run with its inlined run in the caller. -/
def StmtAgree (σ : ParamSubst) (B : SolState) : SolOutcome → SolOutcome → Prop
  | .cont A', .cont B' =>
      FrameAgree σ A' B' ∧ B'.exec.locals = B.exec.locals ∧ B'.txEnv = B.txEnv ∧
        B'.inUnchecked = B.inUnchecked
  | .rev b1 c1, .rev b2 c2 => b1 = b2 ∧ c1 = c2
  | _, _ => False

theorem FrameAgree.sstore {σ : ParamSubst} {A B : SolState} (h : FrameAgree σ A B)
    (slot v : Word) :
    FrameAgree σ { A with exec := A.exec.sstore slot v } { B with exec := B.exec.sstore slot v } where
  exec_eq := by
    show A.exec.sstore slot v = { B.exec.sstore slot v with locals := A.exec.locals }
    rw [h.exec_eq]; rfl
  txEnv_eq := h.txEnv_eq
  unchecked_eq := h.unchecked_eq
  vars := h.vars

/-- Inlined storage writes run in the caller exactly as the callee's writes. -/
theorem substStmts_sound (σ : ParamSubst) (c : SolContract) (o : DenoteOracle)
    (a : AssumedSemantics) (ib : Option (List SolStmt)) (B : SolState) :
    ∀ (ss ss' : List SolStmt), substStmts σ ss = some ss' →
    ∀ (fuel fuel' : Nat) (A B' : SolState), FrameAgree σ A B' →
      B'.exec.locals = B.exec.locals → B'.txEnv = B.txEnv → B'.inUnchecked = B.inUnchecked →
      StmtAgree σ B (evalStmtList fuel c o a none A ss) (evalStmtList fuel' c o a ib B' ss')
  | [], ss', h, fuel, fuel', A, B', hAg, hL, hT, hU => by
      simp only [substStmts, Option.some.injEq] at h; subst h
      simp only [evalStmtList]; exact ⟨hAg, hL, hT, hU⟩
  | s :: rest, ss', h, fuel, fuel', A, B', hAg, hL, hT, hU => by
      simp only [substStmts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨s', hs, rest', hrest, rfl⟩ := h
      cases s <;> simp only [substStmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, reduceCtorEq, false_and, exists_false] at hs
      case storageWrite sl pk ty rhs =>
        obtain ⟨sl', hsl, rhs', hrhs, rfl⟩ := hs
        -- value first, then the slot (`evalStmt_storageWrite`)
        have hW1 := (substExpr_sound σ c o a rhs rhs' hrhs fuel fuel' A B' hAg).toOne hAg
        have hW2 := (substExpr_sound σ c o a sl sl' hsl fuel fuel' A B' hAg).toOne hAg
        simp only [evalStmtList, evalStmt]
        rcases h1 : (evalExpr fuel c o a A rhs).toOne with ⟨w1, s1⟩ | ⟨b1, c1⟩ | _ <;>
          rcases h2 : (evalExpr fuel' c o a B' rhs').toOne with ⟨w2, s2⟩ | ⟨b2, c2⟩ | _ <;>
          rw [h1, h2] at hW1 <;> simp only [WordAgree] at hW1
        · obtain ⟨rfl, hs1, hs2⟩ := hW1
          subst s1 s2
          rcases h3 : (evalExpr fuel c o a A sl).toOne with ⟨v1, t1⟩ | ⟨b1, c1⟩ | _ <;>
            rcases h4 : (evalExpr fuel' c o a B' sl').toOne with ⟨v2, t2⟩ | ⟨b2, c2⟩ | _ <;>
            rw [h3, h4] at hW2 <;> simp only [WordAgree] at hW2
          · obtain ⟨rfl, ht1, ht2⟩ := hW2
            subst t1 t2
            simp only [h1, h2, h3, h4]
            rw [hAg.sload]
            exact substStmts_sound σ c o a ib B rest rest' hrest fuel fuel' _ _
              (hAg.sstore _ _) hL hT hU
          · obtain ⟨rfl, rfl⟩ := hW2
            simp only [h1, h2, h3, h4]
            exact ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := hW1
          simp only [h1, h2]
          exact ⟨rfl, rfl⟩

/-- Structural conditions under which a void call is inlined as the callee's statements. -/
def inlineVoidOk (fn : SolFunction) : Bool :=
  fn.modifiers.isEmpty && decide ((fn.params.map (·.name)).Nodup) && fn.returns.isEmpty

theorem restored_eq_end {σ : ParamSubst} {A' B' B : SolState} (hFA : FrameAgree σ A' B')
    (hL : B'.exec.locals = B.exec.locals) (hT : B'.txEnv = B.txEnv)
    (hU : B'.inUnchecked = B.inUnchecked) :
    ({ exec := { A'.exec with locals := B.exec.locals }, txEnv := B.txEnv,
       inUnchecked := B.inUnchecked } : SolState) = B' := by
  have hX : { A'.exec with locals := B.exec.locals } = B'.exec := by
    rw [hFA.exec_eq, ← hL]
  rw [hX, ← hT, ← hU]

/-- A void call to an inlinable callee runs as the callee's statements in the caller frame. -/
theorem evalStmtList_voidCall_inline (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
    (ib : Option (List SolStmt))
    {f : String} {args : List SolExpr} {fn : SolFunction} {σ : ParamSubst}
    {body' : List SolStmt} {n : Nat} {B : SolState}
    (hFind : c.findFn? f = some fn)
    (hOk : inlineVoidOk fn = true)
    (hσ : paramSubstOf fn.params args = some σ)
    (hSub : substStmts σ fn.body = some body')
    (hUnch : B.inUnchecked = false) :
    evalStmtList (n + 1) c o a ib B [.exprStmt (.internalCall f args [])] =
      evalStmtList (n + 1) c o a ib B body' := by
  simp only [inlineVoidOk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hOk
  obtain ⟨⟨hMods, hND⟩, hRets⟩ := hOk
  obtain ⟨hArgs, hLen⟩ := evalExprList_paramArgs c o a (n + 1) B hσ
  have hFA : FrameAgree σ (calleeState B fn (argWordsOf B args)) B :=
    calleeFrame_agree hσ hND hUnch
  have hAgr := substStmts_sound σ c o a ib B fn.body body' hSub n (n + 1) _ B hFA rfl rfl rfl
  simp only [evalStmtList, evalStmt, evalExpr, hArgs]
  rw [evalInternalCall_eq c o a hFind hLen (by rw [hRets]; rfl) hMods]
  revert hAgr
  rcases evalStmtList n c o a none (calleeState B fn (argWordsOf B args)) fn.body with
    A' | ⟨v, A'⟩ | ⟨b1, c1⟩ | _ <;>
    rcases evalStmtList (n + 1) c o a ib B body' with B' | ⟨v2, B'⟩ | ⟨b2, c2⟩ | _ <;>
    simp only [StmtAgree, false_implies]
  · rintro ⟨hFA', hL, hT, hU⟩
    simp only [finishCall, hRets, List.zipWith_nil_left]
    rw [restored_eq_end hFA' hL hT hU]
  · rintro ⟨rfl, rfl⟩
    simp only [finishCall]

end Compiler.Proofs.SolidityImport.SolAST.Inline
