import Compiler.Proofs.SolidityImport.SolAST.StateBridge

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (Address SolcoreFrameSnapshot SolcoreExecState)

variable {errs : List ErrorDef}

/-!
# Stage 2 Proof Library: Narrow & Checked Arithmetic (`WP-2A`)

Proves semantic refinement between `SolAST` expression evaluation (`evalExprOne`)
and Verity's `{ pre : List Stmt, expr : Expr }` lowering (`Import.lean`) across:
1. Shared expression-slice refinement judgment `ExprSliceRefines` and `PureExprRefines`,
   plus atomic rules (`lit`, `var`, `immutable`, `env`) and sequential slice combinators.
2. Exact algebraic alignment between `SolType.clean` and Verity cleanup `Expr`s
   (`uintN`, `intN`, `address`, `bool`, `bytesN`, `udvt`).
3. Checked & unchecked unsigned `uintN` arithmetic (`add`, `sub`, `mul`, `div`, `mod`).
4. Checked & unchecked signed `intN` two's-complement arithmetic (`add`, `sub`, `mul`,
   `div`, `mod`, unary `neg`).
5. Bitwise ops (`bitAnd`, `bitOr`, `bitXor`, `bitNot`), logical negation (`logNot`),
   short-circuit `logAnd`/`logOr`, conditional `cond`, shifts (`shl`, `shr`, `sar`),
   and unsigned/signed comparisons (`eq`, `neq`, `lt`, `le`, `gt`, `ge`).
6. Explicit Solidity casts (`evalCast`: scalar width/sign casts, `bytesN` ↔ `uintN`/`address`
   alignment shifts, and `enumTy` `Panic(0x21)` range checks).
7. Exponentiation (`Word.pow` / `builtinExpName`, unchecked `**`, and checked constant-base /
   constant-exponent `maxSafeExponent` / `maxSafeBase` guards).
-/

/-! ## 1. Shared Expression-Slice Refinement Judgment (`ExprSliceRefines`) -/

/-- Composable refinement judgment connecting a `SolExpr` (evaluated via `evalExprOne`)
    to a Verity `(vPre : List Stmt, vExpr : Expr)` slice (`Import.lean`'s `{ pre, expr }`). -/
def ExprSliceRefines
    (fuel : Nat)
    (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle)
    (assumed : AssumedSemantics)
    (fields : List Field)
    (localMap : LocalMap)
    (initialWorld : Verity.ContractState)
    (sState : SolState)
    (dState : DenoteState)
    (sExpr : SolExpr)
    (vPre : List Stmt)
    (vExpr : Compiler.CompilationModel.Expr) : Prop :=
  match evalExprOne fuel c oracle assumed sState sExpr with
  | .ok w sSt' =>
      ∃ dSt',
        Denote.execStmtList oracle fields dState vPre = .continue dSt' ∧
        SolStateRefinesDenote localMap errs sSt' dSt' initialWorld ∧
        Denote.evalExpr oracle fields dSt' vExpr = some w.val
  | .rev bytes cp =>
      Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
      SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
  | .outOfFuel => False

/-- Special case of `ExprSliceRefines` with an empty statement prelude (`vPre = []`). -/
def PureExprRefines
    (fuel : Nat)
    (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle)
    (assumed : AssumedSemantics)
    (fields : List Field)
    (localMap : LocalMap)
    (initialWorld : Verity.ContractState)
    (sState : SolState)
    (dState : DenoteState)
    (sExpr : SolExpr)
    (vExpr : Compiler.CompilationModel.Expr) : Prop :=
  ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sExpr [] vExpr

/-- Lift `PureExprRefines` directly to `ExprSliceRefines` with `vPre = []`. -/
theorem PureExprRefines.toSlice
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sExpr : SolExpr} {vExpr : Compiler.CompilationModel.Expr}
    (h : PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sExpr vExpr) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sExpr [] vExpr :=
  h

@[simp] theorem execStmtList_nil (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    Denote.execStmtList oracle fields st [] = .continue st := rfl

@[simp] theorem execStmtList_cons (oracle : DenoteOracle) (fields : List Field)
    (st : DenoteState) (s : Stmt) (rest : List Stmt) :
    Denote.execStmtList oracle fields st (s :: rest) =
      match Denote.execStmt oracle fields st s with
      | .continue next => Denote.execStmtList oracle fields next rest
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := rfl

theorem execStmtList_singleton (oracle : DenoteOracle) (fields : List Field)
    (st : DenoteState) (s : Stmt) :
    Denote.execStmtList oracle fields st [s] = Denote.execStmt oracle fields st s := by
  rw [execStmtList_cons]
  cases Denote.execStmt oracle fields st s <;> rfl

theorem execStmtList_append (oracle : DenoteOracle) (fields : List Field)
    (st : DenoteState) (s1 s2 : List Stmt) :
    Denote.execStmtList oracle fields st (s1 ++ s2) =
      match Denote.execStmtList oracle fields st s1 with
      | .continue next => Denote.execStmtList oracle fields next s2
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := by
  induction s1 generalizing st with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.cons_append, execStmtList_cons]
      cases Denote.execStmt oracle fields st s <;> simp_all

theorem PureExprRefines.of_ok
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState sSt' : SolState} {dState : DenoteState}
    {sExpr : SolExpr} {vExpr : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : evalExprOne fuel c oracle assumed sState sExpr = .ok w sSt')
    (hRef : SolStateRefinesDenote localMap errs sSt' dState initialWorld)
    (hVer : Denote.evalExpr oracle fields dState vExpr = some w.val) :
    PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sExpr vExpr := by
  unfold PureExprRefines ExprSliceRefines
  rw [hEval]
  exact ⟨dState, rfl, hRef, hVer⟩

theorem PureExprRefines.iff
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sExpr : SolExpr} {vExpr : Compiler.CompilationModel.Expr} :
    PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sExpr vExpr ↔
      ∃ w sSt',
        evalExprOne fuel c oracle assumed sState sExpr = .ok w sSt' ∧
        SolStateRefinesDenote localMap errs sSt' dState initialWorld ∧
        Denote.evalExpr oracle fields dState vExpr = some w.val := by
  unfold PureExprRefines ExprSliceRefines
  cases h : evalExprOne fuel c oracle assumed sState sExpr with
  | ok w sSt' =>
      constructor
      · rintro ⟨dSt', hExec, hRef, hVer⟩
        simp only [execStmtList_nil, StmtOutcome.continue.injEq] at hExec
        subst hExec
        exact ⟨w, sSt', rfl, hRef, hVer⟩
      · rintro ⟨w', sSt'', hEq, hRef, hVer⟩
        cases hEq
        exact ⟨dState, rfl, hRef, hVer⟩
  | rev bytes cp => simp
  | outOfFuel => simp

/-! ### `Denote` Binding, Panic, and Expression Framing Helpers -/

@[simp] theorem lookupValue_bindValue_same (bindings : Env) (name : String) (val : Nat) :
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

@[simp] theorem bindValue_overwrite (bindings : Env) (name : String) (v₁ v₂ : Nat) :
    Denote.bindValue (Denote.bindValue bindings name v₁) name v₂ =
      Denote.bindValue bindings name v₂ := by
  simp [Denote.bindValue, List.filter_filter]

/-- Characterizes any Verity statement (such as `Stmt.panicCode (.literal code)` or
    `Stmt.panic .arithmeticOverflow` / `Stmt.panic .divisionByZero`) that unconditionally
    reverts with `Denote.panicBytes code`. -/
def IsPanicStmt (code : Nat) (s : Stmt) : Prop :=
  ∀ oracle fields st, Denote.execStmt oracle fields st s = .revertWithData (Denote.panicBytes code)

theorem isPanicStmt_panicCode {code : Nat} (hLt : code < 2 ^ 256) :
    IsPanicStmt code (.panicCode (.literal code)) := by
  intro oracle fields st
  change (match some (Denote.wordNormalize code) with
    | some v => StmtOutcome.revertWithData (Denote.panicBytes v)
    | none => StmtOutcome.revert) = .revertWithData (Denote.panicBytes code)
  rw [wordNormalize_eq_of_lt hLt]

@[simp] theorem isPanicStmt_panicCode_0x11 :
    IsPanicStmt 0x11 (.panicCode (.literal 0x11)) :=
  isPanicStmt_panicCode (by decide)

@[simp] theorem isPanicStmt_panicCode_0x12 :
    IsPanicStmt 0x12 (.panicCode (.literal 0x12)) :=
  isPanicStmt_panicCode (by decide)

@[simp] theorem isPanicStmt_panicCode_0x21 :
    IsPanicStmt 0x21 (.panicCode (.literal 0x21)) :=
  isPanicStmt_panicCode (by decide)

@[simp] theorem isPanicStmt_arithmeticOverflow :
    IsPanicStmt 0x11 (.panic .arithmeticOverflow) := by
  intro _ _ _; rfl

@[simp] theorem isPanicStmt_divisionByZero :
    IsPanicStmt 0x12 (.panic .divisionByZero) := by
  intro _ _ _; rfl

theorem execStmt_ite_true
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {cond : Compiler.CompilationModel.Expr} {cVal : Nat}
    (tBr eBr : List Stmt)
    (hCond : Denote.evalExpr oracle fields dSt cond = some cVal)
    (hNz : cVal ≠ 0) :
    Denote.execStmt oracle fields dSt (.ite cond tBr eBr) =
      Denote.execStmtList oracle fields dSt tBr := by
  have hBne : (cVal != 0) = true := bne_iff_ne.mpr hNz
  unfold Denote.execStmt
  rw [hCond]
  simp [hBne]

theorem execStmt_ite_false
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {cond : Compiler.CompilationModel.Expr}
    (tBr eBr : List Stmt)
    (hCond : Denote.evalExpr oracle fields dSt cond = some 0) :
    Denote.execStmt oracle fields dSt (.ite cond tBr eBr) =
      Denote.execStmtList oracle fields dSt eBr := by
  unfold Denote.execStmt
  rw [hCond]
  rfl

theorem execStmt_assignVar_disjoint
    {localMap : LocalMap} {errors : List ErrorDef}
    {sSt : SolState} {dSt : DenoteState} {initialWorld : Verity.ContractState}
    {oracle : DenoteOracle} {fields : List Field}
    {dest : String} {rhs : Compiler.CompilationModel.Expr} {w : Word}
    (hRef : SolStateRefinesDenote localMap errors sSt dSt initialWorld)
    (hDisj : localMap.disjointTarget dest)
    (hVal : Denote.evalExpr oracle fields dSt rhs = some w.val) :
    ∃ dSt',
      Denote.execStmtList oracle fields dSt [.assignVar dest rhs] = .continue dSt' ∧
      SolStateRefinesDenote localMap errors sSt dSt' initialWorld ∧
      Denote.evalExpr oracle fields dSt' (.localVar dest) = some w.val := by
  refine ⟨{ dSt with bindings := Denote.bindValue dSt.bindings dest w.val }, ?_, ?_, ?_⟩
  · unfold Denote.execStmtList Denote.execStmt
    rw [hVal]
    rfl
  · exact bindTemp_preserves_refines hRef w.val hDisj
  · simp [Denote.evalExpr]

theorem execStmt_letVar_disjoint
    {localMap : LocalMap} {errors : List ErrorDef}
    {sSt : SolState} {dSt : DenoteState} {initialWorld : Verity.ContractState}
    {oracle : DenoteOracle} {fields : List Field}
    {dest : String} {rhs : Compiler.CompilationModel.Expr} {w : Word}
    (hRef : SolStateRefinesDenote localMap errors sSt dSt initialWorld)
    (hDisj : localMap.disjointTarget dest)
    (hVal : Denote.evalExpr oracle fields dSt rhs = some w.val) :
    Denote.execStmt oracle fields dSt (.letVar dest rhs) =
      .continue { dSt with bindings := Denote.bindValue dSt.bindings dest w.val } ∧
    SolStateRefinesDenote localMap errors sSt
      { dSt with bindings := Denote.bindValue dSt.bindings dest w.val } initialWorld := by
  refine ⟨?_, bindTemp_preserves_refines hRef w.val hDisj⟩
  unfold Denote.execStmt
  rw [hVal]

/-- Syntactic check that a Verity `Expr` does not read `target` from `DenoteState.bindings`. -/
def exprFreeOfLocal (target : String) : Compiler.CompilationModel.Expr → Bool
  | .literal _ | .immutable _ | .storage _ | .storageAddr _ | .storageArrayLength _
  | .caller | .contractAddress | .txOrigin | .chainid | .msgValue | .selfBalance
  | .blockTimestamp | .blockNumber | .blobbasefee | .baseFee | .gasPrice
  | .calldatasize | .returndataSize => true
  | .localVar name | .param name => name != target
  | .storageArrayElement _ idx | .mapping _ idx | .mappingWord _ idx _
  | .mappingUint _ idx | .structMember _ idx _ | .mappingPackedWord _ idx _ _
  | .mload idx | .tload idx | .calldataload idx | .extcodesize idx
  | .returndataOptionalBoolAt idx | .bitNot idx | .logicalNot idx =>
      exprFreeOfLocal target idx
  | .mapping2 _ a b | .mapping2Word _ a b _ | .structMember2 _ a b _
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .eq a b | .ge a b | .gt a b | .lt a b | .le a b
  | .logicalAnd a b | .logicalOr a b | .min a b | .max a b
  | .wMulDown a b | .wDivUp a b | .ceilDiv a b
  | .shl a b | .shr a b | .slt a b | .sgt a b | .sdiv a b | .smod a b | .sar a b
  | .byte a b | .signextend a b | .keccak256 a b =>
      exprFreeOfLocal target a && exprFreeOfLocal target b
  | .mulDivDown a b c | .mulDivUp a b c | .ite a b c =>
      exprFreeOfLocal target a && exprFreeOfLocal target b && exprFreeOfLocal target c
  | .mappingChain _ [k] => exprFreeOfLocal target k
  | .mappingChain _ [k1, k2] => exprFreeOfLocal target k1 && exprFreeOfLocal target k2
  | .externalCall name [a, b] =>
      (name == builtinExpName) && exprFreeOfLocal target a && exprFreeOfLocal target b
  | _ => false

theorem evalExpr_bindValue_of_free
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (target : String) (val : Nat) :
    ∀ (e : Compiler.CompilationModel.Expr),
      exprFreeOfLocal target e = true →
      Denote.evalExpr oracle fields { st with bindings := Denote.bindValue st.bindings target val } e =
        Denote.evalExpr oracle fields st e := by
  intro e hFree
  cases e with
  | literal _ | immutable _ | storage _ | storageAddr _ | storageArrayLength _
  | caller | contractAddress | txOrigin | chainid | msgValue | selfBalance
  | blockTimestamp | blockNumber | blobbasefee | baseFee | gasPrice
  | calldatasize | returndataSize => rfl
  | localVar name =>
      simp only [exprFreeOfLocal, bne_iff_ne] at hFree
      change some (Denote.lookupValue (Denote.bindValue st.bindings target val) name) =
        some (Denote.lookupValue st.bindings name)
      rw [lookupValue_bindValue_other _ _ hFree]
  | param name =>
      simp only [exprFreeOfLocal, bne_iff_ne] at hFree
      change some (Denote.lookupValue (Denote.bindValue st.bindings target val) name) =
        some (Denote.lookupValue st.bindings name)
      rw [lookupValue_bindValue_other _ _ hFree]
  | storageArrayElement f idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | mapping f idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | mappingWord f idx off =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | mappingUint f idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | structMember f idx m =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | mappingPackedWord f idx off p =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | mload idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | tload idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | calldataload idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | extcodesize idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | returndataOptionalBoolAt idx =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val idx hFree
      simp [Denote.evalExpr, ih]
  | bitNot a =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val a hFree
      simp [Denote.evalExpr, ih]
  | logicalNot a =>
      simp only [exprFreeOfLocal] at hFree
      have ih := evalExpr_bindValue_of_free oracle fields st target val a hFree
      simp [Denote.evalExpr, ih]
  | mapping2 f a b =>
      simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
      have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1
      have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.2
      simp [Denote.evalExpr, iha, ihb]
  | mapping2Word f a b off =>
      simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
      have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1
      have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.2
      simp [Denote.evalExpr, iha, ihb]
  | structMember2 f a b m =>
      simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
      have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1
      have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.2
      simp [Denote.evalExpr, iha, ihb]
  | add a b | sub a b | mul a b | div a b | mod a b
  | bitAnd a b | bitOr a b | bitXor a b
  | eq a b | ge a b | gt a b | lt a b | le a b
  | logicalAnd a b | logicalOr a b | min a b | max a b
  | wMulDown a b | wDivUp a b | ceilDiv a b
  | shl a b | shr a b | slt a b | sgt a b | sdiv a b | smod a b | sar a b
  | byte a b | signextend a b | keccak256 a b =>
      simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
      have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1
      have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.2
      simp [Denote.evalExpr, iha, ihb]
  | mulDivDown a b c | mulDivUp a b c | ite a b c =>
      simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
      have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1.1
      have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.1.2
      have ihc := evalExpr_bindValue_of_free oracle fields st target val c hFree.2
      simp [Denote.evalExpr, iha, ihb, ihc]
  | mappingChain f keys =>
      match keys with
      | [k] =>
          simp only [exprFreeOfLocal] at hFree
          have ih := evalExpr_bindValue_of_free oracle fields st target val k hFree
          simp [Denote.evalExpr, ih]
      | [k1, k2] =>
          simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
          have ih1 := evalExpr_bindValue_of_free oracle fields st target val k1 hFree.1
          have ih2 := evalExpr_bindValue_of_free oracle fields st target val k2 hFree.2
          simp [Denote.evalExpr, ih1, ih2]
      | [] | _ :: _ :: _ :: _ =>
          simp [exprFreeOfLocal] at hFree
  | externalCall name args =>
      match args with
      | [a, b] =>
          simp only [exprFreeOfLocal, Bool.and_eq_true] at hFree
          have iha := evalExpr_bindValue_of_free oracle fields st target val a hFree.1.2
          have ihb := evalExpr_bindValue_of_free oracle fields st target val b hFree.2
          simp [Denote.evalExpr, hFree.1.1, iha, ihb]
      | [] | [_] | _ :: _ :: _ :: _ =>
          simp [exprFreeOfLocal] at hFree
  | _ => simp [exprFreeOfLocal] at hFree

/-! ### `Denote.evalExpr` Word-Level Bridge Lemmas -/

@[simp] theorem uint256_ofNat_word_val (w : Word) :
    Verity.Core.Uint256.ofNat w.val = w.toUint256 :=
  Verity.Core.Uint256.ext (Nat.mod_eq_of_lt w.isLt)

@[simp] theorem uint256_ofNat_wordNormalize (n : Nat) :
    Verity.Core.Uint256.ofNat (Denote.wordNormalize n) =
      (Word.ofNatModulo n).toUint256 := by
  apply Verity.Core.Uint256.ext
  simp [Denote.wordNormalize, Verity.Core.Uint256.val_ofNat,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, wordModulus]

@[simp] theorem wordOfBool_val (b : Bool) :
    (wordOfBool b).val = Denote.boolWord b := by
  cases b
  · rfl
  · change 1 % wordModulus = 1
    decide

theorem evalExpr_add_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.add vA vB) = some (a.add b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_sub_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.sub vA vB) = some (a.sub b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_mul_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.mul vA vB) = some (a.mul b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_div_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.div vA vB) = some (a.udiv b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_mod_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.mod vA vB) = some (a.umod b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_bitAnd_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.bitAnd vA vB) = some (a.bitAnd b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_bitOr_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.bitOr vA vB) = some (a.bitOr b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_bitXor_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.bitXor vA vB) = some (a.bitXor b).val := by
  simp [Denote.evalExpr, hA, hB]

theorem evalExpr_bitNot_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA : Compiler.CompilationModel.Expr} {a : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val) :
    Denote.evalExpr oracle fields dSt (.bitNot vA) = some a.bitNot.val := by
  simp [Denote.evalExpr, hA]

theorem evalExpr_shl_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vShift vVal : Compiler.CompilationModel.Expr} {shift val : Word}
    (hShift : Denote.evalExpr oracle fields dSt vShift = some shift.val)
    (hVal : Denote.evalExpr oracle fields dSt vVal = some val.val) :
    Denote.evalExpr oracle fields dSt (.shl vShift vVal) = some (val.shiftLeft shift).val := by
  simp [Denote.evalExpr, hShift, hVal]

theorem evalExpr_shr_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vShift vVal : Compiler.CompilationModel.Expr} {shift val : Word}
    (hShift : Denote.evalExpr oracle fields dSt vShift = some shift.val)
    (hVal : Denote.evalExpr oracle fields dSt vVal = some val.val) :
    Denote.evalExpr oracle fields dSt (.shr vShift vVal) = some (val.shiftRight shift).val := by
  simp [Denote.evalExpr, hShift, hVal]

theorem evalExpr_sar_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vShift vVal : Compiler.CompilationModel.Expr} {shift val : Word}
    (hShift : Denote.evalExpr oracle fields dSt vShift = some shift.val)
    (hVal : Denote.evalExpr oracle fields dSt vVal = some val.val) :
    Denote.evalExpr oracle fields dSt (.sar vShift vVal) =
      some (val.shiftArithmeticRight shift).val := by
  simp [Denote.evalExpr, hShift, hVal, Word.toInt256]

theorem evalExpr_sdiv_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.sdiv vA vB) = some (a.sdiv b).val := by
  simp [Denote.evalExpr, hA, hB, Word.toInt256]

theorem evalExpr_smod_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.smod vA vB) = some (a.smod b).val := by
  simp [Denote.evalExpr, hA, hB, Word.toInt256]

theorem evalExpr_slt_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.slt vA vB) =
      some (Denote.boolWord (decide ((a.toInt256 : Int) < (b.toInt256 : Int)))) := by
  unfold Denote.evalExpr
  rw [hA, hB]
  simp only [Bind.bind, Option.bind, Pure.pure, uint256_ofNat_word_val]
  rfl

theorem evalExpr_sgt_word
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vA vB : Compiler.CompilationModel.Expr} {a b : Word}
    (hA : Denote.evalExpr oracle fields dSt vA = some a.val)
    (hB : Denote.evalExpr oracle fields dSt vB = some b.val) :
    Denote.evalExpr oracle fields dSt (.sgt vA vB) =
      some (Denote.boolWord (decide ((b.toInt256 : Int) < (a.toInt256 : Int)))) := by
  unfold Denote.evalExpr
  rw [hA, hB]
  simp only [Bind.bind, Option.bind, Pure.pure, uint256_ofNat_word_val]
  rfl

theorem evalExpr_literal_of_lt (oracle : DenoteOracle) (fields : List Field)
    (dSt : DenoteState) {n : Nat} (hLt : n < 2 ^ 256) :
    Denote.evalExpr oracle fields dSt (.literal n) = some n :=
  congrArg some (wordNormalize_eq_of_lt hLt)

theorem evalExpr_eq_nat
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {eA eB : Compiler.CompilationModel.Expr} {a b : Nat}
    (hA : Denote.evalExpr oracle fields dSt eA = some a)
    (hB : Denote.evalExpr oracle fields dSt eB = some b) :
    Denote.evalExpr oracle fields dSt (.eq eA eB) =
      some (Denote.boolWord (decide (a = b))) := by
  unfold Denote.evalExpr
  rw [hA, hB]
  rfl

theorem evalExpr_lt_nat
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {eA eB : Compiler.CompilationModel.Expr} {a b : Nat}
    (hA : Denote.evalExpr oracle fields dSt eA = some a)
    (hB : Denote.evalExpr oracle fields dSt eB = some b) :
    Denote.evalExpr oracle fields dSt (.lt eA eB) =
      some (Denote.boolWord (decide (a < b))) := by
  unfold Denote.evalExpr
  rw [hA, hB]
  rfl

/-- Pure `Word.pow` ↔ `Expr.externalCall builtinExpName [vBase, vExp]` alignment lemma. -/
theorem evalExpr_builtinExp
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {vBase vExp : Compiler.CompilationModel.Expr} {wBase wExp : Word}
    (hBase : Denote.evalExpr oracle fields dSt vBase = some wBase.val)
    (hExp : Denote.evalExpr oracle fields dSt vExp = some wExp.val) :
    Denote.evalExpr oracle fields dSt (.externalCall builtinExpName [vBase, vExp]) =
      some (wBase.pow wExp).val := by
  simp [Denote.evalExpr, hBase, hExp]

/-! ### `SolExpr` Stepping `@[simp]` Lemmas -/

@[simp] theorem evalExprOne_lit
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (val : Word) (ty : SolType) :
    evalExprOne fuel c oracle assumed st (.lit val ty) = .ok (ty.clean val) st := by
  simp [evalExprOne]

@[simp] theorem evalExprOne_var
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (name : String) (ty : SolType) :
    evalExprOne fuel c oracle assumed st (.var name ty) =
      .ok (ty.clean (st.exec.getLocal name)) st := by
  simp [evalExprOne]

@[simp] theorem evalExprOne_immutable
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (name : String) (ty : SolType) :
    evalExprOne fuel c oracle assumed st (.immutable name ty) =
      .ok (ty.clean (st.txEnv.immutables name)) st := by
  simp [evalExprOne]

@[simp] theorem evalExprOne_env
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (v : SolEnvVar) :
    evalExprOne fuel c oracle assumed st (.env v) = .ok (evalEnvVar st.txEnv v) st := by
  simp [evalExprOne]

@[simp] theorem evalExprOne_unOp
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (op : SolUnOp) (ty : SolType) (checked : Bool) (arg : SolExpr) :
    evalExprOne fuel c oracle assumed st (.unOp op ty checked arg) =
      match evalExprOne fuel c oracle assumed st arg with
      | .ok argWord st1 =>
          match evalPureUnOp op ty (checked && !st1.inUnchecked) argWord with
          | .ok res => .ok res st1
          | .error bytes => .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  cases (SolAST.evalExpr fuel c oracle assumed st arg).toOne with
  | ok argWord st1 =>
      dsimp only
      cases evalPureUnOp op ty (checked && !st1.inUnchecked) argWord <;> rfl
  | rev bytes cp => rfl
  | outOfFuel => rfl

@[simp] theorem evalExprOne_cast
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (fromTy toTy : SolType) (arg : SolExpr) :
    evalExprOne fuel c oracle assumed st (.cast fromTy toTy arg) =
      match evalExprOne fuel c oracle assumed st arg with
      | .ok argWord st1 =>
          match evalCast fromTy toTy argWord with
          | .ok res => .ok res st1
          | .error bytes => .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  cases (SolAST.evalExpr fuel c oracle assumed st arg).toOne with
  | ok argWord st1 =>
      dsimp only
      cases evalCast fromTy toTy argWord <;> rfl
  | rev bytes cp => rfl
  | outOfFuel => rfl

@[simp] theorem evalExprOne_binOp_logAnd
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr) :
    evalExprOne fuel c oracle assumed st (.binOp .logAnd ty checked lhs rhs) =
      match evalExprOne fuel c oracle assumed st lhs with
      | .ok wL st1 =>
          if wL.val = 0 then
            .ok Word.zero st1
          else
            match evalExprOne fuel c oracle assumed st1 rhs with
            | .ok wR st2 => .ok (wordOfBool (wR.val != 0)) st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  cases (SolAST.evalExpr fuel c oracle assumed st lhs).toOne with
  | ok wL st1 =>
      dsimp only
      by_cases hz : wL.val = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        cases (SolAST.evalExpr fuel c oracle assumed st1 rhs).toOne <;> rfl
  | rev bytes cp => rfl
  | outOfFuel => rfl

@[simp] theorem evalExprOne_binOp_logOr
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr) :
    evalExprOne fuel c oracle assumed st (.binOp .logOr ty checked lhs rhs) =
      match evalExprOne fuel c oracle assumed st lhs with
      | .ok wL st1 =>
          if wL.val ≠ 0 then
            .ok (Word.ofNatModulo 1) st1
          else
            match evalExprOne fuel c oracle assumed st1 rhs with
            | .ok wR st2 => .ok (wordOfBool (wR.val != 0)) st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  cases (SolAST.evalExpr fuel c oracle assumed st lhs).toOne with
  | ok wL st1 =>
      dsimp only
      by_cases hnz : wL.val ≠ 0
      · simp [hnz]
      · simp only [hnz, ↓reduceIte]
        cases (SolAST.evalExpr fuel c oracle assumed st1 rhs).toOne <;> rfl
  | rev bytes cp => rfl
  | outOfFuel => rfl

theorem evalExprOne_binOp_eager
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) {op : SolBinOp} (ty : SolType) (checked : Bool) (lhs rhs : SolExpr)
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr) :
    evalExprOne fuel c oracle assumed st (.binOp op ty checked lhs rhs) =
      match evalExprOne fuel c oracle assumed st lhs with
      | .ok wL st1 =>
          match evalExprOne fuel c oracle assumed st1 rhs with
          | .ok wR st2 =>
              match evalPureBinOp op ty (checked && !st2.inUnchecked) wL wR with
              | .ok res => .ok res st2
              | .error bytes => .rev bytes st2.exec.checkpoint
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  · cases (SolAST.evalExpr fuel c oracle assumed st lhs).toOne with
    | ok wL st1 =>
        dsimp only
        cases (SolAST.evalExpr fuel c oracle assumed st1 rhs).toOne with
        | ok wR st2 =>
            dsimp only
            cases evalPureBinOp op ty (checked && !st2.inUnchecked) wL wR <;> rfl
        | rev _ _ => rfl
        | outOfFuel => rfl
    | rev _ _ => rfl
    | outOfFuel => rfl
  · exact hNotAnd
  · exact hNotOr

@[simp] theorem evalExprOne_cond
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (condE thenE elseE : SolExpr) :
    evalExprOne fuel c oracle assumed st (.cond condE thenE elseE) =
      match evalExprOne fuel c oracle assumed st condE with
      | .ok wC st1 =>
          if wC.val ≠ 0 then
            evalExprOne fuel c oracle assumed st1 thenE
          else
            evalExprOne fuel c oracle assumed st1 elseE
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  unfold evalExprOne
  rw [SolAST.evalExpr]
  cases (SolAST.evalExpr fuel c oracle assumed st condE).toOne with
  | ok wC st1 =>
      dsimp only
      by_cases hnz : wC.val ≠ 0 <;> simp [hnz]
  | rev bytes cp => rfl
  | outOfFuel => rfl

theorem snapshotMatchesWorld_of_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sBase sPost : SolState} {dPost : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sPost dPost initialWorld)
    (hAddr : sPost.exec.contractAddress = sBase.exec.contractAddress) :
    SnapshotMatchesWorld sBase.exec.contractAddress sPost.exec.checkpoint initialWorld := by
  rw [← hAddr]
  exact hRef.checkpointMatches

/-! ## 2. Narrow-Type Cleanup (`SolType.clean`) ↔ Verity `Expr` Alignment -/

/-- `uintN` (`bits < 256`) cleanup alignment: `Expr.bitAnd e (.literal (2 ^ bits - 1))`
    evaluates to `((SolType.uintN bits).clean w).val`. -/
theorem clean_uintN_narrow_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word} {bits : Nat}
    (hBitsLt : bits < 256)
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.bitAnd e (.literal (2 ^ bits - 1))) =
      some ((SolType.uintN bits).clean w).val := by
  have hNotGe : ¬ (256 ≤ bits) := Nat.not_le_of_lt hBitsLt
  simp [SolType.clean, hNotGe, Denote.evalExpr, hEval]

/-- `uintN 256` cleanup alignment: identity (`e`). -/
theorem clean_uint256_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState e =
      some ((SolType.uintN 256).clean w).val := by
  simpa using hEval

/-- `intN` (`0 < bits < 256`) cleanup alignment: `Expr.signextend (.literal (bits / 8 - 1)) e`
    evaluates to `((SolType.intN bits).clean w).val`. -/
theorem clean_intN_narrow_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word} {bits : Nat}
    (hPos : 0 < bits) (hBitsLt : bits < 256)
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.signextend (.literal (bits / 8 - 1)) e) =
      some ((SolType.intN bits).clean w).val := by
  have hRange : 0 < bits ∧ bits < 256 := ⟨hPos, hBitsLt⟩
  rw [show (SolType.intN bits).clean w = Word.signExtend (Word.ofNatModulo (bits / 8 - 1)) w by
    simp [SolType.clean, hRange]]
  simp [Denote.evalExpr, hEval]

/-- `intN 256` cleanup alignment: identity (`e`). -/
theorem clean_int256_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState e =
      some ((SolType.intN 256).clean w).val := by
  simpa using hEval

/-- `address` cleanup alignment: `Expr.bitAnd e (.literal (2 ^ 160 - 1))`. -/
theorem clean_address_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.bitAnd e (.literal (2 ^ 160 - 1))) =
      some (SolType.address.clean w).val := by
  simp [SolType.clean, Denote.evalExpr, hEval]

/-- `bool` cleanup alignment via `Expr.ite e (.literal 1) (.literal 0)`. -/
theorem clean_bool_ite_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.ite e (.literal 1) (.literal 0)) =
      some (SolType.bool.clean w).val := by
  have hNorm1 : Denote.wordNormalize 1 = 1 := rfl
  have hNorm0 : Denote.wordNormalize 0 = 0 := rfl
  have hMod1 : 1 % wordModulus = 1 := by decide
  unfold SolType.clean
  by_cases hz : w.val = 0
  · simp [Denote.evalExpr, hEval, hz, hNorm0]
  · simp [Denote.evalExpr, hEval, hz, hNorm1, hMod1]

/-- `bool` cleanup alignment via `Expr.logicalNot (Expr.logicalNot e)` (matching `Import.lean`). -/
theorem clean_bool_not_not_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.logicalNot (.logicalNot e)) =
      some (SolType.bool.clean w).val := by
  have hMod1 : 1 % wordModulus = 1 := by decide
  unfold SolType.clean
  by_cases hz : w.val = 0
  · simp [Denote.evalExpr, Denote.boolWord, hEval, hz]
  · simp [Denote.evalExpr, Denote.boolWord, hEval, hz, hMod1]

/-- `bool` cleanup alignment via `Expr.eq (Expr.eq e (.literal 0)) (.literal 0)`. -/
theorem clean_bool_eq_eq_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (.eq (.eq e (.literal 0)) (.literal 0)) =
      some (SolType.bool.clean w).val := by
  have hNorm0 : Denote.wordNormalize 0 = 0 := rfl
  have hMod1 : 1 % wordModulus = 1 := by decide
  unfold SolType.clean
  by_cases hz : w.val = 0
  · simp [Denote.evalExpr, Denote.boolWord, hEval, hz, hNorm0]
  · simp [Denote.evalExpr, Denote.boolWord, hEval, hz, hNorm0, hMod1]

/-- `bytesN` (`0 < n ≤ 32`) cleanup alignment:
    `Expr.bitAnd e (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))`. -/
theorem clean_bytesN_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word} {n : Nat}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState
      (.bitAnd e (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))) =
      some ((SolType.bytesN n).clean w).val := by
  simp [SolType.clean, Denote.evalExpr, hEval]

/-- `bytes32` cleanup alignment: identity (`e`). -/
theorem clean_bytes32_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState e =
      some ((SolType.bytesN 32).clean w).val := by
  simpa using hEval

/-- Unified Verity cleanup expression constructor mirroring `Import.lean`'s `cleanScalarWord`. -/
def cleanVerityExpr (ty : SolType) (e : Compiler.CompilationModel.Expr) :
    Compiler.CompilationModel.Expr :=
  match ty.base with
  | .uintN bits =>
      if 256 ≤ bits then e else .bitAnd e (.literal (2 ^ bits - 1))
  | .intN bits =>
      if 0 < bits ∧ bits < 256 then .signextend (.literal (bits / 8 - 1)) e else e
  | .address =>
      .bitAnd e (.literal (2 ^ 160 - 1))
  | .bool =>
      .logicalNot (.logicalNot e)
  | .bytesN n =>
      if n == 32 then e else .bitAnd e (.literal ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))
  | .enumTy _ | .udvt _ _ | .storagePtr _ | .opaqueDynamic _ => e

@[simp] theorem clean_base_eq (ty : SolType) (w : Word) :
    ty.base.clean w = ty.clean w := by
  induction ty with
  | udvt _ _ ih => exact ih
  | _ => rfl

private theorem base_not_udvt (ty : SolType) (name : String) (u : SolType) :
    ty.base ≠ .udvt name u := by
  induction ty with
  | udvt _ _ ih => exact ih
  | _ => intro h; cases h

/-- Universal cleanup alignment: `cleanVerityExpr ty e` evaluates to `(ty.clean w).val`
    for EVERY `ty : SolType` and EVERY `w : Word` without side conditions. -/
theorem cleanVerityExpr_evalExpr
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word} (ty : SolType)
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (cleanVerityExpr ty e) =
      some (ty.clean w).val := by
  rw [← clean_base_eq ty w]
  unfold cleanVerityExpr
  generalize hBase : ty.base = b
  cases b with
  | uintN bits =>
      dsimp only
      by_cases hGe : 256 ≤ bits
      · simp [SolType.clean, hGe, hEval]
      · rw [if_neg hGe]
        exact clean_uintN_narrow_evalExpr (Nat.lt_of_not_ge hGe) hEval
  | intN bits =>
      dsimp only
      by_cases hR : 0 < bits ∧ bits < 256
      · rw [if_pos hR]
        exact clean_intN_narrow_evalExpr hR.1 hR.2 hEval
      · simp [SolType.clean, hR, hEval]
  | address =>
      exact clean_address_evalExpr hEval
  | bool =>
      exact clean_bool_not_not_evalExpr hEval
  | bytesN n =>
      dsimp only
      by_cases h32 : n = 32
      · subst h32; simpa using hEval
      · have hBeq : (n == 32) = false := beq_eq_false_iff_ne.mpr h32
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        exact clean_bytesN_evalExpr hEval
  | udvt name u =>
      exact False.elim (base_not_udvt ty name u hBase)
  | enumTy _ | storagePtr _ | opaqueDynamic _ =>
      simpa [SolType.clean] using hEval

@[simp] theorem exprFreeOfLocal_cleanVerityExpr (target : String) (ty : SolType)
    (e : Compiler.CompilationModel.Expr) :
    exprFreeOfLocal target (cleanVerityExpr ty e) = exprFreeOfLocal target e := by
  unfold cleanVerityExpr
  cases ty.base with
  | uintN bits =>
      by_cases hGe : 256 ≤ bits <;> simp [hGe, exprFreeOfLocal]
  | intN bits =>
      by_cases hR : 0 < bits ∧ bits < 256 <;> simp [hR, exprFreeOfLocal]
  | address => simp [exprFreeOfLocal]
  | bool => simp [exprFreeOfLocal]
  | bytesN n =>
      by_cases h32 : n == 32 <;> simp [h32, exprFreeOfLocal]
  | _ => rfl

/-! ### Base Atomic Refinement Rules (`lit`, `var`, `immutable`, `env`) -/

/-- Atomic rule for `.lit val ty` ↔ `([], .literal (ty.clean val).val)`. -/
theorem pureExprRefines_lit
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    (val : Word) (ty : SolType) :
    PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.lit val ty) (.literal (ty.clean val).val) :=
  PureExprRefines.of_ok (evalExprOne_lit _ _ _ _ _ _ _) hRef
    (congrArg some (wordNormalize_eq_of_lt (ty.clean val).isLt))

theorem exprSliceRefines_lit
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    (val : Word) (ty : SolType) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.lit val ty) [] (.literal (ty.clean val).val) :=
  (pureExprRefines_lit hRef val ty).toSlice

/-- Atomic rule for `.var name ty` ↔ `([], .localVar verName)` when the local is already clean. -/
theorem exprSliceRefines_var
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    {name verName : String} (ty : SolType)
    (hMap : localMap name = some verName)
    (hClean : ty.clean (sState.exec.getLocal name) = sState.exec.getLocal name) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.var name ty) [] (.localVar verName) := by
  refine (PureExprRefines.of_ok (evalExprOne_var _ _ _ _ _ _ _) hRef ?_).toSlice
  rw [hClean]
  exact congrArg some (hRef.locals_eq name verName hMap).symm

/-- `inRange` corollary for `.var name ty` ↔ `([], .localVar verName)`. -/
theorem exprSliceRefines_var_of_inRange
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    {name verName : String} (ty : SolType)
    (hMap : localMap name = some verName)
    (hRange : ty.inRange (sState.exec.getLocal name) = true) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.var name ty) [] (.localVar verName) :=
  exprSliceRefines_var hRef ty hMap (SolType.clean_eq_self_of_inRange hRange)

/-- Cleaned variant for `.var name ty` ↔ `([], cleanVerityExpr ty (.localVar verName))`
    requiring NO range or cleanliness hypothesis on `sState.exec.getLocal name`. -/
theorem exprSliceRefines_var_cleaned
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    {name verName : String} (ty : SolType)
    (hMap : localMap name = some verName) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.var name ty) [] (cleanVerityExpr ty (.localVar verName)) := by
  refine (PureExprRefines.of_ok (evalExprOne_var _ _ _ _ _ _ _) hRef ?_).toSlice
  exact cleanVerityExpr_evalExpr ty (congrArg some (hRef.locals_eq name verName hMap).symm)

/-- Atomic rule for `.immutable name ty` ↔ `([], .immutable name)` when clean. -/
theorem exprSliceRefines_immutable
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    (name : String) (ty : SolType)
    (hClean : ty.clean (sState.txEnv.immutables name) = sState.txEnv.immutables name) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.immutable name ty) [] (.immutable name) := by
  refine (PureExprRefines.of_ok (evalExprOne_immutable _ _ _ _ _ _ _) hRef ?_).toSlice
  rw [hClean]
  exact evalImmutable_refines_denote hRef oracle fields name

/-- Cleaned variant for `.immutable name ty` ↔ `([], cleanVerityExpr ty (.immutable name))`. -/
theorem exprSliceRefines_immutable_cleaned
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    (name : String) (ty : SolType) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.immutable name ty) [] (cleanVerityExpr ty (.immutable name)) := by
  refine (PureExprRefines.of_ok (evalExprOne_immutable _ _ _ _ _ _ _) hRef ?_).toSlice
  exact cleanVerityExpr_evalExpr ty (evalImmutable_refines_denote hRef oracle fields name)

/-- Atomic rule for `.env v` ↔ `([], solEnvVarToVerityExpr v)`. -/
theorem exprSliceRefines_env
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMap errs sState dState initialWorld)
    (v : SolEnvVar) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.env v) [] (solEnvVarToVerityExpr v) :=
  (PureExprRefines.of_ok (evalExprOne_env _ _ _ _ _ _) hRef
    (evalEnvVar_refines_denote hRef oracle fields v)).toSlice

/-! ### Compositional Slice Combinators for Unary, Cast, & Binary Lowerings -/

/-- Lift a single-operand `ExprSliceRefines` across `(tailPre, outExpr)` for `SolExpr.unOp`. -/
theorem exprSliceRefines_unOp_step
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {op : SolUnOp} {ty : SolType} {checked : Bool}
    {sArg : SolExpr} {preArg tailPre : List Stmt} {vArg outExpr : Compiler.CompilationModel.Expr}
    (hArg : ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hAddr : ∀ wA sSt1,
      evalExprOne fuel c oracle assumed sState sArg = .ok wA sSt1 →
        sSt1.exec.contractAddress = sState.exec.contractAddress)
    (hTail : ∀ wA sSt1 dSt1,
      evalExprOne fuel c oracle assumed sState sArg = .ok wA sSt1 →
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vArg = some wA.val →
      match evalPureUnOp op ty (checked && !sSt1.inUnchecked) wA with
      | .ok res =>
          ∃ dSt2,
            Denote.execStmtList oracle fields dSt1 tailPre = .continue dSt2 ∧
            SolStateRefinesDenote localMap errs sSt1 dSt2 initialWorld ∧
            Denote.evalExpr oracle fields dSt2 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt1 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp op ty checked sArg) (preArg ++ tailPre) outExpr := by
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_unOp]
  cases hA : evalExprOne fuel c oracle assumed sState sArg with
  | ok wA sSt1 =>
      rw [hA] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVal1⟩
      have hStep := hTail wA sSt1 dSt1 hA hRef1 hVal1
      cases hOp : evalPureUnOp op ty (checked && !sSt1.inUnchecked) wA with
      | ok res =>
          rw [hOp] at hStep
          dsimp only at hStep ⊢
          rcases hStep with ⟨dSt2, hExec2, hRef2, hVal2⟩
          refine ⟨dSt2, ?_, hRef2, hVal2⟩
          rw [execStmtList_append, hExec1]
          exact hExec2
      | error bytes =>
          rw [hOp] at hStep
          dsimp only at hStep ⊢
          refine ⟨?_, snapshotMatchesWorld_of_refines hRef1 (hAddr wA sSt1 hA)⟩
          rw [execStmtList_append, hExec1]
          exact hStep
  | rev bytes cp =>
      rw [hA] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨hExec1, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [execStmtList_append, hExec1]
  | outOfFuel =>
      rw [hA] at hArg
      exact hArg

/-- Lift a single-operand `ExprSliceRefines` across `(tailPre, outExpr)` for `SolExpr.cast`. -/
theorem exprSliceRefines_cast_step
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {fromTy toTy : SolType}
    {sArg : SolExpr} {preArg tailPre : List Stmt} {vArg outExpr : Compiler.CompilationModel.Expr}
    (hArg : ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hAddr : ∀ wA sSt1,
      evalExprOne fuel c oracle assumed sState sArg = .ok wA sSt1 →
        sSt1.exec.contractAddress = sState.exec.contractAddress)
    (hTail : ∀ wA sSt1 dSt1,
      evalExprOne fuel c oracle assumed sState sArg = .ok wA sSt1 →
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vArg = some wA.val →
      match evalCast fromTy toTy wA with
      | .ok res =>
          ∃ dSt2,
            Denote.execStmtList oracle fields dSt1 tailPre = .continue dSt2 ∧
            SolStateRefinesDenote localMap errs sSt1 dSt2 initialWorld ∧
            Denote.evalExpr oracle fields dSt2 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt1 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast fromTy toTy sArg) (preArg ++ tailPre) outExpr := by
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_cast]
  cases hA : evalExprOne fuel c oracle assumed sState sArg with
  | ok wA sSt1 =>
      rw [hA] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVal1⟩
      have hStep := hTail wA sSt1 dSt1 hA hRef1 hVal1
      cases hC : evalCast fromTy toTy wA with
      | ok res =>
          rw [hC] at hStep
          dsimp only at hStep ⊢
          rcases hStep with ⟨dSt2, hExec2, hRef2, hVal2⟩
          refine ⟨dSt2, ?_, hRef2, hVal2⟩
          rw [execStmtList_append, hExec1]
          exact hExec2
      | error bytes =>
          rw [hC] at hStep
          dsimp only at hStep ⊢
          refine ⟨?_, snapshotMatchesWorld_of_refines hRef1 (hAddr wA sSt1 hA)⟩
          rw [execStmtList_append, hExec1]
          exact hStep
  | rev bytes cp =>
      rw [hA] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨hExec1, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [execStmtList_append, hExec1]
  | outOfFuel =>
      rw [hA] at hArg
      exact hArg

/-- Lift paired left/right operand slices `(preA, vA)` and `(preB, vB)` across `(tailPre, outExpr)`
    for any eager binary operator (`op ≠ .logAnd` and `op ≠ .logOr`). -/
theorem exprSliceRefines_binOp_step
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {op : SolBinOp} {ty : SolType} {checked : Bool}
    {sA sB : SolExpr} {preA preB tailPre : List Stmt}
    {vA vB outExpr : Compiler.CompilationModel.Expr}
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hA : ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA preA vA)
    (hB : ∀ wA sSt1 dSt1,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
      Denote.execStmtList oracle fields dState preA = .continue dSt1 →
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vA = some wA.val →
        sSt1.exec.contractAddress = sState.exec.contractAddress ∧
        ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sSt1 dSt1 sB preB vB)
    (hPresA : ∀ wA sSt1 dSt1 wB sSt2 dSt2,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
      Denote.execStmtList oracle fields dState preA = .continue dSt1 →
      Denote.evalExpr oracle fields dSt1 vA = some wA.val →
      evalExprOne fuel c oracle assumed sSt1 sB = .ok wB sSt2 →
      Denote.execStmtList oracle fields dSt1 preB = .continue dSt2 →
      Denote.evalExpr oracle fields dSt2 vA = some wA.val ∧
      sSt2.exec.contractAddress = sState.exec.contractAddress)
    (hTail : ∀ wA sSt1 wB sSt2 dSt2,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
      evalExprOne fuel c oracle assumed sSt1 sB = .ok wB sSt2 →
      SolStateRefinesDenote localMap errs sSt2 dSt2 initialWorld →
      Denote.evalExpr oracle fields dSt2 vA = some wA.val →
      Denote.evalExpr oracle fields dSt2 vB = some wB.val →
      match evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
      | .ok res =>
          ∃ dSt3,
            Denote.execStmtList oracle fields dSt2 tailPre = .continue dSt3 ∧
            SolStateRefinesDenote localMap errs sSt2 dSt3 initialWorld ∧
            Denote.evalExpr oracle fields dSt3 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt2 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp op ty checked sA sB) (preA ++ preB ++ tailPre) outExpr := by
  unfold ExprSliceRefines at hA ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ hNotAnd hNotOr]
  cases hEvalA : evalExprOne fuel c oracle assumed sState sA with
  | ok wA sSt1 =>
      rw [hEvalA] at hA
      dsimp only at hA ⊢
      rcases hA with ⟨dSt1, hExecA, hRef1, hValA1⟩
      rcases hB wA sSt1 dSt1 hEvalA hExecA hRef1 hValA1 with ⟨hAddr1, hSliceB⟩
      unfold ExprSliceRefines at hSliceB
      cases hEvalB : evalExprOne fuel c oracle assumed sSt1 sB with
      | ok wB sSt2 =>
          rw [hEvalB] at hSliceB
          dsimp only at hSliceB ⊢
          rcases hSliceB with ⟨dSt2, hExecB, hRef2, hValB2⟩
          rcases hPresA wA sSt1 dSt1 wB sSt2 dSt2 hEvalA hExecA hValA1 hEvalB hExecB with
            ⟨hValA2, hAddr2⟩
          have hStep := hTail wA sSt1 wB sSt2 dSt2 hEvalA hEvalB hRef2 hValA2 hValB2
          cases hOp : evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
          | ok res =>
              rw [hOp] at hStep
              dsimp only at hStep ⊢
              rcases hStep with ⟨dSt3, hExecT, hRef3, hValOut⟩
              refine ⟨dSt3, ?_, hRef3, hValOut⟩
              rw [List.append_assoc, execStmtList_append, hExecA]
              dsimp only
              rw [execStmtList_append, hExecB]
              exact hExecT
          | error bytes =>
              rw [hOp] at hStep
              dsimp only at hStep ⊢
              refine ⟨?_, snapshotMatchesWorld_of_refines hRef2 hAddr2⟩
              rw [List.append_assoc, execStmtList_append, hExecA]
              dsimp only
              rw [execStmtList_append, hExecB]
              exact hStep
      | rev bytes cp =>
          rw [hEvalB] at hSliceB
          dsimp only at hSliceB ⊢
          rcases hSliceB with ⟨hExecB, hSnap1⟩
          rw [hAddr1] at hSnap1
          refine ⟨?_, hSnap1⟩
          rw [List.append_assoc, execStmtList_append, hExecA]
          dsimp only
          rw [execStmtList_append, hExecB]
      | outOfFuel =>
          rw [hEvalB] at hSliceB
          exact hSliceB
  | rev bytes cp =>
      rw [hEvalA] at hA
      dsimp only at hA ⊢
      rcases hA with ⟨hExecA, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [List.append_assoc, execStmtList_append, hExecA]
  | outOfFuel =>
      rw [hEvalA] at hA
      exact hA

/-- Bundled readiness hypothesis for a single-operand slice `(preA, vA)`. -/
structure UnarySliceReady
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMap : LocalMap) (initialWorld : Verity.ContractState)
    (sState : SolState) (dState : DenoteState)
    (sA : SolExpr) (preA : List Stmt) (vA : Compiler.CompilationModel.Expr) : Prop where
  arg_refines :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sA preA vA
  meta_preserved :
    ∀ wA sSt1,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
        sSt1.exec.contractAddress = sState.exec.contractAddress ∧
        sSt1.inUnchecked = sState.inUnchecked

/-- Bundled readiness hypothesis for left-to-right binary operand slices `(preA, vA)` and
    `(preB, vB)`, matching `Import.lean`'s `a.pre ++ b.pre` lowering. -/
structure BinarySliceReady
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMap : LocalMap) (initialWorld : Verity.ContractState)
    (sState : SolState) (dState : DenoteState)
    (sA sB : SolExpr) (preA preB : List Stmt)
    (vA vB : Compiler.CompilationModel.Expr) : Prop where
  lhs_refines :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sA preA vA
  rhs_step :
    ∀ wA sSt1 dSt1,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
      Denote.execStmtList oracle fields dState preA = .continue dSt1 →
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vA = some wA.val →
        sSt1.exec.contractAddress = sState.exec.contractAddress ∧
        ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sSt1 dSt1 sB preB vB
  lhs_preserved :
    ∀ wA sSt1 dSt1 wB sSt2 dSt2,
      evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 →
      Denote.execStmtList oracle fields dState preA = .continue dSt1 →
      Denote.evalExpr oracle fields dSt1 vA = some wA.val →
      evalExprOne fuel c oracle assumed sSt1 sB = .ok wB sSt2 →
      Denote.execStmtList oracle fields dSt1 preB = .continue dSt2 →
        Denote.evalExpr oracle fields dSt2 vA = some wA.val ∧
        sSt2.exec.contractAddress = sState.exec.contractAddress ∧
        sSt2.inUnchecked = sState.inUnchecked

theorem UnarySliceReady.of_pure
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sA : SolExpr} {vA : Compiler.CompilationModel.Expr}
    (hPure : PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sA vA)
    (hSt : ∀ wA sSt1, evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 → sSt1 = sState) :
    UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState sA [] vA :=
  { arg_refines := hPure.toSlice
    meta_preserved := fun wA sSt1 h => by rw [hSt wA sSt1 h]; exact ⟨rfl, rfl⟩ }

theorem BinarySliceReady.of_pure
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sA sB : SolExpr} {vA vB : Compiler.CompilationModel.Expr}
    (hPureA : PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sA vA)
    (hStA : ∀ wA sSt1, evalExprOne fuel c oracle assumed sState sA = .ok wA sSt1 → sSt1 = sState)
    (hPureB : PureExprRefines fuel c errs oracle assumed fields localMap initialWorld sState dState sB vB)
    (hStB : ∀ wB sSt2, evalExprOne fuel c oracle assumed sState sB = .ok wB sSt2 → sSt2 = sState) :
    BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB [] [] vA vB :=
  { lhs_refines := hPureA.toSlice
    rhs_step := fun wA sSt1 dSt1 hEA hExA _ _ => by
      rw [hStA wA sSt1 hEA]
      simp only [execStmtList_nil, StmtOutcome.continue.injEq] at hExA
      subst hExA
      exact ⟨rfl, hPureB.toSlice⟩
    lhs_preserved := fun wA sSt1 dSt1 wB sSt2 dSt2 hEA hExA hVA hEB hExB => by
      have hs1 := hStA wA sSt1 hEA
      subst hs1
      have hs2 := hStB wB sSt2 hEB
      subst hs2
      simp only [execStmtList_nil, StmtOutcome.continue.injEq] at hExA hExB
      subst hExA hExB
      exact ⟨hVA, rfl, rfl⟩ }

theorem exprSliceRefines_unOp_ready
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {op : SolUnOp} {ty : SolType} {checked : Bool}
    {sArg : SolExpr} {preArg tailPre : List Stmt} {vArg outExpr : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hTail : ∀ wA sSt1 dSt1,
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vArg = some wA.val →
      match evalPureUnOp op ty (checked && !sState.inUnchecked) wA with
      | .ok res =>
          ∃ dSt2,
            Denote.execStmtList oracle fields dSt1 tailPre = .continue dSt2 ∧
            SolStateRefinesDenote localMap errs sSt1 dSt2 initialWorld ∧
            Denote.evalExpr oracle fields dSt2 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt1 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp op ty checked sArg) (preArg ++ tailPre) outExpr :=
  exprSliceRefines_unOp_step hReady.arg_refines
    (fun wA sSt1 h => (hReady.meta_preserved wA sSt1 h).1)
    (fun wA sSt1 dSt1 hEA hRef1 hVA => by
      rw [(hReady.meta_preserved wA sSt1 hEA).2]
      exact hTail wA sSt1 dSt1 hRef1 hVA)

theorem exprSliceRefines_cast_ready
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {fromTy toTy : SolType}
    {sArg : SolExpr} {preArg tailPre : List Stmt} {vArg outExpr : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hTail : ∀ wA sSt1 dSt1,
      SolStateRefinesDenote localMap errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vArg = some wA.val →
      match evalCast fromTy toTy wA with
      | .ok res =>
          ∃ dSt2,
            Denote.execStmtList oracle fields dSt1 tailPre = .continue dSt2 ∧
            SolStateRefinesDenote localMap errs sSt1 dSt2 initialWorld ∧
            Denote.evalExpr oracle fields dSt2 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt1 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast fromTy toTy sArg) (preArg ++ tailPre) outExpr :=
  exprSliceRefines_cast_step hReady.arg_refines
    (fun wA sSt1 h => (hReady.meta_preserved wA sSt1 h).1)
    (fun wA _ dSt1 _ hRef1 hVA => hTail wA _ dSt1 hRef1 hVA)

theorem exprSliceRefines_binOp_ready
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {op : SolBinOp} {ty : SolType} {checked : Bool}
    {sA sB : SolExpr} {preA preB tailPre : List Stmt}
    {vA vB outExpr : Compiler.CompilationModel.Expr}
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hTail : ∀ wA wB sSt2 dSt2,
      SolStateRefinesDenote localMap errs sSt2 dSt2 initialWorld →
      Denote.evalExpr oracle fields dSt2 vA = some wA.val →
      Denote.evalExpr oracle fields dSt2 vB = some wB.val →
      match evalPureBinOp op ty (checked && !sState.inUnchecked) wA wB with
      | .ok res =>
          ∃ dSt3,
            Denote.execStmtList oracle fields dSt2 tailPre = .continue dSt3 ∧
            SolStateRefinesDenote localMap errs sSt2 dSt3 initialWorld ∧
            Denote.evalExpr oracle fields dSt3 outExpr = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt2 tailPre = .revertWithData bytes) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp op ty checked sA sB) (preA ++ preB ++ tailPre) outExpr :=
  exprSliceRefines_binOp_step hNotAnd hNotOr hReady.lhs_refines hReady.rhs_step
    (fun wA sSt1 dSt1 wB sSt2 dSt2 hEA hExA hVA hEB hExB => by
      rcases hReady.lhs_preserved wA sSt1 dSt1 wB sSt2 dSt2 hEA hExA hVA hEB hExB with
        ⟨hVA2, hAddr2, _⟩
      exact ⟨hVA2, hAddr2⟩)
    (fun wA sSt1 wB sSt2 dSt2 hEA hEB hRef2 hVA2 hVB2 => by
      have hUnchk : sSt2.inUnchecked = sState.inUnchecked := by
        have hLA := hReady.lhs_refines
        unfold ExprSliceRefines at hLA
        rw [hEA] at hLA
        dsimp only at hLA
        rcases hLA with ⟨dSt1, hExA, hRef1, hVA1⟩
        have hRB := (hReady.rhs_step wA sSt1 dSt1 hEA hExA hRef1 hVA1).2
        unfold ExprSliceRefines at hRB
        rw [hEB] at hRB
        dsimp only at hRB
        rcases hRB with ⟨dSt2', hExB, _, _⟩
        exact (hReady.lhs_preserved wA sSt1 dSt1 wB sSt2 dSt2' hEA hExA hVA1 hEB hExB).2.2
      rw [hUnchk]
      exact hTail wA wB sSt2 dSt2 hRef2 hVA2 hVB2)

/-- Helper allowing `Import.lean`'s `.letVar dest (.literal 0)` initialization statement
    before a guard/branch statement `s`, provided `s` does not read `dest` before overwriting/panicking
    (captured via `hStep` evaluated in the zero-initialized state). -/
theorem execStmtList_letZero_then
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    (dest : String) (rest : List Stmt) :
    Denote.execStmtList oracle fields dSt (.letVar dest (.literal 0) :: rest) =
      Denote.execStmtList oracle fields
        { dSt with bindings := Denote.bindValue dSt.bindings dest 0 } rest := rfl

/-! ## 3. Unsigned `uintN` Checked & Unchecked Arithmetic -/

private theorem inRange_uintN_of_lt {bits : Nat} {w : Word}
    (hPos : 0 < bits) (hLe : bits ≤ 256) (hLt : w.val < 2 ^ bits) :
    (SolType.uintN bits).inRange w = true := by
  unfold SolType.inRange
  simp only [decide_eq_true_eq, hPos, hLe, hLt, and_self]

theorem uintN_clean_val_lt {bits : Nat} (hPos : 0 < bits) (hLe : bits ≤ 256) (w : Word) :
    ((SolType.uintN bits).clean w).val < 2 ^ bits := by
  have h := SolType.inRange_clean_uintN hPos hLe w
  simp only [SolType.inRange, decide_eq_true_eq] at h
  exact h.2.2

theorem uint256_add_wrap_iff (a b : Word) :
    (a.add b).val < a.val ↔ ¬ (a.val + b.val < 2 ^ 256) := by
  have ha : a.val < 2 ^ 256 := a.isLt
  have hb : b.val < 2 ^ 256 := b.isLt
  change (a.val + b.val) % (2 ^ 256) < a.val ↔ ¬ (a.val + b.val < 2 ^ 256)
  by_cases hSum : a.val + b.val < 2 ^ 256
  · rw [Nat.mod_eq_of_lt hSum]
    omega
  · have hGe : 2 ^ 256 ≤ a.val + b.val := Nat.le_of_not_lt hSum
    have hSubLt : a.val + b.val - 2 ^ 256 < 2 ^ 256 := by omega
    have hMod : (a.val + b.val) % 2 ^ 256 = a.val + b.val - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hSubLt]
    rw [hMod]
    omega

theorem uintN_narrow_add_val {bits : Nat} (hLt256 : bits < 256) {a b : Word}
    (ha : a.val < 2 ^ bits) (hb : b.val < 2 ^ bits) :
    (a.add b).val = a.val + b.val := by
  have hPow2 : 2 ^ bits + 2 ^ bits ≤ 2 ^ 256 := by
    have hSucc : bits + 1 ≤ 256 := by omega
    calc
      2 ^ bits + 2 ^ bits = 2 ^ (bits + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hSucc
  change (a.val + b.val) % 2 ^ 256 = a.val + b.val
  exact Nat.mod_eq_of_lt (by omega)

theorem mul_no_overflow_256_iff {a b : Word} (haNz : a.val ≠ 0) :
    ((a.mul b).udiv a).val = b.val ↔ a.val * b.val < 2 ^ 256 := by
  have haPos : 0 < a.val := Nat.pos_of_ne_zero haNz
  have hUdiv : ((a.mul b).udiv a).val = (a.mul b).val / a.val := by
    unfold Word.udiv
    simp only [haNz, ↓reduceIte]
    rfl
  rw [hUdiv]
  change ((a.val * b.val) % 2 ^ 256) / a.val = b.val ↔ a.val * b.val < 2 ^ 256
  constructor
  · intro hDiv
    have hLe : (((a.val * b.val) % 2 ^ 256) / a.val) * a.val ≤ (a.val * b.val) % 2 ^ 256 :=
      Nat.div_mul_le_self _ _
    have hModLt : (a.val * b.val) % 2 ^ 256 < 2 ^ 256 :=
      Nat.mod_lt _ (by decide)
    rw [hDiv, Nat.mul_comm] at hLe
    exact Nat.lt_of_le_of_lt hLe hModLt
  · intro hLt
    rw [Nat.mod_eq_of_lt hLt, Nat.mul_comm, Nat.mul_div_cancel _ haPos]

/-- Checked `uint256` addition (`Import.lean`:
    `ite (lt (add a b) a) [panicStmt] [assignVar dest (add a b)]`). -/
theorem checkedAdd_uint256_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .add (.uintN 256) true sA sB)
      (preA ++ preB ++
        [.ite (.lt (.add vA vB) vA) [panicStmt] [.assignVar dest (.add vA vB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro a b sSt2 dSt2 hRef2 hVA hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedAdd,
    SolType.base, SolType.clean_uint256, ↓reduceIte]
  have hAdd : Denote.evalExpr oracle fields dSt2 (.add vA vB) = some (a.add b).val :=
    evalExpr_add_word hVA hVB
  have hCond := evalExpr_lt_nat hAdd hVA
  by_cases hNoOv : a.val + b.val < 2 ^ 256
  · have hOk : (0 < 256 ∧ 256 ≤ 256 ∧ a.val + b.val < 2 ^ 256) := ⟨by decide, by decide, hNoOv⟩
    rw [if_pos hOk]
    have hNotWrap : ¬ ((a.add b).val < a.val) :=
      fun hw => (uint256_add_wrap_iff a b).mp hw hNoOv
    have hCond0 : Denote.evalExpr oracle fields dSt2 (.lt (.add vA vB) vA) = some 0 := by
      rw [hCond, decide_eq_false hNotWrap]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hAdd
  · have hFail : ¬ (0 < 256 ∧ 256 ≤ 256 ∧ a.val + b.val < 2 ^ 256) := fun h => hNoOv h.2.2
    rw [if_neg hFail]
    have hWrap : (a.add b).val < a.val := (uint256_add_wrap_iff a b).mpr hNoOv
    have hCond1 : Denote.evalExpr oracle fields dSt2 (.lt (.add vA vB) vA) = some 1 := by
      rw [hCond, decide_eq_true hWrap]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), hPanic oracle fields dSt2]

/-- Checked narrow `uintN` (`0 < bits < 256`) addition (`Import.lean`:
    `ite (lt (2^bits - 1) (add a b)) [panicStmt] [assignVar dest (add a b)]`). -/
theorem checkedAdd_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLt256 : bits < 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .add (.uintN bits) true sA sB)
      (preA ++ preB ++
        [.ite (.lt (.literal (2 ^ bits - 1)) (.add exprA exprB))
          [panicStmt] [.assignVar dest (.add exprA exprB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have hLe256 : bits ≤ 256 := Nat.le_of_lt hLt256
  have haLt : ((SolType.uintN bits).clean wA).val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
  have hbLt : ((SolType.uintN bits).clean wB).val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wB
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedAdd,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.uintN bits).clean wA = a at *
  generalize _hb : (SolType.uintN bits).clean wB = b at *
  have hSumVal : (a.add b).val = a.val + b.val := uintN_narrow_add_val hLt256 haLt hbLt
  have hAdd : Denote.evalExpr oracle fields dSt2 (.add exprA exprB) = some (a.add b).val :=
    evalExpr_add_word hEA hEB
  have hMaskLt256 : 2 ^ bits - 1 < 2 ^ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hLe256
    have := Nat.two_pow_pos bits
    omega
  have hCond := evalExpr_lt_nat (evalExpr_literal_of_lt oracle fields dSt2 hMaskLt256) hAdd
  rw [hSumVal] at hCond
  by_cases hNoOv : a.val + b.val < 2 ^ bits
  · have hOk : 0 < bits ∧ bits ≤ 256 ∧ a.val + b.val < 2 ^ bits := ⟨hPos, hLe256, hNoOv⟩
    rw [if_pos hOk]
    dsimp only
    have hCleanSum : (SolType.uintN bits).clean (a.add b) = a.add b :=
      SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 (by rw [hSumVal]; exact hNoOv))
    rw [hCleanSum]
    have hNotGt : ¬ (2 ^ bits - 1 < a.val + b.val) := by
      have := Nat.two_pow_pos bits; omega
    have hCond0 : Denote.evalExpr oracle fields dSt2
        (.lt (.literal (2 ^ bits - 1)) (.add exprA exprB)) = some 0 := by
      rw [hCond, decide_eq_false hNotGt]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hAdd
  · have hFail : ¬ (0 < bits ∧ bits ≤ 256 ∧ a.val + b.val < 2 ^ bits) := fun h => hNoOv h.2.2
    rw [if_neg hFail]
    dsimp only
    have hGt : 2 ^ bits - 1 < a.val + b.val := by
      have := Nat.two_pow_pos bits; omega
    have hCond1 : Denote.evalExpr oracle fields dSt2
        (.lt (.literal (2 ^ bits - 1)) (.add exprA exprB)) = some 1 := by
      rw [hCond, decide_eq_true hGt]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), hPanic oracle fields dSt2]

/-- Unchecked `uintN` (`0 < bits ≤ 256`) addition (`add` + optional `bitAnd (2^bits - 1)`). -/
theorem uncheckedAdd_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (_hPos : 0 < bits) (_hLe256 : bits ≤ 256)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .add (.uintN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .bitAnd (.add exprA exprB) (.literal (2 ^ bits - 1))
       else .add exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedAdd, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hAdd := evalExpr_add_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_uintN_narrow_evalExpr hLt hAdd
        · have hGe : 256 ≤ bits := Nat.le_of_not_lt hLt
          rw [if_neg hLt]
          simpa [SolType.clean, hGe] using hAdd)

/-- Checked `uintN` (`0 < bits ≤ 256`) subtraction (`Import.lean`:
    `ite (lt a b) [panicStmt] [assignVar dest (sub a b)]`). -/
theorem checkedSub_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .sub (.uintN bits) true sA sB)
      (preA ++ preB ++
        [.ite (.lt exprA exprB) [panicStmt] [.assignVar dest (.sub exprA exprB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have haLt : ((SolType.uintN bits).clean wA).val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedSub,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.uintN bits).clean wA = a at *
  generalize _hb : (SolType.uintN bits).clean wB = b at *
  have hSub := evalExpr_sub_word hEA hEB
  have hCond := evalExpr_lt_nat hEA hEB
  by_cases hLe : b.val ≤ a.val
  · have hOk : 0 < bits ∧ bits ≤ 256 ∧ b.val ≤ a.val := ⟨hPos, hLe256, hLe⟩
    rw [if_pos hOk]
    dsimp only
    have hSubVal : (a.sub b).val = a.val - b.val := Fin.sub_val_of_le hLe
    have hCleanSub : (SolType.uintN bits).clean (a.sub b) = a.sub b :=
      SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 (by rw [hSubVal]; omega))
    rw [hCleanSub]
    have hNotLt : ¬ (a.val < b.val) := Nat.not_lt_of_ge hLe
    have hCond0 : Denote.evalExpr oracle fields dSt2 (.lt exprA exprB) = some 0 := by
      rw [hCond, decide_eq_false hNotLt]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hSub
  · have hFail : ¬ (0 < bits ∧ bits ≤ 256 ∧ b.val ≤ a.val) := fun h => hLe h.2.2
    rw [if_neg hFail]
    dsimp only
    have hLt : a.val < b.val := Nat.lt_of_not_ge hLe
    have hCond1 : Denote.evalExpr oracle fields dSt2 (.lt exprA exprB) = some 1 := by
      rw [hCond, decide_eq_true hLt]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), hPanic oracle fields dSt2]

/-- Unchecked `uintN` (`0 < bits ≤ 256`) subtraction (`sub` + optional `bitAnd (2^bits - 1)`). -/
theorem uncheckedSub_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (_hPos : 0 < bits) (_hLe256 : bits ≤ 256)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .sub (.uintN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .bitAnd (.sub exprA exprB) (.literal (2 ^ bits - 1))
       else .sub exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedSub, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hSub := evalExpr_sub_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_uintN_narrow_evalExpr hLt hSub
        · have hGe : 256 ≤ bits := Nat.le_of_not_lt hLt
          rw [if_neg hLt]
          simpa [SolType.clean, hGe] using hSub)

/-- Checked `uint256` multiplication (`Import.lean`:
    `ite (eq a 0) [assignVar dest (mul a b)] [ite (eq (div (mul a b) a) b) [assignVar dest (mul a b)] [panicStmt]]`). -/
theorem checkedMul_uint256_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mul (.uintN 256) true sA sB)
      (preA ++ preB ++
        [.ite (.eq vA (.literal 0))
          [.assignVar dest (.mul vA vB)]
          [.ite (.eq (.div (.mul vA vB) vA) vB)
            [.assignVar dest (.mul vA vB)]
            [panicStmt]]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro a b sSt2 dSt2 hRef2 hVA hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedMul,
    SolType.base, SolType.clean_uint256, ↓reduceIte]
  have hMul := evalExpr_mul_word hVA hVB
  have hDiv := evalExpr_div_word hMul hVA
  have hLit0 := evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide)
  have hEqA0 := evalExpr_eq_nat hVA hLit0
  have hEqDiv := evalExpr_eq_nat hDiv hVB
  by_cases ha0 : a.val = 0
  · have hNoOv : 0 < 256 ∧ 256 ≤ 256 ∧ a.val * b.val < 2 ^ 256 := by simp [ha0]
    rw [if_pos hNoOv]
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq vA (.literal 0)) = some 1 := by
      rw [hEqA0, decide_eq_true ha0]; rfl
    rw [execStmtList_singleton, execStmt_ite_true _ _ hEq1 (by decide)]
    exact execStmt_assignVar_disjoint hRef2 hDisj hMul
  · have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq vA (.literal 0)) = some 0 := by
      rw [hEqA0, decide_eq_false ha0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    by_cases hNoOv : a.val * b.val < 2 ^ 256
    · have hOk : 0 < 256 ∧ 256 ≤ 256 ∧ a.val * b.val < 2 ^ 256 := ⟨by decide, by decide, hNoOv⟩
      rw [if_pos hOk]
      have hDivEq : ((a.mul b).udiv a).val = b.val := (mul_no_overflow_256_iff ha0).mpr hNoOv
      have hInner1 : Denote.evalExpr oracle fields dSt2 (.eq (.div (.mul vA vB) vA) vB) = some 1 := by
        rw [hEqDiv, decide_eq_true hDivEq]; rfl
      rw [execStmtList_singleton, execStmt_ite_true _ _ hInner1 (by decide)]
      exact execStmt_assignVar_disjoint hRef2 hDisj hMul
    · have hFail : ¬ (0 < 256 ∧ 256 ≤ 256 ∧ a.val * b.val < 2 ^ 256) := fun h => hNoOv h.2.2
      rw [if_neg hFail]
      have hDivNe : ((a.mul b).udiv a).val ≠ b.val :=
        fun h => hNoOv ((mul_no_overflow_256_iff ha0).mp h)
      have hInner0 : Denote.evalExpr oracle fields dSt2 (.eq (.div (.mul vA vB) vA) vB) = some 0 := by
        rw [hEqDiv, decide_eq_false hDivNe]; rfl
      simp [execStmtList_cons, execStmt_ite_false _ _ hInner0, hPanic oracle fields dSt2]

/-- Checked narrow `uintN` (`0 < bits < 256`) multiplication (`Import.lean` lines 6349–6361). -/
theorem checkedMul_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLt256 : bits < 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    let prod := Expr.mul exprA exprB
    let bounded := Stmt.ite (.lt (.literal (2 ^ bits - 1)) prod) [panicStmt] [.assignVar dest prod]
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mul (.uintN bits) true sA sB)
      (preA ++ preB ++
        [.ite (.eq exprA (.literal 0))
          [bounded]
          [.ite (.eq (.div prod exprA) exprB) [bounded] [panicStmt]]])
      (.localVar dest) := by
  dsimp only
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have hLe256 : bits ≤ 256 := Nat.le_of_lt hLt256
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedMul,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.uintN bits).clean wA = a at *
  generalize _hb : (SolType.uintN bits).clean wB = b at *
  have hMul := evalExpr_mul_word hEA hEB
  have hDiv := evalExpr_div_word hMul hEA
  have hMaskLt256 : 2 ^ bits - 1 < 2 ^ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hLe256
    have := Nat.two_pow_pos bits; omega
  have hPowLt256 : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hLt256
  have hEqA0 := evalExpr_eq_nat hEA (evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide))
  have hEqDiv := evalExpr_eq_nat hDiv hEB
  have hLtBnd := evalExpr_lt_nat (evalExpr_literal_of_lt oracle fields dSt2 hMaskLt256) hMul
  by_cases ha0 : a.val = 0
  · have hProd0 : a.val * b.val = 0 := by simp [ha0]
    have hMul0 : (a.mul b).val = 0 := by change (a.val * b.val) % 2 ^ 256 = 0; simp [ha0]
    have hOk : 0 < bits ∧ bits ≤ 256 ∧ a.val * b.val < 2 ^ bits :=
      ⟨hPos, hLe256, by rw [hProd0]; exact Nat.two_pow_pos bits⟩
    rw [if_pos hOk]
    dsimp only
    have hCleanMul : (SolType.uintN bits).clean (a.mul b) = a.mul b :=
      SolType.clean_eq_self_of_inRange
        (inRange_uintN_of_lt hPos hLe256 (by rw [hMul0]; exact Nat.two_pow_pos bits))
    rw [hCleanMul]
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq exprA (.literal 0)) = some 1 := by
      rw [hEqA0, decide_eq_true ha0]; rfl
    have hBnd0 : Denote.evalExpr oracle fields dSt2
        (.lt (.literal (2 ^ bits - 1)) (.mul exprA exprB)) = some 0 := by
      rw [hLtBnd, hMul0, decide_eq_false (Nat.not_lt_zero _)]; rfl
    rw [execStmtList_singleton, execStmt_ite_true _ _ hEq1 (by decide),
      execStmtList_singleton, execStmt_ite_false _ _ hBnd0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hMul
  · have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq exprA (.literal 0)) = some 0 := by
      rw [hEqA0, decide_eq_false ha0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    by_cases hNoOv : a.val * b.val < 2 ^ bits
    · have hOk : 0 < bits ∧ bits ≤ 256 ∧ a.val * b.val < 2 ^ bits := ⟨hPos, hLe256, hNoOv⟩
      rw [if_pos hOk]
      dsimp only
      have hLt256Prod : a.val * b.val < 2 ^ 256 := Nat.lt_trans hNoOv hPowLt256
      have hMulVal : (a.mul b).val = a.val * b.val := Nat.mod_eq_of_lt hLt256Prod
      have hCleanMul : (SolType.uintN bits).clean (a.mul b) = a.mul b :=
        SolType.clean_eq_self_of_inRange
          (inRange_uintN_of_lt hPos hLe256 (by rw [hMulVal]; exact hNoOv))
      rw [hCleanMul]
      have hDivEq : ((a.mul b).udiv a).val = b.val := (mul_no_overflow_256_iff ha0).mpr hLt256Prod
      have hInner1 : Denote.evalExpr oracle fields dSt2
          (.eq (.div (.mul exprA exprB) exprA) exprB) = some 1 := by
        rw [hEqDiv, decide_eq_true hDivEq]; rfl
      have hNotGt : ¬ (2 ^ bits - 1 < a.val * b.val) := by
        have := Nat.two_pow_pos bits; omega
      have hBnd0 : Denote.evalExpr oracle fields dSt2
          (.lt (.literal (2 ^ bits - 1)) (.mul exprA exprB)) = some 0 := by
        rw [hLtBnd, hMulVal, decide_eq_false hNotGt]; rfl
      rw [execStmtList_singleton, execStmt_ite_true _ _ hInner1 (by decide),
        execStmtList_singleton, execStmt_ite_false _ _ hBnd0]
      exact execStmt_assignVar_disjoint hRef2 hDisj hMul
    · have hFail : ¬ (0 < bits ∧ bits ≤ 256 ∧ a.val * b.val < 2 ^ bits) := fun h => hNoOv h.2.2
      rw [if_neg hFail]
      dsimp only
      by_cases hLt256Prod : a.val * b.val < 2 ^ 256
      · have hMulVal : (a.mul b).val = a.val * b.val := Nat.mod_eq_of_lt hLt256Prod
        have hDivEq : ((a.mul b).udiv a).val = b.val := (mul_no_overflow_256_iff ha0).mpr hLt256Prod
        have hInner1 : Denote.evalExpr oracle fields dSt2
            (.eq (.div (.mul exprA exprB) exprA) exprB) = some 1 := by
          rw [hEqDiv, decide_eq_true hDivEq]; rfl
        have hGt : 2 ^ bits - 1 < a.val * b.val := by
          have := Nat.two_pow_pos bits; omega
        have hBnd1 : Denote.evalExpr oracle fields dSt2
            (.lt (.literal (2 ^ bits - 1)) (.mul exprA exprB)) = some 1 := by
          rw [hLtBnd, hMulVal, decide_eq_true hGt]; rfl
        simp [execStmtList_cons, execStmt_ite_true _ _ hInner1 (by decide),
          execStmt_ite_true _ _ hBnd1 (by decide), hPanic oracle fields dSt2]
      · have hDivNe : ((a.mul b).udiv a).val ≠ b.val :=
          fun h => hLt256Prod ((mul_no_overflow_256_iff ha0).mp h)
        have hInner0 : Denote.evalExpr oracle fields dSt2
            (.eq (.div (.mul exprA exprB) exprA) exprB) = some 0 := by
          rw [hEqDiv, decide_eq_false hDivNe]; rfl
        simp [execStmtList_cons, execStmt_ite_false _ _ hInner0, hPanic oracle fields dSt2]

/-- Unchecked `uintN` (`0 < bits ≤ 256`) multiplication (`mul` + optional `bitAnd (2^bits - 1)`). -/
theorem uncheckedMul_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (_hPos : 0 < bits) (_hLe256 : bits ≤ 256)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mul (.uintN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .bitAnd (.mul exprA exprB) (.literal (2 ^ bits - 1))
       else .mul exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedMul, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hMul := evalExpr_mul_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_uintN_narrow_evalExpr hLt hMul
        · have hGe : 256 ≤ bits := Nat.le_of_not_lt hLt
          rw [if_neg hLt]
          simpa [SolType.clean, hGe] using hMul)

/-- Unsigned `uintN` (`0 < bits ≤ 256`) division (`ite (eq b 0) [panicStmt] [assignVar dest (div a b)]`).
    Holds uniformly in BOTH checked and unchecked mode! -/
theorem checkedDiv_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x12 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .div (.uintN bits) checked sA sB)
      (preA ++ preB ++
        [.ite (.eq exprB (.literal 0)) [panicStmt] [.assignVar dest (.div exprA exprB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have haLt : ((SolType.uintN bits).clean wA).val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  unfold evalPureBinOp checkedDiv
  simp only [SolType.base]
  generalize _ha : (SolType.uintN bits).clean wA = a at *
  generalize _hb : (SolType.uintN bits).clean wB = b at *
  have hDiv := evalExpr_div_word hEA hEB
  have hEqB0 := evalExpr_eq_nat hEB (evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide))
  have hWidthOk : ¬ ((checked && !sState.inUnchecked) = true ∧ ¬ (0 < bits ∧ bits ≤ 256)) :=
    fun h => h.2 ⟨hPos, hLe256⟩
  by_cases hb0 : b.val = 0
  · simp only [hb0, ↓reduceIte]
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 1 := by
      rw [hEqB0, decide_eq_true hb0]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hEq1 (by decide), hPanic oracle fields dSt2]
  · simp only [hb0, hWidthOk, ↓reduceIte]
    have hDivLt : (a.udiv b).val < 2 ^ bits := by
      have hUdiv : (a.udiv b).val = a.val / b.val := by
        unfold Word.udiv; simp [hb0]
      rw [hUdiv]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haLt
    have hCleanDiv : (SolType.uintN bits).clean (a.udiv b) = a.udiv b :=
      SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hDivLt)
    rw [hCleanDiv]
    have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 0 := by
      rw [hEqB0, decide_eq_false hb0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hDiv

/-- Unsigned `uintN` (`0 < bits ≤ 256`) modulo (`ite (eq b 0) [panicStmt] [assignVar dest (mod a b)]`).
    Holds uniformly in BOTH checked and unchecked mode! -/
theorem checkedMod_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x12 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mod (.uintN bits) checked sA sB)
      (preA ++ preB ++
        [.ite (.eq exprB (.literal 0)) [panicStmt] [.assignVar dest (.mod exprA exprB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have haLt : ((SolType.uintN bits).clean wA).val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  unfold evalPureBinOp checkedMod
  simp only [SolType.base]
  generalize _ha : (SolType.uintN bits).clean wA = a at *
  generalize _hb : (SolType.uintN bits).clean wB = b at *
  have hMod := evalExpr_mod_word hEA hEB
  have hEqB0 := evalExpr_eq_nat hEB (evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide))
  have hWidthOk : ¬ ((checked && !sState.inUnchecked) = true ∧ ¬ (0 < bits ∧ bits ≤ 256)) :=
    fun h => h.2 ⟨hPos, hLe256⟩
  by_cases hb0 : b.val = 0
  · simp only [hb0, ↓reduceIte]
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 1 := by
      rw [hEqB0, decide_eq_true hb0]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hEq1 (by decide), hPanic oracle fields dSt2]
  · simp only [hb0, hWidthOk, ↓reduceIte]
    have hModLt : (a.umod b).val < 2 ^ bits := by
      have hUmod : (a.umod b).val = a.val % b.val := by
        unfold Word.umod; simp [hb0]
      rw [hUmod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) haLt
    have hCleanMod : (SolType.uintN bits).clean (a.umod b) = a.umod b :=
      SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hModLt)
    rw [hCleanMod]
    have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 0 := by
      rw [hEqB0, decide_eq_false hb0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hMod

/-! ## 4. Signed `intN` Two's-Complement Arithmetic -/

private theorem inRange_intN_of_canon {bits : Nat} {w : Word}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    (hCanon : w.val < 2 ^ (bits - 1) ∨ 2 ^ 256 - 2 ^ (bits - 1) ≤ w.val) :
    (SolType.intN bits).inRange w = true := by
  have hwLt : w.val < 2 ^ 256 := w.isLt
  unfold SolType.inRange Denote.signedWordCanonical
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hPos, hLe256⟩, hMod8⟩, hwLt⟩, hCanon⟩

theorem inRange_clean_intN {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hMod8 : bits % 8 = 0) (w : Word) :
    (SolType.intN bits).inRange ((SolType.intN bits).clean w) = true := by
  by_cases hEq256 : bits = 256
  · subst hEq256
    simp
  · apply inRange_intN_of_canon hPos hLe256 hMod8
    have hLt256 : bits < 256 := by omega
    have hRange : 0 < bits ∧ bits < 256 := ⟨hPos, hLt256⟩
    unfold SolType.clean
    rw [if_pos hRange]
    have hIdxMod : bits / 8 - 1 < wordModulus := by unfold wordModulus; omega
    have hIdxVal : (Word.ofNatModulo (bits / 8 - 1)).val = bits / 8 - 1 := by
      rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hIdxMod]
    have hIdx32 : (Word.ofNatModulo (bits / 8 - 1)).val < 32 := by rw [hIdxVal]; omega
    have hWidth : 8 * ((Word.ofNatModulo (bits / 8 - 1)).val + 1) = bits := by
      rw [hIdxVal]; omega
    unfold Word.signExtend
    rw [if_pos hIdx32]
    dsimp only
    rw [hWidth]
    have hPowLe : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hLe256
    have hTwoHalf : 2 * 2 ^ (bits - 1) = 2 ^ bits := by
      have hSucc : (bits - 1).succ = bits := by omega
      rw [Nat.mul_comm, ← Nat.pow_succ, hSucc]
    have hLowLt : w.val % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
    by_cases hSign : w.val % 2 ^ bits < 2 ^ (bits - 1)
    · rw [if_pos hSign]
      left
      have hLowMod : w.val % 2 ^ bits < wordModulus := by unfold wordModulus; omega
      rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hLowMod]
      exact hSign
    · rw [if_neg hSign]
      right
      have hHighLt : wordModulus - 2 ^ bits + w.val % 2 ^ bits < wordModulus := by
        unfold wordModulus; omega
      rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hHighLt]
      unfold wordModulus
      omega

theorem inRange_intN_iff_signedIntFits {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hMod8 : bits % 8 = 0) (w : Word) :
    (SolType.intN bits).inRange w = true ↔ signedIntFits bits (w.toInt256 : Int) = true := by
  have hw : w.val < 2 ^ 256 := w.isLt
  have hHalfLe : 2 ^ (bits - 1) ≤ 2 ^ 255 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hHalfPos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
  unfold SolType.inRange Denote.signedWordCanonical signedIntFits signedMinInt signedMaxInt
  rw [Word.toInt256_coe_eq]
  unfold wordModulus
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    hPos, hLe256, hMod8, hw, true_and, Int.ofNat_eq_natCast]
  by_cases hSign255 : w.val < 2 ^ 255
  · rw [if_pos hSign255]
    omega
  · rw [if_neg hSign255]
    omega

theorem toInt256_bounds (w : Word) :
    signedMinInt 256 ≤ (w.toInt256 : Int) ∧ (w.toInt256 : Int) ≤ signedMaxInt 256 := by
  have hw := (inRange_intN_iff_signedIntFits (by decide) (by decide) (by decide) w).mp
    (SolType.inRange_int256 w)
  simp only [signedIntFits, decide_eq_true_eq] at hw
  exact ⟨hw.2.2.1, hw.2.2.2⟩

theorem toInt256_emod_256 (w : Word) :
    (w.toInt256 : Int) % (Int.ofNat (2 ^ 256)) = Int.ofNat w.val := by
  have hw : w.val < 2 ^ 256 := w.isLt
  rw [Word.toInt256_coe_eq]
  unfold wordModulus
  by_cases h : w.val < 2 ^ 255
  · rw [if_pos h]
    simp only [Int.ofNat_eq_natCast]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hw)
  · rw [if_neg h]
    simp only [Int.ofNat_eq_natCast]
    omega

theorem toInt256_eq_of_emod_256 {w : Word} {z : Int}
    (hFits : signedIntFits 256 z = true)
    (hMod : Int.ofNat w.val = z % (Int.ofNat (2 ^ 256))) :
    (w.toInt256 : Int) = z := by
  have hw : w.val < 2 ^ 256 := w.isLt
  simp only [signedIntFits, signedMinInt, signedMaxInt, decide_eq_true_eq,
    Int.ofNat_eq_natCast] at hFits
  rw [Word.toInt256_coe_eq]
  unfold wordModulus
  simp only [Int.ofNat_eq_natCast] at hMod ⊢
  by_cases h : w.val < 2 ^ 255
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem word_add_emod_256 (a b : Word) :
    Int.ofNat (a.add b).val = ((a.toInt256 : Int) + (b.toInt256 : Int)) % (Int.ofNat (2 ^ 256)) := by
  have ha : a.val < 2 ^ 256 := a.isLt
  have hb : b.val < 2 ^ 256 := b.isLt
  have h1 := toInt256_emod_256 a
  have h2 := toInt256_emod_256 b
  by_cases hSum : a.val + b.val < 2 ^ 256
  · have hAdd : (a.add b).val = a.val + b.val := Nat.mod_eq_of_lt hSum
    rw [hAdd, Int.add_emod, h1, h2]
    simp only [Int.ofNat_eq_natCast]
    omega
  · have hGe : 2 ^ 256 ≤ a.val + b.val := Nat.le_of_not_lt hSum
    have hAdd : (a.add b).val = a.val + b.val - 2 ^ 256 := by
      change (a.val + b.val) % (2 ^ 256) = a.val + b.val - 2 ^ 256
      rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]
    rw [hAdd, Int.add_emod, h1, h2]
    simp only [Int.ofNat_eq_natCast]
    omega

theorem word_sub_emod_256 (a b : Word) :
    Int.ofNat (a.sub b).val = ((a.toInt256 : Int) - (b.toInt256 : Int)) % (Int.ofNat (2 ^ 256)) := by
  have ha : a.val < 2 ^ 256 := a.isLt
  have hb : b.val < 2 ^ 256 := b.isLt
  have h1 := toInt256_emod_256 a
  have h2 := toInt256_emod_256 b
  by_cases hle : b.val ≤ a.val
  · have hSub : (a.sub b).val = a.val - b.val := Fin.sub_val_of_le hle
    rw [hSub, Int.sub_emod, h1, h2]
    simp only [Int.ofNat_eq_natCast]
    omega
  · have hSub : (a.sub b).val = 2 ^ 256 - b.val + a.val := by
      change (wordModulus - b.val + a.val) % wordModulus = 2 ^ 256 - b.val + a.val
      unfold wordModulus
      exact Nat.mod_eq_of_lt (by omega)
    rw [hSub, Int.sub_emod, h1, h2]
    simp only [Int.ofNat_eq_natCast]
    omega

theorem narrow_intN_clean_eq_iff_fits {bits : Nat}
    (hPos : 0 < bits) (hLt256 : bits < 256) (hMod8 : bits % 8 = 0) (w : Word) :
    w = (SolType.intN bits).clean w ↔ signedIntFits bits (w.toInt256 : Int) = true := by
  have hLe256 : bits ≤ 256 := Nat.le_of_lt hLt256
  rw [← inRange_intN_iff_signedIntFits hPos hLe256 hMod8 w]
  constructor
  · intro hEq
    rw [hEq]
    exact inRange_clean_intN hPos hLe256 hMod8 w
  · intro hInR
    exact (SolType.clean_eq_self_of_inRange hInR).symm

/-- Checked narrow `intN` (`0 < bits < 256`, `bits % 8 = 0`) addition (`Import.lean` lines 6090–6096):
    `letVar sumVar (add a b); letVar dest 0; ite (eq sumVar (signextend (bits/8 - 1) sumVar)) [assignVar dest sumVar] [panicStmt]`. -/
theorem checkedAdd_intN_narrow_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {sumVar dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLt256 : bits < 256) (hMod8 : bits % 8 = 0)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisjSum : localMap.disjointTarget sumVar)
    (hDisjDest : localMap.disjointTarget dest)
    (hNeVars : sumVar ≠ dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    let sumE := Expr.localVar sumVar
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .add (.intN bits) true sA sB)
      (preA ++ preB ++
        [ .letVar sumVar (.add exprA exprB)
        , .letVar dest (.literal 0)
        , .ite (.eq sumE (.signextend (.literal (bits / 8 - 1)) sumE))
            [.assignVar dest sumE] [panicStmt] ])
      (.localVar dest) := by
  dsimp only
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have hLe256 : bits ≤ 256 := Nat.le_of_lt hLt256
  have haRange := inRange_clean_intN hPos hLe256 hMod8 wA
  have hbRange := inRange_clean_intN hPos hLe256 hMod8 wB
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedAdd,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.intN bits).clean wA = a at *
  generalize _hb : (SolType.intN bits).clean wB = b at *
  have haFits : signedIntFits bits (a.toInt256 : Int) = true :=
    (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 a).mp haRange
  have hbFits : signedIntFits bits (b.toInt256 : Int) = true :=
    (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 b).mp hbRange
  have hSumFits256 : signedIntFits 256 ((a.toInt256 : Int) + (b.toInt256 : Int)) = true := by
    have hHalfLe : 2 ^ (bits - 1) + 2 ^ (bits - 1) ≤ 2 ^ 255 := by
      have hSucc : (bits - 1) + 1 ≤ 255 := by omega
      calc
        2 ^ (bits - 1) + 2 ^ (bits - 1) = 2 ^ ((bits - 1) + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hSucc
    simp only [signedIntFits, signedMinInt, signedMaxInt, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at haFits hbFits ⊢
    omega
  have hAddToInt : ((a.add b).toInt256 : Int) = (a.toInt256 : Int) + (b.toInt256 : Int) :=
    toInt256_eq_of_emod_256 hSumFits256 (word_add_emod_256 a b)
  have hAddEval := evalExpr_add_word hEA hEB
  rcases execStmt_letVar_disjoint hRef2 hDisjSum hAddEval with ⟨hLetSum, hRefSum⟩
  let dSum := { dSt2 with bindings := Denote.bindValue dSt2.bindings sumVar (a.add b).val }
  have hLetSum' : Denote.execStmt oracle fields dSt2 (.letVar sumVar (.add exprA exprB)) =
      .continue dSum := hLetSum
  have hNorm0 : Denote.evalExpr oracle fields dSum (.literal 0) = some (Word.zero).val := rfl
  rcases execStmt_letVar_disjoint hRefSum hDisjDest hNorm0 with ⟨hLetDest, hRefDest⟩
  let dDest := { dSum with bindings := Denote.bindValue dSum.bindings dest 0 }
  have hLetDest' : Denote.execStmt oracle fields dSum (.letVar dest (.literal 0)) =
      .continue dDest := hLetDest
  have hReadSum : Denote.evalExpr oracle fields dDest (.localVar sumVar) = some (a.add b).val := by
    change some (Denote.lookupValue (Denote.bindValue (Denote.bindValue dSt2.bindings sumVar (a.add b).val) dest 0) sumVar) = _
    rw [lookupValue_bindValue_other _ _ hNeVars, lookupValue_bindValue_same]
  have hExtEval := clean_intN_narrow_evalExpr hPos hLt256 hReadSum
  have hEqExt := evalExpr_eq_nat hReadSum hExtEval
  by_cases hFits : signedIntFits bits ((a.toInt256 : Int) + (b.toInt256 : Int)) = true
  · rw [if_pos hFits]
    dsimp only
    have hCleanEq : a.add b = (SolType.intN bits).clean (a.add b) :=
      (narrow_intN_clean_eq_iff_fits hPos hLt256 hMod8 (a.add b)).mpr (by rwa [hAddToInt])
    have hEq1 : Denote.evalExpr oracle fields dDest
        (.eq (.localVar sumVar) (.signextend (.literal (bits / 8 - 1)) (.localVar sumVar))) =
        some 1 := by
      rw [hEqExt, ← hCleanEq, decide_eq_true rfl]; rfl
    rw [← hCleanEq]
    rw [execStmtList_cons, hLetSum']; dsimp only
    rw [execStmtList_cons, hLetDest']; dsimp only
    rw [execStmtList_singleton, execStmt_ite_true _ _ hEq1 (by decide)]
    exact execStmt_assignVar_disjoint hRefDest hDisjDest hReadSum
  · rw [if_neg hFits]
    dsimp only
    have hNeWord : a.add b ≠ (SolType.intN bits).clean (a.add b) :=
      fun hEq => hFits (by
        rw [← hAddToInt]
        exact (narrow_intN_clean_eq_iff_fits hPos hLt256 hMod8 (a.add b)).mp hEq)
    have hNeVal : (a.add b).val ≠ ((SolType.intN bits).clean (a.add b)).val :=
      fun hv => hNeWord (Fin.ext hv)
    have hEq0 : Denote.evalExpr oracle fields dDest
        (.eq (.localVar sumVar) (.signextend (.literal (bits / 8 - 1)) (.localVar sumVar))) =
        some 0 := by
      rw [hEqExt, decide_eq_false hNeVal]; rfl
    rw [execStmtList_cons, hLetSum']; dsimp only
    rw [execStmtList_cons, hLetDest']; dsimp only
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0, execStmtList_singleton]
    exact hPanic oracle fields dDest

/-- Checked narrow `intN` (`0 < bits < 256`, `bits % 8 = 0`) subtraction (`Import.lean` lines 6124–6130):
    `letVar diffVar (sub a b); letVar dest 0; ite (eq diffVar (signextend (bits/8 - 1) diffVar)) [assignVar dest diffVar] [panicStmt]`. -/
theorem checkedSub_intN_narrow_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {diffVar dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLt256 : bits < 256) (hMod8 : bits % 8 = 0)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisjDiff : localMap.disjointTarget diffVar)
    (hDisjDest : localMap.disjointTarget dest)
    (hNeVars : diffVar ≠ dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    let diffE := Expr.localVar diffVar
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .sub (.intN bits) true sA sB)
      (preA ++ preB ++
        [ .letVar diffVar (.sub exprA exprB)
        , .letVar dest (.literal 0)
        , .ite (.eq diffE (.signextend (.literal (bits / 8 - 1)) diffE))
            [.assignVar dest diffE] [panicStmt] ])
      (.localVar dest) := by
  dsimp only
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have hLe256 : bits ≤ 256 := Nat.le_of_lt hLt256
  have haRange := inRange_clean_intN hPos hLe256 hMod8 wA
  have hbRange := inRange_clean_intN hPos hLe256 hMod8 wB
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedSub,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.intN bits).clean wA = a at *
  generalize _hb : (SolType.intN bits).clean wB = b at *
  have haFits : signedIntFits bits (a.toInt256 : Int) = true :=
    (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 a).mp haRange
  have hbFits : signedIntFits bits (b.toInt256 : Int) = true :=
    (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 b).mp hbRange
  have hDiffFits256 : signedIntFits 256 ((a.toInt256 : Int) - (b.toInt256 : Int)) = true := by
    have hHalfLe : 2 ^ (bits - 1) + 2 ^ (bits - 1) ≤ 2 ^ 255 := by
      have hSucc : (bits - 1) + 1 ≤ 255 := by omega
      calc
        2 ^ (bits - 1) + 2 ^ (bits - 1) = 2 ^ ((bits - 1) + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hSucc
    simp only [signedIntFits, signedMinInt, signedMaxInt, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at haFits hbFits ⊢
    omega
  have hSubToInt : ((a.sub b).toInt256 : Int) = (a.toInt256 : Int) - (b.toInt256 : Int) :=
    toInt256_eq_of_emod_256 hDiffFits256 (word_sub_emod_256 a b)
  have hSubEval := evalExpr_sub_word hEA hEB
  rcases execStmt_letVar_disjoint hRef2 hDisjDiff hSubEval with ⟨hLetDiff, hRefDiff⟩
  let dDiff := { dSt2 with bindings := Denote.bindValue dSt2.bindings diffVar (a.sub b).val }
  have hLetDiff' : Denote.execStmt oracle fields dSt2 (.letVar diffVar (.sub exprA exprB)) =
      .continue dDiff := hLetDiff
  have hNorm0 : Denote.evalExpr oracle fields dDiff (.literal 0) = some (Word.zero).val := rfl
  rcases execStmt_letVar_disjoint hRefDiff hDisjDest hNorm0 with ⟨hLetDest, hRefDest⟩
  let dDest := { dDiff with bindings := Denote.bindValue dDiff.bindings dest 0 }
  have hLetDest' : Denote.execStmt oracle fields dDiff (.letVar dest (.literal 0)) =
      .continue dDest := hLetDest
  have hReadDiff : Denote.evalExpr oracle fields dDest (.localVar diffVar) = some (a.sub b).val := by
    change some (Denote.lookupValue (Denote.bindValue (Denote.bindValue dSt2.bindings diffVar (a.sub b).val) dest 0) diffVar) = _
    rw [lookupValue_bindValue_other _ _ hNeVars, lookupValue_bindValue_same]
  have hExtEval := clean_intN_narrow_evalExpr hPos hLt256 hReadDiff
  have hEqExt := evalExpr_eq_nat hReadDiff hExtEval
  by_cases hFits : signedIntFits bits ((a.toInt256 : Int) - (b.toInt256 : Int)) = true
  · rw [if_pos hFits]
    dsimp only
    have hCleanEq : a.sub b = (SolType.intN bits).clean (a.sub b) :=
      (narrow_intN_clean_eq_iff_fits hPos hLt256 hMod8 (a.sub b)).mpr (by rwa [hSubToInt])
    have hEq1 : Denote.evalExpr oracle fields dDest
        (.eq (.localVar diffVar) (.signextend (.literal (bits / 8 - 1)) (.localVar diffVar))) =
        some 1 := by
      rw [hEqExt, ← hCleanEq, decide_eq_true rfl]; rfl
    rw [← hCleanEq]
    rw [execStmtList_cons, hLetDiff']; dsimp only
    rw [execStmtList_cons, hLetDest']; dsimp only
    rw [execStmtList_singleton, execStmt_ite_true _ _ hEq1 (by decide)]
    exact execStmt_assignVar_disjoint hRefDest hDisjDest hReadDiff
  · rw [if_neg hFits]
    dsimp only
    have hNeWord : a.sub b ≠ (SolType.intN bits).clean (a.sub b) :=
      fun hEq => hFits (by
        rw [← hSubToInt]
        exact (narrow_intN_clean_eq_iff_fits hPos hLt256 hMod8 (a.sub b)).mp hEq)
    have hNeVal : (a.sub b).val ≠ ((SolType.intN bits).clean (a.sub b)).val :=
      fun hv => hNeWord (Fin.ext hv)
    have hEq0 : Denote.evalExpr oracle fields dDest
        (.eq (.localVar diffVar) (.signextend (.literal (bits / 8 - 1)) (.localVar diffVar))) =
        some 0 := by
      rw [hEqExt, decide_eq_false hNeVal]; rfl
    rw [execStmtList_cons, hLetDiff']; dsimp only
    rw [execStmtList_cons, hLetDest']; dsimp only
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0, execStmtList_singleton]
    exact hPanic oracle fields dDest

/-- Unchecked `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`) addition (`add` + optional `signextend`). -/
theorem uncheckedAdd_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (_hMod8 : bits % 8 = 0)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .add (.intN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.add exprA exprB)
       else .add exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedAdd, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hAdd := evalExpr_add_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_intN_narrow_evalExpr hPos hLt hAdd
        · have hEq256 : bits = 256 := by omega
          subst hEq256
          simpa using hAdd)

/-- Unchecked `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`) subtraction (`sub` + optional `signextend`). -/
theorem uncheckedSub_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (_hMod8 : bits % 8 = 0)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .sub (.intN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub exprA exprB)
       else .sub exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedSub, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hSub := evalExpr_sub_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_intN_narrow_evalExpr hPos hLt hSub
        · have hEq256 : bits = 256 := by omega
          subst hEq256
          simpa using hSub)

/-- Unchecked `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`) multiplication (`mul` + optional `signextend`). -/
theorem uncheckedMul_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (_hMod8 : bits % 8 = 0)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mul (.intN bits) checked sA sB)
      (preA ++ preB)
      (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.mul exprA exprB)
       else .mul exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB sSt2 dSt2 hRef2 hVA hVB => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedMul, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hMul := evalExpr_mul_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_intN_narrow_evalExpr hPos hLt hMul
        · have hEq256 : bits = 256 := by omega
          subst hEq256
          simpa using hMul)

private theorem toInt256_eq_signedMinInt_iff {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (a : Word) :
    (a.toInt256 : Int) = signedMinInt bits ↔ a.val = 2 ^ 256 - 2 ^ (bits - 1) := by
  have ha : a.val < 2 ^ 256 := a.isLt
  have hHalfPos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
  have hHalfLe : 2 ^ (bits - 1) ≤ 2 ^ 255 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Word.toInt256_coe_eq]
  unfold signedMinInt wordModulus
  simp only [Int.ofNat_eq_natCast]
  by_cases h : a.val < 2 ^ 255
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

private theorem toInt256_eq_neg_one_iff (b : Word) :
    (b.toInt256 : Int) = -1 ↔ b.val = 2 ^ 256 - 1 := by
  have hb : b.val < 2 ^ 256 := b.isLt
  rw [Word.toInt256_coe_eq]
  unfold wordModulus
  simp only [Int.ofNat_eq_natCast]
  by_cases h : b.val < 2 ^ 255
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

private theorem sdiv_inRange_intN_of_not_min_neg_one
    {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    {a b : Word}
    (haRange : (SolType.intN bits).inRange a = true)
    (hbNz : b.val ≠ 0)
    (hNoOv : ¬ ((a.toInt256 : Int) = signedMinInt bits ∧ (b.toInt256 : Int) = -1)) :
    (SolType.intN bits).inRange (a.sdiv b) = true := by
  by_cases hEq256 : bits = 256
  · subst hEq256; simp
  · have hHalfLe255 : 2 ^ (bits - 1) ≤ 2 ^ 255 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have haFits := (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 a).mp haRange
    simp only [signedIntFits, signedMinInt, signedMaxInt, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at haFits
    have haMagBound : a.signedMagnitude ≤ 2 ^ (bits - 1) := by
      unfold Word.signedMagnitude wordModulus
      rw [Word.toInt256_coe_eq] at haFits
      unfold wordModulus at haFits
      simp only [Int.ofNat_eq_natCast] at haFits
      by_cases h : a.val < 2 ^ 255
      · rw [if_pos h] at haFits ⊢; omega
      · rw [if_neg h] at haFits ⊢; omega
    have hbMagPos : 0 < b.signedMagnitude := by
      unfold Word.signedMagnitude wordModulus
      have hb := b.isLt; unfold wordModulus at hb
      by_cases h : b.val < 2 ^ 255 <;> simp [h] <;> omega
    let qMag := a.signedMagnitude / b.signedMagnitude
    let neg := a.signedNegative != b.signedNegative
    have hSdiv : a.sdiv b = Word.ofSignedMagnitude neg qMag := by
      unfold Word.sdiv; simp [hbNz, qMag, neg]
    rw [hSdiv]
    apply inRange_intN_of_canon hPos hLe256 hMod8
    unfold Word.ofSignedMagnitude
    have hqLe : qMag ≤ 2 ^ (bits - 1) :=
      Nat.le_trans (Nat.div_le_self _ _) haMagBound
    have hqMod : qMag % wordModulus = qMag :=
      Nat.mod_eq_of_lt (by unfold wordModulus; omega)
    rw [hqMod]
    dsimp only
    cases hNeg : neg with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hqStrict : qMag < 2 ^ (bits - 1) := by
          by_cases hEqHalf : qMag = 2 ^ (bits - 1)
          · exfalso
            have haMagEq : a.signedMagnitude = 2 ^ (bits - 1) := by
              have := Nat.div_le_self a.signedMagnitude b.signedMagnitude
              omega
            have hbMag1 : b.signedMagnitude = 1 := by
              by_cases hbGe2 : 2 ≤ b.signedMagnitude
              · have hDivLt : a.signedMagnitude / b.signedMagnitude < a.signedMagnitude :=
                  Nat.div_lt_self (by rw [haMagEq]; exact Nat.two_pow_pos _) hbGe2
                dsimp [qMag] at hEqHalf
                omega
              · omega
            have haNegTrue : a.signedNegative = true := by
              unfold Word.signedNegative Word.signedMagnitude at *
              rw [Word.toInt256_coe_eq] at haFits
              unfold wordModulus at *
              simp only [Int.ofNat_eq_natCast] at haFits
              by_cases haS : a.val < 2 ^ 255
              · rw [if_pos haS] at haFits haMagEq; omega
              · exact decide_eq_true (Nat.le_of_not_lt haS)
            have hbNegTrue : b.signedNegative = true := by
              dsimp [neg] at hNeg
              rw [haNegTrue] at hNeg
              cases hbN : b.signedNegative
              · rw [hbN] at hNeg; cases hNeg
              · rfl
            have haMin : (a.toInt256 : Int) = signedMinInt bits := by
              rw [toInt256_eq_signedMinInt_iff hPos hLe256]
              unfold Word.signedNegative at haNegTrue
              simp only [decide_eq_true_eq] at haNegTrue
              unfold Word.signedMagnitude wordModulus at haMagEq
              rw [if_neg (Nat.not_lt_of_ge haNegTrue)] at haMagEq
              have haLt := a.isLt; unfold wordModulus at haLt
              omega
            have hbNeg1 : (b.toInt256 : Int) = -1 := by
              rw [toInt256_eq_neg_one_iff]
              unfold Word.signedNegative at hbNegTrue
              simp only [decide_eq_true_eq] at hbNegTrue
              unfold Word.signedMagnitude wordModulus at hbMag1
              rw [if_neg (Nat.not_lt_of_ge hbNegTrue)] at hbMag1
              have hbLt := b.isLt; unfold wordModulus at hbLt
              omega
            exact hNoOv ⟨haMin, hbNeg1⟩
          · omega
        left
        rw [Word.val_ofNatModulo, hqMod]
        exact hqStrict
    | true =>
        simp only [↓reduceIte]
        by_cases hq0 : qMag = 0
        · rw [if_pos hq0]
          left
          exact Nat.two_pow_pos (bits - 1)
        · rw [if_neg hq0]
          right
          have hSubLt : wordModulus - qMag < wordModulus := by unfold wordModulus; omega
          rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hSubLt]
          unfold wordModulus
          omega

private theorem smod_inRange_intN
    {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    {a b : Word}
    (haRange : (SolType.intN bits).inRange a = true)
    (hbNz : b.val ≠ 0) :
    (SolType.intN bits).inRange (a.smod b) = true := by
  by_cases hEq256 : bits = 256
  · subst hEq256; simp
  · have hHalfLe255 : 2 ^ (bits - 1) ≤ 2 ^ 255 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have haFits := (inRange_intN_iff_signedIntFits hPos hLe256 hMod8 a).mp haRange
    simp only [signedIntFits, signedMinInt, signedMaxInt, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at haFits
    let rMag := a.signedMagnitude % b.signedMagnitude
    have hrLeA : rMag ≤ a.signedMagnitude := Nat.mod_le _ _
    have hSmod : a.smod b = Word.ofSignedMagnitude a.signedNegative rMag := by
      unfold Word.smod; simp [hbNz, rMag]
    rw [hSmod]
    apply inRange_intN_of_canon hPos hLe256 hMod8
    unfold Word.ofSignedMagnitude
    cases haNeg : a.signedNegative with
    | false =>
        have haS : a.val < 2 ^ 255 := by
          unfold Word.signedNegative at haNeg
          simp only [decide_eq_false_iff_not] at haNeg; omega
        have haLtHalf : a.val < 2 ^ (bits - 1) := by
          rw [Word.toInt256_coe_eq, if_pos haS] at haFits
          simp only [Int.ofNat_eq_natCast] at haFits; omega
        have haMag : a.signedMagnitude = a.val := by unfold Word.signedMagnitude; simp [haS]
        have hrLt : rMag < 2 ^ (bits - 1) := by omega
        have hrMod : rMag % wordModulus = rMag := Nat.mod_eq_of_lt (by unfold wordModulus; omega)
        rw [hrMod]
        simp only [Bool.false_eq_true, ↓reduceIte]
        left
        rw [Word.val_ofNatModulo, hrMod]
        exact hrLt
    | true =>
        have haGe : 2 ^ 255 ≤ a.val := by
          unfold Word.signedNegative at haNeg
          simpa using haNeg
        have haMagLe : a.signedMagnitude ≤ 2 ^ (bits - 1) := by
          unfold Word.signedMagnitude wordModulus
          rw [if_neg (Nat.not_lt_of_ge haGe)]
          rw [Word.toInt256_coe_eq, if_neg (Nat.not_lt_of_ge haGe)] at haFits
          unfold wordModulus at haFits
          simp only [Int.ofNat_eq_natCast] at haFits
          have := a.isLt; unfold wordModulus at this
          omega
        have hrLeHalf : rMag ≤ 2 ^ (bits - 1) := Nat.le_trans hrLeA haMagLe
        have hrMod : rMag % wordModulus = rMag := Nat.mod_eq_of_lt (by unfold wordModulus; omega)
        rw [hrMod]
        simp only [↓reduceIte]
        by_cases hr0 : rMag = 0
        · rw [if_pos hr0]
          left
          exact Nat.two_pow_pos (bits - 1)
        · rw [if_neg hr0]
          right
          have hSubLt : wordModulus - rMag < wordModulus := by unfold wordModulus; omega
          rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hSubLt]
          unfold wordModulus
          omega

/-- Checked signed `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`) division:
    reverts with `Panic(0x12)` when `b = 0`, reverts with `Panic(0x11)` when
    `a = MIN_INT` (`2^256 - 2^(bits - 1)`) and `b = -1` (`2^256 - 1`), and otherwise
    assigns `sdiv a b` (which is already canonical in `intN bits`, needing no extra `signextend`). -/
theorem checkedDiv_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {divPanicStmt ovPanicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hDivPanic : IsPanicStmt 0x12 divPanicStmt := by simp)
    (hOvPanic : IsPanicStmt 0x11 ovPanicStmt := by simp) :
    let minVal := 2 ^ 256 - 2 ^ (bits - 1)
    let ok := Stmt.assignVar dest (.sdiv exprA exprB)
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .div (.intN bits) true sA sB)
      (preA ++ preB ++
        [.ite (.eq exprB (.literal 0))
          [divPanicStmt]
          [.ite (.eq exprA (.literal minVal))
            [.ite (.eq exprB (.literal (2 ^ 256 - 1))) [ovPanicStmt] [ok]]
            [ok]]])
      (.localVar dest) := by
  dsimp only
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have haRange : (SolType.intN bits).inRange ((SolType.intN bits).clean wA) = true :=
    inRange_clean_intN hPos hLe256 hMod8 wA
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureBinOp, checkedDiv,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.intN bits).clean wA = a at *
  generalize _hb : (SolType.intN bits).clean wB = b at *
  have hSdiv := evalExpr_sdiv_word hEA hEB
  have hMinLt : 2 ^ 256 - 2 ^ (bits - 1) < 2 ^ 256 := by
    have := Nat.two_pow_pos (bits - 1); omega
  have hEqB0 := evalExpr_eq_nat hEB (evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide))
  have hEqAMin := evalExpr_eq_nat hEA (evalExpr_literal_of_lt oracle fields dSt2 hMinLt)
  have hEqBNeg1 := evalExpr_eq_nat hEB
    (evalExpr_literal_of_lt oracle fields dSt2 (n := 2 ^ 256 - 1) (by decide))
  by_cases hb0 : b.val = 0
  · rw [if_pos hb0]
    dsimp only
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 1 := by
      rw [hEqB0, decide_eq_true hb0]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hEq1 (by decide), hDivPanic oracle fields dSt2]
  · rw [if_neg hb0]
    have hNotBadWidth : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
    have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 0 := by
      rw [hEqB0, decide_eq_false hb0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    by_cases haMin : a.val = 2 ^ 256 - 2 ^ (bits - 1)
    · have haMinInt : (a.toInt256 : Int) = signedMinInt bits :=
        (toInt256_eq_signedMinInt_iff hPos hLe256 a).mpr haMin
      have hEqMin1 : Denote.evalExpr oracle fields dSt2
          (.eq exprA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) = some 1 := by
        rw [hEqAMin, decide_eq_true haMin]; rfl
      rw [execStmtList_singleton, execStmt_ite_true _ _ hEqMin1 (by decide)]
      by_cases hbNeg1 : b.val = 2 ^ 256 - 1
      · have hbNeg1Int : (b.toInt256 : Int) = -1 := (toInt256_eq_neg_one_iff b).mpr hbNeg1
        have hOv : ¬ (0 < bits ∧ bits ≤ 256) ∨
            ((a.toInt256 : Int) = signedMinInt bits ∧ (b.toInt256 : Int) = -1) :=
          Or.inr ⟨haMinInt, hbNeg1Int⟩
        rw [if_pos hOv]
        dsimp only
        have hEqNeg1 : Denote.evalExpr oracle fields dSt2
            (.eq exprB (.literal (2 ^ 256 - 1))) = some 1 := by
          rw [hEqBNeg1, decide_eq_true hbNeg1]; rfl
        simp [execStmtList_cons, execStmt_ite_true _ _ hEqNeg1 (by decide),
          hOvPanic oracle fields dSt2]
      · have hbNotNeg1 : (b.toInt256 : Int) ≠ -1 :=
          fun h => hbNeg1 ((toInt256_eq_neg_one_iff b).mp h)
        have hNoOv : ¬ (¬ (0 < bits ∧ bits ≤ 256) ∨
            ((a.toInt256 : Int) = signedMinInt bits ∧ (b.toInt256 : Int) = -1)) := by
          rintro (hw | ⟨_, hb'⟩)
          · exact hNotBadWidth hw
          · exact hbNotNeg1 hb'
        rw [if_neg hNoOv]
        dsimp only
        have hCleanQ := SolType.clean_eq_self_of_inRange
          (sdiv_inRange_intN_of_not_min_neg_one hPos hLe256 hMod8 haRange hb0
            (fun h => hbNotNeg1 h.2))
        rw [hCleanQ]
        have hEqNeg0 : Denote.evalExpr oracle fields dSt2
            (.eq exprB (.literal (2 ^ 256 - 1))) = some 0 := by
          rw [hEqBNeg1, decide_eq_false hbNeg1]; rfl
        rw [execStmtList_singleton, execStmt_ite_false _ _ hEqNeg0]
        exact execStmt_assignVar_disjoint hRef2 hDisj hSdiv
    · have haNotMin : (a.toInt256 : Int) ≠ signedMinInt bits :=
        fun h => haMin ((toInt256_eq_signedMinInt_iff hPos hLe256 a).mp h)
      have hNoOv : ¬ (¬ (0 < bits ∧ bits ≤ 256) ∨
          ((a.toInt256 : Int) = signedMinInt bits ∧ (b.toInt256 : Int) = -1)) := by
        rintro (hw | ⟨ha', _⟩)
        · exact hNotBadWidth hw
        · exact haNotMin ha'
      rw [if_neg hNoOv]
      dsimp only
      have hCleanQ := SolType.clean_eq_self_of_inRange
        (sdiv_inRange_intN_of_not_min_neg_one hPos hLe256 hMod8 haRange hb0
          (fun h => haNotMin h.1))
      rw [hCleanQ]
      have hEqMin0 : Denote.evalExpr oracle fields dSt2
          (.eq exprA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) = some 0 := by
        rw [hEqAMin, decide_eq_false haMin]; rfl
      rw [execStmtList_singleton, execStmt_ite_false _ _ hEqMin0]
      exact execStmt_assignVar_disjoint hRef2 hDisj hSdiv

/-- Signed `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`) modulo (`Import.lean` lines 6425–6432):
    `ite (eq b 0) [panicStmt] [assignVar dest (smod a b)]` — holds in BOTH checked and
    unchecked mode, with NO outer `signextend` required even for narrow `intN`! -/
theorem checkedMod_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.intN bits).clean wB).val)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x12 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .mod (.intN bits) checked sA sB)
      (preA ++ preB ++
        [.ite (.eq exprB (.literal 0)) [panicStmt] [.assignVar dest (.smod exprA exprB)]])
      (.localVar dest) := by
  refine exprSliceRefines_binOp_ready (by decide) (by decide) hReady ?_
  intro wA wB sSt2 dSt2 hRef2 hVA hVB
  have haRange : (SolType.intN bits).inRange ((SolType.intN bits).clean wA) = true :=
    inRange_clean_intN hPos hLe256 hMod8 wA
  have hEA := hCleanA wA dSt2 hVA
  have hEB := hCleanB wB dSt2 hVB
  unfold evalPureBinOp checkedMod
  simp only [SolType.base]
  generalize _ha : (SolType.intN bits).clean wA = a at *
  generalize _hb : (SolType.intN bits).clean wB = b at *
  have hSmod := evalExpr_smod_word hEA hEB
  have hEqB0 := evalExpr_eq_nat hEB (evalExpr_literal_of_lt oracle fields dSt2 (n := 0) (by decide))
  have hWidthOk : ¬ ((checked && !sState.inUnchecked) = true ∧ ¬ (0 < bits ∧ bits ≤ 256)) :=
    fun h => h.2 ⟨hPos, hLe256⟩
  by_cases hb0 : b.val = 0
  · simp only [hb0, ↓reduceIte]
    have hEq1 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 1 := by
      rw [hEqB0, decide_eq_true hb0]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hEq1 (by decide), hPanic oracle fields dSt2]
  · simp only [hb0, hWidthOk, ↓reduceIte]
    have hCleanMod := SolType.clean_eq_self_of_inRange
      (smod_inRange_intN hPos hLe256 hMod8 haRange hb0)
    rw [hCleanMod]
    have hEq0 : Denote.evalExpr oracle fields dSt2 (.eq exprB (.literal 0)) = some 0 := by
      rw [hEqB0, decide_eq_false hb0]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    exact execStmt_assignVar_disjoint hRef2 hDisj hSmod

/-- Checked unary negation on `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`, `Import.lean` lines 4598–4608):
    reverts with `Panic(0x11)` on `MIN_INT` (`2^256 - 2^(bits - 1)`) and otherwise assigns
    `cleanVerityExpr (.intN bits) (.sub (.literal 0) exprA)`. -/
theorem checkedNeg_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprA : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (_hMod8 : bits % 8 = 0)
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val)
    (hChecked : sState.inUnchecked = false)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    let minVal := 2 ^ 256 - 2 ^ (bits - 1)
    let negExpr :=
      if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) exprA)
      else .sub (.literal 0) exprA
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp .neg (.intN bits) true sArg)
      (preArg ++ [.ite (.eq exprA (.literal minVal)) [panicStmt] [.assignVar dest negExpr]])
      (.localVar dest) := by
  dsimp only
  refine exprSliceRefines_unOp_ready hReady ?_
  intro wA sSt1 dSt1 hRef1 hVA
  have hEA := hCleanA wA dSt1 hVA
  simp only [hChecked, Bool.not_false, Bool.and_true, evalPureUnOp, checkedNeg,
    SolType.base, ↓reduceIte]
  generalize _ha : (SolType.intN bits).clean wA = a at *
  have hZeroEval : Denote.evalExpr oracle fields dSt1 (.literal 0) = some Word.zero.val := rfl
  have hSub := evalExpr_sub_word hZeroEval hEA
  have hNegEval : Denote.evalExpr oracle fields dSt1
      (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) exprA)
       else .sub (.literal 0) exprA) =
      some ((SolType.intN bits).clean (Word.zero.sub a)).val := by
    by_cases hLt : bits < 256
    · rw [if_pos hLt]
      exact clean_intN_narrow_evalExpr hPos hLt hSub
    · have hEq256 : bits = 256 := by omega
      subst hEq256
      simpa using hSub
  have hMinLt : 2 ^ 256 - 2 ^ (bits - 1) < 2 ^ 256 := by
    have := Nat.two_pow_pos (bits - 1); omega
  have hEqAMin := evalExpr_eq_nat hEA (evalExpr_literal_of_lt oracle fields dSt1 hMinLt)
  by_cases haMin : a.val = 2 ^ 256 - 2 ^ (bits - 1)
  · have hOv : ¬ (0 < bits ∧ bits ≤ 256) ∨ (a.toInt256 : Int) = signedMinInt bits :=
      Or.inr ((toInt256_eq_signedMinInt_iff hPos hLe256 a).mpr haMin)
    rw [if_pos hOv]
    dsimp only
    have hEq1 : Denote.evalExpr oracle fields dSt1
        (.eq exprA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) = some 1 := by
      rw [hEqAMin, decide_eq_true haMin]; rfl
    simp [execStmtList_cons, execStmt_ite_true _ _ hEq1 (by decide), hPanic oracle fields dSt1]
  · have haNotMin : (a.toInt256 : Int) ≠ signedMinInt bits :=
      fun h => haMin ((toInt256_eq_signedMinInt_iff hPos hLe256 a).mp h)
    have hNoOv : ¬ (¬ (0 < bits ∧ bits ≤ 256) ∨ (a.toInt256 : Int) = signedMinInt bits) := by
      rintro (hw | hm)
      · exact hw ⟨hPos, hLe256⟩
      · exact haNotMin hm
    rw [if_neg hNoOv]
    dsimp only
    have hEq0 : Denote.evalExpr oracle fields dSt1
        (.eq exprA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) = some 0 := by
      rw [hEqAMin, decide_eq_false haMin]; rfl
    rw [execStmtList_singleton, execStmt_ite_false _ _ hEq0]
    exact execStmt_assignVar_disjoint hRef1 hDisj hNegEval

/-- Unchecked unary negation on `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`): `sub 0 a` + optional `signextend`. -/
theorem uncheckedNeg_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprA : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (_hMod8 : bits % 8 = 0)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.intN bits).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp .neg (.intN bits) checked sArg)
      preArg
      (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) exprA)
       else .sub (.literal 0) exprA) := by
  simpa only [List.append_nil] using
    exprSliceRefines_unOp_ready (tailPre := []) hReady
      (fun wA sSt1 dSt1 hRef1 hVA => by
        rw [hUnchecked]
        simp only [evalPureUnOp, checkedNeg, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hZeroEval : Denote.evalExpr oracle fields dSt1 (.literal 0) = some Word.zero.val := rfl
        have hSub := evalExpr_sub_word hZeroEval (hCleanA wA dSt1 hVA)
        refine ⟨dSt1, rfl, hRef1, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_intN_narrow_evalExpr hPos hLt hSub
        · have hEq256 : bits = 256 := by omega
          subst hEq256
          simpa using hSub)

/-! ## 5. Bitwise, Shifts, Comparisons, Logical Short-Circuit, & Unary Ops -/

/-- Bitwise `AND` refinement across all `SolType`s (via `cleanVerityExpr`), plus mask-free
    corollary when `ty.clean` is preserved (such as cleaned `uintN`, `intN`, `bytesN`, `address`, `bool`!). -/
theorem bitAnd_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitAnd ty checked sA sB)
      (preA ++ preB)
      (cleanVerityExpr ty (.bitAnd exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        dsimp only [evalPureBinOp]
        exact ⟨dSt2, rfl, hRef2, cleanVerityExpr_evalExpr ty
          (evalExpr_bitAnd_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB))⟩)

/-- Mask-free bitwise `AND` refinement (`Import.lean` line 6234: `Expr.bitAnd exprA exprB`)
    for `uintN` (`0 < bits ≤ 256`): bitwise AND of two `< 2^bits` words is already `< 2^bits`! -/
theorem bitAnd_uintN_raw_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitAnd (.uintN bits) checked sA sB)
      (preA ++ preB)
      (.bitAnd exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        let a := (SolType.uintN bits).clean wA
        let b := (SolType.uintN bits).clean wB
        have haLt : a.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
        have hAndLt : (a.bitAnd b).val < 2 ^ bits := by
          change (a.val &&& b.val) % wordModulus < 2 ^ bits
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) Nat.and_le_left) haLt
        have hClean : (SolType.uintN bits).clean (a.bitAnd b) = a.bitAnd b :=
          SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hAndLt)
        simp only [evalPureBinOp]
        rw [hClean]
        exact ⟨dSt2, rfl, hRef2, evalExpr_bitAnd_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)⟩)

/-- Bitwise `OR` refinement across all `SolType`s. -/
theorem bitOr_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitOr ty checked sA sB)
      (preA ++ preB)
      (cleanVerityExpr ty (.bitOr exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        dsimp only [evalPureBinOp]
        exact ⟨dSt2, rfl, hRef2, cleanVerityExpr_evalExpr ty
          (evalExpr_bitOr_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB))⟩)

/-- Mask-free bitwise `OR` refinement (`Expr.bitOr exprA exprB`) for `uintN` (`0 < bits ≤ 256`). -/
theorem bitOr_uintN_raw_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitOr (.uintN bits) checked sA sB)
      (preA ++ preB)
      (.bitOr exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        let a := (SolType.uintN bits).clean wA
        let b := (SolType.uintN bits).clean wB
        have haLt : a.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
        have hbLt : b.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wB
        have hOrLt : (a.bitOr b).val < 2 ^ bits := by
          have hPowLe : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hLe256
          have hRawLt : a.val ||| b.val < 2 ^ bits := Nat.or_lt_two_pow haLt hbLt
          change (a.val ||| b.val) % 2 ^ 256 < 2 ^ bits
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hRawLt hPowLe)]
          exact hRawLt
        have hClean : (SolType.uintN bits).clean (a.bitOr b) = a.bitOr b :=
          SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hOrLt)
        simp only [evalPureBinOp]
        rw [hClean]
        exact ⟨dSt2, rfl, hRef2, evalExpr_bitOr_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)⟩)

/-- Bitwise `XOR` refinement across all `SolType`s. -/
theorem bitXor_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitXor ty checked sA sB)
      (preA ++ preB)
      (cleanVerityExpr ty (.bitXor exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        dsimp only [evalPureBinOp]
        exact ⟨dSt2, rfl, hRef2, cleanVerityExpr_evalExpr ty
          (evalExpr_bitXor_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB))⟩)

/-- Mask-free bitwise `XOR` refinement (`Expr.bitXor exprA exprB`) for `uintN` (`0 < bits ≤ 256`). -/
theorem bitXor_uintN_raw_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some ((SolType.uintN bits).clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .bitXor (.uintN bits) checked sA sB)
      (preA ++ preB)
      (.bitXor exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        let a := (SolType.uintN bits).clean wA
        let b := (SolType.uintN bits).clean wB
        have haLt : a.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wA
        have hbLt : b.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wB
        have hXorLt : (a.bitXor b).val < 2 ^ bits := by
          have hPowLe : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hLe256
          have hRawLt : a.val ^^^ b.val < 2 ^ bits := Nat.xor_lt_two_pow haLt hbLt
          change (a.val ^^^ b.val) % 2 ^ 256 < 2 ^ bits
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hRawLt hPowLe)]
          exact hRawLt
        have hClean : (SolType.uintN bits).clean (a.bitXor b) = a.bitXor b :=
          SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hXorLt)
        simp only [evalPureBinOp]
        rw [hClean]
        exact ⟨dSt2, rfl, hRef2, evalExpr_bitXor_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)⟩)

/-- Bitwise `NOT` (`~`) refinement across all `SolType`s (`Import.lean` line 4620 `viaIR`). -/
theorem bitNot_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprA : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp .bitNot ty checked sArg)
      preArg
      (cleanVerityExpr ty (.bitNot exprA)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_unOp_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        dsimp only [evalPureUnOp]
        exact ⟨dSt1, rfl, hRef1, cleanVerityExpr_evalExpr ty
          (evalExpr_bitNot_word (hCleanA wA dSt1 hVA))⟩)

/-- Logical `NOT` (`!`) refinement across all `SolType`s (`Expr.logicalNot exprA`). -/
theorem logNot_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprA : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp .logNot ty checked sArg)
      preArg
      (.logicalNot exprA) := by
  simpa only [List.append_nil] using
    exprSliceRefines_unOp_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hEA := hCleanA wA dSt1 hVA
        dsimp only [evalPureUnOp]
        refine ⟨dSt1, rfl, hRef1, ?_⟩
        by_cases hz : (ty.clean wA).val = 0
        · simp [Denote.evalExpr, hEA, hz]; rfl
        · have hBeq : ((ty.clean wA).val == 0) = false := beq_eq_false_iff_ne.mpr hz
          simp [Denote.evalExpr, hEA, hz, hBeq]; rfl)

/-- Logical `NOT` (`!`) on `SolType.bool` works directly on `vArg` WITHOUT pre-cleaning! -/
theorem logNot_bool_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {checked : Bool} {sArg : SolExpr} {preArg : List Stmt}
    {vArg : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.unOp .logNot .bool checked sArg)
      preArg
      (.logicalNot vArg) := by
  simpa only [List.append_nil] using
    exprSliceRefines_unOp_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hMod1 : 1 % wordModulus = 1 := by decide
        dsimp only [evalPureUnOp]
        refine ⟨dSt1, rfl, hRef1, ?_⟩
        unfold SolType.clean
        by_cases hz : wA.val = 0
        · simp [Denote.evalExpr, Denote.boolWord, hVA, hz, hMod1]
        · simp [Denote.evalExpr, Denote.boolWord, hVA, hz, hMod1])

/-- Left shift (`<<`) refinement across all `SolType`s (`Import.lean` lines 6194–6209:
    note Verity `Expr.shl` takes `(shift, value)`!). -/
theorem shl_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sVal sShift : SolExpr} {preVal preShift : List Stmt}
    {vVal vShift exprVal : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sVal sShift preVal preShift vVal vShift)
    (hCleanVal : ∀ wV dSt, Denote.evalExpr oracle fields dSt vVal = some wV.val →
      Denote.evalExpr oracle fields dSt exprVal = some (ty.clean wV).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .shl ty checked sVal sShift)
      (preVal ++ preShift)
      (cleanVerityExpr ty (.shl vShift exprVal)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wVal wShift _ dSt2 hRef2 hVV hVS => by
        dsimp only [evalPureBinOp]
        exact ⟨dSt2, rfl, hRef2, cleanVerityExpr_evalExpr ty
          (evalExpr_shl_word hVS (hCleanVal wVal dSt2 hVV))⟩)

/-- Unsigned logical right shift (`>>`) on `uintN` (`0 < bits ≤ 256`):
    `Expr.shr vShift exprVal` needs NO outer mask (`Import.lean` line 6220). -/
theorem shr_unsigned_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sVal sShift : SolExpr} {preVal preShift : List Stmt}
    {vVal vShift exprVal : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sVal sShift preVal preShift vVal vShift)
    (hCleanVal : ∀ wV dSt, Denote.evalExpr oracle fields dSt vVal = some wV.val →
      Denote.evalExpr oracle fields dSt exprVal = some ((SolType.uintN bits).clean wV).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .shr (.uintN bits) checked sVal sShift)
      (preVal ++ preShift)
      (.shr vShift exprVal) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wVal wShift _ dSt2 hRef2 hVV hVS => by
        let a := (SolType.uintN bits).clean wVal
        have haLt : a.val < 2 ^ bits := uintN_clean_val_lt hPos hLe256 wVal
        have hShrLt : (a.shiftRight wShift).val < 2 ^ bits := by
          unfold Word.shiftRight
          by_cases hs : wShift.val < 256
          · simp only [hs, ↓reduceIte]
            change (a.val >>> wShift.val) % wordModulus < 2 ^ bits
            have hShiftLe : (a.val >>> wShift.val) % wordModulus ≤ a.val := calc
              (a.val >>> wShift.val) % wordModulus ≤ a.val >>> wShift.val := Nat.mod_le _ _
              _ = a.val / 2 ^ wShift.val := Nat.shiftRight_eq_div_pow _ _
              _ ≤ a.val := Nat.div_le_self _ _
            exact Nat.lt_of_le_of_lt hShiftLe haLt
          · simp [hs, Nat.two_pow_pos bits]
        have hClean : (SolType.uintN bits).clean (a.shiftRight wShift) = a.shiftRight wShift :=
          SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hShrLt)
        simp only [evalPureBinOp, SolType.isSigned, Bool.false_eq_true, ↓reduceIte]
        rw [hClean]
        exact ⟨dSt2, rfl, hRef2, evalExpr_shr_word hVS (hCleanVal wVal dSt2 hVV)⟩)

/-- Unsigned logical right shift (`>>`) on general unsigned `ty` (`ty.isSigned = false`,
    including `bytesN` where `n < 32`, `Import.lean` line 6223). -/
theorem shr_unsigned_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sVal sShift : SolExpr} {preVal preShift : List Stmt}
    {vVal vShift exprVal : Compiler.CompilationModel.Expr}
    (hUnsigned : ty.isSigned = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sVal sShift preVal preShift vVal vShift)
    (hCleanVal : ∀ wV dSt, Denote.evalExpr oracle fields dSt vVal = some wV.val →
      Denote.evalExpr oracle fields dSt exprVal = some (ty.clean wV).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .shr ty checked sVal sShift)
      (preVal ++ preShift)
      (cleanVerityExpr ty (.shr vShift exprVal)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wVal wShift _ dSt2 hRef2 hVV hVS => by
        simp only [evalPureBinOp, hUnsigned, Bool.false_eq_true, ↓reduceIte]
        exact ⟨dSt2, rfl, hRef2, cleanVerityExpr_evalExpr ty
          (evalExpr_shr_word hVS (hCleanVal wVal dSt2 hVV))⟩)

private theorem sar_inRange_intN {bits : Nat} (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hMod8 : bits % 8 = 0) {a shift : Word}
    (haRange : (SolType.intN bits).inRange a = true) :
    (SolType.intN bits).inRange (a.shiftArithmeticRight shift) = true := by
  by_cases hEq256 : bits = 256
  · subst hEq256; simp
  · have hHalfLe255 : 2 ^ (bits - 1) ≤ 2 ^ 255 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    unfold SolType.inRange Denote.signedWordCanonical at haRange
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at haRange
    rcases haRange with ⟨_, haCanon⟩
    apply inRange_intN_of_canon hPos hLe256 hMod8
    unfold Word.shiftArithmeticRight wordModulus
    rcases haCanon with haNonneg | haNeg
    · have haLt255 : a.val < 2 ^ 255 := Nat.lt_of_lt_of_le haNonneg hHalfLe255
      by_cases hs : shift.val < 256
      · simp only [hs, haLt255, ↓reduceIte]
        left
        have hDivLt : a.val / 2 ^ shift.val < 2 ^ (bits - 1) :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haNonneg
        rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt (by unfold wordModulus; omega)]
        exact hDivLt
      · simp only [hs, haLt255, ↓reduceIte]
        left
        exact Nat.two_pow_pos (bits - 1)
    · have haGe255 : 2 ^ 255 ≤ a.val := by omega
      have haNotLt255 : ¬ (a.val < 2 ^ 255) := Nat.not_lt_of_ge haGe255
      have haLt256 : a.val < 2 ^ 256 := a.isLt
      by_cases hs : shift.val < 256
      · simp only [hs, haNotLt255, ↓reduceIte]
        right
        have hCompLt : 2 ^ 256 - 1 - a.val < 2 ^ (bits - 1) := by omega
        have hDivLt : (2 ^ 256 - 1 - a.val) / 2 ^ shift.val < 2 ^ (bits - 1) :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hCompLt
        generalize (2 ^ 256 - 1 - a.val) / 2 ^ shift.val = q at hDivLt ⊢
        have hSubLt256 : 2 ^ 256 - 1 - q < wordModulus :=
          show 2 ^ 256 - 1 - q < 2 ^ 256 by omega
        rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hSubLt256]
        omega
      · simp only [hs, haNotLt255, ↓reduceIte]
        right
        change 2 ^ 256 - 2 ^ (bits - 1) ≤ 2 ^ 256 - 1
        have := Nat.two_pow_pos (bits - 1)
        omega

/-- Signed arithmetic right shift (`>>` / `sar`) on `intN` (`0 < bits ≤ 256`, `bits % 8 = 0`):
    `Expr.sar vShift exprVal` needs NO outer `signextend` (`Import.lean` line 6218)! -/
theorem sar_signed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sVal sShift : SolExpr} {preVal preShift : List Stmt}
    {vVal vShift exprVal : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hMod8 : bits % 8 = 0)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sVal sShift preVal preShift vVal vShift)
    (hCleanVal : ∀ wV dSt, Denote.evalExpr oracle fields dSt vVal = some wV.val →
      Denote.evalExpr oracle fields dSt exprVal = some ((SolType.intN bits).clean wV).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .shr (.intN bits) checked sVal sShift)
      (preVal ++ preShift)
      (.sar vShift exprVal) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wVal wShift _ dSt2 hRef2 hVV hVS => by
        let a := (SolType.intN bits).clean wVal
        have haRange := inRange_clean_intN hPos hLe256 hMod8 wVal
        have hClean := SolType.clean_eq_self_of_inRange
          (sar_inRange_intN hPos hLe256 hMod8 (shift := wShift) haRange)
        simp only [evalPureBinOp, SolType.isSigned, ↓reduceIte]
        rw [hClean]
        exact ⟨dSt2, rfl, hRef2, evalExpr_sar_word hVS (hCleanVal wVal dSt2 hVV)⟩)

/-- Equality (`==`) refinement across all `SolType`s (`Expr.eq exprA exprB`). -/
theorem eq_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .eq ty checked sA sB)
      (preA ++ preB)
      (.eq exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        have hEA := hCleanA wA dSt2 hVA
        have hEB := hCleanB wB dSt2 hVB
        dsimp only [evalPureBinOp]
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        simp [Denote.evalExpr, hEA, hEB, Word.word_eq_eq_decide])

/-- Inequality (`!=`) refinement across all `SolType`s (`Expr.logicalNot (.eq exprA exprB)`). -/
theorem neq_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .neq ty checked sA sB)
      (preA ++ preB)
      (.logicalNot (.eq exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        have hEA := hCleanA wA dSt2 hVA
        have hEB := hCleanB wB dSt2 hVB
        dsimp only [evalPureBinOp]
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        simp only [bne, Denote.evalExpr, hEA, hEB,
          Word.word_eq_eq_decide, wordOfBool_val]
        by_cases h : (ty.clean wA).val = (ty.clean wB).val <;> simp [Denote.boolWord, h])

/-- Unsigned `<` refinement (`ty.isSigned = false` ↔ `Expr.lt exprA exprB`). -/
theorem lt_unsigned_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hUnsigned : ty.isSigned = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .lt ty checked sA sB)
      (preA ++ preB)
      (.lt exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp [evalPureBinOp, hUnsigned, hRef2, Denote.evalExpr,
          hCleanA wA dSt2 hVA, hCleanB wB dSt2 hVB])

/-- Unsigned `<=` refinement (`ty.isSigned = false` ↔ `Expr.le exprA exprB`). -/
theorem le_unsigned_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hUnsigned : ty.isSigned = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .le ty checked sA sB)
      (preA ++ preB)
      (.le exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp [evalPureBinOp, hUnsigned, hRef2, Denote.evalExpr,
          hCleanA wA dSt2 hVA, hCleanB wB dSt2 hVB])

/-- Unsigned `>` refinement (`ty.isSigned = false` ↔ `Expr.gt exprA exprB`). -/
theorem gt_unsigned_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hUnsigned : ty.isSigned = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .gt ty checked sA sB)
      (preA ++ preB)
      (.gt exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp [evalPureBinOp, hUnsigned, hRef2, Denote.evalExpr,
          hCleanA wA dSt2 hVA, hCleanB wB dSt2 hVB])

/-- Unsigned `>=` refinement (`ty.isSigned = false` ↔ `Expr.ge exprA exprB`). -/
theorem ge_unsigned_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hUnsigned : ty.isSigned = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .ge ty checked sA sB)
      (preA ++ preB)
      (.ge exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp [evalPureBinOp, hUnsigned, hRef2, Denote.evalExpr,
          hCleanA wA dSt2 hVA, hCleanB wB dSt2 hVB])

/-- Signed `<` refinement (`ty.isSigned = true` ↔ `Expr.slt exprA exprB`). -/
theorem lt_signed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hSigned : ty.isSigned = true)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .lt ty checked sA sB)
      (preA ++ preB)
      (.slt exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp only [evalPureBinOp, hSigned, ↓reduceIte, wordOfBool_val]
        exact ⟨dSt2, rfl, hRef2, evalExpr_slt_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)⟩)

/-- Signed `>` refinement (`ty.isSigned = true` ↔ `Expr.sgt exprA exprB`). -/
theorem gt_signed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hSigned : ty.isSigned = true)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .gt ty checked sA sB)
      (preA ++ preB)
      (.sgt exprA exprB) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        simp only [evalPureBinOp, hSigned, ↓reduceIte, wordOfBool_val]
        exact ⟨dSt2, rfl, hRef2, evalExpr_sgt_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)⟩)

/-- Signed `<=` refinement (`ty.isSigned = true` ↔ `Expr.logicalNot (.sgt exprA exprB)`,
    matching `Import.lean` lines 6259–6261). -/
theorem le_signed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hSigned : ty.isSigned = true)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .le ty checked sA sB)
      (preA ++ preB)
      (.logicalNot (.sgt exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        have hSgt := evalExpr_sgt_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        simp only [evalPureBinOp, hSigned, ↓reduceIte, wordOfBool_val]
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        change (do let value ← Denote.evalExpr oracle fields dSt2 (.sgt exprA exprB)
                   pure (Denote.boolWord (decide (value = 0)))) = _
        rw [hSgt]
        let za : Int := ((ty.clean wA).toInt256 : Int)
        let zb : Int := ((ty.clean wB).toInt256 : Int)
        change some (Denote.boolWord (decide (Denote.boolWord (decide (zb < za)) = 0))) =
          some (Denote.boolWord (decide (za ≤ zb)))
        by_cases h : za ≤ zb
        · have hNotLt : ¬ (zb < za) := Int.not_lt.mpr h
          simp [Denote.boolWord, h, hNotLt]
        · have hLt : zb < za := Int.lt_of_not_ge h
          simp [Denote.boolWord, h, hLt])

/-- Signed `>=` refinement (`ty.isSigned = true` ↔ `Expr.logicalNot (.slt exprA exprB)`,
    matching `Import.lean` lines 6265–6267). -/
theorem ge_signed_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {ty : SolType} {checked : Bool} {sA sB : SolExpr} {preA preB : List Stmt}
    {vA vB exprA exprB : Compiler.CompilationModel.Expr}
    (hSigned : ty.isSigned = true)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sA sB preA preB vA vB)
    (hCleanA : ∀ wA dSt, Denote.evalExpr oracle fields dSt vA = some wA.val →
      Denote.evalExpr oracle fields dSt exprA = some (ty.clean wA).val)
    (hCleanB : ∀ wB dSt, Denote.evalExpr oracle fields dSt vB = some wB.val →
      Denote.evalExpr oracle fields dSt exprB = some (ty.clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .ge ty checked sA sB)
      (preA ++ preB)
      (.logicalNot (.slt exprA exprB)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wA wB _ dSt2 hRef2 hVA hVB => by
        have hSlt := evalExpr_slt_word (hCleanA wA dSt2 hVA) (hCleanB wB dSt2 hVB)
        simp only [evalPureBinOp, hSigned, ↓reduceIte, wordOfBool_val]
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        change (do let value ← Denote.evalExpr oracle fields dSt2 (.slt exprA exprB)
                   pure (Denote.boolWord (decide (value = 0)))) = _
        rw [hSlt]
        let za : Int := ((ty.clean wA).toInt256 : Int)
        let zb : Int := ((ty.clean wB).toInt256 : Int)
        change some (Denote.boolWord (decide (Denote.boolWord (decide (za < zb)) = 0))) =
          some (Denote.boolWord (decide (zb ≤ za)))
        by_cases h : zb ≤ za
        · have hNotLt : ¬ (za < zb) := Int.not_lt.mpr h
          simp [Denote.boolWord, h, hNotLt]
        · have hLt : za < zb := Int.lt_of_not_ge h
          simp [Denote.boolWord, h, hLt])

/-! ## 6. Explicit Type Conversions (`evalCast`) -/

/-- Predicate capturing scalar cast pairs that do NOT shift `bytesN` alignment or guard `enumTy`. -/
def IsDirectCleanCast (fromTy toTy : SolType) : Bool :=
  match fromTy.base, toTy.base with
  | .bytesN _, .uintN _ => false
  | .bytesN _, .address => false
  | .uintN _, .bytesN _ => false
  | .address, .bytesN _ => false
  | _, .enumTy _ => false
  | _, _ => true

theorem evalCast_of_isDirectCleanCast {fromTy toTy : SolType} (w : Word)
    (hDirect : IsDirectCleanCast fromTy toTy = true) :
    evalCast fromTy toTy w = .ok (toTy.clean (fromTy.clean w)) := by
  unfold IsDirectCleanCast at hDirect
  unfold evalCast
  dsimp only
  cases hb1 : fromTy.base <;> cases hb2 : toTy.base <;> simp_all

/-- General scalar cast refinement (`uintN` ↔ `uintM` / `address` / `intN`, `intN` ↔ `intM`,
    `bytesN` ↔ `bytesM`, `bool` / `udvt`): `cleanVerityExpr toTy exprCleanIn`. -/
theorem cast_scalar_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {fromTy toTy : SolType} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hDirect : IsDirectCleanCast fromTy toTy = true)
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some (fromTy.clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast fromTy toTy sArg)
      preArg
      (cleanVerityExpr toTy exprCleanIn) := by
  simpa only [List.append_nil] using
    exprSliceRefines_cast_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        rw [evalCast_of_isDirectCleanCast wA hDirect]
        exact ⟨dSt1, rfl, hRef1, cleanVerityExpr_evalExpr toTy (hCleanIn wA dSt1 hVA)⟩)

theorem cast_uintN_to_uintM_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits₁ bits₂ : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.uintN bits₁).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.uintN bits₁) (.uintN bits₂) sArg)
      preArg
      (cleanVerityExpr (.uintN bits₂) exprCleanIn) :=
  cast_scalar_refines rfl hReady hCleanIn

theorem cast_uintN_to_address_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.uintN bits).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.uintN bits) .address sArg)
      preArg
      (.bitAnd exprCleanIn (.literal (2 ^ 160 - 1))) :=
  cast_scalar_refines rfl hReady hCleanIn

theorem cast_address_to_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some (SolType.address.clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast .address (.uintN bits) sArg)
      preArg
      (cleanVerityExpr (.uintN bits) exprCleanIn) :=
  cast_scalar_refines rfl hReady hCleanIn

theorem cast_uintN_to_intN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits₁ bits₂ : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.uintN bits₁).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.uintN bits₁) (.intN bits₂) sArg)
      preArg
      (cleanVerityExpr (.intN bits₂) exprCleanIn) :=
  cast_scalar_refines rfl hReady hCleanIn

theorem cast_intN_to_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits₁ bits₂ : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.intN bits₁).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.intN bits₁) (.uintN bits₂) sArg)
      preArg
      (cleanVerityExpr (.uintN bits₂) exprCleanIn) :=
  cast_scalar_refines rfl hReady hCleanIn

theorem cast_intN_to_intM_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits₁ bits₂ : Nat) {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.intN bits₁).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.intN bits₁) (.intN bits₂) sArg)
      preArg
      (cleanVerityExpr (.intN bits₂) exprCleanIn) :=
  cast_scalar_refines rfl hReady hCleanIn

/-- `bytesN` → `uintN` right-alignment cast (`shr (8 * (32 - n))` + `cleanVerityExpr`). -/
theorem cast_bytesN_to_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (n bits : Nat) (_hLe32 : n ≤ 32)
    {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.bytesN n).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.bytesN n) (.uintN bits) sArg)
      preArg
      (cleanVerityExpr (.uintN bits) (.shr (.literal (8 * (32 - n))) exprCleanIn)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_cast_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
        have hShiftEval : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
            some (Word.ofNatModulo (8 * (32 - n))).val := by
          simp [Denote.evalExpr, wordNormalize_eq_of_lt hShiftLt,
            Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
        have hShr := evalExpr_shr_word hShiftEval (hCleanIn wA dSt1 hVA)
        exact ⟨dSt1, rfl, hRef1, cleanVerityExpr_evalExpr (.uintN bits) hShr⟩)

/-- `bytesN` → `address` right-alignment cast (`shr (8 * (32 - n))` + `address` mask). -/
theorem cast_bytesN_to_address_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (n : Nat) (_hLe32 : n ≤ 32)
    {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.bytesN n).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.bytesN n) .address sArg)
      preArg
      (.bitAnd (.shr (.literal (8 * (32 - n))) exprCleanIn) (.literal (2 ^ 160 - 1))) := by
  simpa only [List.append_nil] using
    exprSliceRefines_cast_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
        have hShiftEval : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
            some (Word.ofNatModulo (8 * (32 - n))).val := by
          simp [Denote.evalExpr, wordNormalize_eq_of_lt hShiftLt,
            Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
        have hShr := evalExpr_shr_word hShiftEval (hCleanIn wA dSt1 hVA)
        exact ⟨dSt1, rfl, hRef1, clean_address_evalExpr hShr⟩)

/-- `uintN` → `bytesN` left-alignment cast (`shl (8 * (32 - n))` + `cleanVerityExpr`). -/
theorem cast_uintN_to_bytesN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (bits n : Nat) (_hLe32 : n ≤ 32)
    {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some ((SolType.uintN bits).clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast (.uintN bits) (.bytesN n) sArg)
      preArg
      (cleanVerityExpr (.bytesN n) (.shl (.literal (8 * (32 - n))) exprCleanIn)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_cast_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
        have hShiftEval : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
            some (Word.ofNatModulo (8 * (32 - n))).val := by
          simp [Denote.evalExpr, wordNormalize_eq_of_lt hShiftLt,
            Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
        have hShl := evalExpr_shl_word hShiftEval (hCleanIn wA dSt1 hVA)
        exact ⟨dSt1, rfl, hRef1, cleanVerityExpr_evalExpr (.bytesN n) hShl⟩)

/-- `address` → `bytesN` left-alignment cast (`shl (8 * (32 - n))` + `cleanVerityExpr`). -/
theorem cast_address_to_bytesN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    (n : Nat) (_hLe32 : n ≤ 32)
    {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some (SolType.address.clean wA).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast .address (.bytesN n) sArg)
      preArg
      (cleanVerityExpr (.bytesN n) (.shl (.literal (8 * (32 - n))) exprCleanIn)) := by
  simpa only [List.append_nil] using
    exprSliceRefines_cast_ready (tailPre := []) hReady
      (fun wA _ dSt1 hRef1 hVA => by
        have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
        have hShiftEval : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
            some (Word.ofNatModulo (8 * (32 - n))).val := by
          simp [Denote.evalExpr, wordNormalize_eq_of_lt hShiftLt,
            Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
        have hShl := evalExpr_shl_word hShiftEval (hCleanIn wA dSt1 hVA)
        exact ⟨dSt1, rfl, hRef1, cleanVerityExpr_evalExpr (.bytesN n) hShl⟩)

private theorem evalCast_to_enumTy {fromTy : SolType} {maxVal : Nat} (w : Word)
    (hNotBytes : ∀ n, fromTy.base ≠ .bytesN n) :
    evalCast fromTy (.enumTy maxVal) w =
      if (fromTy.clean w).val ≤ maxVal then .ok (fromTy.clean w)
      else .error (Denote.panicBytes 0x21) := by
  unfold evalCast
  dsimp only
  cases hb : fromTy.base with
  | bytesN n => exact False.elim (hNotBytes n hb)
  | _ => rfl

/-- `enumTy maxVal` cast refinement (`ite (lt arg (maxVal + 1)) [] [panicCode 0x21]`). -/
theorem cast_to_enumTy_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {fromTy : SolType} {maxVal : Nat} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    {panicStmt : Stmt}
    (hNotBytes : ∀ n, fromTy.base ≠ .bytesN n)
    (hMaxBound : maxVal + 1 < 2 ^ 256)
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some (fromTy.clean wA).val)
    (hPanic : IsPanicStmt 0x21 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast fromTy (.enumTy maxVal) sArg)
      (preArg ++ [.ite (.lt exprCleanIn (.literal (maxVal + 1))) [] [panicStmt]])
      exprCleanIn := by
  refine exprSliceRefines_cast_ready hReady ?_
  intro wA sSt1 dSt1 hRef1 hVA
  rw [evalCast_to_enumTy wA hNotBytes]
  have hEC := hCleanIn wA dSt1 hVA
  have hLtE := evalExpr_lt_nat hEC (evalExpr_literal_of_lt oracle fields dSt1 hMaxBound)
  by_cases hLe : (fromTy.clean wA).val ≤ maxVal
  · rw [if_pos hLe]
    have hLt : (fromTy.clean wA).val < maxVal + 1 := by omega
    have hCond1 : Denote.evalExpr oracle fields dSt1
        (.lt exprCleanIn (.literal (maxVal + 1))) = some 1 := by
      rw [hLtE, decide_eq_true hLt]; rfl
    simp only [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), execStmtList_nil]
    exact ⟨dSt1, rfl, hRef1, hEC⟩
  · rw [if_neg hLe]
    have hNotLt : ¬ ((fromTy.clean wA).val < maxVal + 1) := by omega
    have hCond0 : Denote.evalExpr oracle fields dSt1
        (.lt exprCleanIn (.literal (maxVal + 1))) = some 0 := by
      rw [hLtE, decide_eq_false hNotLt]; rfl
    simp [execStmtList_cons, execStmt_ite_false _ _ hCond0, hPanic oracle fields dSt1]

/-- `enumTy maxVal` cast refinement with `dest` temporary (`Import.lean` lines 6483–6485:
    `ite (lt arg (maxVal + 1)) [assignVar dest arg] [panicCode 0x21]`). -/
theorem cast_to_enumTy_dest_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {fromTy : SolType} {maxVal : Nat} {sArg : SolExpr} {preArg : List Stmt}
    {vArg exprCleanIn : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hNotBytes : ∀ n, fromTy.base ≠ .bytesN n)
    (hMaxBound : maxVal + 1 < 2 ^ 256)
    (hReady : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sArg preArg vArg)
    (hCleanIn : ∀ wA dSt, Denote.evalExpr oracle fields dSt vArg = some wA.val →
      Denote.evalExpr oracle fields dSt exprCleanIn = some (fromTy.clean wA).val)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x21 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.cast fromTy (.enumTy maxVal) sArg)
      (preArg ++ [.ite (.lt exprCleanIn (.literal (maxVal + 1)))
        [.assignVar dest exprCleanIn] [panicStmt]])
      (.localVar dest) := by
  refine exprSliceRefines_cast_ready hReady ?_
  intro wA sSt1 dSt1 hRef1 hVA
  rw [evalCast_to_enumTy wA hNotBytes]
  have hEC := hCleanIn wA dSt1 hVA
  have hLtE := evalExpr_lt_nat hEC (evalExpr_literal_of_lt oracle fields dSt1 hMaxBound)
  by_cases hLe : (fromTy.clean wA).val ≤ maxVal
  · rw [if_pos hLe]
    have hLt : (fromTy.clean wA).val < maxVal + 1 := by omega
    have hCond1 : Denote.evalExpr oracle fields dSt1
        (.lt exprCleanIn (.literal (maxVal + 1))) = some 1 := by
      rw [hLtE, decide_eq_true hLt]; rfl
    rw [execStmtList_singleton, execStmt_ite_true _ _ hCond1 (by decide)]
    exact execStmt_assignVar_disjoint hRef1 hDisj hEC
  · rw [if_neg hLe]
    have hNotLt : ¬ ((fromTy.clean wA).val < maxVal + 1) := by omega
    have hCond0 : Denote.evalExpr oracle fields dSt1
        (.lt exprCleanIn (.literal (maxVal + 1))) = some 0 := by
      rw [hLtE, decide_eq_false hNotLt]; rfl
    simp [execStmtList_cons, execStmt_ite_false _ _ hCond0, hPanic oracle fields dSt1]

/-! ## 7. Exponentiation (`checkedExp` / Unchecked `pow`) -/

/-- Unchecked `uintN` (`0 < bits ≤ 256`) exponentiation (`builtinExpName` + optional narrow mask,
    matching `Import.lean` lines 6180–6185). -/
theorem uncheckedExp_uintN_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {checked : Bool} {sBase sExp : SolExpr} {preBase preExp : List Stmt}
    {vBase vExp exprBase : Compiler.CompilationModel.Expr}
    (_hPos : 0 < bits) (_hLe256 : bits ≤ 256)
    (hUnchecked : (checked && !sState.inUnchecked) = false)
    (hReady : BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sBase sExp preBase preExp vBase vExp)
    (hCleanBase : ∀ wB dSt, Denote.evalExpr oracle fields dSt vBase = some wB.val →
      Denote.evalExpr oracle fields dSt exprBase = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) checked sBase sExp)
      (preBase ++ preExp)
      (if bits < 256 then
         .bitAnd (.externalCall builtinExpName [exprBase, vExp]) (.literal (2 ^ bits - 1))
       else
         .externalCall builtinExpName [exprBase, vExp]) := by
  simpa only [List.append_nil] using
    exprSliceRefines_binOp_ready (tailPre := []) (by decide) (by decide) hReady
      (fun wBase wExp _ dSt2 hRef2 hVB hVE => by
        rw [hUnchecked]
        simp only [evalPureBinOp, checkedExp, SolType.base, Bool.false_eq_true, ↓reduceIte]
        have hPow := evalExpr_builtinExp (hCleanBase wBase dSt2 hVB) hVE
        refine ⟨dSt2, rfl, hRef2, ?_⟩
        by_cases hLt : bits < 256
        · rw [if_pos hLt]
          exact clean_uintN_narrow_evalExpr hLt hPow
        · have hGe : 256 ≤ bits := Nat.le_of_not_lt hLt
          rw [if_neg hLt]
          simpa [SolType.clean, hGe] using hPow)

private theorem clean_uintN_one {bits : Nat} (hPos : 0 < bits) :
    ((SolType.uintN bits).clean (Word.ofNatModulo 1)).val = 1 := by
  by_cases hGe : 256 ≤ bits
  · have hMod1 : 1 % wordModulus = 1 := by decide
    simp [SolType.clean, hGe, hMod1]
  · have hLe256 : bits ≤ 256 := by omega
    have hOneLt : (Word.ofNatModulo 1).val < 2 ^ bits := by
      have hMod1 : (Word.ofNatModulo 1).val = 1 := by decide
      have : 2 ≤ 2 ^ bits := Nat.pow_le_pow_right (n := 2) (by decide) hPos
      omega
    have hClean : (SolType.uintN bits).clean (Word.ofNatModulo 1) = Word.ofNatModulo 1 :=
      SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hOneLt)
    rw [hClean]
    decide

/-- Checked `0 ** exp` (`Import.lean` line 6286: `expr := .eq vExp (.literal 0)`). -/
theorem checkedExp_uintN_zero_base_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sExp : SolExpr} {preExp : List Stmt}
    {vExp : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hChecked : sState.inUnchecked = false)
    (hExp : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sExp preExp vExp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true (.lit Word.zero (.uintN bits)) sExp)
      preExp
      (.eq vExp (.literal 0)) := by
  have hArg := hExp.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide), evalExprOne_lit]
  dsimp only
  cases hE : evalExprOne fuel c oracle assumed sState sExp with
  | ok wExp sSt1 =>
      rw [hE] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVE⟩
      have hUnchk := (hExp.meta_preserved wExp sSt1 hE).2
      rw [hUnchk, hChecked]
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      simp only [evalPureBinOp, checkedExp, SolType.base, SolType.clean_zero,
        Bool.not_false, Bool.and_true, ↓reduceIte, hNotBad]
      have hTriv : wExp.val = 0 ∨ Word.zero.val ≤ 1 := Or.inr (by decide)
      rw [if_pos hTriv]
      dsimp only
      refine ⟨dSt1, hExec1, hRef1, ?_⟩
      have hNorm0 : Denote.wordNormalize 0 = 0 := rfl
      by_cases hz : wExp.val = 0
      · have hPow0 : Word.zero.pow wExp = Word.ofNatModulo 1 := by
          unfold Word.pow; simp [hz]
        rw [hPow0, clean_uintN_one hPos]
        simp [Denote.evalExpr, Denote.boolWord, hVE, hNorm0, hz]
      · have hPowNz : Word.zero.pow wExp = Word.zero := by
          apply Fin.ext
          unfold Word.pow
          have h0Pow : 0 ^ wExp.val = 0 := Nat.zero_pow (Nat.pos_of_ne_zero hz)
          simp [h0Pow, Word.zero]
        rw [hPowNz, SolType.clean_zero]
        simp [Denote.evalExpr, Denote.boolWord, hVE, hNorm0, hz]
  | rev bytes cp =>
      rw [hE] at hArg
      exact hArg
  | outOfFuel =>
      rw [hE] at hArg
      exact hArg

/-- Checked `1 ** exp` (`Import.lean` line 6288: `expr := .literal 1`). -/
theorem checkedExp_uintN_one_base_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits : Nat} {sExp : SolExpr} {preExp : List Stmt}
    {vExp : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hChecked : sState.inUnchecked = false)
    (hExp : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sExp preExp vExp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true (.lit (Word.ofNatModulo 1) (.uintN bits)) sExp)
      preExp
      (.literal 1) := by
  have hArg := hExp.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide), evalExprOne_lit]
  dsimp only
  cases hE : evalExprOne fuel c oracle assumed sState sExp with
  | ok wExp sSt1 =>
      rw [hE] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨dSt1, hExec1, hRef1, _⟩
      have hUnchk := (hExp.meta_preserved wExp sSt1 hE).2
      rw [hUnchk, hChecked]
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      have hOneVal := clean_uintN_one hPos
      have hTriv : wExp.val = 0 ∨ ((SolType.uintN bits).clean (Word.ofNatModulo 1)).val ≤ 1 :=
        Or.inr (by omega)
      have hPow1 : ((SolType.uintN bits).clean (Word.ofNatModulo 1)).pow wExp =
          Word.ofNatModulo 1 := by
        unfold Word.pow
        rw [hOneVal, Nat.one_pow]
      simp only [evalPureBinOp, checkedExp, SolType.base, SolType.clean_idem,
        Bool.not_false, Bool.and_true, ↓reduceIte, hNotBad, hTriv, hPow1]
      refine ⟨dSt1, hExec1, hRef1, ?_⟩
      rw [clean_uintN_one hPos]
      rfl
  | rev bytes cp =>
      rw [hE] at hArg
      exact hArg
  | outOfFuel =>
      rw [hE] at hArg
      exact hArg

/-- Checked `base ** 0` (`Import.lean` line 6299: `expr := .literal 1`). -/
theorem checkedExp_uintN_zero_exp_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits expBits : Nat} {sBase : SolExpr} {preBase : List Stmt}
    {vBase : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hChecked : sState.inUnchecked = false)
    (hBase : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sBase preBase vBase) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true sBase (.lit Word.zero (.uintN expBits)))
      preBase
      (.literal 1) := by
  have hArg := hBase.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  cases hB : evalExprOne fuel c oracle assumed sState sBase with
  | ok wBase sSt1 =>
      rw [hB] at hArg
      dsimp only at hArg ⊢
      rw [evalExprOne_lit]
      dsimp only
      rcases hArg with ⟨dSt1, hExec1, hRef1, _⟩
      have hUnchk := (hBase.meta_preserved wBase sSt1 hB).2
      rw [hUnchk, hChecked]
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      have hPow0 : ((SolType.uintN bits).clean wBase).pow Word.zero = Word.ofNatModulo 1 := by
        unfold Word.pow; simp
      simp only [evalPureBinOp, checkedExp, SolType.base, SolType.clean_zero,
        Bool.not_false, Bool.and_true, ↓reduceIte, hNotBad, Word.val_zero, true_or, hPow0]
      refine ⟨dSt1, hExec1, hRef1, ?_⟩
      rw [clean_uintN_one hPos]
      rfl
  | rev bytes cp =>
      rw [hB] at hArg
      exact hArg
  | outOfFuel =>
      rw [hB] at hArg
      exact hArg

/-- Checked `base ** 1` (`Import.lean` line 6301: `expr := exprBase`). -/
theorem checkedExp_uintN_one_exp_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits expBits : Nat} {sBase : SolExpr} {preBase : List Stmt}
    {vBase exprBase : Compiler.CompilationModel.Expr}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256) (hExpPos : 0 < expBits)
    (hChecked : sState.inUnchecked = false)
    (hBase : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sBase preBase vBase)
    (hCleanBase : ∀ wB dSt, Denote.evalExpr oracle fields dSt vBase = some wB.val →
      Denote.evalExpr oracle fields dSt exprBase = some ((SolType.uintN bits).clean wB).val) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true sBase (.lit (Word.ofNatModulo 1) (.uintN expBits)))
      preBase
      exprBase := by
  have hArg := hBase.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  cases hB : evalExprOne fuel c oracle assumed sState sBase with
  | ok wBase sSt1 =>
      rw [hB] at hArg
      dsimp only at hArg ⊢
      rw [evalExprOne_lit]
      dsimp only
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVB⟩
      have hUnchk := (hBase.meta_preserved wBase sSt1 hB).2
      rw [hUnchk, hChecked]
      have haLt : ((SolType.uintN bits).clean wBase).val < 2 ^ bits :=
        uintN_clean_val_lt hPos hLe256 wBase
      have he1Val : ((SolType.uintN expBits).clean (Word.ofNatModulo 1)).val = 1 :=
        clean_uintN_one hExpPos
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      have hEB := hCleanBase wBase dSt1 hVB
      have hCleanA : (SolType.uintN bits).clean ((SolType.uintN bits).clean wBase) =
          (SolType.uintN bits).clean wBase := SolType.clean_idem _ _
      simp only [evalPureBinOp, checkedExp, SolType.base,
        Bool.not_false, Bool.and_true, ↓reduceIte, hNotBad]
      generalize _ha : (SolType.uintN bits).clean wBase = a at *
      generalize _he1 : (SolType.uintN expBits).clean (Word.ofNatModulo 1) = e1 at *
      have hPow1 : a.pow e1 = a := by
        apply Fin.ext
        unfold Word.pow
        rw [he1Val, Nat.pow_one, Word.val_ofNatModulo, Nat.mod_eq_of_lt a.isLt]
      by_cases hSmallA : e1.val = 0 ∨ a.val ≤ 1
      · rw [if_pos hSmallA]
        dsimp only
        rw [hPow1, hCleanA]
        exact ⟨dSt1, hExec1, hRef1, hEB⟩
      · rw [if_neg hSmallA]
        have haGe2 : 2 ≤ a.val := by omega
        have hBitsGt1 : 1 < bits := by
          by_cases hb1 : bits ≤ 1
          · have hEq1 : bits = 1 := by omega
            subst hEq1; omega
          · omega
        have hFits : e1.val < bits ∧ a.val ^ e1.val < 2 ^ bits := by
          rw [he1Val, Nat.pow_one]
          exact ⟨hBitsGt1, haLt⟩
        rw [if_pos hFits]
        dsimp only
        rw [hPow1, hCleanA]
        exact ⟨dSt1, hExec1, hRef1, hEB⟩
  | rev bytes cp =>
      rw [hB] at hArg
      exact hArg
  | outOfFuel =>
      rw [hB] at hArg
      exact hArg

/-- Pure structural computation of `Import.lean`'s `maxSafeExponent base bits`:
    largest exponent `e < bits` with `base ^ e < 2 ^ bits` (for `2 ≤ base` and `0 < bits`). -/
def solMaxSafeExponentAux (base limit : Nat) : Nat → Nat → Nat → Nat
  | 0, _, exp => exp
  | steps + 1, acc, exp =>
      if acc * base < limit then
        solMaxSafeExponentAux base limit steps (acc * base) (exp + 1)
      else
        exp

def solMaxSafeExponent (base bits : Nat) : Nat :=
  solMaxSafeExponentAux base (2 ^ bits) bits 1 0

private theorem solMaxSafeExponentAux_bounds
    {base limit : Nat} (hBase : 2 ≤ base) :
    ∀ (steps acc exp : Nat),
      acc = base ^ exp →
      acc < limit →
      limit ≤ acc * base ^ (steps + 1) →
      let m := solMaxSafeExponentAux base limit steps acc exp
      base ^ m < limit ∧ limit ≤ base ^ (m + 1)
  | 0, _, exp, rfl, hLt, hGe => by
      dsimp [solMaxSafeExponentAux]
      rw [Nat.pow_one] at hGe
      rw [Nat.pow_succ]
      exact ⟨hLt, hGe⟩
  | steps + 1, _, exp, rfl, hLt, hGe => by
      dsimp [solMaxSafeExponentAux]
      by_cases hNext : base ^ exp * base < limit
      · rw [if_pos hNext]
        refine solMaxSafeExponentAux_bounds hBase steps (base ^ exp * base) (exp + 1)
          (Nat.pow_succ base exp).symm hNext ?_
        rw [Nat.mul_assoc, ← Nat.pow_succ']
        exact hGe
      · rw [if_neg hNext]
        rw [Nat.pow_succ]
        exact ⟨hLt, Nat.le_of_not_lt hNext⟩

/-- Exact iff characterization of `solMaxSafeExponent base bits` (`2 ≤ base`, `0 < bits`):
    `e ≤ solMaxSafeExponent base bits ↔ (e < bits ∧ base ^ e < 2 ^ bits)`. -/
theorem solMaxSafeExponent_spec {base bits : Nat} (hBase : 2 ≤ base) (hPos : 0 < bits) :
    ∀ e : Nat,
      e ≤ solMaxSafeExponent base bits ↔ (e < bits ∧ base ^ e < 2 ^ bits) := by
  have h1Lt : 1 < 2 ^ bits := Nat.one_lt_two_pow (Nat.ne_of_gt hPos)
  have hTop : 2 ^ bits ≤ 1 * base ^ (bits + 1) := by
    rw [Nat.one_mul]
    calc
      2 ^ bits ≤ 2 ^ (bits + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      _ ≤ base ^ (bits + 1) := Nat.pow_le_pow_left hBase _
  rcases solMaxSafeExponentAux_bounds hBase bits 1 0 rfl h1Lt hTop with ⟨hPowM, hPowSucc⟩
  change base ^ solMaxSafeExponent base bits < 2 ^ bits at hPowM
  change 2 ^ bits ≤ base ^ (solMaxSafeExponent base bits + 1) at hPowSucc
  intro e
  constructor
  · intro hLe
    have hPowLe : base ^ e ≤ base ^ solMaxSafeExponent base bits :=
      Nat.pow_le_pow_right (by omega) hLe
    have hPowLt : base ^ e < 2 ^ bits := Nat.lt_of_le_of_lt hPowLe hPowM
    have heLtBits : e < bits := by
      by_cases hGe : bits ≤ e
      · exfalso
        have h2Pow : 2 ^ bits ≤ base ^ e := calc
          2 ^ bits ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hGe
          _ ≤ base ^ e := Nat.pow_le_pow_left hBase e
        omega
      · omega
    exact ⟨heLtBits, hPowLt⟩
  · rintro ⟨_, hPowLt⟩
    by_cases hLe : e ≤ solMaxSafeExponent base bits
    · exact hLe
    · exfalso
      have hSuccLe : solMaxSafeExponent base bits + 1 ≤ e := by omega
      have hGe : 2 ^ bits ≤ base ^ e :=
        Nat.le_trans hPowSucc (Nat.pow_le_pow_right (by omega) hSuccLe)
      omega

/-- Checked constant-base exponentiation `base ** exp` (`2 ≤ base < 2 ^ bits`, `Import.lean` lines 6290–6294):
    `ite (lt maxExp exp) [panicStmt] [assignVar dest (externalCall builtinExpName [base, exp])]`,
    parameterized by any `maxExp` satisfying `∀ e, e ≤ maxExp ↔ (e < bits ∧ base ^ e < 2 ^ bits)`
    (instantiated immediately by `solMaxSafeExponent_spec`). -/
theorem checkedExp_uintN_const_base_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits maxExp : Nat} {baseWord : Word} {sExp : SolExpr} {preExp : List Stmt}
    {vExp : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hBaseGe2 : 2 ≤ baseWord.val) (hBaseLt : baseWord.val < 2 ^ bits)
    (hMaxSpec : ∀ e : Nat, e ≤ maxExp ↔ (e < bits ∧ baseWord.val ^ e < 2 ^ bits))
    (hChecked : sState.inUnchecked = false)
    (hExp : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sExp preExp vExp)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true (.lit baseWord (.uintN bits)) sExp)
      (preExp ++
        [.ite (.lt (.literal maxExp) vExp)
          [panicStmt]
          [.assignVar dest (.externalCall builtinExpName [.literal baseWord.val, vExp])]])
      (.localVar dest) := by
  have hCleanBase : (SolType.uintN bits).clean baseWord = baseWord :=
    SolType.clean_eq_self_of_inRange (inRange_uintN_of_lt hPos hLe256 hBaseLt)
  have hMaxLtBits : maxExp < bits := ((hMaxSpec maxExp).mp (Nat.le_refl _)).1
  have hMaxLt256 : maxExp < 2 ^ 256 := by omega
  have hArg := hExp.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide), evalExprOne_lit]
  dsimp only
  cases hE : evalExprOne fuel c oracle assumed sState sExp with
  | ok wExp sSt1 =>
      rw [hE] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVE⟩
      rcases hExp.meta_preserved wExp sSt1 hE with ⟨hAddr1, hUnchk1⟩
      rw [hUnchk1, hChecked]
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      simp only [evalPureBinOp, checkedExp, SolType.base, hCleanBase,
        Bool.not_false, Bool.and_true, ↓reduceIte, hNotBad]
      have hBaseEval := evalExpr_literal_of_lt oracle fields dSt1 baseWord.isLt
      have hPowEval := evalExpr_builtinExp hBaseEval hVE
      have hLtMax := evalExpr_lt_nat (evalExpr_literal_of_lt oracle fields dSt1 hMaxLt256) hVE
      by_cases hLeMax : wExp.val ≤ maxExp
      · rcases (hMaxSpec wExp.val).mp hLeMax with ⟨heLtBits, hPowLtBits⟩
        have hPowLt256 : baseWord.val ^ wExp.val < 2 ^ 256 :=
          Nat.lt_of_lt_of_le hPowLtBits (Nat.pow_le_pow_right (by decide) hLe256)
        have hPowVal : (baseWord.pow wExp).val = baseWord.val ^ wExp.val :=
          Nat.mod_eq_of_lt hPowLt256
        have hCleanPow : (SolType.uintN bits).clean (baseWord.pow wExp) = baseWord.pow wExp :=
          SolType.clean_eq_self_of_inRange
            (inRange_uintN_of_lt hPos hLe256 (by rw [hPowVal]; exact hPowLtBits))
        have hNotGt : ¬ (maxExp < wExp.val) := Nat.not_lt_of_ge hLeMax
        have hCond0 : Denote.evalExpr oracle fields dSt1 (.lt (.literal maxExp) vExp) = some 0 := by
          rw [hLtMax, decide_eq_false hNotGt]; rfl
        by_cases hTriv : wExp.val = 0 ∨ baseWord.val ≤ 1
        · rw [if_pos hTriv]
          dsimp only
          rw [hCleanPow]
          rcases execStmt_assignVar_disjoint hRef1 hDisj hPowEval with ⟨dSt2, hAssign, hRef2, hOut⟩
          refine ⟨dSt2, ?_, hRef2, hOut⟩
          rw [execStmtList_append, hExec1]; dsimp only
          rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
          exact hAssign
        · rw [if_neg hTriv, if_pos ⟨heLtBits, hPowLtBits⟩]
          dsimp only
          rw [hCleanPow]
          rcases execStmt_assignVar_disjoint hRef1 hDisj hPowEval with ⟨dSt2, hAssign, hRef2, hOut⟩
          refine ⟨dSt2, ?_, hRef2, hOut⟩
          rw [execStmtList_append, hExec1]; dsimp only
          rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
          exact hAssign
      · have hGt : maxExp < wExp.val := Nat.lt_of_not_ge hLeMax
        have hNotTriv : ¬ (wExp.val = 0 ∨ baseWord.val ≤ 1) := by omega
        have hNotFits : ¬ (wExp.val < bits ∧ baseWord.val ^ wExp.val < 2 ^ bits) :=
          fun hf => hLeMax ((hMaxSpec wExp.val).mpr hf)
        rw [if_neg hNotTriv, if_neg hNotFits]
        dsimp only
        have hCond1 : Denote.evalExpr oracle fields dSt1 (.lt (.literal maxExp) vExp) = some 1 := by
          rw [hLtMax, decide_eq_true hGt]; rfl
        refine ⟨?_, snapshotMatchesWorld_of_refines hRef1 hAddr1⟩
        rw [execStmtList_append, hExec1]
        simp [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), hPanic oracle fields dSt1]
  | rev bytes cp =>
      rw [hE] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨hExec1, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [execStmtList_append, hExec1]
  | outOfFuel =>
      rw [hE] at hArg
      exact hArg

/-- Pure structural computation of `maxSafeBase exp bits`:
    largest base `b` with `b ≤ 1 ∨ (exp < bits ∧ b ^ exp < 2 ^ bits)`. -/
def solMaxSafeBaseAux (exp limit : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | rem + 1, cur =>
      if (cur + 1) ^ exp < limit then
        solMaxSafeBaseAux exp limit rem (cur + 1)
      else
        cur

def solMaxSafeBase (exp bits : Nat) : Nat :=
  if bits ≤ exp then 1
  else solMaxSafeBaseAux exp (2 ^ bits) (2 ^ bits) 1

private theorem solMaxSafeBaseAux_bounds {exp limit : Nat} (hExpPos : 0 < exp) :
    ∀ (rem cur : Nat),
      cur ^ exp < limit →
      limit ≤ (cur + rem + 1) ^ exp →
      let m := solMaxSafeBaseAux exp limit rem cur
      cur ≤ m ∧ m ^ exp < limit ∧ limit ≤ (m + 1) ^ exp
  | 0, cur, hLt, hGe => by
      dsimp [solMaxSafeBaseAux]
      exact ⟨Nat.le_refl _, hLt, by simpa using hGe⟩
  | rem + 1, cur, hLt, hGe => by
      dsimp [solMaxSafeBaseAux]
      by_cases hNext : (cur + 1) ^ exp < limit
      · rw [if_pos hNext]
        have hTop : limit ≤ ((cur + 1) + rem + 1) ^ exp := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hGe
        rcases solMaxSafeBaseAux_bounds hExpPos rem (cur + 1) hNext hTop with ⟨hLe, hMLt, hMGe⟩
        exact ⟨Nat.le_trans (Nat.le_succ _) hLe, hMLt, hMGe⟩
      · rw [if_neg hNext]
        exact ⟨Nat.le_refl _, hLt, Nat.le_of_not_lt hNext⟩

/-- Exact iff characterization of `solMaxSafeBase exp bits` (`2 ≤ exp`, `0 < bits`):
    `a ≤ solMaxSafeBase exp bits ↔ (a ≤ 1 ∨ (exp < bits ∧ a ^ exp < 2 ^ bits))`. -/
theorem solMaxSafeBase_spec {exp bits : Nat} (hExpGe2 : 2 ≤ exp) (hPos : 0 < bits) :
    ∀ a : Nat,
      a ≤ solMaxSafeBase exp bits ↔ (a ≤ 1 ∨ (exp < bits ∧ a ^ exp < 2 ^ bits)) := by
  unfold solMaxSafeBase
  by_cases hGe : bits ≤ exp
  · rw [if_pos hGe]
    intro a
    constructor
    · intro hLe1; exact Or.inl hLe1
    · rintro (hLe1 | ⟨hLt, _⟩)
      · exact hLe1
      · omega
  · rw [if_neg hGe]
    have hExpLtBits : exp < bits := Nat.lt_of_not_ge hGe
    have hExpPos : 0 < exp := by omega
    have h1Lt : 1 ^ exp < 2 ^ bits := by
      rw [Nat.one_pow]; exact Nat.one_lt_two_pow (Nat.ne_of_gt hPos)
    have hTop : 2 ^ bits ≤ (1 + 2 ^ bits + 1) ^ exp := by
      have hPowPos : 0 < 2 ^ bits := Nat.two_pow_pos bits
      calc
        2 ^ bits ≤ 1 + 2 ^ bits + 1 := by omega
        _ = (1 + 2 ^ bits + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (1 + 2 ^ bits + 1) ^ exp := Nat.pow_le_pow_right (by omega) (by omega)
    rcases solMaxSafeBaseAux_bounds hExpPos (2 ^ bits) 1 h1Lt hTop with ⟨hGe1, hMLt, hMGe⟩
    generalize solMaxSafeBaseAux exp (2 ^ bits) (2 ^ bits) 1 = m at hGe1 hMLt hMGe
    intro a
    constructor
    · intro haLe
      by_cases ha1 : a ≤ 1
      · exact Or.inl ha1
      · right
        refine ⟨hExpLtBits, Nat.lt_of_le_of_lt (Nat.pow_le_pow_left haLe exp) hMLt⟩
    · rintro (ha1 | ⟨_, haPowLt⟩)
      · exact Nat.le_trans ha1 hGe1
      · by_cases haLe : a ≤ m
        · exact haLe
        · exfalso
          have hSuccLe : m + 1 ≤ a := by omega
          have hPowGe : 2 ^ bits ≤ a ^ exp :=
            Nat.le_trans hMGe (Nat.pow_le_pow_left hSuccLe exp)
          omega

/-- Checked constant-exponent exponentiation `base ** exp` (`2 ≤ exp`, `Import.lean` lines 6303–6307):
    `ite (lt maxBase base) [panicStmt] [assignVar dest (externalCall builtinExpName [base, exp])]`. -/
theorem checkedExp_uintN_const_exp_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sState : SolState} {dState : DenoteState}
    {bits expBits maxBase : Nat} {expWord : Word} {sBase : SolExpr} {preBase : List Stmt}
    {vBase exprBase : Compiler.CompilationModel.Expr}
    {dest : String} {panicStmt : Stmt}
    (hPos : 0 < bits) (hLe256 : bits ≤ 256)
    (hExpClean : (SolType.uintN expBits).clean expWord = expWord)
    (hExpGe2 : 2 ≤ expWord.val)
    (hMaxLt256 : maxBase < 2 ^ 256)
    (hMaxSpec : ∀ a : Nat,
      a ≤ maxBase ↔ (a ≤ 1 ∨ (expWord.val < bits ∧ a ^ expWord.val < 2 ^ bits)))
    (hChecked : sState.inUnchecked = false)
    (hBase : UnarySliceReady fuel c errs oracle assumed fields localMap initialWorld sState dState
      sBase preBase vBase)
    (hCleanBase : ∀ wB dSt, Denote.evalExpr oracle fields dSt vBase = some wB.val →
      Denote.evalExpr oracle fields dSt exprBase = some ((SolType.uintN bits).clean wB).val)
    (hDisj : localMap.disjointTarget dest)
    (hPanic : IsPanicStmt 0x11 panicStmt := by simp) :
    ExprSliceRefines fuel c errs oracle assumed fields localMap initialWorld sState dState
      (.binOp .exp (.uintN bits) true sBase (.lit expWord (.uintN expBits)))
      (preBase ++
        [.ite (.lt (.literal maxBase) exprBase)
          [panicStmt]
          [.assignVar dest (.externalCall builtinExpName [exprBase, .literal expWord.val])]])
      (.localVar dest) := by
  have hArg := hBase.arg_refines
  unfold ExprSliceRefines at hArg ⊢
  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  cases hB : evalExprOne fuel c oracle assumed sState sBase with
  | ok wBase sSt1 =>
      rw [hB] at hArg
      dsimp only at hArg ⊢
      rw [evalExprOne_lit]
      dsimp only
      rcases hArg with ⟨dSt1, hExec1, hRef1, hVB⟩
      rcases hBase.meta_preserved wBase sSt1 hB with ⟨hAddr1, hUnchk1⟩
      rw [hUnchk1, hChecked, hExpClean]
      have hEB := hCleanBase wBase dSt1 hVB
      have hNotBad : ¬ ¬ (0 < bits ∧ bits ≤ 256) := fun h => h ⟨hPos, hLe256⟩
      simp only [evalPureBinOp, checkedExp, SolType.base, Bool.not_false, Bool.and_true,
        ↓reduceIte, hNotBad]
      generalize _ha : (SolType.uintN bits).clean wBase = a at *
      have hExpEval := evalExpr_literal_of_lt oracle fields dSt1 expWord.isLt
      have hPowEval := evalExpr_builtinExp hEB hExpEval
      have hLtMax := evalExpr_lt_nat (evalExpr_literal_of_lt oracle fields dSt1 hMaxLt256) hEB
      by_cases haLe : a.val ≤ maxBase
      · have hNotGt : ¬ (maxBase < a.val) := Nat.not_lt_of_ge haLe
        have hCond0 : Denote.evalExpr oracle fields dSt1 (.lt (.literal maxBase) exprBase) = some 0 := by
          rw [hLtMax, decide_eq_false hNotGt]; rfl
        rcases (hMaxSpec a.val).mp haLe with ha1 | ⟨heLt, haPowLt⟩
        · have hTriv : expWord.val = 0 ∨ a.val ≤ 1 := Or.inr ha1
          rw [if_pos hTriv]
          dsimp only
          have hPowLtBits : a.val ^ expWord.val < 2 ^ bits := by
            have h2Bits : 2 ≤ 2 ^ bits := Nat.pow_le_pow_right (n := 2) (by decide) hPos
            by_cases ha0 : a.val = 0
            · rw [ha0, Nat.zero_pow (by omega)]; omega
            · have haEq1 : a.val = 1 := by omega
              rw [haEq1, Nat.one_pow]; omega
          have hPowLt256 : a.val ^ expWord.val < 2 ^ 256 :=
            Nat.lt_of_lt_of_le hPowLtBits (Nat.pow_le_pow_right (by decide) hLe256)
          have hPowVal : (a.pow expWord).val = a.val ^ expWord.val := Nat.mod_eq_of_lt hPowLt256
          have hCleanPow : (SolType.uintN bits).clean (a.pow expWord) = a.pow expWord :=
            SolType.clean_eq_self_of_inRange
              (inRange_uintN_of_lt hPos hLe256 (by rw [hPowVal]; exact hPowLtBits))
          rw [hCleanPow]
          rcases execStmt_assignVar_disjoint hRef1 hDisj hPowEval with ⟨dSt2, hAssign, hRef2, hOut⟩
          refine ⟨dSt2, ?_, hRef2, hOut⟩
          rw [execStmtList_append, hExec1]; dsimp only
          rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
          exact hAssign
        · have hPowLt256 : a.val ^ expWord.val < 2 ^ 256 :=
            Nat.lt_of_lt_of_le haPowLt (Nat.pow_le_pow_right (by decide) hLe256)
          have hPowVal : (a.pow expWord).val = a.val ^ expWord.val := Nat.mod_eq_of_lt hPowLt256
          have hCleanPow : (SolType.uintN bits).clean (a.pow expWord) = a.pow expWord :=
            SolType.clean_eq_self_of_inRange
              (inRange_uintN_of_lt hPos hLe256 (by rw [hPowVal]; exact haPowLt))
          by_cases hTriv : expWord.val = 0 ∨ a.val ≤ 1
          · rw [if_pos hTriv]
            dsimp only
            rw [hCleanPow]
            rcases execStmt_assignVar_disjoint hRef1 hDisj hPowEval with ⟨dSt2, hAssign, hRef2, hOut⟩
            refine ⟨dSt2, ?_, hRef2, hOut⟩
            rw [execStmtList_append, hExec1]; dsimp only
            rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
            exact hAssign
          · rw [if_neg hTriv, if_pos ⟨heLt, haPowLt⟩]
            dsimp only
            rw [hCleanPow]
            rcases execStmt_assignVar_disjoint hRef1 hDisj hPowEval with ⟨dSt2, hAssign, hRef2, hOut⟩
            refine ⟨dSt2, ?_, hRef2, hOut⟩
            rw [execStmtList_append, hExec1]; dsimp only
            rw [execStmtList_singleton, execStmt_ite_false _ _ hCond0]
            exact hAssign
      · have hGt : maxBase < a.val := Nat.lt_of_not_ge haLe
        have hNotOr : ¬ (a.val ≤ 1 ∨ (expWord.val < bits ∧ a.val ^ expWord.val < 2 ^ bits)) :=
          fun h => haLe ((hMaxSpec a.val).mpr h)
        have hNotTriv : ¬ (expWord.val = 0 ∨ a.val ≤ 1) := by
          rintro (he0 | ha1)
          · omega
          · exact hNotOr (Or.inl ha1)
        have hNotFits : ¬ (expWord.val < bits ∧ a.val ^ expWord.val < 2 ^ bits) :=
          fun hf => hNotOr (Or.inr hf)
        rw [if_neg hNotTriv, if_neg hNotFits]
        dsimp only
        have hCond1 : Denote.evalExpr oracle fields dSt1 (.lt (.literal maxBase) exprBase) = some 1 := by
          rw [hLtMax, decide_eq_true hGt]; rfl
        refine ⟨?_, snapshotMatchesWorld_of_refines hRef1 hAddr1⟩
        rw [execStmtList_append, hExec1]
        simp [execStmtList_cons, execStmt_ite_true _ _ hCond1 (by decide), hPanic oracle fields dSt1]
  | rev bytes cp =>
      rw [hB] at hArg
      dsimp only at hArg ⊢
      rcases hArg with ⟨hExec1, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [execStmtList_append, hExec1]
  | outOfFuel =>
      rw [hB] at hArg
      exact hArg

end Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith


