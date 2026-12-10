-- Generic library content. See README.md, section "v8 layer".
import VscExt.SignedCore
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelay

/-!
# Signed `SafeCast.toIntN` & checked signed delta (`VscExt.SignedDowncast`)

Proves byte-level soundness (**R3**) for:
* **`stmtOKN_signedToInt[_raw]`**: standalone `SafeCast.toIntN(int256)` internal call (`0 < N < 256`,
  `N % 8 = 0`, custom error `errName` with `ErrorAgreesInt X errName` and `fields = [.uint256, .int256]`),
  matching the 8-statement `signextend` + `ite` + `requireError` model lowering;
* **`checkedSignedSub_equiv`**: exact equivalence between SolidCore `checkedSignedSub true a b` and
  the via-IR model's `slt`/`sgt` overflow check (`PanicCode.arithmeticOverflow` = `0x11`) for ALL
  256-bit words `a, b < 2^256`;
* **`stmtOKN_signedDelta[_raw]`**: internal call `signedDiff(uintU, uintU) returns (intN)` that masks
  both unsigned inputs to `U` bits, performs checked signed `int256` subtraction, and downcasts
  through `SafeCast.toIntN`, updating target `t ∈ I` to `⟨some mOut, t, N⟩` while preserving `S`,
  `M`, and all other `I`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## SolidCore & model specs for `SafeCast.toIntN` -/

/-- Exact SolidCore body of `SafeCast.toIntN(int256 value) returns (intN downcasted)`. -/
def signedToIntBody (pName rName errName : String) (N : Nat) : CStmt :=
  .block [
    .assign (.var pName) (.castOp .intCleanup 256 (.var pName)),
    .skip,
    .block [
      .assign (.var rName) (.castOp .intCast N (.castOp .intCleanup 256 (.var pName))),
      .ifElse
        (.binary .ne (.castOp .intCleanup 256 (.var rName)) (.castOp .intCleanup 256 (.var pName)))
        (.block [.revert errName [.word N, .var pName]])
        .skip
    ]
  ]

/-- Check that `G` is a `SafeCast.toIntN(int256) returns (int256)` callee with error `errName`. -/
def isSignedToIntFn (N : Nat) (errName : String) (G : InternalFunction) : Bool :=
  match G.params, G.returns, G.body with
  | [p], [r],
    .block [
      .assign (.var p1) (.castOp .intCleanup 256 (.var p2)),
      .skip,
      .block [
        .assign (.var r1) (.castOp .intCast N1 (.castOp .intCleanup 256 (.var p3))),
        .ifElse
          (.binary .ne (.castOp .intCleanup 256 (.var r2)) (.castOp .intCleanup 256 (.var p4)))
          (.block [.revert e1 [.word N2, .var p5]])
          .skip
      ]
    ] =>
      match p.ty, r.ty with
      | .int256, .int256 =>
          decide (0 < N ∧ N < 256 ∧ N % 8 = 0) &&
          !p.isStorageRef && !r.isStorageRef && p.name != r.name &&
          p1 == p.name && p2 == p.name && p3 == p.name && p4 == p.name && p5 == p.name &&
          r1 == r.name && r2 == r.name && e1 == errName && N1 == N && N2 == N
      | _, _ => false
  | _, _, _ => false

/-- Parsed model lowering of `SafeCast.toIntN`. -/
structure SignedToIntM where
  dVar : String
  t1 : String
  t2 : String
  cVar : String
  rVar : String
  inM : String
  outM : String
  thRest : List VeritySolidCore.Direct.MStmt

def SignedToIntM.wr (s : SignedToIntM) : List String :=
  [s.dVar, s.t1, s.t2, s.cVar, s.rVar, s.outM]

def SignedToIntM.stmts (N : Nat) (errName : String) (s : SignedToIntM) :
    List VeritySolidCore.Direct.MStmt :=
  [.letVar s.dVar (.literal 0),
   .letVar s.t1 (.signextend (.literal (N / 8 - 1)) (.localVar s.inM)),
   .letVar s.t2 (.localVar s.t1),
   .assignVar s.dVar (.localVar s.t2),
   .letVar s.cVar (.logicalNot (.eq (.signextend (.literal (N / 8 - 1)) (.localVar s.dVar)) (.localVar s.inM))),
   .letVar s.rVar (.literal 0),
   .ite (.localVar s.cVar)
     (.requireError (.literal 0) errName [.literal N, .localVar s.inM] :: s.thRest)
     [.assignVar s.rVar (.localVar s.dVar)],
   .letVar s.outM (.localVar s.rVar)]

/-- Match the 8-statement model lowering of `SafeCast.toIntN`. -/
def matchSignedToIntM? (N : Nat) (errName : String) :
    List VeritySolidCore.Direct.MStmt → Option SignedToIntM
  | [.letVar dVar (.literal 0),
     .letVar t1 (.signextend (.literal bIdx1) (.localVar v1)),
     .letVar t2 (.localVar t1'),
     .assignVar dVar1 (.localVar t2'),
     .letVar cVar (.logicalNot (.eq (.signextend (.literal bIdx2) (.localVar dVar2)) (.localVar v2))),
     .letVar rVar (.literal 0),
     .ite (.localVar cVar')
       (.requireError (.literal 0) errName' [.literal N', .localVar v3] :: thRest)
       [.assignVar rVar1 (.localVar dVar3)],
     .letVar outM (.localVar rVar2)] =>
      let bIdx := N / 8 - 1
      if decide (0 < N ∧ N < 256 ∧ N % 8 = 0) &&
          bIdx1 == bIdx && bIdx2 == bIdx && N' == N && errName' == errName &&
          t1 == t1' && t2 == t2' && dVar == dVar1 && dVar == dVar2 && dVar == dVar3 &&
          v1 == v2 && v1 == v3 && cVar == cVar' && rVar == rVar1 && rVar == rVar2 &&
          decide ([v1, dVar, t1, t2, cVar, rVar].Nodup) then
        some ⟨dVar, t1, t2, cVar, rVar, v1, outM, thRest⟩
      else none
  | _ => none

private theorem matchSignedToIntM?_inv {N : Nat} {errName : String}
    {ms : List VeritySolidCore.Direct.MStmt} {s : SignedToIntM}
    (hm : matchSignedToIntM? N errName ms = some s) :
    ms = s.stmts N errName ∧ 0 < N ∧ N < 256 ∧ N % 8 = 0 ∧
      [s.inM, s.dVar, s.t1, s.t2, s.cVar, s.rVar].Nodup := by
  unfold matchSignedToIntM? at hm; split at hm; swap; cases hm
  dsimp only at hm; split at hm; swap; cases hm; rename_i hc; cases hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h256, h8⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hnd⟩ := hc
  exact ⟨rfl, h0, h256, h8, hnd⟩

/-! ## Pure expression evaluation helpers for signed & unsigned casts -/

private theorem exprEvals_var_scalar {ctx : Context} {rt : Runtime} {x : String} {v : Value}
    (hlu : rt.lookupLocal? x = some v) (hns : rt.lookupStorageBase? x = none)
    (hderef : rt.derefMemoryValue v = .ok v) :
    ExprEvals ctx rt (.var x) v rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  simp [Expr.evalFuel, hns, hlu, hderef, solidcore_simps]

private theorem exprEvals_intCleanup {ctx : Context} {rt : Runtime} {bits : Nat}
    {e : CExpr} {v v' : Value} (he : ExprEvals ctx rt e v rt)
    (hc : intCleanup? ctx.checked bits v = .ok v') :
    ExprEvals ctx rt (.castOp .intCleanup bits e) v' rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk : e.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, he k hk, hc, solidcore_simps]

private theorem exprEvals_intCast {ctx : Context} {rt : Runtime} {bits : Nat}
    {e : CExpr} {v v' : Value} (he : ExprEvals ctx rt e v rt)
    (hc : intCast? bits v = .ok v') :
    ExprEvals ctx rt (.castOp .intCast bits e) v' rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk : e.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, he k hk, hc, solidcore_simps]

private theorem exprEvals_uintCleanup {ctx : Context} {rt : Runtime} {bits : Nat}
    {e : CExpr} {v v' : Value} (he : ExprEvals ctx rt e v rt)
    (hc : uintCleanup? ctx.checked bits v = .ok v') :
    ExprEvals ctx rt (.castOp .uintCleanup bits e) v' rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk : e.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, he k hk, hc, solidcore_simps]

private theorem exprEvals_uintCast {ctx : Context} {rt : Runtime} {bits : Nat}
    {e : CExpr} {v v' : Value} (he : ExprEvals ctx rt e v rt)
    (hc : uintCast? bits v = .ok v') :
    ExprEvals ctx rt (.castOp .uintCast bits e) v' rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk : e.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, he k hk, hc, solidcore_simps]

private theorem exprEvals_ne {ctx : Context} {rt : Runtime} {e1 e2 : CExpr} {v1 v2 v : Value}
    (h1 : ExprEvals ctx rt e1 v1 rt) (h2 : ExprEvals ctx rt e2 v2 rt)
    (hap : BinaryOp.apply ctx.checked .ne v1 v2 = .ok v) :
    ExprEvals ctx rt (.binary .ne e1 e2) v rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk1 : e1.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  have hk2 : e2.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, h2 k hk2, h1 k hk1, hap, solidcore_simps]

private theorem exprEvals_sub {ctx : Context} {rt : Runtime} {e1 e2 : CExpr} {v1 v2 v : Value}
    (h1 : ExprEvals ctx rt e1 v1 rt) (h2 : ExprEvals ctx rt e2 v2 rt)
    (hap : BinaryOp.apply ctx.checked .sub v1 v2 = .ok v) :
    ExprEvals ctx rt (.binary .sub e1 e2) v rt := by
  intro f hf; cases f with | zero => omega | succ k =>
  have hk1 : e1.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  have hk2 : e2.orderFuel < k := by simp only [Expr.orderFuel] at hf; omega
  simp only [Expr.evalFuel, h2 k hk2, h1 k hk1, hap, solidcore_simps]

private theorem evalRefArg_var_scalar {ctx : Context} {rt : Runtime} {x : String} {v : Value}
    (hlu : rt.lookupLocal? x = some v) (hns : rt.lookupStorageBase? x = none)
    (hnm : rt.lookupMemoryRef? x = none) (hderef : rt.derefMemoryValue v = .ok v) :
    Expr.evalRefArg ctx rt (.var x) = pure (v, rt) := by
  have he := exprEvals_var_scalar (ctx := ctx) hlu hns hderef _ (Nat.lt_succ_self _)
  simp [Expr.evalRefArg, Expr.eval, hns, hnm, he]

private theorem evalRefArgList_one_scalar {ctx : Context} {rt : Runtime} {x : String} {v : Value}
    (hlu : rt.lookupLocal? x = some v) (hns : rt.lookupStorageBase? x = none)
    (hnm : rt.lookupMemoryRef? x = none) (hderef : rt.derefMemoryValue v = .ok v) :
    Expr.evalRefArgList ctx rt [.var x] = pure ([v], rt) := by
  simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.orderFuel,
    evalRefArg_var_scalar hlu hns hnm hderef, solidcore_simps]

private theorem evalRefArgList_two_scalar {ctx : Context} {rt : Runtime} {x y : String} {vx vy : Value}
    (hlux : rt.lookupLocal? x = some vx) (hnsx : rt.lookupStorageBase? x = none)
    (hnmx : rt.lookupMemoryRef? x = none) (hderefx : rt.derefMemoryValue vx = .ok vx)
    (hluy : rt.lookupLocal? y = some vy) (hnsy : rt.lookupStorageBase? y = none)
    (hnmy : rt.lookupMemoryRef? y = none) (hderefy : rt.derefMemoryValue vy = .ok vy) :
    Expr.evalRefArgList ctx rt [.var x, .var y] = pure ([vx, vy], rt) := by
  simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.orderFuel,
    evalRefArg_var_scalar hlux hnsx hnmx hderefx, evalRefArg_var_scalar hluy hnsy hnmy hderefy, solidcore_simps]

/-! ## Execution of `SafeCast.toIntN` on model and SolidCore sides -/

private theorem wordNormalize_lt {n : Nat} (hn : n < 2 ^ 256) : wordNormalize n = n := by
  have hm : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  simp only [wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hm, Nat.mod_eq_of_lt hn]

private theorem exec_signedToInt_pre {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {N : Nat} {s : SignedToIntM}
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hnd : [s.inM, s.dVar, s.t1, s.t2, s.cVar, s.rVar].Nodup)
    (hv : lookupValue d.bindings s.inM < 2 ^ 256) :
    let v := lookupValue d.bindings s.inM
    let se := signExtW N v
    let cVal := Denote.boolWord (decide (Denote.boolWord (decide (se = v)) = 0))
    let bs := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue d.bindings s.dVar 0)
      s.t1 se) s.t2 se) s.dVar se) s.cVar cVal) s.rVar 0
    execStmtList oracle fields d
      [.letVar s.dVar (.literal 0),
       .letVar s.t1 (.signextend (.literal (N / 8 - 1)) (.localVar s.inM)),
       .letVar s.t2 (.localVar s.t1),
       .assignVar s.dVar (.localVar s.t2),
       .letVar s.cVar (.logicalNot (.eq (.signextend (.literal (N / 8 - 1)) (.localVar s.dVar)) (.localVar s.inM))),
       .letVar s.rVar (.literal 0)] =
      .continue { d with bindings := bs } := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hvd, hvt1, hvt2, _, _⟩, _⟩ := hnd
  have hidemp := signExtW_idemp h0 h256 h8 hv
  have hw0 : wordNormalize 0 = 0 := wordNormalize_lt (by decide)
  have hwb : wordNormalize (N / 8 - 1) = N / 8 - 1 := wordNormalize_lt (lt_trans (by omega : N / 8 - 1 < 256) (by decide))
  simp only [execStmtList, execStmt, Denote.evalExpr, signExtW, hw0, hwb,
    Option.bind_some, bind, pure,
    lookupValue_bindValue_eq, lookupValue_bindValue_other _ _ hvd,
    lookupValue_bindValue_other _ _ hvt1, lookupValue_bindValue_other _ _ hvt2]
  simp only [show ((Verity.Core.Uint256.ofNat (N / 8 - 1)).signextend (Verity.Core.Uint256.ofNat
    ((Verity.Core.Uint256.ofNat (N / 8 - 1)).signextend (Verity.Core.Uint256.ofNat (lookupValue d.bindings s.inM))).val)).val =
    ((Verity.Core.Uint256.ofNat (N / 8 - 1)).signextend (Verity.Core.Uint256.ofNat (lookupValue d.bindings s.inM))).val from hidemp]
  rfl

private theorem exec_signedToInt_rev {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {N : Nat} {errName : String} {s : SignedToIntM}
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hnd : [s.inM, s.dVar, s.t1, s.t2, s.cVar, s.rVar].Nodup)
    (hv : lookupValue d.bindings s.inM < 2 ^ 256)
    (hne : signExtW N (lookupValue d.bindings s.inM) ≠ lookupValue d.bindings s.inM) :
    ∃ bs, (customErrorBytes oracle d.errors errName [N, lookupValue d.bindings s.inM] = some bs ∧
        execStmtList oracle fields d (s.stmts N errName) = .revertWithData bs) ∨
      (customErrorBytes oracle d.errors errName [N, lookupValue d.bindings s.inM] = none ∧
        execStmtList oracle fields d (s.stmts N errName) = .revert) := by
  have hpre := exec_signedToInt_pre (oracle := oracle) (fields := fields) (d := d) h0 h256 h8 hnd hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hvd, hvt1, hvt2, hvc, hvr⟩, _, _, _, ⟨hcr, _⟩⟩ := hnd
  have hc1 : Denote.boolWord (decide (Denote.boolWord (decide (signExtW N (lookupValue d.bindings s.inM) = lookupValue d.bindings s.inM)) = 0)) = 1 := by
    simp [hne, Denote.boolWord]
  have hw0 : wordNormalize 0 = 0 := wordNormalize_lt (by decide)
  have hwN : wordNormalize N = N := wordNormalize_lt (lt_trans h256 (by decide))
  have hev : execStmtList oracle fields d (s.stmts N errName) =
      match customErrorBytes oracle d.errors errName [N, lookupValue d.bindings s.inM] with
      | some bs => .revertWithData bs | none => .revert := by
    have hsp : s.stmts N errName =
        [.letVar s.dVar (.literal 0), .letVar s.t1 (.signextend (.literal (N / 8 - 1)) (.localVar s.inM)),
         .letVar s.t2 (.localVar s.t1), .assignVar s.dVar (.localVar s.t2),
         .letVar s.cVar (.logicalNot (.eq (.signextend (.literal (N / 8 - 1)) (.localVar s.dVar)) (.localVar s.inM))),
         .letVar s.rVar (.literal 0)] ++
        [.ite (.localVar s.cVar) (.requireError (.literal 0) errName [.literal N, .localVar s.inM] :: s.thRest)
          [.assignVar s.rVar (.localVar s.dVar)], .letVar s.outM (.localVar s.rVar)] := rfl
    rw [hsp, Proofs.ModularCalls.execStmtList_append, hpre]
    simp only [execStmtList, execStmt, Denote.evalExpr, Denote.evalExprList, hw0, hwN,
      lookupValue_bindValue_eq, lookupValue_bindValue_other _ _ hcr, lookupValue_bindValue_other _ _ hvr,
      lookupValue_bindValue_other _ _ hvc, lookupValue_bindValue_other _ _ hvd, lookupValue_bindValue_other _ _ hvt2,
      lookupValue_bindValue_other _ _ hvt1, hc1, bne_iff_ne, Option.bind_some, bind, pure]
    simp only [↓reduceIte, show ¬ ((0 : Nat) ≠ 0) by decide]
    cases customErrorBytes oracle d.errors errName [N, lookupValue d.bindings s.inM] <;> rfl
  cases hcb : customErrorBytes oracle d.errors errName [N, lookupValue d.bindings s.inM] with
  | some bs => exact ⟨bs, .inl ⟨rfl, by rw [hev, hcb]⟩⟩
  | none => exact ⟨[], .inr ⟨rfl, by rw [hev, hcb]⟩⟩

private theorem exec_signedToInt_model {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {N : Nat} {errName : String} {s : SignedToIntM}
    {ms : List VeritySolidCore.Direct.MStmt}
    (hm : matchSignedToIntM? N errName ms = some s)
    (hv : lookupValue d.bindings s.inM < 2 ^ 256) :
    let v := lookupValue d.bindings s.inM
    if signExtW N v = v then
      ∃ bs, execStmtList oracle fields d ms = .continue { d with bindings := bs } ∧
        lookupValue bs s.outM = v ∧
        ∀ u, u ∉ s.wr → lookupValue bs u = lookupValue d.bindings u
    else
      ∃ bs, (customErrorBytes oracle d.errors errName [N, v] = some bs ∧
          execStmtList oracle fields d ms = .revertWithData bs) ∨
        (customErrorBytes oracle d.errors errName [N, v] = none ∧
          execStmtList oracle fields d ms = .revert) := by
  obtain ⟨rfl, h0, h256, h8, hnd⟩ := matchSignedToIntM?_inv hm
  dsimp only; split
  · rename_i heq
    have hpre := exec_signedToInt_pre (oracle := oracle) (fields := fields) (d := d) h0 h256 h8 hnd hv
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨_, ⟨_, _, hdc, hdr⟩, _, _, ⟨hcr, _⟩⟩ := hnd
    have hc0 : Denote.boolWord (decide (Denote.boolWord (decide (signExtW N (lookupValue d.bindings s.inM) = lookupValue d.bindings s.inM)) = 0)) = 0 := by
      rw [heq]; simp [Denote.boolWord]
    have hsp : s.stmts N errName =
        [.letVar s.dVar (.literal 0), .letVar s.t1 (.signextend (.literal (N / 8 - 1)) (.localVar s.inM)),
         .letVar s.t2 (.localVar s.t1), .assignVar s.dVar (.localVar s.t2),
         .letVar s.cVar (.logicalNot (.eq (.signextend (.literal (N / 8 - 1)) (.localVar s.dVar)) (.localVar s.inM))),
         .letVar s.rVar (.literal 0)] ++
        [.ite (.localVar s.cVar) (.requireError (.literal 0) errName [.literal N, .localVar s.inM] :: s.thRest)
          [.assignVar s.rVar (.localVar s.dVar)], .letVar s.outM (.localVar s.rVar)] := rfl
    let bsF := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue d.bindings
      s.dVar 0) s.t1 (signExtW N (lookupValue d.bindings s.inM))) s.t2 (signExtW N (lookupValue d.bindings s.inM)))
      s.dVar (signExtW N (lookupValue d.bindings s.inM))) s.cVar 0)
      s.rVar 0) s.rVar (signExtW N (lookupValue d.bindings s.inM))) s.outM (signExtW N (lookupValue d.bindings s.inM))
    have hx : execStmtList oracle fields d (s.stmts N errName) = .continue { d with bindings := bsF } := by
      rw [hsp, Proofs.ModularCalls.execStmtList_append, hpre]
      simp only [execStmtList, execStmt, Denote.evalExpr, lookupValue_bindValue_eq,
        lookupValue_bindValue_other _ _ hcr, lookupValue_bindValue_other _ _ hdr,
        lookupValue_bindValue_other _ _ hdc, hc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨bsF, hx, by simp only [bsF, lookupValue_bindValue_eq, heq], fun u hu => ?_⟩
    simp only [SignedToIntM.wr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
    simp only [bsF, lookupValue_bindValue_other _ _ h6, lookupValue_bindValue_other _ _ h5,
      lookupValue_bindValue_other _ _ h4, lookupValue_bindValue_other _ _ h1,
      lookupValue_bindValue_other _ _ h3, lookupValue_bindValue_other _ _ h2]
  · rename_i hne; exact exec_signedToInt_rev h0 h256 h8 hnd hv hne

private theorem eval_signedToInt_prefix {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {pName rName : String} {N v : Nat}
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0) (hv : v < 2 ^ 256) (hne : pName ≠ rName)
    (hfr : rt.locals = [[(pName, .int v), (rName, .int 0)]]) :
    let rt1 := rt.pushScope
    let rt2 := rt1.pushScope
    let rt3 := { rt with locals := [[], [], [(pName, .int v), (rName, .int (signExtW N v))]] }
    StmtEvalsA ans table ctx rt1 (.assign (.var pName) (.castOp .intCleanup 256 (.var pName))) (.normal rt1) ∧
    StmtEvalsA ans table ctx rt2 (.assign (.var rName) (.castOp .intCast N (.castOp .intCleanup 256 (.var pName)))) (.normal rt3) ∧
    ExprEvals ctx rt3 (.binary .ne (.castOp .intCleanup 256 (.var rName)) (.castOp .intCleanup 256 (.var pName)))
      (.word (SolidCore.Solidity.Source.boolWord (!(decide (signExtW N v = v))))) rt3 := by
  intro rt1 rt2 rt3
  have hclV : intCleanup? ctx.checked 256 (.int v) = .ok (.int v) := intCleanup_256_id hv
  have hcast : intCast? N (.int v) = .ok (.int (signExtW N v)) := intCast_eq_signExtW h0 h256 h8 hv
  have hclSE : intCleanup? ctx.checked 256 (.int (signExtW N v)) = .ok (.int (signExtW N v)) := intCleanup_256_id (signExtW_lt N v)
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  have hweq : wordEq (signExtW N v) v = decide (signExtW N v = v) := by
    simp only [wordEq, SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt (signExtW_lt N v), Nat.mod_eq_of_lt hv]; rfl
  have hp1 : rt1.lookupLocal? pName = some (.int v) := by simp [rt1, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr]
  have hp2 : rt2.lookupLocal? pName = some (.int v) := by simp [rt2, rt1, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr]
  have hr2 : rt2.lookupLocal? rName = some (.int 0) := by simp [rt2, rt1, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, hne]
  have hp3 : rt3.lookupLocal? pName = some (.int v) := by simp [rt3, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
  have hr3 : rt3.lookupLocal? rName = some (.int (signExtW N v)) := by simp [rt3, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hne]
  have he1 : ExprEvals ctx rt1 (.castOp .intCleanup 256 (.var pName)) (.int v) rt1 :=
    exprEvals_intCleanup (exprEvals_var_scalar hp1 (by simp [Runtime.lookupStorageBase?, hp1]) rfl) hclV
  have he2 : ExprEvals ctx rt2 (.castOp .intCast N (.castOp .intCleanup 256 (.var pName))) (.int (signExtW N v)) rt2 :=
    exprEvals_intCast (exprEvals_intCleanup (exprEvals_var_scalar hp2 (by simp [Runtime.lookupStorageBase?, hp2]) rfl) hclV) hcast
  have ha1 : rt1.assignLocal? pName (.int v) = some rt1 := by
    simp [rt1, Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr]
  have ha2 : rt2.assignLocal? rName (.int (signExtW N v)) = some rt3 := by
    simp [rt2, rt1, rt3, Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr, hne]
  refine ⟨stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hp1]) (by simp [Runtime.lookupStorageBase?, hp1]) (by simp [hp1]) rfl he1 ha1,
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hr2]) (by simp [Runtime.lookupStorageBase?, hr2]) (by simp [hr2]) rfl he2 ha2, ?_⟩
  exact exprEvals_ne
    (exprEvals_intCleanup (exprEvals_var_scalar hr3 (by simp [Runtime.lookupStorageBase?, hr3]) rfl) hclSE)
    (exprEvals_intCleanup (exprEvals_var_scalar hp3 (by simp [Runtime.lookupStorageBase?, hp3]) rfl) hclV)
    (by simp [BinaryOp.apply, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, hweq])

private theorem eval_signedToInt_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {pName rName errName : String} {N v : Nat} {decl : ErrorDecl}
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0) (hv : v < 2 ^ 256) (hne : pName ≠ rName)
    (hfr : rt.locals = [[(pName, .int v), (rName, .int 0)]])
    (hdecl : ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256]) :
    if signExtW N v = v then
      ∃ rt', StmtEvalsA ans table ctx rt (signedToIntBody pName rName errName N) (.normal rt') ∧
        rt'.lookupLocal? rName = some (.int v) ∧
        rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory
    else
      ∃ rt', StmtEvalsA ans table ctx rt (signedToIntBody pName rName errName N)
        (.reverted rt' (.custom errName [.word N, .int v])) := by
  obtain ⟨hs1, hs2, hcond⟩ := eval_signedToInt_prefix (ans := ans) (table := table) (ctx := ctx) h0 h256 h8 hv hne hfr
  set rt3 : Runtime := { rt with locals := [[], [], [(pName, .int v), (rName, .int (signExtW N v))]] }
  split
  · rename_i heq
    have hif : StmtEvalsA ans table ctx rt3 (.ifElse (.binary .ne (.castOp .intCleanup 256 (.var rName))
        (.castOp .intCleanup 256 (.var pName))) (.block [.revert errName [.word N, .var pName]]) .skip) (.normal rt3) :=
      stmtEvalsA_ifElse_false (exprEvals_to_A ans hcond) rfl (by simp [heq, SolidCore.Solidity.Source.boolWord, wordTruthy, SolidCore.Solidity.Shared.norm])
        (stmtEvalsA_skip ans table ctx rt3)
    have hblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hs1 (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _)
      (stmtListEvalsA_cons_normal (stmtEvalsA_block (stmtListEvalsA_cons_normal hs2 (stmtListEvalsA_cons_normal hif (stmtListEvalsA_nil _ _ _ _))))
        (stmtListEvalsA_nil _ _ _ _))))
    refine ⟨_, hblk, ?_, rfl, rfl, rfl⟩
    simp [rt3, Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hne, heq]
  · rename_i hneq
    have hNlt : N < 2 ^ 256 := lt_trans h256 (by decide)
    have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
    have hrevL : runAns ans (Expr.evalList ctx rt3.pushScope [.word N, .var pName]) = .ok ([.word N, .int v], rt3.pushScope) := by
      have hp4 : rt3.pushScope.lookupLocal? pName = some (.int v) := by simp [rt3, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
      have hnw : normWord N = N := by simp only [normWord, SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt hNlt]
      simp [Expr.evalList, Expr.evalListFuel, Expr.listEvalFuel, Expr.orderFuel, Expr.evalFuel,
        Runtime.lookupStorageBase?, hp4, Runtime.derefMemoryValue, hnw, solidcore_simps]; rfl
    have hrev : StmtEvalsA ans table ctx rt3.pushScope (.revert errName [.word N, .var pName])
        (.reverted rt3.pushScope (.custom errName [.word N, .int v])) :=
      stmtEvalsA_revert_custom (mvs := [.word N, .int v]) hrevL
        (by simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind])
        hdecl (by simp [hfields, Ty.coerceTupleValues?, Ty.coerceValue?])
    have hif : StmtEvalsA ans table ctx rt3 (.ifElse (.binary .ne (.castOp .intCleanup 256 (.var rName))
        (.castOp .intCleanup 256 (.var pName))) (.block [.revert errName [.word N, .var pName]]) .skip)
        (.reverted rt3.pushScope.popScope (.custom errName [.word N, .int v])) :=
      stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by simp [hneq, SolidCore.Solidity.Source.boolWord, wordTruthy, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus])
        (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hrev (by intro _ h; cases h)))
    exact ⟨_, stmtEvalsA_block (stmtListEvalsA_cons_normal hs1 (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _)
      (stmtListEvalsA_cons_abrupt (stmtEvalsA_block (stmtListEvalsA_cons_normal hs2 (stmtListEvalsA_cons_abrupt hif (by intro _ h; cases h))))
        (by intro _ h; cases h))))⟩

private theorem assignInt_step {rt : Runtime} {t : String} {w0 w : Nat}
    (hlu : rt.lookupLocal? t = some (.int w0)) :
    ∃ rt', rt.assignNamedValuesRef? [t] [.int w] = some rt' ∧
      rt'.lookupLocal? t = some (.int w) ∧
      (∀ c, c ≠ t → rt'.lookupLocal? c = rt.lookupLocal? c) ∧
      rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory ∧
      rt'.locals ≠ [] ∧ Shape [] rt.locals rt'.locals ∧
      ∀ {noAlias : List String}, NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals →
        NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals := by
  obtain ⟨rt', hass, hlut, hluo, hst, hmem, hnx, hsh⟩ := assignLocalRaw_of_lookup (w := .int w) hlu
  unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
  rename_i ls' hL'
  have href : rt.assignNamedValuesRef? [t] [.int w] = some { rt with locals := ls' } := by
    simp only [Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
      hlu, Value.coerceLike?, hL']
  exact ⟨{ rt with locals := ls' }, href, hlut, hluo, hst, hmem, hnx, assign_ne_nil hL', hsh,
    fun hna => noAlias_assign_nonRef (v := .int w) trivial hL' hna⟩

private theorem pureIntCall_srel {X : DCtx} {S : DScope} {d0 d : DenoteState} {bs : Env}
    {rt rtOut : Runtime} {t : String} {wr : List String}
    (hS0 : SRel X S d0 d rt) (hstEq : rtOut.state = rt.state) (hneO : rtOut.locals ≠ [])
    (hluo : ∀ c, c ≠ t → rtOut.lookupLocal? c = rt.lookupLocal? c)
    (hkeep : ∀ u, u ∉ wr → lookupValue bs u = lookupValue d.bindings u)
    (htS : t ∉ S.cnames) (hfS : ∀ n ∈ S.mnames, n ∉ wr) :
    SRel X S d0 { d with bindings := bs } rtOut := by
  have hkeepL : ∀ l ∈ S.locals, lookupValue bs l.m = lookupValue d.bindings l.m := fun l hl =>
    hkeep l.m (hfS l.m (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))
  have hEnv' : EnvFixed d0 { d with bindings := bs } := by cases hS0.env; constructor <;> assumption
  refine ⟨hstEq ▸ hS0.storage, fun l hl => ?_, fun p hp => ?_, fun k hk => ?_, fun e he => ?_,
    hEnv', hS0.ctxEnv, hS0.errors, hneO, fun r' hr' => ?_, fun f hfb => ?_,
    ⟨hstEq ▸ hS0.imm.1, hS0.imm.2⟩, by simp only [LogsRel, hstEq]; exact hS0.logs, hS0.fmp, hS0.cleanBool, hS0.smallArr⟩
  · have hEq := hkeepL l hl
    refine ⟨(hluo l.c (fun e => htS (e ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))).trans ?_, ?_⟩
    · simpa [LocalLink.val, hEq] using (hS0.locals l hl).1
    · simpa [hEq] using (hS0.locals l hl).2
  · have hpS : p.slotAt { d with bindings := bs } = p.slotAt d := by
      cases hm' : p.src with
      | none => simp [PtrLink.slotAt, hm']
      | some nm =>
          have hnm := hkeep nm (hfS nm (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hm'⟩)))
          simp only [PtrLink.slotAt, hm', hnm]
    exact ⟨(hluo p.c (fun e => htS (e ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))))).trans (hpS ▸ (hS0.ptrs p hp).1), hpS ▸ (hS0.ptrs p hp).2⟩
  · change lookupValue bs k.1 = _
    rw [hkeep k.1 (hfS k.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))))]
    exact hS0.consts k hk
  · exact (hluo e.1 (fun eq => htS (eq ▸ List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))))).trans (hS0.envs e he)
  · rw [hluo r' (fun eq => htS (eq ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr'))))]; exact hS0.refs r' hr'
  · exact (hluo f.1 (fun eq => htS (eq ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hfb, rfl⟩)))))).trans (hS0.fb f hfb)

private theorem pureIntCall_irel {I : List IntLink} {d : DenoteState} {bs : Env} {rt rtOut : Runtime}
    {N v : Nat} {t outM : String} {wr : List String}
    (hI : IRel I d rt) (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (hv : v < 2 ^ 256) (hse : signExtW N v = v) (hout : lookupValue bs outM = v)
    (hlut : rtOut.lookupLocal? t = some (.int v))
    (hluo : ∀ c, c ≠ t → rtOut.lookupLocal? c = rt.lookupLocal? c)
    (hkeep : ∀ u, u ∉ wr → lookupValue bs u = lookupValue d.bindings u)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ wr) :
    IRel (intReplace I t ⟨some outM, t, N⟩) { d with bindings := bs } rtOut := by
  have hmapC : (intReplace I t ⟨some outM, t, N⟩).map (·.c) = I.map (·.c) := by
    rw [intReplace, List.map_map]; apply List.map_congr_left; intro a _
    simp only [Function.comp_apply]; split
    · rename_i he; exact (beq_iff_eq.mp he).symm
    · rfl
  refine ⟨hmapC ▸ hI.1, fun l hl => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  split
  · refine ⟨h0, Nat.le_of_lt h256, h8, ?_, ?_, fun _ => ?_⟩
    · simpa [IntLink.val, hout] using hv
    · simpa [IntLink.val, hout] using hlut
    · simpa [IntLink.val, hout] using hse
  · rename_i hneT; have hac : a.c ≠ t := fun e => hneT (beq_iff_eq.mpr e)
    have hAa := hI.2 a ha
    have hvalEq : a.val { d with bindings := bs } = a.val d := by
      cases ham : a.m with
      | none => simp [IntLink.val, ham]
      | some nm => simp [IntLink.val, ham, hkeep nm (hfI a ha hac nm ham)]
    exact ⟨hAa.1, hAa.2.1, hAa.2.2.1, hvalEq ▸ hAa.2.2.2.1,
      (hluo a.c hac).trans (hvalEq ▸ hAa.2.2.2.2.1), fun hlt' => by rw [hvalEq]; exact hAa.2.2.2.2.2 hlt'⟩

/-- Shared pure-call normal finish for updating a single `IntLink` target `t` to `⟨some outM, t, N⟩`. -/
private theorem pureIntCall_finish {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N v : Nat} {g t outM : String} {wr : List String} {G : InternalFunction} {r : BindingDecl}
    {argEs : List CExpr} {argVs : List Value} {fr : Frame} {ms : List VeritySolidCore.Direct.MStmt}
    {d0 d : DenoteState} {bs : Env} {rt rtC : Runtime} {lt : IntLink}
    (hR : SRelM X A gas cap noAlias sv S M d0 d rt) (hI : IRel I d rt)
    (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0) (hv : v < 2 ^ 256) (hse : signExtW N v = v)
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [r]) (hrty : r.ty = .int256)
    (hargs : Expr.evalRefArgList X.ctx rt argEs = pure (argVs, rt)) (hfr : G.initialFrame? argVs = some fr)
    (hCev : StmtEvalsA ans X.table X.chk.ctx { rt with locals := [fr] } G.body (.normal rtC))
    (hClu : rtC.lookupLocal? r.name = some (.int v))
    (hCst : rtC.state = rt.state) (hCmem : rtC.memory = rt.memory) (hCnx : rtC.nextMemory = rt.nextMemory)
    (hx : execStmtList X.oracle X.fields d ms = .continue { d with bindings := bs })
    (hout : lookupValue bs outM = v) (hkeep : ∀ u, u ∉ wr → lookupValue bs u = lookupValue d.bindings u)
    (hlt : lt ∈ I) (hltc : lt.c = t) (htS : t ∉ S.cnames) (htM : t ∉ memCnames M)
    (hfS : ∀ n ∈ S.mnames, n ∉ wr) (hfM : ∀ n ∈ memMnames M, n ∉ wr)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ wr) (hfSv : ∀ s ∈ sv, s ∉ wr) :
    ∃ res, StmtEvalsA ans X.table X.ctx rt (.internalCall [t] g argEs) res ∧
      OutRelN X A gas cap true noAlias sv S M (intReplace I t ⟨some outM, t, N⟩) d0 [] true false md rt
        (execStmtList X.oracle X.fields d ms) res := by
  have hluT : rt.lookupLocal? t = some (.int (lt.val d)) := hltc ▸ (hI.2 lt hlt).2.2.2.2.1
  obtain ⟨rtOut, hass, hlut, hluo, hstO, hmemO, hnxO, hneO, hshO, hnaO⟩ :=
    assignInt_step (rt := { rtC with locals := rt.locals }) (w := v) hluT
  have hcol : collectReturnBindingsRef G.returns rtC = .ok [.int v] := by
    simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, hret, hClu,
      Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hrty, Ty.coerceValue?, bind, Except.bind]
  have hcallEv : StmtEvalsA ans X.table X.ctx rt (.internalCall [t] g argEs) (.normal rtOut) :=
    stmtEvalsA_internalCall (by rw [hargs]; rfl) hlk hfr hCev
      (internalCallFinish_normal hcol (by simp [internalCallAssign, hass]; rfl))
  have hstEq : rtOut.state = rt.state := hstO.trans hCst
  have hS' := pureIntCall_srel hR.1.base.srel hstEq hneO hluo hkeep htS hfS
  have hM' : MRel M { d with bindings := bs } rtOut :=
    hR.2.frame ⟨(hnxO.trans hCnx) ▸ Nat.le_refl _, fun id _ => by simp [Runtime.loadMemory?, hmemO, hCmem]⟩
      (fun l hl => hluo l.c (fun e => htM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)))
      (fun l hl f hf => by
        cases hfm : f.m with
        | none => simp [MemField.val, hfm]
        | some nm => simp [MemField.val, hfm, hkeep nm (hfM nm (List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hfm⟩⟩))])
  have hI' := pureIntCall_irel hI h0 h256 h8 hv hse hout hlut hluo hkeep hfI
  rw [hx]
  exact ⟨.normal rtOut, hcallEv, ⟨⟨⟨⟨rfl, hS', hshO⟩, fun _ => ⟨hS', hstEq ▸ hR.1.base.wf, hstEq ▸ hR.1.base.wr,
    hstEq ▸ hR.1.base.seedCode, hR.1.base.adv, hR.1.base.gasEq, hR.1.base.coh, hR.1.base.fmp⟩⟩,
    fun _ => ⟨fun s' hs' => by rw [hkeep s' (hfSv s' hs')]; exact hR.1.svOK s' hs', hnaO hR.1.naOK, hR.1.code256⟩⟩, hM'⟩, hI'⟩

private theorem isSignedToIntFn_inv {N : Nat} {errName : String} {G : InternalFunction}
    (h : isSignedToIntFn N errName G = true) :
    ∃ p r, G.params = [p] ∧ G.returns = [r] ∧ 0 < N ∧ N < 256 ∧ N % 8 = 0 ∧
      p.isStorageRef = false ∧ r.isStorageRef = false ∧ p.ty = .int256 ∧ r.ty = .int256 ∧
      p.name ≠ r.name ∧ G.body = signedToIntBody p.name r.name errName N := by
  unfold isSignedToIntFn at h; split at h; swap; cases h
  rename_i p r p1 p2 r1 N1 p3 r2 p4 e1 N2 p5 hp hr hgb
  split at h; swap; cases h; rename_i hpty hrty
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h256, h8⟩, hpns⟩, hrns⟩, hne⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨p, r, hp, hr, h0, h256, h8, hpns, hrns, hpty, hrty, hne, hgb⟩

/-- **R3a (standalone `SafeCast.toIntN(int256)` internal call, bare `internalCall [t] g [v]`)**. -/
theorem stmtOKN_signedToInt_raw {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N : Nat} {errName g t v : String} {s : SignedToIntM} {decl : ErrorDecl}
    {G : InternalFunction} {lv lt : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hfn : isSignedToIntFn N errName G = true)
    (hm : matchSignedToIntM? N errName ms = some s) (hEA : ErrorAgreesInt X errName)
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256])
    (hlv : lv ∈ I) (hlvc : lv.c = v) (hlvm : lv.m = some s.inM)
    (hlt : lt ∈ I) (hltc : lt.c = t) (htS : t ∉ S.cnames) (htM : t ∉ memCnames M)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M
      (intReplace I t ⟨some s.outM, t, N⟩) true false md ms (.internalCall [t] g [.var v]) := by
  obtain ⟨p, r, hp, hr, h0, h256, h8, hpns, hrns, hpty, hrty, hnePR, hgb⟩ := isSignedToIntFn_inv hfn
  intro d0 d rt ⟨hRM, hI⟩
  have hAtV := hI.2 lv hlv
  have hvEq : lv.val d = lookupValue d.bindings s.inM := by simp [IntLink.val, hlvm]
  have hvLt : lookupValue d.bindings s.inM < 2 ^ 256 := hvEq ▸ hAtV.2.2.2.1
  have hluV : rt.lookupLocal? v = some (.int (lookupValue d.bindings s.inM)) := by
    rw [← hlvc, ← hvEq]; exact hAtV.2.2.2.2.1
  have hargs : Expr.evalRefArgList X.ctx rt [.var v] = pure ([.int (lookupValue d.bindings s.inM)], rt) :=
    evalRefArgList_one_scalar hluV (by simp [Runtime.lookupStorageBase?, hluV]) (by simp [Runtime.lookupMemoryRef?, hluV]) rfl
  have hfr : G.initialFrame? [.int (lookupValue d.bindings s.inM)] =
      some [(p.name, .int (lookupValue d.bindings s.inM)), (r.name, .int 0)] := by
    simp [InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings,
      BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, BindingDecl.defaultBinding,
      hp, hr, hrns, hpty, hrty, Ty.coerceValue?, Ty.defaultValue]
  have hMod := exec_signedToInt_model (oracle := X.oracle) (fields := X.fields) (d := d) hm hvLt
  have hCore := eval_signedToInt_body (ans := ans) (table := X.table) (ctx := X.chk.ctx)
    (rt := { rt with locals := [[(p.name, .int (lookupValue d.bindings s.inM)), (r.name, .int 0)]] })
    h0 h256 h8 hvLt hnePR rfl hdecl hfields
  dsimp only at hMod hCore; split at hMod <;> rename_i hse
  · rw [if_pos hse] at hCore
    obtain ⟨bs, hx, hout, hkeep⟩ := hMod; obtain ⟨rtC, hCev, hClu, hCst, hCmem, hCnx⟩ := hCore
    exact pureIntCall_finish hRM hI h0 h256 h8 hvLt hse hlk hr hrty hargs hfr (hgb ▸ hCev)
      hClu hCst hCmem hCnx hx hout hkeep hlt hltc htS htM hfS hfM hfI hfSv
  · rw [if_neg hse] at hCore; obtain ⟨rtR, hRev⟩ := hCore
    obtain ⟨bytes, hcb, hRevAg⟩ := hEA N (lookupValue d.bindings s.inM) (by omega) hvLt
    rw [← hRM.1.base.srel.errors] at hcb; obtain ⟨bs', hMod'⟩ := hMod
    rcases hMod' with ⟨hcb', hx⟩ | ⟨hnone, _⟩
    · rw [hcb] at hcb'; cases hcb'
      exact ⟨_, stmtEvalsA_internalCall_revert (targets := [t]) (by rw [hargs]; rfl) hlk hfr (hgb ▸ hRev),
        by rw [hx]; exact ⟨⟨⟨hRevAg, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, by rw [hx]; exact trivial⟩
    · rw [hcb] at hnone; cases hnone

/-- **R3a (standalone `SafeCast.toIntN(int256)`, wrapped in `captureReturn [t]`)**. -/
theorem stmtOKN_signedToInt {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N : Nat} {errName g t v : String} {s : SignedToIntM} {decl : ErrorDecl}
    {G : InternalFunction} {lv lt : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hfn : isSignedToIntFn N errName G = true)
    (hm : matchSignedToIntM? N errName ms = some s) (hEA : ErrorAgreesInt X errName)
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256])
    (hlv : lv ∈ I) (hlvc : lv.c = v) (hlvm : lv.m = some s.inM)
    (hlt : lt ∈ I) (hltc : lt.c = t) (htS : t ∉ S.cnames) (htM : t ∉ memCnames M)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M
      (intReplace I t ⟨some s.outM, t, N⟩) true false md ms (callStmt [t] g [v]) :=
  stmtOKN_captureVoid (stmtOKN_signedToInt_raw hlk hfn hm hEA hdecl hfields hlv hlvc hlvm hlt hltc htS htM hfS hfM hfI hfSv) rfl

/-! ## Checked signed subtraction equivalence (`checkedSignedSub_equiv`) -/

private theorem signedToWord_eq {z : Int} (hlo : -2 ^ 255 ≤ z) (hhi : z < 2 ^ 255) :
    SolidCore.Solidity.Shared.signedToWord z =
      if 0 ≤ z then z.toNat else (z + 2 ^ 256).toNat := by
  have hsz : EvmYul.UInt256.size = 2 ^ 256 := rfl
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  unfold SolidCore.Solidity.Shared.signedToWord SolidCore.Solidity.Shared.ofEvmWord
  cases z with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast] at hlo hhi ⊢
      have hn : n < 2 ^ 256 := by omega
      have hge : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
      simp only [EvmYul.UInt256.toSigned, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat,
        BitVec.toNat_ofNat, SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt hn,
        hge, ↓reduceIte, Int.toNat_natCast]
  | negSucc n =>
      have hn : 2 ^ 256 - 1 - n < 2 ^ 256 := by omega
      have hneg : ¬ ((0 : Int) ≤ Int.negSucc n) := by omega
      simp only [EvmYul.UInt256.toSigned, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, hsz,
        BitVec.toNat_ofNat, SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt hn, hneg, ↓reduceIte]
      have hcast : Int.negSucc n = -((n : Int) + 1) := rfl
      have hpos : -((n : Int) + 1) + (2 ^ 256 : Int) = ((2 ^ 256 - 1 - n : Nat) : Int) := by omega
      rw [hcast, hpos, Int.toNat_natCast]

private theorem subWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.subWord a b = (a + 2 ^ 256 - b) % 2 ^ 256 := by
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  unfold SolidCore.Solidity.Shared.subWord SolidCore.Solidity.Shared.liftEvmBinary
    SolidCore.Solidity.Shared.ofEvmWord SolidCore.Solidity.Shared.toEvmWord
    SolidCore.Solidity.Shared.norm
  rw [hwm, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  simp only [EvmYul.UInt256.sub, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_mod]
  have hadd : 2 ^ 256 - b + a = a + 2 ^ 256 - b := by omega
  rw [hadd]

private theorem signedSub_cases {a b d : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hd1 : a ≥ b → d = a - b) (hd2 : a < b → d = a + 2 ^ 256 - b) :
    let sa : Int := if a < 2 ^ 255 then a else (a : Int) - 2 ^ 256
    let sb : Int := if b < 2 ^ 255 then b else (b : Int) - 2 ^ 256
    let sd : Int := if d < 2 ^ 255 then d else (d : Int) - 2 ^ 256
    (sb < 0 → (sa - sb ≥ 2 ^ 255 ↔ sd < sa) ∧ sa - sb ≥ -2 ^ 255) ∧
    (0 ≤ sb → (sa - sb < -2 ^ 255 ↔ sd > sa) ∧ sa - sb < 2 ^ 255) ∧
    (-2 ^ 255 ≤ sa - sb → sa - sb < 2 ^ 255 →
      (if 0 ≤ sa - sb then (sa - sb).toNat else (sa - sb + 2 ^ 256).toNat) = d) := by
  intro sa sb sd
  by_cases ha1 : a < 2 ^ 255 <;> by_cases hb1 : b < 2 ^ 255 <;> by_cases hab : a ≥ b <;> by_cases hdLt : d < 2 ^ 255
  all_goals
    have hdEq : (a ≥ b ∧ d = a - b) ∨ (a < b ∧ d = a + 2 ^ 256 - b) :=
      if h : a ≥ b then .inl ⟨h, hd1 h⟩ else .inr ⟨by omega, hd2 (by omega)⟩
    have hsa : sa = if a < 2 ^ 255 then (a : Int) else (a : Int) - 2 ^ 256 := rfl
    have hsb : sb = if b < 2 ^ 255 then (b : Int) else (b : Int) - 2 ^ 256 := rfl
    have hsd : sd = if d < 2 ^ 255 then (d : Int) else (d : Int) - 2 ^ 256 := rfl
    simp only [ha1, hb1, hdLt, ↓reduceIte] at hsa hsb hsd
    rw [hsa, hsb, hsd]
    refine ⟨fun _ => ⟨⟨fun _ => by omega, fun _ => by omega⟩, by omega⟩,
            fun _ => ⟨⟨fun _ => by omega, fun _ => by omega⟩, by omega⟩,
            fun _ _ => by split <;> omega⟩

private theorem signedValue_sub_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    let sa := SolidCore.Solidity.Shared.signedValue a
    let sb := SolidCore.Solidity.Shared.signedValue b
    let sd := SolidCore.Solidity.Shared.signedValue diff
    (sb < 0 → (sa - sb ≥ 2 ^ 255 ↔ sd < sa) ∧ sa - sb ≥ -2 ^ 255) ∧
    (0 ≤ sb → (sa - sb < -2 ^ 255 ↔ sd > sa) ∧ sa - sb < 2 ^ 255) ∧
    (-2 ^ 255 ≤ sa - sb → sa - sb < 2 ^ 255 →
      (if 0 ≤ sa - sb then (sa - sb).toNat else (sa - sb + 2 ^ 256).toNat) = diff) := by
  intro diff sa sb sd
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hd1 : a ≥ b → diff = a - b := fun h => by
    have : a + 2 ^ 256 - b = (a - b) + 2 ^ 256 := by omega
    rw [show diff = (a + 2 ^ 256 - b) % 2 ^ 256 from rfl, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd2 : a < b → diff = a + 2 ^ 256 - b := fun h => by
    rw [show diff = (a + 2 ^ 256 - b) % 2 ^ 256 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h := signedSub_cases ha hb hd1 hd2
  dsimp only at h
  rwa [show sa = _ from signedValue_eq ha, show sb = _ from signedValue_eq hb,
       show sd = _ from signedValue_eq hdiffLt]

/-- **Exact signed subtraction overflow equivalence**: for ALL `a, b < 2^256`, SolidCore's
    `checkedSignedSub true a b` returns `.ok ((a + 2^256 - b) % 2^256)` iff the model's
    `slt`/`sgt` guard passes, and `.error .overflow` iff the model panics with `0x11`. -/
theorem checkedSignedSub_equiv {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    let ovf :=
      if SolidCore.Solidity.Shared.signedValue b < 0 then
        decide (SolidCore.Solidity.Shared.signedValue diff < SolidCore.Solidity.Shared.signedValue a)
      else
        decide (SolidCore.Solidity.Shared.signedValue diff > SolidCore.Solidity.Shared.signedValue a)
    checkedSignedSub true a b = if ovf then .error .overflow else .ok diff := by
  intro diff ovf
  have hmin : signedIntMin = -(2 ^ 255 : Int) := by decide
  have hmax : signedIntMax = 2 ^ 255 - 1 := by decide
  obtain ⟨hneg, hpos, hval⟩ := signedValue_sub_eq ha hb
  unfold checkedSignedSub checkedSignedWord
  by_cases hlt0 : SolidCore.Solidity.Shared.signedValue b < 0
  · obtain ⟨hiff, hlo⟩ := hneg hlt0; simp only [ovf, hlt0, ↓reduceIte]
    by_cases hsd : SolidCore.Solidity.Shared.signedValue diff < SolidCore.Solidity.Shared.signedValue a
    · have := hiff.mpr hsd; simp only [hsd, decide_true, ↓reduceIte]
      have hnr : signedInt256InRange (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b) = false := by
        simp only [signedInt256InRange, hmin, hmax, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnr, Bool.not_false, Bool.and_self, ↓reduceIte]
    · have hhi : SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b < 2 ^ 255 := by
        have : ¬ (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b ≥ 2 ^ 255) := fun h => hsd (hiff.mp h); omega
      simp only [hsd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hir : signedInt256InRange (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b) = true := by
        simp only [signedInt256InRange, hmin, hmax, Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hir, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, signedToWord_eq hlo hhi, hval hlo hhi]; rfl
  · obtain ⟨hiff, hhi⟩ := hpos (by omega); simp only [ovf, hlt0, ↓reduceIte]
    by_cases hsd : SolidCore.Solidity.Shared.signedValue diff > SolidCore.Solidity.Shared.signedValue a
    · have := hiff.mpr hsd; simp only [hsd, decide_true, ↓reduceIte]
      have hnr : signedInt256InRange (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b) = false := by
        simp only [signedInt256InRange, hmin, hmax, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnr, Bool.not_false, Bool.and_self, ↓reduceIte]
    · have hlo : -2 ^ 255 ≤ SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b := by
        have : ¬ (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b < -2 ^ 255) := fun h => hsd (hiff.mp h); omega
      simp only [hsd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hir : signedInt256InRange (SolidCore.Solidity.Shared.signedValue a - SolidCore.Solidity.Shared.signedValue b) = true := by
        simp only [signedInt256InRange, hmin, hmax, Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hir, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, signedToWord_eq hlo hhi, hval hlo hhi]; rfl

/-! ## `signedDiff(uintU, uintU) returns (intN)` (`stmtOKN_signedDelta`) -/

/-- Exact SolidCore body of `signedDiff(uintU newValue, uintU oldValue) returns (intN result)`. -/
def signedDeltaBody (pNew pOld rRes hoistV argV retV toIntFn : String) (U N : Nat) : CStmt :=
  .block [
    .assign (.var pNew) (.castOp .uintCleanup U (.var pNew)),
    .assign (.var pOld) (.castOp .uintCleanup U (.var pOld)),
    .skip,
    .block [
      .varDecl .int256 hoistV none,
      .block [
        .varDecl .int256 argV (some (.castOp .intCleanup 256 (.castOp .intCleanup 256
          (.binary .sub
            (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pNew)))))
            (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pOld))))))))),
        .varDecl .int256 retV none,
        .captureReturn [retV] (.internalCall [retV] toIntFn [.var argV]),
        .assign (.var hoistV) (.var retV)
      ],
      .assign (.var rRes) (.castOp .intCast N (.castOp .intCast N (.castOp .intCleanup N (.var hoistV))))
    ]
  ]

/-- Match `signedDeltaBody` structurally, returning `(hoistV, argV, retV, toIntFn)`. -/
def matchSignedDeltaBody? (pNew pOld rRes : String) (U N : Nat) :
    CStmt → Option (String × String × String × String)
  | .block [
      .assign (.var pN1) (.castOp .uintCleanup U1 (.var pN2)),
      .assign (.var pO1) (.castOp .uintCleanup U2 (.var pO2)),
      .skip,
      .block [
        .varDecl .int256 hoistV none,
        .block [
          .varDecl .int256 argV (some (.castOp .intCleanup 256 (.castOp .intCleanup 256
            (.binary .sub
              (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U3 (.var pN3)))))
              (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U4 (.var pO3))))))))),
          .varDecl .int256 retV none,
          .captureReturn [retV1] (.internalCall [retV2] toIntFn [.var argV1]),
          .assign (.var hoistV1) (.var retV3)
        ],
        .assign (.var rR1) (.castOp .intCast N1 (.castOp .intCast N2 (.castOp .intCleanup N3 (.var hoistV2))))
      ]
    ] =>
      if pN1 == pNew && pN2 == pNew && pN3 == pNew && pO1 == pOld && pO2 == pOld && pO3 == pOld &&
          rR1 == rRes && hoistV1 == hoistV && hoistV2 == hoistV && argV1 == argV &&
          retV1 == retV && retV2 == retV && retV3 == retV &&
          U1 == U && U2 == U && U3 == U && U4 == U && N1 == N && N2 == N && N3 == N then
        some (hoistV, argV, retV, toIntFn)
      else none
  | _ => none

private theorem matchSignedDeltaBody?_eq {pNew pOld rRes hoistV argV retV toIntFn : String}
    {U N : Nat} {s : CStmt} (h : matchSignedDeltaBody? pNew pOld rRes U N s = some (hoistV, argV, retV, toIntFn)) :
    s = signedDeltaBody pNew pOld rRes hoistV argV retV toIntFn U N := by
  unfold matchSignedDeltaBody? at h; split at h; swap; cases h
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
  rfl

/-- Check that `G` is a `signedDiff(uintU, uintU) returns (intN)` callee delegating to `SafeCast.toIntN`. -/
def isSignedDeltaFn (table : FunctionTable) (U N : Nat) (errName : String) (G : InternalFunction) : Bool :=
  match G.params, G.returns with
  | [pNew, pOld], [rRes] =>
      match pNew.ty, pOld.ty, rRes.ty, matchSignedDeltaBody? pNew.name pOld.name rRes.name U N G.body with
      | .uint256, .uint256, .int256, some (hoistV, argV, retV, toIntFn) =>
          match table.lookup? toIntFn with
          | some GtoInt =>
              decide (0 < U ∧ U < 255 ∧ 0 < N ∧ N < 256 ∧ N % 8 = 0) &&
              !pNew.isStorageRef && !pOld.isStorageRef && !rRes.isStorageRef &&
              decide ([pNew.name, pOld.name, rRes.name, hoistV, argV, retV].Nodup) &&
              isSignedToIntFn N errName GtoInt
          | none => false
      | _, _, _, _ => false
  | _, _ => false

/-- Parsed model lowering of `signedDiff(uintU, uintU) returns (intN)`. -/
structure SignedDeltaM where
  resV : String
  aU : String
  bU : String
  diffV : String
  tmpV : String
  mNew : String
  mOld : String
  mOut : String
  toInt : SignedToIntM

def SignedDeltaM.wr (s : SignedDeltaM) : List String :=
  [s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM] ++ s.toInt.wr ++ [s.mOut]

def SignedDeltaM.preStmts (U : Nat) (s : SignedDeltaM) : List VeritySolidCore.Direct.MStmt :=
  [.letVar s.resV (.literal 0),
   .letVar s.aU (.bitAnd (.localVar s.mNew) (.literal (2 ^ U - 1))),
   .letVar s.bU (.bitAnd (.localVar s.mOld) (.literal (2 ^ U - 1))),
   .letVar s.diffV (.sub (.localVar s.aU) (.localVar s.bU)),
   .letVar s.tmpV (.literal 0),
   .ite (.slt (.localVar s.bU) (.literal 0))
     [.ite (.slt (.localVar s.diffV) (.localVar s.aU)) [.panic .arithmeticOverflow] [.assignVar s.tmpV (.localVar s.diffV)]]
     [.ite (.sgt (.localVar s.diffV) (.localVar s.aU)) [.panic .arithmeticOverflow] [.assignVar s.tmpV (.localVar s.diffV)]],
   .letVar s.toInt.inM (.localVar s.tmpV)]

def SignedDeltaM.stmts (U N : Nat) (errName : String) (s : SignedDeltaM) :
    List VeritySolidCore.Direct.MStmt :=
  s.preStmts U ++ s.toInt.stmts N errName ++
    [.assignVar s.resV (.localVar s.toInt.outM), .letVar s.mOut (.localVar s.resV)]

/-- Match the 17-statement model lowering of `signedDiff(uintU, uintU) returns (intN)`. -/
def matchSignedDeltaM? (U N : Nat) (errName : String) :
    List VeritySolidCore.Direct.MStmt → Option SignedDeltaM
  | .letVar resV (.literal 0) ::
    .letVar aU (.bitAnd (.localVar mNew) (.literal mask1)) ::
    .letVar bU (.bitAnd (.localVar mOld) (.literal mask2)) ::
    .letVar diffV (.sub (.localVar aU1) (.localVar bU1)) ::
    .letVar tmpV (.literal 0) ::
    .ite (.slt (.localVar bU2) (.literal 0))
      [.ite (.slt (.localVar diffV1) (.localVar aU2)) [.panic .arithmeticOverflow] [.assignVar tmpV1 (.localVar diffV2)]]
      [.ite (.sgt (.localVar diffV3) (.localVar aU3)) [.panic .arithmeticOverflow] [.assignVar tmpV2 (.localVar diffV4)]] ::
    .letVar vIn (.localVar tmpV3) ::
    rest =>
      let mask := 2 ^ U - 1
      match rest.drop 8 with
      | [.assignVar resV1 (.localVar toIntOut1), .letVar mOut (.localVar resV2)] =>
          match matchSignedToIntM? N errName (rest.take 8) with
          | some sI =>
              if decide (0 < U ∧ U < 255) && mask1 == mask && mask2 == mask &&
                  aU == aU1 && aU == aU2 && aU == aU3 && bU == bU1 && bU == bU2 &&
                  diffV == diffV1 && diffV == diffV2 && diffV == diffV3 && diffV == diffV4 &&
                  tmpV == tmpV1 && tmpV == tmpV2 && tmpV == tmpV3 &&
                  vIn == sI.inM && sI.outM == toIntOut1 && resV == resV1 && resV == resV2 &&
                  decide ([mNew, resV, aU, bU, diffV, tmpV, vIn].Nodup) &&
                  decide ([mOld, resV, aU, bU, diffV, tmpV, vIn].Nodup) then
                some ⟨resV, aU, bU, diffV, tmpV, mNew, mOld, mOut, sI⟩
              else none
          | none => none
      | _ => none
  | _ => none

private theorem isSignedDeltaFn_inv {table : FunctionTable} {U N : Nat} {errName : String}
    {G : InternalFunction} (h : isSignedDeltaFn table U N errName G = true) :
    ∃ pNew pOld rRes hoistV argV retV toIntFn GtoInt,
      G.params = [pNew, pOld] ∧ G.returns = [rRes] ∧
      table.lookup? toIntFn = some GtoInt ∧ isSignedToIntFn N errName GtoInt = true ∧
      0 < U ∧ U < 255 ∧ 0 < N ∧ N < 256 ∧ N % 8 = 0 ∧
      pNew.isStorageRef = false ∧ pOld.isStorageRef = false ∧ rRes.isStorageRef = false ∧
      pNew.ty = .uint256 ∧ pOld.ty = .uint256 ∧ rRes.ty = .int256 ∧
      [pNew.name, pOld.name, rRes.name, hoistV, argV, retV].Nodup ∧
      G.body = signedDeltaBody pNew.name pOld.name rRes.name hoistV argV retV toIntFn U N := by
  unfold isSignedDeltaFn at h; split at h; swap; cases h
  rename_i pNew pOld rRes hp hr
  split at h; swap; cases h; rename_i hoistV argV retV toIntFn hp1ty hp2ty hrty hmb
  split at h; swap; cases h; rename_i GtoInt hlkI
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hU0, hU255, h0, h256, h8⟩, hp1ns⟩, hp2ns⟩, hrns⟩, hnd⟩, hfnI⟩ := h
  exact ⟨pNew, pOld, rRes, hoistV, argV, retV, toIntFn, GtoInt, hp, hr, hlkI, hfnI,
    hU0, hU255, h0, h256, h8, hp1ns, hp2ns, hrns, hp1ty, hp2ty, hrty, hnd, matchSignedDeltaBody?_eq hmb⟩

private theorem matchSignedDeltaM?_inv {U N : Nat} {errName : String}
    {ms : List VeritySolidCore.Direct.MStmt} {s : SignedDeltaM}
    (hm : matchSignedDeltaM? U N errName ms = some s) :
    ms = s.stmts U N errName ∧ matchSignedToIntM? N errName (s.toInt.stmts N errName) = some s.toInt ∧
      0 < U ∧ U < 255 ∧
      [s.mNew, s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM].Nodup ∧
      [s.mOld, s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM].Nodup := by
  unfold matchSignedDeltaM? at hm; split at hm; swap; cases hm
  rename_i resV aU mNew mask1 bU mOld mask2 diffV aU1 bU1 tmpV bU2 diffV1 aU2 tmpV1 diffV2
    diffV3 aU3 tmpV2 diffV4 vIn tmpV3 rest
  dsimp only at hm; split at hm; swap; cases hm; rename_i resV1 toIntOut1 mOut resV2 hdrop
  split at hm; swap; cases hm; rename_i sI htake
  split at hm; swap; cases hm; rename_i hc; cases hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hU0, hU255⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hnd1⟩, hnd2⟩ := hc
  obtain ⟨htakeEq, _⟩ := matchSignedToIntM?_inv htake
  have hrest : rest = sI.stmts N errName ++ [.assignVar resV (.localVar sI.outM), .letVar mOut (.localVar resV)] := by
    rw [← List.take_append_drop 8 rest, htakeEq, hdrop]
  exact ⟨by simp [SignedDeltaM.stmts, SignedDeltaM.preStmts, hrest], htakeEq ▸ htake, hU0, hU255, hnd1, hnd2⟩

private theorem int256_ofNat_toInt {w : Nat} (hw : w < 2 ^ 256) :
    (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat w) : Int) =
      SolidCore.Solidity.Shared.signedValue w := by
  have hsb : Verity.Core.Int256.signBit = 2 ^ 255 := rfl
  have hmod : Verity.Core.Int256.modulus = 2 ^ 256 := rfl
  have humod : Verity.Core.Uint256.modulus = 2 ^ 256 := rfl
  rw [signedValue_eq hw]
  simp only [Verity.Core.Int256.toInt, Verity.Core.Int256.ofUint256, Verity.Core.Uint256.ofNat,
    hsb, hmod, humod, Nat.mod_eq_of_lt hw]
  rfl

private theorem delta_guards_zero {a b : Nat} (ha255 : a < 2 ^ 255) (hb255 : b < 2 ^ 255) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    Denote.boolWord (decide ((Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat b) : Int) <
      (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat 0) : Int))) = 0 ∧
    Denote.boolWord (decide ((Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat a) : Int) <
      (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat diff) : Int))) = 0 := by
  intro diff
  have ha256 : a < 2 ^ 256 := lt_trans ha255 (by decide)
  have hb256 : b < 2 ^ 256 := lt_trans hb255 (by decide)
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rw [int256_ofNat_toInt hb256, int256_ofNat_toInt (by decide : 0 < 2 ^ 256),
    int256_ofNat_toInt ha256, int256_ofNat_toInt hdiffLt]
  have hsbEq : SolidCore.Solidity.Shared.signedValue b = (b : Int) := by rw [signedValue_eq hb256, if_pos hb255]
  have hsaEq : SolidCore.Solidity.Shared.signedValue a = (a : Int) := by rw [signedValue_eq ha256, if_pos ha255]
  have hzEq : SolidCore.Solidity.Shared.signedValue 0 = 0 := by rw [signedValue_eq (by decide), if_pos (by decide)]; rfl
  have hno : ¬ (SolidCore.Solidity.Shared.signedValue a < SolidCore.Solidity.Shared.signedValue diff) := fun hgt => by
    have := ((signedValue_sub_eq ha256 hb256).2.1 (by omega)).1.mpr hgt; omega
  exact ⟨by rw [hsbEq, hzEq]; simp [Denote.boolWord, show ¬ ((b : Int) < 0) by omega],
    by simp [Denote.boolWord, hno]⟩

private theorem uint256_and_mask_eq {U x : Nat} (hU : U < 255) (hx : x < 2 ^ U) :
    ((Verity.Core.Uint256.ofNat x).and (Verity.Core.Uint256.ofNat (2 ^ U - 1))).val = x := by
  have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  have hpow : 2 ^ U < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) hU
  have hx256 : x < 2 ^ 256 := lt_trans (lt_trans hx hpow) (by decide)
  have hm256 : 2 ^ U - 1 < 2 ^ 256 := lt_trans (by omega : 2 ^ U - 1 < 2 ^ 255) (by decide)
  simp only [Verity.Core.Uint256.and, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod,
    Nat.mod_eq_of_lt hx256, Nat.mod_eq_of_lt hm256]
  change (x &&& (2 ^ U - 1)) % 2 ^ 256 = x
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx256]

private theorem uint256_sub_mod_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a - Verity.Core.Uint256.ofNat b).val = (a + 2 ^ 256 - b) % 2 ^ 256 := by
  have humod : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  show (Verity.Core.Uint256.sub (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val = _
  by_cases hba : b ≤ a
  · simp only [Verity.Core.Uint256.sub, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hba, ↓reduceIte, Nat.mod_eq_of_lt (show a - b < 2 ^ 256 by omega)]
    rw [show a + 2 ^ 256 - b = (a - b) + 2 ^ 256 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [Verity.Core.Uint256.sub, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, humod,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hba, ↓reduceIte, show 2 ^ 256 - (b - a) = a + 2 ^ 256 - b by omega]

private theorem exec_signedDelta_prefix {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {U : Nat} {s : SignedDeltaM}
    (hU255 : U < 255)
    (hnd1 : [s.mNew, s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM].Nodup)
    (hnd2 : [s.mOld, s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM].Nodup)
    (haU : lookupValue d.bindings s.mNew < 2 ^ U) (hbU : lookupValue d.bindings s.mOld < 2 ^ U) :
    let diff := (lookupValue d.bindings s.mNew + 2 ^ 256 - lookupValue d.bindings s.mOld) % 2 ^ 256
    ∃ bs, execStmtList oracle fields d (s.preStmts U) = .continue { d with bindings := bs } ∧
      lookupValue bs s.toInt.inM = diff ∧
      ∀ u, u ∉ [s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM] →
        lookupValue bs u = lookupValue d.bindings u := by
  intro diff
  set a := lookupValue d.bindings s.mNew; set b := lookupValue d.bindings s.mOld
  have hpow : 2 ^ U < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) hU255
  have ha255 : a < 2 ^ 255 := lt_trans haU hpow; have hb255 : b < 2 ^ 255 := lt_trans hbU hpow
  have hmaskLt : 2 ^ U - 1 < 2 ^ 256 := lt_trans (by omega : 2 ^ U - 1 < 2 ^ 255) (by decide)
  have hmaskA := uint256_and_mask_eq hU255 haU
  have hmaskB := uint256_and_mask_eq hU255 hbU
  have hsubMod := uint256_sub_mod_eq (lt_trans ha255 (by decide)) (lt_trans hb255 (by decide))
  obtain ⟨hsltB, hsgtD⟩ := delta_guards_zero ha255 hb255
  have hw0 : wordNormalize 0 = 0 := wordNormalize_lt (by decide)
  have hwM : wordNormalize (2 ^ U - 1) = 2 ^ U - 1 := wordNormalize_lt hmaskLt
  have haEq : lookupValue d.bindings s.mNew = a := rfl
  have hbEq : lookupValue d.bindings s.mOld = b := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1 hnd2
  obtain ⟨⟨hmr, _, _, _, _, _⟩, _, ⟨hab, had, hat, _⟩, ⟨hbd, hbt, _⟩, ⟨hdt, _⟩, _⟩ := hnd1
  obtain ⟨⟨hor, hoa, _, _, _, _⟩, _⟩ := hnd2
  let bsF := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue d.bindings
    s.resV 0) s.aU a) s.bU b) s.diffV diff) s.tmpV 0) s.tmpV diff) s.toInt.inM diff
  have hx : execStmtList oracle fields d (s.preStmts U) = .continue { d with bindings := bsF } := by
    simp only [SignedDeltaM.preStmts, execStmtList, execStmt, Denote.evalExpr, hw0, hwM,
      Option.bind_some, bind, pure, lookupValue_bindValue_eq,
      lookupValue_bindValue_other _ _ hmr, lookupValue_bindValue_other _ _ hor, lookupValue_bindValue_other _ _ hoa,
      lookupValue_bindValue_other _ _ hab, lookupValue_bindValue_other _ _ hbd, lookupValue_bindValue_other _ _ hbt,
      lookupValue_bindValue_other _ _ had, lookupValue_bindValue_other _ _ hat, lookupValue_bindValue_other _ _ hdt,
      haEq, hbEq, hmaskA, hmaskB, hsubMod, hsltB, hsgtD, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨bsF, hx, lookupValue_bindValue_eq _ _ _, fun u hu => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  simp only [bsF, lookupValue_bindValue_other _ _ h6, lookupValue_bindValue_other _ _ h5, lookupValue_bindValue_other _ _ h4,
    lookupValue_bindValue_other _ _ h3, lookupValue_bindValue_other _ _ h2, lookupValue_bindValue_other _ _ h1]

private theorem eval_signedDelta_sub_ok {ctx : Context} {U a b : Nat}
    (hU0 : 0 < U) (hU255 : U < 255) (ha : a < 2 ^ U) (hb : b < 2 ^ U) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    uintCleanup? ctx.checked U (.word a) = .ok (.word a) ∧
    uintCleanup? ctx.checked U (.word b) = .ok (.word b) ∧
    uintCast? U (.word a) = .ok (.word a) ∧ uintCast? 256 (.word a) = .ok (.word a) ∧
    uintCast? U (.word b) = .ok (.word b) ∧ uintCast? 256 (.word b) = .ok (.word b) ∧
    intCast? 256 (.word a) = .ok (.int a) ∧ intCast? 256 (.word b) = .ok (.int b) ∧
    checkedSignedSub ctx.checked a b = .ok diff := by
  intro diff
  have hpow : 2 ^ U < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) hU255
  have ha255 : a < 2 ^ 255 := lt_trans ha hpow
  have hb255 : b < 2 ^ 255 := lt_trans hb hpow
  have ha256 : a < 2 ^ 256 := lt_trans ha255 (by decide)
  have hb256 : b < 2 ^ 256 := lt_trans hb255 (by decide)
  have hUle : U ≤ 256 := by omega
  have hwm : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl
  have hmin : signedIntMin = -(2 ^ 255 : Int) := by decide
  have hmax : signedIntMax = 2 ^ 255 - 1 := by decide
  have huc : ∀ (k w : Nat), 0 < k → k ≤ 256 → w < 2 ^ k → w < 2 ^ 256 →
      uintCast? k (.word w) = .ok (.word w) ∧ uintCleanup? ctx.checked k (.word w) = .ok (.word w) := fun k w hk0 hkle hwk hw256 =>
    ⟨by simp only [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm, hwm, hk0, hkle,
        Nat.mod_eq_of_lt hw256, Nat.mod_eq_of_lt hwk, bind, Except.bind, decide_true, Bool.and_self, ↓reduceIte],
     by simp only [uintCleanup?, uintCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm, hwm, hk0, hkle,
        Nat.mod_eq_of_lt hw256, Nat.mod_eq_of_lt hwk, hwk, bind, Except.bind, decide_true, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]⟩
  have hic : ∀ (w : Nat), w < 2 ^ 255 → w < 2 ^ 256 → intCast? 256 (.word w) = .ok (.int w) := fun w hw255 hw256 => by
    have hnot : ¬ (2 ^ (256 - 1) ≤ w) := Nat.not_le.mpr hw255
    simp only [intCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm, hwm, Nat.mod_eq_of_lt hw256,
      hnot, bind, Except.bind, decide_true, Bool.and_self, ↓reduceIte, show 0 < 256 by decide, show 256 ≤ 256 by decide]
  refine ⟨(huc U a hU0 hUle ha ha256).2, (huc U b hU0 hUle hb hb256).2, (huc U a hU0 hUle ha ha256).1,
    (huc 256 a (by decide) (Nat.le_refl _) ha256 ha256).1, (huc U b hU0 hUle hb hb256).1,
    (huc 256 b (by decide) (Nat.le_refl _) hb256 hb256).1, hic a ha255 ha256, hic b hb255 hb256, ?_⟩
  have hsa : SolidCore.Solidity.Shared.signedValue a = (a : Int) := by rw [signedValue_eq ha256, if_pos ha255]
  have hsb : SolidCore.Solidity.Shared.signedValue b = (b : Int) := by rw [signedValue_eq hb256, if_pos hb255]
  have hir : signedInt256InRange ((a : Int) - b) = true := by simp only [signedInt256InRange, hmin, hmax, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hlo : -(2 ^ 255 : Int) ≤ (a : Int) - b := by omega
  have hhi : (a : Int) - b < 2 ^ 255 := by omega
  have hval := (signedValue_sub_eq ha256 hb256).2.2 (by rw [hsa, hsb]; exact hlo) (by rw [hsa, hsb]; exact hhi)
  rw [hsa, hsb] at hval
  cases hchk : ctx.checked
  · simp only [checkedSignedSub, checkedSignedWord, Bool.false_and, Bool.false_eq_true, ↓reduceIte, subWord_eq ha256 hb256]; rfl
  · simp only [checkedSignedSub, checkedSignedWord, hsa, hsb, hir, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, signedToWord_eq hlo hhi, hval]; rfl

private theorem eval_signedDelta_setup {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {pNew pOld rRes hoistV argV retV : String} {U a b : Nat}
    (hU0 : 0 < U) (hU255 : U < 255) (ha : a < 2 ^ U) (hb : b < 2 ^ U)
    (hnd : [pNew, pOld, rRes, hoistV, argV, retV].Nodup)
    (hfr : rt.locals = [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]]) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    let rt1 := rt.pushScope
    let rtH := rt1.pushScope.declareLocal hoistV (.int 0)
    let rtA := (rtH.pushScope.declareLocal argV (.int diff)).declareLocal retV (.int 0)
    StmtEvalsA ans table ctx rt1 (.assign (.var pNew) (.castOp .uintCleanup U (.var pNew))) (.normal rt1) ∧
    StmtEvalsA ans table ctx rt1 (.assign (.var pOld) (.castOp .uintCleanup U (.var pOld))) (.normal rt1) ∧
    StmtEvalsA ans table ctx rtH.pushScope
      (.varDecl .int256 argV (some (.castOp .intCleanup 256 (.castOp .intCleanup 256
        (.binary .sub
          (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pNew)))))
          (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pOld))))))))))
      (.normal (rtH.pushScope.declareLocal argV (.int diff))) ∧
    Expr.evalRefArgList ctx rtA [.var argV] = pure ([.int diff], rtA) := by
  intro diff rt1 rtH rtA
  obtain ⟨huClA, huClB, huCaA, huCaA2, huCaB, huCaB2, hiCaA, hiCaB, hsubOk⟩ := eval_signedDelta_sub_ok (ctx := ctx) hU0 hU255 ha hb
  have ha256 : a < 2 ^ 256 := lt_trans ha (Nat.pow_lt_pow_right (by decide) (by omega))
  have hb256 : b < 2 ^ 256 := lt_trans hb (Nat.pow_lt_pow_right (by decide) (by omega))
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hpo, _, hph, _, _⟩, ⟨_, hoh, _, _⟩, _, _, ⟨hat, _⟩⟩ := hnd
  have hp1 : rt1.lookupLocal? pNew = some (.word a) := by simp [rt1, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr]
  have ho1 : rt1.lookupLocal? pOld = some (.word b) := by simp [rt1, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, hpo]
  have hp3 : rtH.pushScope.lookupLocal? pNew = some (.word a) := by simp [rtH, rt1, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, Ne.symm hph]
  have ho3 : rtH.pushScope.lookupLocal? pOld = some (.word b) := by simp [rtH, rt1, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr, Ne.symm hoh, hpo]
  have haA : rtA.lookupLocal? argV = some (.int diff) := by simp [rtA, rtH, rt1, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Ne.symm hat]
  have heSub : ExprEvals ctx rtH.pushScope (.castOp .intCleanup 256 (.castOp .intCleanup 256
      (.binary .sub
        (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pNew)))))
        (.castOp .intCleanup 256 (.castOp .intCast 256 (.castOp .uintCast 256 (.castOp .uintCast U (.var pOld)))))))) (.int diff) rtH.pushScope :=
    exprEvals_intCleanup (exprEvals_intCleanup (exprEvals_sub
      (exprEvals_intCleanup (exprEvals_intCast (exprEvals_uintCast (exprEvals_uintCast
        (exprEvals_var_scalar hp3 (by simp [Runtime.lookupStorageBase?, hp3]) rfl) huCaA) huCaA2) hiCaA) (intCleanup_256_id ha256))
      (exprEvals_intCleanup (exprEvals_intCast (exprEvals_uintCast (exprEvals_uintCast
        (exprEvals_var_scalar ho3 (by simp [Runtime.lookupStorageBase?, ho3]) rfl) huCaB) huCaB2) hiCaB) (intCleanup_256_id hb256))
      (by simp only [BinaryOp.apply, BinaryOp.applySignedWord, Value.forceAbiLazy, bind, Except.bind, Functor.map, Except.map, hsubOk]; rfl))
      (intCleanup_256_id hdiffLt)) (intCleanup_256_id hdiffLt)
  refine ⟨stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hp1]) (by simp [Runtime.lookupStorageBase?, hp1]) (by simp [hp1]) rfl
      (exprEvals_uintCleanup (exprEvals_var_scalar hp1 (by simp [Runtime.lookupStorageBase?, hp1]) rfl) huClA)
      (by simp [rt1, Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr]),
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, ho1]) (by simp [Runtime.lookupStorageBase?, ho1]) (by simp [ho1]) rfl
      (exprEvals_uintCleanup (exprEvals_var_scalar ho1 (by simp [Runtime.lookupStorageBase?, ho1]) rfl) huClB)
      (by simp [rt1, Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, hfr, hpo]),
    stmtEvalsA_varDecl_some (exprEvals_to_A ans heSub) (by simp [Ty.coerceValue?]),
    evalRefArgList_one_scalar haA (by simp [Runtime.lookupStorageBase?, haA]) (by simp [Runtime.lookupMemoryRef?, haA]) rfl⟩

private theorem eval_signedDelta_body_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rtI : Runtime} {pNew pOld rRes hoistV argV retV toIntFn errName : String} {U N a b : Nat} {GtoInt : InternalFunction} {p r : BindingDecl}
    (hU0 : 0 < U) (hU255 : U < 255) (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0) (ha : a < 2 ^ U) (hb : b < 2 ^ U)
    (hnd : [pNew, pOld, rRes, hoistV, argV, retV].Nodup) (hlkI : table.lookup? toIntFn = some GtoInt)
    (hG : GtoInt.params = [p] ∧ GtoInt.returns = [r] ∧ p.isStorageRef = false ∧ r.isStorageRef = false ∧ p.ty = .int256 ∧ r.ty = .int256 ∧ GtoInt.body = signedToIntBody p.name r.name errName N)
    (hfr : rt.locals = [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]]) (hse : signExtW N ((a + 2 ^ 256 - b) % 2 ^ 256) = (a + 2 ^ 256 - b) % 2 ^ 256)
    (hIev : StmtEvalsA ans table { ctx with checked := true } { rt with locals := [[(p.name, .int ((a + 2 ^ 256 - b) % 2 ^ 256)), (r.name, .int 0)]] } (signedToIntBody p.name r.name errName N) (.normal rtI))
    (hIlu : rtI.lookupLocal? r.name = some (.int ((a + 2 ^ 256 - b) % 2 ^ 256))) (hIst : rtI.state = rt.state) (hImem : rtI.memory = rt.memory) (hInx : rtI.nextMemory = rt.nextMemory) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    ∃ rt', StmtEvalsA ans table ctx rt (signedDeltaBody pNew pOld rRes hoistV argV retV toIntFn U N) (.normal rt') ∧
      rt'.lookupLocal? rRes = some (.int diff) ∧ rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory := by
  intro diff; obtain ⟨hp, hr, hpns, hrns, hpty, hrty, hgb⟩ := hG
  obtain ⟨hsN, hsO, hsArg, hArgEv⟩ := eval_signedDelta_setup (ans := ans) (table := table) (ctx := ctx) hU0 hU255 ha hb hnd hfr
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hclN := intCleanup_id_of_signed (checked := ctx.checked) h0 h256 h8 hdiffLt hse
  have hcaN : intCast? N (.int diff) = .ok (.int diff) := by rw [intCast_eq_signExtW h0 h256 h8 hdiffLt, hse]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hpo, hpr, _, _, _⟩, ⟨hor, _, _, _⟩, ⟨hrh, _, _⟩, ⟨hha, hht⟩, _⟩ := hnd
  set rtH := rt.pushScope.pushScope.declareLocal hoistV (.int 0)
  set rtA := (rtH.pushScope.declareLocal argV (.int diff)).declareLocal retV (.int 0)
  have hfrI : GtoInt.initialFrame? [.int diff] = some [(p.name, .int diff), (r.name, .int 0)] := by
    simp [InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, BindingDecl.defaultBinding, hp, hr, hrns, hpty, hrty, Ty.coerceValue?, Ty.defaultValue]
  have hcol : collectReturnBindingsRef GtoInt.returns rtI = .ok [.int diff] := by
    simp only [collectReturnBindingsRef, collectReturnBindingsRef.collect, hr, hIlu, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hrty, Ty.coerceValue?, bind, Except.bind]; rfl
  set rtRet : Runtime := { rtI with locals := [(retV, .int diff), (argV, .int diff)] :: [(hoistV, .int 0)] :: [] :: [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]] }
  have hcall : StmtEvalsA ans table ctx rtA (.captureReturn [retV] (.internalCall [retV] toIntFn [.var argV])) (.normal rtRet) :=
    stmtEvalsA_captureReturn_passthrough (stmtEvalsA_internalCall (by rw [hArgEv]; rfl) hlkI hfrI (by rw [hgb]; exact hIev)
      (internalCallFinish_normal hcol (by simp [internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, LocalEnv.declare, Frame.lookup?, Frame.assign?, Value.coerceLike?, rtA, rtH, rtRet, Runtime.pushScope, Runtime.declareLocal, hfr]; rfl))) (by intro _ _ h; cases h)
  set rtH2 : Runtime := { rtI with locals := [(retV, .int diff), (argV, .int diff)] :: [(hoistV, .int diff)] :: [] :: [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]] }
  have hrRet : rtRet.lookupLocal? retV = some (.int diff) := by simp [rtRet, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
  have hhRet : rtRet.lookupLocal? hoistV = some (.int 0) := by simp [rtRet, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Ne.symm hht, Ne.symm hha]
  have hsHoist : StmtEvalsA ans table ctx rtRet (.assign (.var hoistV) (.var retV)) (.normal rtH2) :=
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hhRet]) (by simp [Runtime.lookupStorageBase?, hhRet]) (by simp [hhRet]) (by simp [Runtime.lookupStorageBase?, hrRet])
      (exprEvals_var_scalar hrRet (by simp [Runtime.lookupStorageBase?, hrRet]) rfl)
      (by simp [rtRet, rtH2, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, Ne.symm hht, Ne.symm hha])
  set rtOut : Runtime := { rtI with locals := [(hoistV, .int diff)] :: [] :: [[(pNew, .word a), (pOld, .word b), (rRes, .int diff)]] }
  have hhPop : rtH2.popScope.lookupLocal? hoistV = some (.int diff) := by simp [rtH2, Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
  have hrPop : rtH2.popScope.lookupLocal? rRes = some (.int 0) := by simp [rtH2, Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Ne.symm hrh, hpr, hor]
  have hsRes : StmtEvalsA ans table ctx rtH2.popScope (.assign (.var rRes) (.castOp .intCast N (.castOp .intCast N (.castOp .intCleanup N (.var hoistV))))) (.normal rtOut) :=
    stmtEvalsA_assign_var (by simp [Runtime.lookupMemoryRef?, hrPop]) (by simp [Runtime.lookupStorageBase?, hrPop]) (by simp [hrPop]) rfl
      (exprEvals_intCast (exprEvals_intCast (exprEvals_intCleanup (exprEvals_var_scalar hhPop (by simp [Runtime.lookupStorageBase?, hhPop]) rfl) hclN) hcaN) hcaN)
      (by simp [rtH2, rtOut, Runtime.popScope, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?, Ne.symm hrh, hpr, hor])
  have hvdH : StmtEvalsA ans table ctx rt.pushScope.pushScope (.varDecl .int256 hoistV none) (.normal rtH) := by simpa only [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt.pushScope.pushScope .int256 hoistV
  have hvdR : StmtEvalsA ans table ctx (rtH.pushScope.declareLocal argV (.int diff)) (.varDecl .int256 retV none) (.normal rtA) := by simpa only [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx (rtH.pushScope.declareLocal argV (.int diff)) .int256 retV
  have hMid := stmtEvalsA_block (stmtListEvalsA_cons_normal hvdH (stmtListEvalsA_cons_normal
    (stmtEvalsA_block (stmtListEvalsA_cons_normal hsArg (stmtListEvalsA_cons_normal hvdR (stmtListEvalsA_cons_normal hcall (stmtListEvalsA_cons_normal hsHoist (stmtListEvalsA_nil _ _ _ _))))))
    (stmtListEvalsA_cons_normal hsRes (stmtListEvalsA_nil _ _ _ _))))
  exact ⟨_, stmtEvalsA_block (stmtListEvalsA_cons_normal hsN (stmtListEvalsA_cons_normal hsO (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _) (stmtListEvalsA_cons_normal hMid (stmtListEvalsA_nil _ _ _ _))))),
    by simp [rtOut, Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hpr, hor], hIst, hImem, hInx⟩

private theorem eval_signedDelta_body_rev {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rtI : Runtime} {pNew pOld rRes hoistV argV retV toIntFn errName : String} {U N a b : Nat}
    {GtoInt : InternalFunction} {p r : BindingDecl}
    (hU0 : 0 < U) (hU255 : U < 255) (ha : a < 2 ^ U) (hb : b < 2 ^ U)
    (hnd : [pNew, pOld, rRes, hoistV, argV, retV].Nodup) (hlkI : table.lookup? toIntFn = some GtoInt)
    (hG : GtoInt.params = [p] ∧ GtoInt.returns = [r] ∧ p.isStorageRef = false ∧ r.isStorageRef = false ∧
      p.ty = .int256 ∧ r.ty = .int256 ∧ GtoInt.body = signedToIntBody p.name r.name errName N)
    (hfr : rt.locals = [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]])
    (hIev : StmtEvalsA ans table { ctx with checked := true }
      { rt with locals := [[(p.name, .int ((a + 2 ^ 256 - b) % 2 ^ 256)), (r.name, .int 0)]] }
      (signedToIntBody p.name r.name errName N) (.reverted rtI (.custom errName [.word N, .int ((a + 2 ^ 256 - b) % 2 ^ 256)]))) :
    ∃ rt', StmtEvalsA ans table ctx rt (signedDeltaBody pNew pOld rRes hoistV argV retV toIntFn U N)
      (.reverted rt' (.custom errName [.word N, .int ((a + 2 ^ 256 - b) % 2 ^ 256)])) := by
  set diff := (a + 2 ^ 256 - b) % 2 ^ 256
  obtain ⟨hp, hr, hpns, hrns, hpty, hrty, hgb⟩ := hG
  obtain ⟨hsN, hsO, hsArg, hArgEv⟩ := eval_signedDelta_setup (ans := ans) (table := table) (ctx := ctx) hU0 hU255 ha hb hnd hfr
  set rtH := rt.pushScope.pushScope.declareLocal hoistV (.int 0)
  set rtA := (rtH.pushScope.declareLocal argV (.int diff)).declareLocal retV (.int 0)
  have hfrI : GtoInt.initialFrame? [.int diff] = some [(p.name, .int diff), (r.name, .int 0)] := by
    simp [InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?, BindingDecl.defaultBinding, hp, hr, hrns, hpty, hrty, Ty.coerceValue?, Ty.defaultValue]
  have hcall := stmtEvalsA_captureReturn_passthrough (names := [retV])
    (stmtEvalsA_internalCall_revert (targets := [retV]) (by rw [hArgEv]; rfl) hlkI hfrI (by rw [hgb]; exact hIev))
    (by intro _ _ h; cases h)
  have hvdH : StmtEvalsA ans table ctx rt.pushScope.pushScope (.varDecl .int256 hoistV none) (.normal rtH) := by simpa only [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt.pushScope.pushScope .int256 hoistV
  have hvdR : StmtEvalsA ans table ctx (rtH.pushScope.declareLocal argV (.int diff)) (.varDecl .int256 retV none) (.normal rtA) := by simpa only [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx (rtH.pushScope.declareLocal argV (.int diff)) .int256 retV
  have hIn := stmtEvalsA_block (stmtListEvalsA_cons_normal hsArg (stmtListEvalsA_cons_normal hvdR
    (stmtListEvalsA_cons_abrupt (ss := [.assign (.var hoistV) (.var retV)]) hcall (by intro _ h; cases h))))
  dsimp only [Result.mapRuntime] at hIn
  have hMid := stmtEvalsA_block (stmtListEvalsA_cons_normal hvdH
    (stmtListEvalsA_cons_abrupt (ss := [.assign (.var rRes) (.castOp .intCast N (.castOp .intCast N (.castOp .intCleanup N (.var hoistV))))])
      hIn (by intro _ h; cases h)))
  dsimp only [Result.mapRuntime] at hMid
  have hTop := stmtEvalsA_block (stmtListEvalsA_cons_normal hsN (stmtListEvalsA_cons_normal hsO
    (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx _)
      (stmtListEvalsA_cons_abrupt (ss := []) hMid (by intro _ h; cases h)))))
  dsimp only [Result.mapRuntime] at hTop
  exact ⟨_, hTop⟩

private theorem eval_signedDelta_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {pNew pOld rRes hoistV argV retV toIntFn errName : String} {U N a b : Nat}
    {GtoInt : InternalFunction} {decl : ErrorDecl}
    (hU0 : 0 < U) (hU255 : U < 255) (h0 : 0 < N) (h256 : N < 256) (h8 : N % 8 = 0)
    (ha : a < 2 ^ U) (hb : b < 2 ^ U) (hnd : [pNew, pOld, rRes, hoistV, argV, retV].Nodup)
    (hlkI : table.lookup? toIntFn = some GtoInt) (hfnI : isSignedToIntFn N errName GtoInt = true)
    (hfr : rt.locals = [[(pNew, .word a), (pOld, .word b), (rRes, .int 0)]])
    (hdecl : ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256]) :
    let diff := (a + 2 ^ 256 - b) % 2 ^ 256
    if signExtW N diff = diff then
      ∃ rt', StmtEvalsA ans table ctx rt (signedDeltaBody pNew pOld rRes hoistV argV retV toIntFn U N) (.normal rt') ∧
        rt'.lookupLocal? rRes = some (.int diff) ∧
        rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory
    else
      ∃ rt', StmtEvalsA ans table ctx rt (signedDeltaBody pNew pOld rRes hoistV argV retV toIntFn U N)
        (.reverted rt' (.custom errName [.word N, .int diff])) := by
  intro diff
  obtain ⟨p, r, hp, hr, _, _, _, hpns, hrns, hpty, hrty, hnePR, hgb⟩ := isSignedToIntFn_inv hfnI
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hCoreI := eval_signedToInt_body (ans := ans) (table := table) (ctx := { ctx with checked := true })
    (rt := { rt with locals := [[(p.name, .int diff), (r.name, .int 0)]] }) h0 h256 h8 hdiffLt hnePR rfl hdecl hfields
  split
  · rename_i hse; rw [if_pos hse] at hCoreI
    obtain ⟨rtI, hIev, hIlu, hIst, hImem, hInx⟩ := hCoreI
    exact eval_signedDelta_body_ok hU0 hU255 h0 h256 h8 ha hb hnd hlkI
      ⟨hp, hr, hpns, hrns, hpty, hrty, hgb⟩ hfr hse hIev hIlu hIst hImem hInx
  · rename_i hse; rw [if_neg hse] at hCoreI
    obtain ⟨rtI, hIev⟩ := hCoreI
    exact eval_signedDelta_body_rev hU0 hU255 ha hb hnd hlkI ⟨hp, hr, hpns, hrns, hpty, hrty, hgb⟩ hfr hIev

private theorem signedDelta_args_frame {ctx : Context} {rt : Runtime} {G : InternalFunction}
    {pNew pOld rRes : BindingDecl} {cNew cOld : String} {a b : Nat}
    (hp : G.params = [pNew, pOld]) (hr : G.returns = [rRes]) (hrns : rRes.isStorageRef = false)
    (hp1ty : pNew.ty = .uint256) (hp2ty : pOld.ty = .uint256) (hrty : rRes.ty = .int256)
    (hluN : rt.lookupLocal? cNew = some (.word a)) (hluO : rt.lookupLocal? cOld = some (.word b)) :
    Expr.evalRefArgList ctx rt [.var cNew, .var cOld] = pure ([.word a, .word b], rt) ∧
    G.initialFrame? [.word a, .word b] = some [(pNew.name, .word a), (pOld.name, .word b), (rRes.name, .int 0)] :=
  ⟨evalRefArgList_two_scalar hluN (by simp [Runtime.lookupStorageBase?, hluN]) (by simp [Runtime.lookupMemoryRef?, hluN]) rfl
      hluO (by simp [Runtime.lookupStorageBase?, hluO]) (by simp [Runtime.lookupMemoryRef?, hluO]) rfl,
   by simp [InternalFunction.initialFrame?, InternalFunction.returnDefaultBindings, BindingDecl.bindArgsRef?,
      BindingDecl.bindArgRef?, BindingDecl.bindArg?, BindingDecl.defaultBinding, hp, hr, hrns,
      hp1ty, hp2ty, hrty, Ty.coerceValue?, Ty.defaultValue]⟩

private theorem exec_signedDelta_ok {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {bs1 bs2 : Env} {U N diff : Nat} {errName : String} {s : SignedDeltaM}
    (hx1 : execStmtList oracle fields d (s.preStmts U) = .continue { d with bindings := bs1 })
    (hx2 : execStmtList oracle fields { d with bindings := bs1 } (s.toInt.stmts N errName) = .continue { d with bindings := bs2 })
    (hout2 : lookupValue bs2 s.toInt.outM = diff)
    (hkeep1 : ∀ u, u ∉ [s.resV, s.aU, s.bU, s.diffV, s.tmpV, s.toInt.inM] → lookupValue bs1 u = lookupValue d.bindings u)
    (hkeep2 : ∀ u, u ∉ s.toInt.wr → lookupValue bs2 u = lookupValue bs1 u) :
    let bsF := bindValue (bindValue bs2 s.resV diff) s.mOut diff
    execStmtList oracle fields d (s.stmts U N errName) = .continue { d with bindings := bsF } ∧
    lookupValue bsF s.mOut = diff ∧ ∀ u, u ∉ s.wr → lookupValue bsF u = lookupValue d.bindings u := by
  refine ⟨?_, lookupValue_bindValue_eq _ _ _, fun u hu => ?_⟩
  · simp only [SignedDeltaM.stmts, Proofs.ModularCalls.execStmtList_append, hx1, hx2]
    simp [execStmtList, execStmt, Denote.evalExpr, hout2]
  · simp only [SignedDeltaM.wr, List.mem_append, List.mem_singleton, not_or] at hu
    rw [lookupValue_bindValue_other _ _ hu.2, lookupValue_bindValue_other _ _ (fun e => hu.1.1 (by rw [e]; exact List.mem_cons_self))]
    exact (hkeep2 u hu.1.2).trans (hkeep1 u hu.1.1)

/-- **R3b (`signedDiff(uintU, uintU) returns (intN)` internal call, bare `internalCall [t] g [cNew, cOld]`)**. -/
theorem stmtOKN_signedDelta_raw {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {U N : Nat} {errName g t cNew cOld : String} {s : SignedDeltaM} {decl : ErrorDecl}
    {G : InternalFunction} {lNew lOld : LocalLink} {lt : IntLink} {ms : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hfn : isSignedDeltaFn X.table U N errName G = true)
    (hm : matchSignedDeltaM? U N errName ms = some s) (hEA : ErrorAgreesInt X errName)
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256])
    (hlNew : lNew ∈ S.locals) (hlNewC : lNew.c = cNew) (hlNewM : lNew.m = s.mNew) (hlNewFb : lNew.fb32 = false) (hlNewB : lNew.bits ≤ U)
    (hlOld : lOld ∈ S.locals) (hlOldC : lOld.c = cOld) (hlOldM : lOld.m = s.mOld) (hlOldFb : lOld.fb32 = false) (hlOldB : lOld.bits ≤ U)
    (hlt : lt ∈ I) (hltc : lt.c = t) (htS : t ∉ S.cnames) (htM : t ∉ memCnames M)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M
      (intReplace I t ⟨some s.mOut, t, N⟩) true false md ms (.internalCall [t] g [.var cNew, .var cOld]) := by
  obtain ⟨pNew, pOld, rRes, hoistV, argV, retV, toIntFn, GtoInt, hp, hr, hlkI, hfnI,
    hU0, hU255, h0, h256, h8, hp1ns, hp2ns, hrns, hp1ty, hp2ty, hrty, hndC, hgb⟩ := isSignedDeltaFn_inv hfn
  obtain ⟨rfl, htoM, _, _, hndM1, hndM2⟩ := matchSignedDeltaM?_inv hm
  intro d0 d rt ⟨hRM, hI⟩
  obtain ⟨hluN, hbdN⟩ := hRM.1.base.srel.locals lNew hlNew; obtain ⟨hluO, hbdO⟩ := hRM.1.base.srel.locals lOld hlOld
  rw [hlNewC, hlNewM, LocalLink.val, hlNewFb] at hluN; rw [hlNewM] at hbdN
  rw [hlOldC, hlOldM, LocalLink.val, hlOldFb] at hluO; rw [hlOldM] at hbdO
  have haU : lookupValue d.bindings s.mNew < 2 ^ U := Nat.lt_of_lt_of_le hbdN (Nat.pow_le_pow_right (by decide) hlNewB)
  have hbU : lookupValue d.bindings s.mOld < 2 ^ U := Nat.lt_of_lt_of_le hbdO (Nat.pow_le_pow_right (by decide) hlOldB)
  obtain ⟨hargs, hfr⟩ := signedDelta_args_frame hp hr hrns hp1ty hp2ty hrty hluN hluO
  obtain ⟨bs1, hx1, hvIn1, hkeep1⟩ := exec_signedDelta_prefix (oracle := X.oracle) (fields := X.fields) (d := d) hU255 hndM1 hndM2 haU hbU
  set diff := (lookupValue d.bindings s.mNew + 2 ^ 256 - lookupValue d.bindings s.mOld) % 2 ^ 256
  have hdiffLt : diff < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hMod2 := exec_signedToInt_model (oracle := X.oracle) (fields := X.fields) (d := { d with bindings := bs1 }) htoM (by rw [hvIn1]; exact hdiffLt)
  have hCore := eval_signedDelta_body (ans := ans) (table := X.table) (ctx := X.chk.ctx)
    (rt := { rt with locals := [[(pNew.name, .word (lookupValue d.bindings s.mNew)),
      (pOld.name, .word (lookupValue d.bindings s.mOld)), (rRes.name, .int 0)]] }) hU0 hU255 h0 h256 h8 haU hbU hndC hlkI hfnI rfl hdecl hfields
  dsimp only at hMod2 hCore; rw [hvIn1] at hMod2; split at hMod2 <;> rename_i hse
  · rw [if_pos hse] at hCore
    obtain ⟨bs2, hx2, hout2, hkeep2⟩ := hMod2; obtain ⟨rtC, hCev, hClu, hCst, hCmem, hCnx⟩ := hCore
    obtain ⟨hxFull, houtF, hkeepF⟩ := exec_signedDelta_ok hx1 hx2 hout2 hkeep1 hkeep2
    exact pureIntCall_finish hRM hI h0 h256 h8 hdiffLt hse hlk hr hrty hargs hfr (hgb ▸ hCev)
      hClu hCst hCmem hCnx hxFull houtF hkeepF hlt hltc htS htM hfS hfM hfI hfSv
  · rw [if_neg hse] at hCore; obtain ⟨rtR, hRev⟩ := hCore
    obtain ⟨bytes, hcb, hRevAg⟩ := hEA N diff (by omega) hdiffLt
    rw [← hRM.1.base.srel.errors] at hcb; obtain ⟨bs', hMod'⟩ := hMod2
    rcases hMod' with ⟨hcb', hx2⟩ | ⟨hnone, _⟩
    · rw [hcb] at hcb'; cases hcb'
      have hxFull : execStmtList X.oracle X.fields d (s.stmts U N errName) = .revertWithData bytes := by
        simp only [SignedDeltaM.stmts, Proofs.ModularCalls.execStmtList_append, hx1, hx2]
      exact ⟨_, stmtEvalsA_internalCall_revert (targets := [t]) (by rw [hargs]; rfl) hlk hfr (hgb ▸ hRev),
        by rw [hxFull]; exact ⟨⟨⟨hRevAg, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩, by rw [hxFull]; exact trivial⟩
    · rw [hcb] at hnone; cases hnone

/-- **R3b (`signedDiff(uintU, uintU) returns (intN)`, wrapped in `captureReturn [t]`)**. -/
theorem stmtOKN_signedDelta {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {U N : Nat} {errName g t cNew cOld : String} {s : SignedDeltaM} {decl : ErrorDecl}
    {G : InternalFunction} {lNew lOld : LocalLink} {lt : IntLink}
    {ms : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hfn : isSignedDeltaFn X.table U N errName G = true)
    (hm : matchSignedDeltaM? U N errName ms = some s) (hEA : ErrorAgreesInt X errName)
    (hdecl : X.ctx.errorDecl? errName = some decl) (hfields : decl.fields = [.uint256, .int256])
    (hlNew : lNew ∈ S.locals) (hlNewC : lNew.c = cNew) (hlNewM : lNew.m = s.mNew)
    (hlNewFb : lNew.fb32 = false) (hlNewB : lNew.bits ≤ U)
    (hlOld : lOld ∈ S.locals) (hlOldC : lOld.c = cOld) (hlOldM : lOld.m = s.mOld)
    (hlOldFb : lOld.fb32 = false) (hlOldB : lOld.bits ≤ U)
    (hlt : lt ∈ I) (hltc : lt.c = t) (htS : t ∉ S.cnames) (htM : t ∉ memCnames M)
    (hfS : ∀ n ∈ S.mnames, n ∉ s.wr) (hfM : ∀ n ∈ memMnames M, n ∉ s.wr)
    (hfI : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr) (hfSv : ∀ u ∈ sv, u ∉ s.wr) :
    StmtOKN X A gas ans true cap cap noAlias sv S M I S M
      (intReplace I t ⟨some s.mOut, t, N⟩) true false md ms (callStmt [t] g [cNew, cOld]) :=
  stmtOKN_captureVoid (stmtOKN_signedDelta_raw hlk hfn hm hEA hdecl hfields hlNew hlNewC hlNewM hlNewFb hlNewB
    hlOld hlOldC hlOldM hlOldFb hlOldB hlt hltc htS htM hfS hfM hfI hfSv) rfl

end VscExt
