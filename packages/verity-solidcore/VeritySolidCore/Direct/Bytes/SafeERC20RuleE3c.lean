import VeritySolidCore.Direct.Bytes.SafeERC20ModelE3c
import VeritySolidCore.Direct.Bytes.StaticCallRulesE

/-!
# Rule E3c: Non-Empty Calldata `SafeERC20` `.call` (`SafeERC20RuleE3c`)

Proves `stmtOKA_safeERC20`, matching Verity's lowered `SafeERC20.safeTransfer` (68B calldata)
and `SafeERC20.safeTransferFrom` (100B calldata) inline-assembly sequences against SolidCore's
`captureReturn [] (internalCall [] fnPub args)` calling OpenZeppelin 5 `SafeERC20.safeTransfer`
/ `safeTransferFrom` → `_safeTransfer` / `_safeTransferFrom`, preserving `SRelE` (`keepE = true`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld CallResponse)

set_option autoImplicit false

/-! ## Exact SolidCore AST builders and computable recognizer -/

/-- SolidCore expression for the low-byte OR patch when `ret.length < 32`. -/
def safeERC20W0PatchExpr (a0Var : String) : CExpr :=
  .castOp .uintCleanup 256 (.binary .bitOr
    (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0"))
    (.castOp .uintCleanup 256 (.binary .bitAnd
      (.castOp .uintCleanup 256 (.binary .bitOr
        (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.castOp (.fixedBytes 4) 32 (.var "selector"))))
        (.castOp .uintCleanup 256 (.binary .shr
          (.castOp .uintCast 256 (.castOp .uintCast 160 (.var a0Var))) (.word 32)))))
      (.ternary
        (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0))
        (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.unary .bitNot (.word 0))))
        (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub
          (.castOp .uintCast 256 (.binary .shl (.word 1)
            (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .mul (.word 8)
              (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub (.word 32)
                (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret")))))))))))
          (.word 1))))))))

/-- Exact SolidCore body of OZ5 `SafeERC20._safeTransfer` / `_safeTransferFrom`. -/
def safeERC20ImplBody (k : SafeERC20Kind) : CStmt :=
  let (encTys, encArgs, a0Var, skips) := match k with
    | .transfer =>
        ([Ty.address, Ty.uint256], [Expr.var "to", Expr.var "value"], "to", [Stmt.skip, Stmt.skip])
    | .transferFrom =>
        ([Ty.address, Ty.address, Ty.uint256], [Expr.var "from", Expr.var "to", Expr.var "value"],
         "from", [Stmt.skip, Stmt.skip, Stmt.skip])
  .block (skips ++
    [ .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")), .skip, .skip,
      .block
        [ .varDecl (.fixedBytes 4) "selector" (some (.word k.sel)),
          .block
            [ .varDecl .bool "__solidcore_yul_ok" none,
              .memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none,
              .varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return"
                (some (.lowLevelCall .call (.var "token")
                  (.encode .withSelector (some (.var "selector")) [] encTys encArgs) (.word 0) none false)),
              .assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")]
                (.var "__solidcore_low_level_return"),
              .varDecl .uint256 "__solidcore_yul_w0"
                (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
                  (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata]
                    [.var "__solidcore_yul_ret", .newBytes (.word 32)])))),
              .ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
                (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr a0Var)]) .skip,
              .assign (.var "success") (.var "__solidcore_yul_ok"),
              .ifElse (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
                  (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
                (.block
                  [ .ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
                      (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip,
                    .assign (.var "success") (.binary .boolAnd
                      (.binary .boolAnd (.var "__solidcore_yul_ok")
                        (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
                      (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0))) ])
                .skip ] ] ])

/-- Exact SolidCore body of OZ5 `SafeERC20.safeTransfer` / `safeTransferFrom`. -/
def safeERC20PubBody (k : SafeERC20Kind) (fnImpl retVar errName : String) : CStmt :=
  let (skips, callDecls, callArgs) := match k with
    | .transfer =>
        ([Stmt.skip, Stmt.skip],
         [ Stmt.varDecl .address "_ic_arg_0" (some (.var "token")),
           Stmt.varDecl .address "_ic_arg_1" (some (.var "to")),
           Stmt.varDecl .uint256 "_ic_arg_2" (some (.castOp .uintCleanup 256 (.var "value"))),
           Stmt.varDecl .bool "_ic_arg_3" (some (.word 1)) ],
         [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3"])
    | .transferFrom =>
        ([Stmt.skip, Stmt.skip, Stmt.skip],
         [ Stmt.varDecl .address "_ic_arg_0" (some (.var "token")),
           Stmt.varDecl .address "_ic_arg_1" (some (.var "from")),
           Stmt.varDecl .address "_ic_arg_2" (some (.var "to")),
           Stmt.varDecl .uint256 "_ic_arg_3" (some (.castOp .uintCleanup 256 (.var "value"))),
           Stmt.varDecl .bool "_ic_arg_4" (some (.word 1)) ],
         [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3", Expr.var "_ic_arg_4"])
  .block (skips ++
    [ .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")),
      .block
        [ .varDecl .bool "_sol_hoist_0" none,
          .block (callDecls ++
            [ .varDecl .bool retVar none,
              .captureReturn [retVar] (.internalCall [retVar] fnImpl callArgs),
              .assign (.var "_sol_hoist_0") (.var retVar) ]),
          .ifElse (.unary .logicalNot (.var "_sol_hoist_0"))
            (.block [.revert errName [.var "token"]]) .skip ] ])

/-- Expected `BindingDecl` parameters of `safeTransfer` / `safeTransferFrom`. -/
def safeERC20PubParams : SafeERC20Kind → List BindingDecl
  | .transfer => [⟨"token", .address, false⟩, ⟨"to", .address, false⟩, ⟨"value", .uint256, false⟩]
  | .transferFrom => [⟨"token", .address, false⟩, ⟨"from", .address, false⟩, ⟨"to", .address, false⟩, ⟨"value", .uint256, false⟩]

/-- Expected `BindingDecl` parameters of `_safeTransfer` / `_safeTransferFrom`. -/
def safeERC20ImplParams (k : SafeERC20Kind) : List BindingDecl :=
  safeERC20PubParams k ++ [⟨"bubble", .bool, false⟩]

/-- Computable equality for `BindingDecl`. -/
def bindingDeclEqB (a b : BindingDecl) : Bool :=
  a.name == b.name && tyEqB a.ty b.ty && a.isStorageRef == b.isStorageRef

theorem bindingDeclEqB_eq {a b : BindingDecl} (h : bindingDeclEqB a b = true) : a = b := by
  cases a; cases b
  simp only [bindingDeclEqB, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, hty⟩, rfl⟩; rw [tyEqB_eq hty]

private theorem list_bindingDeclEqB_eq : ∀ {xs ys : List BindingDecl},
    (xs.length == ys.length && (xs.zip ys).all fun p => bindingDeclEqB p.1 p.2) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hlen, hxy, hrest⟩ := h
      have h1 := bindingDeclEqB_eq hxy
      have h2 := list_bindingDeclEqB_eq (xs := xs) (ys := ys) (by simp [Nat.succ.inj hlen, hrest])
      rw [h1, h2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Computable matcher for `safeERC20W0PatchExpr a0Var`. -/
def isSafeERC20W0PatchExpr (a0Var : String) : CExpr → Bool
  | .castOp .uintCleanup 256 (.binary .bitOr
      (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0"))
      (.castOp .uintCleanup 256 (.binary .bitAnd
        (.castOp .uintCleanup 256 (.binary .bitOr
          (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.castOp (.fixedBytes 4) 32 (.var "selector"))))
          (.castOp .uintCleanup 256 (.binary .shr
            (.castOp .uintCast 256 (.castOp .uintCast 160 (.var v0))) (.word 32)))))
        (.ternary
          (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0))
          (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.unary .bitNot (.word 0))))
          (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub
            (.castOp .uintCast 256 (.binary .shl (.word 1)
              (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .mul (.word 8)
                (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub (.word 32)
                  (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret")))))))))))
            (.word 1)))))))) => v0 == a0Var
  | _ => false

theorem isSafeERC20W0PatchExpr_eq {a0Var : String} {e : CExpr} (h : isSafeERC20W0PatchExpr a0Var e = true) :
    e = safeERC20W0PatchExpr a0Var := by
  unfold isSafeERC20W0PatchExpr at h; split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h

/-- Computable matcher for the inner block of `safeERC20ImplBody`. -/
def isSafeERC20ImplInner (sel : Nat) (encTys : List Ty) (encArgs : List String) (a0Var : String) : CStmt → Bool
  | .block
      [ .varDecl (.fixedBytes 4) "selector" (some (.word sel')),
        .block
          [ .varDecl .bool "__solidcore_yul_ok" none,
            .memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none,
            .varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return"
              (some (.lowLevelCall .call (.var "token")
                (.encode .withSelector (some (.var "selector")) [] tys args) (.word 0) none false)),
            .assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")]
              (.var "__solidcore_low_level_return"),
            .varDecl .uint256 "__solidcore_yul_w0"
              (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
                (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata]
                  [.var "__solidcore_yul_ret", .newBytes (.word 32)])))),
            .ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
              (.block [.assign (.var "__solidcore_yul_w0") patchE]) .skip,
            .assign (.var "success") (.var "__solidcore_yul_ok"),
            .ifElse (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
                (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
              (.block
                [ .ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
                    (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip,
                  .assign (.var "success") (.binary .boolAnd
                    (.binary .boolAnd (.var "__solidcore_yul_ok")
                      (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
                    (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0))) ])
              .skip ] ] =>
      sel' == sel &&
      tys.length == encTys.length && (tys.zip encTys).all (fun p => tyEqB p.1 p.2) &&
      args.length == encArgs.length && (args.zip encArgs).all (fun p =>
        match p.1 with | .var x => x == p.2 | _ => false) &&
      isSafeERC20W0PatchExpr a0Var patchE
  | _ => false

/-- Computable matcher for `safeERC20ImplBody k`. -/
def isSafeERC20ImplBody : SafeERC20Kind → CStmt → Bool
  | .transfer, .block [.skip, .skip, .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")), .skip, .skip, inner] =>
      isSafeERC20ImplInner SafeERC20Kind.transfer.sel [.address, .uint256] ["to", "value"] "to" inner
  | .transferFrom, .block [.skip, .skip, .skip, .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")), .skip, .skip, inner] =>
      isSafeERC20ImplInner SafeERC20Kind.transferFrom.sel [.address, .address, .uint256] ["from", "to", "value"] "from" inner
  | _, _ => false

private theorem varArgsEq_eq : ∀ {args : List CExpr} {names : List String},
    (args.length == names.length && (args.zip names).all (fun p => match p.1 with | .var x => x == p.2 | _ => false)) = true →
    args = names.map Expr.var
  | [], [], _ => rfl
  | a :: xs, y :: ys, h => by
      simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, ha, hr⟩ := h
      cases a with
      | var x =>
          simp only [beq_iff_eq] at ha; subst ha
          have h2 := varArgsEq_eq (args := xs) (names := ys) (by simp [Nat.succ.inj hl, hr])
          rw [h2]; rfl
      | _ => cases ha
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem tyListEq_eq : ∀ {xs ys : List Ty},
    (xs.length == ys.length && (xs.zip ys).all (fun p => tyEqB p.1 p.2)) = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, hxy, hr⟩ := h
      have h1 := tyEqB_eq hxy
      have h2 := tyListEq_eq (xs := xs) (ys := ys) (by simp [Nat.succ.inj hl, hr])
      rw [h1, h2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem isSafeERC20ImplInner_eq {sel : Nat} {encTys : List Ty} {encArgs : List String}
    {a0Var : String} {s : CStmt} (h : isSafeERC20ImplInner sel encTys encArgs a0Var s = true) :
    s = .block
      [ .varDecl (.fixedBytes 4) "selector" (some (.word sel)),
        .block
          [ .varDecl .bool "__solidcore_yul_ok" none,
            .memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none,
            .varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return"
              (some (.lowLevelCall .call (.var "token")
                (.encode .withSelector (some (.var "selector")) [] encTys (encArgs.map Expr.var)) (.word 0) none false)),
            .assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")]
              (.var "__solidcore_low_level_return"),
            .varDecl .uint256 "__solidcore_yul_w0"
              (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
                (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata]
                  [.var "__solidcore_yul_ret", .newBytes (.word 32)])))),
            .ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
              (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr a0Var)]) .skip,
            .assign (.var "success") (.var "__solidcore_yul_ok"),
            .ifElse (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
                (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
              (.block
                [ .ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
                    (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip,
                  .assign (.var "success") (.binary .boolAnd
                    (.binary .boolAnd (.var "__solidcore_yul_ok")
                      (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
                    (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0))) ])
              .skip ] ] := by
  unfold isSafeERC20ImplInner at h; split at h
  · rename_i sel' tys args patchE
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, htl⟩, hta⟩, hal⟩, haa⟩, hpe⟩ := h
    have ht := tyListEq_eq (xs := tys) (ys := encTys) (by simp only [htl, beq_self_eq_true, Bool.true_and]; exact hta)
    have ha := varArgsEq_eq (args := args) (names := encArgs) (by simp only [hal, beq_self_eq_true, Bool.true_and]; exact haa)
    rw [ht, ha, isSafeERC20W0PatchExpr_eq hpe]
  · cases h

theorem isSafeERC20ImplBody_eq {k : SafeERC20Kind} {s : CStmt} (h : isSafeERC20ImplBody k s = true) :
    s = safeERC20ImplBody k := by
  unfold isSafeERC20ImplBody at h; split at h
  · rw [isSafeERC20ImplInner_eq h]; rfl
  · rw [isSafeERC20ImplInner_eq h]; rfl
  · cases h

/-- Computable matcher for `safeERC20PubBody k fnImpl retVar errName`. -/
def isSafeERC20PubBody (k : SafeERC20Kind) (fnImpl retVar errName : String) : CStmt → Bool
  | .block (.skip :: .skip :: rest) =>
      let tail : Option CStmt := match k, rest with
        | .transfer, [.assign (.var "value") (.castOp .uintCleanup 256 (.var "value")),
            .block [.varDecl .bool "_sol_hoist_0" none,
              .block [.varDecl .address "_ic_arg_0" (some (.var "token")),
                .varDecl .address "_ic_arg_1" (some (.var "to")),
                .varDecl .uint256 "_ic_arg_2" (some (.castOp .uintCleanup 256 (.var "value"))),
                .varDecl .bool "_ic_arg_3" (some (.word 1)),
                .varDecl .bool rv1 none,
                .captureReturn [rv2] (.internalCall [rv3] fi
                  [.var "_ic_arg_0", .var "_ic_arg_1", .var "_ic_arg_2", .var "_ic_arg_3"]),
                .assign (.var "_sol_hoist_0") (.var rv4)],
              .ifElse (.unary .logicalNot (.var "_sol_hoist_0")) (.block [.revert en [.var "token"]]) .skip]] =>
            if rv1 == retVar && rv2 == retVar && rv3 == retVar && rv4 == retVar && fi == fnImpl && en == errName then some .skip else none
        | .transferFrom, [.skip, .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")),
            .block [.varDecl .bool "_sol_hoist_0" none,
              .block [.varDecl .address "_ic_arg_0" (some (.var "token")),
                .varDecl .address "_ic_arg_1" (some (.var "from")),
                .varDecl .address "_ic_arg_2" (some (.var "to")),
                .varDecl .uint256 "_ic_arg_3" (some (.castOp .uintCleanup 256 (.var "value"))),
                .varDecl .bool "_ic_arg_4" (some (.word 1)),
                .varDecl .bool rv1 none,
                .captureReturn [rv2] (.internalCall [rv3] fi
                  [.var "_ic_arg_0", .var "_ic_arg_1", .var "_ic_arg_2", .var "_ic_arg_3", .var "_ic_arg_4"]),
                .assign (.var "_sol_hoist_0") (.var rv4)],
              .ifElse (.unary .logicalNot (.var "_sol_hoist_0")) (.block [.revert en [.var "token"]]) .skip]] =>
            if rv1 == retVar && rv2 == retVar && rv3 == retVar && rv4 == retVar && fi == fnImpl && en == errName then some .skip else none
        | _, _ => none
      tail.isSome
  | _ => false

theorem isSafeERC20PubBody_eq {k : SafeERC20Kind} {fnImpl retVar errName : String} {s : CStmt}
    (h : isSafeERC20PubBody k fnImpl retVar errName s = true) :
    s = safeERC20PubBody k fnImpl retVar errName := by
  unfold isSafeERC20PubBody at h; split at h
  · dsimp only at h; split at h <;> try (simp at h; done)
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
      · simp at h
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
      · simp at h
  · cases h

/-- Computable verifier checking that `table` contains the exact OZ5 `SafeERC20` pair `(fnPub, fnImpl)`. -/
def isSafeERC20Pair (table : FunctionTable) (k : SafeERC20Kind) (fnPub fnImpl retVar errName : String) : Bool :=
  match table.find? (·.name == fnPub), table.find? (·.name == fnImpl) with
  | some fp, some fi =>
      let pp := safeERC20PubParams k; let ip := safeERC20ImplParams k
      let ir := [⟨"success", .bool, false⟩]
      fp.params.length == pp.length && (fp.params.zip pp).all (fun p => bindingDeclEqB p.1 p.2) &&
      fp.returns.isEmpty && isSafeERC20PubBody k fnImpl retVar errName fp.body &&
      fi.params.length == ip.length && (fi.params.zip ip).all (fun p => bindingDeclEqB p.1 p.2) &&
      fi.returns.length == ir.length && (fi.returns.zip ir).all (fun p => bindingDeclEqB p.1 p.2) &&
      isSafeERC20ImplBody k fi.body &&
      retVar != "_sol_hoist_0" && retVar != "token" && retVar != "from" && retVar != "to" &&
      retVar != "value" && retVar != "_ic_arg_0" && retVar != "_ic_arg_1" &&
      retVar != "_ic_arg_2" && retVar != "_ic_arg_3" && retVar != "_ic_arg_4"
  | _, _ => false

/-! ## Compositional SolidCore expression helpers -/

private theorem exprEvals_var_fb {ctx : Context} {rt : Runtime} {x : String} {w n : Nat}
    (h : rt.lookupLocal? x = some (.fixedBytes n w)) :
    ExprEvals ctx rt (.var x) (.fixedBytes n w) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  simp [Expr.evalFuel, Runtime.lookupStorageBase?, h, Runtime.derefMemoryValue, solidcore_simps]

private theorem exprEvals_var_bytes {ctx : Context} {rt : Runtime} {x : String} {id : Nat} {bs : List Byte}
    (h : rt.lookupLocal? x = some (.memoryRef id)) (hm : rt.loadMemory? id = some (.bytes bs)) :
    ExprEvals ctx rt (.var x) (.bytes bs) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  simp [Expr.evalFuel, Runtime.lookupStorageBase?, h, Runtime.derefMemoryValue, hm, solidcore_simps]

private theorem exprEvals_boolAnd {ctx : Context} {rt : Runtime} {a b : CExpr} {wa wb : Nat}
    (ha : ExprEvals ctx rt a (.word wa) rt) (hwa : wa < 2 ^ 256)
    (hb : wa ≠ 0 → ExprEvals ctx rt b (.word wb) rt) (hwb : wa ≠ 0 → wb < 2 ^ 256) :
    ExprEvals ctx rt (.binary .boolAnd a b) (.word (if wa ≠ 0 ∧ wb ≠ 0 then 1 else 0)) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hL := ha g (by simp [Expr.orderFuel] at hf; omega)
  rw [Expr.evalFuel]; simp only [hL, expectWord_of_lt hwa, wordTruthy_of_lt hwa, solidcore_simps]
  by_cases h0 : wa = 0
  · subst h0; simp [solidcore_simps]
  · have hR := hb h0 g (by simp [Expr.orderFuel] at hf; omega)
    have hwb' := hwb h0
    simp only [hR, expectWord_of_lt hwb', wordTruthy_of_lt hwb',
      SolidCore.Solidity.Source.boolWord, solidcore_simps]
    by_cases h1 : wb = 0 <;> simp [h0, h1]

private theorem exprEvals_castFB4_32 {ctx : Context} {rt : Runtime} {e : CExpr} {k : SafeERC20Kind}
    (he : ExprEvals ctx rt e (.fixedBytes 4 k.sel) rt) :
    ExprEvals ctx rt (.castOp (.fixedBytes 4) 32 e) (.fixedBytes 32 (k.sel * 2 ^ 224)) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hL := he g (by simp [Expr.orderFuel] at hf; omega)
  have hbytes : bytesToWordBE (bytesPrefixRightPadded 32 (wordToBytesBE 4 (SolidCore.Solidity.Shared.norm k.sel))) = k.sel * 2 ^ 224 := by
    cases k <;> decide
  rw [Expr.evalFuel]
  simp only [hL, fixedBytesCast?, Value.expectWord, Value.expectWordRaw, SolidCore.Solidity.Source.wordBytes,
    hbytes, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, solidcore_simps]
  simp [solidcore_simps]

private theorem exprEvals_uintCast_fb {ctx : Context} {rt : Runtime} {e : CExpr} {n w : Nat}
    (he : ExprEvals ctx rt e (.fixedBytes n w) rt) (hw : w < 2 ^ 256) :
    ExprEvals ctx rt (.castOp .uintCast 256 e) (.word w) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hL := he g (by simp [Expr.orderFuel] at hf; omega)
  have hcast : uintCast? 256 (.fixedBytes n w) = .ok (.word w) := by
    simp only [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, bind, Except.bind, Nat.mod_eq_of_lt hw,
      show (256 ≤ 256) = true by decide, show (256 > 0) = true by decide,
      Bool.and_self, decide_true, ↓reduceIte]
  rw [Expr.evalFuel]; simp only [hL, hcast, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, solidcore_simps]

/-! ## SolidCore expression-evaluation lemmas for `SafeERC20._safeTransfer(From)` -/

private theorem map_normByte_safeERC20Calldata (k : SafeERC20Kind) (argVs : List Nat) :
    (safeERC20Calldata k argVs).map normByte = safeERC20Calldata k argVs := by
  cases k with
  | transfer =>
      rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> simp [safeERC20Calldata, w32, map_normByte_wordToBytesBE]
  | transferFrom =>
      rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;>
        simp [safeERC20Calldata, w32, map_normByte_wordToBytesBE]

private theorem eval_safeERC20_encode_transfer {ctx : Context} {rt : Runtime} {dst amt : Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 SafeERC20Kind.transfer.sel))
    (hto : rt.lookupLocal? "to" = some (.word dst)) (hdst : dst < 2 ^ 160)
    (hval : rt.lookupLocal? "value" = some (.word amt)) (hamt : amt < 2 ^ 256) :
    ExprEvals ctx rt (.encode .withSelector (some (.var "selector")) [] [.address, .uint256] [.var "to", .var "value"])
      (.bytes (safeERC20Calldata .transfer [dst, amt])) rt := by
  have henc : abiEncodeValues? [.address, .uint256] ([dst, amt].map Value.word) = some ([dst, amt].flatMap w32) :=
    abiEncodeValues?_static_words _ _ rfl (fun p hp => by
      simp at hp; rcases hp with rfl | rfl <;> (simp only [StaticArgFits]; assumption))
  intro fuel hfuel; obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 6 := ⟨fuel - 6, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
  have h1 := exprEvals_var_fb (ctx := ctx) hsel (g + 4) (by simp [Expr.orderFuel])
  have h2 := exprEvals_var_word (ctx := ctx) hto (g + 3) (by simp [Expr.orderFuel])
  have h3 := exprEvals_var_word (ctx := ctx) hval (g + 2) (by simp [Expr.orderFuel])
  have hlist : Expr.evalListFuel (g + 5) ctx rt [.var "selector", .var "to", .var "value"] =
      pure ([.fixedBytes 4 SafeERC20Kind.transfer.sel, .word dst, .word amt], rt) := by
    simp only [Expr.evalListFuel, h1, h2, h3, solidcore_simps]
  have hmat : rt.materializeForValueUseList ctx [Value.word dst, Value.word amt] = .ok ([dst, amt].map Value.word) := by
    simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind, pure, Except.pure]
  rw [Expr.evalFuel]; simp only [hlist, Value.expectWord, Value.expectWordRaw, hmat, henc,
    norm_of_lt (by decide : SafeERC20Kind.transfer.sel < 2 ^ 256),
    SolidCore.Solidity.Source.selectorBytes, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, solidcore_simps]
  simp [safeERC20Calldata, List.append_assoc]

private theorem eval_safeERC20_encode_transferFrom {ctx : Context} {rt : Runtime} {frm dst amt : Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 SafeERC20Kind.transferFrom.sel))
    (hfr : rt.lookupLocal? "from" = some (.word frm)) (hfrm : frm < 2 ^ 160)
    (hto : rt.lookupLocal? "to" = some (.word dst)) (hdst : dst < 2 ^ 160)
    (hval : rt.lookupLocal? "value" = some (.word amt)) (hamt : amt < 2 ^ 256) :
    ExprEvals ctx rt (.encode .withSelector (some (.var "selector")) [] [.address, .address, .uint256]
        [.var "from", .var "to", .var "value"])
      (.bytes (safeERC20Calldata .transferFrom [frm, dst, amt])) rt := by
  have henc : abiEncodeValues? [.address, .address, .uint256] ([frm, dst, amt].map Value.word) = some ([frm, dst, amt].flatMap w32) :=
    abiEncodeValues?_static_words _ _ rfl (fun p hp => by
      simp at hp; rcases hp with rfl | rfl | rfl <;> (simp only [StaticArgFits]; assumption))
  intro fuel hfuel; obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 7 := ⟨fuel - 7, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
  have h1 := exprEvals_var_fb (ctx := ctx) hsel (g + 5) (by simp [Expr.orderFuel])
  have h2 := exprEvals_var_word (ctx := ctx) hfr (g + 4) (by simp [Expr.orderFuel])
  have h3 := exprEvals_var_word (ctx := ctx) hto (g + 3) (by simp [Expr.orderFuel])
  have h4 := exprEvals_var_word (ctx := ctx) hval (g + 2) (by simp [Expr.orderFuel])
  have hlist : Expr.evalListFuel (g + 6) ctx rt [.var "selector", .var "from", .var "to", .var "value"] =
      pure ([.fixedBytes 4 SafeERC20Kind.transferFrom.sel, .word frm, .word dst, .word amt], rt) := by
    simp only [Expr.evalListFuel, h1, h2, h3, h4, solidcore_simps]
  have hmat : rt.materializeForValueUseList ctx [Value.word frm, Value.word dst, Value.word amt] = .ok ([frm, dst, amt].map Value.word) := by
    simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind, pure, Except.pure]
  rw [Expr.evalFuel]; simp only [hlist, Value.expectWord, Value.expectWordRaw, hmat, henc,
    norm_of_lt (by decide : SafeERC20Kind.transferFrom.sel < 2 ^ 256),
    SolidCore.Solidity.Source.selectorBytes, liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, solidcore_simps]
  simp [safeERC20Calldata, List.append_assoc]

private theorem eval_safeERC20_encode {ctx : Context} {rt : Runtime} {k : SafeERC20Kind} {argVs : List Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 k.sel))
    (hargs : match k, argVs with
      | .transfer, [dst, amt] =>
          rt.lookupLocal? "to" = some (.word dst) ∧ dst < 2 ^ 160 ∧ rt.lookupLocal? "value" = some (.word amt) ∧ amt < 2 ^ 256
      | .transferFrom, [frm, dst, amt] =>
          rt.lookupLocal? "from" = some (.word frm) ∧ frm < 2 ^ 160 ∧ rt.lookupLocal? "to" = some (.word dst) ∧ dst < 2 ^ 160 ∧
          rt.lookupLocal? "value" = some (.word amt) ∧ amt < 2 ^ 256
      | _, _ => False) :
    let (encTys, encArgs) := match k with
      | .transfer => ([Ty.address, Ty.uint256], [Expr.var "to", Expr.var "value"])
      | .transferFrom => ([Ty.address, Ty.address, Ty.uint256], [Expr.var "from", Expr.var "to", Expr.var "value"])
    ExprEvals ctx rt (.encode .withSelector (some (.var "selector")) [] encTys encArgs) (.bytes (safeERC20Calldata k argVs)) rt := by
  cases k with
  | transfer =>
      rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> try exact hargs.elim
      exact eval_safeERC20_encode_transfer hsel hargs.1 hargs.2.1 hargs.2.2.1 hargs.2.2.2
  | transferFrom =>
      rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;> try exact hargs.elim
      exact eval_safeERC20_encode_transferFrom hsel hargs.1 hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1 hargs.2.2.2.2.2

private theorem eval_safeERC20_decode {ctx : Context} {rt : Runtime} {ret : ByteArray} {idRet : Nat}
    (hm : ctx.memoryAllocationLimit? = none)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret))) :
    let w0 := bytesToWordBE (((ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte)
    ExprEvals ctx rt
      (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
        (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata]
          [.var "__solidcore_yul_ret", .newBytes (.word 32)])))
      (.word w0) rt := by
  intro w0
  have hdec : ExprEvals ctx rt
      (.abiDecode [.uint256] [.uint 256]
        (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata]
          [.var "__solidcore_yul_ret", .newBytes (.word 32)]))
      (.word w0) rt := by
    intro fuel hfuel
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 6 := ⟨fuel - 6, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
    have hvr := exprEvals_var_bytes (ctx := ctx) hret hmem (g + 3) (by simp [Expr.orderFuel])
    have hnb : Expr.evalFuel (g + 2) ctx rt (.newBytes (.word 32)) = pure (.bytes (List.replicate 32 0), rt) := by
      simp [Expr.evalFuel, Context.checkMemoryAllocation, hm, normWord, SolidCore.Solidity.Shared.norm,
        wordModulus_eq, Value.expectWord, liftM, solidcore_simps]
    have hlist : Expr.evalListFuel (g + 4) ctx rt [.var "__solidcore_yul_ret", .newBytes (.word 32)] =
        pure ([.bytes (byteArrayToBytes ret), .bytes (List.replicate 32 0)], rt) := by
      simp only [Expr.evalListFuel, hvr, hnb, solidcore_simps]
    have henc : Expr.evalFuel (g + 5) ctx rt
        (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata] [.var "__solidcore_yul_ret", .newBytes (.word 32)]) =
        pure (.bytes ((byteArrayToBytes ret).map normByte ++ List.replicate 32 0), rt) := by
      rw [Expr.evalFuel]; simp only [hlist, Runtime.materializeForValueUseList,
        Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, packed_concat _ 32, liftM, solidcore_simps]
    have hlen : 32 ≤ (ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).length := by simp
    have hidem : ((byteArrayToBytes ret).map normByte ++ List.replicate 32 0).map normByte =
        ret.data.toList.map UInt8.toNat ++ List.replicate 32 0 := by
      rw [map_normByte_byteArrayToBytes, List.map_append, map_normByte_byteArrayToBytes, byteArrayToBytes_eq]
      simp [normByte, SolidCore.Solidity.Shared.Account.byte]
    rw [Expr.evalFuel]; simp only [henc, Value.asBytes?, hidem, decode_one_word rt.nextMemoryByte _ hlen, solidcore_simps]
    rfl
  exact exprEvals_uintCleanup hdec (uintCleanup_word_of_lt (by decide) (by decide) (bytesToWordBE_lt_256 _))

private theorem exprEvalsA_lowLevel_call0 (ans : Answerer) (ctx : Context) (rt : Runtime)
    {tE cE : CExpr} {a : Nat} {cd : List Byte}
    (hT : ExprEvals ctx rt tE (.word a) rt) (hC : ExprEvals ctx rt cE (.bytes cd) rt)
    (hnorm : cd.map normByte = cd) (hns : ctx.selfDispatch? = none) :
    let resp : CallResponse := ans (scCallQuery ctx rt .call (normWord a) cd)
    ExprEvalsA ans ctx rt (.lowLevelCall .call tE cE (.word 0) none false)
      (.tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)])
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (.lowLevelCall (decodeCallResponse resp .call (normWord a) cd 0 none))) := by
  dsimp only; intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  have ht := hT g (by omega)
  have hv := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel]; omega)
  have hc := hC g (by omega)
  rw [Expr.evalFuel]; simp only [ht, solidcore_simps]
  rw [show Expr.evalFuel g ctx rt (.word 0) = _ from hv]
  simp only [Value.expectWord, liftM]
  change runAns ans (Expr.evalFuel g ctx rt cE >>= fun d => _) = _
  rw [hc]; simp only [solidcore_simps, Value.asBytes?, hnorm]
  have hk : (LowLevelCallKind.call == SolidCore.Solidity.Shared.Call.ExternalCallKind.call) = true := by decide
  by_cases hcstr : ctx.construction = true
  · simp only [hcstr, Bool.true_or, ite_true, emitLowLevelCall]; rfl
  · simp only [hcstr, Bool.false_or, hk, Bool.not_true, Bool.false_eq_true,
      selfDispatchCall, hns, ite_self, emitLowLevelCall]; rfl

/-! ## Evaluating `safeERC20W0PatchExpr` when `ret.length < 32` -/

private theorem uintCast_word_of_lt {n w : Nat} (h0 : 0 < n) (hn : n ≤ 256) (hw : w < 2 ^ n) :
    uintCast? n (.word w) = .ok (.word w) := by
  have hw256 : w < 2 ^ 256 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hn)
  simp only [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, SolidCore.Solidity.Shared.norm,
    wordModulus_eq, bind, Except.bind, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw256,
    show (0 < n ∧ n ≤ 256) from ⟨h0, hn⟩, decide_true, Bool.and_self, ↓reduceIte]

private theorem eval_sel_initW0 {ctx : Context} {rt : Runtime} {k : SafeERC20Kind} {a0Var : String} {a0 : Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 k.sel))
    (ha0 : rt.lookupLocal? a0Var = some (.word a0)) (ha0160 : a0 < 2 ^ 160) :
    ExprEvals ctx rt
      (.castOp .uintCleanup 256 (.binary .bitOr
        (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.castOp (.fixedBytes 4) 32 (.var "selector"))))
        (.castOp .uintCleanup 256 (.binary .shr
          (.castOp .uintCast 256 (.castOp .uintCast 160 (.var a0Var))) (.word 32)))))
      (.word (safeERC20InitW0 k.sel a0)) rt := by
  have hsel32 : k.sel < 2 ^ 32 := by cases k <;> decide
  have hs256 : k.sel * 2 ^ 224 < 2 ^ 256 := by omega
  have ha0256 : a0 < 2 ^ 256 := Nat.lt_trans ha0160 (by decide)
  have hshr256 : a0 / 2 ^ 32 < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha0256
  have hinit256 : safeERC20InitW0 k.sel a0 < 2 ^ 256 := safeERC20InitW0_lt hsel32 ha0160
  have h1 := exprEvals_uintCleanup
    (exprEvals_uintCast_fb (exprEvals_castFB4_32 (k := k) (exprEvals_var_fb (ctx := ctx) hsel)) hs256)
    (uintCleanup_word_of_lt (by decide) (by decide) hs256)
  have h2a := exprEvals_uintCast (n := 256) (v' := .word a0)
    (exprEvals_uintCast (n := 160) (v' := .word a0) (exprEvals_var_word (ctx := ctx) ha0)
      (uintCast_word_of_lt (by decide) (by decide) ha0160))
    (uintCast_word_of_lt (by decide) (by decide) ha0256)
  have h2 := exprEvals_uintCleanup
    (exprEvals_binary (op := .shr) (v := .word (a0 / 2 ^ 32)) (by intro h; cases h) (by intro h; cases h)
      (exprEvals_word ctx rt 32) h2a
      (by rw [normWord_of_lt (by decide : 32 < 2 ^ 256)]
          exact binaryApply_shr (checked := ctx.checked) (a := a0) (b := 32) ha0256 (by decide)))
    (uintCleanup_word_of_lt (by decide) (by decide) hshr256)
  exact exprEvals_uintCleanup
    (exprEvals_binary (op := .bitOr) (v := .word (safeERC20InitW0 k.sel a0)) (by intro h; cases h) (by intro h; cases h) h2 h1
      (by simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, SolidCore.Solidity.Shared.orWord,
            liftEvmBinary_eq lor_ofNat hs256 hshr256 hinit256, safeERC20InitW0, solidcore_simps]; rfl))
    (uintCleanup_word_of_lt (by decide) (by decide) hinit256)

private theorem eval_retLen_lt32 {ctx : Context} {rt : Runtime} {ret : ByteArray} {idRet : Nat}
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hRet256 : ret.data.toList.length < 2 ^ 256) :
    ExprEvals ctx rt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret")))
      (.word ret.data.toList.length) rt := by
  have hlen : ExprEvals ctx rt (.length (.var "__solidcore_yul_ret")) (.word ret.data.toList.length) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by simp [Expr.orderFuel] at hf; omega⟩
    have hv := exprEvals_var_bytes (ctx := ctx) hret hmem (g + 2) (by simp [Expr.orderFuel])
    rw [Expr.evalFuel]; simp [Expr.hasStorageRoot, Runtime.lookupStorageBase?, hret, hv, Value.length?,
      byteArrayToBytes_eq, Value.forceAbiLazy, SolI.ofExcept, liftM, solidcore_simps]
  exact exprEvals_uintCleanup hlen (uintCleanup_word_of_lt (by decide) (by decide) hRet256)

private theorem eval_mask_nonzero {ctx : Context} {rt : Runtime} {ret : ByteArray} {idRet : Nat}
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hlt : ret.data.toList.length < 32) (hnz : ret.data.toList.length ≠ 0) :
    let len := ret.data.toList.length
    ExprEvals ctx rt
      (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub
        (.castOp .uintCast 256 (.binary .shl (.word 1)
          (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .mul (.word 8)
            (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub (.word 32)
              (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret")))))))))))
        (.word 1))))
      (.word ((1 <<< (8 * (32 - len))) - 1)) rt := by
  intro len
  have hlenE := eval_retLen_lt32 (ctx := ctx) hret hmem (by omega)
  have hsubLt : 32 - len < 2 ^ 256 := by omega
  have hmulLt : 8 * (32 - len) < 2 ^ 256 := by omega
  have hshlLt : 2 ^ (8 * (32 - len)) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hshlPos : 1 ≤ 2 ^ (8 * (32 - len)) := Nat.one_le_pow _ _ (by decide)
  have hmaskLt : 2 ^ (8 * (32 - len)) - 1 < 2 ^ 256 := by omega
  have h1 := exprEvals_uintCleanup (exprEvals_uintCleanup
    (exprEvals_binary (op := .sub) (v := .word (32 - len)) (by intro h; cases h) (by intro h; cases h) hlenE (exprEvals_word ctx rt 32)
      (by rw [normWord_of_lt (by decide : 32 < 2 ^ 256)]
          exact binaryApply_sub_word (checked := ctx.checked) (a := 32) (b := len) (by decide) (by omega)))
    (uintCleanup_word_of_lt (by decide) (by decide) hsubLt)) (uintCleanup_word_of_lt (by decide) (by decide) hsubLt)
  have h2 := exprEvals_uintCleanup (exprEvals_uintCleanup
    (exprEvals_binary (op := .mul) (v := .word (8 * (32 - len))) (by intro h; cases h) (by intro h; cases h) h1 (exprEvals_word ctx rt 8)
      (by rw [normWord_of_lt (by decide : 8 < 2 ^ 256)]
          exact binaryApply_mul_ok (checked := ctx.checked) (a := 8) (b := 32 - len) (by decide) hsubLt hmulLt))
    (uintCleanup_word_of_lt (by decide) (by decide) hmulLt)) (uintCleanup_word_of_lt (by decide) (by decide) hmulLt)
  have h3 := exprEvals_uintCast (n := 256) (v' := .word (2 ^ (8 * (32 - len))))
    (exprEvals_binary (op := .shl) (v := .word (2 ^ (8 * (32 - len)))) (by intro h; cases h) (by intro h; cases h) h2 (exprEvals_word ctx rt 1)
      (by rw [normWord_of_lt (by decide : 1 < 2 ^ 256),
            binaryApply_shl (checked := ctx.checked) (a := 1) (b := 8 * (32 - len)) (by decide) hmulLt,
            Nat.one_mul, Nat.mod_eq_of_lt hshlLt]))
    (uintCast_word_of_lt (by decide) (by decide) hshlLt)
  have h4 := exprEvals_uintCleanup (exprEvals_uintCleanup
    (exprEvals_binary (op := .sub) (v := .word (2 ^ (8 * (32 - len)) - 1)) (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 1) h3
      (by rw [normWord_of_lt (by decide : 1 < 2 ^ 256)]
          exact binaryApply_sub_word (checked := ctx.checked) (a := 2 ^ (8 * (32 - len))) (b := 1) hshlLt hshlPos))
    (uintCleanup_word_of_lt (by decide) (by decide) hmaskLt)) (uintCleanup_word_of_lt (by decide) (by decide) hmaskLt)
  simpa [Nat.shiftLeft_eq] using h4

private theorem eval_mask_ternary {ctx : Context} {rt : Runtime} {ret : ByteArray} {idRet : Nat}
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hlt : ret.data.toList.length < 32) :
    let len := ret.data.toList.length
    let mask := if len == 0 then 2 ^ 256 - 1 else (1 <<< (8 * (32 - len))) - 1
    ExprEvals ctx rt
      (.ternary
        (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0))
        (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.unary .bitNot (.word 0))))
        (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub
          (.castOp .uintCast 256 (.binary .shl (.word 1)
            (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .mul (.word 8)
              (.castOp .uintCleanup 256 (.castOp .uintCleanup 256 (.binary .sub (.word 32)
                (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret")))))))))))
          (.word 1)))))
      (.word mask) rt := by
  intro len mask
  have hlenE := eval_retLen_lt32 (ctx := ctx) hret hmem (by omega)
  have hcond := exprEvals_binary (op := .eq) (v := .word (if len = 0 then 1 else 0)) (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 0) hlenE
    (by rw [normWord_of_lt (by decide : 0 < 2 ^ 256),
          binaryApply_eq_word (checked := ctx.checked) (a := len) (b := 0) (by omega) (by decide)])
  refine exprEvals_ternary hcond (by by_cases hz : len = 0 <;> simp [hz]) ?_
  by_cases hz : len = 0
  · simp only [hz, ↓reduceIte, beq_self_eq_true, mask, show (1 : Nat) ≠ 0 by decide]
    have hnot := exprEvals_unaryBitNot (exprEvals_word ctx rt 0) (by decide)
    exact exprEvals_uintCleanup (exprEvals_uintCleanup hnot (uintCleanup_word_of_lt (by decide) (by decide) (by decide)))
      (uintCleanup_word_of_lt (by decide) (by decide) (by decide))
  · simp only [hz, ↓reduceIte, beq_iff_eq, mask]
    exact eval_mask_nonzero hret hmem hlt hz

private theorem eval_w0_patch_expr {ctx : Context} {rt : Runtime} {k : SafeERC20Kind}
    {a0Var : String} {a0 : Nat} {ret : ByteArray} {idRet : Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 k.sel))
    (ha0 : rt.lookupLocal? a0Var = some (.word a0)) (ha0160 : a0 < 2 ^ 160)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hw0 : rt.lookupLocal? "__solidcore_yul_w0" =
      some (.word (bytesToWordBE (((ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte))))
    (hlt : ret.data.toList.length < 32) :
    ExprEvals ctx rt (safeERC20W0PatchExpr a0Var) (.word (safeERC20ScW0 k.sel a0 ret.data.toList)) rt := by
  set len := ret.data.toList.length
  set mask := if len == 0 then 2 ^ 256 - 1 else (1 <<< (8 * (32 - len))) - 1
  have hinitLt : safeERC20InitW0 k.sel a0 < 2 ^ 256 := safeERC20InitW0_lt (by cases k <;> decide) ha0160
  have hw0Lt := bytesToWordBE_lt_256 (((ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte)
  have hmaskLt : mask < 2 ^ 256 := by
    by_cases hz : len = 0
    · simp [mask, hz]
    · simp only [mask, hz, beq_iff_eq, ↓reduceIte, Nat.shiftLeft_eq]
      have hpow : 2 ^ (8 * (32 - len)) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  have handLt : (safeERC20InitW0 k.sel a0 &&& mask) < 2 ^ 256 := Nat.lt_of_le_of_lt Nat.and_le_left hinitLt
  have hscLt : safeERC20ScW0 k.sel a0 ret.data.toList < 2 ^ 256 := by
    unfold safeERC20ScW0; rw [if_pos hlt]; exact Nat.or_lt_two_pow hw0Lt handLt
  have hW0 := exprEvals_uintCleanup (exprEvals_var_word (ctx := ctx) hw0) (uintCleanup_word_of_lt (by decide) (by decide) hw0Lt)
  have hMask : ExprEvals ctx rt _ (.word mask) rt := eval_mask_ternary (ctx := ctx) hret hmem hlt
  have hAnd := exprEvals_uintCleanup
    (exprEvals_binary (op := .bitAnd) (v := .word (safeERC20InitW0 k.sel a0 &&& mask)) (by intro h; cases h) (by intro h; cases h)
      hMask (eval_sel_initW0 (ctx := ctx) (k := k) hsel ha0 ha0160)
      (by simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, SolidCore.Solidity.Shared.andWord,
            liftEvmBinary_eq land_ofNat hinitLt hmaskLt handLt, solidcore_simps]; rfl))
    (uintCleanup_word_of_lt (by decide) (by decide) handLt)
  exact exprEvals_uintCleanup
    (exprEvals_binary (op := .bitOr) (v := .word (safeERC20ScW0 k.sel a0 ret.data.toList)) (by intro h; cases h) (by intro h; cases h) hAnd hW0
      (by have heq : safeERC20ScW0 k.sel a0 ret.data.toList =
            bytesToWordBE (((ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte) |||
            (safeERC20InitW0 k.sel a0 &&& mask) := by
            unfold safeERC20ScW0; simp only [hlt, ↓reduceIte, mask, len]
          rw [heq] at hscLt ⊢
          simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, SolidCore.Solidity.Shared.orWord,
            liftEvmBinary_eq lor_ofNat hw0Lt handLt hscLt, solidcore_simps]; rfl))
    (uintCleanup_word_of_lt (by decide) (by decide) hscLt)

private theorem stmtEvalsA_w0_patch {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {k : SafeERC20Kind} {a0Var : String} {a0 : Nat} {ret : ByteArray} {idRet : Nat}
    (hsel : rt.lookupLocal? "selector" = some (.fixedBytes 4 k.sel))
    (ha0 : rt.lookupLocal? a0Var = some (.word a0)) (ha0160 : a0 < 2 ^ 160)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hw0 : rt.lookupLocal? "__solidcore_yul_w0" =
      some (.word (bytesToWordBE (((ret.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte))))
    (hnm : rt.lookupMemoryRef? "__solidcore_yul_w0" = none)
    (hnsb : rt.lookupStorageBase? "__solidcore_yul_w0" = none)
    (hRet256 : ret.data.toList.length < 2 ^ 256)
    {rt' : Runtime}
    (hass : rt.assignLocal? "__solidcore_yul_w0" (.word (safeERC20ScW0 k.sel a0 ret.data.toList)) = some rt') :
    StmtEvalsA ans table ctx rt
      (.ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
        (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr a0Var)]) .skip)
      (.normal (if ret.data.toList.length < 32 then rt' else rt)) := by
  set len := ret.data.toList.length
  have hlenE := eval_retLen_lt32 (ctx := ctx) hret hmem hRet256
  have hcond := exprEvals_binary (op := .lt) (v := .word (if len < 32 then 1 else 0)) (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 32) hlenE
    (by rw [normWord_of_lt (by decide : 32 < 2 ^ 256)]
        simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord,
          ltWord_eq hRet256 (by decide : 32 < 2 ^ 256), len, solidcore_simps]; rfl)
  by_cases hlt : len < 32
  · simp only [hlt, ↓reduceIte] at hcond ⊢
    have hP := eval_w0_patch_expr (ctx := ctx) (rt := rt.pushScope) (k := k) (a0Var := a0Var) (a0 := a0) (ret := ret)
      (by simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hsel)
      (by simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using ha0) ha0160
      (by simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hret) hmem
      (by simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hw0) hlt
    have hw0L : rt.locals.lookup? "__solidcore_yul_w0" = some _ := hw0
    have hassP : rt.pushScope.assignLocal? "__solidcore_yul_w0" (.word (safeERC20ScW0 k.sel a0 ret.data.toList)) = some rt'.pushScope := by
      unfold Runtime.pushScope
      unfold Runtime.assignLocal? Runtime.assignLocalRaw? Runtime.lookupLocal? at hass ⊢
      simp only [LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?, hw0L, Value.coerceLike?] at hass ⊢
      cases hA : rt.locals.assign? "__solidcore_yul_w0" (.word (safeERC20ScW0 k.sel a0 ret.data.toList)) with
      | none => simp [hA] at hass
      | some ls => simp [hA] at hass; subst hass; rfl
    have hassign := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := rt.pushScope)
      (by simpa [Runtime.pushScope, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hnm)
      (by simpa [Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using hnsb)
      (by simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hw0L]) rfl hP hassP
    exact stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by decide)
      (by simpa [Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using
        stmtEvalsA_block (stmtListEvalsA_cons_normal hassign (stmtListEvalsA_nil _ _ _ _)))
  · simp only [hlt, ↓reduceIte] at hcond ⊢
    exact stmtEvalsA_ifElse_false (exprEvals_to_A ans hcond) rfl (by decide) (stmtEvalsA_skip _ _ _ _)

/-! ## Stepping `safeERC20ImplBody` and `safeERC20PubBody` -/

private theorem eval_post_cond {ctx : Context} {rt : Runtime} {ok : Bool} {w0 : Nat}
    (hok : rt.lookupLocal? "__solidcore_yul_ok" = some (.word (SolidCore.Solidity.Source.boolWord ok)))
    (hw0 : rt.lookupLocal? "__solidcore_yul_w0" = some (.word w0)) (hw0Lt : w0 < 2 ^ 256) :
    ExprEvals ctx rt
      (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
        (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
      (.word (if ok && decide (w0 = 1) then 0 else 1)) rt := by
  have heq := exprEvals_binary (op := .eq) (v := .word (if w0 = 1 then 1 else 0)) (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 1)
    (exprEvals_uintCleanup (exprEvals_var_word (ctx := ctx) hw0) (uintCleanup_word_of_lt (by decide) (by decide) hw0Lt))
    (by simpa [normWord_of_lt (by decide : 1 < 2 ^ 256), SolidCore.Solidity.Source.boolWord] using
      (binaryApply_eq_word (checked := ctx.checked) (a := w0) (b := 1) hw0Lt (by decide)))
  have hand := exprEvals_boolAnd (exprEvals_var_word (ctx := ctx) hok) (by cases ok <;> decide)
    (fun _ => heq) (fun _ => by by_cases h1 : w0 = 1 <;> simp [h1])
  have hnot := exprEvals_unaryLogicalNot hand (by by_cases h1 : w0 = 1 <;> cases ok <;> simp [h1, SolidCore.Solidity.Source.boolWord])
  cases ok <;> by_cases h1 : w0 = 1 <;> simpa [h1, SolidCore.Solidity.Source.boolWord, wordTruthy] using hnot

private theorem eval_codeLen {ctx : Context} {rt : Runtime} {tok : Nat}
    (htok : rt.lookupLocal? "token" = some (.word tok)) (ht160 : tok < 2 ^ 160)
    (hCode256 : (rt.state.envAccountCode ctx tok).length < 2 ^ 256) :
    ExprEvals ctx rt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token"))))
      (.word (rt.state.envAccountCode ctx tok).length) rt := by
  have ht256 : tok < 2 ^ 256 := Nat.lt_trans ht160 (by decide)
  have hlen : ExprEvals ctx rt (.length (.envBytesLookup .accountCode (.var "token")))
      (.word (rt.state.envAccountCode ctx tok).length) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by simp [Expr.orderFuel] at hf; omega⟩
    have hv := exprEvals_var_word (ctx := ctx) htok (g + 2) (by simp [Expr.orderFuel])
    have he : Expr.evalFuel (g + 3) ctx rt (.envBytesLookup .accountCode (.var "token")) =
        pure (.bytes (rt.state.envAccountCode ctx tok), rt) := by
      rw [Expr.evalFuel]; simp [hv, expectWord_of_lt ht256, solidcore_simps]
    rw [Expr.evalFuel]; dsimp only
    · simp only [Expr.hasStorageRefRoot, Expr.hasStorageRoot, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        he, Value.length?, solidcore_simps]
    · intro _ _ h; cases h
    · intro _ h; cases h
  exact exprEvals_uintCleanup hlen (uintCleanup_word_of_lt (by decide) (by decide) hCode256)

private theorem eval_fallback_success {ctx : Context} {rt : Runtime} {tok : Nat} {ret : ByteArray} {idRet : Nat}
    (hok : rt.lookupLocal? "__solidcore_yul_ok" = some (.word 1))
    (htok : rt.lookupLocal? "token" = some (.word tok)) (ht160 : tok < 2 ^ 160)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (.bytes (byteArrayToBytes ret)))
    (hRet256 : ret.data.toList.length < 2 ^ 256)
    (hCode256 : (rt.state.envAccountCode ctx tok).length < 2 ^ 256) :
    let ok2 := decide (ret.data.toList.length = 0) && decide ((rt.state.envAccountCode ctx tok).length > 0)
    ExprEvals ctx rt
      (.binary .boolAnd
        (.binary .boolAnd (.var "__solidcore_yul_ok")
          (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
        (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0)))
      (.word (if ok2 then 1 else 0)) rt := by
  intro ok2
  have hlenR := eval_retLen_lt32 (ctx := ctx) hret hmem hRet256
  have hreq := exprEvals_binary (op := .eq) (v := .word (if ret.data.toList.length = 0 then 1 else 0))
    (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 0) hlenR
    (by rw [normWord_of_lt (by decide : 0 < 2 ^ 256),
          binaryApply_eq_word (checked := ctx.checked) (a := ret.data.toList.length) (b := 0) hRet256 (by decide)])
  have hand1 := exprEvals_boolAnd (exprEvals_var_word (ctx := ctx) hok) (by decide) (fun _ => hreq)
    (fun _ => by split <;> decide)
  have hcgt := exprEvals_binary (op := .gt) (v := .word (if (rt.state.envAccountCode ctx tok).length > 0 then 1 else 0))
    (by intro h; cases h) (by intro h; cases h) (exprEvals_word ctx rt 0) (eval_codeLen (ctx := ctx) htok ht160 hCode256)
    (by rw [normWord_of_lt (by decide : 0 < 2 ^ 256)]
        simp only [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord,
          gtWord_eq hCode256 (by decide : 0 < 2 ^ 256), solidcore_simps]; rfl)
  have hand2 := exprEvals_boolAnd hand1 (by split <;> decide)
    (fun _ => hcgt) (fun _ => by split <;> decide)
  by_cases hz : ret.data.toList.length = 0 <;> by_cases hc : (rt.state.envAccountCode ctx tok).length > 0 <;>
    simpa [ok2, hz, hc] using hand2

/-- Initial frame of `SafeERC20._safeTransfer` / `_safeTransferFrom` with `bubble = 1`. -/
def safeERC20ImplFrame (k : SafeERC20Kind) (tok : Nat) (argVs : List Nat) (suc : Nat) : Frame :=
  match k, argVs with
  | .transfer, [dst, amt] =>
      [("token", .word tok), ("to", .word dst), ("value", .word amt), ("bubble", .word 1), ("success", .word suc)]
  | .transferFrom, [frm, dst, amt] =>
      [("token", .word tok), ("from", .word frm), ("to", .word dst), ("value", .word amt), ("bubble", .word 1), ("success", .word suc)]
  | _, _ => []

private theorem safeERC20ImplFrame_props {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat}
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3)) (s : Nat) :
    (safeERC20ImplFrame k tok argVs s).lookup? "token" = some (.word tok) ∧
    (safeERC20ImplFrame k tok argVs s).lookup? "bubble" = some (.word 1) ∧
    (safeERC20ImplFrame k tok argVs s).lookup? "success" = some (.word s) ∧
    ∀ v, (safeERC20ImplFrame k tok argVs s).assign? "success" (.word v) = some (safeERC20ImplFrame k tok argVs v) := by
  rcases hargOk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> simp at hl
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;> simp at hl
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem safeERC20ScW0_lt {k : SafeERC20Kind} {a0 : Nat} {ret : List UInt8} (ha0160 : a0 < 2 ^ 160) :
    safeERC20ScW0 k.sel a0 ret < 2 ^ 256 := by
  unfold safeERC20ScW0; dsimp only; by_cases hlt : ret.length < 32 <;> simp only [hlt, ↓reduceIte]
  · exact Nat.or_lt_two_pow (bytesToWordBE_lt_256 _)
      (Nat.lt_of_le_of_lt Nat.and_le_left (safeERC20InitW0_lt (by cases k <;> decide) ha0160))
  · exact bytesToWordBE_lt_256 _

private theorem stmtEvalsA_safeERC20Impl_post_revert {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt1 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse}
    (ha0160 : a0 < 2 ^ 160)
    (hmem : rt1.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (hloc : rt1.locals =
      [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
        ("__solidcore_low_level_return", .tuple [.word 0, .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 0)],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0])
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3)) :
    ∃ rRev, StmtEvalsA ans table ctx rt1
      (.ifElse (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
          (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
        (.block
          [ .ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
              (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip,
            .assign (.var "success") (.binary .boolAnd
              (.binary .boolAnd (.var "__solidcore_yul_ok")
                (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
              (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0))) ])
        .skip)
      (.reverted rRev (.raw (byteArrayToBytes resp.returnData))) := by
  have hfr := safeERC20ImplFrame_props (tok := tok) hargOk 0
  have hcond := eval_post_cond (ctx := ctx) (rt := rt1) (ok := false)
    (w0 := safeERC20ScW0 k.sel a0 resp.returnData.data.toList)
    (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, SolidCore.Solidity.Source.boolWord])
    (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]) (safeERC20ScW0_lt ha0160)
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcond
  have hok0 : ExprEvals ctx rt1.pushScope (.var "__solidcore_yul_ok") (.word 0) rt1.pushScope :=
    exprEvals_var_word (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?])
  have hbub : ExprEvals ctx rt1.pushScope (.var "bubble") (.word 1) rt1.pushScope :=
    exprEvals_var_word (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, hfr.2.1])
  have hbc := exprEvals_boolAnd (exprEvals_unaryLogicalNot hok0 (by decide)) (by decide) (fun _ => hbub) (fun _ => by decide)
  have hrev : StmtEvalsA ans table ctx rt1.pushScope.pushScope (.revertBytes (.var "__solidcore_yul_ret"))
      (.reverted rt1.pushScope.pushScope (.raw (byteArrayToBytes resp.returnData))) :=
    stmtEvalsA_revertBytes (v := .bytes (byteArrayToBytes resp.returnData)) (mv := .bytes (byteArrayToBytes resp.returnData))
      (exprEvals_to_A ans (exprEvals_var_bytes (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]) hmem))
      (by simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, solidcore_simps])
      (by simp [Value.asBytes?, map_normByte_byteArrayToBytes])
  have hrevList : StmtListEvalsA ans table ctx rt1.pushScope.pushScope [.revertBytes (.var "__solidcore_yul_ret")]
      (.reverted rt1.pushScope.pushScope (.raw (byteArrayToBytes resp.returnData))) :=
    stmtListEvalsA_cons_abrupt hrev (fun _ h => by cases h)
  have hinner : StmtEvalsA ans table ctx rt1.pushScope
      (.ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
        (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip)
      (.reverted rt1.pushScope (.raw (byteArrayToBytes resp.returnData))) :=
    stmtEvalsA_ifElse_true (exprEvals_to_A ans hbc) rfl (by decide)
      (by simpa [Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using stmtEvalsA_block hrevList)
  exact ⟨_, stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by decide)
    (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hinner (fun _ h => by cases h)))⟩

private def safeERC20ImplPostStmt : CStmt :=
  .ifElse (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
      (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1))))
    (.block
      [ .ifElse (.binary .boolAnd (.unary .logicalNot (.var "__solidcore_yul_ok")) (.var "bubble"))
          (.block [.revertBytes (.var "__solidcore_yul_ret")]) .skip,
        .assign (.var "success") (.binary .boolAnd
          (.binary .boolAnd (.var "__solidcore_yul_ok")
            (.binary .eq (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 0)))
          (.binary .gt (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var "token")))) (.word 0))) ])
    .skip

private theorem stmtEvalsA_safeERC20Impl_post_ok_fb {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt1 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse}
    (ht160 : tok < 2 ^ 160) (hRet256 : resp.returnData.data.toList.length < 2 ^ 256)
    (hCode256 : (rt1.state.envAccountCode ctx tok).length < 2 ^ 256)
    (hmem : rt1.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (hloc : rt1.locals =
      [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
        ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 1])
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3))
    (hw1 : safeERC20ScW0 k.sel a0 resp.returnData.data.toList ≠ 1)
    (hcond : ExprEvals ctx rt1
      (.unary .logicalNot (.binary .boolAnd (.var "__solidcore_yul_ok")
        (.binary .eq (.castOp .uintCleanup 256 (.var "__solidcore_yul_w0")) (.word 1)))) (.word 1) rt1) :
    let okPost := safeERC20PostOk k a0 resp.returnData.data.toList (rt1.state.envAccountCode ctx tok).length
    StmtEvalsA ans table ctx rt1 safeERC20ImplPostStmt
      (.normal { rt1 with locals :=
        [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] }) := by
  intro okPost; have hfr := safeERC20ImplFrame_props (tok := tok) hargOk 1
  have hok1 : ExprEvals ctx rt1.pushScope (.var "__solidcore_yul_ok") (.word 1) rt1.pushScope :=
    exprEvals_var_word (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?])
  have hbc := exprEvals_boolAnd (b := .var "bubble") (exprEvals_unaryLogicalNot hok1 (by decide)) (by decide)
    (wb := 0) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hskip := stmtEvalsA_ifElse_false (ans := ans) (table := table) (t := .block [.revertBytes (.var "__solidcore_yul_ret")])
    (exprEvals_to_A ans hbc) rfl (by decide) (stmtEvalsA_skip _ _ _ _)
  have hfb := eval_fallback_success (ctx := ctx) (rt := rt1.pushScope) (tok := tok) (ret := resp.returnData) (idRet := idRet)
    (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?])
    (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, hfr.1]) ht160
    (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]) hmem hRet256 hCode256
  have hokEq : (decide (resp.returnData.data.toList.length = 0) && decide ((rt1.pushScope.state.envAccountCode ctx tok).length > 0)) = okPost := by
    unfold okPost safeERC20PostOk; rw [Nat.mod_eq_of_lt hRet256]; simp [hw1, Runtime.pushScope]
  rw [hokEq] at hfb
  set rt2 := { rt1 with locals := [[], [("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
      ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
      ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
     [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] }
  have hass2 := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := rt1.pushScope) (rt' := rt2) (name := "success")
    (by simp [Runtime.pushScope, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1])
    (by simp [Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1])
    (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1]) rfl hfb
    (by simp [Runtime.assignLocal?, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, hloc, hfr.2.2.1, hfr.2.2.2, Value.coerceLike?, rt2])
  have hblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hskip (stmtListEvalsA_cons_normal hass2 (stmtListEvalsA_nil _ _ _ _)))
  simpa [safeERC20ImplPostStmt, Result.mapRuntime, Runtime.popScope, Runtime.pushScope, rt2] using
    stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by decide) hblk

private theorem stmtEvalsA_safeERC20Impl_post_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt1 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse}
    (ht160 : tok < 2 ^ 160) (ha0160 : a0 < 2 ^ 160)
    (hRet256 : resp.returnData.data.toList.length < 2 ^ 256)
    (hCode256 : (rt1.state.envAccountCode ctx tok).length < 2 ^ 256)
    (hmem : rt1.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (hloc : rt1.locals =
      [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
        ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 1])
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3)) :
    let okPost := safeERC20PostOk k a0 resp.returnData.data.toList (rt1.state.envAccountCode ctx tok).length
    StmtEvalsA ans table ctx rt1 safeERC20ImplPostStmt
      (.normal { rt1 with locals :=
        [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] }) := by
  intro okPost
  have hcond := eval_post_cond (ctx := ctx) (rt := rt1) (ok := true)
    (w0 := safeERC20ScW0 k.sel a0 resp.returnData.data.toList)
    (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, SolidCore.Solidity.Source.boolWord])
    (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]) (safeERC20ScW0_lt ha0160)
  by_cases hw1 : safeERC20ScW0 k.sel a0 resp.returnData.data.toList = 1
  · simp only [hw1, Bool.true_and, decide_true, ↓reduceIte] at hcond
    have hokT : okPost = true := by simp [okPost, safeERC20PostOk, hw1]
    have hrtEq : { rt1 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] } = rt1 := by
      rw [hokT]; simp only [↓reduceIte, ← hloc]
    rw [hrtEq]; exact stmtEvalsA_ifElse_false (exprEvals_to_A ans hcond) rfl (by decide) (stmtEvalsA_skip _ _ _ _)
  · simp only [hw1, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond
    exact stmtEvalsA_safeERC20Impl_post_ok_fb ht160 hRet256 hCode256 hmem hloc hargOk hw1 hcond

/-! ## Stepping `safeERC20ImplBody` and `safeERC20PubBody` end-to-end -/

/-- The first address argument name in `safeERC20ImplBody` (`"to"` or `"from"`). -/
def safeERC20A0Var : SafeERC20Kind → String
  | .transfer => "to"
  | .transferFrom => "from"

/-- Hoisted `_ic_arg_*` frame inside `safeERC20PubBody`. -/
def safeERC20ArgFrame (k : SafeERC20Kind) (tok : Nat) (argVs : List Nat) : Frame :=
  match k, argVs with
  | .transfer, [dst, amt] =>
      [("_ic_arg_3", .word 1), ("_ic_arg_2", .word amt), ("_ic_arg_1", .word dst), ("_ic_arg_0", .word tok)]
  | .transferFrom, [frm, dst, amt] =>
      [("_ic_arg_4", .word 1), ("_ic_arg_3", .word amt), ("_ic_arg_2", .word dst), ("_ic_arg_1", .word frm), ("_ic_arg_0", .word tok)]
  | _, _ => []

private theorem assignTuple_yul_ok_ret {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {ok : Bool} {ret : ByteArray} {id0 : Nat} {tailLocs : List Frame}
    (hloc : rt.locals =
      [("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord ok), .bytes (byteArrayToBytes ret)]),
       ("__solidcore_yul_ret", .memoryRef id0), ("__solidcore_yul_ok", .word 0)] :: tailLocs) :
    let rtA := (rt.allocMemory (.bytes (byteArrayToBytes ret))).1
    let idRet := rt.nextMemory
    StmtEvalsA ans table ctx rt
      (.assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")]
        (.var "__solidcore_low_level_return"))
      (.normal { rtA with
        locals := [("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord ok), .bytes (byteArrayToBytes ret)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord ok))] :: tailLocs }) := by
  intro rtA idRet
  have htmp : ExprEvals ctx rt (.var "__solidcore_low_level_return")
      (.tuple [.word (SolidCore.Solidity.Source.boolWord ok), .bytes (byteArrayToBytes ret)]) rt := by
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?,
      Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps]
  have hwT : runAns ans (LValues.writeTupleWithRuntime ctx rt
      [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")]
      [.word (SolidCore.Solidity.Source.boolWord ok), .bytes (byteArrayToBytes ret)]) =
      .ok { rtA with locals := [("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord ok), .bytes (byteArrayToBytes ret)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord ok))] :: tailLocs } := by
    simp [LValues.writeTupleWithRuntime, LValues.resolveTupleWithRuntime, LValues.writeResolvedRightToLeft,
      LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
      ResolvedLValue.freezeIndexedStoragePath, ResolvedLValue.asStoragePath?, ResolvedLValue.write,
      Runtime.lookupStorageBase?, Runtime.lookupLocal?, Runtime.assignLocal?, Runtime.assignLocalRaw?,
      Runtime.memoryStoredValue, Runtime.allocMemory, Value.isMemoryObject, Value.coerceLike?,
      hloc, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, rtA, idRet, solidcore_simps]; rfl
  exact stmtEvalsA_assignTuple (fun _ h => by rcases h with rfl | rfl <;> rfl)
    (exprEvals_to_A ans htmp) hwT

/-- Argument bounds for `SafeERC20.safeTransfer` / `safeTransferFrom`. -/
def SafeERC20ArgBounds (k : SafeERC20Kind) (a0 : Nat) (argVs : List Nat) : Prop :=
  match k, argVs with
  | .transfer, [dst, amt] => dst = a0 ∧ dst < 2 ^ 160 ∧ amt < 2 ^ 256
  | .transferFrom, [frm, dst, amt] => frm = a0 ∧ frm < 2 ^ 160 ∧ dst < 2 ^ 160 ∧ amt < 2 ^ 256
  | _, _ => False

private theorem coerce_tuple_bool_bytes (b : Bool) (bs : List Byte) :
    Ty.coerceValue? (.tuple [.bool, .bytesCalldata]) (.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) =
      some (.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) := by
  have h0 : wordEq 0 0 = true ∧ normWord 0 = 0 := ⟨by decide, normWord_of_lt (by decide)⟩
  have h1 : wordEq 1 1 = true ∧ normWord 1 = 1 := ⟨by decide, normWord_of_lt (by decide)⟩
  cases b <;> simp [Ty.coerceValue?, Ty.coerceTupleValues?, SolidCore.Solidity.Source.boolWord, h0.1, h0.2, h1.1, h1.2, bind, Option.bind]

private theorem stmtEvalsA_safeERC20Impl_call1 {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 : Runtime} {k : SafeERC20Kind} {tok a0 : Nat} {argVs : List Nat} (hns : ctx.selfDispatch? = none)
    (hloc : rt0.locals = [[("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0])
    (hargB : SafeERC20ArgBounds k a0 argVs) :
    let resp : CallResponse := ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))
    let (encTys, encArgs) := match k with
      | .transfer => ([Ty.address, Ty.uint256], [Expr.var "to", Expr.var "value"])
      | .transferFrom => ([Ty.address, Ty.address, Ty.uint256], [Expr.var "from", Expr.var "to", Expr.var "value"])
    ∃ rt4 idRet,
      StmtListEvalsA ans table ctx rt0.pushScope
        [ .varDecl .bool "__solidcore_yul_ok" none, .memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none,
          .varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return"
            (some (.lowLevelCall .call (.var "token") (.encode .withSelector (some (.var "selector")) [] encTys encArgs) (.word 0) none false)),
          .assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")] (.var "__solidcore_low_level_return") ] (.normal rt4) ∧
      rt4.state = { adoptWorld resp.postWorld ctx rt0.state with
        externalInteractions := (adoptWorld resp.postWorld ctx rt0.state).externalInteractions ++
          [.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none)] } ∧
      rt4.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)) ∧
      rt4.locals = [[("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0] := by
  intro resp
  have hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3) := by
    cases k <;> rcases argVs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [SafeERC20ArgBounds] at hargB ⊢
  have hfr := safeERC20ImplFrame_props (tok := tok) hargOk 0
  set rt1 := rt0.pushScope.declareLocal "__solidcore_yul_ok" (.word 0)
  have hs1 : StmtEvalsA ans table ctx rt0.pushScope (.varDecl .bool "__solidcore_yul_ok" none) (.normal rt1) := by
    simpa [rt1, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt0.pushScope .bool "__solidcore_yul_ok"
  set rt2 := (rt1.allocMemory (.bytes [])).1.declareLocal "__solidcore_yul_ret" (.memoryRef rt1.nextMemory)
  have hs2 : StmtEvalsA ans table ctx rt1 (.memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none) (.normal rt2) :=
    stmtEvalsA_memoryVarDecl_none (by simp [Runtime.declareMemoryLocal, Runtime.allocMemory, Ty.defaultValue, Ty.coerceValue?, Runtime.memoryStoredValue, rt2])
  have htok2 : ExprEvals ctx rt2 (.var "token") (.word tok) rt2 :=
    exprEvals_var_word (by simp [rt2, rt1, Runtime.declareLocal, Runtime.allocMemory, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hfr.1])
  have henc2 : ExprEvals ctx rt2 _ (.bytes (safeERC20Calldata k argVs)) rt2 :=
    eval_safeERC20_encode (ctx := ctx) (rt := rt2) (k := k) (argVs := argVs)
      (by simp [rt2, rt1, Runtime.declareLocal, Runtime.allocMemory, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
      (by cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact hargB.elim
          · refine ⟨?_, hargB.2.1, ?_, hargB.2.2⟩ <;> simp [rt2, rt1, Runtime.declareLocal, Runtime.allocMemory, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame]
          · refine ⟨?_, hargB.2.1, ?_, hargB.2.2.1, ?_, hargB.2.2.2⟩ <;> simp [rt2, rt1, Runtime.declareLocal, Runtime.allocMemory, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame])
  have hll2 := exprEvalsA_lowLevel_call0 ans ctx rt2 htok2 henc2 (map_normByte_safeERC20Calldata k argVs) hns
  set rt3 := ({ rt2 with state := adoptWorld resp.postWorld ctx rt2.state }.recordExternalInteraction (.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none))).declareLocal
    "__solidcore_low_level_return" (.tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)])
  have hs3 : StmtEvalsA ans table ctx rt2 (.varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return" _) (.normal rt3) :=
    stmtEvalsA_varDecl_some hll2 (coerce_tuple_bool_bytes resp.success (byteArrayToBytes resp.returnData))
  have hs4 := assignTuple_yul_ok_ret (ans := ans) (table := table) (ctx := ctx) (rt := rt3) (ok := resp.success) (ret := resp.returnData) (id0 := rt1.nextMemory)
    (tailLocs := [[("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0]) (by simp [rt3, rt2, rt1, Runtime.declareLocal, Runtime.recordExternalInteraction, Runtime.allocMemory, Runtime.pushScope, hloc, LocalEnv.declare])
  exact ⟨_, _, stmtListEvalsA_cons_normal hs1 (stmtListEvalsA_cons_normal hs2 (stmtListEvalsA_cons_normal hs3 (stmtListEvalsA_cons_normal hs4 (stmtListEvalsA_nil _ _ _ _)))),
    by simp [rt3, rt2, rt1, Runtime.allocMemory, Runtime.declareLocal, Runtime.recordExternalInteraction, Runtime.pushScope],
    by simp [Runtime.loadMemory?, Runtime.allocMemory, MemoryMap.lookup?, MemoryMap.insertLoop], rfl⟩

private theorem stmtEvalsA_safeERC20Impl_w0_step {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt4 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse}
    (hm : ctx.memoryAllocationLimit? = none) (ha0160 : a0 < 2 ^ 160)
    (hRet256 : resp.returnData.data.toList.length < 2 ^ 256)
    (hmem : rt4.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (hloc : rt4.locals = [[("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0])
    (hargB : SafeERC20ArgBounds k a0 argVs) :
    let w0Raw := bytesToWordBE (((resp.returnData.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte)
    let rt5 := rt4.declareLocal "__solidcore_yul_w0" (.word w0Raw)
    let rt6 := { rt5 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
        ("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0] }
    StmtEvalsA ans table ctx rt4 (.varDecl .uint256 "__solidcore_yul_w0"
      (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
        (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata] [.var "__solidcore_yul_ret", .newBytes (.word 32)]))))) (.normal rt5) ∧
    StmtEvalsA ans table ctx rt5
      (.ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
        (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr (safeERC20A0Var k))]) .skip) (.normal rt6) := by
  intro w0Raw rt5 rt6
  have hdec := eval_safeERC20_decode (ctx := ctx) (rt := rt4) (ret := resp.returnData) (idRet := idRet) hm
    (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]) hmem
  have ha0L : rt5.lookupLocal? (safeERC20A0Var k) = some (.word a0) := by
    cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact hargB.elim
    · obtain ⟨rfl, _⟩ := hargB; simp [rt5, safeERC20A0Var, Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame]
    · obtain ⟨rfl, _⟩ := hargB; simp [rt5, safeERC20A0Var, Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame]
  have hs6 := stmtEvalsA_w0_patch (ans := ans) (table := table) (ctx := ctx) (rt := rt5) (k := k)
    (a0Var := safeERC20A0Var k) (a0 := a0) (ret := resp.returnData) (idRet := idRet)
    (by simp [rt5, Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]) ha0L ha0160
    (by simp [rt5, Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simpa [rt5, Runtime.declareLocal, Runtime.loadMemory?] using hmem)
    (by simp [rt5, Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, w0Raw])
    (by simp [rt5, Runtime.declareLocal, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [rt5, Runtime.declareLocal, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    hRet256 (rt' := rt6)
    (by simp [rt5, rt6, Runtime.declareLocal, Runtime.assignLocal?, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, Value.coerceLike?])
  have hrt6Eq : (if resp.returnData.data.toList.length < 32 then rt6 else rt5) = rt6 := by
    by_cases hlt : resp.returnData.data.toList.length < 32
    · rw [if_pos hlt]
    · rw [if_neg hlt]; simp only [rt6, rt5, Runtime.declareLocal, LocalEnv.declare, hloc]; congr 1; simp only [safeERC20ScW0, hlt, ↓reduceIte, w0Raw]
  rw [hrt6Eq] at hs6
  exact ⟨stmtEvalsA_varDecl_some (exprEvals_to_A ans hdec) rfl, hs6⟩

private theorem stmtEvalsA_safeERC20Impl_call2 {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt4 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse}
    (hm : ctx.memoryAllocationLimit? = none) (ha0160 : a0 < 2 ^ 160)
    (hRet256 : resp.returnData.data.toList.length < 2 ^ 256)
    (hmem : rt4.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (hloc : rt4.locals = [[("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0])
    (hargB : SafeERC20ArgBounds k a0 argVs) :
    StmtListEvalsA ans table ctx rt4
      [ .varDecl .uint256 "__solidcore_yul_w0"
          (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
            (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata] [.var "__solidcore_yul_ret", .newBytes (.word 32)])))),
        .ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
          (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr (safeERC20A0Var k))]) .skip,
        .assign (.var "success") (.var "__solidcore_yul_ok") ]
      (.normal { rt4 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (SolidCore.Solidity.Source.boolWord resp.success)] }) := by
  have hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3) := by
    cases k <;> rcases argVs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [SafeERC20ArgBounds] at hargB ⊢
  have hfr := safeERC20ImplFrame_props (tok := tok) hargOk 0
  obtain ⟨hs5, hs6⟩ := stmtEvalsA_safeERC20Impl_w0_step (ans := ans) (table := table) (ctx := ctx) (rt4 := rt4)
    (k := k) (tok := tok) (a0 := a0) (idRet := idRet) (argVs := argVs) (resp := resp) hm ha0160 hRet256 hmem hloc hargB
  set rt6 := { rt4.declareLocal "__solidcore_yul_w0" (.word (bytesToWordBE (((resp.returnData.data.toList.map UInt8.toNat ++ List.replicate 32 0).take 32).map normByte))) with locals :=
    [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
      ("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
      ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
     [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0] }
  have hs7 := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := rt6) (name := "success")
    (rt' := { rt4 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
        ("__solidcore_low_level_return", .tuple [.word (SolidCore.Solidity.Source.boolWord resp.success), .bytes (byteArrayToBytes resp.returnData)]),
        ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word (SolidCore.Solidity.Source.boolWord resp.success))],
       [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs (SolidCore.Solidity.Source.boolWord resp.success)] })
    (by simp [rt6, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1])
    (by simp [rt6, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1])
    (by simp [rt6, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hfr.2.2.1]) rfl
    (exprEvals_var_word (x := "__solidcore_yul_ok") (w := SolidCore.Solidity.Source.boolWord resp.success) (by simp [rt6, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]))
    (by simp [rt6, Runtime.assignLocal?, Runtime.lookupLocal?, Runtime.declareLocal, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, hfr.2.2.1, hfr.2.2.2, Value.coerceLike?])
  exact stmtListEvalsA_cons_normal hs5 (stmtListEvalsA_cons_normal hs6 (stmtListEvalsA_cons_normal hs7 (stmtListEvalsA_nil _ _ _ _)))

private theorem stmtEvalsA_valCleanup_noop {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amt : Nat} (hamt : amt < 2 ^ 256)
    (hlk : rt.lookupLocal? "value" = some (.word amt))
    (hass : rt.assignLocal? "value" (.word amt) = some rt) :
    StmtEvalsA ans table ctx rt (.assign (.var "value") (.castOp .uintCleanup 256 (.var "value"))) (.normal rt) :=
  stmtEvalsA_assign_var (name := "value")
    (by simp [Runtime.lookupMemoryRef?, hlk]) (by simp [Runtime.lookupStorageBase?, hlk])
    (by simp [hlk]) rfl (exprEvals_uintCleanup (exprEvals_var_word hlk) (uintCleanup_word_of_lt (by decide) (by decide) hamt)) hass

private theorem sc_bind_assoc {α β γ : Type} (m : SolI α) (f : α → SolI β) (g : β → SolI γ) :
    (m >>= f) >>= g = m >>= (fun x => f x >>= g) := by
  induction m with
  | done a => cases a <;> rfl
  | request q k ih => simp only [Bind.bind, EvmCompiler.Simulation.Interaction.bind]; congr 1; funext a; exact ih a

private theorem evalList_append_sc (n : Nat) (table : FunctionTable) (ctx : Context) :
    ∀ (cs1 cs2 : List CStmt) (rt : Runtime),
      Stmt.evalList n table ctx rt (cs1 ++ cs2) =
        (Stmt.evalList n table ctx rt cs1) >>= fun
          | .normal rt1 => Stmt.evalList n table ctx rt1 cs2
          | r => pure r
  | [], _, _ => by simp [Stmt.evalList, bind, pure, EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure]
  | c :: cs1, cs2, rt => by
      simp only [List.cons_append, Stmt.evalList]
      rw [sc_bind_assoc]; congr 1; funext r
      cases r with
      | normal rt1 => exact evalList_append_sc n table ctx cs1 cs2 rt1
      | _ => rfl

private theorem stmtListEvalsA_append_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {cs1 cs2 : List CStmt} {rt rt1 : Runtime} {r : Result}
    (h1 : StmtListEvalsA ans table ctx rt cs1 (.normal rt1))
    (h2 : StmtListEvalsA ans table ctx rt1 cs2 r) :
    StmtListEvalsA ans table ctx rt (cs1 ++ cs2) r := by
  obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2
  refine ⟨max n1 n2, fun m hm => ?_⟩
  rw [evalList_append_sc, runAns_bind, hn1 m (le_trans (Nat.le_max_left _ _) hm)]
  exact hn2 m (le_trans (Nat.le_max_right _ _) hm)

private theorem stmtListEvalsA_skips_prefix {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {k : SafeERC20Kind} {ss : List CStmt} {res : Result}
    (h : StmtListEvalsA ans table ctx rt ss res) :
    StmtListEvalsA ans table ctx rt ((match k with | .transfer => [Stmt.skip, Stmt.skip] | .transferFrom => [Stmt.skip, Stmt.skip, Stmt.skip]) ++ ss) res := by
  cases k with
  | transfer => exact stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) h)
  | transferFrom =>
      exact stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _)
        (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) h))

private theorem stmtEvalsA_valCleanup_impl {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 : Runtime} {k : SafeERC20Kind} {tok a0 : Nat} {argVs : List Nat}
    (hloc : rt0.locals = [safeERC20ImplFrame k tok argVs 0]) (hargB : SafeERC20ArgBounds k a0 argVs) :
    StmtEvalsA ans table ctx rt0.pushScope (.assign (.var "value") (.castOp .uintCleanup 256 (.var "value"))) (.normal rt0.pushScope) := by
  cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact hargB.elim
  · exact stmtEvalsA_valCleanup_noop hargB.2.2
      (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame])
      (by simp [Runtime.assignLocal?, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, safeERC20ImplFrame, Value.coerceLike?])
  · exact stmtEvalsA_valCleanup_noop hargB.2.2.2
      (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20ImplFrame])
      (by simp [Runtime.assignLocal?, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, safeERC20ImplFrame, Value.coerceLike?])

private theorem stmtEvalsA_safeERC20Impl_wrap_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 rtSel rt4 : Runtime} {k : SafeERC20Kind} {tok a0 idRet : Nat} {argVs : List Nat} {resp : CallResponse} {st' : State}
    (ht160 : tok < 2 ^ 160) (ha0160 : a0 < 2 ^ 160) (hRet256 : resp.returnData.data.toList.length < 2 ^ 256)
    (hCode256 : ((adoptWorld resp.postWorld ctx rt0.state).envAccountCode ctx tok).length < 2 ^ 256)
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3))
    (hvalNoop : StmtEvalsA ans table ctx rt0.pushScope (.assign (.var "value") (.castOp .uintCleanup 256 (.var "value"))) (.normal rt0.pushScope))
    (hselD : StmtEvalsA ans table ctx rt0.pushScope.pushScope (.varDecl (.fixedBytes 4) "selector" (some (.word k.sel))) (.normal rtSel))
    (hst4' : rt4.state = st')
    (hst' : st' = { adoptWorld resp.postWorld ctx rt0.state with externalInteractions := (adoptWorld resp.postWorld ctx rt0.state).externalInteractions ++
      [.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none)] })
    (hmem4 : rt4.loadMemory? idRet = some (.bytes (byteArrayToBytes resp.returnData)))
    (h12 : StmtListEvalsA ans table ctx rtSel.pushScope
      ([ .varDecl .bool "__solidcore_yul_ok" none, .memoryVarDecl .bytesCalldata "__solidcore_yul_ret" none,
         .varDecl (.tuple [.bool, .bytesCalldata]) "__solidcore_low_level_return"
           (some (.lowLevelCall .call (.var "token") (.encode .withSelector (some (.var "selector")) []
             (match k with | .transfer => [.address, .uint256] | .transferFrom => [.address, .address, .uint256])
             (match k with | .transfer => [.var "to", .var "value"] | .transferFrom => [.var "from", .var "to", .var "value"])) (.word 0) none false)),
         .assignTuple [some (.var "__solidcore_yul_ok"), some (.var "__solidcore_yul_ret")] (.var "__solidcore_low_level_return") ] ++
       [ .varDecl .uint256 "__solidcore_yul_w0" (some (.castOp .uintCleanup 256 (.abiDecode [.uint256] [.uint 256]
           (.encode .packed none [0, 0] [.bytesCalldata, .bytesCalldata] [.var "__solidcore_yul_ret", .newBytes (.word 32)])))),
         .ifElse (.binary .lt (.castOp .uintCleanup 256 (.length (.var "__solidcore_yul_ret"))) (.word 32))
           (.block [.assign (.var "__solidcore_yul_w0") (safeERC20W0PatchExpr (safeERC20A0Var k))]) .skip,
         .assign (.var "success") (.var "__solidcore_yul_ok") ])
      (.normal { rt4 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 1] })) :
    let okPost := safeERC20PostOk k a0 resp.returnData.data.toList ((adoptWorld resp.postWorld ctx rt0.state).envAccountCode ctx tok).length
    ∃ rtEnd, StmtEvalsA ans table ctx rt0 (safeERC20ImplBody k) (.normal rtEnd) ∧
      rtEnd.state = st' ∧ rtEnd.locals = [safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] := by
  intro okPost
  have hpost := stmtEvalsA_safeERC20Impl_post_ok (ans := ans) (table := table) (ctx := ctx)
    (rt1 := { rt4 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
      ("__solidcore_low_level_return", .tuple [.word 1, .bytes (byteArrayToBytes resp.returnData)]),
      ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 1)], [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 1] })
    (k := k) (tok := tok) (a0 := a0) (idRet := idRet) (argVs := argVs) (resp := resp)
    ht160 ha0160 hRet256 (by simpa [hst4', hst', State.envAccountCode, State.envAccount?] using hCode256) hmem4 rfl hargOk
  have hinner := stmtEvalsA_block (stmtListEvalsA_append_normal h12 (stmtListEvalsA_cons_normal hpost (stmtListEvalsA_nil _ _ _ _)))
  have hmid := stmtEvalsA_block (stmtListEvalsA_cons_normal hselD (stmtListEvalsA_cons_normal hinner (stmtListEvalsA_nil _ _ _ _)))
  have htail := stmtListEvalsA_cons_normal hvalNoop (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _)
    (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_normal hmid (stmtListEvalsA_nil _ _ _ _))))
  have hlen4 : (rt4.state.envAccountCode ctx tok).length = ((adoptWorld resp.postWorld ctx rt0.state).envAccountCode ctx tok).length := by
    simp [hst4', hst', State.envAccountCode, State.envAccount?]
  have hres := stmtEvalsA_block (stmtListEvalsA_skips_prefix (k := k) htail); refine ⟨{ rt4 with locals := [safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] }, ?_, hst4', rfl⟩
  cases k <;> simpa [safeERC20ImplBody, safeERC20ImplPostStmt, safeERC20A0Var, Result.mapRuntime, Runtime.popScope, hlen4, okPost] using hres

private theorem stmtEvalsA_safeERC20Impl {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 : Runtime} {k : SafeERC20Kind} {tok a0 : Nat} {argVs : List Nat}
    (hm : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (ht160 : tok < 2 ^ 160) (ha0160 : a0 < 2 ^ 160)
    (hRet256 : (ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))).returnData.data.toList.length < 2 ^ 256)
    (hCode256 : ((adoptWorld (ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))).postWorld ctx rt0.state).envAccountCode ctx tok).length < 2 ^ 256)
    (hloc : rt0.locals = [safeERC20ImplFrame k tok argVs 0]) (hargB : SafeERC20ArgBounds k a0 argVs) :
    let resp : CallResponse := ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))
    let st' := { adoptWorld resp.postWorld ctx rt0.state with
      externalInteractions := (adoptWorld resp.postWorld ctx rt0.state).externalInteractions ++
        [.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none)] }
    let okPost := safeERC20PostOk k a0 resp.returnData.data.toList ((adoptWorld resp.postWorld ctx rt0.state).envAccountCode ctx tok).length
    if !resp.success then
      ∃ rRev, StmtEvalsA ans table ctx rt0 (safeERC20ImplBody k) (.reverted rRev (.raw (byteArrayToBytes resp.returnData)))
    else
      ∃ rtEnd, StmtEvalsA ans table ctx rt0 (safeERC20ImplBody k) (.normal rtEnd) ∧
        rtEnd.state = st' ∧ rtEnd.locals = [safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)] := by
  intro resp st' okPost
  have hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3) := by
    cases k <;> rcases argVs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [SafeERC20ArgBounds] at hargB ⊢
  have hvalNoop := stmtEvalsA_valCleanup_impl (ans := ans) (table := table) (ctx := ctx) hloc hargB
  set rtSel := rt0.pushScope.pushScope.declareLocal "selector" (.fixedBytes 4 k.sel)
  have hselD : StmtEvalsA ans table ctx rt0.pushScope.pushScope (.varDecl (.fixedBytes 4) "selector" (some (.word k.sel))) (.normal rtSel) :=
    stmtEvalsA_varDecl_some (exprEvals_to_A ans (exprEvals_word ctx rt0.pushScope.pushScope k.sel))
      (by cases k <;> simp [SafeERC20Kind.sel, Ty.coerceValue?, solidcore_simps] <;> exact normWord_of_lt (by decide))
  obtain ⟨rt4, idRet, hc1, hst4, hmem4, hloc4⟩ := stmtEvalsA_safeERC20Impl_call1 (ans := ans) (table := table) (ctx := ctx)
    (rt0 := rtSel) (k := k) (tok := tok) (a0 := a0) (argVs := argVs) hns
    (by simp [rtSel, Runtime.declareLocal, Runtime.pushScope, hloc, LocalEnv.declare]) hargB
  have hc2 := stmtEvalsA_safeERC20Impl_call2 (ans := ans) (table := table) (ctx := ctx) (rt4 := rt4) (k := k)
    (tok := tok) (a0 := a0) (idRet := idRet) (argVs := argVs) (resp := resp) hm ha0160 hRet256 hmem4 hloc4 hargB
  have h12 := stmtListEvalsA_append_normal hc1 hc2
  cases hs : resp.success with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [show SolidCore.Solidity.Source.boolWord resp.success = 0 by simp [hs, SolidCore.Solidity.Source.boolWord]] at h12
      obtain ⟨rRev, hpost⟩ := stmtEvalsA_safeERC20Impl_post_revert (ans := ans) (table := table) (ctx := ctx)
        (rt1 := { rt4 with locals := [[("__solidcore_yul_w0", .word (safeERC20ScW0 k.sel a0 resp.returnData.data.toList)),
          ("__solidcore_low_level_return", .tuple [.word 0, .bytes (byteArrayToBytes resp.returnData)]),
          ("__solidcore_yul_ret", .memoryRef idRet), ("__solidcore_yul_ok", .word 0)],
         [("selector", .fixedBytes 4 k.sel)], [], safeERC20ImplFrame k tok argVs 0] })
        (k := k) (tok := tok) (a0 := a0) (idRet := idRet) (argVs := argVs) (resp := resp) ha0160 hmem4 rfl hargOk
      have hinner := stmtEvalsA_block (stmtListEvalsA_append_normal h12 (stmtListEvalsA_cons_abrupt (ss := []) hpost (fun _ h => by cases h)))
      have hmid := stmtEvalsA_block (stmtListEvalsA_cons_normal hselD (stmtListEvalsA_cons_abrupt (ss := []) hinner (fun _ h => by cases h)))
      have htail := stmtListEvalsA_cons_normal hvalNoop (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _)
        (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_abrupt (ss := []) hmid (fun _ h => by cases h))))
      have hres := stmtEvalsA_block (stmtListEvalsA_skips_prefix (k := k) htail); exact ⟨_, by cases k <;> simpa [safeERC20ImplBody, safeERC20A0Var, Result.mapRuntime] using hres⟩
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show SolidCore.Solidity.Source.boolWord resp.success = 1 by simp [hs, SolidCore.Solidity.Source.boolWord]] at h12
      exact stmtEvalsA_safeERC20Impl_wrap_ok ht160 ha0160 hRet256 hCode256 hargOk hvalNoop hselD hst4 rfl hmem4 (by cases k <;> exact h12)

/-- Initial frame of `SafeERC20.safeTransfer` / `safeTransferFrom`. -/
def safeERC20PubFrame (k : SafeERC20Kind) (tok : Nat) (argVs : List Nat) : Frame :=
  match k, argVs with
  | .transfer, [dst, amt] => [("token", .word tok), ("to", .word dst), ("value", .word amt)]
  | .transferFrom, [frm, dst, amt] => [("token", .word tok), ("from", .word frm), ("to", .word dst), ("value", .word amt)]
  | _, _ => []

/-- Call-argument declarations inside `safeERC20PubBody`. -/
def safeERC20PubCallDecls : SafeERC20Kind → List CStmt
  | .transfer =>
      [ .varDecl .address "_ic_arg_0" (some (.var "token")),
        .varDecl .address "_ic_arg_1" (some (.var "to")),
        .varDecl .uint256 "_ic_arg_2" (some (.castOp .uintCleanup 256 (.var "value"))),
        .varDecl .bool "_ic_arg_3" (some (.word 1)) ]
  | .transferFrom =>
      [ .varDecl .address "_ic_arg_0" (some (.var "token")),
        .varDecl .address "_ic_arg_1" (some (.var "from")),
        .varDecl .address "_ic_arg_2" (some (.var "to")),
        .varDecl .uint256 "_ic_arg_3" (some (.castOp .uintCleanup 256 (.var "value"))),
        .varDecl .bool "_ic_arg_4" (some (.word 1)) ]

private theorem eval_pubCallDecls {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat}
    (hloc : rt.locals = [[], [("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs])
    (hargB : match k, argVs with
      | .transfer, [dst, amt] => dst < 2 ^ 160 ∧ amt < 2 ^ 256
      | .transferFrom, [frm, dst, amt] => frm < 2 ^ 160 ∧ dst < 2 ^ 160 ∧ amt < 2 ^ 256
      | _, _ => False) :
    StmtListEvalsA ans table ctx rt (safeERC20PubCallDecls k)
      (.normal { rt with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }) := by
  cases k with
  | transfer =>
      rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> try exact hargB.elim
      have h0 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (rt := rt) (ty := .address) (name := "_ic_arg_0")
        (exprEvals_to_A ans (exprEvals_var_word (x := "token") (w := tok) (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))) rfl
      have h1 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (ty := .address) (name := "_ic_arg_1")
        (exprEvals_to_A ans (exprEvals_var_word (x := "to") (w := dst) (rt := rt.declareLocal "_ic_arg_0" (.word tok))
          (by simp [Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))) rfl
      have h2 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (ty := .uint256) (name := "_ic_arg_2")
        (exprEvals_to_A ans (exprEvals_uintCleanup (exprEvals_var_word (x := "value") (w := amt)
          (rt := (rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word dst))
          (by simp [Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))
          (uintCleanup_word_of_lt (by decide) (by decide) hargB.2))) rfl
      have h3 : StmtEvalsA ans table ctx (((rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word dst)).declareLocal "_ic_arg_2" (.word amt))
          (.varDecl .bool "_ic_arg_3" (some (.word 1)))
          (.normal ((((rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word dst)).declareLocal "_ic_arg_2" (.word amt)).declareLocal "_ic_arg_3" (.word 1))) :=
        stmtEvalsA_varDecl_some (exprEvals_to_A ans (exprEvals_word ctx _ 1)) (by simp [Ty.coerceValue?, normWord_of_lt (by decide : 1 < 2 ^ 256), show wordEq 1 1 = true by decide])
      simpa [safeERC20PubCallDecls, safeERC20ArgFrame, Runtime.declareLocal, LocalEnv.declare, hloc] using
        stmtListEvalsA_cons_normal h0 (stmtListEvalsA_cons_normal h1 (stmtListEvalsA_cons_normal h2 (stmtListEvalsA_cons_normal h3 (stmtListEvalsA_nil _ _ _ _))))
  | transferFrom =>
      rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;> try exact hargB.elim
      have h0 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (rt := rt) (ty := .address) (name := "_ic_arg_0")
        (exprEvals_to_A ans (exprEvals_var_word (x := "token") (w := tok) (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))) rfl
      have h1 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (ty := .address) (name := "_ic_arg_1")
        (exprEvals_to_A ans (exprEvals_var_word (x := "from") (w := frm) (rt := rt.declareLocal "_ic_arg_0" (.word tok))
          (by simp [Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))) rfl
      have h2 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (ty := .address) (name := "_ic_arg_2")
        (exprEvals_to_A ans (exprEvals_var_word (x := "to") (w := dst) (rt := (rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word frm))
          (by simp [Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))) rfl
      have h3 := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (ty := .uint256) (name := "_ic_arg_3")
        (exprEvals_to_A ans (exprEvals_uintCleanup (exprEvals_var_word (x := "value") (w := amt)
          (rt := ((rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word frm)).declareLocal "_ic_arg_2" (.word dst))
          (by simp [Runtime.declareLocal, Runtime.lookupLocal?, hloc, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame]))
          (uintCleanup_word_of_lt (by decide) (by decide) hargB.2.2))) rfl
      have h4 : StmtEvalsA ans table ctx ((((rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word frm)).declareLocal "_ic_arg_2" (.word dst)).declareLocal "_ic_arg_3" (.word amt))
          (.varDecl .bool "_ic_arg_4" (some (.word 1)))
          (.normal (((((rt.declareLocal "_ic_arg_0" (.word tok)).declareLocal "_ic_arg_1" (.word frm)).declareLocal "_ic_arg_2" (.word dst)).declareLocal "_ic_arg_3" (.word amt)).declareLocal "_ic_arg_4" (.word 1))) :=
        stmtEvalsA_varDecl_some (exprEvals_to_A ans (exprEvals_word ctx _ 1)) (by simp [Ty.coerceValue?, normWord_of_lt (by decide : 1 < 2 ^ 256), show wordEq 1 1 = true by decide])
      simpa [safeERC20PubCallDecls, safeERC20ArgFrame, Runtime.declareLocal, LocalEnv.declare, hloc] using
        stmtListEvalsA_cons_normal h0 (stmtListEvalsA_cons_normal h1 (stmtListEvalsA_cons_normal h2 (stmtListEvalsA_cons_normal h3 (stmtListEvalsA_cons_normal h4 (stmtListEvalsA_nil _ _ _ _)))))

private theorem stmtEvalsA_safeERC20Pub_post {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat} {errName : String} {okPost : Bool}
    (hDecl : ∃ decl, ctx.errorDecl? errName = some decl ∧ decl.fields = [.address])
    (hloc : rt.locals = [[("_sol_hoist_0", .word (if okPost then 1 else 0))], [], safeERC20PubFrame k tok argVs])
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3)) :
    if okPost then
      StmtEvalsA ans table ctx rt
        (.ifElse (.unary .logicalNot (.var "_sol_hoist_0")) (.block [.revert errName [.var "token"]]) .skip) (.normal rt)
    else
      ∃ rRev, StmtEvalsA ans table ctx rt
        (.ifElse (.unary .logicalNot (.var "_sol_hoist_0")) (.block [.revert errName [.var "token"]]) .skip)
        (.reverted rRev (.custom errName [.word tok])) := by
  have htokF : (safeERC20PubFrame k tok argVs).lookup? "token" = some (.word tok) := by
    rcases hargOk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · rcases argVs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hl; rfl
    · rcases argVs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hl; rfl
  have hcond := exprEvals_unaryLogicalNot
    (exprEvals_var_word (ctx := ctx) (rt := rt) (x := "_sol_hoist_0") (w := if okPost then 1 else 0)
      (by simp [Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?]))
    (by cases okPost <;> decide)
  cases okPost with
  | true =>
      exact stmtEvalsA_ifElse_false (exprEvals_to_A ans hcond) rfl (by decide) (stmtEvalsA_skip _ _ _ _)
  | false =>
      obtain ⟨decl, hdecl, hfields⟩ := hDecl
      have he : runAns ans (Expr.evalList ctx rt.pushScope [.var "token"]) = .ok ([.word tok], rt.pushScope) := by
        simp [Expr.evalList, Expr.evalListFuel, Expr.listEvalFuel, Expr.evalFuel, Expr.orderFuel,
          Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?,
          htokF, Runtime.derefMemoryValue, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl
      have hrev : StmtEvalsA ans table ctx rt.pushScope (.revert errName [.var "token"])
          (.reverted rt.pushScope (.custom errName [.word tok])) :=
        stmtEvalsA_revert_custom (mvs := [.word tok]) he
          (by simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind, pure])
          hdecl (by simp [hfields, Ty.coerceTupleValues?, Ty.coerceValue?])
      exact ⟨_, stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by decide)
        (stmtEvalsA_block (stmtListEvalsA_cons_abrupt hrev (fun _ h => by cases h)))⟩

/-- Hoisted argument expressions passed from `safeERC20PubBody` to `fnImpl`. -/
def safeERC20ImplCallArgs : SafeERC20Kind → List CExpr
  | .transfer => [.var "_ic_arg_0", .var "_ic_arg_1", .var "_ic_arg_2", .var "_ic_arg_3"]
  | .transferFrom => [.var "_ic_arg_0", .var "_ic_arg_1", .var "_ic_arg_2", .var "_ic_arg_3", .var "_ic_arg_4"]

private theorem eval_pubCallArgs_frame {ans : Answerer} {ctx : Context} {rtCallPre : Runtime}
    {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat} {retVar : String} {fi : InternalFunction}
    {tailLocs : List Frame}
    (hfp : fi.params = safeERC20ImplParams k) (hfr : fi.returns = [⟨"success", .bool, false⟩])
    (hrv : retVar ≠ "_ic_arg_0" ∧ retVar ≠ "_ic_arg_1" ∧ retVar ≠ "_ic_arg_2" ∧ retVar ≠ "_ic_arg_3" ∧ retVar ≠ "_ic_arg_4")
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3))
    (hloc : rtCallPre.locals = ((retVar, .word 0) :: safeERC20ArgFrame k tok argVs) :: tailLocs) :
    let vals := match k, argVs with
      | .transfer, [dst, amt] => [Value.word tok, .word dst, .word amt, .word 1]
      | .transferFrom, [frm, dst, amt] => [Value.word tok, .word frm, .word dst, .word amt, .word 1]
      | _, _ => []
    runAns ans (Expr.evalRefArgList ctx rtCallPre (safeERC20ImplCallArgs k)) = .ok (vals, rtCallPre) ∧
    fi.initialFrame? vals = some (safeERC20ImplFrame k tok argVs 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hrv
  have h1eq : wordEq 1 1 = true := by decide
  rcases hargOk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> simp at hl
    refine ⟨by simp [safeERC20ImplCallArgs, Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.evalRefArg, Expr.eval, Expr.evalFuel, Expr.orderFuel,
        Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hloc, safeERC20ArgFrame,
        LocalEnv.lookup?, Frame.lookup?, h0, h1, h2, h3, Runtime.derefMemoryValue, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl,
      by simp [InternalFunction.initialFrame?, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
        InternalFunction.returnDefaultBindings, BindingDecl.defaultBinding, hfp, hfr, safeERC20ImplParams, safeERC20PubParams, safeERC20ImplFrame,
        Ty.coerceValue?, Ty.defaultValue, h1eq, bind, Option.bind]⟩
  · rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;> simp at hl
    refine ⟨by simp [safeERC20ImplCallArgs, Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, Expr.evalRefArg, Expr.eval, Expr.evalFuel, Expr.orderFuel,
        Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hloc, safeERC20ArgFrame,
        LocalEnv.lookup?, Frame.lookup?, h0, h1, h2, h3, h4, Runtime.derefMemoryValue, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl,
      by simp [InternalFunction.initialFrame?, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
        InternalFunction.returnDefaultBindings, BindingDecl.defaultBinding, hfp, hfr, safeERC20ImplParams, safeERC20PubParams, safeERC20ImplFrame,
        Ty.coerceValue?, Ty.defaultValue, h1eq, bind, Option.bind]⟩

private theorem stmtEvalsA_valCleanup_pub {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 : Runtime} {k : SafeERC20Kind} {tok a0 : Nat} {argVs : List Nat}
    (hloc : rt0.locals = [safeERC20PubFrame k tok argVs]) (hargB : SafeERC20ArgBounds k a0 argVs) :
    StmtEvalsA ans table ctx rt0.pushScope (.assign (.var "value") (.castOp .uintCleanup 256 (.var "value"))) (.normal rt0.pushScope) := by
  cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact hargB.elim
  · exact stmtEvalsA_valCleanup_noop hargB.2.2
      (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame])
      (by simp [Runtime.assignLocal?, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, safeERC20PubFrame, Value.coerceLike?])
  · exact stmtEvalsA_valCleanup_noop hargB.2.2.2
      (by simp [Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, safeERC20PubFrame])
      (by simp [Runtime.assignLocal?, Runtime.pushScope, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, safeERC20PubFrame, Value.coerceLike?])

private theorem stmtEvalsA_safeERC20Pub_call_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rtH rtImplEnd : Runtime} {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat}
    {fnImpl retVar : String} {fi : InternalFunction} {okPost : Bool} {vals : List Value}
    (hlook : table.lookup? fnImpl = some fi) (hfr : fi.returns = [⟨"success", .bool, false⟩])
    (hrv1 : retVar ≠ "_sol_hoist_0")
    (hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3))
    (hdecls : StmtListEvalsA ans table ctx rtH.pushScope (safeERC20PubCallDecls k)
      (.normal { rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }))
    (hcallArgs : runAns ans (Expr.evalRefArgList ctx (({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)) (safeERC20ImplCallArgs k)) =
      .ok (vals, ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)))
    (hfiFrame : fi.initialFrame? vals = some (safeERC20ImplFrame k tok argVs 0))
    (himplOk : StmtEvalsA ans table { ctx with checked := true }
      { ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0) with locals := [safeERC20ImplFrame k tok argVs 0] }
      fi.body (.normal rtImplEnd))
    (hlocEnd : rtImplEnd.locals = [safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)]) :
    StmtEvalsA ans table ctx rtH (.block (safeERC20PubCallDecls k ++ [.varDecl .bool retVar none,
      .captureReturn [retVar] (.internalCall [retVar] fnImpl (safeERC20ImplCallArgs k)),
      .assign (.var "_sol_hoist_0") (.var retVar)]))
      (.normal { rtImplEnd with locals := [[("_sol_hoist_0", .word (if okPost then 1 else 0))], [], safeERC20PubFrame k tok argVs] }) := by
  set frameArg := safeERC20ArgFrame k tok argVs
  set rtCallPre := ({ rtH.pushScope with locals := frameArg :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)
  have hrvD : StmtEvalsA ans table ctx { rtH.pushScope with locals := frameArg :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] } (.varDecl .bool retVar none) (.normal rtCallPre) := by
    simpa [rtCallPre, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx { rtH.pushScope with locals := frameArg :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] } .bool retVar
  set rtAfterCall := { rtImplEnd with locals := ((retVar, .word (if okPost then 1 else 0)) :: frameArg) :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }
  have hcallOk : StmtEvalsA ans table ctx rtCallPre (.internalCall [retVar] fnImpl (safeERC20ImplCallArgs k)) (.normal rtAfterCall) := by
    refine stmtEvalsA_internalCall hcallArgs hlook hfiFrame himplOk (internalCallFinish_normal (cvs := [.word (if okPost then 1 else 0)]) ?_ ?_)
    · have h0 : wordEq 0 0 = true ∧ normWord 0 = 0 := ⟨by decide, normWord_of_lt (by decide)⟩
      have h1 : wordEq 1 1 = true ∧ normWord 1 = 1 := ⟨by decide, normWord_of_lt (by decide)⟩
      cases hok' : okPost <;> simp [hfr, hlocEnd, hok', collectReturnBindingsRef, collectReturnBindingsRef.collect,
        Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
        (safeERC20ImplFrame_props hargOk _).2.2.1, Ty.coerceValue?, h0.1, h0.2, h1.1, h1.2, solidcore_simps]
    · simp [internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
        Runtime.lookupLocal?, rtCallPre, Runtime.declareLocal, LocalEnv.declare, LocalEnv.lookup?, LocalEnv.assign?,
        Frame.lookup?, Frame.assign?, Value.coerceLike?, rtAfterCall, solidcore_simps]; rfl
  have hcap := stmtEvalsA_captureReturn_passthrough (names := [retVar]) hcallOk (fun _ _ h => by cases h)
  have hassH := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := rtAfterCall) (name := "_sol_hoist_0")
    (rt' := { rtImplEnd with locals := ((retVar, .word (if okPost then 1 else 0)) :: frameArg) :: [[("_sol_hoist_0", .word (if okPost then 1 else 0))], [], safeERC20PubFrame k tok argVs] })
    (by cases k <;> rcases argVs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [rtAfterCall, frameArg, safeERC20ArgFrame, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hrv1])
    (by cases k <;> rcases argVs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [rtAfterCall, frameArg, safeERC20ArgFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hrv1])
    (by cases k <;> rcases argVs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [rtAfterCall, frameArg, safeERC20ArgFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hrv1])
    (by simp [rtAfterCall, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (exprEvals_var_word (x := retVar) (w := if okPost then 1 else 0) (by simp [rtAfterCall, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]))
    (by cases k <;> rcases argVs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [rtAfterCall, frameArg, safeERC20ArgFrame, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.assign?, Frame.lookup?, Frame.assign?, hrv1, Value.coerceLike?])
  simpa [Result.mapRuntime, Runtime.popScope] using
    stmtEvalsA_block (stmtListEvalsA_append_normal hdecls (stmtListEvalsA_cons_normal hrvD
      (stmtListEvalsA_cons_normal hcap (stmtListEvalsA_cons_normal hassH (stmtListEvalsA_nil _ _ _ _)))))

private theorem stmtEvalsA_safeERC20Pub_rev_call {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 rtH rRev : Runtime} {k : SafeERC20Kind} {tok : Nat} {argVs : List Nat}
    {fnImpl retVar errName : String} {fi : InternalFunction} {vals : List Value} {raw : List Nat}
    (hlook : table.lookup? fnImpl = some fi)
    (hvalNoop : StmtEvalsA ans table ctx rt0.pushScope (.assign (.var "value") (.castOp .uintCleanup 256 (.var "value"))) (.normal rt0.pushScope))
    (hhD : StmtEvalsA ans table ctx rt0.pushScope.pushScope (.varDecl .bool "_sol_hoist_0" none) (.normal rtH))
    (hdecls : StmtListEvalsA ans table ctx rtH.pushScope (safeERC20PubCallDecls k)
      (.normal { rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }))
    (hcallArgs : runAns ans (Expr.evalRefArgList ctx (({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)) (safeERC20ImplCallArgs k)) =
      .ok (vals, ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)))
    (hfiFrame : fi.initialFrame? vals = some (safeERC20ImplFrame k tok argVs 0))
    (himplRev : StmtEvalsA ans table { ctx with checked := true }
      { ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0) with locals := [safeERC20ImplFrame k tok argVs 0] }
      fi.body (.reverted rRev (.raw raw))) :
    ∃ rRev', StmtEvalsA ans table ctx rt0 (safeERC20PubBody k fnImpl retVar errName) (.reverted rRev' (.raw raw)) := by
  set rtCallPre := ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)
  have hrvD : StmtEvalsA ans table ctx { rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] } (.varDecl .bool retVar none) (.normal rtCallPre) := by
    simpa [rtCallPre, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx _ .bool retVar
  have hcap := stmtEvalsA_captureReturn_passthrough (names := [retVar]) (stmtEvalsA_internalCall_revert (targets := [retVar]) hcallArgs hlook hfiFrame himplRev) (fun _ _ h => by cases h)
  have hiblk := stmtEvalsA_block (stmtListEvalsA_append_normal hdecls (stmtListEvalsA_cons_normal hrvD (stmtListEvalsA_cons_abrupt (ss := [.assign (.var "_sol_hoist_0") (.var retVar)]) hcap (fun _ h => by cases h))))
  have hmblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hhD (stmtListEvalsA_cons_abrupt (ss := [.ifElse (.unary .logicalNot (.var "_sol_hoist_0")) (.block [.revert errName [.var "token"]]) .skip]) hiblk (fun _ h => by cases h)))
  have hres := stmtEvalsA_block (stmtListEvalsA_skips_prefix (k := k) (stmtListEvalsA_cons_normal hvalNoop (stmtListEvalsA_cons_abrupt (ss := []) hmblk (fun _ h => by cases h))))
  exact ⟨_, by cases k <;> simpa [safeERC20PubBody, safeERC20PubCallDecls, safeERC20ImplCallArgs, Result.mapRuntime] using hres⟩

private theorem stmtEvalsA_safeERC20Pub_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt0 : Runtime} {k : SafeERC20Kind} {tok a0 : Nat} {argVs : List Nat} {fnImpl retVar errName : String} {fi : InternalFunction}
    (hm : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none) (ht160 : tok < 2 ^ 160) (ha0160 : a0 < 2 ^ 160)
    (hDecl : ∃ decl, ctx.errorDecl? errName = some decl ∧ decl.fields = [.address]) (hlook : table.lookup? fnImpl = some fi)
    (hfp : fi.params = safeERC20ImplParams k) (hfr : fi.returns = [⟨"success", .bool, false⟩]) (hfb : fi.body = safeERC20ImplBody k)
    (hrv : retVar ≠ "_sol_hoist_0" ∧ retVar ≠ "_ic_arg_0" ∧ retVar ≠ "_ic_arg_1" ∧ retVar ≠ "_ic_arg_2" ∧ retVar ≠ "_ic_arg_3" ∧ retVar ≠ "_ic_arg_4")
    (hRet256 : (ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))).returnData.data.toList.length < 2 ^ 256)
    (hCode256 : ((adoptWorld (ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))).postWorld ctx rt0.state).envAccountCode ctx tok).length < 2 ^ 256)
    (hloc : rt0.locals = [safeERC20PubFrame k tok argVs]) (hargB : SafeERC20ArgBounds k a0 argVs) :
    let resp : CallResponse := ans (scCallQuery ctx rt0 .call (normWord tok) (safeERC20Calldata k argVs))
    let st' := { adoptWorld resp.postWorld ctx rt0.state with externalInteractions := (adoptWorld resp.postWorld ctx rt0.state).externalInteractions ++
      [.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none)] }
    let okPost := safeERC20PostOk k a0 resp.returnData.data.toList ((adoptWorld resp.postWorld ctx rt0.state).envAccountCode ctx tok).length
    if !resp.success then ∃ rRev, StmtEvalsA ans table ctx rt0 (safeERC20PubBody k fnImpl retVar errName) (.reverted rRev (.raw (byteArrayToBytes resp.returnData)))
    else if okPost then ∃ rtEnd, StmtEvalsA ans table ctx rt0 (safeERC20PubBody k fnImpl retVar errName) (.normal rtEnd) ∧ rtEnd.state = st'
    else ∃ rRev, StmtEvalsA ans table ctx rt0 (safeERC20PubBody k fnImpl retVar errName) (.reverted rRev (.custom errName [.word tok])) := by
  intro resp st' okPost
  have hargOk : (k = .transfer ∧ argVs.length = 2) ∨ (k = .transferFrom ∧ argVs.length = 3) := by
    cases k <;> rcases argVs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [SafeERC20ArgBounds] at hargB ⊢
  have hvalNoop := stmtEvalsA_valCleanup_pub (ans := ans) (table := table) (ctx := ctx) hloc hargB
  set rtH := rt0.pushScope.pushScope.declareLocal "_sol_hoist_0" (.word 0)
  have hhD : StmtEvalsA ans table ctx rt0.pushScope.pushScope (.varDecl .bool "_sol_hoist_0" none) (.normal rtH) := by
    simpa [rtH, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt0.pushScope.pushScope .bool "_sol_hoist_0"
  have hdecls := eval_pubCallDecls (ans := ans) (table := table) (ctx := ctx) (rt := rtH.pushScope) (k := k) (tok := tok) (argVs := argVs)
    (by simp [rtH, Runtime.declareLocal, Runtime.pushScope, hloc, LocalEnv.declare])
    (by cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> first | exact hargB.elim | exact hargB.2)
  set rtCallPre := ({ rtH.pushScope with locals := safeERC20ArgFrame k tok argVs :: [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs] }).declareLocal retVar (.word 0)
  obtain ⟨hcallArgs, hfiFrame⟩ := eval_pubCallArgs_frame (ans := ans) (ctx := ctx) (rtCallPre := rtCallPre) (k := k) (tok := tok) (argVs := argVs) (retVar := retVar) (fi := fi)
    (tailLocs := [[("_sol_hoist_0", .word 0)], [], safeERC20PubFrame k tok argVs]) hfp hfr hrv.2 hargOk (by simp [rtCallPre, Runtime.declareLocal, LocalEnv.declare])
  have himpl' := stmtEvalsA_safeERC20Impl (ans := ans) (table := table) (ctx := { ctx with checked := true })
    (rt0 := { rtCallPre with locals := [safeERC20ImplFrame k tok argVs 0] }) (k := k) (tok := tok) (a0 := a0) (argVs := argVs) hm hns ht160 ha0160 hRet256 hCode256 rfl hargB
  rw [← hfb] at himpl'; change (if !resp.success then ∃ rRev, StmtEvalsA ans table { ctx with checked := true } { rtCallPre with locals := [safeERC20ImplFrame k tok argVs 0] } fi.body (.reverted rRev (.raw (byteArrayToBytes resp.returnData))) else ∃ rtEnd, StmtEvalsA ans table { ctx with checked := true } { rtCallPre with locals := [safeERC20ImplFrame k tok argVs 0] } fi.body (.normal rtEnd) ∧ rtEnd.state = st' ∧ rtEnd.locals = [safeERC20ImplFrame k tok argVs (if okPost then 1 else 0)]) at himpl'
  cases hs : resp.success with
  | false =>
      simp only [hs, Bool.not_false, ↓reduceIte] at himpl' ⊢; obtain ⟨rRev, himplRev⟩ := himpl'
      exact stmtEvalsA_safeERC20Pub_rev_call hlook hvalNoop hhD hdecls hcallArgs hfiFrame himplRev
  | true =>
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himpl' ⊢; obtain ⟨rtImplEnd, himplOk, hstEnd, hlocEnd⟩ := himpl'
      have hiblk := stmtEvalsA_safeERC20Pub_call_ok hlook hfr hrv.1 hargOk hdecls hcallArgs hfiFrame himplOk hlocEnd
      set rtHoist := { rtImplEnd with locals := [[("_sol_hoist_0", .word (if okPost then 1 else 0))], [], safeERC20PubFrame k tok argVs] }
      have hpost := stmtEvalsA_safeERC20Pub_post (ans := ans) (table := table) (ctx := ctx) (rt := rtHoist) (k := k) (tok := tok) (argVs := argVs) (errName := errName) (okPost := okPost) hDecl rfl hargOk
      cases hok : okPost with
      | true =>
          simp only [hok, ↓reduceIte] at hpost ⊢
          have hmblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hhD (stmtListEvalsA_cons_normal hiblk (stmtListEvalsA_cons_normal hpost (stmtListEvalsA_nil _ _ _ _))))
          have hres := stmtEvalsA_block (stmtListEvalsA_skips_prefix (k := k) (stmtListEvalsA_cons_normal hvalNoop (stmtListEvalsA_cons_normal hmblk (stmtListEvalsA_nil _ _ _ _)))); exact ⟨rtHoist.popScope.popScope, by cases k <;> simpa [safeERC20PubBody, safeERC20PubCallDecls, safeERC20ImplCallArgs, Result.mapRuntime] using hres, by simp [Runtime.popScope, rtHoist, hstEnd]⟩
      | false =>
          simp only [hok, Bool.false_eq_true, ↓reduceIte] at hpost ⊢; obtain ⟨rRev, hpostRev⟩ := hpost
          have hmblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hhD (stmtListEvalsA_cons_normal hiblk (stmtListEvalsA_cons_abrupt (ss := []) hpostRev (fun _ h => by cases h))))
          have hres := stmtEvalsA_block (stmtListEvalsA_skips_prefix (k := k) (stmtListEvalsA_cons_normal hvalNoop (stmtListEvalsA_cons_abrupt (ss := []) hmblk (fun _ h => by cases h)))); exact ⟨_, by cases k <;> simpa [safeERC20PubBody, safeERC20PubCallDecls, safeERC20ImplCallArgs, Result.mapRuntime] using hres⟩

/-! ## Top-level Rule E3c soundness theorem (`stmtOKA_safeERC20`) -/

/-- Computable check that a SolidCore call argument evaluates to a plain `.word` (not a storage/memory ref). -/
def isPlainWordArg (S : DScope) : CExpr → Bool
  | .var x => S.locals.any (fun l => l.c == x && !l.fb32) || S.envs.any (fun p => p.1 == x)
  | .word _ | .castOp _ _ _ | .binary _ _ _ | .unary _ _ | .ternary _ _ _ => true
  | _ => false

private theorem evalRefArg_of_plainWord {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {e : CExpr} {w : Nat} (hS : SRel X S d0 d rt) (hp : isPlainWordArg S e = true)
    (he : ExprEvals X.ctx rt e (.word w) rt) :
    Expr.evalRefArg X.ctx rt e = pure (.word w, rt) := by
  cases e with
  | var x =>
      simp only [isPlainWordArg, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
      have hlk : ∃ w', rt.lookupLocal? x = some (.word w') := by
        rcases hp with ⟨l, hl, rfl, hfb⟩ | ⟨p, hp', rfl⟩
        · have hloc := hS.locals l hl; simp [LocalLink.val, hfb] at hloc; exact ⟨_, hloc.1⟩
        · exact ⟨_, hS.envs p hp'⟩
      obtain ⟨w', hlk⟩ := hlk
      have hw : w' = w := by
        have h1 := (exprEvals_var_word (ctx := X.ctx) hlk).eval
        have h2 := he.eval; rw [h1] at h2; cases h2; rfl
      subst hw; exact evalRefArg_word hlk
  | word _ | castOp _ _ _ | binary _ _ _ | unary _ _ | ternary _ _ _ =>
      exact he.eval
  | _ => simp [isPlainWordArg] at hp

private theorem evalRefArgListFuel_plainWords {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime} :
    ∀ {es : List CExpr} {ws : List Nat} (f : Nat), es.length < f →
      (∀ p ∈ es.zip ws, isPlainWordArg S p.1 = true ∧ ExprEvals X.ctx rt p.1 (.word p.2) rt) →
      es.length = ws.length → SRel X S d0 d rt →
      Expr.evalRefArgListFuel f X.ctx rt es = pure (ws.map Value.word, rt)
  | [], [], _ + 1, _, _, _, _ => by simp [Expr.evalRefArgListFuel]
  | e :: es, w :: ws, f + 1, hf, hall, hlen, hS => by
      have hhd := hall (e, w) (by simp)
      have htl := evalRefArgListFuel_plainWords (es := es) (ws := ws) f (by simp at hf; omega)
        (fun p hp => hall p (by simp [hp])) (by simp at hlen; exact hlen) hS
      rw [Expr.evalRefArgListFuel, evalRefArg_of_plainWord hS hhd.1 hhd.2]
      simp [htl, solidcore_simps]
  | [], _ :: _, _, _, _, hlen, _ | _ :: _, [], _, _, _, hlen, _ => by simp at hlen

private theorem evalRefArgList_plainWords {ans : Answerer} {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {es : List CExpr} {ws : List Nat}
    (hall : ∀ p ∈ es.zip ws, isPlainWordArg S p.1 = true ∧ ExprEvals X.ctx rt p.1 (.word p.2) rt)
    (hlen : es.length = ws.length) (hS : SRel X S d0 d rt) :
    runAns ans (Expr.evalRefArgList X.ctx rt es) = .ok (ws.map Value.word, rt) := by
  rw [Expr.evalRefArgList, evalRefArgListFuel_plainWords _ (length_lt_listEvalFuel _) hall hlen hS]; rfl

private theorem postSafeERC20_sRelE {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d d' : DenoteState} {rt rtEnd : Runtime} {n : SafeERC20Names} {resp : CallResponse}
    {ext : List ExternalInteraction}
    (hR : SRelE X A gas cap S d0 d rt) (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false)
    (hsa : S.smallArr = []) (hFreshM : ∀ m ∈ S.mnames, m ∉ n.writtenVars)
    (hBind : ∀ x, x ∉ n.writtenVars → lookupValue d'.bindings x = lookupValue d.bindings x)
    (hwr : WorldRel X.ctx.self d'.world resp.postWorld)
    (hEnv : EnvFixed d0 d') (hEv : d'.world.events = d.world.events) (hErr : d'.errors = d.errors)
    (hAdv : d'.byteCallAdversary = d.byteCallAdversary) (hGas : d'.byteCallGas = d.byteCallGas)
    (hCoh : Compiler.CompilationModel.PhysicalMemory.Coherent d'.world)
    (hMem64 : d'.world.memory 64 = d.world.memory 64)
    (hSt : rtEnd.state = { adoptWorld resp.postWorld X.ctx rt.state with externalInteractions := ext }) (hLoc : rtEnd.locals = rt.locals) :
    SRelE X A gas cap S d0 d' rtEnd := by
  have hS := hR.srel
  have hBm : ∀ m ∈ S.mnames, lookupValue d'.bindings m = lookupValue d.bindings m :=
    fun m hm => hBind m (hFreshM m hm)
  have hBc : ∀ c ∈ S.cnames, rtEnd.lookupLocal? c = rt.lookupLocal? c :=
    fun c _ => by simp [Runtime.lookupLocal?, hLoc]
  have hSA : StorageAgrees d'.world rtEnd.state := fun s hs => by
    simpa [State.loadSlot, hSt] using storageAgrees_adoptWorld (cs := rt.state) hwr s hs
  have hbase : SRel X S d0 d' rtEnd := by
    refine ⟨hSA, ?_, ?_, ?_, ?_, hEnv, hS.ctxEnv, hErr.trans hS.errors,
      by rw [hLoc]; exact hS.frames, ?_, ?_, by simpa [hSt, adoptWorld] using hS.imm,
      hS.logs.congr hEv (by simp [hSt, adoptWorld]), (fun _ h => by simp [hfmpNone] at h),
      (fun h => by rw [hcb] at h; cases h), (fun _ h => by simp [hsa] at h)⟩
    · intro l hl; rw [hBm l.m (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨l, hl, rfl⟩)),
        hBc l.c (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨l, hl, rfl⟩))]
      exact hS.locals l hl
    · intro pt hpt; cases pt with | mk c sl lo src =>
      have hsp : (PtrLink.mk c sl lo src).slotAt d' = (PtrLink.mk c sl lo src).slotAt d := by
        cases src with | none => rfl | some m =>
          simp [PtrLink.slotAt, hBm m (by simp only [DScope.mnames, List.mem_append, List.mem_filterMap]; exact Or.inr ⟨⟨c, sl, lo, some m⟩, hpt, rfl⟩)]
      rw [hBc c (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, hpt, rfl⟩)), hsp]
      exact hS.ptrs _ hpt
    · intro cn hcn; rw [hBm cn.1 (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨cn, hcn, rfl⟩))]; exact hS.consts cn hcn
    · intro e he; rw [hBc e.1 (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inr (Or.inl ⟨e, he, rfl⟩))]; exact hS.envs e he
    · intro c hc; rw [hBc c (by simp only [DScope.cnames, List.mem_append]; exact Or.inr (Or.inr (Or.inl hc)))]; exact hS.refs c hc
    · intro x hx; rw [hBc x.1 (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))]; exact hS.fb x hx
  exact ⟨hbase, by rw [hSt]; exact storageMapWF_adoptWorld resp.postWorld X.ctx rt.state, by simpa [hSt, snapshotWorld, adoptWorld] using hwr,
    fun h => by simp [hSt, adoptWorld] at h, hAdv.trans hR.adv, hGas.trans hR.gasEq, hCoh, by rw [hMem64]; exact hR.fmp⟩

private theorem isSafeERC20Pair_unpack {table : FunctionTable} {k : SafeERC20Kind} {fnPub fnImpl retVar errName : String}
    (hPair : isSafeERC20Pair table k fnPub fnImpl retVar errName = true) :
    ∃ fp fi, table.lookup? fnPub = some fp ∧ table.lookup? fnImpl = some fi ∧
      fp.params = safeERC20PubParams k ∧ fp.returns = [] ∧ fp.body = safeERC20PubBody k fnImpl retVar errName ∧
      fi.params = safeERC20ImplParams k ∧ fi.returns = [⟨"success", .bool, false⟩] ∧ fi.body = safeERC20ImplBody k ∧
      (retVar ≠ "_sol_hoist_0" ∧ retVar ≠ "_ic_arg_0" ∧ retVar ≠ "_ic_arg_1" ∧
       retVar ≠ "_ic_arg_2" ∧ retVar ≠ "_ic_arg_3" ∧ retVar ≠ "_ic_arg_4") := by
  unfold isSafeERC20Pair at hPair
  cases h1 : table.find? (·.name == fnPub) with
  | none => simp [h1] at hPair
  | some fp =>
    cases h2 : table.find? (·.name == fnImpl) with
    | none => simp [h1, h2] at hPair
    | some fi =>
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hPair
      rcases hPair with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1l, h1a⟩, h1r⟩, h1b⟩, h2l⟩, h2a⟩, h2rl⟩, h2ra⟩, h2b⟩, r1⟩, _⟩, _⟩, _⟩, _⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩
      exact ⟨fp, fi, h1, h2, list_bindingDeclEqB_eq (by simp [h1l, h1a]), h1r, isSafeERC20PubBody_eq h1b,
        list_bindingDeclEqB_eq (by simp [h2l, h2a]), list_bindingDeclEqB_eq (by simp [h2rl, h2ra]),
        isSafeERC20ImplBody_eq h2b, ⟨r1, r6, r7, r8, r9, r10⟩⟩

private theorem envAccountCode_adoptWorld_len (ow : OpenWorld) (ctx : Context) (st : State) (a : Nat) :
    ((adoptWorld ow ctx st).envAccountCode ctx a).length =
      (((ow.accounts.get? (wordToAddress a)).getD default).codeBytes.data.toList).length := by
  simp only [State.envAccountCode, State.envAccount?, adoptWorld, Option.bind_some]
  cases ow.accounts.get? (wordToAddress a) <;> simp [byteArrayToBytes_eq] <;> rfl

/-- Environment side-conditions for Rule E3c (`SafeERC20.safeTransfer` / `safeTransferFrom`). -/
structure SafeERC20Env (ctx : Context) (ans : Answerer) : Prop where
  memLim : ctx.memoryAllocationLimit? = none
  ret256 : ∀ ow cr, (ans (.external ow (.call cr))).returnData.data.toList.length < 2 ^ 256
  code256 : ∀ (ow : OpenWorld) (a : Nat),
    (((ow.accounts.get? (wordToAddress a)).getD default).codeBytes.data.toList).length < 2 ^ 256

/-- Extract `(fnImpl, retVar, errName)` from a `safeERC20PubBody` statement (used by `GenFnE`). -/
def extractSafeERC20Pub? : CStmt → Option (SafeERC20Kind × String × String × String)
  | .block [.skip, .skip, .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")),
      .block [.varDecl .bool "_sol_hoist_0" none,
        .block [.varDecl .address "_ic_arg_0" _, .varDecl .address "_ic_arg_1" _,
          .varDecl .uint256 "_ic_arg_2" _, .varDecl .bool "_ic_arg_3" _,
          .varDecl .bool retVar none,
          .captureReturn [_] (.internalCall [_] fnImpl _),
          .assign (.var "_sol_hoist_0") _],
        .ifElse _ (.block [.revert errName _]) .skip]] => some (.transfer, fnImpl, retVar, errName)
  | .block [.skip, .skip, .skip, .assign (.var "value") (.castOp .uintCleanup 256 (.var "value")),
      .block [.varDecl .bool "_sol_hoist_0" none,
        .block [.varDecl .address "_ic_arg_0" _, .varDecl .address "_ic_arg_1" _,
          .varDecl .address "_ic_arg_2" _, .varDecl .uint256 "_ic_arg_3" _,
          .varDecl .bool "_ic_arg_4" _, .varDecl .bool retVar none,
          .captureReturn [_] (.internalCall [_] fnImpl _),
          .assign (.var "_sol_hoist_0") _],
        .ifElse _ (.block [.revert errName _]) .skip]] => some (.transferFrom, fnImpl, retVar, errName)
  | _ => none

private def matchSafeERC20Prefix? : List MStmt → Option (String × String × String × String × Nat × MExpr × List MStmt)
  | .letVar tVar (.bitAnd tE (.literal m1)) ::
    .letVar sucVar (.literal 0) ::
    .letVar selVar (.literal selV) ::
    .letVar fmpVar (.mload (.literal 64)) :: rest =>
      if m1 == 2 ^ 160 - 1 then some (tVar, sucVar, selVar, fmpVar, selV, tE, rest) else none
  | _ => none

private theorem matchSafeERC20Prefix?_eq {ms rest : List MStmt} {tVar sucVar selVar fmpVar : String}
    {selV : Nat} {tE : MExpr}
    (h : matchSafeERC20Prefix? ms = some (tVar, sucVar, selVar, fmpVar, selV, tE, rest)) :
    ms = [ .letVar tVar (.bitAnd tE (.literal (2 ^ 160 - 1))),
           .letVar sucVar (.literal 0),
           .letVar selVar (.literal selV),
           .letVar fmpVar (.mload (.literal 64)) ] ++ rest := by
  unfold matchSafeERC20Prefix? at h; split at h
  · split at h
    · rename_i hm; simp only [beq_iff_eq] at hm; cases h; subst hm; rfl
    · cases h
  · cases h

private def matchSafeERC20Stores? (selVar : String) (selV : Nat) :
    List MStmt → Option (SafeERC20Kind × List MExpr × List MStmt)
  | .mstore (.literal 0) (.localVar selVar1) ::
    .mstore (.literal 4) (.bitAnd fE (.shr (.literal 96) (.bitNot (.literal 0)))) ::
    .mstore (.literal 36) (.bitAnd dE (.shr (.literal 96) (.bitNot (.literal 0)))) ::
    .mstore (.literal 68) vE :: rest =>
      if selVar1 == selVar && selV == SafeERC20Kind.transferFrom.sel * 2 ^ 224 then
        some (.transferFrom, [fE, dE, vE], rest)
      else none
  | .mstore (.literal 0) (.localVar selVar1) ::
    .mstore (.literal 4) (.bitAnd dE (.shr (.literal 96) (.bitNot (.literal 0)))) ::
    .mstore (.literal 36) vE :: rest =>
      if selVar1 == selVar && selV == SafeERC20Kind.transfer.sel * 2 ^ 224 then
        some (.transfer, [dE, vE], rest)
      else none
  | _ => none

private def safeERC20StoreMStmts (k : SafeERC20Kind) (selVar : String) (argEs : List MExpr) : List MStmt :=
  match k, argEs with
  | .transfer, [dE, vE] =>
      [ .mstore (.literal 0) (.localVar selVar),
        .mstore (.literal 4) (.bitAnd dE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 36) vE ]
  | .transferFrom, [fE, dE, vE] =>
      [ .mstore (.literal 0) (.localVar selVar),
        .mstore (.literal 4) (.bitAnd fE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 36) (.bitAnd dE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 68) vE ]
  | _, _ => []

private theorem matchSafeERC20Stores?_eq {selVar : String} {selV : Nat} {ms rest : List MStmt}
    {k : SafeERC20Kind} {argEs : List MExpr}
    (h : matchSafeERC20Stores? selVar selV ms = some (k, argEs, rest)) :
    selV = k.sel * 2 ^ 224 ∧ ms = safeERC20StoreMStmts k selVar argEs ++ rest := by
  unfold matchSafeERC20Stores? at h; split at h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases h; rcases hc with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases h; rcases hc with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

private theorem execStmt_ecm_yulCall_congr (oracle : DenoteOracle) (fields : List Field) (d : DenoteState)
    {mCall : Compiler.ECM.ExternalCallModule} {rCall : String} {args : List MExpr}
    (hBT : mCall.byteTransport = some (.yulMemoryCall false rCall))
    (hEq : (mCall == Compiler.ECM.YulMemoryCall.module false rCall) = true) :
    execStmt oracle fields d (.ecm mCall args) =
    execStmt oracle fields d (.ecm (Compiler.ECM.YulMemoryCall.module false rCall) args) := by
  have hRefl : (Compiler.ECM.YulMemoryCall.module false rCall ==
      Compiler.ECM.YulMemoryCall.module false rCall) = true := by
    simp [Compiler.ECM.YulMemoryCall.module, BEq.beq, List.beq]
    exact ⟨by show (Compiler.ECM.ByteTransport.yulMemoryCall false rCall ==
      Compiler.ECM.ByteTransport.yulMemoryCall false rCall) = true; simp [BEq.beq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold execStmt
  rw [hBT]; change (match executeByteYulMemoryCall oracle fields d mCall false rCall args with | .ok (o, _) => o | .error _ => .revert) =
    (match executeByteYulMemoryCall oracle fields d (Compiler.ECM.YulMemoryCall.module false rCall) false rCall args with | .ok (o, _) => o | .error _ => .revert)
  simp only [executeByteYulMemoryCall, hEq, hRefl, ↓reduceIte]

private theorem execStmt_ecm_extCode_congr (oracle : DenoteOracle) (fields : List Field) (d : DenoteState)
    {mCode : Compiler.ECM.ExternalCallModule} {rCode : String} {args : List MExpr}
    (hBT : mCode.byteTransport = some (.extCodeSize rCode))
    (hEq : (mCode == Compiler.ECM.SolidityExtCodeSize.module rCode) = true) :
    execStmt oracle fields d (.ecm mCode args) =
    execStmt oracle fields d (.ecm (Compiler.ECM.SolidityExtCodeSize.module rCode) args) := by
  have hRefl : (Compiler.ECM.SolidityExtCodeSize.module rCode ==
      Compiler.ECM.SolidityExtCodeSize.module rCode) = true := by
    simp [Compiler.ECM.SolidityExtCodeSize.module, BEq.beq, List.beq]
    exact ⟨by show (Compiler.ECM.ByteTransport.extCodeSize rCode ==
      Compiler.ECM.ByteTransport.extCodeSize rCode) = true; simp [BEq.beq],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold execStmt
  rw [hBT]; change (match executeByteExtCodeSize oracle fields d mCode rCode args with | .ok o => o | .error _ => .revert) =
    (match executeByteExtCodeSize oracle fields d (Compiler.ECM.SolidityExtCodeSize.module rCode) rCode args with | .ok o => o | .error _ => .revert)
  simp only [executeByteExtCodeSize, hEq, hRefl, ↓reduceIte]

private def matchSafeERC20Call? (k : SafeERC20Kind) (tVar sucVar : String) :
    List MStmt → Option (String × String × List MStmt)
  | .ecm mCall [.localVar tVar1, .literal 0, .literal inSz, .literal 0, .literal 32] ::
    .assignVar sucVar1 (.bitAnd (.localVar rCall) (.literal 1)) ::
    .ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar sucVar2) (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
      [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar sucVar3)) (.literal 1)) (.literal 0))) [.revertReturndata] [],
        .ecm mCode [.localVar tVar2],
        .assignVar sucVar4 (.bitAnd (.localVar sucVar5) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar rCode) (.literal 0)))) ] [] ::
    rest =>
      if inSz == k.inSize && tVar1 == tVar && tVar2 == tVar &&
          sucVar1 == sucVar && sucVar2 == sucVar && sucVar3 == sucVar &&
          sucVar4 == sucVar && sucVar5 == sucVar &&
          mCall.byteTransport == some (.yulMemoryCall false rCall) &&
          mCall == Compiler.ECM.YulMemoryCall.module false rCall &&
          mCode.byteTransport == some (.extCodeSize rCode) &&
          mCode == Compiler.ECM.SolidityExtCodeSize.module rCode then
        some (rCall, rCode, rest)
      else none
  | _ => none

private theorem matchSafeERC20Call?_exec {k : SafeERC20Kind} {tVar sucVar rCall rCode : String}
    {ms rest : List MStmt} (h : matchSafeERC20Call? k tVar sucVar ms = some (rCall, rCode, rest)) :
    ∀ oracle fields d, execStmtList oracle fields d ms = execStmtList oracle fields d
      ([ .ecm (Compiler.ECM.YulMemoryCall.module false rCall) [.localVar tVar, .literal 0, .literal k.inSize, .literal 0, .literal 32],
         .assignVar sucVar (.bitAnd (.localVar rCall) (.literal 1)),
         .ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar sucVar) (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
           [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar sucVar)) (.literal 1)) (.literal 0))) [.revertReturndata] [],
             .ecm (Compiler.ECM.SolidityExtCodeSize.module rCode) [.localVar tVar],
             .assignVar sucVar (.bitAnd (.localVar sucVar) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar rCode) (.literal 0)))) ] [] ] ++ rest) := by
  unfold matchSafeERC20Call? at h; split at h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases h
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hbt1⟩, heq1⟩, hbt2⟩, heq2⟩
      intro oracle fields d
      simp only [List.cons_append, List.nil_append, execStmtList_cons]
      rw [execStmt_ecm_yulCall_congr oracle fields d hbt1 heq1]
      cases execStmt oracle fields d (.ecm (Compiler.ECM.YulMemoryCall.module false rCall) _) <;> try rfl
      rename_i d1; dsimp only
      cases execStmt oracle fields d1 (.assignVar _ _) <;> try rfl
      rename_i d2; dsimp only; simp only [execStmt]
      cases evalExpr oracle fields d2 _ with
      | none => rfl
      | some cv =>
          by_cases hcv : (cv != 0) = true <;> simp only [hcv, ↓reduceIte]
          · simp only [execStmtList_cons]
            cases execStmt oracle fields d2 (.ite _ [.revertReturndata] []) <;> try rfl
            rename_i d3; dsimp only; rw [execStmt_ecm_extCode_congr oracle fields d3 hbt2 heq2]
          · rfl
    · cases h
  · cases h

private def matchSafeERC20Tail? (k : SafeERC20Kind) (tVar sucVar fmpVar : String) :
    List MStmt → Option (String × String × String)
  | [ .mstore (.literal 64) (.localVar fmpVar1),
      .letVar tmpNot (.logicalNot (.localVar sucVar6)),
      .ite (.localVar tmpNot1)
        [ .letVar tmpAddr (.bitAnd (.bitAnd (.localVar tVar3) (.literal m2)) (.literal m3)),
          .requireError (.literal 0) errName [.localVar tmpAddr1] ] [] ] =>
      if k = .transfer then
        if fmpVar1 == fmpVar && sucVar6 == sucVar && tmpNot1 == tmpNot &&
            tVar3 == tVar && m2 == 2 ^ 160 - 1 && m3 == 2 ^ 160 - 1 && tmpAddr1 == tmpAddr then
          some (tmpNot, tmpAddr, errName)
        else none
      else none
  | [ .mstore (.literal 64) (.localVar fmpVar1),
      .mstore (.literal 96) (.literal 0),
      .letVar tmpNot (.logicalNot (.localVar sucVar6)),
      .ite (.localVar tmpNot1)
        [ .letVar tmpAddr (.bitAnd (.bitAnd (.localVar tVar3) (.literal m2)) (.literal m3)),
          .requireError (.literal 0) errName [.localVar tmpAddr1] ] [] ] =>
      if k = .transferFrom then
        if fmpVar1 == fmpVar && sucVar6 == sucVar && tmpNot1 == tmpNot &&
            tVar3 == tVar && m2 == 2 ^ 160 - 1 && m3 == 2 ^ 160 - 1 && tmpAddr1 == tmpAddr then
          some (tmpNot, tmpAddr, errName)
        else none
      else none
  | _ => none

private theorem matchSafeERC20Tail?_eq {k : SafeERC20Kind} {tVar sucVar fmpVar tmpNot tmpAddr errName : String}
    {ms : List MStmt} (h : matchSafeERC20Tail? k tVar sucVar fmpVar ms = some (tmpNot, tmpAddr, errName)) :
    ms = safeERC20PostCleanMStmts k { tVar, sucVar, selVar := "", fmpVar, rCall := "", rCode := "", tmpNot, tmpAddr, errName } ++
      [ .letVar tmpNot (.logicalNot (.localVar sucVar)),
        .ite (.localVar tmpNot)
          [ .letVar tmpAddr (.bitAnd (.bitAnd (.localVar tVar) (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))),
            .requireError (.literal 0) errName [.localVar tmpAddr] ] [] ] := by
  unfold matchSafeERC20Tail? at h; split at h
  · split at h; swap; cases h
    rename_i hk; subst hk; split at h; swap; cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases h
    rcases hc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · split at h; swap; cases h
    rename_i hk; subst hk; split at h; swap; cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases h
    rcases hc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · cases h

/-- Match a model statement list against `safeERC20MStmts`, extracting `(k, n, tE, argEs)`. -/
def matchSafeERC20MStmts? (ms : List MStmt) :
    Option (SafeERC20Kind × SafeERC20Names × MExpr × List MExpr) := do
  let (tVar, sucVar, selVar, fmpVar, selV, tE, rest1) ← matchSafeERC20Prefix? ms
  let (k, argEs, rest2) ← matchSafeERC20Stores? selVar selV rest1
  let (rCall, rCode, rest3) ← matchSafeERC20Call? k tVar sucVar rest2
  let (tmpNot, tmpAddr, errName) ← matchSafeERC20Tail? k tVar sucVar fmpVar rest3
  some (k, { tVar, sucVar, selVar, fmpVar, rCall, rCode, tmpNot, tmpAddr, errName }, tE, argEs)

theorem matchSafeERC20MStmts?_exec {ms : List MStmt} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tE : MExpr} {argEs : List MExpr}
    (h : matchSafeERC20MStmts? ms = some (k, n, tE, argEs)) :
    ∀ oracle fields d, execStmtList oracle fields d ms =
      execStmtList oracle fields d (safeERC20MStmts k n tE argEs) := by
  unfold matchSafeERC20MStmts? at h
  cases h1 : matchSafeERC20Prefix? ms with
  | none => simp [h1, bind, Option.bind] at h
  | some p1 =>
    rcases p1 with ⟨tVar, sucVar, selVar, fmpVar, selV, tE', rest1⟩; simp only [h1, bind, Option.bind] at h
    cases h2 : matchSafeERC20Stores? selVar selV rest1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨k', argEs', rest2⟩; simp only [h2] at h
      cases h3 : matchSafeERC20Call? k' tVar sucVar rest2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨rCall, rCode, rest3⟩; simp only [h3] at h
        cases h4 : matchSafeERC20Tail? k' tVar sucVar fmpVar rest3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨tmpNot, tmpAddr, errName⟩
          simp only [h4, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
          have e1 := matchSafeERC20Prefix?_eq h1; obtain ⟨hsel, e2⟩ := matchSafeERC20Stores?_eq h2
          have e3 := matchSafeERC20Call?_exec h3; have e4 := matchSafeERC20Tail?_eq h4
          intro oracle fields d
          set setup : List MStmt :=
            [ .letVar tVar (.bitAnd tE' (.literal (2 ^ 160 - 1))), .letVar sucVar (.literal 0),
              .letVar selVar (.literal selV), .letVar fmpVar (.mload (.literal 64)) ] ++ safeERC20StoreMStmts k' selVar argEs'
          have hSetup : setup = safeERC20SetupMStmts k' { tVar, sucVar, selVar, fmpVar, rCall, rCode, tmpNot, tmpAddr, errName } tE' argEs' := by
            subst hsel; cases k' <;> rcases argEs' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> rfl
          have hFull : safeERC20MStmts k' { tVar, sucVar, selVar, fmpVar, rCall, rCode, tmpNot, tmpAddr, errName } tE' argEs' =
              setup ++ ([ .ecm (Compiler.ECM.YulMemoryCall.module false rCall) [.localVar tVar, .literal 0, .literal k'.inSize, .literal 0, .literal 32],
                .assignVar sucVar (.bitAnd (.localVar rCall) (.literal 1)),
                .ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar sucVar) (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
                  [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar sucVar)) (.literal 1)) (.literal 0))) [.revertReturndata] [],
                    .ecm (Compiler.ECM.SolidityExtCodeSize.module rCode) [.localVar tVar],
                    .assignVar sucVar (.bitAnd (.localVar sucVar) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar rCode) (.literal 0)))) ] [] ] ++ rest3) := by
            rw [hSetup, e4]; cases k' <;> simp [safeERC20MStmts, safeERC20PostCleanMStmts]
          have hLhs : ms = setup ++ rest2 := by rw [e1, e2, ← List.append_assoc]
          rw [hLhs, hFull, execStmtList_append (v1 := setup), execStmtList_append (v1 := setup)]
          cases execStmtList oracle fields d setup <;> try rfl
          rename_i d2; exact e3 oracle fields d2

private theorem eval_safeERC20_args {X : DCtx} {S : DScope} {ans : Answerer} {d0 d : DenoteState} {rt : Runtime}
    {k : SafeERC20Kind} {n : SafeERC20Names} {tC : CExpr} {argMs : List MExpr} {argCs : List CExpr} {tok : Nat}
    (hR : SRel X S d0 d rt) (htokC : ExprEvals X.ctx rt tC (.word tok) rt)
    (hSimp : argMs.all (isSimpleArgMExpr n.writtenVars) = true)
    (hPlain : (tC :: argCs).all (isPlainWordArg S) = true)
    (hArgs : match k, argMs, argCs with
      | .transfer, [dM, vM], [dC, vC] => ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
      | .transferFrom, [fM, dM, vM], [fC, dC, vC] =>
          ExprOK X S [] fM fC 160 true ∧ ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
      | _, _, _ => False) :
    ∃ argVs a0, SafeERC20ArgsOK X d k n argMs argVs ∧ a0 < 2 ^ 160 ∧ argVs.headD 0 = a0 ∧
      SafeERC20ArgBounds k a0 argVs ∧
      runAns ans (Expr.evalRefArgList X.ctx rt (tC :: argCs)) = .ok ((tok :: argVs).map Value.word, rt) := by
  cases k with
  | transfer =>
      rcases argMs with _ | ⟨dM, _ | ⟨vM, _ | _⟩⟩ <;> rcases argCs with _ | ⟨dC, _ | ⟨vC, _ | _⟩⟩ <;> try exact hArgs.elim
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hSimp hPlain
      obtain ⟨_, hsd, _, dst, hdM, hd160, hdC⟩ := hArgs.1.cont hR; cases hsd
      obtain ⟨_, hsv, _, amt, hvM, hv256, hvC⟩ := hArgs.2.cont hR; cases hsv
      refine ⟨[dst, amt], dst, ⟨hdM, hd160, hSimp.1, hvM, hv256, hSimp.2⟩, hd160, rfl, ⟨rfl, hd160, hv256⟩,
        evalRefArgList_plainWords ?_ rfl hR⟩
      intro p hp; simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl; exact ⟨hPlain.1, htokC⟩; exact ⟨hPlain.2.1, hdC⟩; exact ⟨hPlain.2.2, hvC⟩
  | transferFrom =>
      rcases argMs with _ | ⟨fM, _ | ⟨dM, _ | ⟨vM, _ | _⟩⟩⟩ <;> rcases argCs with _ | ⟨fC, _ | ⟨dC, _ | ⟨vC, _ | _⟩⟩⟩ <;> try exact hArgs.elim
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hSimp hPlain
      obtain ⟨_, hsf, _, frm, hfM, hf160, hfC⟩ := hArgs.1.cont hR; cases hsf
      obtain ⟨_, hsd, _, dst, hdM, hd160, hdC⟩ := hArgs.2.1.cont hR; cases hsd
      obtain ⟨_, hsv, _, amt, hvM, hv256, hvC⟩ := hArgs.2.2.cont hR; cases hsv
      refine ⟨[frm, dst, amt], frm, ⟨hfM, hf160, hSimp.1, hdM, hd160, hSimp.2.1, hvM, hv256, hSimp.2.2⟩, hf160, rfl, ⟨rfl, hf160, hd160, hv256⟩,
        evalRefArgList_plainWords ?_ rfl hR⟩
      intro p hp; simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl; exact ⟨hPlain.1, htokC⟩; exact ⟨hPlain.2.1, hfC⟩; exact ⟨hPlain.2.2.1, hdC⟩; exact ⟨hPlain.2.2.2, hvC⟩

private theorem fp_initialFrame_safeERC20 {fp : InternalFunction} {k : SafeERC20Kind}
    {tok a0 : Nat} {argVs : List Nat}
    (hfpP : fp.params = safeERC20PubParams k) (hfpR : fp.returns = [])
    (hargB : SafeERC20ArgBounds k a0 argVs) :
    fp.initialFrame? ((tok :: argVs).map Value.word) = some (safeERC20PubFrame k tok argVs) := by
  cases k <;> rcases argVs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact hargB.elim
  · simp [InternalFunction.initialFrame?, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      InternalFunction.returnDefaultBindings, hfpP, hfpR, safeERC20PubParams, safeERC20PubFrame, Ty.coerceValue?, bind, Option.bind]
  · simp [InternalFunction.initialFrame?, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      InternalFunction.returnDefaultBindings, hfpP, hfpR, safeERC20PubParams, safeERC20PubFrame, Ty.coerceValue?, bind, Option.bind]

private theorem stmtOKA_safeERC20_ok {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {ft rv : Bool} {md : Mode} {d0 d d' : DenoteState} {rt rtEnd : Runtime}
    {k : SafeERC20Kind} {n : SafeERC20Names} {tM : MExpr} {argMs : List MExpr}
    {tC : CExpr} {argCs : List CExpr} {fnPub : String} {tok : Nat} {argVs : List Nat}
    {fp : InternalFunction} {resp : CallResponse}
    (hR : SRelE X A gas cap S d0 d rt) (hft : ft = true)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hFreshM : ∀ m ∈ S.mnames, m ∉ n.writtenVars) (hSE : SafeERC20Env X.ctx ans)
    (hEvalArgsC : runAns ans (Expr.evalRefArgList X.ctx rt (tC :: argCs)) = .ok ((tok :: argVs).map Value.word, rt))
    (hfpL : X.table.lookup? fnPub = some fp) (hfpR : fp.returns = [])
    (hfpFrame : fp.initialFrame? ((tok :: argVs).map Value.word) = some (safeERC20PubFrame k tok argVs))
    (hpubOk : StmtEvalsA ans X.table { X.ctx with checked := true } { rt with locals := [safeERC20PubFrame k tok argVs] } fp.body (.normal rtEnd))
    (hstEnd : rtEnd.state = { adoptWorld resp.postWorld X.ctx rt.state with
      externalInteractions := (adoptWorld resp.postWorld X.ctx rt.state).externalInteractions ++
        [.lowLevelCall (decodeCallResponse resp .call (normWord tok) (safeERC20Calldata k argVs) 0 none)] })
    (hx : execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs) = .continue d')
    (hwr' : WorldRel X.ctx.self d'.world resp.postWorld) (hEnv' : EnvFixed d0 d')
    (hCoh' : Compiler.CompilationModel.PhysicalMemory.Coherent d'.world) (hMem64' : d'.world.memory 64 = d.world.memory 64)
    (hEv' : d'.world.events = d.world.events)
    (hAdv' : d'.byteCallAdversary = some A) (hGas' : d'.byteCallGas = some gas)
    (hErr' : d'.errors = d.errors)
    (hBind : ∀ x, x ∉ n.writtenVars → lookupValue d'.bindings x = lookupValue d.bindings x) :
    ∃ r, StmtEvalsA ans X.table X.ctx rt (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))) r ∧
      OutRelE X A gas cap true S d0 (declsOf (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))))
        ft rv md rt (execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs)) r ∧
      (match execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs), r with
       | .continue d', .normal rt' =>
           (∀ x, x ∉ n.writtenVars → lookupValue d'.bindings x = lookupValue d.bindings x) ∧
           rt'.locals = rt.locals ∧ (∀ a : Verity.Core.Address, (d'.world.accountWorld a).code.length < 2 ^ 256)
       | _, _ => True) := by
  have hsc := stmtEvalsA_captureReturn_passthrough (names := []) (stmtEvalsA_internalCall_void hEvalArgsC hfpL hfpR hfpFrame hpubOk) (fun _ _ h => by cases h)
  have hSE' := postSafeERC20_sRelE (rtEnd := { rtEnd with locals := rt.locals }) hR hfmpNone hcb hsa hFreshM hBind hwr' hEnv' hEv' hErr' (hAdv'.trans hR.adv.symm) (hGas'.trans hR.gasEq.symm) hCoh' hMem64' (by rw [hstEnd]) rfl
  refine ⟨_, hsc, ⟨by rw [hx]; exact ⟨hft, hSE'.srel, Shape.refl _ _⟩, fun _ => by rw [hx]; exact hSE'⟩, ?_⟩
  rw [hx]; refine ⟨hBind, rfl, fun a => ?_⟩
  obtain ⟨_, hCodeWr⟩ := hwr'
  have hc := congrArg List.length (hCodeWr a.val a.isLt); simp only [List.length_map] at hc
  have ha : Verity.Core.Address.ofNat a.val = a := by
    cases a with | mk val hlt => apply Verity.Core.Address.ext; exact Nat.mod_eq_of_lt hlt
  rw [ha] at hc; rw [← hc]; exact hSE.code256 resp.postWorld a.val

private theorem stmtOKA_safeERC20_rev_raw {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {ft rv : Bool} {md : Mode} {d0 d : DenoteState} {rt rRev : Runtime}
    {k : SafeERC20Kind} {n : SafeERC20Names} {tM : MExpr} {argMs : List MExpr}
    {tC : CExpr} {argCs : List CExpr} {fnPub : String} {tok : Nat} {argVs : List Nat}
    {fp : InternalFunction} {resp : CallResponse}
    (hEvalArgsC : runAns ans (Expr.evalRefArgList X.ctx rt (tC :: argCs)) = .ok ((tok :: argVs).map Value.word, rt))
    (hfpL : X.table.lookup? fnPub = some fp)
    (hfpFrame : fp.initialFrame? ((tok :: argVs).map Value.word) = some (safeERC20PubFrame k tok argVs))
    (hpubRev : StmtEvalsA ans X.table { X.ctx with checked := true } { rt with locals := [safeERC20PubFrame k tok argVs] } fp.body (.reverted rRev (.raw (byteArrayToBytes resp.returnData))))
    (hMod : execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs) = .revertWithData resp.returnData.data.toList) :
    ∃ r, StmtEvalsA ans X.table X.ctx rt (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))) r ∧
      OutRelE X A gas cap true S d0 (declsOf (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))))
        ft rv md rt (execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs)) r ∧
      (match execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs), r with
       | .continue d', .normal rt' => (∀ x, x ∉ n.writtenVars → lookupValue d'.bindings x = lookupValue d.bindings x) ∧
           rt'.locals = rt.locals ∧ (∀ a : Verity.Core.Address, (d'.world.accountWorld a).code.length < 2 ^ 256)
       | _, _ => True) := by
  have hsc := stmtEvalsA_captureReturn_passthrough (names := []) (stmtEvalsA_internalCall_revert (targets := []) hEvalArgsC hfpL hfpFrame hpubRev) (fun _ _ h => by cases h)
  exact ⟨_, hsc, ⟨by
    rw [hMod]; simp only [OutRel, RevertAgrees, VeritySolidCore.Bridge.RevertRel, RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?, byteArrayToBytes_eq]
    change some (ABI.normalizeBytes (List.map UInt8.toNat resp.returnData.data.toList)) = some (List.map UInt8.toNat resp.returnData.data.toList)
    exact congrArg some (by simp only [ABI.normalizeBytes, SolidCore.Solidity.Shared.External.normalizeBytes, List.map_map, Function.comp_def]; exact List.map_congr_left (fun (b : UInt8) _ => Nat.mod_eq_of_lt b.toNat_lt)),
    fun _ => by rw [hMod]; trivial⟩, by rw [hMod]; trivial⟩

/-- **Rule E3c:** Non-empty calldata `SafeERC20.safeTransfer` / `safeTransferFrom` `.call`
(68B / 100B scratch-space calldata), matching Verity's lowered inline assembly against
SolidCore's `captureReturn [] (internalCall [] fnPub (tC :: argCs))`, preserving `SRelE`
as well as binding/local-frame/code-length invariants for `SRelEA`. -/
theorem stmtOKA_safeERC20 {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {S : DScope} {ft rv : Bool} {md : Mode} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tM : MExpr} {argMs : List MExpr} {tC : CExpr} {argCs : List CExpr} {fnPub fnImpl retVar : String}
    (hPair : isSafeERC20Pair X.table k fnPub fnImpl retVar n.errName = true) (hDist : n.distinct = true) (hft : ft = true)
    (hErr : ErrorAgrees X n.errName [160]) (hDecl : ∃ decl, X.ctx.errorDecl? n.errName = some decl ∧ decl.fields = [.address])
    (hSimp : argMs.all (isSimpleArgMExpr n.writtenVars) = true) (hPlain : (tC :: argCs).all (isPlainWordArg S) = true)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) (hFreshM : ∀ m ∈ S.mnames, m ∉ n.writtenVars)
    (hSE : SafeERC20Env X.ctx ans) (hns : X.ctx.selfDispatch? = none) (hCorr : EnvCorr X.ctx.self A ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) (hT : ExprOK X S [] tM tC 160 true)
    (hArgs : match k, argMs, argCs with
      | .transfer, [dM, vM], [dC, vC] => ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
      | .transferFrom, [fM, dM, vM], [fC, dC, vC] => ExprOK X S [] fM fC 160 true ∧ ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
      | _, _, _ => False) :
    ∀ d0 d rt, SRelE X A gas cap S d0 d rt →
      ∃ r, StmtEvalsA ans X.table X.ctx rt (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))) r ∧
        OutRelE X A gas cap true S d0 (declsOf (.captureReturn [] (.internalCall [] fnPub (tC :: argCs))))
          ft rv md rt (execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs)) r ∧
        (match execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs), r with
         | .continue d', .normal rt' => (∀ x, x ∉ n.writtenVars → lookupValue d'.bindings x = lookupValue d.bindings x) ∧
             rt'.locals = rt.locals ∧ (∀ a : Verity.Core.Address, (d'.world.accountWorld a).code.length < 2 ^ 256)
         | _, _ => True) := by
  intro d0 d rt hR
  obtain ⟨fp, fi, hfpL, hfiL, hfpP, hfpR, hfpB, hfiP, hfiR, hfiB, hrvD⟩ := isSafeERC20Pair_unpack hPair
  obtain ⟨_, hstepT, _, tok, htokM, htok160, htokC⟩ := hT.cont hR.srel; cases hstepT
  obtain ⟨errBytes, herrBytes, hErrRev⟩ := hErr [tok] ⟨htok160, trivial⟩
  obtain ⟨argVs, a0, hAOk, ha0160, ha0Eq, hargB, hEvalArgsC⟩ := eval_safeERC20_args (ans := ans) (k := k) hR.srel htokC hSimp hPlain (by cases k <;> rcases argMs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rcases argCs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> exact hArgs)
  have hMod := execStmtList_safeERC20 (X := X) (A := A) (gas := gas) (ans := ans) (d0 := d0) (d := d) (rt := rt) (k := k) (n := n) (tE := tM) (argEs := argMs) (tok := tok) (argVs := argVs) (errBytes := errBytes)
    hDist (hR.srel.ctxEnv.2.1.trans hR.srel.env.this.symm) htokM htok160 hAOk hR.adv hR.gasEq hR.srel.env hR.wr hR.srel.errors herrBytes hCorr hEvA hTxA
  set resp : CallResponse := ans (scCallQuery X.ctx rt .call (normWord tok) (safeERC20Calldata k argVs))
  have hfpFrame := fp_initialFrame_safeERC20 (tok := tok) hfpP hfpR hargB; have hCodeLen := envAccountCode_adoptWorld_len resp.postWorld X.ctx rt.state tok
  have hpub := stmtEvalsA_safeERC20Pub_body (ans := ans) (table := X.table) (ctx := { X.ctx with checked := true }) (rt0 := { rt with locals := [safeERC20PubFrame k tok argVs] }) (k := k) (tok := tok) (a0 := a0) (argVs := argVs)
    (fnImpl := fnImpl) (retVar := retVar) (errName := n.errName) (fi := fi) hSE.memLim hns htok160 ha0160 hDecl hfiL hfiP hfiR hfiB hrvD (by exact hSE.ret256 _ _) (by rw [envAccountCode_adoptWorld_len]; exact hSE.code256 _ tok) rfl hargB
  rw [← hfpB] at hpub
  cases hsucc : resp.success with
  | false =>
      change (if !resp.success then _ else _) at hMod; change (if !resp.success then _ else _) at hpub
      simp only [hsucc, Bool.not_false, ↓reduceIte] at hMod hpub; obtain ⟨rRev, hpubRev⟩ := hpub; exact stmtOKA_safeERC20_rev_raw hEvalArgsC hfpL hfpFrame hpubRev hMod
  | true =>
      change (if !resp.success then _ else if !safeERC20PostOk k (argVs.headD 0) resp.returnData.data.toList (((resp.postWorld.accounts.get? (wordToAddress tok)).getD default).codeBytes.data.toList).length then _ else _) at hMod
      change (if !resp.success then _ else if safeERC20PostOk k a0 resp.returnData.data.toList ((adoptWorld resp.postWorld X.ctx rt.state).envAccountCode X.ctx tok).length then _ else _) at hpub
      simp only [hsucc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha0Eq] at hMod; simp only [hsucc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCodeLen] at hpub
      cases hok : safeERC20PostOk k a0 resp.returnData.data.toList (((resp.postWorld.accounts.get? (wordToAddress tok)).getD default).codeBytes.data.toList).length with
      | true =>
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMod; simp only [hok, ↓reduceIte] at hpub
          obtain ⟨d', hx, hwr', hEnv', hCoh', hMem64', hEv', hAdv', hGas', _, _, hErr', hBind⟩ := hMod; obtain ⟨rtEnd, hpubOk, hstEnd⟩ := hpub
          exact stmtOKA_safeERC20_ok hR hft hfmpNone hcb hsa hFreshM hSE hEvalArgsC hfpL hfpR hfpFrame hpubOk hstEnd hx hwr' hEnv' hCoh' hMem64' hEv' hAdv' hGas' hErr' hBind
      | false =>
          simp only [hok, Bool.not_false, ↓reduceIte] at hMod; simp only [hok, Bool.false_eq_true, ↓reduceIte] at hpub; obtain ⟨rRev, hpubRev⟩ := hpub
          exact ⟨_, stmtEvalsA_captureReturn_passthrough (names := []) (stmtEvalsA_internalCall_revert (targets := []) hEvalArgsC hfpL hfpFrame hpubRev) (fun _ _ h => by cases h),
            ⟨by rw [hMod]; exact hErrRev, fun _ => by rw [hMod]; trivial⟩, by rw [hMod]; trivial⟩

end VeritySolidCore.Direct.Bytes

