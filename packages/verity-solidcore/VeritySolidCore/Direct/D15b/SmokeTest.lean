import VeritySolidCore.Direct.D15b.EntrySound

/-!
# D15b: Synthetic Kernel-Checked Smoke Tests

Non-vacuous positive and negative (mutant) tests for `chkFn2` (`LC2.iteAssign`, `LC2.mAssign`)
and `chkStructView` (`TupleLC.prefix` + `TupleLC.returnVars`), verified directly by the Lean kernel.
-/

namespace VeritySolidCore.Direct.D15b.SmokeTest

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.D15b

set_option autoImplicit false

private def emptyContract : Contract := {}

private def emptyStatic : DStatic :=
  { fields := [], errs := [], P := emptyContract, table := [], evs := [], checked := true, sub := none }

/-- Synthetic function testing `LC2.iteAssign` (hoisted ternary assignment with `bits ≤` widening):
    `function pick(uint256 cond) returns (uint256) { uint256 r; if (cond) r = 1; else r = 2; return r; }` -/
private def pickModel : List MStmt :=
  [ .letVar "r" (.literal 0)
  , .ite (.localVar "cond")
      [.assignVar "r" (.literal 1)]
      [.assignVar "r" (.literal 2)]
  , .returnValues [.localVar "r"] ]

private def pickCore : FunctionDef :=
  { name := "pick"
  , selector? := some 1
  , params := [{ name := "cond", ty := .uint256 }]
  , returns := [{ name := "out", ty := .uint256 }]
  , body := .block
      [ .varDecl .uint256 "r" none
      , .ifElse (.var "cond")
          (.assign (.var "r") (.word 1))
          (.assign (.var "r") (.word 2))
      , .returnValues [.var "r"] ] }

private def pickCert : DFnCert2 where
  fmp := false
  params := [⟨"cond", "cond", 256, false⟩]
  rets := [.uintN 256]
  body := .block
    (.iteAssign 0 256 (.local 0)
      (.base (.assignBind (.lit 256)))
      (.base (.assignBind (.lit 256)))
      (.base (.exit (.ret1Var (.local 0)))))

/-- Positive kernel check: `chkFn2` accepts the valid `iteAssign` certificate. -/
theorem pick_positive : chkFn2 emptyStatic pickCert pickModel pickCore = true := by decide

/-- Negative mutant: swapping return variable to wrong local (`cond` vs `r`) is rejected. -/
private def pickMutantModel : List MStmt :=
  [ .letVar "r" (.literal 0)
  , .ite (.localVar "cond")
      [.assignVar "r" (.literal 1)]
      [.assignVar "r" (.literal 2)]
  , .returnValues [.localVar "cond"] ]

theorem pick_mutant_rejected : chkFn2 emptyStatic pickCert pickMutantModel pickCore = false := by decide

/-- Synthetic 2-word static struct-returning view testing `chkStructView`, `LC2.mAssign`,
    and `TupleLC.returnVars`. -/
private def pairModel : List MStmt :=
  [ .assignVar "x_alias" (.localVar "x")
  , .returnValues [.localVar "x_alias", .localVar "y"] ]

private def pairCore : FunctionDef :=
  { name := "pair"
  , selector? := some 2
  , params := [{ name := "x", ty := .uint256 }, { name := "y", ty := .uint256 }]
  , returns := [{ name := "ret", ty := uintTupleTy 2 }]
  , body := .block
      [ .memoryLocalize (uintTupleTy 2) "ret"
      , .block [.returnValues [.tuple [.var "x", .var "y"]]] ] }

private def pairCert : StructViewCert where
  fmp := false
  params := [⟨"x", "x", 256, false⟩, ⟨"y", "y", 256, false⟩]
  k := 2
  msProLen := 0
  csProLen := 0
  pro := .nil
  body := .prefix 1 0 (.mAssign 0 .nil) (.returnVars ["x_alias", "y"] ["x", "y"])

/-- Positive kernel check: `chkStructView` accepts the valid 2-word struct-view certificate. -/
theorem pair_structView_positive : chkStructView emptyStatic pairCert pairModel pairCore = true := by decide

/-- Negative mutant: wrong arity (`k := 3` for a 2-word tuple) is rejected. -/
private def pairMutantCert : StructViewCert := { pairCert with k := 3 }

theorem pair_structView_mutant_rejected :
    chkStructView emptyStatic pairMutantCert pairModel pairCore = false := by decide

/-- Synthetic function testing `LC2.shortOr` (`bool h = (x < 1); if (!h) h = true; return h;`). -/
private def orBoolModel : List MStmt :=
  [ .letVar "h" (.lt (.localVar "x") (.literal 1))
  , .ite (.lt (.localVar "x") (.literal 1)) [] [.assignVar "h" (.literal 1)]
  , .returnValues [.localVar "h"] ]

private def orBoolCore : FunctionDef :=
  { name := "orBool"
  , selector? := some 3
  , params := [{ name := "x", ty := .uint256 }]
  , returns := [{ name := "out", ty := .bool }]
  , body := .block
      [ .varDecl .bool "h" (some (.binary .lt (.var "x") (.word 1)))
      , .ifElse (.unary .logicalNot (.var "h")) (.assign (.var "h") (.word 1)) .skip
      , .returnValues [.var "h"] ] }

private def orBoolCert : DFnCert2 where
  fmp := false
  params := [⟨"x", "x", 256, false⟩]
  rets := [.bool]
  body := .block
    (.shortOr 0 (.lt 0 (.local 0) (.lit 256))
      (.base (.assignBind (.lit 1)))
      (.base (.exit (.ret1Var (.local 0)))))

theorem orBool_positive : chkFn2 emptyStatic orBoolCert orBoolModel orBoolCore = true := by decide

private def orBoolMutantModel : List MStmt :=
  [ .letVar "h" (.lt (.localVar "x") (.literal 1))
  , .ite (.lt (.localVar "x") (.literal 1)) [.assignVar "h" (.literal 1)] []
  , .returnValues [.localVar "h"] ]

theorem orBool_mutant_rejected : chkFn2 emptyStatic orBoolCert orBoolMutantModel orBoolCore = false := by decide

/-- Synthetic function testing `StC2.assignLit` (`uint256 z; z = 42; return z;`). -/
private def litModel : List MStmt :=
  [ .returnValues [.literal 42] ]

private def litCore : FunctionDef :=
  { name := "lit42"
  , selector? := some 4
  , params := []
  , returns := [{ name := "out", ty := .uint256 }]
  , body := .block
      [ .varDecl .uint256 "z" none
      , .assign (.var "z") (.word 42)
      , .returnValues [.var "z"] ] }

private def litCert : DFnCert2 where
  fmp := false
  params := []
  rets := [.uintN 256]
  body := .block
    (.cons 0 (.base .declNone)
      (.cons 0 .assignLit
        (.base (.exit (.ret1Var (.envLocal 0))))))

theorem lit42_positive : chkFn2 emptyStatic litCert litModel litCore = true := by decide

private def litMutantModel : List MStmt :=
  [ .returnValues [.literal 43] ]

theorem lit42_mutant_rejected : chkFn2 emptyStatic litCert litMutantModel litCore = false := by decide

/-- Synthetic function testing `StC2.constIfTrue` (`if (1) return 3; else return 3;`). -/
private def constIfModel : List MStmt :=
  [ .returnValues [.literal 3] ]

private def constIfCore : FunctionDef :=
  { name := "constIf"
  , selector? := some 5
  , params := []
  , returns := [{ name := "out", ty := .uint256 }]
  , body := .ifElse (.word 1) (.returnValues [.word 3]) (.returnValues [.word 3]) }

private def constIfCert : DFnCert2 where
  fmp := false
  params := []
  rets := [.uintN 256]
  body := .constIfTrue (.base (.ret1 (.lit 256)))

theorem constIf_positive : chkFn2 emptyStatic constIfCert constIfModel constIfCore = true := by decide

private def constIfMutantCore : FunctionDef :=
  { constIfCore with body := .ifElse (.word 0) (.returnValues [.word 3]) (.returnValues [.word 3]) }

theorem constIf_mutant_rejected :
    chkFn2 emptyStatic constIfCert constIfModel constIfMutantCore = false := by decide

/-- Synthetic function testing `StC2.captureRetPass` (`captureReturn ["r"] { } return 7;`). -/
private def capPassModel : List MStmt :=
  [ .returnValues [.literal 7] ]

private def capPassCore : FunctionDef :=
  { name := "capPass"
  , selector? := some 6
  , params := []
  , returns := [{ name := "out", ty := .uint256 }]
  , body := .block [.captureReturn ["r"] (.block []), .returnValues [.word 7]] }

private def capPassCert : DFnCert2 where
  fmp := false
  params := []
  rets := [.uintN 256]
  body := .block (.cons 0 (.captureRetPass .nil) (.cons 1 (.base (.ret1 (.lit 256))) .nil))

theorem capPass_positive : chkFn2 emptyStatic capPassCert capPassModel capPassCore = true := by decide

private def capPassMutantModel : List MStmt :=
  [ .returnValues [.literal 8] ]

theorem capPass_mutant_rejected :
    chkFn2 emptyStatic capPassCert capPassMutantModel capPassCore = false := by decide

/-- Negative mutant for `LC2.forEachConst`: mismatched constant loop bound (`4` vs `3`) is rejected. -/
private def forConstCore : FunctionDef :=
  { name := "forConst"
  , selector? := some 7
  , params := [{ name := "x", ty := .uint256 }]
  , returns := [{ name := "out", ty := .uint256 }]
  , body := .block
      [ .block
          [ .varDecl .uint256 "i" (some (.word 0))
          , .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var "i")) (.word 3))
              (.exprStmt (.incDec .add false (some (.uint 256)) (.var "i")))
              (.block []) ]
      , .returnValues [.var "x"] ] }

private def forConstCert : DFnCert2 where
  fmp := false
  params := [⟨"x", "x", 256, false⟩]
  rets := [.uintN 256]
  body := .block
    (.forEachConst [] (.block .nil) (.base (.exit (.ret1Var (.local 0)))))

private def forConstMutantModel : List MStmt :=
  [ .letVar "n" (.literal 4)
  , .forEach "i" (.localVar "n") []
  , .returnValues [.localVar "x"] ]

theorem forConst_mutant_rejected :
    chkFn2 emptyStatic forConstCert forConstMutantModel forConstCore = false := by decide

/-- Negative mutant for `LC2.forEachWhileRet`: mismatched hit value (`0` vs `1`) is rejected. -/
private def whileRetScope : DScope :=
  { locals := [⟨"x", "x", 256, false⟩] }

private def whileRetModel : List MStmt :=
  [ .letVar "fl" (.literal 0)
  , .letVar "rv" (.literal 0)
  , .letVar "nb" (.literal 3)
  , .forEachWhile "i" (.localVar "nb") (.eq (.localVar "fl") (.literal 0))
      [ .ite (.lt (.localVar "i") (.localVar "x"))
          [.assignVar "rv" (.literal 1), .assignVar "fl" (.literal 1)] [] ]
  , .ite (.eq (.localVar "fl") (.literal 0)) [.assignVar "rv" (.literal 0)] []
  , .assignVar "out" (.localVar "rv") ]

private def whileRetMutantCore : List CStmt :=
  [ .block
      [ .varDecl .uint256 "i" (some (.word 0))
      , .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var "i")) (.word 3))
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var "i")))
          (.block [.ifElse (.binary .lt (.var "i") (.var "x")) (.returnValues [.word 0]) .skip]) ]
  , .returnValues [.word 0] ]

private def whileRetCert : LC2 :=
  .forEachWhileRet 0 .nil (.lt 0 (.local 0) (.local 1))

theorem whileRet_mutant_rejected :
    (chkList2 emptyStatic {} whileRetScope (.callee [(.localVar "out", 1)])
      whileRetCert whileRetModel whileRetMutantCore).isSome = false := by decide

/-- Synthetic callee-mode check for `LC2.retRename` + `StC2.retCalleeLet`. -/
private def retRenameModel : List MStmt :=
  [ .letVar "inner" (.literal 7)
  , .assignVar "outer" (.localVar "inner") ]

private def retRenameCore : List CStmt :=
  [ .returnValues [.word 7] ]

private def retRenameCert : LC2 :=
  .retRename (.cons 1 (.retCalleeLet (.lit 256)) .nil)

theorem retRename_positive :
    (chkList2 emptyStatic {} whileRetScope (.callee [(.localVar "outer", 256)])
      retRenameCert retRenameModel retRenameCore).isSome = true := by decide

private def retRenameMutantModel : List MStmt :=
  [ .letVar "inner" (.literal 7)
  , .assignVar "wrong" (.localVar "inner") ]

theorem retRename_mutant_rejected :
    (chkList2 emptyStatic {} whileRetScope (.callee [(.localVar "outer", 256)])
      retRenameCert retRenameMutantModel retRenameCore).isSome = false := by decide

end VeritySolidCore.Direct.D15b.SmokeTest
