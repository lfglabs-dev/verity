import Compiler.Proofs.SolidityImport.SolAST.Compose
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Internal library and free function calls (kernel-checked example)

`LibraryCalls.sol` calls a `Math`-style library through all three internal forms:
`MathLib.min(a, b)` (qualified), `total.addCapped(c)` (`using MathLib for uint256`),
and the free function `clampTo` (directly, and from inside `addCapped`).
`LibraryCalls.out.json` is solc 0.8.35's standard-JSON output for it
(`LibraryCalls.in.json`: via-IR, optimizer off, AST + storage layout).

Assumed leaves of the reified contract (measured with `solStmtListAssumedTags`):
* before (library and free callees not reified): 6 distinct leaves, 5 `externalCall`
  (the calls `MathLib.min`, `total.addCapped`, `clampTo` in `clampedTotal`, `pick`,
  `ExternalLib.triple`) and 1 `dynamicAbi` (the function value `MathLib.min`);
* after: 3, none of them a library or free function call:
  `unresolvedInternalCall` for the function value `MathLib.min` and the call
  through it, `externalCall` for the public library function (a `DELEGATECALL`)
  (`libraryUser_assumed_categories`).

The callees are reified as internal functions `MathLib__min`, `MathLib__addCapped`,
`free__clampTo` (resolved by `referencedDeclaration`), their trailing `return e;`
written as an assignment to a named return. The certificate checks the two entry
points against a Verity model in which every call is inlined
(`libraryUser_cert_valid`); a wrong callee body is rejected
(`mutant_min_body_rejected`, `mutant_clamp_body_rejected`).
-/

namespace Compiler.Proofs.SolidityImport.SolAST.Examples.LibraryCalls

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker

/-- `LibraryUser` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def libraryUserSol : SolContract :=
  { name := "LibraryUser"
    solcVersion := "0.8.35"
    structs := [

    ]
    errors := [

    ]
    immutables := [

    ]
    modifiers := [

    ]
    functions := [
    { name := "deposit"
      selector := (some 3065339685)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "amount", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.declLocal "capped" (.uintN 256) (some (.internalCall "MathLib__min" [(.var "amount" (.uintN 256)), (.lit (Word.ofNatModulo 500) (.uintN 256))] [(.uintN 256)]))),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.internalCall "MathLib__addCapped" [(.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256)), (.var "capped" (.uintN 256))] [(.uintN 256)]))
      ] },
    { name := "clampedTotal"
      selector := (some 3711302128)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "hi", ty := (.uintN 256) }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.returnStmts [(.internalCall "free__clampTo" [(.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256)), (.var "hi" (.uintN 256))] [(.uintN 256)])])
      ] },
    { name := "viaPointer"
      selector := (some 3662197022)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "x", ty := (.uintN 256) }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.declLocal "pick" (.opaqueDynamic "function (uint256,uint256) pure returns (uint256)") (some (.assumedExpr { id := "intcall_min_129", category := .unresolvedInternalCall, solcNodeId := 129, status := .assumed } [] [(.opaqueDynamic "function (uint256,uint256) pure returns (uint256)")]))),
        (.returnStmts [(.assumedExpr { id := "intcall_pick_134", category := .unresolvedInternalCall, solcNodeId := 134, status := .assumed } [(.var "x" (.uintN 256)), (.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256))] [(.uintN 256)])])
      ] },
    { name := "viaDelegatecall"
      selector := (some 2348977012)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := true
      params := [{ name := "x", ty := (.uintN 256) }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.returnStmts [(.assumedExpr { id := "extcall_triple_148", category := .externalCall, solcNodeId := 148, status := .assumed } [(.var "x" (.uintN 256))] [(.uintN 256)])])
      ] },
    { name := "MathLib__min"
      selector := none
      visibility := .internal_
      isPayable := false
      isView := false
      isPure := true
      params := [{ name := "a", ty := (.uintN 256) }, { name := "b", ty := (.uintN 256) }]
      returns := [{ name := "__ret0", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.assignLocal "__ret0" (.uintN 256) (.cond (.binOp .lt (.uintN 256) false (.var "a" (.uintN 256)) (.var "b" (.uintN 256))) (.var "a" (.uintN 256)) (.var "b" (.uintN 256))))
      ] },
    { name := "MathLib__addCapped"
      selector := none
      visibility := .internal_
      isPayable := false
      isView := false
      isPure := true
      params := [{ name := "a", ty := (.uintN 256) }, { name := "b", ty := (.uintN 256) }]
      returns := [{ name := "__ret0", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.assignLocal "__ret0" (.uintN 256) (.internalCall "free__clampTo" [(.binOp .add (.uintN 256) true (.var "a" (.uintN 256)) (.var "b" (.uintN 256))), (.lit (Word.ofNatModulo 1000) (.uintN 256))] [(.uintN 256)]))
      ] },
    { name := "free__clampTo"
      selector := none
      visibility := .internal_
      isPayable := false
      isView := false
      isPure := true
      params := [{ name := "x", ty := (.uintN 256) }, { name := "hi", ty := (.uintN 256) }]
      returns := [{ name := "__ret0", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.assignLocal "__ret0" (.uintN 256) (.cond (.binOp .lt (.uintN 256) false (.var "x" (.uintN 256)) (.var "hi" (.uintN 256))) (.var "x" (.uintN 256)) (.var "hi" (.uintN 256))))
      ] }
    ] }

/-- solc 0.8.35 standard-JSON output for `LibraryCalls.sol`. -/
def standardJson : String := include_str "LibraryCalls.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "LibraryUser" with
      | .ok c => toString (repr c) == toString (repr libraryUserSol)
      | .error _ => false
  | .error _ => false

/-- Assumed leaves of all reified function bodies, in order. -/
def assumedLeaves (c : SolContract) : List AssumedTag :=
  c.functions.flatMap fun f => solStmtListAssumedTags f.body

/-- The only assumed leaves left are the function-pointer value and call, and the
    `DELEGATECALL` to the public library function. -/
theorem libraryUser_assumed_categories :
    (assumedLeaves libraryUserSol).map (·.category) =
      [.unresolvedInternalCall, .unresolvedInternalCall, .externalCall] := by
  decide +kernel

/-- The raw-storage carrier of the Verity model. -/
def raw : String := "_verity_raw_storage"
/-- Verity read of slot 0 (`total`). -/
def rd : Expr := .storageArrayElement raw (.literal 0)
/-- Verity local. -/
def lv (s : String) : Expr := .localVar s

/-- Verity `deposit`: `MathLib.min`, `MathLib.addCapped` and, inside it, `clampTo`
    are inlined at their call sites (one fresh frame per site). -/
def depositVer : FunctionSpec :=
  { name := "deposit", params := [{ name := "amount", ty := .uint256 }], returnType := none,
    isInternal := false,
    body :=
      [ nonpayableGuardStmt
      , .letVar "min_r" (.literal 0), .letVar "min_a" (lv "amount"), .letVar "min_b" (.literal 500)
      , .assignVar "min_r" (.ite (.lt (lv "min_a") (lv "min_b")) (lv "min_a") (lv "min_b"))
      , .letVar "capped" (lv "min_r")
      , .letVar "ac_r" (.literal 0), .letVar "ac_a" rd, .letVar "ac_b" (lv "capped")
      , .ite (.lt (.add (lv "ac_a") (lv "ac_b")) (lv "ac_a")) [.panic .arithmeticOverflow]
          [.assignVar "ac_sum" (.add (lv "ac_a") (lv "ac_b"))]
      , .letVar "cl_r" (.literal 0), .letVar "cl_x" (lv "ac_sum"), .letVar "cl_hi" (.literal 1000)
      , .assignVar "cl_r" (.ite (.lt (lv "cl_x") (lv "cl_hi")) (lv "cl_x") (lv "cl_hi"))
      , .assignVar "ac_r" (lv "cl_r")
      , .setStorageArrayElement raw (.literal 0) (lv "ac_r")
      , .stop ] }

/-- Verity `clampedTotal`, `clampTo` inlined. -/
def clampedVer : FunctionSpec :=
  { name := "clampedTotal", params := [{ name := "hi", ty := .uint256 }], returnType := some .uint256,
    isInternal := false,
    body :=
      [ nonpayableGuardStmt
      , .letVar "ct_r" (.literal 0), .letVar "ct_x" rd, .letVar "ct_hi" (lv "hi")
      , .assignVar "ct_r" (.ite (.lt (lv "ct_x") (lv "ct_hi")) (lv "ct_x") (lv "ct_hi"))
      , .return (lv "ct_r") ] }

/-- Verity model of the two certified entry points. -/
def libModel : CompilationModel :=
  { name := "LibraryUser", fields := [{ name := raw, ty := .uint256, slot := some 0 }],
    constructor := none, errors := [], functions := [depositVer, clampedVer] }

/-- Certificate produced by `CertGen.generateContractCert libraryUserSol libModel`. -/
def libCert : ContractCert :=
  { contractName := "LibraryUser"
    solcVersion := "0.8.35"
    fnCerts := [
    { fnName := "deposit"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := true
      paramBindings := [("amount", "amount")]
      bodyCert :=
        (.seq
          (.declLocalSome "capped"
            (.internalCall (.cons (.var "amount" false) (.cons .lit .nil)) ["min_a", "min_b"] ["min_r"]
              (.assignLocal "min_r" (.condPure (.binOpPure (.var "min_a" false) (.var "min_b" false))
                (.var "min_a" false) (.var "min_b" false)))))
          (.storageWriteUnpacked .topSlot
            (.internalCall (.cons (.storageReadUnpacked .topSlot false) (.cons (.var "capped" false) .nil))
              ["ac_a", "ac_b"] ["ac_r"]
              (.assignLocal "ac_r"
                (.internalCall
                  (.cons (.binOpCheckedArith (.var "ac_a" false) (.var "ac_b" false) "ac_sum" none)
                    (.cons .lit .nil))
                  ["cl_x", "cl_hi"] ["cl_r"]
                  (.assignLocal "cl_r" (.condPure (.binOpPure (.var "cl_x" false) (.var "cl_hi" false))
                    (.var "cl_x" false) (.var "cl_hi" false))))))))
      assumedTags := [] },
    { fnName := "clampedTotal"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := true
      paramBindings := [("hi", "hi")]
      bodyCert :=
        (.returnSingle
          (.internalCall (.cons (.storageReadUnpacked .topSlot false) (.cons (.var "hi" false) .nil))
            ["ct_x", "ct_hi"] ["ct_r"]
            (.assignLocal "ct_r" (.condPure (.binOpPure (.var "ct_x" false) (.var "ct_hi" false))
              (.var "ct_x" false) (.var "ct_hi" false)))))
      assumedTags := [] }
    ] }

/-- Kernel-checked validation of `libCert`: both entry points, through three inlined
    internal calls (one nested), certified with no assumed leaf. -/
theorem libraryUser_cert_valid :
    verifySolAstCert libraryUserSol libModel libCert = true := by
  decide +kernel

/-- Replace the body of function `name`. -/
def withBody (c : SolContract) (name : String) (body : List SolStmt) : SolContract :=
  { c with functions := c.functions.map fun f => if f.name == name then { f with body := body } else f }

/-- `uint256` local. -/
def uv (x : String) : SolExpr := .var x (.uintN 256)

/-- Mutant: `MathLib.min` computes the maximum. -/
theorem mutant_min_body_rejected :
    verifySolAstCert
      (withBody libraryUserSol "MathLib__min"
        [.assignLocal "__ret0" (.uintN 256)
          (.cond (.binOp .gt (.uintN 256) false (uv "a") (uv "b")) (uv "a") (uv "b"))])
      libModel libCert = false := by
  decide +kernel

/-- Mutant: the free function `clampTo` (called from inside `addCapped` and from
    `clampedTotal`) returns its bound unconditionally. -/
theorem mutant_clamp_body_rejected :
    verifySolAstCert
      (withBody libraryUserSol "free__clampTo" [.assignLocal "__ret0" (.uintN 256) (uv "hi")])
      libModel libCert = false := by
  decide +kernel

end Compiler.Proofs.SolidityImport.SolAST.Examples.LibraryCalls
