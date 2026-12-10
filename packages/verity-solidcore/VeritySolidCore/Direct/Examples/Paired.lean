import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Examples.ImportedPairedCore
import Contracts.SolidityImportSmoke.SolAstCert.Paired

set_option maxRecDepth 100000

/-!
# Direct example: two-return callees, error-arg preludes, logical negation, unchecked calls

`Contracts/SolidityImportSmoke/SolAstCert/Paired.sol`, imported by the real `solidity_import`
(`pairedImp.model`) and lowered by SolidCore's front end (`ImportedPairedCore.core`,
`#guard`-checked).

* `pairFlags(id)`: calls the two-return internal helper `_getFlags(id)` returning `(bool, bool)`
  (`callTwo`, `retCalleeMany`, `retMany`, and `dlet` on dead named-return zero-initialisers).
* `checkBound(x)`: `require(x < 100, OutOfRange(x, x & 0xff))` (`requireCustomArgs`).
* `guardActive(x)`: calls `_isLocked()` (`(mode & 1) != 0` via `BitK.bo` + `neZeroBool`), negates
  it (`ECert.lnot`), and reverts with `OutOfRange(x, x & 0xff)` (`revertCustomArgs`).
* `uncheckedWrite(id, v)`: calls `_setVal(id, v)` inside `unchecked` (`stmtOK_callVoidAny`).
-/

namespace VeritySolidCore.Direct.Examples.Paired

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedPairedCore
open Contracts.SolidityImportSmoke.SolAstCert.Paired

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((pairedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields pairedImp.model) pairedImp.model.errors core
  core.table pairedImp.model.events true none

def pairFlagsCert : DFnCert :=
{ guards := some [],
  fmp := true,
  void := false,
  params := [{ m := "id", c := "id", bits := 256, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.bool, Compiler.Proofs.SolidityImport.SolAST.SolType.bool],
  assume := { mappings := true, errors := [], reverts := false, events := [], imms := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.cons
                  0
                  (VeritySolidCore.Direct.StC.skip)
                  (VeritySolidCore.Direct.LC.exit
                    (VeritySolidCore.Direct.StC.block
                      (VeritySolidCore.Direct.LC.exit
                        (VeritySolidCore.Direct.StC.block
                          (VeritySolidCore.Direct.LC.cons
                            0
                            (VeritySolidCore.Direct.StC.declAlias
                              (Compiler.CompilationModel.Expr.localVar "id")
                              (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.declNone)
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.declNone)
                                (VeritySolidCore.Direct.LC.cons
                                  12
                                  (VeritySolidCore.Direct.StC.callTwo
                                    "_verity_slice_tmp_2"
                                    "_verity_slice_tmp_4"
                                    1
                                    1
                                    [VeritySolidCore.Direct.ArgSrc.loc
                                       { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false }]
                                    (VeritySolidCore.Direct.StC.block
                                      (VeritySolidCore.Direct.LC.cons
                                        0
                                        (VeritySolidCore.Direct.StC.selfCleanup 0)
                                        (VeritySolidCore.Direct.LC.cons
                                          0
                                          (VeritySolidCore.Direct.StC.skip)
                                          (VeritySolidCore.Direct.LC.cons
                                            0
                                            (VeritySolidCore.Direct.StC.skip)
                                            (VeritySolidCore.Direct.LC.exit
                                              (VeritySolidCore.Direct.StC.block
                                                (VeritySolidCore.Direct.LC.cons
                                                  0
                                                  (VeritySolidCore.Direct.StC.aliasDecl)
                                                  (VeritySolidCore.Direct.LC.cons
                                                    8
                                                    (VeritySolidCore.Direct.StC.block
                                                      (VeritySolidCore.Direct.LC.cons
                                                        0
                                                        (VeritySolidCore.Direct.StC.aliasDecl)
                                                        (VeritySolidCore.Direct.LC.cons
                                                          5
                                                          (VeritySolidCore.Direct.StC.callPtr
                                                            "raw_slot"
                                                            (SolidCore.Solidity.Source.StorageLayout.struct
                                                              [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                 0
                                                                 2
                                                                 false
                                                                 (SolidCore.Solidity.Source.Ty.uint256),
                                                               SolidCore.Solidity.Source.StorageLayout.mapping
                                                                 (SolidCore.Solidity.Source.Ty.uint256)
                                                                 (SolidCore.Solidity.Source.StorageLayout.struct
                                                                   [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                      0
                                                                      1
                                                                      false
                                                                      (SolidCore.Solidity.Source.Ty.bool),
                                                                    SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                      1
                                                                      1
                                                                      false
                                                                      (SolidCore.Solidity.Source.Ty.bool)]),
                                                               SolidCore.Solidity.Source.StorageLayout.mapping
                                                                 (SolidCore.Solidity.Source.Ty.uint256)
                                                                 (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                   (SolidCore.Solidity.Source.Ty.uint256))])
                                                            []
                                                            (VeritySolidCore.Direct.StC.block
                                                              (VeritySolidCore.Direct.LC.cons
                                                                0
                                                                (VeritySolidCore.Direct.StC.skip)
                                                                (VeritySolidCore.Direct.LC.cons
                                                                  5
                                                                  (VeritySolidCore.Direct.StC.block
                                                                    (VeritySolidCore.Direct.LC.dlet
                                                                      (VeritySolidCore.Direct.LC.dlet
                                                                        (VeritySolidCore.Direct.LC.dlet
                                                                          (VeritySolidCore.Direct.LC.dlet
                                                                            (VeritySolidCore.Direct.LC.cons
                                                                              1
                                                                              (VeritySolidCore.Direct.StC.aliasAssignSlot)
                                                                              (VeritySolidCore.Direct.LC.nil)))))))
                                                                  (VeritySolidCore.Direct.LC.nil)))))
                                                          (VeritySolidCore.Direct.LC.cons
                                                            3
                                                            (VeritySolidCore.Direct.StC.aliasAssignPath
                                                              "_verity_slice_tmp_0"
                                                              (VeritySolidCore.Direct.SCert.mapping
                                                                0
                                                                (VeritySolidCore.Direct.SCert.member
                                                                  (VeritySolidCore.Direct.SCert.root 0))
                                                                (VeritySolidCore.Direct.KCert.loc 0)))
                                                            (VeritySolidCore.Direct.LC.nil)))))
                                                    (VeritySolidCore.Direct.LC.exit
                                                      (VeritySolidCore.Direct.StC.retCalleeMany
                                                        [(2,
                                                          VeritySolidCore.Direct.ECert.letT
                                                            (VeritySolidCore.Direct.ECert.letT
                                                              (VeritySolidCore.Direct.ECert.packedBool
                                                                "_verity_raw_storage"
                                                                0
                                                                (VeritySolidCore.Direct.SCert.member0
                                                                  (VeritySolidCore.Direct.SCert.root 0))))),
                                                         (2,
                                                          VeritySolidCore.Direct.ECert.letT
                                                            (VeritySolidCore.Direct.ECert.letT
                                                              (VeritySolidCore.Direct.ECert.packedBool
                                                                "_verity_raw_storage"
                                                                1
                                                                (VeritySolidCore.Direct.SCert.member0
                                                                  (VeritySolidCore.Direct.SCert.root 0)))))])))))))))))
                                  (VeritySolidCore.Direct.LC.exit
                                    (VeritySolidCore.Direct.StC.retMany
                                      [(1,
                                        VeritySolidCore.Direct.ECert.notnot
                                          (VeritySolidCore.Direct.ECert.asgT (VeritySolidCore.Direct.ECert.local 1))),
                                       (1,
                                        VeritySolidCore.Direct.ECert.notnot
                                          (VeritySolidCore.Direct.ECert.asgT
                                            (VeritySolidCore.Direct.ECert.local 0)))]))))))))))))) }

def checkBoundCert : DFnCert :=
{ guards := none,
  fmp := true,
  void := false,
  params := [{ m := "x", c := "x", bits := 256, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 256],
  assume := { mappings := false, errors := [("OutOfRange", [256, 256])], reverts := false, events := [], imms := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.exit
                  (VeritySolidCore.Direct.StC.block
                    (VeritySolidCore.Direct.LC.cons
                      3
                      (VeritySolidCore.Direct.StC.requireCustomArgs
                        1
                        (VeritySolidCore.Direct.ECert.letT
                          (VeritySolidCore.Direct.ECert.lt
                            0
                            (VeritySolidCore.Direct.ECert.local 0)
                            (VeritySolidCore.Direct.ECert.lit 7)))
                        [(0, VeritySolidCore.Direct.ECert.local 0),
                         (1,
                          VeritySolidCore.Direct.ECert.letT
                            (VeritySolidCore.Direct.ECert.bit
                              (VeritySolidCore.Direct.BitK.band)
                              0
                              (VeritySolidCore.Direct.ECert.local 0)
                              (VeritySolidCore.Direct.ECert.lit 8)))])
                      (VeritySolidCore.Direct.LC.exit
                        (VeritySolidCore.Direct.StC.ret1
                          (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0))))))))) }

def guardActiveCert : DFnCert :=
{ guards := none,
  fmp := true,
  void := false,
  params := [{ m := "x", c := "x", bits := 256, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 256],
  assume := { mappings := false,
              errors := [("ModeLocked", [256]), ("OutOfRange", [256, 256])],
              reverts := true,
              events := [],
              imms := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.exit
                  (VeritySolidCore.Direct.StC.block
                    (VeritySolidCore.Direct.LC.cons
                      0
                      (VeritySolidCore.Direct.StC.declNone)
                      (VeritySolidCore.Direct.LC.cons
                        4
                        (VeritySolidCore.Direct.StC.block
                          (VeritySolidCore.Direct.LC.cons
                            0
                            (VeritySolidCore.Direct.StC.declNone)
                            (VeritySolidCore.Direct.LC.cons
                              4
                              (VeritySolidCore.Direct.StC.callOne
                                "_verity_slice_tmp_2"
                                1
                                []
                                (VeritySolidCore.Direct.StC.block
                                  (VeritySolidCore.Direct.LC.cons
                                    0
                                    (VeritySolidCore.Direct.StC.skip)
                                    (VeritySolidCore.Direct.LC.exit
                                      (VeritySolidCore.Direct.StC.block
                                        (VeritySolidCore.Direct.LC.cons
                                          0
                                          (VeritySolidCore.Direct.StC.declEnv
                                            (VeritySolidCore.Direct.EnvW.lit 0)
                                            (VeritySolidCore.Direct.ECert.lit 1))
                                          (VeritySolidCore.Direct.LC.cons
                                            0
                                            (VeritySolidCore.Direct.StC.declEnv
                                              (VeritySolidCore.Direct.EnvW.lit 1)
                                              (VeritySolidCore.Direct.ECert.lit 1))
                                            (VeritySolidCore.Direct.LC.getter
                                              "raw_slot"
                                              (VeritySolidCore.Direct.LC.exit
                                                (VeritySolidCore.Direct.StC.retCallee
                                                  (VeritySolidCore.Direct.ECert.letT
                                                    (VeritySolidCore.Direct.ECert.mask
                                                      16
                                                      (VeritySolidCore.Direct.ECert.neZeroBool
                                                        (VeritySolidCore.Direct.ECert.cleanup
                                                          (VeritySolidCore.Direct.ECert.bit
                                                            (VeritySolidCore.Direct.BitK.band)
                                                            2
                                                            (VeritySolidCore.Direct.ECert.letT
                                                              (VeritySolidCore.Direct.ECert.letT
                                                                (VeritySolidCore.Direct.ECert.cleanup
                                                                  (VeritySolidCore.Direct.ECert.packed
                                                                    "_verity_raw_storage"
                                                                    0
                                                                    2
                                                                    (VeritySolidCore.Direct.SCert.member0
                                                                      (VeritySolidCore.Direct.SCert.root 0))))))
                                                            (VeritySolidCore.Direct.ECert.cleanup
                                                              (VeritySolidCore.Direct.ECert.envLocal 0))))
                                                        (VeritySolidCore.Direct.ECert.cleanup
                                                          (VeritySolidCore.Direct.ECert.envLocal 1)))))))))))))))
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.assignAlias)
                                (VeritySolidCore.Direct.LC.nil)))))
                        (VeritySolidCore.Direct.LC.cons
                          3
                          (VeritySolidCore.Direct.StC.requireCustomArgs
                            1
                            (VeritySolidCore.Direct.ECert.letT
                              (VeritySolidCore.Direct.ECert.notnot
                                (VeritySolidCore.Direct.ECert.lnot (VeritySolidCore.Direct.ECert.local 0))))
                            [(1,
                              VeritySolidCore.Direct.ECert.letT
                                (VeritySolidCore.Direct.ECert.bit
                                  (VeritySolidCore.Direct.BitK.band)
                                  0
                                  (VeritySolidCore.Direct.ECert.local 1)
                                  (VeritySolidCore.Direct.ECert.lit 8)))])
                          (VeritySolidCore.Direct.LC.cons
                            2
                            (VeritySolidCore.Direct.StC.ifElse
                              (VeritySolidCore.Direct.ECert.letT
                                (VeritySolidCore.Direct.ECert.cmp
                                  (VeritySolidCore.Direct.CmpK.eq)
                                  0
                                  (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 1))
                                  (VeritySolidCore.Direct.ECert.lit 1)))
                              (VeritySolidCore.Direct.StC.block
                                (VeritySolidCore.Direct.LC.exit
                                  (VeritySolidCore.Direct.StC.revertCustomArgs
                                    [(0, VeritySolidCore.Direct.ECert.local 1),
                                     (1,
                                      VeritySolidCore.Direct.ECert.letT
                                        (VeritySolidCore.Direct.ECert.bit
                                          (VeritySolidCore.Direct.BitK.band)
                                          0
                                          (VeritySolidCore.Direct.ECert.local 1)
                                          (VeritySolidCore.Direct.ECert.lit 8)))])))
                              (VeritySolidCore.Direct.StC.skip))
                            (VeritySolidCore.Direct.LC.exit
                              (VeritySolidCore.Direct.StC.ret1
                                (VeritySolidCore.Direct.ECert.cleanup
                                  (VeritySolidCore.Direct.ECert.local 1)))))))))))) }

def uncheckedWriteCert : DFnCert :=
{ guards := some [],
  fmp := true,
  void := true,
  params := [{ m := "id", c := "id", bits := 256, fb32 := false }, { m := "v", c := "v", bits := 256, fb32 := false }],
  rets := [],
  assume := { mappings := true, errors := [], reverts := false, events := [], imms := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.selfCleanup 1)
                (VeritySolidCore.Direct.LC.cons
                  7
                  (VeritySolidCore.Direct.StC.block
                    (VeritySolidCore.Direct.LC.cons
                      7
                      (VeritySolidCore.Direct.StC.unchecked
                        (VeritySolidCore.Direct.StC.block
                          (VeritySolidCore.Direct.LC.cons
                            7
                            (VeritySolidCore.Direct.StC.block
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.declAlias
                                  (Compiler.CompilationModel.Expr.localVar "id")
                                  (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                                (VeritySolidCore.Direct.LC.cons
                                  0
                                  (VeritySolidCore.Direct.StC.declAlias
                                    (Compiler.CompilationModel.Expr.localVar "v")
                                    (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 2)))
                                  (VeritySolidCore.Direct.LC.cons
                                    7
                                    (VeritySolidCore.Direct.StC.callVoid
                                      [VeritySolidCore.Direct.ArgSrc.loc
                                         { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false },
                                       VeritySolidCore.Direct.ArgSrc.loc
                                         { m := "v", c := "_ic_arg_1", bits := 256, fb32 := false }]
                                      (VeritySolidCore.Direct.StC.block
                                        (VeritySolidCore.Direct.LC.cons
                                          0
                                          (VeritySolidCore.Direct.StC.selfCleanup 0)
                                          (VeritySolidCore.Direct.LC.cons
                                            0
                                            (VeritySolidCore.Direct.StC.selfCleanup 1)
                                            (VeritySolidCore.Direct.LC.cons
                                              7
                                              (VeritySolidCore.Direct.StC.block
                                                (VeritySolidCore.Direct.LC.cons
                                                  0
                                                  (VeritySolidCore.Direct.StC.aliasDecl)
                                                  (VeritySolidCore.Direct.LC.mlet
                                                    "v"
                                                    (VeritySolidCore.Direct.ECert.local 1)
                                                    (VeritySolidCore.Direct.LC.cons
                                                      1
                                                      (VeritySolidCore.Direct.StC.callPtr
                                                        "raw_slot"
                                                        (SolidCore.Solidity.Source.StorageLayout.struct
                                                          [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                             0
                                                             2
                                                             false
                                                             (SolidCore.Solidity.Source.Ty.uint256),
                                                           SolidCore.Solidity.Source.StorageLayout.mapping
                                                             (SolidCore.Solidity.Source.Ty.uint256)
                                                             (SolidCore.Solidity.Source.StorageLayout.struct
                                                               [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                  0
                                                                  1
                                                                  false
                                                                  (SolidCore.Solidity.Source.Ty.bool),
                                                                SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                  1
                                                                  1
                                                                  false
                                                                  (SolidCore.Solidity.Source.Ty.bool)]),
                                                           SolidCore.Solidity.Source.StorageLayout.mapping
                                                             (SolidCore.Solidity.Source.Ty.uint256)
                                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                                               (SolidCore.Solidity.Source.Ty.uint256))])
                                                        []
                                                        (VeritySolidCore.Direct.StC.block
                                                          (VeritySolidCore.Direct.LC.cons
                                                            0
                                                            (VeritySolidCore.Direct.StC.skip)
                                                            (VeritySolidCore.Direct.LC.cons
                                                              1
                                                              (VeritySolidCore.Direct.StC.block
                                                                (VeritySolidCore.Direct.LC.cons
                                                                  1
                                                                  (VeritySolidCore.Direct.StC.aliasAssignSlot)
                                                                  (VeritySolidCore.Direct.LC.nil)))
                                                              (VeritySolidCore.Direct.LC.nil)))))
                                                      (VeritySolidCore.Direct.LC.cons
                                                        0
                                                        (VeritySolidCore.Direct.StC.aliasFrom 0)
                                                        (VeritySolidCore.Direct.LC.cons
                                                          5
                                                          (VeritySolidCore.Direct.StC.storePath
                                                            0
                                                            (VeritySolidCore.Direct.ECert.cleanup
                                                              (VeritySolidCore.Direct.ECert.local 0))
                                                            (VeritySolidCore.Direct.SCert.mapping
                                                              0
                                                              (VeritySolidCore.Direct.SCert.member
                                                                (VeritySolidCore.Direct.SCert.root 0))
                                                              (VeritySolidCore.Direct.KCert.letLoc 1)))
                                                          (VeritySolidCore.Direct.LC.nil)))))))
                                              (VeritySolidCore.Direct.LC.nil))))))
                                    (VeritySolidCore.Direct.LC.nil)))))
                            (VeritySolidCore.Direct.LC.nil))))
                      (VeritySolidCore.Direct.LC.nil)))
                  (VeritySolidCore.Direct.LC.nil)))) }

#guard reprStr (genFn st (body "pairFlags") (coreFn "pairFlags")) == reprStr pairFlagsCert
#guard reprStr (genFn st (body "checkBound") (coreFn "checkBound")) == reprStr checkBoundCert
#guard reprStr (genFn st (body "guardActive") (coreFn "guardActive")) == reprStr guardActiveCert
#guard reprStr (genFn st (body "uncheckedWrite") (coreFn "uncheckedWrite")) == reprStr uncheckedWriteCert

theorem pairFlags_gen :
    chkFn st pairFlagsCert (body "pairFlags") (coreFn "pairFlags") = true := by
  decide +kernel
theorem checkBound_gen :
    chkFn st checkBoundCert (body "checkBound") (coreFn "checkBound") = true := by
  decide +kernel
theorem guardActive_gen :
    chkFn st guardActiveCert (body "guardActive") (coreFn "guardActive") = true := by
  decide +kernel
theorem uncheckedWrite_gen :
    chkFn st uncheckedWriteCert (body "uncheckedWrite") (coreFn "uncheckedWrite") = true := by
  decide +kernel

/-! ## End to end -/

theorem pairFlags_params :
    pairFlagsCert.params.map (fun l => (l.m, l.bits)) = [("id", 256)] := by
  decide +kernel
theorem pairFlags_assume : pairFlagsCert.assume.errors.isEmpty = true ∧
    pairFlagsCert.assume.events.isEmpty = true ∧
    pairFlagsCert.assume.imms.isEmpty = true ∧
    pairFlagsCert.assume.reverts = false := by
  decide +kernel

/-- **`pairFlags(id)`**, direct: both call `_getFlags(id)` and return the two packed `bool`
    members. -/
theorem paired_pairFlags_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {id : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hid : lookupValue bindings "id" = id) (hid' : id < 2 ^ 256)
    (hcd : world.calldata[0]? = some id)
    (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields pairedImp.model) pairedImp.model.errors
      pairedImp.model.events (body "pairFlags") core core.table (coreFn "pairFlags") world
      bindings bc imm ctx cs [Value.word id] :=
  directCert_sound (ws := [id]) pairFlags_gen hS hEnv hV0 hL
    (pairFlags_params ▸ ⟨hid, hid', trivial⟩)
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hcd)
    (fun _ => hK) (forall_mem_of_isEmpty pairFlags_assume.1)
    (fun h => absurd h (by rw [pairFlags_assume.2.2.2]; decide))
    (forall_mem_of_isEmpty pairFlags_assume.2.2.1)
    (forall_mem_of_isEmpty pairFlags_assume.2.1)

/-! ## Mutants (each rejected by the checker) -/

/-- Mutant 1: `pairFlags` swaps the two returned booleans. -/
def swappedFlags : List MStmt :=
  match (body "pairFlags").reverse with
  | .returnValues [a, b] :: rest => (rest.reverse) ++ [.returnValues [b, a]]
  | _ => body "pairFlags"

theorem mutant_swapped_flags_rejected :
    chkFn st pairFlagsCert swappedFlags (coreFn "pairFlags") = false := by
  decide +kernel

/-- Mutant 2: `checkBound` changes the bound from `100` to `101`. -/
def wrongBound : List MStmt :=
  (body "checkBound").map fun s => match s with
    | .letVar t (.lt a (.literal 100)) => .letVar t (.lt a (.literal 101))
    | _ => s

theorem mutant_wrong_bound_rejected :
    chkFn st checkBoundCert wrongBound (coreFn "checkBound") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Paired
