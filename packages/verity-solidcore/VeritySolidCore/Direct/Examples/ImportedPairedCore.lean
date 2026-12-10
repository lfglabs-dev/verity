import VeritySolidCore.Direct.Examples.ImportedPairedSurface

/-! SolidCore's lowering of the imported `Paired` contract (`ImportedPairedSurface`): the literal
was produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedPairedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [{ name := "OutOfRange",
                   selector := 2883961647,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "ModeLocked", selector := 4023453590, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Paired.OutOfRange",
                   selector := 2883961647,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Paired.ModeLocked",
                   selector := 4023453590,
                   fields := [SolidCore.Solidity.Source.Ty.uint256] }],
  functions := [{ name := "pairFlags",
                  selector? := some 888773433,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "lo", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false },
                              { name := "hi", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__getFlags_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__getFlags_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__getFlags_0", "_ret__getFlags_1"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__getFlags_0", "_ret__getFlags_1"]
                                       "__internal__getFlags(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.returnValues
                                     [SolidCore.Solidity.Source.Expr.var "_ret__getFlags_0",
                                      SolidCore.Solidity.Source.Expr.var "_ret__getFlags_1"]]]],
                  dispatchId? := none },
                { name := "checkBound",
                  selector? := some 2318221068,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.lt)
                                    (SolidCore.Solidity.Source.Expr.var "x")
                                    (SolidCore.Solidity.Source.Expr.word 100))
                                  "OutOfRange"
                                  [SolidCore.Solidity.Source.Expr.var "x",
                                   SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                     (SolidCore.Solidity.Source.Expr.var "x")
                                     (SolidCore.Solidity.Source.Expr.word 255)],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x")]]],
                  dispatchId? := none },
                { name := "guardActive",
                  selector? := some 3161497339,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__isLocked_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__isLocked_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__isLocked_0"]
                                       "__internal__isLocked()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__isLocked_0")],
                                SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.unary
                                    (SolidCore.Solidity.Source.UnaryOp.logicalNot)
                                    (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))
                                  "ModeLocked"
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                     (SolidCore.Solidity.Source.Expr.var "x")
                                     (SolidCore.Solidity.Source.Expr.word 255)],
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "x"))
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.revert
                                       "OutOfRange"
                                       [SolidCore.Solidity.Source.Expr.var "x",
                                        SolidCore.Solidity.Source.Expr.binary
                                          (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                          (SolidCore.Solidity.Source.Expr.var "x")
                                          (SolidCore.Solidity.Source.Expr.word 255)]])
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x")]]],
                  dispatchId? := none },
                { name := "uncheckedWrite",
                  selector? := some 3718167328,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "v", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "v")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "v")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.unchecked
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_ic_arg_0"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "id"))),
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_ic_arg_1"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "v"))),
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          []
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            []
                                            "__internal__setVal(uint256,uint256)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]"
                                            [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                             SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])]])]],
                  dispatchId? := none },
                { name := "__internal__store()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "$", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAliasAssignSlot
                                  "$"
                                  40898068642970516739887442516724989914331590891011675470357516491554312457472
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
                                         (SolidCore.Solidity.Source.Ty.uint256))])]],
                  dispatchId? := none },
                { name := "__internal__getFlags(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false },
                              { name := "b", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias "f" "",
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAlias
                                     "_ret__store_0"
                                     "__solidcore_uninitialized_storage_return",
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__store_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__store_0"]
                                       "__internal__store()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.storageAliasAssignFromPath
                                     "f"
                                     "_ret__store_0"
                                     [SolidCore.Solidity.Source.Expr.word 1, SolidCore.Solidity.Source.Expr.var "id"]],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "f")
                                     (SolidCore.Solidity.Source.Expr.word 0),
                                   SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "f")
                                     (SolidCore.Solidity.Source.Expr.word 1)]]],
                  dispatchId? := none },
                { name := "__internal_pairFlags(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "lo", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false },
                              { name := "hi", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__getFlags_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__getFlags_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__getFlags_0", "_ret__getFlags_1"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__getFlags_0", "_ret__getFlags_1"]
                                       "__internal__getFlags(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.returnValues
                                     [SolidCore.Solidity.Source.Expr.var "_ret__getFlags_0",
                                      SolidCore.Solidity.Source.Expr.var "_ret__getFlags_1"]]]],
                  dispatchId? := none },
                { name := "__internal_checkBound(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.lt)
                                    (SolidCore.Solidity.Source.Expr.var "x")
                                    (SolidCore.Solidity.Source.Expr.word 100))
                                  "OutOfRange"
                                  [SolidCore.Solidity.Source.Expr.var "x",
                                   SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                     (SolidCore.Solidity.Source.Expr.var "x")
                                     (SolidCore.Solidity.Source.Expr.word 255)],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x")]]],
                  dispatchId? := none },
                { name := "__internal__isLocked()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_2"
                                  (some (SolidCore.Solidity.Source.Expr.word 0)),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_1"
                                  (some (SolidCore.Solidity.Source.Expr.word 1)),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__store_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__store_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__store_0"]
                                    "__internal__store()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__store_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.ne)
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.binary
                                         (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           256
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                             (SolidCore.Solidity.Source.Expr.word 0)))
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           256
                                           (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"))))
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_2"))]]],
                  dispatchId? := none },
                { name := "__internal_guardActive(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__isLocked_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__isLocked_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__isLocked_0"]
                                       "__internal__isLocked()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__isLocked_0")],
                                SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.unary
                                    (SolidCore.Solidity.Source.UnaryOp.logicalNot)
                                    (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))
                                  "ModeLocked"
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                     (SolidCore.Solidity.Source.Expr.var "x")
                                     (SolidCore.Solidity.Source.Expr.word 255)],
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "x"))
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.revert
                                       "OutOfRange"
                                       [SolidCore.Solidity.Source.Expr.var "x",
                                        SolidCore.Solidity.Source.Expr.binary
                                          (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                          (SolidCore.Solidity.Source.Expr.var "x")
                                          (SolidCore.Solidity.Source.Expr.word 255)]])
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x")]]],
                  dispatchId? := none },
                { name := "__internal__setVal(uint256,uint256)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "v", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "v")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "v")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__store_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__store_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__store_0"]
                                    "__internal__store()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__store_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.index
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.word 2))
                                    (SolidCore.Solidity.Source.Expr.var "id"))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.var "v"))]],
                  dispatchId? := none },
                { name := "__internal_uncheckedWrite(uint256,uint256)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "v", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "v")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "v")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.unchecked
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_ic_arg_0"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "id"))),
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_ic_arg_1"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "v"))),
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          []
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            []
                                            "__internal__setVal(uint256,uint256)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]"
                                            [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                             SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])]])]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedPairedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Paired" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedPairedCore
