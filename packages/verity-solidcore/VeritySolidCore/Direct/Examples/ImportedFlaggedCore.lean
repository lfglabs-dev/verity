import VeritySolidCore.Direct.Examples.ImportedFlaggedSurface

/-! SolidCore's lowering of the imported enum-and-keys contract (`ImportedFlaggedSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedFlaggedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [{ name := "Missing", selector := 3714398761, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Flagged.Missing",
                   selector := 3714398761,
                   fields := [SolidCore.Solidity.Source.Ty.uint256] }],
  functions := [{ name := "hasFirst",
                  selector? := some 1839583441,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "group"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.enumFromUInt
                                        3
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.word 0)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__has_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__has_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__has_0"]
                                       "__internal__has(uint32,uint32,uint8)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__has_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"]]],
                  dispatchId? := none },
                { name := "hasFourth",
                  selector? := some 722624259,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "group"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.enumFromUInt
                                        3
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.word 3)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__has_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__has_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__has_0"]
                                       "__internal__has(uint32,uint32,uint8)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__has_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"]]],
                  dispatchId? := none },
                { name := "ownerOf",
                  selector? := some 1666326814,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__flagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__flagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__flagged_0"]
                                    "__internal__flagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__flagged_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "owner")
                                  (SolidCore.Solidity.Source.Expr.index
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.word 1))
                                    (SolidCore.Solidity.Source.Expr.var "id")),
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.var "owner")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revert
                                    "Missing"
                                    [SolidCore.Solidity.Source.Expr.var "id"])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal__flagged()#[]",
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
                                  41241944677023735287797283639147387116222407745022088903441837821904146021632
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.struct
                                         [SolidCore.Solidity.Source.StorageLayout.struct
                                            [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                               0
                                               20
                                               false
                                               (SolidCore.Solidity.Source.Ty.address),
                                             SolidCore.Solidity.Source.StorageLayout.packedScalar
                                               20
                                               1
                                               false
                                               (SolidCore.Solidity.Source.Ty.bool),
                                             SolidCore.Solidity.Source.StorageLayout.fixedArray
                                               4
                                               (SolidCore.Solidity.Source.StorageLayout.scalar
                                                 (SolidCore.Solidity.Source.Ty.uint256))],
                                          SolidCore.Solidity.Source.StorageLayout.mapping
                                            (SolidCore.Solidity.Source.Ty.uint256)
                                            (SolidCore.Solidity.Source.StorageLayout.scalar
                                              (SolidCore.Solidity.Source.Ty.uint256))]),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.address))])]],
                  dispatchId? := none },
                { name := "__internal__has(uint32,uint32,uint8)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "k", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.enum 3],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__flagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__flagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__flagged_0"]
                                    "__internal__flagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__flagged_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.index
                                          (SolidCore.Solidity.Source.Expr.index
                                            (SolidCore.Solidity.Source.Expr.index
                                              (SolidCore.Solidity.Source.Expr.index
                                                (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                                (SolidCore.Solidity.Source.Expr.word 0))
                                              (SolidCore.Solidity.Source.Expr.var "group"))
                                            (SolidCore.Solidity.Source.Expr.word 1))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            32
                                            (SolidCore.Solidity.Source.Expr.var "id"))))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "k")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_Bits_has_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_Bits_has_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_Bits_has_0"]
                                       "__internal___library_Bits_has(uint256,uint8)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_Bits_has_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal_hasFirst(uint32,uint32)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "group"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.enumFromUInt
                                        3
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.word 0)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__has_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__has_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__has_0"]
                                       "__internal__has(uint32,uint32,uint8)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__has_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"]]],
                  dispatchId? := none },
                { name := "__internal_hasFourth(uint32,uint32)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "group"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.enumFromUInt
                                        3
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.word 3)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__has_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__has_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__has_0"]
                                       "__internal__has(uint32,uint32,uint8)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__has_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"]]],
                  dispatchId? := none },
                { name := "__internal_ownerOf(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__flagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__flagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__flagged_0"]
                                    "__internal__flagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__flagged_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "owner")
                                  (SolidCore.Solidity.Source.Expr.index
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.word 1))
                                    (SolidCore.Solidity.Source.Expr.var "id")),
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.var "owner")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revert
                                    "Missing"
                                    [SolidCore.Solidity.Source.Expr.var "id"])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal___library_Bits_has(uint256,uint8)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.enum { segments := [\"Kind\"] } 3]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "word", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "k", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.enum 3],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "word")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "word")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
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
                                           (SolidCore.Solidity.Source.Expr.var "word"))
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           256
                                           (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCast)
                                             256
                                             (SolidCore.Solidity.Source.Expr.binary
                                               (SolidCore.Solidity.Source.BinaryOp.shl)
                                               (SolidCore.Solidity.Source.Expr.word 1)
                                               (SolidCore.Solidity.Source.Expr.castOp
                                                 (SolidCore.Solidity.Source.CastKind.uintCast)
                                                 8
                                                 (SolidCore.Solidity.Source.Expr.var "k")))))))
                                     (SolidCore.Solidity.Source.Expr.word 0)]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedFlaggedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Flagged" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedFlaggedCore
