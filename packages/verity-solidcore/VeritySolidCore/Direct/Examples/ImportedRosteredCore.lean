import VeritySolidCore.Direct.Examples.ImportedRosteredSurface

/-! SolidCore's lowering of the imported struct-member storage-argument contract (`ImportedRosteredSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedRosteredCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [],
  functions := [{ name := "isGlobal",
                  selector? := some 4021434876,
                  payable := false,
                  params := [{ name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__roster_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__roster_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__roster_0"]
                                    "__internal__roster()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__roster_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 0],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "isMember",
                  selector? := some 2507973920,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "id"))),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__group_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__group_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__group_0"]
                                    "__internal__group(uint32)#[SolidCore.Solidity.Ty.uint 32]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__group_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 2],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "isBanned",
                  selector? := some 4276729742,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "id"))),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__group_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__group_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__group_0"]
                                    "__internal__group(uint32)#[SolidCore.Solidity.Ty.uint 32]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__group_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 3],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal__roster()#[]",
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
                                  42714373568004528545506533724778091025674805154809918734819494880671424656896
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.struct
                                       [SolidCore.Solidity.Source.StorageLayout.fixedArray
                                          4
                                          (SolidCore.Solidity.Source.StorageLayout.scalar
                                            (SolidCore.Solidity.Source.Ty.uint256)),
                                        SolidCore.Solidity.Source.StorageLayout.mapping
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          (SolidCore.Solidity.Source.StorageLayout.scalar
                                            (SolidCore.Solidity.Source.Ty.uint256))],
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.struct
                                         [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                            0
                                            20
                                            false
                                            (SolidCore.Solidity.Source.Ty.address),
                                          SolidCore.Solidity.Source.StorageLayout.packedScalar
                                            20
                                            8
                                            false
                                            (SolidCore.Solidity.Source.Ty.uint256),
                                          SolidCore.Solidity.Source.StorageLayout.struct
                                            [SolidCore.Solidity.Source.StorageLayout.fixedArray
                                               4
                                               (SolidCore.Solidity.Source.StorageLayout.scalar
                                                 (SolidCore.Solidity.Source.Ty.uint256)),
                                             SolidCore.Solidity.Source.StorageLayout.mapping
                                               (SolidCore.Solidity.Source.Ty.uint256)
                                               (SolidCore.Solidity.Source.StorageLayout.scalar
                                                 (SolidCore.Solidity.Source.Ty.uint256))],
                                          SolidCore.Solidity.Source.StorageLayout.struct
                                            [SolidCore.Solidity.Source.StorageLayout.fixedArray
                                               4
                                               (SolidCore.Solidity.Source.StorageLayout.scalar
                                                 (SolidCore.Solidity.Source.Ty.uint256)),
                                             SolidCore.Solidity.Source.StorageLayout.mapping
                                               (SolidCore.Solidity.Source.Ty.uint256)
                                               (SolidCore.Solidity.Source.StorageLayout.scalar
                                                 (SolidCore.Solidity.Source.Ty.uint256))]])])]],
                  dispatchId? := none },
                { name := "__internal__group(uint32)#[SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAlias
                                     "_ret__roster_0"
                                     "__solidcore_uninitialized_storage_return",
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__roster_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__roster_0"]
                                       "__internal__roster()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__roster_0",
                                   SolidCore.Solidity.Source.Stmt.storageAliasAssignFromPath
                                     "_ret0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 1, SolidCore.Solidity.Source.Expr.var "id"],
                                   SolidCore.Solidity.Source.Stmt.returnValues []]]],
                  dispatchId? := none },
                { name := "__internal_isGlobal(uint32)#[SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__roster_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__roster_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__roster_0"]
                                    "__internal__roster()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__roster_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 0],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal_isMember(uint32,uint32)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "id"))),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__group_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__group_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__group_0"]
                                    "__internal__group(uint32)#[SolidCore.Solidity.Ty.uint 32]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__group_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 2],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal_isBanned(uint32,uint32)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "id"))),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__group_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__group_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__group_0"]
                                    "__internal__group(uint32)#[SolidCore.Solidity.Ty.uint 32]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__group_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 3],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        32
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_U32Set_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_U32Set_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_U32Set_contains_0"]
                                       "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_U32Set_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal___library_U32Set_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.uint 256) (some 4),\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "set", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true },
                             { name := "item", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "item")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "item")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.ne)
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.var "set")
                                           (SolidCore.Solidity.Source.Expr.word 1))
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           32
                                           (SolidCore.Solidity.Source.Expr.var "item"))))
                                     (SolidCore.Solidity.Source.Expr.word 0)]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedRosteredSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Rostered" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedRosteredCore
