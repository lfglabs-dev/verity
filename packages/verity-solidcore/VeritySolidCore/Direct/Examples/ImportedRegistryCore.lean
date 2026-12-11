import VeritySolidCore.Direct.Examples.ImportedRegistrySurface

/-! SolidCore's lowering of the imported registry (`ImportedRegistrySurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedRegistryCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [{ name := "OWNER", ty := SolidCore.Solidity.Source.Ty.address }],
  eventDecls := [],
  errorDecls := [],
  functions := [{ name := "balanceOf",
                  selector? := some 911666882,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "who")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     128
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "isActive",
                  selector? := some 3132140547,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "who")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 0))
                                     (SolidCore.Solidity.Source.Expr.word 2)]]],
                  dispatchId? := none },
                { name := "myFlags",
                  selector? := some 2673417527,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ret__sender_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__sender_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__sender_0"]
                                       "__internal__sender()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__sender_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_2" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_2")
                                       (SolidCore.Solidity.Source.Expr.word 2))]]],
                  dispatchId? := none },
                { name := "isPaused",
                  selector? := some 2978463014,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__registry_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__registry_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__registry_0"]
                                    "__internal__registry()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__registry_0",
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
                                        16
                                        (SolidCore.Solidity.Source.Expr.index
                                          (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                          (SolidCore.Solidity.Source.Expr.word 2)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__isPaused_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__isPaused_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__isPaused_0"]
                                       "__internal__isPaused(uint16)#[SolidCore.Solidity.Ty.uint 16]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__isPaused_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "owner",
                  selector? := some 2376452955,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.immutable "OWNER"]]],
                  dispatchId? := none },
                { name := "low",
                  selector? := some 281577677,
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
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     64
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "x"))]]],
                  dispatchId? := none },
                { name := "__internal__registry()#[]",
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
                                  26289004572365118660516380589045018627094452896132487653544697805620742138368
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       32
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.struct
                                           [SolidCore.Solidity.Source.StorageLayout.struct
                                              [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                 0
                                                 8
                                                 false
                                                 (SolidCore.Solidity.Source.Ty.uint256),
                                               SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                 8
                                                 8
                                                 false
                                                 (SolidCore.Solidity.Source.Ty.uint256),
                                               SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                 16
                                                 1
                                                 false
                                                 (SolidCore.Solidity.Source.Ty.bool)],
                                            SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              0
                                              16
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256),
                                            SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              16
                                              2
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256),
                                            SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              18
                                              1
                                              false
                                              (SolidCore.Solidity.Source.Ty.bool)])),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       2
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256)])]],
                  dispatchId? := none },
                { name := "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.tuple
                                        [SolidCore.Solidity.Source.Ty.tuple
                                           [SolidCore.Solidity.Source.Ty.uint256,
                                            SolidCore.Solidity.Source.Ty.uint256,
                                            SolidCore.Solidity.Source.Ty.bool],
                                         SolidCore.Solidity.Source.Ty.uint256,
                                         SolidCore.Solidity.Source.Ty.uint256,
                                         SolidCore.Solidity.Source.Ty.bool],
                                isStorageRef := true }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAlias
                                     "_ret__registry_0"
                                     "__solidcore_uninitialized_storage_return",
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__registry_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__registry_0"]
                                       "__internal__registry()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__registry_0",
                                   SolidCore.Solidity.Source.Stmt.storageAliasAssignFromPath
                                     "_ret0"
                                     "_sol_hoist_0"
                                     [SolidCore.Solidity.Source.Expr.word 1,
                                      SolidCore.Solidity.Source.Expr.var "group",
                                      SolidCore.Solidity.Source.Expr.var "who"],
                                   SolidCore.Solidity.Source.Stmt.returnValues []]]],
                  dispatchId? := none },
                { name := "__internal__isPaused(uint16)#[SolidCore.Solidity.Ty.uint 16]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "config", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 16],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "config")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 16
                                 (SolidCore.Solidity.Source.Expr.var "config")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.ne)
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       16
                                       (SolidCore.Solidity.Source.Expr.binary
                                         (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           16
                                           (SolidCore.Solidity.Source.Expr.var "config"))
                                         (SolidCore.Solidity.Source.Expr.ternary
                                           (SolidCore.Solidity.Source.Expr.word 1)
                                           (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCast)
                                             16
                                             (SolidCore.Solidity.Source.Expr.word 1))
                                           (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCast)
                                             16
                                             (SolidCore.Solidity.Source.Expr.word 1)))))
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCast)
                                       16
                                       (SolidCore.Solidity.Source.Expr.word 0))]]],
                  dispatchId? := none },
                { name := "__internal__sender()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues [SolidCore.Solidity.Source.Expr.caller]]],
                  dispatchId? := none },
                { name := "__internal_balanceOf(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "who")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     128
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "__internal_isActive(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "who")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 0))
                                     (SolidCore.Solidity.Source.Expr.word 2)]]],
                  dispatchId? := none },
                { name := "__internal_myFlags(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "group", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "group")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "group")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "group"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ret__sender_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__sender_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__sender_0"]
                                       "__internal__sender()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__sender_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__account_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__account_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__account_0"]
                                    "__internal__account(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_2" "_ret__account_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_2")
                                       (SolidCore.Solidity.Source.Expr.word 2))]]],
                  dispatchId? := none },
                { name := "__internal_isPaused()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__registry_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__registry_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__registry_0"]
                                    "__internal__registry()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__registry_0",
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
                                        16
                                        (SolidCore.Solidity.Source.Expr.index
                                          (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                          (SolidCore.Solidity.Source.Expr.word 2)))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret__isPaused_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__isPaused_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__isPaused_0"]
                                       "__internal__isPaused(uint16)#[SolidCore.Solidity.Ty.uint 16]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__isPaused_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal_owner()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.immutable "OWNER"]]],
                  dispatchId? := none },
                { name := "__internal_low(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     64
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "x"))]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedRegistrySurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Registry" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedRegistryCore
