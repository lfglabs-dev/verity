import VeritySolidCore.Direct.Examples.ImportedManagedSurface

/-! SolidCore's lowering of the imported OpenZeppelin 5 AccessManaged reproducer (`ImportedManagedSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedManagedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [{ name := "FreezeUpdated",
                   indexedCount := 0,
                   topic? := some 37426905886172232334887179758608779651334428485161397984213552909432995188348,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.bool, indexed := false }] },
                 { name := "QuotaUpdated",
                   indexedCount := 0,
                   topic? := some 55983619870644896564386558864360614854804135552488759625884092310427373903728,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "FlagUpdated",
                   indexedCount := 0,
                   topic? := some 50352462941967509192490021574581434495947037614003096949037059047964590626182,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.bool, indexed := false }] },
                 { name := "BucketStamped",
                   indexedCount := 0,
                   topic? := some 45865685959685852083883433885306642078905448179035230023863144210587722649091,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "BoundsUpdated",
                   indexedCount := 0,
                   topic? := some 26119353438426462821289890645077116778916357130578912389651367520888433521462,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Managed.FreezeUpdated",
                   indexedCount := 0,
                   topic? := some 37426905886172232334887179758608779651334428485161397984213552909432995188348,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.bool, indexed := false }] },
                 { name := "Managed.QuotaUpdated",
                   indexedCount := 0,
                   topic? := some 55983619870644896564386558864360614854804135552488759625884092310427373903728,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Managed.FlagUpdated",
                   indexedCount := 0,
                   topic? := some 50352462941967509192490021574581434495947037614003096949037059047964590626182,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.bool, indexed := false }] },
                 { name := "Managed.BucketStamped",
                   indexedCount := 0,
                   topic? := some 45865685959685852083883433885306642078905448179035230023863144210587722649091,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Managed.BoundsUpdated",
                   indexedCount := 0,
                   topic? := some 26119353438426462821289890645077116778916357130578912389651367520888433521462,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] }],
  errorDecls := [{ name := "AccessManagedUnauthorized",
                   selector := 109881816,
                   fields := [SolidCore.Solidity.Source.Ty.address] },
                 { name := "InvalidBounds",
                   selector := 3315298566,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Managed.AccessManagedUnauthorized",
                   selector := 109881816,
                   fields := [SolidCore.Solidity.Source.Ty.address] },
                 { name := "Managed.InvalidBounds",
                   selector := 3315298566,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] }],
  functions := [{ name := "authority",
                  selector? := some 3212714319,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__getAccessManagedStorage_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__getAccessManagedStorage_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__getAccessManagedStorage_0"]
                                    "__internal__getAccessManagedStorage()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "$")
                                     (SolidCore.Solidity.Source.Expr.word 0)]]],
                  dispatchId? := none },
                { name := "setFrozen",
                  selector? := some 2123574578,
                  payable := false,
                  params := [{ name := "frozen_", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 2))
                                          (SolidCore.Solidity.Source.Expr.var "frozen_"),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "FreezeUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "frozen_"]])]]],
                  dispatchId? := none },
                { name := "setQuota",
                  selector? := some 2723666830,
                  payable := false,
                  params := [{ name := "newQuota", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newQuota")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "newQuota")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "newQuota")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "newQuota"]])]]],
                  dispatchId? := none },
                { name := "setCap",
                  selector? := some 2529514238,
                  payable := false,
                  params := [{ name := "newCap", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newCap")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "newCap")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 1))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            64
                                            (SolidCore.Solidity.Source.Expr.var "newCap"))])]]],
                  dispatchId? := none },
                { name := "setFlag",
                  selector? := some 3828167715,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "flag", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "allowed", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 8,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "flag")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 8
                                 (SolidCore.Solidity.Source.Expr.var "flag")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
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
                                                (SolidCore.Solidity.Source.Expr.var "id"))),
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.uint256)
                                             "_ic_arg_2"
                                             (some (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                8
                                                (SolidCore.Solidity.Source.Expr.var "flag"))),
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.bool)
                                             "_ic_arg_3"
                                             (some (SolidCore.Solidity.Source.Expr.var "allowed")),
                                           SolidCore.Solidity.Source.Stmt.captureReturn
                                             []
                                             (SolidCore.Solidity.Source.Stmt.internalCall
                                               []
                                               "__internal___library_FlagLib_setBit(?)#[SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256),\n SolidCore.Solidity.Ty.uint 32,\n SolidCore.Solidity.Ty.uint 8,\n SolidCore.Solidity.Ty.bool]"
                                               [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_2",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_3"])],
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "FlagUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "id",
                                           SolidCore.Solidity.Source.Expr.var "flag",
                                           SolidCore.Solidity.Source.Expr.var "allowed"]])]]],
                  dispatchId? := none },
                { name := "bumpQuota",
                  selector? := some 4171409576,
                  payable := false,
                  params := [{ name := "delta", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "delta")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "delta")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "next"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.castOp
                                               (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                               256
                                               (SolidCore.Solidity.Source.Expr.binary
                                                 (SolidCore.Solidity.Source.BinaryOp.add)
                                                 (SolidCore.Solidity.Source.Expr.castOp
                                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                   256
                                                   (SolidCore.Solidity.Source.Expr.index
                                                     (SolidCore.Solidity.Source.Expr.var "s")
                                                     (SolidCore.Solidity.Source.Expr.word 0)))
                                                 (SolidCore.Solidity.Source.Expr.castOp
                                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                   256
                                                   (SolidCore.Solidity.Source.Expr.var "delta")))))),
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "next")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "next"],
                                        SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "next")]])]]],
                  dispatchId? := none },
                { name := "swapQuota",
                  selector? := some 55551408,
                  payable := false,
                  params := [{ name := "newQuota", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "prev", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newQuota")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "newQuota")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["prev"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.var "prev")
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.index
                                              (SolidCore.Solidity.Source.Expr.var "s")
                                              (SolidCore.Solidity.Source.Expr.word 0))),
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "newQuota")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "newQuota"]])]]],
                  dispatchId? := none },
                { name := "stampBucket",
                  selector? := some 2056975448,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "available",
                               ty := SolidCore.Solidity.Source.Ty.uint256,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 104],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "available")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 104
                                 (SolidCore.Solidity.Source.Expr.var "available")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.block
                                          [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                             "_ic_arg_0"
                                             "_sol_hoist_0"
                                             [SolidCore.Solidity.Source.Expr.word 4,
                                              SolidCore.Solidity.Source.Expr.var "id",
                                              SolidCore.Solidity.Source.Expr.word 1],
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.uint256)
                                             "_ic_arg_1"
                                             (some (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                104
                                                (SolidCore.Solidity.Source.Expr.var "available"))),
                                           SolidCore.Solidity.Source.Stmt.captureReturn
                                             []
                                             (SolidCore.Solidity.Source.Stmt.internalCall
                                               []
                                               "__internal___library_BucketLib_setAvailable((uint104,uint32),uint104)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Bucket\"] }\n   [SolidCore.Solidity.Ty.uint 104, SolidCore.Solidity.Ty.uint 32],\n SolidCore.Solidity.Ty.uint 104]"
                                               [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "BucketStamped"
                                          [SolidCore.Solidity.Source.Expr.var "id",
                                           SolidCore.Solidity.Source.Expr.var "available"]])]]],
                  dispatchId? := none },
                { name := "setBounds",
                  selector? := some 2051764296,
                  payable := false,
                  params := [{ name := "lo", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "hi", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 16,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 16],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "lo")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 16
                                 (SolidCore.Solidity.Source.Expr.var "lo")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "hi")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 16
                                 (SolidCore.Solidity.Source.Expr.var "hi")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.requireCustom
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.boolAnd)
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.ne)
                                              (SolidCore.Solidity.Source.Expr.var "lo")
                                              (SolidCore.Solidity.Source.Expr.word 0))
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.le)
                                              (SolidCore.Solidity.Source.Expr.var "lo")
                                              (SolidCore.Solidity.Source.Expr.var "hi")))
                                          "InvalidBounds"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"],
                                        SolidCore.Solidity.Source.Stmt.requireCustom
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.le)
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.mul)
                                              (SolidCore.Solidity.Source.Expr.binary
                                                (SolidCore.Solidity.Source.BinaryOp.add)
                                                (SolidCore.Solidity.Source.Expr.word 10000)
                                                (SolidCore.Solidity.Source.Expr.var "hi"))
                                              (SolidCore.Solidity.Source.Expr.var "lo"))
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.mul)
                                              (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCast)
                                                256
                                                (SolidCore.Solidity.Source.Expr.var "hi"))
                                              (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCast)
                                                256
                                                (SolidCore.Solidity.Source.Expr.var "hi"))))
                                          "InvalidBounds"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"],
                                        SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "hi")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "BoundsUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"]])]]],
                  dispatchId? := none },
                { name := "adjustLedger",
                  selector? := some 1826293513,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "addAmt", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "subAmt", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "addAmt")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "addAmt")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "subAmt")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "subAmt")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.unchecked
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.exprStmt
                                       (SolidCore.Solidity.Source.Expr.assignment
                                         (some (SolidCore.Solidity.Source.BinaryOp.add))
                                         (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "s")
                                             (SolidCore.Solidity.Source.Expr.word 5))
                                           (SolidCore.Solidity.Source.Expr.var "id"))
                                         (SolidCore.Solidity.Source.Expr.var "addAmt")),
                                     SolidCore.Solidity.Source.Stmt.exprStmt
                                       (SolidCore.Solidity.Source.Expr.assignment
                                         (some (SolidCore.Solidity.Source.BinaryOp.sub))
                                         (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "s")
                                             (SolidCore.Solidity.Source.Expr.word 5))
                                           (SolidCore.Solidity.Source.Expr.var "id"))
                                         (SolidCore.Solidity.Source.Expr.var "subAmt"))])]],
                  dispatchId? := none },
                { name := "quota",
                  selector? := some 3468560841,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 0))]]],
                  dispatchId? := none },
                { name := "paused",
                  selector? := some 1553423035,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.word 2)]]],
                  dispatchId? := none },
                { name := "flagBits",
                  selector? := some 3948664846,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                         (SolidCore.Solidity.Source.Expr.word 3))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "id")))]]],
                  dispatchId? := none },
                { name := "bucketInfo",
                  selector? := some 1924361401,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                              { name := "_ret1", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias "b" "",
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAlias
                                     "_ret__vault_0"
                                     "__solidcore_uninitialized_storage_return",
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__vault_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__vault_0"]
                                       "__internal__vault()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.storageAliasAssignFromPath
                                     "b"
                                     "_ret__vault_0"
                                     [SolidCore.Solidity.Source.Expr.word 4,
                                      SolidCore.Solidity.Source.Expr.var "id",
                                      SolidCore.Solidity.Source.Expr.word 1]],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     104
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "b")
                                       (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "b")
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "ledgerOf",
                  selector? := some 2455016764,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                         (SolidCore.Solidity.Source.Expr.word 5))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "id")))]]],
                  dispatchId? := none },
                { name := "balanceVia",
                  selector? := some 2391087232,
                  payable := false,
                  params := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.tryExternalCall
                                  (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall)
                                  (SolidCore.Solidity.Source.Expr.var "token")
                                  (SolidCore.Solidity.Source.Expr.encode
                                    (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                    (some (SolidCore.Solidity.Source.Expr.word 1889567281))
                                    []
                                    [SolidCore.Solidity.Source.Ty.address]
                                    [SolidCore.Solidity.Source.Expr.self])
                                  (SolidCore.Solidity.Source.Expr.word 0)
                                  none
                                  false
                                  false
                                  [{ name := "__ext0",
                                     ty := SolidCore.Solidity.Source.Ty.uint256,
                                     isStorageRef := false }]
                                  [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                  (SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                  [],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")]]],
                  dispatchId? := none },
                { name := "syncQuotaFrom",
                  selector? := some 1204469476,
                  payable := false,
                  params := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_sol_hoist_0"
                                          none,
                                        SolidCore.Solidity.Source.Stmt.tryExternalCall
                                          (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall)
                                          (SolidCore.Solidity.Source.Expr.var "token")
                                          (SolidCore.Solidity.Source.Expr.encode
                                            (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                            (some (SolidCore.Solidity.Source.Expr.word 1889567281))
                                            []
                                            [SolidCore.Solidity.Source.Ty.address]
                                            [SolidCore.Solidity.Source.Expr.self])
                                          (SolidCore.Solidity.Source.Expr.word 0)
                                          none
                                          false
                                          false
                                          [{ name := "__ext0",
                                             ty := SolidCore.Solidity.Source.Ty.uint256,
                                             isStorageRef := false }]
                                          [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                          (SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                          [],
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "bal"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                        SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "bal")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "bal"]])]]],
                  dispatchId? := none },
                { name := "__internal__getAccessManagedStorage()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "$",
                                ty := SolidCore.Solidity.Source.Ty.tuple
                                        [SolidCore.Solidity.Source.Ty.address, SolidCore.Solidity.Source.Ty.bool],
                                isStorageRef := true }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAliasAssignSlot
                                  "$"
                                  109953455752606422573437920188507504950042604195039080537717645949022044948992
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       20
                                       false
                                       (SolidCore.Solidity.Source.Ty.address),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       20
                                       1
                                       false
                                       (SolidCore.Solidity.Source.Ty.bool)])]],
                  dispatchId? := none },
                { name := "__internal__msgSender()#[]",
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
                { name := "__internal__msgData()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.bytesCalldata,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues [SolidCore.Solidity.Source.Expr.calldata]]],
                  dispatchId? := none },
                { name := "__internal_authority()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__getAccessManagedStorage_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__getAccessManagedStorage_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__getAccessManagedStorage_0"]
                                    "__internal__getAccessManagedStorage()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "$")
                                     (SolidCore.Solidity.Source.Expr.word 0)]]],
                  dispatchId? := none },
                { name := "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "caller", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "data",
                               ty := SolidCore.Solidity.Source.Ty.bytesCalldata,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__getAccessManagedStorage_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__getAccessManagedStorage_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__getAccessManagedStorage_0"]
                                    "__internal__getAccessManagedStorage()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ret_authority_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret_authority_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret_authority_0"]
                                       "__internal_authority()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret_authority_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "immediate"
                                  none,
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "delay"
                                  none,
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_0"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_1"
                                  (some (SolidCore.Solidity.Source.Expr.var "caller")),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
                                  "_ic_arg_2"
                                  (some (SolidCore.Solidity.Source.Expr.self)),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 4)
                                  "_ic_arg_3"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.fixedBytesFromBytes)
                                     4
                                     (SolidCore.Solidity.Source.Expr.slice
                                       (SolidCore.Solidity.Source.Expr.var "data")
                                       (some (SolidCore.Solidity.Source.Expr.word 0))
                                       (some (SolidCore.Solidity.Source.Expr.word 4))))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_ret___library_AuthorityUtils_canCallWithDelay_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_ret___library_AuthorityUtils_canCallWithDelay_1"
                                  none,
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret___library_AuthorityUtils_canCallWithDelay_0",
                                   "_ret___library_AuthorityUtils_canCallWithDelay_1"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret___library_AuthorityUtils_canCallWithDelay_0",
                                     "_ret___library_AuthorityUtils_canCallWithDelay_1"]
                                    "__internal___library_AuthorityUtils_canCallWithDelay(address,address,address,bytes4)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.bytesN 4]"
                                    [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_2",
                                     SolidCore.Solidity.Source.Expr.var "_ic_arg_3"]),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "immediate")
                                  (SolidCore.Solidity.Source.Expr.var
                                    "_ret___library_AuthorityUtils_canCallWithDelay_0"),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "delay")
                                  (SolidCore.Solidity.Source.Expr.var
                                    "_ret___library_AuthorityUtils_canCallWithDelay_1"),
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.unary
                                    (SolidCore.Solidity.Source.UnaryOp.logicalNot)
                                    (SolidCore.Solidity.Source.Expr.var "immediate"))
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.ifElse
                                       (SolidCore.Solidity.Source.Expr.binary
                                         (SolidCore.Solidity.Source.BinaryOp.gt)
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                           32
                                           (SolidCore.Solidity.Source.Expr.var "delay"))
                                         (SolidCore.Solidity.Source.Expr.castOp
                                           (SolidCore.Solidity.Source.CastKind.uintCast)
                                           32
                                           (SolidCore.Solidity.Source.Expr.word 0)))
                                       (SolidCore.Solidity.Source.Stmt.block
                                         [SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.index
                                              (SolidCore.Solidity.Source.LValue.var "$")
                                              (SolidCore.Solidity.Source.Expr.word 1))
                                            (SolidCore.Solidity.Source.Expr.word 1),
                                          SolidCore.Solidity.Source.Stmt.varDecl
                                            (SolidCore.Solidity.Source.Ty.address)
                                            "_sol_hoist_0"
                                            none,
                                          SolidCore.Solidity.Source.Stmt.block
                                            [SolidCore.Solidity.Source.Stmt.varDecl
                                               (SolidCore.Solidity.Source.Ty.address)
                                               "_ret_authority_0"
                                               none,
                                             SolidCore.Solidity.Source.Stmt.captureReturn
                                               ["_ret_authority_0"]
                                               (SolidCore.Solidity.Source.Stmt.internalCall
                                                 ["_ret_authority_0"]
                                                 "__internal_authority()#[]"
                                                 []),
                                             SolidCore.Solidity.Source.Stmt.assign
                                               (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                               (SolidCore.Solidity.Source.Expr.var "_ret_authority_0")],
                                          SolidCore.Solidity.Source.Stmt.tryExternalCall
                                            (SolidCore.Solidity.Shared.Call.ExternalCallKind.call)
                                            (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.encode
                                              (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                              (some (SolidCore.Solidity.Source.Expr.word 2496124910))
                                              []
                                              [SolidCore.Solidity.Source.Ty.address,
                                               SolidCore.Solidity.Source.Ty.bytesCalldata]
                                              [SolidCore.Solidity.Source.Expr.var "caller",
                                               SolidCore.Solidity.Source.Expr.var "data"])
                                            (SolidCore.Solidity.Source.Expr.word 0)
                                            none
                                            false
                                            true
                                            []
                                            []
                                            (SolidCore.Solidity.Source.Stmt.skip)
                                            [],
                                          SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.index
                                              (SolidCore.Solidity.Source.LValue.var "$")
                                              (SolidCore.Solidity.Source.Expr.word 1))
                                            (SolidCore.Solidity.Source.Expr.word 0)])
                                       (SolidCore.Solidity.Source.Stmt.block
                                         [SolidCore.Solidity.Source.Stmt.revert
                                            "AccessManagedUnauthorized"
                                            [SolidCore.Solidity.Source.Expr.var "caller"]])])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal__vault()#[]",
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
                                  52108891010570647387661876964057516489835861081681197240275282102220634903552
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       32
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       8
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       8
                                       1
                                       false
                                       (SolidCore.Solidity.Source.Ty.bool),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.uint256)),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.struct
                                         [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                            0
                                            32
                                            false
                                            (SolidCore.Solidity.Source.Ty.uint256),
                                          SolidCore.Solidity.Source.StorageLayout.struct
                                            [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                               0
                                               13
                                               false
                                               (SolidCore.Solidity.Source.Ty.uint256),
                                             SolidCore.Solidity.Source.StorageLayout.packedScalar
                                               13
                                               4
                                               false
                                               (SolidCore.Solidity.Source.Ty.uint256)]]),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.uint256))])]],
                  dispatchId? := none },
                { name := "__internal_setFrozen(bool)#[SolidCore.Solidity.Ty.bool]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "frozen_", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 2))
                                          (SolidCore.Solidity.Source.Expr.var "frozen_"),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "FreezeUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "frozen_"]])]]],
                  dispatchId? := none },
                { name := "__internal_setQuota(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "newQuota", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newQuota")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "newQuota")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "newQuota")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "newQuota"]])]]],
                  dispatchId? := none },
                { name := "__internal_setCap(uint64)#[SolidCore.Solidity.Ty.uint 64]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "newCap", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newCap")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "newCap")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 1))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            64
                                            (SolidCore.Solidity.Source.Expr.var "newCap"))])]]],
                  dispatchId? := none },
                { name := "__internal_setFlag(uint32,uint8,bool)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 8, SolidCore.Solidity.Ty.bool]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "flag", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "allowed", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 8,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "flag")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 8
                                 (SolidCore.Solidity.Source.Expr.var "flag")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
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
                                                (SolidCore.Solidity.Source.Expr.var "id"))),
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.uint256)
                                             "_ic_arg_2"
                                             (some (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                8
                                                (SolidCore.Solidity.Source.Expr.var "flag"))),
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.bool)
                                             "_ic_arg_3"
                                             (some (SolidCore.Solidity.Source.Expr.var "allowed")),
                                           SolidCore.Solidity.Source.Stmt.captureReturn
                                             []
                                             (SolidCore.Solidity.Source.Stmt.internalCall
                                               []
                                               "__internal___library_FlagLib_setBit(?)#[SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256),\n SolidCore.Solidity.Ty.uint 32,\n SolidCore.Solidity.Ty.uint 8,\n SolidCore.Solidity.Ty.bool]"
                                               [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_2",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_3"])],
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "FlagUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "id",
                                           SolidCore.Solidity.Source.Expr.var "flag",
                                           SolidCore.Solidity.Source.Expr.var "allowed"]])]]],
                  dispatchId? := none },
                { name := "__internal_bumpQuota(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "delta", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "delta")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "delta")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "next"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.castOp
                                               (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                               256
                                               (SolidCore.Solidity.Source.Expr.binary
                                                 (SolidCore.Solidity.Source.BinaryOp.add)
                                                 (SolidCore.Solidity.Source.Expr.castOp
                                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                   256
                                                   (SolidCore.Solidity.Source.Expr.index
                                                     (SolidCore.Solidity.Source.Expr.var "s")
                                                     (SolidCore.Solidity.Source.Expr.word 0)))
                                                 (SolidCore.Solidity.Source.Expr.castOp
                                                   (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                   256
                                                   (SolidCore.Solidity.Source.Expr.var "delta")))))),
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "next")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "next"],
                                        SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "next")]])]]],
                  dispatchId? := none },
                { name := "__internal_swapQuota(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "newQuota", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "prev", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "newQuota")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "newQuota")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["prev"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.var "prev")
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.index
                                              (SolidCore.Solidity.Source.Expr.var "s")
                                              (SolidCore.Solidity.Source.Expr.word 0))),
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "newQuota")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "newQuota"]])]]],
                  dispatchId? := none },
                { name := "__internal_stampBucket(uint32,uint104)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 104]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "available",
                               ty := SolidCore.Solidity.Source.Ty.uint256,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 104],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "available")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 104
                                 (SolidCore.Solidity.Source.Expr.var "available")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.block
                                          [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                             "_ic_arg_0"
                                             "_sol_hoist_0"
                                             [SolidCore.Solidity.Source.Expr.word 4,
                                              SolidCore.Solidity.Source.Expr.var "id",
                                              SolidCore.Solidity.Source.Expr.word 1],
                                           SolidCore.Solidity.Source.Stmt.varDecl
                                             (SolidCore.Solidity.Source.Ty.uint256)
                                             "_ic_arg_1"
                                             (some (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                104
                                                (SolidCore.Solidity.Source.Expr.var "available"))),
                                           SolidCore.Solidity.Source.Stmt.captureReturn
                                             []
                                             (SolidCore.Solidity.Source.Stmt.internalCall
                                               []
                                               "__internal___library_BucketLib_setAvailable((uint104,uint32),uint104)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Bucket\"] }\n   [SolidCore.Solidity.Ty.uint 104, SolidCore.Solidity.Ty.uint 32],\n SolidCore.Solidity.Ty.uint 104]"
                                               [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                                SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "BucketStamped"
                                          [SolidCore.Solidity.Source.Expr.var "id",
                                           SolidCore.Solidity.Source.Expr.var "available"]])]]],
                  dispatchId? := none },
                { name := "__internal_setBounds(uint16,uint16)#[SolidCore.Solidity.Ty.uint 16, SolidCore.Solidity.Ty.uint 16]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "lo", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "hi", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 16,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 16],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "lo")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 16
                                 (SolidCore.Solidity.Source.Expr.var "lo")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "hi")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 16
                                 (SolidCore.Solidity.Source.Expr.var "hi")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.requireCustom
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.boolAnd)
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.ne)
                                              (SolidCore.Solidity.Source.Expr.var "lo")
                                              (SolidCore.Solidity.Source.Expr.word 0))
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.le)
                                              (SolidCore.Solidity.Source.Expr.var "lo")
                                              (SolidCore.Solidity.Source.Expr.var "hi")))
                                          "InvalidBounds"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"],
                                        SolidCore.Solidity.Source.Stmt.requireCustom
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.le)
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.mul)
                                              (SolidCore.Solidity.Source.Expr.binary
                                                (SolidCore.Solidity.Source.BinaryOp.add)
                                                (SolidCore.Solidity.Source.Expr.word 10000)
                                                (SolidCore.Solidity.Source.Expr.var "hi"))
                                              (SolidCore.Solidity.Source.Expr.var "lo"))
                                            (SolidCore.Solidity.Source.Expr.binary
                                              (SolidCore.Solidity.Source.BinaryOp.mul)
                                              (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCast)
                                                256
                                                (SolidCore.Solidity.Source.Expr.var "hi"))
                                              (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCast)
                                                256
                                                (SolidCore.Solidity.Source.Expr.var "hi"))))
                                          "InvalidBounds"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"],
                                        SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "hi")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "BoundsUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "lo",
                                           SolidCore.Solidity.Source.Expr.var "hi"]])]]],
                  dispatchId? := none },
                { name := "__internal_adjustLedger(uint32,uint256,uint256)#[SolidCore.Solidity.Ty.uint 32, SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "addAmt", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "subAmt", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "addAmt")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "addAmt")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "subAmt")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "subAmt")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.unchecked
                                  (SolidCore.Solidity.Source.Stmt.block
                                    [SolidCore.Solidity.Source.Stmt.exprStmt
                                       (SolidCore.Solidity.Source.Expr.assignment
                                         (some (SolidCore.Solidity.Source.BinaryOp.add))
                                         (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "s")
                                             (SolidCore.Solidity.Source.Expr.word 5))
                                           (SolidCore.Solidity.Source.Expr.var "id"))
                                         (SolidCore.Solidity.Source.Expr.var "addAmt")),
                                     SolidCore.Solidity.Source.Stmt.exprStmt
                                       (SolidCore.Solidity.Source.Expr.assignment
                                         (some (SolidCore.Solidity.Source.BinaryOp.sub))
                                         (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "s")
                                             (SolidCore.Solidity.Source.Expr.word 5))
                                           (SolidCore.Solidity.Source.Expr.var "id"))
                                         (SolidCore.Solidity.Source.Expr.var "subAmt"))])]],
                  dispatchId? := none },
                { name := "__internal_quota()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 0))]]],
                  dispatchId? := none },
                { name := "__internal_paused()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.word 2)]]],
                  dispatchId? := none },
                { name := "__internal_flagBits(uint32)#[SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                         (SolidCore.Solidity.Source.Expr.word 3))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "id")))]]],
                  dispatchId? := none },
                { name := "__internal_bucketInfo(uint32)#[SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                              { name := "_ret1", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias "b" "",
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAlias
                                     "_ret__vault_0"
                                     "__solidcore_uninitialized_storage_return",
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__vault_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__vault_0"]
                                       "__internal__vault()#[]"
                                       []),
                                   SolidCore.Solidity.Source.Stmt.storageAliasAssignFromPath
                                     "b"
                                     "_ret__vault_0"
                                     [SolidCore.Solidity.Source.Expr.word 4,
                                      SolidCore.Solidity.Source.Expr.var "id",
                                      SolidCore.Solidity.Source.Expr.word 1]],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     104
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "b")
                                       (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "b")
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "__internal_ledgerOf(uint32)#[SolidCore.Solidity.Ty.uint 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 32],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__vault_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__vault_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__vault_0"]
                                    "__internal__vault()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                         (SolidCore.Solidity.Source.Expr.word 5))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "id")))]]],
                  dispatchId? := none },
                { name := "__internal_balanceVia(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.tryExternalCall
                                  (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall)
                                  (SolidCore.Solidity.Source.Expr.var "token")
                                  (SolidCore.Solidity.Source.Expr.encode
                                    (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                    (some (SolidCore.Solidity.Source.Expr.word 1889567281))
                                    []
                                    [SolidCore.Solidity.Source.Ty.address]
                                    [SolidCore.Solidity.Source.Expr.self])
                                  (SolidCore.Solidity.Source.Expr.word 0)
                                  none
                                  false
                                  false
                                  [{ name := "__ext0",
                                     ty := SolidCore.Solidity.Source.Ty.uint256,
                                     isStorageRef := false }]
                                  [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                  (SolidCore.Solidity.Source.Stmt.assign
                                    (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                  [],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")]]],
                  dispatchId? := none },
                { name := "__internal_syncQuotaFrom(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_sol_hoist_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ret__msgSender_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgSender_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgSender_0"]
                                          "__internal__msgSender()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgSender_0")],
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "_sol_hoist_1"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ret__msgData_0"
                                        none,
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        ["_ret__msgData_0"]
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          ["_ret__msgData_0"]
                                          "__internal__msgData()#[]"
                                          []),
                                      SolidCore.Solidity.Source.Stmt.assign
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                        (SolidCore.Solidity.Source.Expr.var "_ret__msgData_0")],
                                   SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.address)
                                        "_ic_arg_0"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
                                      SolidCore.Solidity.Source.Stmt.varDecl
                                        (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                        "_ic_arg_1"
                                        (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1")),
                                      SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
                                          [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                           SolidCore.Solidity.Source.Expr.var "_ic_arg_1"])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "_sol_hoist_0"
                                          none,
                                        SolidCore.Solidity.Source.Stmt.tryExternalCall
                                          (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall)
                                          (SolidCore.Solidity.Source.Expr.var "token")
                                          (SolidCore.Solidity.Source.Expr.encode
                                            (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                            (some (SolidCore.Solidity.Source.Expr.word 1889567281))
                                            []
                                            [SolidCore.Solidity.Source.Ty.address]
                                            [SolidCore.Solidity.Source.Expr.self])
                                          (SolidCore.Solidity.Source.Expr.word 0)
                                          none
                                          false
                                          false
                                          [{ name := "__ext0",
                                             ty := SolidCore.Solidity.Source.Ty.uint256,
                                             isStorageRef := false }]
                                          [SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                          (SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.var "__ext0")))
                                          [],
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "bal"
                                          (some (SolidCore.Solidity.Source.Expr.castOp
                                             (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                             256
                                             (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                        SolidCore.Solidity.Source.Stmt.storageAlias
                                          "_ret__vault_0"
                                          "__solidcore_uninitialized_storage_return",
                                        SolidCore.Solidity.Source.Stmt.captureReturn
                                          ["_ret__vault_0"]
                                          (SolidCore.Solidity.Source.Stmt.internalCall
                                            ["_ret__vault_0"]
                                            "__internal__vault()#[]"
                                            []),
                                        SolidCore.Solidity.Source.Stmt.storageAliasFrom "s" "_ret__vault_0",
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.index
                                            (SolidCore.Solidity.Source.LValue.var "s")
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                            256
                                            (SolidCore.Solidity.Source.Expr.var "bal")),
                                        SolidCore.Solidity.Source.Stmt.emitEvent
                                          "QuotaUpdated"
                                          [SolidCore.Solidity.Source.Expr.var "bal"]])]]],
                  dispatchId? := none },
                { name := "__internal___library_AuthorityUtils_canCallWithDelay(address,address,address,bytes4)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.bytesN 4]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "authority", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "caller", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "target", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "selector",
                               ty := SolidCore.Solidity.Source.Ty.fixedBytes 4,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "immediate", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false },
                              { name := "delay", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                  (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                  "data"
                                  (some (SolidCore.Solidity.Source.Expr.encode
                                     (SolidCore.Solidity.Source.EncodeKind.withSelector)
                                     (some (SolidCore.Solidity.Source.Expr.word 3070268947))
                                     []
                                     [SolidCore.Solidity.Source.Ty.address,
                                      SolidCore.Solidity.Source.Ty.address,
                                      SolidCore.Solidity.Source.Ty.fixedBytes 4]
                                     [SolidCore.Solidity.Source.Expr.var "caller",
                                      SolidCore.Solidity.Source.Expr.var "target",
                                      SolidCore.Solidity.Source.Expr.var "selector"])),
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "__solidcore_yul_ok"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.memoryVarDecl
                                     (SolidCore.Solidity.Source.Ty.bytesCalldata)
                                     "__solidcore_yul_ret"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.tuple
                                       [SolidCore.Solidity.Source.Ty.bool, SolidCore.Solidity.Source.Ty.bytesCalldata])
                                     "__solidcore_low_level_return"
                                     (some (SolidCore.Solidity.Source.Expr.lowLevelCall
                                        (SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall)
                                        (SolidCore.Solidity.Source.Expr.var "authority")
                                        (SolidCore.Solidity.Source.Expr.var "data")
                                        (SolidCore.Solidity.Source.Expr.word 0)
                                        none
                                        false)),
                                   SolidCore.Solidity.Source.Stmt.assignTuple
                                     [some (SolidCore.Solidity.Source.LValue.var "__solidcore_yul_ok"),
                                      some (SolidCore.Solidity.Source.LValue.var "__solidcore_yul_ret")]
                                     (SolidCore.Solidity.Source.Expr.var "__solidcore_low_level_return"),
                                   SolidCore.Solidity.Source.Stmt.ifElse
                                     (SolidCore.Solidity.Source.Expr.var "__solidcore_yul_ok")
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "__solidcore_yul_w0"
                                          none,
                                        SolidCore.Solidity.Source.Stmt.varDecl
                                          (SolidCore.Solidity.Source.Ty.uint256)
                                          "__solidcore_yul_w1"
                                          none,
                                        SolidCore.Solidity.Source.Stmt.assignTuple
                                          [some (SolidCore.Solidity.Source.LValue.var "__solidcore_yul_w0"),
                                           some (SolidCore.Solidity.Source.LValue.var "__solidcore_yul_w1")]
                                          (SolidCore.Solidity.Source.Expr.abiDecode
                                            [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256]
                                            [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                             SolidCore.Solidity.Source.AbiCleanup.uint 256]
                                            (SolidCore.Solidity.Source.Expr.encode
                                              (SolidCore.Solidity.Source.EncodeKind.packed)
                                              none
                                              [0, 0]
                                              [SolidCore.Solidity.Source.Ty.bytesCalldata,
                                               SolidCore.Solidity.Source.Ty.bytesCalldata]
                                              [SolidCore.Solidity.Source.Expr.var "__solidcore_yul_ret",
                                               SolidCore.Solidity.Source.Expr.newBytes
                                                 (SolidCore.Solidity.Source.Expr.word 64)])),
                                        SolidCore.Solidity.Source.Stmt.assign
                                          (SolidCore.Solidity.Source.LValue.var "immediate")
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.ne)
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.var "__solidcore_yul_w0"))
                                            (SolidCore.Solidity.Source.Expr.word 0)),
                                        SolidCore.Solidity.Source.Stmt.ifElse
                                          (SolidCore.Solidity.Source.Expr.binary
                                            (SolidCore.Solidity.Source.BinaryOp.eq)
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.binary
                                                (SolidCore.Solidity.Source.BinaryOp.shr)
                                                (SolidCore.Solidity.Source.Expr.var "__solidcore_yul_w1")
                                                (SolidCore.Solidity.Source.Expr.word 32)))
                                            (SolidCore.Solidity.Source.Expr.word 0))
                                          (SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.var "delay")
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCast)
                                              32
                                              (SolidCore.Solidity.Source.Expr.castOp
                                                (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                256
                                                (SolidCore.Solidity.Source.Expr.var "__solidcore_yul_w1"))))
                                          (SolidCore.Solidity.Source.Stmt.assign
                                            (SolidCore.Solidity.Source.LValue.var "delay")
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCast)
                                              32
                                              (SolidCore.Solidity.Source.Expr.word 0)))])
                                     (SolidCore.Solidity.Source.Stmt.skip)]]],
                  dispatchId? := none },
                { name := "__internal___library_FlagLib_setBit(?)#[SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256),\n SolidCore.Solidity.Ty.uint 32,\n SolidCore.Solidity.Ty.uint 8,\n SolidCore.Solidity.Ty.bool]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "self", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true },
                             { name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "bitIdx", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "allowed", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 32,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 8,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 32
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "bitIdx")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 8
                                 (SolidCore.Solidity.Source.Expr.var "bitIdx")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "data"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "self")
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "id"))))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "bit"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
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
                                           256
                                           (SolidCore.Solidity.Source.Expr.var "bitIdx")))))),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.var "self")
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      32
                                      (SolidCore.Solidity.Source.Expr.var "id")))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.ternary
                                            (SolidCore.Solidity.Source.Expr.var "allowed")
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.binary
                                                (SolidCore.Solidity.Source.BinaryOp.bitOr)
                                                (SolidCore.Solidity.Source.Expr.castOp
                                                  (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                  256
                                                  (SolidCore.Solidity.Source.Expr.var "data"))
                                                (SolidCore.Solidity.Source.Expr.castOp
                                                  (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                  256
                                                  (SolidCore.Solidity.Source.Expr.var "bit"))))
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                              256
                                              (SolidCore.Solidity.Source.Expr.binary
                                                (SolidCore.Solidity.Source.BinaryOp.bitAnd)
                                                (SolidCore.Solidity.Source.Expr.castOp
                                                  (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                  256
                                                  (SolidCore.Solidity.Source.Expr.var "data"))
                                                (SolidCore.Solidity.Source.Expr.castOp
                                                  (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                  256
                                                  (SolidCore.Solidity.Source.Expr.castOp
                                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                    256
                                                    (SolidCore.Solidity.Source.Expr.unary
                                                      (SolidCore.Solidity.Source.UnaryOp.bitNot)
                                                      (SolidCore.Solidity.Source.Expr.castOp
                                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                                        256
                                                        (SolidCore.Solidity.Source.Expr.var "bit"))))))))))))]],
                  dispatchId? := none },
                { name := "__internal___library_BucketLib_setAvailable((uint104,uint32),uint104)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Bucket\"] }\n   [SolidCore.Solidity.Ty.uint 104, SolidCore.Solidity.Ty.uint 32],\n SolidCore.Solidity.Ty.uint 104]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "self",
                               ty := SolidCore.Solidity.Source.Ty.tuple
                                       [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256],
                               isStorageRef := true },
                             { name := "available",
                               ty := SolidCore.Solidity.Source.Ty.uint256,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 104],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "available")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 104
                                 (SolidCore.Solidity.Source.Expr.var "available")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.var "self")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    104
                                    (SolidCore.Solidity.Source.Expr.var "available")),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.var "self")
                                    (SolidCore.Solidity.Source.Expr.word 1))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCast)
                                    32
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.env
                                        (SolidCore.Solidity.Source.EnvWord.blockTimestamp))))]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedManagedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Managed" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedManagedCore
