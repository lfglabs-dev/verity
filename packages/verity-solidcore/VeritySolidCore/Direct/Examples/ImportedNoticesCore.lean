import VeritySolidCore.Direct.Examples.ImportedNoticesSurface

/-! SolidCore's lowering of the imported notices contract (`ImportedNoticesSurface`): the
literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedNoticesCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [{ name := "total",
                      slot := 0,
                      ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                      layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                   (SolidCore.Solidity.Source.Ty.uint256)),
                      transient := false,
                      packedOffset := 0,
                      packedBytes := 32,
                      packedSigned := false }],
  immutableFields := [],
  eventDecls := [{ name := "Moved",
                   indexedCount := 2,
                   topic? := some 25495841508495438250197387673225894058854127757101326396379670462747434945,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Flagged",
                   indexedCount := 0,
                   topic? := some 81798070984464984564886637605516526624667162836705841846941380515968092606117,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.bool, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Tagged",
                   indexedCount := 1,
                   topic? := some 30870582110097513563367454041410169289036835562951058640917920278175421748711,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Approval",
                   indexedCount := 2,
                   topic? := some 63486140976153616755203102783360879283472101686154884697241723088393386309925,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Notices.Moved",
                   indexedCount := 2,
                   topic? := some 25495841508495438250197387673225894058854127757101326396379670462747434945,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Notices.Flagged",
                   indexedCount := 0,
                   topic? := some 81798070984464984564886637605516526624667162836705841846941380515968092606117,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.bool, indexed := false },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Notices.Tagged",
                   indexedCount := 1,
                   topic? := some 30870582110097513563367454041410169289036835562951058640917920278175421748711,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.uint256, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Notices.Approval",
                   indexedCount := 2,
                   topic? := some 63486140976153616755203102783360879283472101686154884697241723088393386309925,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] }],
  errorDecls := [{ name := "InvalidOwner", selector := 2987357923, fields := [SolidCore.Solidity.Source.Ty.address] },
                 { name := "Notices.InvalidOwner",
                   selector := 2987357923,
                   fields := [SolidCore.Solidity.Source.Ty.address] }],
  functions := [{ name := "total",
                  selector? := some 769380666,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_value0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.returnValues
                            [SolidCore.Solidity.Source.Expr.storageRead
                               (SolidCore.Solidity.Source.StorageReadMode.header)
                               "total"
                               []],
                  dispatchId? := none },
                { name := "approve",
                  selector? := some 157198259,
                  payable := false,
                  params := [{ name := "spender", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "spender")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ic_arg_3"
                                     (some (SolidCore.Solidity.Source.Expr.word 1)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__approve(address,address,uint256,bool)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.uint 256,\n SolidCore.Solidity.Ty.bool]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_3"])]]],
                  dispatchId? := none },
                { name := "move",
                  selector? := some 2558522140,
                  payable := false,
                  params := [{ name := "to", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Moved"
                                  [SolidCore.Solidity.Source.Expr.caller,
                                   SolidCore.Solidity.Source.Expr.var "to",
                                   SolidCore.Solidity.Source.Expr.var "amount"]]],
                  dispatchId? := none },
                { name := "flag",
                  selector? := some 3984427571,
                  payable := false,
                  params := [{ name := "epoch", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "epoch")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "epoch")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Flagged"
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.gt)
                                     (SolidCore.Solidity.Source.Expr.var "epoch")
                                     (SolidCore.Solidity.Source.Expr.word 5),
                                   SolidCore.Solidity.Source.Expr.var "epoch"]]],
                  dispatchId? := none },
                { name := "tag",
                  selector? := some 1519696517,
                  payable := false,
                  params := [{ name := "t", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 8,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "t")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 8
                                 (SolidCore.Solidity.Source.Expr.var "t")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Tagged"
                                  [SolidCore.Solidity.Source.Expr.var "t",
                                   SolidCore.Solidity.Source.Expr.var "value"]]],
                  dispatchId? := none },
                { name := "add",
                  selector? := some 268690130,
                  payable := false,
                  params := [{ name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.storage "total")
                                  (SolidCore.Solidity.Source.Expr.castOp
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
                                          (SolidCore.Solidity.Source.Expr.storageRead
                                            (SolidCore.Solidity.Source.StorageReadMode.ref)
                                            "total"
                                            []))
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "amount"))))),
                                SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Moved"
                                  [SolidCore.Solidity.Source.Expr.caller,
                                   SolidCore.Solidity.Source.Expr.self,
                                   SolidCore.Solidity.Source.Expr.var "amount"]]],
                  dispatchId? := none },
                { name := "nothing",
                  selector? := some 1150234787,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.block [SolidCore.Solidity.Source.Stmt.revertError none]],
                  dispatchId? := none },
                { name := "needs",
                  selector? := some 1126647717,
                  payable := false,
                  params := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "a")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "a")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireStmt
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.gt)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "a"))
                                    (SolidCore.Solidity.Source.Expr.word 1))
                                  (some "too small")]],
                  dispatchId? := none },
                { name := "never",
                  selector? := some 178302951,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.revertError (some "nope")]],
                  dispatchId? := none },
                { name := "sure",
                  selector? := some 2257889644,
                  payable := false,
                  params := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "a")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "a")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assertStmt
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.ne)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "a"))
                                    (SolidCore.Solidity.Source.Expr.word 3))]],
                  dispatchId? := none },
                { name := "__internal__allowances()#[]",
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
                                  26451661877146096417706702137636708156694369133167191119554282355064181352448
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.address)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.scalar
                                           (SolidCore.Solidity.Source.Ty.uint256)))])]],
                  dispatchId? := none },
                { name := "__internal__approve(address,address,uint256,bool)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.uint 256,\n SolidCore.Solidity.Ty.bool]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "spender", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "emitEvent", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.var "owner")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revert
                                    "InvalidOwner"
                                    [SolidCore.Solidity.Source.Expr.word 0])
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__allowances_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__allowances_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__allowances_0"]
                                    "__internal__allowances()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__allowances_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.index
                                      (SolidCore.Solidity.Source.LValue.index
                                        (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.word 0))
                                      (SolidCore.Solidity.Source.Expr.var "owner"))
                                    (SolidCore.Solidity.Source.Expr.var "spender"))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.var "value")),
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.var "emitEvent")
                                  (SolidCore.Solidity.Source.Stmt.emitEvent
                                    "Approval"
                                    [SolidCore.Solidity.Source.Expr.var "owner",
                                     SolidCore.Solidity.Source.Expr.var "spender",
                                     SolidCore.Solidity.Source.Expr.var "value"])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal_approve(address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "spender", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "spender")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "value"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ic_arg_3"
                                     (some (SolidCore.Solidity.Source.Expr.word 1)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__approve(address,address,uint256,bool)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.uint 256,\n SolidCore.Solidity.Ty.bool]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_3"])]]],
                  dispatchId? := none },
                { name := "__internal_move(address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "to", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Moved"
                                  [SolidCore.Solidity.Source.Expr.caller,
                                   SolidCore.Solidity.Source.Expr.var "to",
                                   SolidCore.Solidity.Source.Expr.var "amount"]]],
                  dispatchId? := none },
                { name := "__internal_flag(uint64)#[SolidCore.Solidity.Ty.uint 64]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "epoch", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "epoch")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "epoch")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Flagged"
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.gt)
                                     (SolidCore.Solidity.Source.Expr.var "epoch")
                                     (SolidCore.Solidity.Source.Expr.word 5),
                                   SolidCore.Solidity.Source.Expr.var "epoch"]]],
                  dispatchId? := none },
                { name := "__internal_tag(uint8,uint256)#[SolidCore.Solidity.Ty.uint 8, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "t", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 8,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "t")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 8
                                 (SolidCore.Solidity.Source.Expr.var "t")),
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Tagged"
                                  [SolidCore.Solidity.Source.Expr.var "t",
                                   SolidCore.Solidity.Source.Expr.var "value"]]],
                  dispatchId? := none },
                { name := "__internal_add(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.storage "total")
                                  (SolidCore.Solidity.Source.Expr.castOp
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
                                          (SolidCore.Solidity.Source.Expr.storageRead
                                            (SolidCore.Solidity.Source.StorageReadMode.ref)
                                            "total"
                                            []))
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "amount"))))),
                                SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Moved"
                                  [SolidCore.Solidity.Source.Expr.caller,
                                   SolidCore.Solidity.Source.Expr.self,
                                   SolidCore.Solidity.Source.Expr.var "amount"]]],
                  dispatchId? := none },
                { name := "__internal_nothing()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.block [SolidCore.Solidity.Source.Stmt.revertError none]],
                  dispatchId? := none },
                { name := "__internal_needs(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "a")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "a")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireStmt
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.gt)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "a"))
                                    (SolidCore.Solidity.Source.Expr.word 1))
                                  (some "too small")]],
                  dispatchId? := none },
                { name := "__internal_never()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.revertError (some "nope")]],
                  dispatchId? := none },
                { name := "__internal_sure(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "a")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "a")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assertStmt
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.ne)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "a"))
                                    (SolidCore.Solidity.Source.Expr.word 3))]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedNoticesSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Notices" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedNoticesCore
