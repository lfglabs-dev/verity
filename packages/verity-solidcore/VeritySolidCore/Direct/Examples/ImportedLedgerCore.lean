import VeritySolidCore.Direct.Examples.ImportedLedgerSurface

/-! SolidCore's lowering of the imported ledger (`ImportedLedgerSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedLedgerCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [{ name := "Moved",
                   indexedCount := 2,
                   topic? := some 25495841508495438250197387673225894058854127757101326396379670462747434945,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Ledger.Moved",
                   indexedCount := 2,
                   topic? := some 25495841508495438250197387673225894058854127757101326396379670462747434945,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] }],
  errorDecls := [{ name := "Insufficient",
                   selector := 3898738688,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "NullAmount", selector := 3852944528, fields := [] },
                 { name := "Ledger.Insufficient",
                   selector := 3898738688,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Ledger.NullAmount", selector := 3852944528, fields := [] }],
  functions := [{ name := "balanceOf",
                  selector? := some 1889567281,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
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
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "b"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "b")]]],
                  dispatchId? := none },
                { name := "mine",
                  selector? := some 2582950481,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")]]],
                  dispatchId? := none },
                { name := "canSpend",
                  selector? := some 411133291,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "amount"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.ge)
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"))]]],
                  dispatchId? := none },
                { name := "check",
                  selector? := some 1601369168,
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
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "amount"))
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revert "NullAmount" [])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "send",
                  selector? := some 3496451380,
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
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "to")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "amount"))),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__move(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "mint",
                  selector? := some 2691771752,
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
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.exprStmt
                                  (SolidCore.Solidity.Source.Expr.assignment
                                    (some (SolidCore.Solidity.Source.BinaryOp.add))
                                    (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.var "$")
                                      (SolidCore.Solidity.Source.Expr.word 0))
                                    (SolidCore.Solidity.Source.Expr.var "amount")),
                                SolidCore.Solidity.Source.Stmt.exprStmt
                                  (SolidCore.Solidity.Source.Expr.assignment
                                    (some (SolidCore.Solidity.Source.BinaryOp.add))
                                    (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.index
                                        (SolidCore.Solidity.Source.Expr.var "$")
                                        (SolidCore.Solidity.Source.Expr.word 1))
                                      (SolidCore.Solidity.Source.Expr.caller))
                                    (SolidCore.Solidity.Source.Expr.var "amount"))]],
                  dispatchId? := none },
                { name := "setEpoch",
                  selector? := some 297657595,
                  payable := false,
                  params := [{ name := "e", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "e")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "e")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                    (SolidCore.Solidity.Source.Expr.word 2))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    64
                                    (SolidCore.Solidity.Source.Expr.var "e"))]],
                  dispatchId? := none },
                { name := "__internal__ledger()#[]",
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
                                  42147115113042075921082973609020509350547265046052224949353699223862225230848
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       32
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.address)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.uint256)),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       0
                                       8
                                       false
                                       (SolidCore.Solidity.Source.Ty.uint256),
                                     SolidCore.Solidity.Source.StorageLayout.packedScalar
                                       8
                                       1
                                       false
                                       (SolidCore.Solidity.Source.Ty.bool)])]],
                  dispatchId? := none },
                { name := "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                         (SolidCore.Solidity.Source.Expr.word 1))
                                       (SolidCore.Solidity.Source.Expr.var "who"))]]],
                  dispatchId? := none },
                { name := "__internal_balanceOf(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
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
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "b"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "b")]]],
                  dispatchId? := none },
                { name := "__internal_mine()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")]]],
                  dispatchId? := none },
                { name := "__internal_canSpend(address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "amount"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__balance_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__balance_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__balance_0"]
                                       "__internal__balance(address)#[SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__balance_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.binary
                                     (SolidCore.Solidity.Source.BinaryOp.ge)
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"))]]],
                  dispatchId? := none },
                { name := "__internal_check(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "amount"))
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revert "NullAmount" [])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal__move(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "from", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "to", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "amount", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "amount")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "amount")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "have"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.var "$")
                                         (SolidCore.Solidity.Source.Expr.word 1))
                                       (SolidCore.Solidity.Source.Expr.var "from")))),
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.lt)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "have"))
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "amount")))
                                  (SolidCore.Solidity.Source.Stmt.revert
                                    "Insufficient"
                                    [SolidCore.Solidity.Source.Expr.var "have",
                                     SolidCore.Solidity.Source.Expr.var "amount"])
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.index
                                      (SolidCore.Solidity.Source.LValue.var "$")
                                      (SolidCore.Solidity.Source.Expr.word 1))
                                    (SolidCore.Solidity.Source.Expr.var "from"))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.binary
                                        (SolidCore.Solidity.Source.BinaryOp.sub)
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "have"))
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "amount"))))),
                                SolidCore.Solidity.Source.Stmt.exprStmt
                                  (SolidCore.Solidity.Source.Expr.assignment
                                    (some (SolidCore.Solidity.Source.BinaryOp.add))
                                    (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.index
                                        (SolidCore.Solidity.Source.Expr.var "$")
                                        (SolidCore.Solidity.Source.Expr.word 1))
                                      (SolidCore.Solidity.Source.Expr.var "to"))
                                    (SolidCore.Solidity.Source.Expr.var "amount")),
                                SolidCore.Solidity.Source.Stmt.emitEvent
                                  "Moved"
                                  [SolidCore.Solidity.Source.Expr.var "from",
                                   SolidCore.Solidity.Source.Expr.var "to",
                                   SolidCore.Solidity.Source.Expr.var "amount"]]],
                  dispatchId? := none },
                { name := "__internal_send(address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "to")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "amount"))),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__move(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "__internal_mint(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.exprStmt
                                  (SolidCore.Solidity.Source.Expr.assignment
                                    (some (SolidCore.Solidity.Source.BinaryOp.add))
                                    (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.var "$")
                                      (SolidCore.Solidity.Source.Expr.word 0))
                                    (SolidCore.Solidity.Source.Expr.var "amount")),
                                SolidCore.Solidity.Source.Stmt.exprStmt
                                  (SolidCore.Solidity.Source.Expr.assignment
                                    (some (SolidCore.Solidity.Source.BinaryOp.add))
                                    (some (SolidCore.Solidity.Source.ValueCleanup.uint 256))
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.index
                                        (SolidCore.Solidity.Source.Expr.var "$")
                                        (SolidCore.Solidity.Source.Expr.word 1))
                                      (SolidCore.Solidity.Source.Expr.caller))
                                    (SolidCore.Solidity.Source.Expr.var "amount"))]],
                  dispatchId? := none },
                { name := "__internal_setEpoch(uint64)#[SolidCore.Solidity.Ty.uint 64]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "e", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 64],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "e")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 64
                                 (SolidCore.Solidity.Source.Expr.var "e")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__ledger_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__ledger_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__ledger_0"]
                                    "__internal__ledger()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__ledger_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                    (SolidCore.Solidity.Source.Expr.word 2))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    64
                                    (SolidCore.Solidity.Source.Expr.var "e"))]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedLedgerSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Ledger" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedLedgerCore
