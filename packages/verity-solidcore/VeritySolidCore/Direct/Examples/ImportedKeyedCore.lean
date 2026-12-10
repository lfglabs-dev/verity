import VeritySolidCore.Direct.Examples.ImportedKeyedSurface

/-! SolidCore's lowering of the imported keyed example contract (`ImportedKeyedSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedKeyedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [{ name := "NoteSet",
                   indexedCount := 2,
                   topic? := some 18146669457896513403091342518101148674743161784656798747739607933585396234202,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] },
                 { name := "Keyed.NoteSet",
                   indexedCount := 2,
                   topic? := some 18146669457896513403091342518101148674743161784656798747739607933585396234202,
                   fields := [{ ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.address, indexed := true },
                              { ty := SolidCore.Solidity.Source.Ty.uint256, indexed := false }] }],
  errorDecls := [],
  functions := [{ name := "isEnabled",
                  selector? := some 2417349489,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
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
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_AddrSet_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_AddrSet_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_AddrSet_contains_0"]
                                       "__internal___library_AddrSet_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"AddressSet\"] }\n   [SolidCore.Solidity.Ty.struct\n      { segments := [\"Set\"] }\n      [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.bytesN 32) none,\n       SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.bytesN 32) (SolidCore.Solidity.Ty.uint 256)]],\n SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_AddrSet_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "pairOf",
                  selector? := some 494180981,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                              { name := "b", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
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
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__store_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__narrow_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__narrow_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__narrow_0"]
                                       "__internal__narrow(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__narrow_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "k"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "$")
                                             (SolidCore.Solidity.Source.Expr.word 1))
                                           (SolidCore.Solidity.Source.Expr.var "k"))
                                         (SolidCore.Solidity.Source.Expr.var "who"))
                                       (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "$")
                                             (SolidCore.Solidity.Source.Expr.word 1))
                                           (SolidCore.Solidity.Source.Expr.var "k"))
                                         (SolidCore.Solidity.Source.Expr.var "who"))
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "clearNote",
                  selector? := some 2092259978,
                  payable := false,
                  params := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "owner")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__setNote(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "hasTag",
                  selector? := some 1689162946,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                     "_ret__tagKey_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__tagKey_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__tagKey_0"]
                                       "__internal__tagKey(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__tagKey_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "k"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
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
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 3))
                                     (SolidCore.Solidity.Source.Expr.var "k")]]],
                  dispatchId? := none },
                { name := "clearTag",
                  selector? := some 968781398,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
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
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__setTag(uint256,address,bool)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bool]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "version",
                  selector? := some 1425886544,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.bytesCalldata,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.memoryLocalize
                               (SolidCore.Solidity.Source.Ty.bytesCalldata)
                               "_ret0",
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.byteArray [49, 46, 48, 46, 48]]]],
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
                                  33632682651675344937336973873641194781563747010874305264290905703266251122688
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.struct
                                       [SolidCore.Solidity.Source.StorageLayout.struct
                                          [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                               (SolidCore.Solidity.Source.Ty.fixedBytes 32)),
                                           SolidCore.Solidity.Source.StorageLayout.mapping
                                             (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                               (SolidCore.Solidity.Source.Ty.uint256))]],
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.struct
                                           [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              0
                                              2
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256),
                                            SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              2
                                              2
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256)])),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.address)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.scalar
                                           (SolidCore.Solidity.Source.Ty.uint256))),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.bool))])]],
                  dispatchId? := none },
                { name := "__internal_isEnabled(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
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
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_AddrSet_contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_AddrSet_contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_AddrSet_contains_0"]
                                       "__internal___library_AddrSet_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"AddressSet\"] }\n   [SolidCore.Solidity.Ty.struct\n      { segments := [\"Set\"] }\n      [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.bytesN 32) none,\n       SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.bytesN 32) (SolidCore.Solidity.Ty.uint 256)]],\n SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_1")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_AddrSet_contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_1"]]],
                  dispatchId? := none },
                { name := "__internal__narrow(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.gt)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "id"))
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.word 4294967295)))
                                  (SolidCore.Solidity.Source.Stmt.revertError none)
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "id"))]]],
                  dispatchId? := none },
                { name := "__internal_pairOf(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "a", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                              { name := "b", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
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
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__store_0",
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret__narrow_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__narrow_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__narrow_0"]
                                       "__internal__narrow(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__narrow_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "k"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     32
                                     (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "$")
                                             (SolidCore.Solidity.Source.Expr.word 1))
                                           (SolidCore.Solidity.Source.Expr.var "k"))
                                         (SolidCore.Solidity.Source.Expr.var "who"))
                                       (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     16
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.index
                                             (SolidCore.Solidity.Source.Expr.var "$")
                                             (SolidCore.Solidity.Source.Expr.word 1))
                                           (SolidCore.Solidity.Source.Expr.var "k"))
                                         (SolidCore.Solidity.Source.Expr.var "who"))
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "__internal__setNote(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "actor", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.uint 256],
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
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__store_0",
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.eq)
                                    (SolidCore.Solidity.Source.Expr.var "owner")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  (SolidCore.Solidity.Source.Stmt.revertError none)
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.index
                                      (SolidCore.Solidity.Source.LValue.index
                                        (SolidCore.Solidity.Source.LValue.var "$")
                                        (SolidCore.Solidity.Source.Expr.word 2))
                                      (SolidCore.Solidity.Source.Expr.var "owner"))
                                    (SolidCore.Solidity.Source.Expr.var "actor"))
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.var "value")),
                                SolidCore.Solidity.Source.Stmt.emitEvent
                                  "NoteSet"
                                  [SolidCore.Solidity.Source.Expr.var "owner",
                                   SolidCore.Solidity.Source.Expr.var "actor",
                                   SolidCore.Solidity.Source.Expr.var "value"]]],
                  dispatchId? := none },
                { name := "__internal_clearNote(address)#[SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "owner", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.var "owner")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.caller)),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__setNote(address,address,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "__internal__tagKey(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.fixedBytes 32,
                                isStorageRef := false }],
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
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.keccak256
                                     (SolidCore.Solidity.Source.Expr.encode
                                       (SolidCore.Solidity.Source.EncodeKind.plain)
                                       none
                                       []
                                       [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.address]
                                       [SolidCore.Solidity.Source.Expr.var "id",
                                        SolidCore.Solidity.Source.Expr.var "who"])]]],
                  dispatchId? := none },
                { name := "__internal_hasTag(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                     "_ret__tagKey_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__tagKey_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__tagKey_0"]
                                       "__internal__tagKey(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__tagKey_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "k"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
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
                                  [SolidCore.Solidity.Source.Expr.index
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                       (SolidCore.Solidity.Source.Expr.word 3))
                                     (SolidCore.Solidity.Source.Expr.var "k")]]],
                  dispatchId? := none },
                { name := "__internal__setTag(uint256,address,bool)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bool]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false },
                             { name := "flag", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ic_arg_0"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                        256
                                        (SolidCore.Solidity.Source.Expr.var "id"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                     "_ret__tagKey_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__tagKey_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__tagKey_0"]
                                       "__internal__tagKey(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__tagKey_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                  "k"
                                  (some (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")),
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
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.index
                                    (SolidCore.Solidity.Source.LValue.index
                                      (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                      (SolidCore.Solidity.Source.Expr.word 3))
                                    (SolidCore.Solidity.Source.Expr.var "k"))
                                  (SolidCore.Solidity.Source.Expr.var "flag")]],
                  dispatchId? := none },
                { name := "__internal_clearTag(uint256,address)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false },
                             { name := "who", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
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
                                     (SolidCore.Solidity.Source.Ty.address)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.var "who")),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ic_arg_2"
                                     (some (SolidCore.Solidity.Source.Expr.word 0)),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     []
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       []
                                       "__internal__setTag(uint256,address,bool)#[SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bool]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_2"])]]],
                  dispatchId? := none },
                { name := "__internal_version()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.bytesCalldata,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.memoryLocalize
                               (SolidCore.Solidity.Source.Ty.bytesCalldata)
                               "_ret0",
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.byteArray [49, 46, 48, 46, 48]]]],
                  dispatchId? := none },
                { name := "__internal___library_AddrSet__contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.bytesN 32) none,\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.bytesN 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.bytesN 32]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "set", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true },
                             { name := "value",
                               ty := SolidCore.Solidity.Source.Ty.fixedBytes 32,
                               isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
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
                                         (SolidCore.Solidity.Source.Expr.var "value")))
                                     (SolidCore.Solidity.Source.Expr.word 0)]]],
                  dispatchId? := none },
                { name := "__internal___library_AddrSet_contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"AddressSet\"] }\n   [SolidCore.Solidity.Ty.struct\n      { segments := [\"Set\"] }\n      [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.bytesN 32) none,\n       SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.bytesN 32) (SolidCore.Solidity.Ty.uint 256)]],\n SolidCore.Solidity.Ty.address false]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "set", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := true },
                             { name := "value", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.none,
                                       SolidCore.Solidity.Source.AbiCleanup.none],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.bool, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.bool)
                                  "_sol_hoist_0"
                                  none,
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.storageAliasFromPath
                                     "_ic_arg_0"
                                     "set"
                                     [SolidCore.Solidity.Source.Expr.word 0],
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                     "_ic_arg_1"
                                     (some (SolidCore.Solidity.Source.Expr.castOp
                                        (SolidCore.Solidity.Source.CastKind.fixedBytes 32)
                                        32
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.castOp
                                            (SolidCore.Solidity.Source.CastKind.uintCast)
                                            256
                                            (SolidCore.Solidity.Source.Expr.castOp
                                              (SolidCore.Solidity.Source.CastKind.uintCast)
                                              160
                                              (SolidCore.Solidity.Source.Expr.var "value")))))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.bool)
                                     "_ret___library_AddrSet__contains_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_AddrSet__contains_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_AddrSet__contains_0"]
                                       "__internal___library_AddrSet__contains(?)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Set\"] }\n   [SolidCore.Solidity.Ty.array (SolidCore.Solidity.Ty.bytesN 32) none,\n    SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.bytesN 32) (SolidCore.Solidity.Ty.uint 256)],\n SolidCore.Solidity.Ty.bytesN 32]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0",
                                        SolidCore.Solidity.Source.Expr.var "_ic_arg_1"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_AddrSet__contains_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedKeyedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Keyed" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedKeyedCore
