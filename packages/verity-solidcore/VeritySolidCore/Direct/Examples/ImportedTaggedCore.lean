import VeritySolidCore.Direct.Examples.ImportedTaggedSurface

/-! SolidCore's lowering of the imported fixed-bytes-returns contract (`ImportedTaggedSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedTaggedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [{ name := "SELF", ty := SolidCore.Solidity.Source.Ty.address }],
  eventDecls := [],
  errorDecls := [{ name := "NotSet", selector := 2402758717, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "WrongContext", selector := 4191280430, fields := [] },
                 { name := "Tagged.NotSet", selector := 2402758717, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Tagged.WrongContext", selector := 4191280430, fields := [] }],
  functions := [{ name := "isConsuming",
                  selector? := some 1160258881,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.fixedBytes 4,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__tagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__tagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__tagged_0"]
                                    "__internal__tagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__tagged_0",
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.index
                                    (SolidCore.Solidity.Source.Expr.var "$")
                                    (SolidCore.Solidity.Source.Expr.word 1))
                                  (SolidCore.Solidity.Source.Stmt.returnValues
                                    [SolidCore.Solidity.Source.Expr.word 1160258881])
                                  (SolidCore.Solidity.Source.Stmt.returnValues
                                    [SolidCore.Solidity.Source.Expr.word 0])]],
                  dispatchId? := none },
                { name := "tagSlot",
                  selector? := some 2793686266,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.fixedBytes 32,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkDirect()#[]"
                                          [])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.word
                                             4571138686231280203577981559202443081408138550197391429010353456301722822905]])]]],
                  dispatchId? := none },
                { name := "tokenOf",
                  selector? := some 3933765695,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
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
                                     "_ret__token_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__token_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__token_0"]
                                       "__internal__token(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__token_0")],
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "token")
                                  (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"),
                                SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.ne)
                                    (SolidCore.Solidity.Source.Expr.var "token")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  "NotSet"
                                  [SolidCore.Solidity.Source.Expr.var "id"]]],
                  dispatchId? := none },
                { name := "decimalsOf",
                  selector? := some 1170284582,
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
                                     "_ret_tokenOf_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret_tokenOf_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret_tokenOf_0"]
                                       "__internal_tokenOf(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"])],
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__tagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__tagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__tagged_0"]
                                    "__internal__tagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__tagged_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     8
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                           (SolidCore.Solidity.Source.Expr.word 2))
                                         (SolidCore.Solidity.Source.Expr.var "id"))
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none },
                { name := "__internal__tagged()#[]",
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
                                  14103396336171384353134992513125348693796393414439645642095013539192693750016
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
                                       (SolidCore.Solidity.Source.Ty.bool),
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
                                            1
                                            false
                                            (SolidCore.Solidity.Source.Ty.uint256)])])]],
                  dispatchId? := none },
                { name := "__internal__checkDirect()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.ne)
                                    (SolidCore.Solidity.Source.Expr.self)
                                    (SolidCore.Solidity.Source.Expr.immutable "SELF"))
                                  (SolidCore.Solidity.Source.Stmt.revert "WrongContext" [])
                                  (SolidCore.Solidity.Source.Stmt.skip)]],
                  dispatchId? := none },
                { name := "__internal_isConsuming()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.fixedBytes 4,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__tagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__tagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__tagged_0"]
                                    "__internal__tagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "$" "_ret__tagged_0",
                                SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.index
                                    (SolidCore.Solidity.Source.Expr.var "$")
                                    (SolidCore.Solidity.Source.Expr.word 1))
                                  (SolidCore.Solidity.Source.Stmt.returnValues
                                    [SolidCore.Solidity.Source.Expr.word 1160258881])
                                  (SolidCore.Solidity.Source.Stmt.returnValues
                                    [SolidCore.Solidity.Source.Expr.word 0])]],
                  dispatchId? := none },
                { name := "__internal_tagSlot()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0",
                                ty := SolidCore.Solidity.Source.Ty.fixedBytes 32,
                                isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.block
                                     [SolidCore.Solidity.Source.Stmt.captureReturn
                                        []
                                        (SolidCore.Solidity.Source.Stmt.internalCall
                                          []
                                          "__internal__checkDirect()#[]"
                                          [])],
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.word
                                             4571138686231280203577981559202443081408138550197391429010353456301722822905]])]]],
                  dispatchId? := none },
                { name := "__internal__token(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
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
                                  "_ret__tagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__tagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__tagged_0"]
                                    "__internal__tagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__tagged_0",
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "token")
                                  (SolidCore.Solidity.Source.Expr.index
                                    (SolidCore.Solidity.Source.Expr.index
                                      (SolidCore.Solidity.Source.Expr.index
                                        (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                        (SolidCore.Solidity.Source.Expr.word 2))
                                      (SolidCore.Solidity.Source.Expr.var "id"))
                                    (SolidCore.Solidity.Source.Expr.word 0))]],
                  dispatchId? := none },
                { name := "__internal_tokenOf(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "id", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "token", ty := SolidCore.Solidity.Source.Ty.address, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "id")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "id")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.address)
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
                                     "_ret__token_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret__token_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret__token_0"]
                                       "__internal__token(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret__token_0")],
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "token")
                                  (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"),
                                SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.ne)
                                    (SolidCore.Solidity.Source.Expr.var "token")
                                    (SolidCore.Solidity.Source.Expr.word 0))
                                  "NotSet"
                                  [SolidCore.Solidity.Source.Expr.var "id"]]],
                  dispatchId? := none },
                { name := "__internal_decimalsOf(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                                     "_ret_tokenOf_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret_tokenOf_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret_tokenOf_0"]
                                       "__internal_tokenOf(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"])],
                                SolidCore.Solidity.Source.Stmt.storageAlias
                                  "_ret__tagged_0"
                                  "__solidcore_uninitialized_storage_return",
                                SolidCore.Solidity.Source.Stmt.captureReturn
                                  ["_ret__tagged_0"]
                                  (SolidCore.Solidity.Source.Stmt.internalCall
                                    ["_ret__tagged_0"]
                                    "__internal__tagged()#[]"
                                    []),
                                SolidCore.Solidity.Source.Stmt.storageAliasFrom "_sol_hoist_0" "_ret__tagged_0",
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     8
                                     (SolidCore.Solidity.Source.Expr.index
                                       (SolidCore.Solidity.Source.Expr.index
                                         (SolidCore.Solidity.Source.Expr.index
                                           (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")
                                           (SolidCore.Solidity.Source.Expr.word 2))
                                         (SolidCore.Solidity.Source.Expr.var "id"))
                                       (SolidCore.Solidity.Source.Expr.word 1))]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedTaggedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Tagged" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedTaggedCore
