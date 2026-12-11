import VeritySolidCore.Examples.VaultSurface

/-!
# The ERC-7201 vault, as SolidCore's own front end lowers it

`vaultCore` is the core-language contract SolidCore's pipeline produces for
`Contracts/SolidityImportSmoke/SolAstCert/Vault.sol` (solc 0.8.35): the importer gives the
surface unit in `VaultSurface`, then `CheckedProgram.fromSource` (typecheck) and
`CheckedProgram.contract` (lowering). As for the counter, the literal was produced by
evaluating that pipeline once and the `#guard` re-runs it at build time.

What the lowering keeps that SolAST inlines: the getter `_vault()` stays an internal
function `__internal__vault()#[]` whose body re-points its storage-pointer return to the
namespace slot (`storageAliasAssignSlot`, the ERC-7201 assembly idiom); each use site calls
it and reads through `Expr.index` chains with struct-member ordinals (`DESIGN.md` §3.2).
-/

namespace VeritySolidCore.Examples.VaultCore

open SolidCore.Solidity.Source

/-- SolidCore's lowering of `Vault.sol`. -/
def vaultCore : Contract :=
  { storageFields := [],
    immutableFields := [],
    eventDecls := [],
    errorDecls := [{ name := "NullAmount", selector := 3852944528, fields := [] },
                   { name := "Vault.NullAmount", selector := 3852944528, fields := [] }],
    functions := [{ name := "total",
                    selector? := some 769380666,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.block
                                 [Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                  Stmt.returnValues
                                    [Expr.castOp
                                       (CastKind.uintCleanup)
                                       256
                                       (Expr.index
                                         (Expr.var "_sol_hoist_0")
                                         (Expr.word 0))]]],
                    dispatchId? := none },
                  { name := "amountOf",
                    selector? := some 23105375,
                    payable := false,
                    params := [{ name := "owner", ty := Ty.address, isStorageRef := false }],
                    paramAbiCleanups := [AbiCleanup.none],
                    returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.skip,
                               Stmt.block
                                 [Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                  Stmt.returnValues
                                    [Expr.castOp
                                       (CastKind.uintCleanup)
                                       128
                                       (Expr.index
                                         (Expr.index
                                           (Expr.index
                                             (Expr.var "_sol_hoist_0")
                                             (Expr.word 1))
                                           (Expr.var "owner"))
                                         (Expr.word 0))]]],
                    dispatchId? := none },
                  { name := "open",
                    selector? := some 2309515987,
                    payable := false,
                    params := [{ name := "owner", ty := Ty.address, isStorageRef := false },
                               { name := "amount", ty := Ty.uint256, isStorageRef := false },
                               { name := "since", ty := Ty.uint256, isStorageRef := false }],
                    paramAbiCleanups := [AbiCleanup.none,
                                         AbiCleanup.uint 256,
                                         AbiCleanup.uint 256],
                    returns := [],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.assign
                                 (LValue.var "amount")
                                 (Expr.castOp
                                   (CastKind.uintCleanup)
                                   256
                                   (Expr.var "amount")),
                               Stmt.assign
                                 (LValue.var "since")
                                 (Expr.castOp
                                   (CastKind.uintCleanup)
                                   256
                                   (Expr.var "since")),
                               Stmt.block
                                 [Stmt.requireCustom
                                    (Expr.binary
                                      (BinaryOp.ne)
                                      (Expr.var "amount")
                                      (Expr.word 0))
                                    "NullAmount"
                                    [],
                                  Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "$" "_ret__vault_0",
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 0))
                                    (Expr.castOp
                                      (CastKind.uintCast)
                                      128
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.var "amount"))),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 1))
                                    (Expr.castOp
                                      (CastKind.uintCast)
                                      64
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.var "since"))),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 2))
                                    (Expr.word 1),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.var "$")
                                      (Expr.word 0))
                                    (Expr.castOp
                                      (CastKind.uintCleanup)
                                      256
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.binary
                                          (BinaryOp.add)
                                          (Expr.castOp
                                            (CastKind.uintCleanup)
                                            256
                                            (Expr.index
                                              (Expr.var "$")
                                              (Expr.word 0)))
                                          (Expr.castOp
                                            (CastKind.uintCleanup)
                                            256
                                            (Expr.var "amount")))))]],
                    dispatchId? := none },
                  { name := "__internal__vault()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "$", ty := Ty.uint256, isStorageRef := true }],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.block
                                 [Stmt.storageAliasAssignSlot
                                    "$"
                                    19048589064020329684997145409100542272842403605378091873720897932811549105664
                                    (StorageLayout.struct
                                      [StorageLayout.packedScalar
                                         0
                                         32
                                         false
                                         (Ty.uint256),
                                       StorageLayout.mapping
                                         (Ty.address)
                                         (StorageLayout.struct
                                           [StorageLayout.packedScalar
                                              0
                                              16
                                              false
                                              (Ty.uint256),
                                            StorageLayout.packedScalar
                                              16
                                              8
                                              false
                                              (Ty.uint256),
                                            StorageLayout.packedScalar
                                              24
                                              1
                                              false
                                              (Ty.bool)])])]],
                    dispatchId? := none },
                  { name := "__internal_total()#[]",
                    selector? := none,
                    payable := false,
                    params := [],
                    paramAbiCleanups := [],
                    returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.block
                                 [Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                  Stmt.returnValues
                                    [Expr.castOp
                                       (CastKind.uintCleanup)
                                       256
                                       (Expr.index
                                         (Expr.var "_sol_hoist_0")
                                         (Expr.word 0))]]],
                    dispatchId? := none },
                  { name := "__internal_amountOf(address)#[SolidCore.Solidity.Ty.address false]",
                    selector? := none,
                    payable := false,
                    params := [{ name := "owner", ty := Ty.address, isStorageRef := false }],
                    paramAbiCleanups := [AbiCleanup.none],
                    returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.skip,
                               Stmt.block
                                 [Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "_sol_hoist_0" "_ret__vault_0",
                                  Stmt.returnValues
                                    [Expr.castOp
                                       (CastKind.uintCleanup)
                                       128
                                       (Expr.index
                                         (Expr.index
                                           (Expr.index
                                             (Expr.var "_sol_hoist_0")
                                             (Expr.word 1))
                                           (Expr.var "owner"))
                                         (Expr.word 0))]]],
                    dispatchId? := none },
                  { name := "__internal_open(address,uint256,uint256)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.uint 256, SolidCore.Solidity.Ty.uint 256]",
                    selector? := none,
                    payable := false,
                    params := [{ name := "owner", ty := Ty.address, isStorageRef := false },
                               { name := "amount", ty := Ty.uint256, isStorageRef := false },
                               { name := "since", ty := Ty.uint256, isStorageRef := false }],
                    paramAbiCleanups := [AbiCleanup.none,
                                         AbiCleanup.uint 256,
                                         AbiCleanup.uint 256],
                    returns := [],
                    body := Stmt.block
                              [Stmt.skip,
                               Stmt.assign
                                 (LValue.var "amount")
                                 (Expr.castOp
                                   (CastKind.uintCleanup)
                                   256
                                   (Expr.var "amount")),
                               Stmt.assign
                                 (LValue.var "since")
                                 (Expr.castOp
                                   (CastKind.uintCleanup)
                                   256
                                   (Expr.var "since")),
                               Stmt.block
                                 [Stmt.requireCustom
                                    (Expr.binary
                                      (BinaryOp.ne)
                                      (Expr.var "amount")
                                      (Expr.word 0))
                                    "NullAmount"
                                    [],
                                  Stmt.storageAlias
                                    "_ret__vault_0"
                                    "__solidcore_uninitialized_storage_return",
                                  Stmt.captureReturn
                                    ["_ret__vault_0"]
                                    (Stmt.internalCall
                                      ["_ret__vault_0"]
                                      "__internal__vault()#[]"
                                      []),
                                  Stmt.storageAliasFrom "$" "_ret__vault_0",
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 0))
                                    (Expr.castOp
                                      (CastKind.uintCast)
                                      128
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.var "amount"))),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 1))
                                    (Expr.castOp
                                      (CastKind.uintCast)
                                      64
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.var "since"))),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.index
                                        (LValue.index
                                          (LValue.var "$")
                                          (Expr.word 1))
                                        (Expr.var "owner"))
                                      (Expr.word 2))
                                    (Expr.word 1),
                                  Stmt.assign
                                    (LValue.index
                                      (LValue.var "$")
                                      (Expr.word 0))
                                    (Expr.castOp
                                      (CastKind.uintCleanup)
                                      256
                                      (Expr.castOp
                                        (CastKind.uintCleanup)
                                        256
                                        (Expr.binary
                                          (BinaryOp.add)
                                          (Expr.castOp
                                            (CastKind.uintCleanup)
                                            256
                                            (Expr.index
                                              (Expr.var "$")
                                              (Expr.word 0)))
                                          (Expr.castOp
                                            (CastKind.uintCleanup)
                                            256
                                            (Expr.var "amount")))))]],
                    dispatchId? := none }] }

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (vaultCore.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

/-- The lowered `total()`. -/
abbrev totalCore : FunctionDef := coreFn "total"

/-- The lowered `amountOf(address)`. -/
abbrev amountOfCore : FunctionDef := coreFn "amountOf"

end VeritySolidCore.Examples.VaultCore

namespace VeritySolidCore.Examples.VaultCore.Check

open SolidCore.Solidity SolidCore.Solidity.TypeCheck
open VeritySolidCore.Examples.VaultSurface

/-- The front end on the imported surface unit. -/
def frontEnd : Except TypeError CheckedContract := do
  let prog ← CheckedProgram.fromSource importedSourceUnit
  CheckedProgram.contract prog "Vault"

#guard importedContractAccepted

#guard match frontEnd with
  | .ok c => toString (repr c.core) == toString (repr vaultCore)
  | .error _ => false

end VeritySolidCore.Examples.VaultCore.Check
