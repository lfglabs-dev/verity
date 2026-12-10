import VeritySolidCore.Direct.Examples.ImportedCounterSurface

/-! SolidCore's lowering of the imported counter (`ImportedCounterSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

namespace VeritySolidCore.Direct.Examples.ImportedCounterCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [{ name := "count",
                      slot := 0,
                      ty? := some (SolidCore.Solidity.Source.Ty.uint256),
                      layout? := some (SolidCore.Solidity.Source.StorageLayout.scalar
                                   (SolidCore.Solidity.Source.Ty.uint256)),
                      transient := false,
                      packedOffset := 0,
                      packedBytes := 32,
                      packedSigned := false }],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [{ name := "Unused", selector := 2493833763, fields := [SolidCore.Solidity.Source.Ty.address] },
                 { name := "TooLarge", selector := 525163198, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Counter.Unused", selector := 2493833763, fields := [SolidCore.Solidity.Source.Ty.address] },
                 { name := "Counter.TooLarge",
                   selector := 525163198,
                   fields := [SolidCore.Solidity.Source.Ty.uint256] }],
  functions := [{ name := "count",
                  selector? := some 107354813,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_value0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.returnValues
                            [SolidCore.Solidity.Source.Expr.storageRead
                               (SolidCore.Solidity.Source.StorageReadMode.header)
                               "count"
                               []],
                  dispatchId? := none },
                { name := "get",
                  selector? := some 1833756220,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.storageRead
                                       (SolidCore.Solidity.Source.StorageReadMode.ref)
                                       "count"
                                       [])]]],
                  dispatchId? := none },
                { name := "add",
                  selector? := some 268690130,
                  payable := false,
                  params := [{ name := "delta", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "delta")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "delta")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.lt)
                                    (SolidCore.Solidity.Source.Expr.var "delta")
                                    (SolidCore.Solidity.Source.Expr.word 1000))
                                  "TooLarge"
                                  [SolidCore.Solidity.Source.Expr.var "delta"],
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.storage "count")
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
                                            "count"
                                            []))
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "delta")))))]],
                  dispatchId? := none },
                { name := "__internal_get()#[]",
                  selector? := none,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.storageRead
                                       (SolidCore.Solidity.Source.StorageReadMode.ref)
                                       "count"
                                       [])]]],
                  dispatchId? := none },
                { name := "__internal_add(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "delta", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "delta")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "delta")),
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.requireCustom
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.lt)
                                    (SolidCore.Solidity.Source.Expr.var "delta")
                                    (SolidCore.Solidity.Source.Expr.word 1000))
                                  "TooLarge"
                                  [SolidCore.Solidity.Source.Expr.var "delta"],
                                SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.storage "count")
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
                                            "count"
                                            []))
                                        (SolidCore.Solidity.Source.Expr.castOp
                                          (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                          256
                                          (SolidCore.Solidity.Source.Expr.var "delta")))))]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedCounterSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Counter" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

abbrev getCore : FunctionDef := coreFn "get"
abbrev addCore : FunctionDef := coreFn "add"

end VeritySolidCore.Direct.Examples.ImportedCounterCore
