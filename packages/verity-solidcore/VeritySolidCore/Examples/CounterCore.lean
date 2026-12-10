import VeritySolidCore.Examples.CounterSurface

/-!
# The example counter, as SolidCore's own front end lowers it

`counterCore` is the core-language contract that SolidCore's pipeline produces for
`Counter.sol`: the Python importer (`scripts/solc_ast_to_lean_source.py` of
`solidity-lean`, solc 0.8.35) gives the surface unit in `CounterSurface`; then
`CheckedProgram.fromSource` (typecheck) and `CheckedProgram.contract` (lowering).
That pipeline does not reduce in the kernel, so the literal below was produced
by evaluating it once (`#eval` of `repr`) and pasting the output; the
`#guard` at the end re-runs the front end at build time and checks that it still
produces exactly this literal. The guard is an evaluation check, not a kernel
proof: it is the one trusted link between the front end and the theorems.
-/

namespace VeritySolidCore.Examples.CounterCore

open SolidCore.Solidity.Source

/-- SolidCore's lowering of `Counter.sol`. -/
def counterCore : Contract :=
{ storageFields := [{ name := "total",
                      slot := 0,
                      ty? := some (Ty.uint256),
                      layout? := some (StorageLayout.scalar
                                   (Ty.uint256)),
                      transient := false,
                      packedOffset := 0,
                      packedBytes := 32,
                      packedSigned := false }],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [{ name := "TooLarge", selector := 525163198, fields := [Ty.uint256] },
                 { name := "Counter.TooLarge",
                   selector := 525163198,
                   fields := [Ty.uint256] }],
  functions := [{ name := "total",
                  selector? := some 769380666,
                  payable := false,
                  params := [],
                  paramAbiCleanups := [],
                  returns := [{ name := "_value0", ty := Ty.uint256, isStorageRef := false }],
                  body := Stmt.returnValues
                            [Expr.storageRead
                               (StorageReadMode.header)
                               "total"
                               []],
                  dispatchId? := none },
                { name := "add",
                  selector? := some 268690130,
                  payable := false,
                  params := [{ name := "v", ty := Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                  body := Stmt.block
                            [Stmt.assign
                               (LValue.var "v")
                               (Expr.castOp
                                 (CastKind.uintCleanup)
                                 256
                                 (Expr.var "v")),
                             Stmt.skip,
                             Stmt.block
                               [Stmt.ifElse
                                  (Expr.binary
                                    (BinaryOp.gt)
                                    (Expr.castOp
                                      (CastKind.uintCleanup)
                                      256
                                      (Expr.var "v"))
                                    (Expr.word 1000))
                                  (Stmt.revert
                                    "TooLarge"
                                    [Expr.var "v"])
                                  (Stmt.skip),
                                Stmt.assign
                                  (LValue.storage "total")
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
                                          (Expr.storageRead
                                            (StorageReadMode.ref)
                                            "total"
                                            []))
                                        (Expr.castOp
                                          (CastKind.uintCleanup)
                                          256
                                          (Expr.var "v"))))),
                                Stmt.returnValues
                                  [Expr.castOp
                                     (CastKind.uintCleanup)
                                     256
                                     (Expr.storageRead
                                       (StorageReadMode.ref)
                                       "total"
                                       [])]]],
                  dispatchId? := none },
                { name := "__internal_add(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "v", ty := Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := Ty.uint256, isStorageRef := false }],
                  body := Stmt.block
                            [Stmt.assign
                               (LValue.var "v")
                               (Expr.castOp
                                 (CastKind.uintCleanup)
                                 256
                                 (Expr.var "v")),
                             Stmt.skip,
                             Stmt.block
                               [Stmt.ifElse
                                  (Expr.binary
                                    (BinaryOp.gt)
                                    (Expr.castOp
                                      (CastKind.uintCleanup)
                                      256
                                      (Expr.var "v"))
                                    (Expr.word 1000))
                                  (Stmt.revert
                                    "TooLarge"
                                    [Expr.var "v"])
                                  (Stmt.skip),
                                Stmt.assign
                                  (LValue.storage "total")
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
                                          (Expr.storageRead
                                            (StorageReadMode.ref)
                                            "total"
                                            []))
                                        (Expr.castOp
                                          (CastKind.uintCleanup)
                                          256
                                          (Expr.var "v"))))),
                                Stmt.returnValues
                                  [Expr.castOp
                                     (CastKind.uintCleanup)
                                     256
                                     (Expr.storageRead
                                       (StorageReadMode.ref)
                                       "total"
                                       [])]]],
                  dispatchId? := none }] }

/-- The lowered external `add(uint256)`. -/
def addCore : FunctionDef :=
  match counterCore.functions with
  | _ :: f :: _ => f
  | _ => { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Examples.CounterCore

namespace VeritySolidCore.Examples.CounterCore.Check

open SolidCore.Solidity SolidCore.Solidity.TypeCheck
open VeritySolidCore.Examples.CounterSurface

/-- The front end on the imported surface unit. -/
def frontEnd : Except TypeError CheckedContract := do
  let prog ← CheckedProgram.fromSource importedSourceUnit
  CheckedProgram.contract prog "Counter"

#guard importedContractAccepted

#guard match frontEnd with
  | .ok c => toString (repr c.core) == toString (repr counterCore)
  | .error _ => false

end VeritySolidCore.Examples.CounterCore.Check
