import VeritySolidCore.Direct.Examples.ImportedGuardedSurface

/-! SolidCore's lowering of the imported guard-and-returns contract (`ImportedGuardedSurface`): the literal was
produced by evaluating SolidCore's front end (`CheckedProgram.fromSource`, then
`CheckedProgram.contract?`) once; the `#guard` re-runs it at build time. -/

set_option maxRecDepth 20000

namespace VeritySolidCore.Direct.Examples.ImportedGuardedCore

open SolidCore.Solidity.Source

def core : Contract :=
{ storageFields := [],
  immutableFields := [],
  eventDecls := [],
  errorDecls := [{ name := "TooLarge", selector := 525163198, fields := [SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Overflowed",
                   selector := 4090281728,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "NarrowCast.Overflowed",
                   selector := 4090281728,
                   fields := [SolidCore.Solidity.Source.Ty.uint256, SolidCore.Solidity.Source.Ty.uint256] },
                 { name := "Guarded.TooLarge",
                   selector := 525163198,
                   fields := [SolidCore.Solidity.Source.Ty.uint256] }],
  functions := [{ name := "narrow",
                  selector? := some 247161224,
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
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
                                        (SolidCore.Solidity.Source.Expr.var "x"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret___library_NarrowCast_toU32_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_NarrowCast_toU32_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_NarrowCast_toU32_0"]
                                       "__internal___library_NarrowCast_toU32(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_NarrowCast_toU32_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCast)
                                       32
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")))]]],
                  dispatchId? := none },
                { name := "narrowPlus",
                  selector? := some 858470182,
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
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
                                        (SolidCore.Solidity.Source.Expr.var "x"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret___library_NarrowCast_toU32_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_NarrowCast_toU32_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_NarrowCast_toU32_0"]
                                       "__internal___library_NarrowCast_toU32(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_NarrowCast_toU32_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "y"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCast)
                                       32
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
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
                                           (SolidCore.Solidity.Source.Expr.var "y"))
                                         (SolidCore.Solidity.Source.Expr.word 1)))]]],
                  dispatchId? := none },
                { name := "named",
                  selector? := some 2155949863,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "r", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "r")
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.var "x"))]],
                  dispatchId? := none },
                { name := "captured",
                  selector? := some 3839325803,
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_arg0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_param0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_mod_arg0"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_arg1"
                                  (some (SolidCore.Solidity.Source.Expr.word 10)),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_param1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_mod_arg1"))),
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.ifElse
                                     (SolidCore.Solidity.Source.Expr.binary
                                       (SolidCore.Solidity.Source.BinaryOp.gt)
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "_sol_mod_param0"))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "_sol_mod_param1")))
                                     (SolidCore.Solidity.Source.Stmt.revert
                                       "TooLarge"
                                       [SolidCore.Solidity.Source.Expr.var "_sol_mod_param0"])
                                     (SolidCore.Solidity.Source.Stmt.skip),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.word 7]])]]],
                  dispatchId? := none },
                { name := "__internal_narrow(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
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
                                        (SolidCore.Solidity.Source.Expr.var "x"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret___library_NarrowCast_toU32_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_NarrowCast_toU32_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_NarrowCast_toU32_0"]
                                       "__internal___library_NarrowCast_toU32(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_NarrowCast_toU32_0")],
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCast)
                                       32
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0")))]]],
                  dispatchId? := none },
                { name := "__internal_narrowPlus(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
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
                                        (SolidCore.Solidity.Source.Expr.var "x"))),
                                   SolidCore.Solidity.Source.Stmt.varDecl
                                     (SolidCore.Solidity.Source.Ty.uint256)
                                     "_ret___library_NarrowCast_toU32_0"
                                     none,
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret___library_NarrowCast_toU32_0"]
                                     (SolidCore.Solidity.Source.Stmt.internalCall
                                       ["_ret___library_NarrowCast_toU32_0"]
                                       "__internal___library_NarrowCast_toU32(uint256)#[SolidCore.Solidity.Ty.uint 256]"
                                       [SolidCore.Solidity.Source.Expr.var "_ic_arg_0"]),
                                   SolidCore.Solidity.Source.Stmt.assign
                                     (SolidCore.Solidity.Source.LValue.var "_sol_hoist_0")
                                     (SolidCore.Solidity.Source.Expr.var "_ret___library_NarrowCast_toU32_0")],
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "y"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCast)
                                       32
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         32
                                         (SolidCore.Solidity.Source.Expr.var "_sol_hoist_0"))))),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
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
                                           (SolidCore.Solidity.Source.Expr.var "y"))
                                         (SolidCore.Solidity.Source.Expr.word 1)))]]],
                  dispatchId? := none },
                { name := "__internal_named(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "x", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "r", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "x")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "x")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.assign
                                  (SolidCore.Solidity.Source.LValue.var "r")
                                  (SolidCore.Solidity.Source.Expr.castOp
                                    (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                    256
                                    (SolidCore.Solidity.Source.Expr.var "x"))]],
                  dispatchId? := none },
                { name := "__internal_captured(uint256)#[SolidCore.Solidity.Ty.uint 256]",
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
                               [SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_arg0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "x"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_param0"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_mod_arg0"))),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_arg1"
                                  (some (SolidCore.Solidity.Source.Expr.word 10)),
                                SolidCore.Solidity.Source.Stmt.varDecl
                                  (SolidCore.Solidity.Source.Ty.uint256)
                                  "_sol_mod_param1"
                                  (some (SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                     256
                                     (SolidCore.Solidity.Source.Expr.var "_sol_mod_arg1"))),
                                SolidCore.Solidity.Source.Stmt.block
                                  [SolidCore.Solidity.Source.Stmt.ifElse
                                     (SolidCore.Solidity.Source.Expr.binary
                                       (SolidCore.Solidity.Source.BinaryOp.gt)
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "_sol_mod_param0"))
                                       (SolidCore.Solidity.Source.Expr.castOp
                                         (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                         256
                                         (SolidCore.Solidity.Source.Expr.var "_sol_mod_param1")))
                                     (SolidCore.Solidity.Source.Stmt.revert
                                       "TooLarge"
                                       [SolidCore.Solidity.Source.Expr.var "_sol_mod_param0"])
                                     (SolidCore.Solidity.Source.Stmt.skip),
                                   SolidCore.Solidity.Source.Stmt.captureReturn
                                     ["_ret0"]
                                     (SolidCore.Solidity.Source.Stmt.block
                                       [SolidCore.Solidity.Source.Stmt.returnValues
                                          [SolidCore.Solidity.Source.Expr.word 7]])]]],
                  dispatchId? := none },
                { name := "__internal___library_NarrowCast_toU32(uint256)#[SolidCore.Solidity.Ty.uint 256]",
                  selector? := none,
                  payable := false,
                  params := [{ name := "value", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  paramAbiCleanups := [SolidCore.Solidity.Source.AbiCleanup.uint 256],
                  returns := [{ name := "_ret0", ty := SolidCore.Solidity.Source.Ty.uint256, isStorageRef := false }],
                  body := SolidCore.Solidity.Source.Stmt.block
                            [SolidCore.Solidity.Source.Stmt.assign
                               (SolidCore.Solidity.Source.LValue.var "value")
                               (SolidCore.Solidity.Source.Expr.castOp
                                 (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                 256
                                 (SolidCore.Solidity.Source.Expr.var "value")),
                             SolidCore.Solidity.Source.Stmt.skip,
                             SolidCore.Solidity.Source.Stmt.block
                               [SolidCore.Solidity.Source.Stmt.ifElse
                                  (SolidCore.Solidity.Source.Expr.binary
                                    (SolidCore.Solidity.Source.BinaryOp.gt)
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.var "value"))
                                    (SolidCore.Solidity.Source.Expr.castOp
                                      (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                      256
                                      (SolidCore.Solidity.Source.Expr.word 4294967295)))
                                  (SolidCore.Solidity.Source.Stmt.revert
                                    "Overflowed"
                                    [SolidCore.Solidity.Source.Expr.word 32,
                                     SolidCore.Solidity.Source.Expr.var "value"])
                                  (SolidCore.Solidity.Source.Stmt.skip),
                                SolidCore.Solidity.Source.Stmt.returnValues
                                  [SolidCore.Solidity.Source.Expr.castOp
                                     (SolidCore.Solidity.Source.CastKind.uintCast)
                                     32
                                     (SolidCore.Solidity.Source.Expr.castOp
                                       (SolidCore.Solidity.Source.CastKind.uintCleanup)
                                       256
                                       (SolidCore.Solidity.Source.Expr.var "value"))]]],
                  dispatchId? := none }] }

#guard match SolidCore.Solidity.TypeCheck.CheckedProgram.fromSource VeritySolidCore.Direct.Examples.ImportedGuardedSurface.importedSourceUnit with
  | .ok p => match SolidCore.Solidity.TypeCheck.CheckedProgram.contract? p "Guarded" with
    | some c => reprStr c.core == reprStr core
    | none => false
  | .error _ => false

/-- The lowered external function named `n`. -/
def coreFn (n : String) : FunctionDef :=
  (core.functions.find? (·.name == n)).getD
    { name := "", selector? := none, params := [], returns := [], body := .skip }

end VeritySolidCore.Direct.Examples.ImportedGuardedCore
