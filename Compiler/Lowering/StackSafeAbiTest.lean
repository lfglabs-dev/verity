import Compiler.Lowering.StackSafeAbi

namespace Compiler.Lowering.StackSafeAbiTest

open Compiler.ABI.Frame
open Compiler.CompilationModel
open Compiler.Lowering.StackSafeAbi
open Compiler.Yul

/-- True when every check passed; otherwise traces the label of the first failing check, which
`#guard` alone would not show. -/
private def passes : Except String Unit → Bool
  | .ok _ => true
  | .error msg => dbgTrace msg fun _ => false

private def expectTrue (label : String) (ok : Bool) : Except String Unit := do
  if !ok then
    throw s!"stack safe ABI test failed: {label}"

private def bigStaticPayload : List FrameField :=
  [ { name := "toId", ty := .bytes32, source := .calldata }
  , { name := "toMarket", ty := .tuple [.address, .uint256, .uint256, .address], source := .calldata }
  , { name := "units", ty := .tuple [.uint256, .uint256, .uint256], source := .calldata } ]

private def smallStaticPayload : List FrameField :=
  [ { name := "id", ty := .bytes32, source := .calldata }
  , { name := "amount", ty := .uint256, source := .calldata } ]

private def countMstores : List YulStmt → Nat :=
  List.length ∘ List.filter (fun stmt =>
    match stmt with
    | .exprStmt (.call "mstore" _) => true
    | _ => false)

private def returnsBytes (bytes : Nat) : List YulStmt → Bool :=
  fun stmts => stmts.any fun stmt =>
    match stmt with
    | .exprStmt (.call "return" [.lit 0, .lit n]) => n == bytes
    | _ => false

private def callsWithInputBytes (bytes : Nat) : List YulStmt → Bool :=
  fun stmts => stmts.any fun stmt =>
    match stmt with
    | .let_ _ (.call "call" [_gas, _target, _value, .lit 0, .lit n, _out, _outSize]) => n == bytes
    | _ => false

private def logsWithDataBytes (bytes : Nat) : List YulStmt → Bool :=
  fun stmts => stmts.any fun stmt =>
    match stmt with
    | .exprStmt (.call "log1" [.lit 0, .lit n, .lit topic]) => n == bytes && topic != 0
    | _ => false

private def loweringChecks : Except String Unit := do
  match lowerEvent "Take" bigStaticPayload with
  | .ok ev => expectTrue "event lowering uses memory pointer" (usesPointerAbi ev)
  | .error err => throw err
  match lowerExternalCall "callback" (YulExpr.ident "target") (YulExpr.lit 0) bigStaticPayload with
  | .ok call => expectTrue "external-call lowering uses memory pointer" (usesPointerAbi call)
  | .error err => throw err
  match lowerDynamicReturn "dynamicReturn" bigStaticPayload with
  | .ok ret => expectTrue "dynamic return lowering uses memory pointer" (usesPointerAbi ret)
  | .error err => throw err
  match lowerFrameSpilled "toMarket" bigStaticPayload with
  | .ok lowered => expectTrue "frame-spilled lowering allocates memory early" (!lowered.prologue.isEmpty && lowered.args.length == 2)
  | .error err => throw err
  match lowerDynamicReturn "dynamicUnsupported" [{ name := "payload", ty := .bytes, source := .calldata, tailBytes := 64 }] with
  | .ok _ => throw "dynamic ABI frame unexpectedly lowered"
  | .error _ => expectTrue "dynamic ABI frames are rejected until runtime-sized lowering exists" true
  match lowerEvent "SmallStatic" smallStaticPayload with
  | .ok ev =>
      expectTrue "inline event lowering stores payload" (countMstores ev == 2)
      expectTrue "inline event lowering logs payload bytes" (logsWithDataBytes 64 ev)
  | .error err => throw err
  match lowerExternalCall "smallCallback" (YulExpr.ident "target") (YulExpr.lit 0) smallStaticPayload with
  | .ok call =>
      expectTrue "inline external-call lowering stores payload" (countMstores call == 2)
      expectTrue "inline external-call lowering passes payload bytes" (callsWithInputBytes 64 call)
  | .error err => throw err
  match lowerDynamicReturn "smallReturn" smallStaticPayload with
  | .ok ret =>
      expectTrue "inline dynamic return lowering stores payload" (countMstores ret == 2)
      expectTrue "inline dynamic return lowering returns payload bytes" (returnsBytes 64 ret)
  | .error err => throw err

#guard passes loweringChecks

end Compiler.Lowering.StackSafeAbiTest
