import Compiler.Proofs.GeneratedTransition

namespace Compiler.Proofs.GeneratedTransitionTest

open Compiler.CompilationModel
open Compiler.Proofs.GeneratedTransition

/-- True when every check passed; otherwise traces the label of the first failing check, which
`#guard` alone would not show. -/
private def passes : Except String Unit → Bool
  | .ok _ => true
  | .error msg => dbgTrace msg fun _ => false

private def expectTrue (label : String) (ok : Bool) : Except String Unit := do
  if !ok then
    throw s!"GeneratedTransition test failed: {label}"

private def transitionChecks : Except String Unit := do
  let summary := extract
    [ Stmt.require (Expr.gt (Expr.storage "totalSupply") (Expr.literal 0)) "nonzero"
    , Stmt.setMapping "balances" (Expr.param "account") (Expr.storage "totalSupply")
    , Stmt.emit "Transfer" [Expr.param "account", Expr.storage "totalSupply"] ]
  expectTrue "extracts reads" (summary.reads.contains "totalSupply")
  expectTrue "extracts writes" (summary.writes.contains "balances")
  expectTrue "extracts guards" (summary.guards.contains "nonzero")
  expectTrue "extracts events" (summary.events.contains "Transfer")
  expectTrue "non-empty summary reports isNonEmpty" summary.isNonEmpty
  expectTrue "empty summary is not isNonEmpty" (!(extract []).isNonEmpty)
  let failingRequireError := extract
    [Stmt.requireError (Expr.literal 0) "InsufficientBalance" [Expr.storage "balance"]]
  expectTrue "failing requireError includes payload storage reads"
    (failingRequireError.reads.contains "balance")
  let literalRequireError := extract
    [Stmt.requireError (Expr.literal 0) "InsufficientBalance" [Expr.literal 1]]
  expectTrue "literal requireError payload remains read-free" literalRequireError.reads.isEmpty

#guard passes transitionChecks

end Compiler.Proofs.GeneratedTransitionTest
