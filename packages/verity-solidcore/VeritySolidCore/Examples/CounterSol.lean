import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

/-!
# The example counter, as Verity's `ReifyJson` reads it

`counterSol` is the `SolContract` that `ReifyJson.reifyStandardJson` produces from
solc 0.8.35's standard-JSON output for `Counter.sol` (`Counter.out.json`, AST and
storage layout; generated with `viaIR`, optimizer off). The literal was rendered
once with `ReifyJson.renderSolContractLean`; the `#guard` re-runs the reifier on
the embedded JSON at build time and checks that it still yields this literal.

Note: SolAST models only user-written functions; the public getter `total()`
that solc (and SolidCore's lowering) synthesise for `uint256 public total` has
no SolAST function, so the bridge relates `add` only.
-/

namespace VeritySolidCore.Examples.CounterSol

open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST

/-- The reified `add(uint256)`. -/
def addSol : SolFunction :=
  { name := "add"
    selector := (some 268690130)
    visibility := .external_
    isPayable := false
    isView := false
    isPure := false
    params := [{ name := "v", ty := (.uintN 256) }]
    returns := [{ name := "", ty := (.uintN 256) }]
    modifiers := []
    body := [
      (.ifStmt (.binOp .gt (.uintN 256) false (.var "v" (.uintN 256))
          (.lit (Word.ofNatModulo 1000) (.uintN 256))) [
        (.revertError "TooLarge" [(.var "v" (.uintN 256))])
      ] []),
      (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256)
        (.binOp .add (.uintN 256) true
          (.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256))
          (.var "v" (.uintN 256)))),
      (.returnStmts [(.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none
        (.uintN 256))])
    ] }

/-- The reified contract. -/
def counterSol : SolContract :=
  { name := "Counter"
    solcVersion := "0.8.35"
    structs := []
    errors := [{ name := "TooLarge", params := [.uint256] }]
    immutables := []
    modifiers := []
    functions := [addSol] }

end VeritySolidCore.Examples.CounterSol

namespace VeritySolidCore.Examples.CounterSol.Check

open Compiler.Proofs.SolidityImport.SolAST.ReifyJson
open VeritySolidCore.Examples.CounterSol

/-- solc 0.8.35 standard-JSON output for `Counter.sol`. -/
def standardJson : String := include_str "Counter.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match reifyStandardJson json "Counter" with
      | .ok c => toString (repr c) == toString (repr counterSol)
      | .error _ => false
  | .error _ => false

end VeritySolidCore.Examples.CounterSol.Check
