import Lean

/-!
# `solidcore_simps`: the curated simp set for SolidCore's interpreter

Registered in its own module (Lean requires the attribute to exist before any
module tags a lemma with it). Lemmas tagged `@[solidcore_simps]` are small,
`rfl`-or-near-`rfl` facts about the `SolI` interaction monad, the `Except`
helpers SolidCore lifts into it, and word arithmetic normal forms. Step lemmas
about the interpreter itself (`Expr.evalFuel`, `Stmt.eval`) are NOT in this set:
they are stated as reusable theorems with explicit hypotheses in
`VeritySolidCore.Core.ExprSteps` / `StmtSteps`, so downstream proofs never
unfold the interpreter directly.

Extending: add a lemma to `VeritySolidCore.Core.SimpSet` (or a new module that
imports it) and tag it `@[solidcore_simps]`; use the set as
`simp only [solidcore_simps, ...]`.
-/

register_simp_attr solidcore_simps
