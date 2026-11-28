import AxiomAudit
import UnionAxiomsFixture.Good
import UnionAxiomsFixture.Bad
import UnionAxiomsFixture.ViaDep
import UnionAxiomsFixture.NativeAndAttrs
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr

/-!
Copyright (c) 2025 skbaek
Copyright (c) 2025 Thomas Marchand

Released under the MIT License. Derived from Jaune's `scripts/UnionAxiomsControls.lean`
with Verity multi-prefix, native-codegen, `bv_decide`, compiler-attribute, and
reverse-reachability controls.

# Controls for `#union_axioms_of_modules` and `exactAxiomsForRoots`

Each control fails the default `Assurance` build if the behaviour it pins
changes, because `#guard_msgs` must see exactly the expected outcome: a compliant
population passes, a root reaching a non-allowed axiom fails and is located, and
an empty population fails closed. The fixtures are `UnionAxiomsFixture.Good`,
`UnionAxiomsFixture.Bad`, `UnionAxiomsFixture.ViaDep`, and
`UnionAxiomsFixture.NativeAndAttrs`.

The controls that call the walker's functions directly (the exact union and roots
of `Good`, a reached constant absent from the environment, and the
`native_decide`/`bv_decide`/compiler-attribute/reverse-reachability controls on
`NativeAndAttrs`) are `scripts/AxiomAuditControls.lean`, an executable run on this
module's environment by `make lean-checks` and CI (`lake exe audit-controls`).
-/

open Jaune.AxiomAudit Lean Elab Command

-- A compliant population passes (default allowed set)…
#guard_msgs (drop info) in
#union_axioms_of_modules UnionAxiomsFixture.Good

-- An explicit allowed list is honoured, and the empty list allows nothing.
#guard_msgs (drop info) in
#union_axioms_of_modules UnionAxiomsFixture.Good [propext]

/--
error: #union_axioms_of_modules: UnionAxiomsFixture.Good reaches axioms outside #[]: #[propext]
  propext <- root goodExt: goodExt -> propext
  propext <- root GoodTree.node.injEq: GoodTree.node.injEq -> Eq.propIntro -> propext
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.Good []

-- A root reaching a non-allowed axiom fails, and the axiom and its roots are named.
/--
error: #union_axioms_of_modules: UnionAxiomsFixture.Bad reaches axioms outside #[Classical.choice, Quot.sound, propext]: #[badAx]
  badAx is itself a root
  badAx <- root viaBad: viaBad -> badAx
  badAx <- root chainedBad: chainedBad -> viaBad -> badAx
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.Bad

-- Axioms outside the population are found across its boundary: `depAx` only
-- through the constructor of an inductive the population mentions, `depAx2`
-- only through a private theorem.
/--
error: #union_axioms_of_modules: UnionAxiomsFixture.ViaDep reaches axioms outside #[Classical.choice, Quot.sound, propext]: #[depAx, depAx2]
  depAx <- root useDep: useDep -> DepInd -> DepInd.mk -> depAx
  depAx2 <- root _private.UnionAxiomsFixture.ViaDep.0.hiddenDep: _private.UnionAxiomsFixture.ViaDep.0.hiddenDep -> depAx2
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.ViaDep

-- An empty population fails closed: no such module, and a name that is only a
-- textual (not component-wise) prefix of a module.
/--
error: #union_axioms_of_modules: no constants found for UnionAxiomsFixture.Nope (0 matching modules, 0 roots); an empty population audits nothing
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.Nope

/--
error: #union_axioms_of_modules: no constants found for UnionAxiomsFixture.Goo (0 matching modules, 0 roots); an empty population audits nothing
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.Goo

-- Multi-prefix `#union_axioms_of_modules` audits the combined population in one walk.
#guard_msgs (drop info) in
#union_axioms_of_modules UnionAxiomsFixture.Good, UnionAxiomsFixture.Dep [propext, depAx, depAx2]

/--
error: #union_axioms_of_modules: UnionAxiomsFixture.Good, UnionAxiomsFixture.Bad reaches axioms outside #[Classical.choice, Quot.sound, propext]: #[badAx]
  badAx is itself a root
  badAx <- root viaBad: viaBad -> badAx
  badAx <- root chainedBad: chainedBad -> viaBad -> badAx
-/
#guard_msgs in
#union_axioms_of_modules UnionAxiomsFixture.Good, UnionAxiomsFixture.Bad

