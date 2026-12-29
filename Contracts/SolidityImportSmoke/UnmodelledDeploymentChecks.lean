import Compiler.SolidityImport.Import

/-!
Deployment code the model leaves out (`UnmodelledDeployment.sol`, #3265 B01).

The synthesized constructor only installs the immutables the importer binds. Every other effect
of deployment (constructor statements along the inheritance chain, constructor modifiers,
base-constructor arguments, state variable initializers) is listed, located, in
`report.unmodelledDeployment`. An import of such a contract warns unless it says
`deployment_not_modelled`, and that clause fails on a contract whose deployment is modelled.
-/
namespace SolidityImportSmoke.UnmodelledDeploymentChecks

solidity_profile unmodelledDeployment where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

/-- The sites of a report, without the reasons. -/
private def sites (r : Compiler.CompilationModel.SolidityImport.ImportReport) :
    List (String × Nat × Nat × String × String) :=
  r.unmodelledDeployment.map fun d => (d.file, d.line, d.column, d.kind, d.contract)

private def has (text needle : String) : Bool := (text.splitOn needle).length > 1

-- Without the clause the import warns, naming every site.
/--
warning: deployment not modelled: 2 site(s) of CtorWrites's deployment code have effects the model's constructor does not perform; a property of the deployed initial state does not follow from the model
  UnmodelledDeployment.sol:13:9 ExpressionStatement: constructor statement is not modelled (in CtorWrites)
  UnmodelledDeployment.sol:14:9 ExpressionStatement: constructor statement is not modelled (in CtorWrites)
add `deployment_not_modelled` after the contract clause to acknowledge it
-/
#guard_msgs in
solidity_import ctorWritesWarned from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract CtorWrites

-- With it the import is silent, and the report still lists the sites.
#guard_msgs in
solidity_import ctorWrites from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract CtorWrites
  deployment_not_modelled

#guard sites ctorWrites.report ==
  [("UnmodelledDeployment.sol", 13, 9, "ExpressionStatement", "CtorWrites"),
   ("UnmodelledDeployment.sol", 14, 9, "ExpressionStatement", "CtorWrites")]
#guard ctorWrites.report == ctorWritesWarned.report
#guard has ctorWrites.report.toText
  ("\ndeployment not modelled UnmodelledDeployment.sol:13:9 ExpressionStatement in CtorWrites: " ++
    "constructor statement is not modelled\n")
-- The model's constructor is still the importer's: nothing to install here.
#guard ctorWrites.model.constructor.isNone

-- An empty constructor and an immutables-only deployment are modelled: nothing is reported,
-- nothing is said.
#guard_msgs in
solidity_import emptyCtor from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract EmptyCtor
#guard emptyCtor.report.unmodelledDeployment.isEmpty

#guard_msgs in
solidity_import immutablesOnly from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract ImmutablesOnly
#guard immutablesOnly.report.unmodelledDeployment.isEmpty
#guard immutablesOnly.model.immutables.length == 3

-- The clause cannot outlive the code it acknowledges.
/--
error: deployment_not_modelled: every effect of EmptyCtor's deployment code is modelled; remove the clause
-/
#guard_msgs in
solidity_import emptyCtorAcknowledged from "Contracts/SolidityImportSmoke"
  entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract EmptyCtor
  deployment_not_modelled

-- An internal call that locks initialization.
solidity_import disabledInitializers from "Contracts/SolidityImportSmoke"
  entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract DisabledInitializers
  deployment_not_modelled
#guard sites disabledInitializers.report ==
  [("UnmodelledDeployment.sol", 47, 9, "ExpressionStatement", "DisabledInitializers")]

-- Only an inherited constructor: the site is in the base.
solidity_import inheritedOnly from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract InheritedOnly
  deployment_not_modelled
#guard sites inheritedOnly.report ==
  [("UnmodelledDeployment.sol", 60, 9, "ExpressionStatement", "SeededBase")]

-- Base first, then the base-constructor arguments, the modifier and the `require`.
solidity_import guardedCtor from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract GuardedCtor
  deployment_not_modelled
#guard sites guardedCtor.report ==
  [("UnmodelledDeployment.sol", 76, 9, "ExpressionStatement", "CountingBase"),
   ("UnmodelledDeployment.sol", 80, 25, "InheritanceSpecifier", "GuardedCtor"),
   ("UnmodelledDeployment.sol", 88, 28, "ModifierInvocation", "GuardedCtor"),
   ("UnmodelledDeployment.sol", 89, 9, "ExpressionStatement", "GuardedCtor")]

-- A non-zero initializer is a deployment write; `0`, `false` and a constant are not.
solidity_import initializers from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract Initializers
  deployment_not_modelled
#guard sites initializers.report ==
  [("UnmodelledDeployment.sol", 104, 5, "VariableDeclaration", "Initializers")]

-- The string literals `"0"` and `"false"` are not zero.
solidity_import textInitializers from "Contracts/SolidityImportSmoke"
  entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract TextInitializers
  deployment_not_modelled
#guard sites textInitializers.report ==
  [("UnmodelledDeployment.sol", 160, 5, "VariableDeclaration", "TextInitializers"),
   ("UnmodelledDeployment.sol", 161, 5, "VariableDeclaration", "TextInitializers")]

-- A bound immutable whose computation also writes storage.
solidity_import immutableWithEffect from "Contracts/SolidityImportSmoke"
  entry "UnmodelledDeployment.sol"
  using unmodelledDeployment
  contract ImmutableWithEffect
  deployment_not_modelled
#guard sites immutableWithEffect.report ==
  [("UnmodelledDeployment.sol", 145, 9, "ExpressionStatement", "ImmutableWithEffect")]

end SolidityImportSmoke.UnmodelledDeploymentChecks
