import Compiler.SolidityImport.Import
import Compiler.CompileDriverCommon
import Contracts.SolidityImportSmoke.DelegatecallProxyGateFreeModel

/-!
Every imported DELEGATECALL reaches the proxy / upgradeability trust gate (#3265). The importer
lowers Solidity `target.delegatecall(data)`, inline-assembly `delegatecall(...)` and
`address(this).delegatecall(data)` to the closed `YulMemoryDelegateCall` transport, an `.ecm`
statement with no `.delegatecall` expression. The checks below pin, on the imported models of
`DelegatecallProxyGate.sol`:

* `proxyUpgradeabilityGateFailure?`, the decision `--deny-proxy-upgradeability` throws on, refuses
  the contract and names every root that delegates, in a function body, a nested branch, an
  inlined internal helper and the fallback; the delegate-free twin passes;
* `--deny-low-level-mechanics` (`lowLevelMechanicsGateFailure?`) refuses it as well;
* the JSON trust report lists `delegatecall` under `notModeledProxyUpgradeability` for the contract
  and for each usage site.

The contract is also the canonical `spec` of this module, so the CLI path can be run by hand:
`verity-compiler --module Contracts.SolidityImportSmoke.DelegatecallProxyGateChecks
--deny-proxy-upgradeability`.
-/

namespace Contracts.SolidityImportSmoke.DelegatecallProxyGateChecks

open Compiler.CompilationModel
open Compiler.CompileDriverCommon

solidity_import imported from "Contracts/SolidityImportSmoke" entry "DelegatecallProxyGate.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract DelegatecallProxyGate
  function setImplementation(address)
  function highLevel(address,bytes)
  function inlineAssembly(address,bytes)
  function selfDelegate(bytes)
  function forwardStored(bytes)
  function nested(address,bytes,bool)
  function viaHelper(address,bytes)
  function fallback()

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "DelegatecallProxyGate.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract DelegatecallProxyGate
  function setImplementation(address)
  function highLevel(address,bytes)
  function inlineAssembly(address,bytes)
  function selfDelegate(bytes)
  function forwardStored(bytes)
  function nested(address,bytes,bool)
  function viaHelper(address,bytes)
  function fallback()

/-- The canonical spec the compiler CLI's `--module` loader evaluates. -/
def spec : CompilationModel := imported.model

private def free : CompilationModel :=
  Contracts.SolidityImportSmoke.DelegatecallProxyGateFreeModel.spec

private def contains (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- The roots that delegate, each through a different spelling or position. -/
private def delegatingRoots : List String :=
  ["highLevel", "inlineAssembly", "selfDelegate", "forwardStored", "nested", "viaHelper",
    "fallback"]

/-- `--deny-proxy-upgradeability` refuses `model` and its message names `root` as a usage site. -/
private def proxyGateNames (model : CompilationModel) (root : String) : Bool :=
  match proxyUpgradeabilityGateFailure? [model] with
  | some msg => contains msg s!"- {model.name} [function:{root}]: delegatecall"
  | none => false

/-- `--deny-low-level-mechanics` refuses `model` and names `root` with `delegatecall`. -/
private def lowLevelGateNames (model : CompilationModel) (root : String) : Bool :=
  match lowLevelMechanicsGateFailure? [model] with
  | some msg =>
      (msg.splitOn "\n").any fun line =>
        line.startsWith s!"- {model.name} [function:{root}]: " && contains line "delegatecall"
  | none => false

#guard delegatingRoots.all (proxyGateNames spec)
#guard delegatingRoots.all (proxyGateNames legacy.model)
#guard delegatingRoots.all (lowLevelGateNames spec)
#guard delegatingRoots.all (lowLevelGateNames legacy.model)

-- The storage-only root is not a proxy usage site.
#guard !(emitProxyUpgradeabilityUsageSiteLines [spec]).any
  (contains · "[function:setImplementation]")

-- The delegate-free twin passes both gates and reports no proxy mechanic.
#guard (proxyUpgradeabilityGateFailure? [free]).isNone
#guard (lowLevelMechanicsGateFailure? [free]).isNone
#guard collectProxyUpgradeabilityMechanics free == []

-- The JSON trust report carries the boundary for the contract and for each delegating site.
private def report : String := emitTrustReportJson [spec]

#guard collectProxyUpgradeabilityMechanics spec == ["delegatecall"]
#guard contains report "\"notModeledProxyUpgradeability\":[\"delegatecall\"]"
/-- The usage-site object of `root` in `report` lists `delegatecall` as a proxy mechanic. -/
private def siteReportsProxy (root : String) : Bool :=
  match report.splitOn s!"\"kind\":\"function\",\"name\":\"{root}\"" with
  | [_, rest] =>
      contains ((rest.splitOn "\"kind\":").headD "")
        "\"notModeledProxyUpgradeability\":[\"delegatecall\"]"
  | _ => false

#guard delegatingRoots.all siteReportsProxy
#guard !siteReportsProxy "setImplementation"
#guard contains (emitTrustReportJson [free]) "\"notModeledProxyUpgradeability\":[]"

end Contracts.SolidityImportSmoke.DelegatecallProxyGateChecks
