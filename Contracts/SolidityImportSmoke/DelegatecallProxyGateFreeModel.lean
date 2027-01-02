import Compiler.SolidityImport.Import

/-!
The DELEGATECALL-free twin of `DelegatecallProxyGate.sol`, as a canonical `spec` so the compiler
CLI can load it with `--module Contracts.SolidityImportSmoke.DelegatecallProxyGateFreeModel`:
`--deny-proxy-upgradeability` and `--deny-low-level-mechanics` accept it
(`DelegatecallProxyGateChecks`).
-/

namespace Contracts.SolidityImportSmoke.DelegatecallProxyGateFreeModel

open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "DelegatecallProxyGate.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract DelegatecallProxyGateFree
  function setImplementation(address)
  function current()

/-- The canonical spec the compiler CLI's `--module` loader evaluates. -/
def spec : CompilationModel := imported.model

end Contracts.SolidityImportSmoke.DelegatecallProxyGateFreeModel
