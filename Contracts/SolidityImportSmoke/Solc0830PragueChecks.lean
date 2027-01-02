import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.Codegen

/-!
Smoke checks and located profile rejections for pinned `solc 0.8.30+commit.73712a01`
(`evmVersion := "prague"`, `viaIR := false` and `viaIR := true`, Refs #3051).
-/
namespace SolidityImportSmoke.Solc0830PragueChecks
open Compiler.CompilationModel Denote

solidity_profile legacy0830Prague where
  solc := "0.8.30+commit.73712a01"
  evmVersion := "prague"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile viaIR0830Prague where
  solc := "0.8.30+commit.73712a01"
  evmVersion := "prague"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import importedLegacy from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using legacy0830Prague
  contract Solc0830PragueFixture
  function counters(address)
  function accumulate(uint256)
  function readStep()

solidity_import importedViaIR from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using viaIR0830Prague
  contract Solc0830PragueFixture
  function counters(address)
  function accumulate(uint256)
  function readStep()

#guard importedLegacy.report.functions.all (·.denoteCovered)
#guard importedViaIR.report.functions.all (·.denoteCovered)
#guard (Compiler.CompilationModel.compile importedLegacy.model [0x1, 0x2, 0x3] .prague).isOk
#guard (Compiler.CompilationModel.compile importedViaIR.model [0x1, 0x2, 0x3] .prague).isOk

private def oracle := SolidityImport.Differential.oracle

private def stepFn (m : CompilationModel) (name : String) (args : List Nat)
    (st : Verity.ContractState) :
    Option (Bool × Option (List UInt8) × List Nat × Verity.ContractState) := do
  let fn ← m.functions.find? (·.name == name)
  let world := { st with sender := 0xCAFE }
  let r := denoteFunction oracle m fn { sender := 0xCAFE, functionSelector := 0, args } world
  let post := match bindExternalParams 0 fn.bindingParams args with
    | none => world
    | some bindings =>
        match execStmtList oracle (effectiveFields m)
            { world, bindings, errors := m.errors } fn.body with
        | .stop out | .continue out | .return _ out => out.world
        | .revert | .revertWithData _ | .invalid => world
  return (r.success, r.revertData, r.returnWords, post)

private def twoAccumulatesThenRead (m : CompilationModel) :
    Option (List Nat × List Nat × List Nat) := do
  let (true, none, w1, st1) ← stepFn m "accumulate" [7] Verity.defaultState | none
  let (true, none, w2, st2) ← stepFn m "accumulate" [5] st1 | none
  let (true, none, w3, _) ← stepFn m "readStep" [] st2 | none
  return (w1, w2, w3)

-- Call 1: transientStep = 7, counters[sender] = 7.
-- Call 2 (same tx transient state): transientStep = 12, counters[sender] = 19; readStep() = 12.
#guard twoAccumulatesThenRead importedLegacy.model == some ([7], [19], [12])
#guard twoAccumulatesThenRead importedViaIR.model == some ([7], [19], [12])

-- Checked 256-bit overflow on `0.8.30` reverts with `Panic(0x11)` on both pipelines.
private def maxUint256 : Nat := (1 <<< 256) - 1

private def overflowCheck (m : CompilationModel) : Option (Bool × Option (List UInt8)) := do
  let (_, _, _, st1) ← stepFn m "accumulate" [1] Verity.defaultState
  let (ok, rev, _, _) ← stepFn m "accumulate" [maxUint256] st1
  return (ok, rev)

#guard overflowCheck importedLegacy.model == some (false, some (panicBytes 0x11))
#guard overflowCheck importedViaIR.model == some (false, some (panicBytes 0x11))

-- Located rejections when requesting EVM versions beyond `prague` on `0.8.30`.
/--
error: evmVersion osaka is not supported for solc 0.8.30+commit.73712a01
-/
#guard_msgs in
solidity_import rejOsakaLegacy from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using { solc := "0.8.30+commit.73712a01", evmVersion := "osaka", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0830PragueFixture
  function readStep()

/--
error: evmVersion osaka is not supported for solc 0.8.30+commit.73712a01
-/
#guard_msgs in
solidity_import rejOsakaViaIR from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using { solc := "0.8.30+commit.73712a01", evmVersion := "osaka", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0830PragueFixture
  function readStep()

/--
error: evmVersion amsterdam is not supported for solc 0.8.30+commit.73712a01
-/
#guard_msgs in
solidity_import rejAmsterdam from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using { solc := "0.8.30+commit.73712a01", evmVersion := "amsterdam", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0830PragueFixture
  function readStep()

/--
error: this importer is pinned to solc 0.7.6+commit.7338295f or 0.8.38+commit.1835d247 or 0.8.35+commit.47b9dedd or 0.8.34+commit.80d5c536 or 0.8.33+commit.64118f21 or 0.8.30+commit.73712a01 or 0.8.28+commit.7893614a or 0.8.27+commit.40a35a09 or 0.8.26+commit.8a97fa7a or 0.8.24+commit.e11b9ed9 or 0.8.20+commit.a1b79de6 or 0.8.19+commit.7dd6d404 or 0.8.10+commit.fc410830, not 0.8.30+commit.deadbeef
-/
#guard_msgs in
solidity_import rejBadCommit from "Contracts/SolidityImportSmoke" entry "Solc0830PragueFixture.sol"
  using { solc := "0.8.30+commit.deadbeef", evmVersion := "prague", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0830PragueFixture
  function readStep()

end SolidityImportSmoke.Solc0830PragueChecks
