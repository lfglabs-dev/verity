import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke checks and located profile rejections for pinned `solc` releases added in #2836:
- `0.8.19+commit.7dd6d404` (`paris`, `hasNoImportCallbackFlag := false`)
- `0.8.20+commit.a1b79de6` (`shanghai`, `hasNoImportCallbackFlag := false`)
- `0.8.24+commit.e11b9ed9` (`cancun`, `hasNoImportCallbackFlag := true`)
- `0.8.33+commit.64118f21` (`osaka`, `hasNoImportCallbackFlag := true`)

Each fixture uses an exact pragma (`=0.8.19`, `=0.8.20`, `=0.8.24`, `=0.8.33`) so it is
accepted only by its matching release, exercised across both `viaIR := false` and
`viaIR := true`.
-/
namespace SolidityImportSmoke.SolcPinnedReleases2836Checks
open Compiler.CompilationModel Denote

solidity_profile legacy0819Paris where
  solc := "0.8.19+commit.7dd6d404"
  evmVersion := "paris"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile viaIR0819Paris where
  solc := "0.8.19+commit.7dd6d404"
  evmVersion := "paris"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile legacy0820Shanghai where
  solc := "0.8.20+commit.a1b79de6"
  evmVersion := "shanghai"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile viaIR0820Shanghai where
  solc := "0.8.20+commit.a1b79de6"
  evmVersion := "shanghai"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile legacy0824Cancun where
  solc := "0.8.24+commit.e11b9ed9"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile viaIR0824Cancun where
  solc := "0.8.24+commit.e11b9ed9"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile legacy0833Osaka where
  solc := "0.8.33+commit.64118f21"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile viaIR0833Osaka where
  solc := "0.8.33+commit.64118f21"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import imported0819Legacy from "Contracts/SolidityImportSmoke" entry "Solc0819ParisFixture.sol"
  using legacy0819Paris
  contract Solc0819ParisFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0819ViaIR from "Contracts/SolidityImportSmoke" entry "Solc0819ParisFixture.sol"
  using viaIR0819Paris
  contract Solc0819ParisFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0820Legacy from "Contracts/SolidityImportSmoke" entry "Solc0820ShanghaiFixture.sol"
  using legacy0820Shanghai
  contract Solc0820ShanghaiFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0820ViaIR from "Contracts/SolidityImportSmoke" entry "Solc0820ShanghaiFixture.sol"
  using viaIR0820Shanghai
  contract Solc0820ShanghaiFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0824Legacy from "Contracts/SolidityImportSmoke" entry "Solc0824CancunFixture.sol"
  using legacy0824Cancun
  contract Solc0824CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0824ViaIR from "Contracts/SolidityImportSmoke" entry "Solc0824CancunFixture.sol"
  using viaIR0824Cancun
  contract Solc0824CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0833Legacy from "Contracts/SolidityImportSmoke" entry "Solc0833OsakaFixture.sol"
  using legacy0833Osaka
  contract Solc0833OsakaFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0833ViaIR from "Contracts/SolidityImportSmoke" entry "Solc0833OsakaFixture.sol"
  using viaIR0833Osaka
  contract Solc0833OsakaFixture
  function balances(address)
  function total()
  function deposit(uint256)

#guard imported0819Legacy.report.functions.all (·.denoteCovered)
#guard imported0819ViaIR.report.functions.all (·.denoteCovered)
#guard imported0820Legacy.report.functions.all (·.denoteCovered)
#guard imported0820ViaIR.report.functions.all (·.denoteCovered)
#guard imported0824Legacy.report.functions.all (·.denoteCovered)
#guard imported0824ViaIR.report.functions.all (·.denoteCovered)
#guard imported0833Legacy.report.functions.all (·.denoteCovered)
#guard imported0833ViaIR.report.functions.all (·.denoteCovered)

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

private def twoDepositsThenTotal (m : CompilationModel) :
    Option (List Nat × List Nat × List Nat) := do
  let (true, none, w1, st1) ← stepFn m "deposit" [7] Verity.defaultState | none
  let (true, none, w2, st2) ← stepFn m "deposit" [5] st1 | none
  let (true, none, w3, _) ← stepFn m "total" [] st2 | none
  return (w1, w2, w3)

private def maxUint256 : Nat := (1 <<< 256) - 1

private def overflowCheck (m : CompilationModel) : Option (Bool × Option (List UInt8)) := do
  let (_, _, _, st1) ← stepFn m "deposit" [1] Verity.defaultState
  let (ok, rev, _, _) ← stepFn m "deposit" [maxUint256] st1
  return (ok, rev)

#guard twoDepositsThenTotal imported0819Legacy.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0819ViaIR.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0820Legacy.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0820ViaIR.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0824Legacy.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0824ViaIR.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0833Legacy.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0833ViaIR.model == some ([7], [12], [12])

#guard overflowCheck imported0819Legacy.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0819ViaIR.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0820Legacy.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0820ViaIR.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0824Legacy.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0824ViaIR.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0833Legacy.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0833ViaIR.model == some (false, some (panicBytes 0x11))

-- Located rejections for requesting the next newer EVM version above each release's ceiling.
/--
error: evmVersion shanghai is not supported for solc 0.8.19+commit.7dd6d404
-/
#guard_msgs in
solidity_import rej0819ShanghaiLegacy from "Contracts/SolidityImportSmoke" entry "Solc0819ParisFixture.sol"
  using { solc := "0.8.19+commit.7dd6d404", evmVersion := "shanghai", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0819ParisFixture
  function total()

/--
error: evmVersion shanghai is not supported for solc 0.8.19+commit.7dd6d404
-/
#guard_msgs in
solidity_import rej0819ShanghaiViaIR from "Contracts/SolidityImportSmoke" entry "Solc0819ParisFixture.sol"
  using { solc := "0.8.19+commit.7dd6d404", evmVersion := "shanghai", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0819ParisFixture
  function total()

/--
error: evmVersion cancun is not supported for solc 0.8.20+commit.a1b79de6
-/
#guard_msgs in
solidity_import rej0820CancunLegacy from "Contracts/SolidityImportSmoke" entry "Solc0820ShanghaiFixture.sol"
  using { solc := "0.8.20+commit.a1b79de6", evmVersion := "cancun", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0820ShanghaiFixture
  function total()

/--
error: evmVersion cancun is not supported for solc 0.8.20+commit.a1b79de6
-/
#guard_msgs in
solidity_import rej0820CancunViaIR from "Contracts/SolidityImportSmoke" entry "Solc0820ShanghaiFixture.sol"
  using { solc := "0.8.20+commit.a1b79de6", evmVersion := "cancun", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0820ShanghaiFixture
  function total()

/--
error: evmVersion prague is not supported for solc 0.8.24+commit.e11b9ed9
-/
#guard_msgs in
solidity_import rej0824PragueLegacy from "Contracts/SolidityImportSmoke" entry "Solc0824CancunFixture.sol"
  using { solc := "0.8.24+commit.e11b9ed9", evmVersion := "prague", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0824CancunFixture
  function total()

/--
error: evmVersion prague is not supported for solc 0.8.24+commit.e11b9ed9
-/
#guard_msgs in
solidity_import rej0824PragueViaIR from "Contracts/SolidityImportSmoke" entry "Solc0824CancunFixture.sol"
  using { solc := "0.8.24+commit.e11b9ed9", evmVersion := "prague", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0824CancunFixture
  function total()

/--
error: evmVersion amsterdam is not supported for solc 0.8.33+commit.64118f21
-/
#guard_msgs in
solidity_import rej0833AmsterdamLegacy from "Contracts/SolidityImportSmoke" entry "Solc0833OsakaFixture.sol"
  using { solc := "0.8.33+commit.64118f21", evmVersion := "amsterdam", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0833OsakaFixture
  function total()

/--
error: evmVersion amsterdam is not supported for solc 0.8.33+commit.64118f21
-/
#guard_msgs in
solidity_import rej0833AmsterdamViaIR from "Contracts/SolidityImportSmoke" entry "Solc0833OsakaFixture.sol"
  using { solc := "0.8.33+commit.64118f21", evmVersion := "amsterdam", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0833OsakaFixture
  function total()

end SolidityImportSmoke.SolcPinnedReleases2836Checks
