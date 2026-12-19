import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke checks and located rejections for pinned `solc` `0.8.27+commit.40a35a09` (#3265):
- `Solc0827CancunFixture.sol` (exact pragma `=0.8.27`) imports on the legacy and via-IR
  pipelines, at `cancun` (the release's default target, with the optimizer at 800 runs) and
  at `prague` (the newest target it names). Its `require(bool, Error)` is new on the legacy
  pipeline in 0.8.27; both pipelines revert with `ZeroDelta(msg.sender, total)`.
- `RequireCustomErrorPipelineFixture.sol` shows the version boundary: solc 0.8.26 compiles
  `require(bool, Error)` only via-IR (its legacy pipeline passes analysis, then fails in code
  generation, so the importer rejects the call); 0.8.27 compiles it on both pipelines.
- `Solc0827TransientFixture.sol`: solc 0.8.27 lays out `transient` state variables but
  generates no code for them, so the importer rejects the target at the declaration, also for
  a root that never reads it.
- `osaka` is above the release's ceiling.
-/
namespace SolidityImportSmoke.Solc0827Checks
open Compiler.CompilationModel Denote

solidity_profile legacy0827Cancun where
  solc := "0.8.27+commit.40a35a09"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 800
  bytecodeHash := "ipfs"

solidity_profile viaIR0827Cancun where
  solc := "0.8.27+commit.40a35a09"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 800
  bytecodeHash := "ipfs"

solidity_profile legacy0827Prague where
  solc := "0.8.27+commit.40a35a09"
  evmVersion := "prague"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "none"

solidity_profile viaIR0827Prague where
  solc := "0.8.27+commit.40a35a09"
  evmVersion := "prague"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import imported0827LegacyCancun from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using legacy0827Cancun
  contract Solc0827CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0827ViaIRCancun from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using viaIR0827Cancun
  contract Solc0827CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0827LegacyPrague from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using legacy0827Prague
  contract Solc0827CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

solidity_import imported0827ViaIRPrague from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using viaIR0827Prague
  contract Solc0827CancunFixture
  function balances(address)
  function total()
  function deposit(uint256)

#guard imported0827LegacyCancun.report.functions.all (·.denoteCovered)
#guard imported0827ViaIRCancun.report.functions.all (·.denoteCovered)
#guard imported0827LegacyPrague.report.functions.all (·.denoteCovered)
#guard imported0827ViaIRPrague.report.functions.all (·.denoteCovered)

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

/-- Big-endian 32-byte ABI word. -/
private def word (value : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (value / 2 ^ (8 * (31 - i)) % 256)

/-- `deposit(0)` after `deposit(7)`: the custom error with the sender and the total so far. -/
private def zeroDeltaCheck (m : CompilationModel) : Option (Bool × Option (List UInt8)) := do
  let (_, _, _, st1) ← stepFn m "deposit" [7] Verity.defaultState
  let (ok, rev, _, _) ← stepFn m "deposit" [0] st1
  return (ok, rev)

/-- `ZeroDelta(address,uint256)` selector `0x52a65aca` (`solc --hashes`), then its arguments. -/
private def zeroDeltaBytes (who total : Nat) : List UInt8 :=
  [0x52, 0xa6, 0x5a, 0xca] ++ word who ++ word total

#guard twoDepositsThenTotal imported0827LegacyCancun.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0827ViaIRCancun.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0827LegacyPrague.model == some ([7], [12], [12])
#guard twoDepositsThenTotal imported0827ViaIRPrague.model == some ([7], [12], [12])

#guard overflowCheck imported0827LegacyCancun.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0827ViaIRCancun.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0827LegacyPrague.model == some (false, some (panicBytes 0x11))
#guard overflowCheck imported0827ViaIRPrague.model == some (false, some (panicBytes 0x11))

#guard zeroDeltaCheck imported0827LegacyCancun.model == some (false, some (zeroDeltaBytes 0xCAFE 7))
#guard zeroDeltaCheck imported0827ViaIRCancun.model == some (false, some (zeroDeltaBytes 0xCAFE 7))
#guard zeroDeltaCheck imported0827LegacyPrague.model == some (false, some (zeroDeltaBytes 0xCAFE 7))
#guard zeroDeltaCheck imported0827ViaIRPrague.model == some (false, some (zeroDeltaBytes 0xCAFE 7))

-- `require(bool, Error)` across the 0.8.26 / 0.8.27 boundary.
solidity_import requireError0827Legacy from "Contracts/SolidityImportSmoke"
    entry "RequireCustomErrorPipelineFixture.sol"
  using { solc := "0.8.27+commit.40a35a09", evmVersion := "cancun", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract RequireCustomErrorPipelineFixture
  function put(uint256)

solidity_import requireError0826ViaIR from "Contracts/SolidityImportSmoke"
    entry "RequireCustomErrorPipelineFixture.sol"
  using { solc := "0.8.26+commit.8a97fa7a", evmVersion := "cancun", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract RequireCustomErrorPipelineFixture
  function put(uint256)

#guard requireError0827Legacy.report.functions.all (·.denoteCovered)
#guard requireError0826ViaIR.report.functions.all (·.denoteCovered)

/-- `put(1)`: `TooSmall(1)`, selector `0x42128ec3` (`solc --hashes`). -/
private def tooSmallCheck (m : CompilationModel) : Option (Bool × Option (List UInt8)) := do
  let (ok, rev, _, _) ← stepFn m "put" [1] Verity.defaultState
  return (ok, rev)

#guard tooSmallCheck requireError0827Legacy.model == tooSmallCheck requireError0826ViaIR.model
#guard tooSmallCheck requireError0827Legacy.model ==
  some (false, some ([0x42, 0x12, 0x8e, 0xc3] ++ word 1))

/--
error: RequireCustomErrorPipelineFixture.sol:11:9: FunctionCall: [solidity-import:unsupported] solc 0.8.26+commit.8a97fa7a compiles require(bool, Error) only via-IR (its legacy code generator does not; solc 0.8.27 and later do)
closure:
require(v > 1, TooSmall(v))
-/
#guard_msgs (whitespace := lax) in
solidity_import requireError0826Legacy from "Contracts/SolidityImportSmoke"
    entry "RequireCustomErrorPipelineFixture.sol"
  using { solc := "0.8.26+commit.8a97fa7a", evmVersion := "cancun", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract RequireCustomErrorPipelineFixture
  function put(uint256)

-- `transient` state variables: laid out by 0.8.27, compiled only from 0.8.28.
/--
error: Solc0827TransientFixture.sol:8:5: VariableDeclaration: [solidity-import:unsupported] solc 0.8.27+commit.40a35a09 generates no code for transient state variable lock (solc 0.8.28 and later do)
closure:
uint256 transient lock
-/
#guard_msgs (whitespace := lax) in
solidity_import transient0827Legacy from "Contracts/SolidityImportSmoke"
    entry "Solc0827TransientFixture.sol"
  using legacy0827Cancun
  contract Solc0827TransientFixture
  function bump(uint256)

/--
error: Solc0827TransientFixture.sol:8:5: VariableDeclaration: [solidity-import:unsupported] solc 0.8.27+commit.40a35a09 generates no code for transient state variable lock (solc 0.8.28 and later do)
closure:
uint256 transient lock
-/
#guard_msgs (whitespace := lax) in
solidity_import transient0827ViaIR from "Contracts/SolidityImportSmoke"
    entry "Solc0827TransientFixture.sol"
  using viaIR0827Cancun
  contract Solc0827TransientFixture
  function locked()

-- Located rejections for the next EVM version above the release's ceiling.
/--
error: evmVersion osaka is not supported for solc 0.8.27+commit.40a35a09
-/
#guard_msgs in
solidity_import rej0827OsakaLegacy from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using { solc := "0.8.27+commit.40a35a09", evmVersion := "osaka", viaIR := false,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0827CancunFixture
  function total()

/--
error: evmVersion osaka is not supported for solc 0.8.27+commit.40a35a09
-/
#guard_msgs in
solidity_import rej0827OsakaViaIR from "Contracts/SolidityImportSmoke"
    entry "Solc0827CancunFixture.sol"
  using { solc := "0.8.27+commit.40a35a09", evmVersion := "osaka", viaIR := true,
          optimizerRuns := some 200, bytecodeHash := "none" }
  contract Solc0827CancunFixture
  function total()

end SolidityImportSmoke.Solc0827Checks
