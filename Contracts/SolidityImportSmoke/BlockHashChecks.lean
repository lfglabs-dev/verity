import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Verity.Core.Model.DenoteBlockHash

/-!
Checks for `blockhash(n)` (#3265, `BlockHashSequence.sol`), on both pipelines: the read is no
interaction (no reentrancy disposition, and the closed-transport obligation where storage is
written after it), a check of its argument stays before it, a user function named `blockhash` is
not the builtin, and Denote applies the 256-block window and refuses a hash the world does not
supply. A/B/C parity runs in `check_blockhash.py`.
-/
namespace SolidityImportSmoke.BlockHashChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "BlockHashSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BlockHashSequence
  function hashOf(uint256)
  function back(uint256)
  function store(uint256)
  function around(uint256)
  function hashThenDivision(uint256,uint256)
  function divisionThenHash(uint256,uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "BlockHashSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BlockHashSequence
  function hashOf(uint256)
  function back(uint256)
  function store(uint256)
  function around(uint256)
  function hashThenDivision(uint256,uint256)
  function divisionThenHash(uint256,uint256)

solidity_import shadow from "Contracts/SolidityImportSmoke" entry "BlockHashShadowSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BlockHashShadowSequence
  function hashOf(uint256)
  function packed(uint256)

private def models : List CompilationModel := [viaIr.model, legacy.model]

private def function? (model : CompilationModel) (name : String) : Option FunctionSpec :=
  model.functions.find? (·.name == name)

/-- A body's top-level checks (`check`) and external modules, in order. -/
private def order (model : CompilationModel) (name : String) : Option (List String) :=
  (function? model name).map fun f => f.body.filterMap fun
    | .ite .. | .require .. => some "check"
    | .ecm module _ => some module.name
    | _ => none

private def flags (model : CompilationModel) (name : String) :
    Option (Bool × Bool × Bool × List String) :=
  (function? model name).map fun f =>
    (f.allowPostInteractionWrites, f.reentrancyTrusted, f.reentrancyAdversarial,
      f.localObligations.map (·.name))

-- The argument's check stands before the read, and each argument at its own position.
#guard models.all fun m => order m "hashOf" == some ["solidityBlockHash"]
#guard models.all fun m => (order m "back").any (·.take 2 == ["check", "solidityBlockHash"])
#guard models.all fun m =>
  (order m "hashThenDivision").any (·.take 3 == ["check", "solidityBlockHash", "check"])
#guard models.all fun m =>
  -- Three checks of the division, then the block number's.
  (order m "divisionThenHash").any fun steps =>
    steps.take 5 == ["check", "check", "check", "check", "solidityBlockHash"]

-- Storage writes after the read: the closed-transport obligation, no reentrancy window.
#guard models.all fun m => ["store", "around"].all fun name =>
  (flags m name).any fun (_, trusted, adversarial, obligations) =>
    !trusted && !adversarial && obligations.contains "solidity_closed_transport_cei" &&
      !obligations.contains "solidity_post_call_state_access"

-- A user function named `blockhash` is inlined as any other helper.
#guard ["hashOf", "packed"].all fun name =>
  (order shadow.model name).any (!·.contains "solidityBlockHash")

/-- A world at `height` whose block `n` has hash `n + 1000`, except the missing block 700. -/
private def world (height : Nat) : Verity.ContractState :=
  { Verity.defaultState with
    blockNumber := height
    blockHashes := fun n => if n == 700 then none else some (Verity.Core.Uint256.ofNat (n + 1000)) }

private def answer (height number : Nat) : Option Nat :=
  DenoteBlockHash.blockHashWord? (world height) number

-- The window `[height - 256, height)`, also where it reaches block 0 and at height 0.
#guard answer 600 599 == some 1599
#guard answer 600 344 == some 1344
#guard answer 600 343 == some 0
#guard answer 600 600 == some 0
#guard answer 600 601 == some 0
#guard answer 600 (2 ^ 64 + 599) == some 0
#guard answer 600 (2 ^ 256 - 1) == some 0
#guard answer 256 0 == some 1000
#guard answer 257 0 == some 0
#guard answer 1 0 == some 1000
#guard answer 0 0 == some 0
-- A hash the world does not supply is no answer inside the window, and `0` outside it.
#guard answer 701 700 == none
#guard answer 700 700 == some 0
#guard answer 957 700 == some 0

/-- The outcome of `blockhash(number)` as a statement: the bound word, or `none` when Denote
refuses the read. -/
private def executed (height number : Nat) : Option Nat :=
  let state : Denote.DenoteState := { world := world height, bindings := [] }
  match Denote.executeByteBlockHash SolidityImport.Differential.oracle [] state
      (Compiler.ECM.SolidityBlockHash.module "hash") "hash" [.literal number] with
  | .ok (.continue next) => (next.bindings.find? (·.1 == "hash")).map (·.2)
  | _ => none

#guard executed 600 599 == some 1599
#guard executed 600 600 == some 0
#guard executed 701 700 == none

end SolidityImportSmoke.BlockHashChecks
