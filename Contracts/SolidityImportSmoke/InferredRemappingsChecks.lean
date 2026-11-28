import Compiler.SolidityImport.Import

/-!
Imports through Foundry's remappings (issue #2835), on the actual importer. Each fixture's
expected source is the one `forge build` (forge 1.5.0) compiled for the same files, read from
its build-info. Where two candidate files exist, they define different library members and
`Entry` calls the one only the expected file has, so a successful import shows which file
was used. `remappingScan` shows how far the importer read the libraries.

* `inferred-remappings/`: `libs = ["deps"]` and no written remapping for `deps/dep`:
  `dep/DepMath.sol` resolves through the inferred `dep/=deps/dep/src/`, its `./Bounds.sol`
  relatively, and `local/Scale.sol` through the written `local/=src/local/`. Full scan.
* `remappings-written-only/`: a written remapping ending in `/` and a relative import under
  `src/`: only library configurations are read.
* `remappings-inference-off/`: `auto_detect_remappings = false`: nothing is read, and
  `dep/Val.sol` is the project file, as in `forge build`.
* `remappings-config-into-src/`: a library's own `remappings.txt` maps `src/sub/` (inside the
  project's `src/`) to its `src/`; `forge build` compiles the library's file.
* `remappings-nested-written/`: of `a/` and the nested `a/b/`, `forge build` keeps `a/`.
* `remappings-config-context/`: a library's context remapping `src:@oz/=…` overrides the
  written `@oz/` for files under `src/` in `forge build`; the importer refuses.
* `inferred-remappings-unknown/`: a library whose `foundry.toml` the importer cannot check
  (Foundry would skip it, with whatever remappings it holds): every import is refused.
* Under `remapping-fixtures/` (symlinks committed as git symlinks; the fixtures' own `lib/`
  directories are re-included in `.gitignore`):
  `symlink-unrelated/` (an unrelated symlink under `deps/`; `src/foo/Bar.sol` as written,
  configurations only), `symlink-written-noslash/` (the same with `oz=deps/oz`, importing
  `oz/A.sol`), and `symlink-supplies-name/` (`deps/pkg` is a symlink, so Foundry infers `pkg/`
  through it and compiles `deps/pkg/src/P.sol` although the project has `pkg/P.sol`: refused),
  and `symlink-config-file/` (a library's `remappings.txt` is a symlink; `forge build` reads
  it and compiles `deps/dep/alt/Bar.sol` for `src/foo/Bar.sol`; the importer does not follow
  it: refused), and `symlink-root-config/` (the project's own `foundry.toml` is a symlink,
  read through as Foundry does), and `nonconfig-toml/` (test-fixture `foundry.toml` files
  with `libs = [".."]` deep in a library: the scan stays bounded), and `lib-config-children/`
  (a configuration inside a library directory that is itself a configuration), and
  `symlink-in-test/` (symlinks inside a library's `test/`, which Foundry never enters).
-/
namespace SolidityImportSmoke.InferredRemappingsChecks
open Compiler.CompilationModel.SolidityImport

solidity_profile remapProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

private def has (text needle : String) : Bool := (text.splitOn needle).length > 1

solidity_import inferred from "Contracts/SolidityImportSmoke/inferred-remappings"
  entry "src/Entry.sol" using remapProfile contract Entry
  function combined(uint256)

#guard inferred.report.inferredRemappings == ["dep/=deps/dep/src/"]
#guard has inferred.report.settingsJson "\"remappings\":[\"local/=src/local/\",\"dep/=deps/dep/src/\"]"
#guard has inferred.report.toText "\ninferred remapping dep/=deps/dep/src/\n"
#guard inferred.report.remappingScan == "full"

solidity_import writtenOnly from "Contracts/SolidityImportSmoke/remappings-written-only"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard writtenOnly.report.inferredRemappings == []
#guard writtenOnly.report.remappingScan == "configs"

solidity_import inferenceOff from "Contracts/SolidityImportSmoke/remappings-inference-off"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard inferenceOff.report.remappingScan == "none"

solidity_import configIntoSrc from "Contracts/SolidityImportSmoke/remappings-config-into-src"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard configIntoSrc.report.inferredRemappings == ["src/sub/=deps/dep/src/"]
#guard configIntoSrc.report.remappingScan == "full"

solidity_import nestedWritten from "Contracts/SolidityImportSmoke/remappings-nested-written"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard has nestedWritten.report.settingsJson "\"remappings\":[\"a/=deps/A/\"]"
#guard nestedWritten.report.remappingScan == "none"

/--
error: src/Entry.sol: import @oz/A.sol in src/Entry.sol can take the context remapping src:@oz/, which the importer does not model
-/
#guard_msgs in
solidity_import configContext from "Contracts/SolidityImportSmoke/remappings-config-context"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

/--
error: src/Entry.sol: import dep/DepMath.sol: Foundry's remappings are unknown here (deps/bad/foundry.toml line 2 is not TOML this reader checks), so any import may resolve differently; remove the cause, or set auto_detect_remappings = false if the written remappings suffice
-/
#guard_msgs in
solidity_import unknown from "Contracts/SolidityImportSmoke/inferred-remappings-unknown"
  entry "src/Entry.sol" using remapProfile contract Entry
  function twice(uint256)

solidity_import symlinkUnrelated from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-unrelated"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard symlinkUnrelated.report.remappingScan == "configs"

solidity_import symlinkNoSlash from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-written-noslash"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard symlinkNoSlash.report.remappingScan == "configs"

/--
error: src/Entry.sol: import pkg/P.sol could take a remapping Foundry infers, but the inferred set is unknown here (symlink in deps); write the remapping in remappings.txt
-/
#guard_msgs in
solidity_import symlinkName from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-supplies-name"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

-- `foundry.toml` files Foundry does not read as library configurations (test fixtures deep
-- in a library), with `libs = [".."]` or a hidden entry: the full scan stays bounded and
-- inside the project; `forge build` compiled `deps/dep/src/D.sol`.
solidity_import nonconfigToml from "Contracts/SolidityImportSmoke/remapping-fixtures/nonconfig-toml"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard nonconfigToml.report.inferredRemappings == ["dep/=deps/dep/src/"]
#guard nonconfigToml.report.remappingScan == "full"

-- A library directory with its own `foundry.toml` whose `contracts/` child is a configuration
-- too: Foundry reads both, and `forge build` compiled `lib/contracts/alt/X.sol` for the
-- project's `src/sub/X.sol`.
solidity_import libConfigChildren from "Contracts/SolidityImportSmoke/remapping-fixtures/lib-config-children"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard libConfigChildren.report.inferredRemappings == ["src/sub/=lib/contracts/alt/"]

-- Symlinks inside a library's `test/` and `tests/` (below its first level): Foundry never
-- enters those directories, so the inferred `dep/` still resolves; `forge build` compiled
-- `deps/dep/src/D.sol`.
solidity_import symlinkInTest from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-in-test"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard symlinkInTest.report.inferredRemappings == ["dep/=deps/dep/src/"]
#guard symlinkInTest.report.remappingScan == "full"

-- The project's own `foundry.toml` may be a symlink (read through, as Foundry does): the
-- library configuration's `src/sub/` remapping still applies, and `forge build` compiled
-- `deps/dep/src/Shared.sol` here too.
solidity_import symlinkRootConfig from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-root-config"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

#guard symlinkRootConfig.report.inferredRemappings == ["src/sub/=deps/dep/src/"]

/--
error: src/Entry.sol: import src/foo/Bar.sol: Foundry's remappings are unknown here (deps/dep: a configuration file is a symlink or unreadable), so any import may resolve differently; remove the cause, or set auto_detect_remappings = false if the written remappings suffice
-/
#guard_msgs in
solidity_import symlinkConfig from "Contracts/SolidityImportSmoke/remapping-fixtures/symlink-config-file"
  entry "src/Entry.sol" using remapProfile contract Entry
  function value()

end SolidityImportSmoke.InferredRemappingsChecks
