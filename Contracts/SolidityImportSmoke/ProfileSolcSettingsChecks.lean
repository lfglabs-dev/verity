import Compiler.SolidityImport.Import

/-!
`profileSolcSettings` is what `verity-import-check` discovers contracts with (#3265 B09). It must
be the compiler settings the import itself gives solc, which `report.settingsJson` records, apart
from the output selection and remappings: otherwise a source that compiles only for the requested
EVM version or pipeline is skipped by discovery although it imports.
-/
namespace SolidityImportSmoke.ProfileSolcSettingsChecks

open Lean Compiler.CompilationModel.SolidityImport

solidity_profile viaIRProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacyProfile where
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

/-- The recorded settings without the keys discovery sets itself. -/
private def recordedCompilerSettings (settings : String) : Option String :=
  match Json.parse settings >>= (·.getObj?) with
  | .ok kvs => some (Json.mkObj (kvs.toList.filter fun (k, _) =>
      k != "outputSelection" && k != "remappings")).compress
  | .error _ => none

private def discoverySettings (profile : Profile) : Option String :=
  (profileSolcSettings profile).toOption.map (Json.mkObj · |>.compress)

solidity_import viaIRImport from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using viaIRProfile
  contract EmptyCtor

solidity_import legacyImport from "Contracts/SolidityImportSmoke" entry "UnmodelledDeployment.sol"
  using legacyProfile
  contract EmptyCtor

#guard (recordedCompilerSettings viaIRImport.report.settingsJson).isSome
#guard recordedCompilerSettings viaIRImport.report.settingsJson == discoverySettings viaIRProfile
#guard recordedCompilerSettings legacyImport.report.settingsJson == discoverySettings legacyProfile
-- The two profiles differ in every setting discovery now passes.
#guard discoverySettings viaIRProfile != discoverySettings legacyProfile

-- An unpinned release or setting fails as the import does.
#guard (profileSolcSettings { viaIRProfile with solc := "0.8.0+commit.c7dfd78e" }).toOption.isNone
#guard (profileSolcSettings { viaIRProfile with evmVersion := "frontier" }).toOption.isNone

end SolidityImportSmoke.ProfileSolcSettingsChecks
