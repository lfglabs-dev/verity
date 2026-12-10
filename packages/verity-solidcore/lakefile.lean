import Lake
open Lake DSL

/-!
`verity-solidcore`: proof bridge from Verity's `SolAST` semantics of Solidity
0.8.35 to SolidCore, the independent executable Solidity semantics of the
`solidity-lean` package. See `DESIGN.md`.
-/

package «verity-solidcore» where
  version := v!"0.1.0"

-- The Lean 4.31 port of `solidity-lean` (branch `lfg/verity`), pinned by commit.
-- It pins `evmyul` by git itself; that is the only `evmyul` in this workspace
-- (the SolAST import cone needs no `evmyul`).
require «solidity-lean» from git
  "https://github.com/lfglabs-dev/solidity-lean.git" @ "cadda8a48d68ced65a4d5d7b020344b91a35ab16"

/-- The Verity `SolAST` sources this bridge reads, compiled from the repository
    root like the sibling packages do. Not a default target: only the modules
    the bridge imports are built. -/
lean_lib «VeritySolAST» where
  srcDir := "../.."
  globs := #[.andSubmodules `Compiler, .andSubmodules `Verity]

/-- Verity's imported, certified examples the bridge composes with (built from the
    repository root; `solidity_import` finds its pinned solc under the repository's
    `.lake/solidity-import`). -/
lean_lib «VerityCertExamples» where
  srcDir := "../.."
  roots := #[`Contracts.SolidityImportSmoke.SolAstCert.Vault,
    `Contracts.SolidityImportSmoke.SolAstCert.Counter,
    `Contracts.SolidityImportSmoke.SolAstCert.Ledger,
    `Contracts.SolidityImportSmoke.SolAstCert.Registry,
    `Contracts.SolidityImportSmoke.SolAstCert.Notices,
    `Contracts.SolidityImportSmoke.SolAstCert.Guarded,
    `Contracts.SolidityImportSmoke.SolAstCert.Flagged,
    `Contracts.SolidityImportSmoke.SolAstCert.Tagged,
    `Contracts.SolidityImportSmoke.SolAstCert.Rostered,
    `Contracts.SolidityImportSmoke.SolAstCert.Keyed,
    `Contracts.SolidityImportSmoke.SolAstCert.Paired,
    `Contracts.SolidityImportSmoke.SolAstCert.Managed]

@[default_target]
lean_lib «VeritySolidCore» where
  globs := #[.andSubmodules `VeritySolidCore]

@[default_target]
lean_lib «VscExt» where
  globs := #[.andSubmodules `VscExt]
