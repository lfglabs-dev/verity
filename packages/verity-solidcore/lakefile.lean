import Lake
open Lake DSL

/-!
`verity-solidcore`: proof bridge from Verity's `SolAST` semantics of Solidity
0.8.35 to SolidCore, the independent executable Solidity semantics of the
`solidity-lean` package. See `DESIGN.md`.
-/

package «verity-solidcore» where
  version := v!"0.1.0"

-- Pin the `lfg/solidcore-support` EVMYulLean commit required by `solidity-lean`
-- so it takes precedence over the older `evmyul` rev in `verity`'s root manifest
-- (the SolAST import cone does not import `EvmYul`).
require evmyul from git
  "https://github.com/lfglabs-dev/EVMYulLean.git" @ "7f67eca5ddf3b0e1385cc4c19f285ddb693e43f2"

-- The Lean 4.31 port of `solidity-lean` (branch `lfg/verity`), pinned by commit.
require «solidity-lean» from git
  "https://github.com/lfglabs-dev/solidity-lean.git" @ "cadda8a48d68ced65a4d5d7b020344b91a35ab16"

-- Companion Lean 4.31.0 Verity branch (`lfg/solidcore-4.31`) carrying the
-- SolAST semantics and certified import examples while root Verity tracks
-- Lean 4.36.0.
require verity from git
  "https://github.com/lfglabs-dev/verity.git" @ "4bbaf21b214a38dcc3b253cf4b1e8e049832854f"

@[default_target]
lean_lib «VeritySolidCore» where
  globs := #[.andSubmodules `VeritySolidCore]

@[default_target]
lean_lib «VscExt» where
  globs := #[.andSubmodules `VscExt]
