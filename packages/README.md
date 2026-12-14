# Package Split

This repository exposes five Lake packages:

- `packages/verity-core`: Mathlib- and `evmyul`-free consumer package exposing `Verity.Core`, `Verity.EVM.*` (`Uint256`, `Int256`), `Verity.Stdlib.Math`, `Verity.Macro`, `Compiler.CompilationModel`, and `Compiler.SolidityImport.Import` (zero external dependencies; downstream projects can depend on it via `subDir = "packages/verity-core"` without cloning `mathlib4`).
- `packages/verity-edsl`: Verity EDSL, macro system, semantics, and proof helpers (with `evmyul` / `mathlib`).
- `packages/verity-compiler`: compiler pipeline and CLI (`verity-compiler`) depending on `verity-edsl`.
- `packages/verity-examples`: contracts/examples and differential tooling depending on both.
- `packages/verity-solidcore`: standalone Lean `v4.31.0` proof bridge (`VeritySolidCore` and `VscExt`) linking Verity's `SolAST` semantics to `lfglabs-dev/solidity-lean` (SolidCore), pinned against the companion `lfg/solidcore-4.31` branch while root Verity tracks Lean `v4.36.0`.

Current caveat: `Verity.Macro`, `Verity.Proofs.Stdlib.Automation`, and other
helpers that still depend on `Compiler.CompilationModel` are shipped from
`verity-compiler`, not `verity-edsl`, until #1313 moves the shared model types
into the EDSL layer.

These packages are intentionally buildable on their own with `lake build` from each package directory.
