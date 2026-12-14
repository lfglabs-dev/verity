import Lake
open Lake DSL

package «verity-core» where
  version := v!"1.0.0"

-- Expose the `Verity` and `Compiler` namespaces without `evmyul` or `mathlib4`.
-- Libraries are intentionally not `@[default_target]` so downstream consumers
-- only elaborate the Mathlib-free closure they import (e.g. `Verity.Core`,
-- `Verity.Macro`, `Compiler.CompilationModel`, `Compiler.SolidityImport.Import`).
lean_lib «Verity» where
  srcDir := "../.."
  globs := #[.andSubmodules `Verity]

lean_lib «Compiler» where
  srcDir := "../.."
  globs := #[.andSubmodules `Compiler]
  -- `Compiler/SolidityImport/Import.c` is ~64 MB; clang/gcc `-O3`/`-O1` exceeds 60m
  -- on that single TU, while `-O0` compiles in ~28s and still runs natively (#3042).
  moreLeancArgs := #["-O0"]
