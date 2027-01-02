# Verity Agent Skill

Verity is a Lean 4 framework for smart contracts: contracts are written or
imported as Lean code, compiled to EVM bytecode, and shipped with
machine-checked correctness proofs. Docs base URL: `https://veritylang.com`
(read `/llms.txt` for the compact working model and `/guarantees.md` +
`/trust-model.md` for what each step establishes).

When a user asks to get started with Verity, do two things: set up the
tool, then present the options and let the user choose.

## 1. Look at the user's project

- Solidity? Which versions (`pragma solidity`, `foundry.toml`)? Main
  contracts, their sizes, and any obvious importer blockers (e.g. inline
  `assembly`, `delegatecall`, `do-while`)?
- Report your findings briefly before installing anything.

## 2. Set up the tool

Verity is a Lean dependency, like forge is a dependency of a Foundry
project. Do not clone the verity repository and do not edit files inside
`.lake/packages/verity/` or the user's `<project>/`. Create a small Lean
package next to the user's project:

    <parent>/
    ├── <project>/                  # user's code — read only
    └── <project>-verification/     # the only place you write files

If `lake` is missing, install the Lean toolchain first:
`curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`

Initialize the sibling package with a Lean lakefile (`lib.lean` avoids
`lakefile.toml`):

    mkdir -p <project>-verification && cd <project>-verification
    lake init <project>-verification lib.lean

In its `lakefile.lean`:

    require verity from git "https://github.com/lfglabs-dev/verity.git" @ "<tag>"
    -- and in the lean_lib's needs:
    input_dir verityImporter where
      path := ".lake/packages/verity/Compiler/SolidityImport"
      filter := .extension "lean"

Pin `<tag>` to the newest daily snapshot release (`tag` in
`https://github.com/lfglabs-dev/verity/releases/latest/download/latest.json`,
e.g. `v2026.12.20`; use `"main"` only if no release exists yet) and copy that
release's `lean-toolchain` into the package.

Fetch dependencies and verify the package setup:

    lake update   # fetches Verity + Mathlib's prebuilt olean cache (~2–3 min)
    python3 .lake/packages/verity/scripts/lake_cache_evmyul_mappings.py --fetch   # Verity's prebuilt .oleans, when published
    lake build    # verifies the package; do NOT pre-build all of `Verity` yet

If `lake` reports a toolchain mismatch, copy the version line from
`.lake/packages/verity/lean-toolchain` into your own `lean-toolchain` and
re-run `lake update && lake build`.

If the project has Solidity, install the pinned importer `solc` for each
supported version found in step 1 (supported pins: `0.8.34`, `0.8.38`,
`0.8.35`, `0.8.33`, `0.8.30`, `0.8.28`, `0.8.27`, `0.8.26`, `0.8.24`,
`0.8.20`, `0.8.19`, `0.8.10`, `0.7.6`):

    python3 .lake/packages/verity/scripts/setup_solc_import.py \
      --version <X> --output .lake/solidity-import/solc-<X>

If the project pins an unsupported Solidity version (e.g. `=0.8.17` or
`=0.6.12`), do **not** substitute a system `solc` (the importer checks
SHA-256 pins) and do **not** edit the user's pragma — flag the version gap
and present the options below.

## 3. Present the options and ask the user

1. **Import** existing Solidity functions automatically, then prove
   properties about them — `https://veritylang.com/solidity-import.md`
2. **Write** contracts directly in Verity, proved and compiled to EVM —
   `https://veritylang.com/first-contract.md`
3. **Port** existing Solidity to Verity manually, for constructs the
   importer does not support — `https://veritylang.com/guides/solidity-to-verity.md`

You can combine Option 1 and Option 2/3 as separate modules in the same
`<project>-verification/` package. Ask which option they want before
starting any of them.

## 4. Mental model & trust boundaries (never conflate these)

- **Importing Solidity (Option 1)** lowers selected functions into a Lean
  `CompilationModel` (`model`) with a provenance hash (`sourceDigest`).
  - `covered` (`denoteCovered true`) means every instruction in `model`
    has an explicit case in Verity's execution semantics (`Denote`). It is
    **not** a correctness theorem, **not** a compiler-correctness proof,
    **not** gas accuracy, and **not** a bytecode-equivalence certificate.
  - `compilerProof unavailable` is **expected** for every import (no
    `SupportedSpec` witness is built). Importing trusts `solc`'s AST and
    storage layout, the importer's lowering, `Denote`/oracle semantics,
    and `solc`'s compilation to deployed bytecode.
  - Solidity remains the source of truth for imported contracts: edits
    happen in Solidity, invalidate `sourceDigest`, and require re-import
    and re-checking proofs/invariants.
- **Native / Ported Verity (Options 2 & 3)** uses Lean EDSL as source of
  truth and compiles to Yul with generic machine-checked compiler
  preservation (`EDSL ↔ CompilationModel → IR → Yul` for the supported
  fragment), while still trusting the Lean 4 kernel, `solc --strict-assembly`
  (Yul → bytecode), the EVM runtime, deployment tooling, and any assumptions
  surfaced by `--trust-report` / `--assumption-report` (ECMs,
  `local_obligations`, `reentrancy_trusted`, `unsafeYul`, constructors/proxies).
- **No shortcuts:** never use `sorry`, `admit`, or new `axiom`s. The
  deliverable is always a proved property over the model, not just setup
  or an import.
