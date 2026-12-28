<p align="center">
  <img src="verity.svg" alt="Verity" width="200" />
</p>

<h1 align="center">Verity</h1>

A formally verified smart contract compiler for Ethereum, written in
[Lean 4](https://lean-lang.org/). Write a contract in an embedded DSL (or
import it from Solidity), prove properties about it, and compile it to EVM
bytecode through a compiler whose layers are themselves proved.
Documentation: [veritylang.com](https://veritylang.com) · Paper:
[verity.pdf](https://lfglabs.dev/papers/verity.pdf) · MIT licensed.

## Guarantees

- **Layer 1** (DSL → `CompilationModel`): per-contract bridge theorems.
- **Layer 2** (`CompilationModel` → IR): a generic whole-contract theorem covers the supported fragment with zero axioms.
- **Layer 3** (IR → Yul): every statement form is proved equivalent. The dispatch bridge is an explicit theorem hypothesis, not an axiom.

The compiler proof stack carries 0 axioms and no `sorry`. Yul → bytecode is
done by pinned `solc` and is trusted. Verification is scoped: the proved
fragment and everything trusted are listed in the trust documents below.

## Quick start

Fetch prebuilt `.olean` artifacts from Verity's public R2 cache (`https://verity.lfg.rs`,
no credentials required) before building:

```sh
scope="$(python3 scripts/lake_cache_evmyul_mappings.py --namespace)"
export LAKE_CACHE_DIR="$PWD/.lake/cache/$scope"
python3 scripts/lake_cache_evmyul_mappings.py --fetch --mappings-only
LAKE_CONFIG=./lake-cache.toml lake build     # downloads only needed .oleans on demand
make check     # repository checks run in CI (no Lean build)
make test-foundry
```

`--fetch --mappings-only` registers prebuilt mappings for `verity` plus every pinned
workspace dependency (`evmyul`, `mathlib`, and transitive packages) from `https://verity.lfg.rs`
and delays downloading `.olean` files until `LAKE_CONFIG=./lake-cache.toml lake build` needs them
(automatically backtracking up to `--max-revs=100` commits if `HEAD` has not finished CI yet).

To survey a Solidity file or Foundry/Hardhat repo natively (without Lean's bytecode interpreter):

```sh
LAKE_CONFIG=./lake-cache.toml lake build verity-importer-check
.lake/build/bin/verity-import-check ./my-foundry-repo
```

### Downstream external projects (without cloning `mathlib4`)

If your external Lean project only imports `Verity.Core`, `Verity.EVM.*`, `Verity.Stdlib.Math`, `Verity.Macro`, `Compiler.CompilationModel`, or `Compiler.SolidityImport.Import` (no `EvmYul` or `Mathlib` proof dependencies), set your project's `lean-toolchain` to match `packages/verity-core/lean-toolchain` (`leanprover/lean4:v4.37.1`), depend on the Mathlib-free `packages/verity-core` subpackage pinned to a Verity commit, and run `lake update`:

```toml
[[require]]
name = "verity-core"
git = "https://github.com/lfglabs-dev/verity.git"
rev = "<pinned-verity-sha>"
subDir = "packages/verity-core"
```

```sh
lake update
lake build
```

Projects that also need full EVMYulLean or Mathlib-backed proof modules (`Verity`, `Compiler.Proofs.*`, `Contracts.ProofKit.*`) should require the root `verity` package instead.

### Pinning a release

Every day (01:00 UTC) a snapshot release tags the newest `main` commit whose
Verify proofs `checks` and `ci-gate` jobs passed and whose Lean code was built
green (its own `build` job, or that of the last Lean commit with every commit
since green), as `vYYYY.MM.DD` (`.N` if that name is taken); a day with nothing new to release is skipped. Pin the tag instead of a raw SHA:

```lean
require verity from git "https://github.com/lfglabs-dev/verity.git" @ "v2026.12.20"
```

(or `rev = "v2026.12.20"` in the `verity-core` block above). Copy the release's
`lean-toolchain` asset (the same toolchain for `verity` and `verity-core`) into your project, then `lake update`. Each
[release](https://github.com/lfglabs-dev/verity/releases) also ships prebuilt
`verity-import-check` archives with `SHA256SUMS.txt`, the exact commit, the R2
`.olean` cache status for that commit, and a machine-readable `latest.json`
(`https://github.com/lfglabs-dev/verity/releases/latest/download/latest.json`
always points at the newest snapshot).

### Prebuilt `.olean` cache for downstream projects

Every daily snapshot release first publishes the Lake cache mappings of its commit to `https://verity.lfg.rs`
(`.github/workflows/lake-r2-cache.yml`) for root `verity` (`Verity`, `Compiler`),
`packages/verity-core`, and each pinned dependency (`evmyul`, `mathlib`, ...). After `lake update`,
a consumer pinning a release downloads them instead of compiling (a commit between two releases reuses the
nearest published ancestor, and Lake compiles what changed since):

```sh
lake update
python3 .lake/packages/verity-core/scripts/lake_cache_evmyul_mappings.py --fetch   # or .lake/packages/verity/...
lake build
```

The script detects `verity` / `verity-core` in your `lake-manifest.json` and fetches them by the
pinned Verity commit (backtracking to the nearest published ancestor), never by your project's own
commits. With `--mappings-only`, keep
`LAKE_CONFIG=.lake/packages/<verity|verity-core>/lake-cache.toml` (or a copy of it in your project,
as `verity init` writes) set during `lake build` so Lake can download artifacts on demand.

### `verity init`: scaffold a project in an existing repository

From the root of your repository (Foundry or not), with [elan](https://github.com/leanprover/elan) installed:

```sh
# Write Verity contracts directly (no importer, no solc):
curl -fsSL https://raw.githubusercontent.com/lfglabs-dev/verity/main/scripts/verity_init.py -o /tmp/verity_init.py && python3 /tmp/verity_init.py --mode native
# Import Solidity (default when foundry.toml exists); --sol picks your contract:
curl -fsSL https://raw.githubusercontent.com/lfglabs-dev/verity/main/scripts/verity_init.py -o /tmp/verity_init.py && python3 /tmp/verity_init.py --mode import --sol src/Token.sol
```

It creates `verity/` (`--dir` to change it) with `lean-toolchain`, `lakefile.toml`, `lake-cache.toml`, a starter `.lean` file and `.gitignore`, then runs `lake update` and registers the pinned revision's prebuilt `.olean` cache (see above; best-effort, Lake compiles whatever is not published). Build with `LAKE_CONFIG=./lake-cache.toml lake build`. Existing files are never overwritten without `--force`; `--dry-run` prints the plan, `--no-install` only writes files.

- Verity is pinned to `--rev`, by default the latest snapshot release (`latest.json`). Without a published release it pins the current `main` commit and says so.
- `--mode import` requires the Mathlib-free `packages/verity-core` (`--full` for the root package), writes a `solidity_import` of `--sol` (or of a sample `Counter.sol`) with a `solidity_profile` read from `foundry.toml` (solc version, EVM version, via-IR, optimizer, metadata hash), and installs that checksum-pinned `solc` into `verity/.lake/solidity-import/`.
- `--mode native` writes a small `verity_contract`. It requires the root `verity` package, because the code `verity_contract` generates uses `Contracts.Common` (EvmYul/Mathlib). It runs `lake exe cache get` for Mathlib and never installs `solc`.

## Where things are

| Path | Contents |
| --- | --- |
| `Verity/` | The DSL (`verity_contract`), its semantics and proof library |
| `Compiler/` | The compiler and its correctness proofs |
| `Compiler/SolidityImport/` | Solidity → `CompilationModel` importer ([docs](docs/SOLIDITY_IMPORT.md)) |
| `Contracts/` | Example and smoke contracts with their proofs |
| `docs/` | Trust boundary, axioms, verification status, design notes |
| `scripts/`, `test/`, `artifacts/` | CI checks, Foundry tests, generated reports |

## What to review

1. [docs/TRUST_ASSUMPTIONS.md](docs/TRUST_ASSUMPTIONS.md): what is proved and what is trusted.
2. [docs/AXIOMS.md](docs/AXIOMS.md): every axiom, with its justification.
3. [docs/VERIFICATION_STATUS.md](docs/VERIFICATION_STATUS.md): theorem and test inventory, regenerated by CI.
4. [docs/SOLIDITY_IMPORT.md](docs/SOLIDITY_IMPORT.md): the Solidity importer and its differential validation.

Contributions: see [CONTRIBUTING.md](CONTRIBUTING.md). Developer chat:
[Verity devs on Telegram](https://t.me/+PHZekKhdjPAxOWU0).

## The Verity Lean Stack

Verity uses `turbo-lean` for incremental Lean 4 theorem verification and is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`lfglabs-dev/turbo-lean`](https://github.com/lfglabs-dev/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) *(this repo)* | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

See [**`CONTRIBUTING.md`**](CONTRIBUTING.md) for the PR lanes & rules, and [**`ROADMAP.md`**](ROADMAP.md) for active tracks to avoid overlapping and self-contained targets ready to grab.
