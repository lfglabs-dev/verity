# Agent Guide for Verity (`AGENTS.md` / `CLAUDE.md`)

Both `AGENTS.md` and `CLAUDE.md` are authoritative for all coding agents (`claudecode`, `codex`, `opencode`) working on `verity`. Keep them synchronized whenever agent workflows or conventions evolve.

---

## 1. Non-Negotiables & Hard Rules

1. **Zero ProofShortcuts**:
   - **No `sorry`**, **no new project `axiom`s**, and **no `native_decide`** anywhere in `Verity/`, `Compiler/` or `Contracts/`, tests and smoke modules included; use `#guard` for executable checks (enforced by `scripts/check_lean_hygiene.py` and `scripts/check_axioms.py`).
   - No `#eval`, `#check`, or `#print` left in proof files.
   - Proofs must stay **under 30 lines** (over 50 fails `scripts/check_proof_length.py`). Decompose long proofs into small helper lemmas.
2. **Never Weaken Checks or Goldens**:
   - Never weaken a lint, boundary check, golden model (`model.golden`), or mutation test to make CI green.
   - Any change to `model.golden`, `docs/TRUST_ASSUMPTIONS.md`, or `docs/AXIOMS.md` must be justified in the PR description and kept synchronized in the same commit.
3. **100% Construct-Generic Design (Zero Benchmark Coupling)**:
   - Every compiler pass (`Compiler/`), Solidity importer feature (`Compiler/SolidityImport/`), standard library module (`Verity/Stdlib/`), proof (`Compiler/Proofs/`), and smoke/differential fixture (`Contracts/SolidityImportSmoke/`, `scripts/solidity_differential/`) **must be 100% generic and named after the Solidity/EVM language construct**.
   - **Never** hardcode benchmark-specific contract names (`Midnight`, `Market`, `Offer`), library names, or struct/function identifiers (`popFront`, `popBack`, `_begin`, `_end`, `value`, `wExp` domain constants) inside `verity`.
   - External benchmark contracts (such as Morpho Midnight, Uniswap, OpenZeppelin, Pareto) belong **only** in `scripts/solidity_import_corpus/manifest.json` (to prioritize which generic Solidity constructs to implement next) or in their own downstream verification repositories (e.g., `morpho-midnight-verity`).
4. **Required Pre-Merge Gates (Run on the Exact PR Head)**:
   ```bash
   export TURBO_LEAN_HOME="${TURBO_LEAN_HOME:-$HOME/.cache/turbo-lean}"
   export LEAN_NUM_THREADS=$(nproc)
   turbo-lean pr-verify --base origin/main --json
   turbo-lean pr-verify --base origin/main --project-dir . --receipt .lake/turbo-receipt.json
   turbo-lean verify-receipt .lake/turbo-receipt.json
   python3 scripts/check_proof_length.py
   make check
   python3 scripts/solidity_import_mutations.py
   # Plus smoke + loss + programs differential campaigns & PrintAxioms check:
   python3 scripts/generate_print_axioms.py && python3 scripts/generate_print_axioms.py --check
   ```
   (On shared multi-lane hosts, use the host's configured `LEAN_NUM_THREADS` cap instead of `$(nproc)`.)
   Never claim completion without passing evidence on the exact commit SHA.

---

## 2. TurboLean Onboarding & Lean Verification Workflow

Because each agent shell tool call runs in a fresh subshell, running `lake build <TargetFile>` or `lake env repl` in an edit loop wastes minutes per edit reloading `.olean` imports and bloats RAM. Use `turbo-lean` and its MCP server (`turbo-lean mcp`) for Lean edit/check loops, never raw `lake build`, `lake env lean`, or `lake env repl`.

### Install & Versions (Installed vs. CI)
Install the prebuilt `turbo-lean` CLI into `~/.local/bin` (override with `TURBO_LEAN_INSTALL_DIR`; ensure `~/.local/bin` is on `PATH`):
```bash
curl -fsSL https://raw.githubusercontent.com/lfglabs-dev/turbo-lean/main/install.sh | sh
```
Prerequisites: `elan` with the project's `lean-toolchain`, and `git >= 2.46`.

- **Upstream release vs. CI pin**: `install.sh` installs the rolling `turbo-lean-bin` release, which includes `turbo-lean setup` and `turbo-lean doctor`. CI pins a specific revision with `TURBO_LEAN_NO_DAEMON=1`: the `lfglabs-dev/turbo-lean/.github/actions/install-cache-client@<sha>` steps in `.github/workflows/verify.yml` are the source of truth (`grep -m1 install-cache-client@ .github/workflows/verify.yml`).
- **Check your binary first**: Older or locally pinned binaries (such as `0.1.0` on some hosts) may not include `setup` or `doctor`. Run `turbo-lean --version` and `turbo-lean --help` before invoking subcommands.

### Git Requirement (`>= 2.46`) & `TURBO_LEAN_GIT`
`turbo-lean` runs git through a trusted wrapper that requires `git >= 2.46` for git-backed commands (`pr-verify`, `ci-verify`, `impact`, cache sync, and the clean git-pinned dependency check required by `[host_effects] trust` in `turbo-lean.toml`).
- If the system `git` is older than `2.46`, install `git >= 2.46` **outside** the project checkout and export:
  ```bash
  export TURBO_LEAN_GIT=/abs/path/to/git
  ```
- Set `TURBO_LEAN_GIT` before running `turbo-lean setup` so the registered MCP server inherits it.

### MCP Setup (`turbo-lean setup` vs. `turbo-lean mcp`)
`turbo-lean` serves its stdio JSON-RPC 2.0 MCP server via `turbo-lean mcp` (there is no `tl-mcp` binary).
- On upstream builds with `setup`:
  ```bash
  turbo-lean setup     # registers `<abs-path-to-turbo-lean> mcp` with Claude Code / Codex (prints manual steps for OpenCode)
  turbo-lean doctor    # checks toolchain, git, bwrap, and MCP registration
  ```
- If `setup` is absent in your installed binary, register `turbo-lean mcp` manually (e.g., `claude mcp add -s user turbo-lean -- "$(command -v turbo-lean)" mcp`, `codex mcp add turbo-lean -- "$(command -v turbo-lean)" mcp`, or `.mcp.json` with `{"mcpServers":{"turbo-lean":{"type":"stdio","command":"<abs-path-to-turbo-lean>","args":["mcp"]}}}`).
- Restart the agent session after registration so MCP tools (`turbo_check_decl`, `turbo_agent_step`, `turbo_fast_check`, `turbo_audit_spec`, `turbo_pr_verify`, etc.) load.

### One-Declaration Checking, Evaluation & Rebuilds
Use `turbo-lean check` (or MCP `turbo_check_decl`) during proof development:
```bash
# Check one declaration:
turbo-lean check Path/To/File.lean --decl <theorem_name> --project-dir .

# Check all uncached theorem shards in a file in parallel:
turbo-lean --json check Path/To/Target.lean --parallel-shards --project-dir .

# Pre-proof spec audit, counterexample search, or unified step funnel:
turbo-lean --json audit-spec Path/To/File.lean --decl <lemma_name>
turbo-lean --json fast-check Path/To/File.lean --decl <lemma_name>
turbo-lean --json agent-step Path/To/File.lean --decl <lemma_name> --project-dir .

# Deterministic warm evaluation for #eval / #check drivers:
turbo-lean --json eval Path/To/SmokeDriver.lean --project-dir . --timeout-ms 30000
```
Rebuild `.olean` interfaces with `turbo-lean build` only when module signatures or imports change:
```bash
turbo-lean --json build --seed-shards --project-dir .
```
Note: `scripts/lean_repl_daemon.py check --file F --decl D` is retained only as a compatibility shim that delegates to `turbo-lean check`; invoke `turbo-lean` or its MCP tools directly.

### Repo Policy & Exclusions (`turbo-lean.toml`)
`turbo-lean.toml` at the repository root defines project exclusions and verification policy:
- `[project] exclude`: excludes `experiments` (standalone scripts outside Lake targets), `packages/verity-solidcore` (a standalone Lean subpackage with its own `lakefile.lean` and `lean-toolchain`), and the union-axiom negative-control fixtures (`scripts/.assurance_fixtures`, `scripts/UnionAxiomsControls.lean`, `PrintAxioms.lean`).
- `[hygiene] negative_control_modules`, `[csimp] allow`, `[axioms] allow`, `[implemented_by] allow`, `[unsafe] allow`, `[host_effects] trust` (clean git-pinned dependency modules), `[cache]`, and `[verify] protected_paths`.
- Never widen allowlists or `[verify] protected_paths` to bypass a failing check.

### Pre-PR Verification (`pr-verify`)
Before opening or updating a PR, run `pr-verify` against `origin/main` together with `scripts/check_proof_length.py`:
```bash
turbo-lean --json pr-verify --base origin/main --project-dir . --receipt .lake/turbo-receipt.json
turbo-lean --json verify-receipt .lake/turbo-receipt.json
python3 scripts/check_proof_length.py
```
`pr-verify` also supports `--disallow-statement-changes` (fail closed if any theorem statement or definition signature changed relative to `--base`), `--scope <dir>`, and `--mode trusted|untrusted` (on Linux, `--mode untrusted` uses `bubblewrap` / `bwrap`). Policy tables in `turbo-lean.toml` are always read from `--base`, never from the PR head.

---

## 3. Agent Speed & Efficiency: What To Do vs. What To Avoid

### DO (Fast & Reliable)
- **Set `TURBO_LEAN_HOME` (defaults to `~/.cache/turbo-lean`) and `TURBO_LEAN_GIT` (if system git < 2.46)** in shell invocations when needed so worktrees share the local cache.
- **Run `turbo-lean fast-check <File.lean> --decl <lemma_name>`** on new helper lemmas (`:= by sorry`) to catch counterexamples before writing tactics.
- **Use `turbo-lean check <File.lean> --decl <name> --project-dir . --json`** for incremental edit/check loops.
- **Run `turbo-lean pr-verify --base origin/main --json` and `python3 scripts/check_proof_length.py`** to validate PR diffs and axiom hygiene before committing/pushing.
- **Copy an existing `.lake` cache only as a private copy** (`cp -a ...`), never via symlinks or hardlinks across worktrees unless using `turbo-lean worktree-dedup`.
- **Search existing lemmas first** (`git grep`) before proving arithmetic, bitvector, memory, or storage frame properties from scratch.
- **Test single fixtures/mutants during development** (e.g., `python3 scripts/solidity_import_mutations.py --task <name>`) and use `--jobs auto` (or `--shard I/N --jobs auto`) for full campaigns.
- **Check zero Lean warning regressions before pushing**: Prefix intentionally unused proof hypotheses with `_` (e.g. `_aligned`) and verify `python3 scripts/check_lean_warning_regression.py --log lake-build.log`.
- **Keep PRs small and single-purpose**: one Solidity construct family, one proof refactoring slice, or one CI/harness instrument per PR. Stage files explicitly (`git add <paths>`), never `git add -A`.

### AVOID (Slow & Error-Prone Anti-Patterns Observed in Subagents)
- **NEVER run raw `lake build`, `lake env lean`, or `lake env repl` in an edit loop**. Use `turbo-lean check` or its MCP tools.
- **NEVER attempt to prove a new arithmetic/word/memory helper lemma without first checking it with `turbo-lean fast-check`**.
- **NEVER poll background builds with `sleep 60` / `sleep 240` loops**. Debug tactics exclusively with `turbo-lean check <File.lean> --decl <name> --project-dir .`.
- **NEVER run serial unsharded 293-mutant loops or two concurrent full mutation campaigns on the same host** (each mutant rebuilds `Import.lean` using ~2.7 GiB RAM; running two full suites concurrently starves CPU/RAM and hits 600s timeouts).
- **NEVER rely on `cd` persisting across separate `Bash` tool calls** (each tool call resets `cwd` to the workspace root; always pass `--project-dir` / `-C <dir>` or chain `cd <dir> && ...` in the same command).
- **NEVER leave scratch notes or status files** (`PROGRESS.md`, `NOTES.md`, `TODO.md`, `.bak` files) in the git worktree, and never stage borrowed helper scripts (`git add -A`) into unrelated feature PRs.
- **NEVER write monolithic tactic scripts (>30 lines)** or unconstrained `simp` calls over huge definitions; they cause `maxHeartbeats` timeouts and brittle proofs.
- **NEVER drop work silently during rebases/merges**: inspect both sides of every conflict, keep every improvement, and fold duplicate PRs explicitly before closing.

---

## 4. Mathlib4 Code Style & Naming Conventions

All new and refactored Lean code in `Verity/` and `Compiler/` must adhere to **Mathlib4** conventions:

1. **Naming Conventions**:
   - **`UpperCamelCase`** for types, structures, inductive types, typeclasses, and named `Prop` predicates (e.g., `CompilationModel`, `ContractState`, `SupportedStmtList`, `MemoryCoherent`).
   - **`lowerCamelCase`** for functions, definitions returning data/terms, local variables, and parameters (e.g., `evalExpr`, `compileStmt`, `execIRStmt`, `byteMemory`).
   - **`snake_case`** for theorems and lemmas (terms of `Prop`), named descriptively after their conclusion and key hypotheses using standard Mathlib connectors:
     - Connectors: `_of_`, `_iff`, `_eq`, `_ne`, `_lt`, `_le`, `_zero`, `_add`, `_sub`, `_mul`, `_append`, `_mem`, `_get`, `_set`, `_none`, `_some`.
     - Example: `exec_stmt_mstore_eq_of_memory_coherent`, `read_word_write_word_ne`, `decode_uint256_encode_uint256`.
2. **Formatting & Structure**:
   - **Indentation**: 2 spaces; never use tabs.
   - **Line length**: Maximum 100 characters per line.
   - **Declaration headers**: Keep `:= by` on the end of the declaration header line (or after the return type line for multi-line signatures), with the tactic block indented by 2 spaces.
   - **Structured Proof Focusing (`· `)**: Always use middle-dot (`· `) focusing for multi-goal branches (`rcases`, `induction`, `constructor`, `by_cases`), indented consistently. Avoid unstructured multi-goal tactic sequences.
   - **Explicit `have` steps**: State intermediate proof obligations with explicit types (`have hSlot : slot < 2^256 := by ...`) to keep elaboration fast and error messages local.
   - **Docstrings**: Document every public definition, structure, and key theorem with `/-- ... -/`.

---

## 5. Abstractions for Maintainability, Reliability & Proof Performance

When writing or refactoring compiler passes, specifications (`Denote`), and proofs (`Compiler/Proofs/`):

1. **Good Simp Normal Forms & Abstraction Barriers**:
   - Establish small, orthogonal `@[simp]` lemmas for projections, state reads-over-writes, and constructor inversions (`@[simp] theorem get_set_self`, `@[simp] theorem get_set_ne`).
   - Do **not** unfold large recursive evaluators (`evalExpr`, `execStmt`, `lowerCall`) directly with `simp` in downstream proofs. Instead, prove dedicated unfolding/step equations (`exec_stmt_assign`, `exec_stmt_mstore`, `lower_call_static`) and keep implementation internals behind clean API lemmas (or `irreducible` barriers where appropriate).
2. **Compositional State & Frame Lenses**:
   - Express state transitions and invariants via reusable frame/lens predicates (e.g., storage-only updates preserve `memory`, `byteMemory`, `calldata`, `events`, and `sender`; memory-only updates preserve `storage` and `transientStorage`) rather than repeating field-by-field record destruction in every statement proof.
   - `Compiler/Proofs/StateLenses.lean` provides `StorageWordsFrame` (with `refl`/`trans`) plus `@[simp]` projection lenses (`memory_writeUintSlots`, `events_writeAddressFieldSlots`, …) and storage-channel lenses (`transientStorage_writeUintSlots`, `storage_writeTransientTargets`, …) for the source-semantics storage writers; extend it (prove the writer's `StorageWordsFrame` once, derive the lenses) instead of unfolding a writer to read an untouched field.
   - `Compiler/Proofs/Frames.lean` provides `execStmt_*_continue_inv` inversions and `ownedEq_*_of_disjoint` resource lenses; use them instead of `rw [show execStmt … = (match …) from rfl]` + `cases` in statement proofs.
3. **Modular File Decomposition (Avoid Monoliths)**:
   - Split oversized files (`Import.lean`, `Stmt.lean`, `SourceSemantics.lean`, etc.) by construct family or semantic layer with minimal `import` dependencies. Smaller modules reduce `.olean` load times in `turbo-lean`, enable parallel shard verification, and isolate proof maintenance.
4. **Heartbeat Hygiene (Zero `maxHeartbeats` Escalation)**:
   - Never paper over slow elaboration by raising `set_option maxHeartbeats`. If a lemma exceeds default heartbeats:
     1. Replace unconstrained `simp` with `simp only [...]` or `rw [...]`.
     2. Extract complex sub-expressions into `let` / `have` bindings with explicit types.
     3. Split case analyses into standalone helper lemmas (<30 lines each).

### 5.1 Five Architectural Rules (Adapted from `lfglabs-dev/turbo-lean/AGENTS.md`)

1. **Two-Layer Specification Compression (`Layer I` Meta-Specs vs. `Layer II` Corollaries `<= 3` Lines)**:
   - All structural compiler/importer reasoning lives in reusable `Layer I` meta-specifications and algebraic combinators (`Compiler/Proofs/MetaSpecs.lean`, `Compiler/Proofs/EndToEnd/DispatchConfig.lean`, `Compiler/Proofs/IRGeneration/SupportedSpec/SupportProfile.lean`), with `Layer II` instantiations restricted to `<= 3`-line corollaries and `Compiler/Proofs/SpecHarness.lean` table-driven `by decide` rows (`0 native_decide`).
2. **Structural Invariant Enforcement over Stateful Flags**:
   - Enforce memory prologue requirements (`FreePointerPrologueMetaSpec` / `stmtListRequiresFreePointerInit`), effect summaries (`EffectSummary` / `ViewFrameAndCEIMetaSpec`), and low-level shims (`VerifiedCompilerShim`) structurally by catamorphism over `Stmt` rather than scattered manual flags like `encodingMemory := true`.
3. **Import-Cone RSS Budget (`< 450 MiB`) & `.eq_*` Equation Collision Hygiene**:
   - Leaf proof modules (`Compiler/Proofs/IRGeneration/GenericInduction/*.lean`, `Compiler/SolidityImport/*.lean`) must **never** import umbrella modules (`Contract.lean`, `CoreFragment.lean`, `EndToEnd/Base.lean`), and must **never** invoke `simp [compileExprWithInternals]` or `simp [compileStmtWithInternals]` directly on large mutually recursive definitions across sibling modules (instead factor a dedicated helper step and `@[simp]` API lemma).
4. **Mathlib4 Algebraic Proof Style & `< 30`-Line Ratchet**:
   - Use `dsimp only` / `simp only`, `simpa`, `omega`, `bv_decide`, `verity_prove_spec`, and `StateLenses` / `StorageLoc`; avoid `cases <;> cases` cascades, never use `simp_all` on deep inductive types (which triggers `IsEmpty.forall_iff` blowup), and keep every theorem proof under 30 lines.
5. **LOC Reduction & `O(N)` / `O(1)` Complexity Ratchet**:
   - Every refactoring or feature must actively compress specifications and use linear/constant-time data structures: 1-pass `StmtFeatureMask` / `SurfaceMask` catamorphism (`O(|AST|)`), `O(1)` `AstNodeIndex` (`Std.HashMap`), and `O(V+E)` `TrustSurfaceLinear` (`Std.HashSet` / `Std.HashMap`).
6. **Verity 2.0 Total Specs (`FnSpec`), Poka-Yoke Guards & Certified Shims**:
   - Write total contract specifications using `FnSpec` / `FnSpec.Satisfies` (`#gen_fn_spec` in `Verity/Macro/SpecGen.lean`), generic storage frames `unchangedExcept` / `WritesOnly` (`Verity/Specs/Common.lean`, `Verity/Specs/Composition.lean`), typed `StorageSlot` lenses (`@[storage_simps]`), and exact $\mathbb{N}$ conservation (`sumBalancesNat` in `Verity/Specs/Common/Sum.lean`).
   - Never introduce `constructorCompat` workarounds (enforced by `python3 scripts/check_lean_hygiene.py --forbid-constructor-compat`).
   - All Yul/ECM rewrites must be packaged as `CertifiedPatchRule` / `VerifiedCompilerShim.applyCertified` instances (`Compiler/Yul/PatchFramework.lean`, `Compiler/Proofs/VerifiedECMShims.lean`, `Compiler/Proofs/SlotCoalescingShim.lean`), and Layer 2/3 proofs should target the unified `SourceStmtBridged` closure, canonical interpreters (`execStmtCanonical`, `execIRStmtCanonical`), 5-channel `StorageLoc`, and `PureWordBinOp`.

---

## 6. Core Commands & Reference Docs

```bash
export TURBO_LEAN_HOME="${TURBO_LEAN_HOME:-$HOME/.cache/turbo-lean}"
export LEAN_NUM_THREADS=$(nproc)
turbo-lean setup                                                          # Register `turbo-lean mcp` with Claude Code / Codex (when supported)
turbo-lean doctor                                                         # Check toolchain, git >= 2.46, bwrap, and MCP registration (when supported)
turbo-lean --json agent-step F.lean --decl NAME --project-dir .           # Unified hygiene -> audit-spec/fast-check -> kernel check
turbo-lean --json audit-spec F.lean --decl NAME                           # Pre-proof vacuous precondition & postcondition audit
turbo-lean --json fast-check F.lean --decl NAME                           # Counterexample search on a candidate lemma
turbo-lean --json check F.lean --decl NAME --project-dir .                # Incremental declaration check
turbo-lean --json eval F.lean --project-dir . --timeout-ms 30000          # Deterministic warm #eval driver
turbo-lean --json worktree-dedup --project-dir .                          # Multi-worktree CAS hardlink deduplication
turbo-lean --json pr-verify --base origin/main --project-dir .            # Incremental PR + in-kernel axiom check
turbo-lean --json verify-receipt .lake/turbo-receipt.json                 # Verify a pr-verify cryptographic receipt
python3 scripts/check_proof_length.py                                     # Verify all proofs <= 50 lines
turbo-lean --json build --seed-shards --project-dir .                     # Full CAS build when interfaces change
make check                                                                # Run local CI-equivalent validation
make test-python                                                          # Run Python unit tests
make test-foundry                                                         # Run Foundry differential tests
```

- Project overview and review order: [README.md](README.md)
- Contribution conventions: [CONTRIBUTING.md](CONTRIBUTING.md)
- Roadmap: [docs/ROADMAP.md](docs/ROADMAP.md)
- Telemetry & `turbo-lean` benchmarks: [docs/TELEMETRY_AND_TURBO_LEAN_BENCHMARKS.md](docs/TELEMETRY_AND_TURBO_LEAN_BENCHMARKS.md)
- Solidity import guide & per-family checklist: [docs/SOLIDITY_IMPORT.md](docs/SOLIDITY_IMPORT.md)
- Trust assumptions & axioms: [docs/TRUST_ASSUMPTIONS.md](docs/TRUST_ASSUMPTIONS.md), [docs/AXIOMS.md](docs/AXIOMS.md)
