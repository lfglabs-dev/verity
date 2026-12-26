# Contributing to Verity

## Pull requests

Title with a category prefix (`[Layer 3]`, `[Trust Reduction]`,
`[Compiler Enhancement]`, `[Documentation]`, `[Infrastructure]`, …). The body
has a **Summary**, a **Test Plan** (what you ran), and **Related Issues**.
Issues use the templates in `.github/ISSUE_TEMPLATE/`.

Before opening a PR:

```sh
lake build        # every proof must check
make check        # repository checks, as in CI
make test-foundry # property and differential tests (uses vm.ffi)
```

A change to the trust boundary, an axiom, or CI updates
[docs/TRUST_ASSUMPTIONS.md](docs/TRUST_ASSUMPTIONS.md) and
[docs/AXIOMS.md](docs/AXIOMS.md) in the same PR.

To bring a PR branch up to date with main, run
`python3 scripts/rebase_pr_onto_main.py` on a clean branch that matches its
upstream. It rebases onto `origin/main`, takes main's side of generated files
(`artifacts/*.json`, `scripts/verify_sync_spec.json`) and regenerates them once
at the end, union-merges the append-only smoke lists and differential fixture
registries, drops old `chore: regenerate`
commits, and stops with the file list (exit 3) on any other conflict; rerun it
after resolving to resume. It never pushes: it prints the
`git push --force-with-lease` command to run.

## Releases

`.github/workflows/snapshot-release.yml` publishes a snapshot every day at
01:00 UTC: it picks the newest `main` commit whose Verify proofs run passed
`checks` and `ci-gate` and whose Lean code was built green (its own `build` job,
or the last Lean commit's with every commit since green; never an unverified
commit), skips it if that commit or a newer one already has a snapshot tag,
publishes that commit's R2 `.olean` cache (`lake-r2-cache.yml`; if this fails,
nothing is released that day), tags it `vYYYY.MM.DD` (`.N` if taken), and attaches
the `verity-import-check` binaries (same build as `importer-cli-build.yml`),
`lean-toolchain`, `SHA256SUMS.txt` and `latest.json`, with the R2 cache status
in the notes. The selection logic is `scripts/snapshot_release.py` (tests in
`scripts/test_snapshot_release.py`). To release by hand, run the workflow from
`main` with `dry_run` off (optionally `sha` and `tag`); the default `dry_run`
only prints the plan. Tags are never moved or deleted.

## Proof hygiene

Enforced by CI; changing a rule means changing its script.

1. No `sorry` (`scripts/check_lean_hygiene.py` double-checks the build).
2. No new axiom without a same-commit entry in docs/AXIOMS.md
   (`scripts/check_axioms.py`).
3. `PrintAxioms.lean`, `scripts/VerityUnionAxioms.lean` and
   `artifacts/trust_surface_report.json` are generated, never committed:
   `make check` and CI write them (`scripts/generate_print_axioms.py`,
   `scripts/generate_trust_surface_report.py`); run the generators yourself
   before `lake build PrintAxioms` or `make axiom-report`. Repository counts (tests, theorems, lines) are computed
   on demand and never committed: `make status` prints them.
4. Proofs stay under 30 lines; over 50 needs an allowlist entry with a reason
   (`scripts/check_proof_length.py`).
5. No `native_decide` in `Verity/`, `Compiler/` or `Contracts/`, tests included
   (use `#guard` for executable checks), and no `#eval`/`#check`/`#print` in
   proof files.

## Adding an axiom

Avoid it: try to prove it, weaken the lemma, or refactor. If it is truly
needed, document it in docs/AXIOMS.md (statement, soundness justification, why
a proof is not feasible, risk, elimination path) and mark the declaration with
an `AXIOM:` doc comment pointing there.

## Adding a contract or intrinsic

- Write contracts with `verity_contract`; reusable facets are `verity_mixin`s
  that hosts `include`. `python3 scripts/generate_contract.py <Name>`
  scaffolds the files; `scripts/check_contract_structure.py` checks them.
- Refresh `test/property_manifest.json`
  (`python3 scripts/extract_property_manifest.py`) and the other derived
  artifacts (`make refresh-status`); counts are not committed.
- Intrinsics (`verity_intrinsic`) are consumer-owned opcode bindings; see
  [docs/INTRINSICS.md](docs/INTRINSICS.md).
- Solidity imports: see [docs/SOLIDITY_IMPORT.md](docs/SOLIDITY_IMPORT.md) for
  what a new supported construct must ship with.

Layer 3 proof work starts from [Compiler/Proofs/README.md](Compiler/Proofs/README.md).

## PR Lanes, Warm Cache & Controlled Spec Evolution

### 60-Second Warm Build & Local Verification

Every merge to `main` updates a portable `.tlpack` CAS bundle so you never pay for a cold build:

```bash
turbo-lean cache pull
turbo-lean cache pull && turbo-lean pr-verify
```

### Three Automatic PR Lanes

`.github/workflows/triage.yml` and `turbo-lean pr-verify` classify every pull request deterministically against base-pinned `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml):

| PR Lane | What It Touches | Verification & Merge Path |
| :--- | :--- | :--- |
| **`tier:docs-only`** | Markdown & prose (`*.md`, `docs/**`, `ROADMAP.md`) outside `TRUSTED.md` / `AXIOMS.md` | `<10s` docs fast-pass → fast-track squash merge |
| **`tier:mechanical-only`** | Proofs, optimizations, tests, or non-TCB code (`0` protected paths, `0` spec statement edits, within anti-slop bounds) | Full mechanical verification (`0 sorryAx`, standard axioms only, no `maxHeartbeats` bumps) → **auto-merge** (trusted) or **`ready:fast-track`** 1-click merge (forks) |
| **`tier:spec-or-tcb-delta`** | Any path in `protected_paths` (`Spec*`, `Kernel.lean`, `TRUSTED.md`, C shims, build/CI config) or any edited theorem statement | Full audit + **30-Second Human Spec Brief** + `@Th0rgal` / `CODEOWNERS` review (never auto-merged) |

### Contribution Rules

1. **One idea per PR**: Keep diffs small, focused, and easy to verify (prefer net line deletions and reuse existing lemmas). Check [`ROADMAP.md`](ROADMAP.md) first to avoid overlapping active tracks.
2. **Sanctuary of specifications**: Do **not** modify executable specifications, theorem statements, or `protected_paths` inside a proof-golf, bugfix-test, or performance PR.
3. **Strict axiom & anti-slop hygiene**: Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) unless explicitly documented in the repository TCB. No `sorry`, `admit`, unapproved `native_decide`, linter suppressions, or `set_option maxHeartbeats` / `maxRecDepth` escalations. PRs exceeding `+400` net LOC or `12` non-doc files are flagged `warn:anti-slop` for manual review.
4. **AI-assisted & autonomous PRs**: Welcome on the exact same mechanical bar — run `turbo-lean cache pull && turbo-lean pr-verify` locally, keep diffs tight, and never submit unverified proof dumps.

### Controlled Specification & TCB Changes (`tier:spec-or-tcb-delta`)

When a PR legitimately needs to edit a specification or protected TCB file, state one of three reasons in the PR body and include a **30-Second Spec Brief**:

- `spec:bug-gap` — closes a real bug or missing invariant gap in prior specifications.
- `spec:simplify` — simplifies or clarifies specifications without weakening guarantees.
- `spec:relax-constraint` — relaxes an overly rigid constraint that blocked proof while preserving all bug-catching properties (existing mutant/negative tests stay green).

```markdown
### Spec Brief
- **Reason**: `spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`
- **Property & concrete harm prevented**: <1 plain-English sentence>
- **Assumptions & out-of-scope**: <plain-English boundary>
- **Positive witness**: <reachable domain trace or test>
```
