<!-- active-globs: Compiler/ABI/**, .github/workflows/turbo-lean-cache.yml -->
# `verity` Roadmap & Non-Overlapping Contribution Targets

_Layer 3 — Formally Verified EVM Smart Contract Compiler & EDSL_

This file maps **what is actively in flight** (so contributors do not collide with ongoing waves) and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Tracks (In-Flight — Avoid Overlapping Here)

PRs touching the active path globs below are automatically tagged `warn:active-overlap` by `.github/workflows/triage.yml`.

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| Toolchain Pin & Static/Event ABI Decoding (`#3077`, `#3108`, `#3130`) | `Compiler/ABI/**`, `.github/workflows/turbo-lean-cache.yml` | Verified stack `turbo-lean` pin, static-root memory struct decoding, and event array encoding |

---

## 2. Open & Safe-to-Grab Contribution Targets (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target | Scope (Outside Protected Paths) | Local Verification | Win Metric |
| :--- | :--- | :--- | :--- |
| **Proof golf & elaboration speedup in contract and compiler proofs** | `Verity/Proofs/**`, `Compiler/Proofs/**`, `Contracts/**/SpecProofs.lean` | `turbo-lean cache pull && turbo-lean pr-verify` | Reduced check heartbeats & net LOC with `0` new axioms and `0` spec edits |
| **Foundry differential & property-based EVM conformance suites** | `test/**`, `Contracts/**` *(outside `**/Spec.lean` & `Contracts/Specs.lean`)* | `make check && make test-foundry` | Edge-case coverage across calldata, storage layouts, and Yul emission |
| **Developer tutorials & verified contract examples** | `docs-site/**`, `docs/**` *(excluding `AXIOMS.md` & `TRUST_ASSUMPTIONS.md`)* | `turbo-lean pr-verify` | Clear step-by-step EDSL & proof walkthroughs |

### Claim Hygiene (No Permanent Locks)

- Comment on an existing issue (or open a short issue) linking your branch when starting a target.
- **Claims expire automatically after 7 days** without an open draft or ready PR so tasks never stay permanently locked.
