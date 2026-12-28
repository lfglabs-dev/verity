#!/usr/bin/env python3
"""Generate/check deterministic EVMYulLean fork-audit artifact.

Records the exact divergence between ``lfglabs-dev/EVMYulLean`` (the fork
Verity depends on) and its upstream ``NethermindEth/EVMYulLean``. The
artifact answers the audit question: "What code in Verity's pinned
EVMYulLean dependency is NOT identical to the upstream reference?"

The fork audit is a required trust-surface document under Issue #1722:
every fork-side divergence must be minimal, visibility-preserving, and
documented here so that downstream auditors can review exactly what
Verity is trusting beyond upstream EVMYulLean's Ethereum conformance
test suite.

This script does NOT fetch from GitHub at build time (CI may run
offline). Instead, the audit contents are hand-maintained as a
constant below, and this script simply serializes them into a
deterministic JSON artifact and checks that the on-disk artifact
matches. The on-disk SHA in ``lake-manifest.json`` is cross-checked
against the ``pinned_commit`` field to catch silent drift: if Verity
bumps the pinned EVMYulLean commit, this script fails, forcing the
developer to regenerate the audit manifest.

Usage:
    python3 scripts/generate_evmyullean_fork_audit.py
    python3 scripts/generate_evmyullean_fork_audit.py --check
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

from property_utils import ROOT

LAKE_MANIFEST = ROOT / "lake-manifest.json"
EVMYUL_FREE_PACKAGES = frozenset({"verity-core"})
SOLIDCORE_MANIFEST = ROOT / "packages/verity-solidcore/lake-manifest.json"

PACKAGE_MANIFESTS = [
    manifest
    for manifest in sorted((ROOT / "packages").glob("*/lake-manifest.json"))
    if manifest != SOLIDCORE_MANIFEST and manifest.parent.name not in EVMYUL_FREE_PACKAGES
]
EVMYUL_FREE_MANIFESTS = [
    manifest
    for manifest in sorted((ROOT / "packages").glob("*/lake-manifest.json"))
    if manifest.parent.name in EVMYUL_FREE_PACKAGES
]
LAKE_MANIFESTS = [LAKE_MANIFEST, *PACKAGE_MANIFESTS]
DEFAULT_OUTPUT = ROOT / "artifacts" / "evmyullean_fork_audit.json"

# Hand-maintained record of the fork's divergence from upstream.
# When the pinned commit changes, update this dict and re-run the
# generator. The script's check mode will refuse to pass if the pinned
# commit in lake-manifest.json disagrees with ``pinned_commit`` here.
FORK_AUDIT = {
    "schema_version": 1,
    "fork_url": "https://github.com/lfglabs-dev/EVMYulLean",
    "upstream_url": "https://github.com/NethermindEth/EVMYulLean",
    "pinned_commit": "5a8e79e6a019cee775ba23ab1a48e10a18d7bb0b",
    # The standalone bridge needs the external-call snapshot API. A toolchain
    # match does not imply that this fork is interchangeable with the root.
    "solidcore": {
        "manifest": "packages/verity-solidcore/lake-manifest.json",
        "branch_point": "36c20dd054723f9003b1c956bb793828c0d5c912",
        "pinned_commit": "7f67eca5ddf3b0e1385cc4c19f285ddb693e43f2",
        "commits": [
            {
                "sha": "7f67eca5ddf3b0e1385cc4c19f285ddb693e43f2",
                "title": "Add account code byte image and external-call return helper",
                "file": "Conform/TestRunner.lean, EvmYul/{MachineStateOps,State/Account,StateOps}.lean",
                "category": "builtin-addition",
                "semantic_change": False,
                "rationale": "OpenWorld needs accountCodeImage and codeBytes. Interaction needs finishExternalCall.",
                "diff_summary": "4 files changed, 34 insertions(+), 1 deletion(-).",
                "trust_impact": "Bridge only. Extends the account record and its derived equality. "
                    "Existing EVM instruction semantics do not call the helpers. "
                    "This does not certify external-call correspondence.",
            },
        ],
    },
    "upstream_base": "047f63070309f436b66c61e276ab3b6d1169265a",
    "fork_ahead_by": 37,
    "fork_behind_by": 0,
    "divergence_summary": (
        "The fork has 37 audited commits beyond the recorded upstream base, "
        "covering Lean 4.22/4.24/4.31/4.36/4.37.1 compatibility, total D_J (#4), EVM "
        "proof-facing step/block/memory/interpreter/observation layers (#5, "
        "#6, #7, #8, #9, #10), and EVMYulLean 2.0 Waves E1-E4 (BitVec 256, "
        "total multi-fork Gas.lean, 7 Specs, 4 MetaSpecs, and Yul primCall "
        "EIP-214/frame fixes), two CI changes, a module-initialisation fix "
        "(no precompile fixture runs Python at start-up), a build fix (the "
        "FFI library looks for its EthereumTests submodule in its own package), "
        "pure Lean Keccak-f[1600] sponge + Yul Checkpoint/leave/switch/return-init "
        "conformance fixes (#20), Lean 4.37.1 / Mathlib v4.37.1 module-boundary "
        "imports (#21), and three further EVM-conformance fixes: "
        "the Yul RETURNDATACOPY step halts on an out-of-bounds read (EIP-211), "
        "a Yul REVERT carries the bytes it returns (EIP-140), and a reverted "
        "child call exposes them to the caller (EIP-211), with their tests."
    ),
    "commits": [
        {
            "sha": "ed9215e9ba8e3fa73128f3b67131793a01db332f",
            "title": "feat: expose powAux for downstream formal verification",
            "file": "EvmYul/UInt256.lean",
            "category": "visibility",
            "semantic_change": False,
            "rationale": (
                "Remove `private` modifier from `EvmYul.UInt256.powAux` "
                "(binary-exponentiation accumulator for `UInt256.exp`). "
                "In Lean 4.22.0 private declarations cannot be unfolded "
                "across module boundaries (`simp only`, `unfold`, and "
                "`delta` all fail) because their equational theorems are "
                "also private (Lean 4 PR #8519). Exposing the function "
                "unblocks Verity's inductive bridge proof for the `exp` "
                "builtin in `EvmYulLeanBridgeLemmas.lean`."
            ),
            "diff_summary": (
                "1 file changed, 2 insertions(+), 1 deletion(-): strip "
                "`private` from one `def`, add a doc comment. No behavior "
                "change."
            ),
            "trust_impact": (
                "Zero. Visibility is a module-system concept with no "
                "runtime or logical effect on term evaluation."
            ),
        },
        {
            "sha": "7b54b8f38bb68ee930d00d39c1b11dd60fb123c8",
            "title": "fix: replace deprecated nativeLibDir with staticLibDir",
            "file": "lakefile.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": (
                "`Lake.Package.nativeLibDir` was deprecated in Lean "
                "4.22.0 in favor of `staticLibDir`. The fork pins to "
                "Lean 4.22.0 to match Verity's toolchain, so the fix "
                "silences a build-time warning that Verity's build "
                "would otherwise promote to an error under its "
                "`-Dwarnings.toErrors=true` CI policy."
            ),
            "diff_summary": (
                "1 file changed, 1 insertion(+), 1 deletion(-): rename "
                "one field reference in the FFI extern-lib build step. "
                "No behavior change."
            ),
            "trust_impact": (
                "Zero. Lake build metadata only; compiled output is "
                "byte-identical up to path naming."
            ),
        },
        {
            "sha": "b353c7583ea36e49dbbffd57f5b25f4d01226e15",
            "title": "ffi: expose zero byte array body",
            "file": "EvmYul/FFI/ffi.lean",
            "category": "visibility",
            "semantic_change": False,
            "rationale": (
                "Replace the opaque `ByteArray.zeroes` extern declaration "
                "with a kernel-visible Lean body using `Array.replicate`. "
                "The attached extern name remains the same, preserving the "
                "runtime FFI target while allowing downstream proofs to unfold "
                "the size and byte contents of zero-filled padding."
            ),
            "diff_summary": (
                "1 file changed, 1 insertion(+), 1 deletion(-): replace one "
                "opaque declaration with an equivalent Lean definition. No "
                "behavior change."
            ),
            "trust_impact": (
                "Low. This makes the existing zero-fill behavior visible to "
                "Lean's kernel for proofs; it does not alter Yul/EVM execution "
                "semantics or the extern symbol used by compiled code."
            ),
        },
        {
            "sha": "7785a9bba344db917e42b7f1033ee8346197bb40",
            "title": "Expose checkpoint state projections",
            "file": "EvmYul/Yul/StateOps.lean",
            "category": "visibility",
            "semantic_change": False,
            "rationale": (
                "Expose the saved shared-state and varstore inside Yul "
                "checkpoint states through existing projection helpers. "
                "Downstream proofs need these projections after revived "
                "control-flow paths; the change reads data already stored in "
                "the checkpoint and does not alter execution, checkpoint "
                "construction, or revival behavior."
            ),
            "diff_summary": (
                "1 file changed, 20 insertions(+), 5 deletions(-): refine "
                "`toSharedState`, `executionEnv`, `toMachineState`, `toState`, "
                "and `store` to project from checkpoint states instead of "
                "falling back to `default`. No execution rule changes."
            ),
            "trust_impact": (
                "Low. This changes proof-facing state query behavior on "
                "checkpoint values only; it does not change Yul/EVM execution "
                "semantics or runtime state transitions."
            ),
        },
        {
            "sha": "38d53df8b4488d5322894619ea8385fcbb2e6f5d",
            "title": "chore: upgrade Lean toolchain to v4.24.0",
            "file": "lean-toolchain, lakefile.lean, lake-manifest.json, Conform/Wheels.lean, EvmYul/Yul/YulNotation.lean, EvmYul/EVM/Semantics.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": (
                "Move the fork and its Mathlib dependency from Lean 4.22.0 "
                "to Lean 4.24.0 so downstream Verity projects can use the "
                "same toolchain as lean-lsp-mcp 0.28.0. Adapt JSON object "
                "iteration to Std.TreeMap.Raw, update the custom Yul parser "
                "to current parser-context APIs and non-conflicting syntax "
                "category names, and make a UInt256 zero literal explicit."
            ),
            "diff_summary": (
                "6 files changed, 82 insertions(+), 60 deletions(-): update "
                "toolchain metadata and mechanical compatibility points for "
                "Lean 4.24.0. The EvmYul default target still builds all 1059 "
                "jobs successfully."
            ),
            "trust_impact": (
                "Low. The migration preserves the existing JSON conversion, "
                "Yul syntax and execution behavior while adopting renamed or "
                "stricter Lean 4.24 APIs. No EVM/Yul transition rule changes."
            ),
        },
        {
            "sha": "fc8e4788cef3af6d41a2ab5022c2c68fc107e25d",
            "title": "Merge pull request #2 from lfglabs-dev/codex/lean424-checkpoint",
            "file": "merge commit",
            "category": "merge",
            "semantic_change": False,
            "rationale": "Merge commit combining the audited Lean 4.24 and checkpoint-projection changes.",
            "diff_summary": "Merge-only history node; content is enumerated by its parent commits.",
            "trust_impact": "Zero beyond the individually audited parent commits.",
        },
        {
            "sha": "2400ef4ec3db40da832a1d0394f1726e299ed632",
            "title": "Merge pull request #1 from lfglabs-dev/fix/checkpoint-state-queries",
            "file": "merge commit",
            "category": "merge",
            "semantic_change": False,
            "rationale": "Merge commit landing the audited checkpoint projection and Lean 4.24 changes.",
            "diff_summary": "Merge-only history node; content is enumerated by its parent commits.",
            "trust_impact": "Zero beyond the individually audited parent commits.",
        },
        {
            "sha": "2850ea1b2785bffb9ae44b36c1e7516d02fe6826",
            "title": "chore: upgrade to Lean 4.31.0",
            "file": "lean-toolchain, lakefile.lean, lake-manifest.json",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Update Lean, Mathlib, and Lake metadata from 4.24 to 4.31.",
            "diff_summary": "3 files changed, 17 insertions(+), 16 deletions(-).",
            "trust_impact": "Low; build metadata only.",
        },
        {
            "sha": "8401b6e668fc48c145c14acb4e8c52fca8c80d74",
            "title": "fix: adapt bitwise xor to Lean 4.31",
            "file": "EvmYul/UInt256.lean, lakefile.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Adapt xor notation and the Lake version declaration to Lean 4.31 APIs.",
            "diff_summary": "2 files changed, 2 insertions(+), 2 deletions(-).",
            "trust_impact": "Low; type-directed compatibility changes preserve xor behavior.",
        },
        {
            "sha": "4060647fc55121d2575e64fa5dc37af62117e08f",
            "title": "fix: convert string slice before lowercasing",
            "file": "EvmYul/Wheels.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Materialize the Lean 4.31 string slice before applying lowercase conversion.",
            "diff_summary": "1 file changed, 1 insertion(+), 1 deletion(-).",
            "trust_impact": "Low; preserves the parsed lowercase string.",
        },
        {
            "sha": "959420a4b00e07939aa2a2a6d5f430aa94e35438",
            "title": "fix: preserve homogeneous xor instance",
            "file": "EvmYul/UInt256.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Make the UInt256 xor instance result type explicit under Lean 4.31.",
            "diff_summary": "1 file changed, 1 insertion(+), 1 deletion(-).",
            "trust_impact": "Low; instance elaboration only.",
        },
        {
            "sha": "d4afe3be9b9160a6162f084f3b187dc3c7282b66",
            "title": "fix: migrate RBMap usage to Std TreeMap",
            "file": "Conform/*.lean, EvmYul/**/*.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Replace removed RBMap construction and traversal APIs with Std.TreeMap equivalents.",
            "diff_summary": "13 files changed, 25 insertions(+), 39 deletions(-).",
            "trust_impact": "Low; collection representation migration preserves keys and values.",
        },
        {
            "sha": "26ed6f948fd2d555325b4c4bfb7001237b752063",
            "title": "fix: adapt maps and slices for Lean 4.31",
            "file": "Conform/Wheels.lean, EvmYul/Maps/StorageMap.lean, EvmYul/Yul/YulNotation.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Adapt remaining map and slice call sites to their Lean 4.31 types.",
            "diff_summary": "3 files changed, 2 insertions(+), 6 deletions(-).",
            "trust_impact": "Low; mechanical API compatibility.",
        },
        {
            "sha": "ab541b3febf7f3c75dbee43ff98f594aa7fe5cfc",
            "title": "fix: update TreeMap APIs for Lean 4.31",
            "file": "Conform/*.lean, EvmYul/**/*.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Update TreeMap lookup, fold, and conversion calls to Lean 4.31 signatures.",
            "diff_summary": "13 files changed, 69 insertions(+), 65 deletions(-).",
            "trust_impact": "Low; preserves collection operations while changing API spelling.",
        },
        {
            "sha": "76653da7c02d2359e6058872702b99e37fd377db",
            "title": "fix: complete Lean 4.31 collection migration",
            "file": "EvmYul/EVM/Semantics.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Complete the remaining collection conversions in EVM semantics.",
            "diff_summary": "1 file changed, 3 insertions(+), 3 deletions(-).",
            "trust_impact": "Low; representation-compatible collection access.",
        },
        {
            "sha": "7a33dd5f20d1fcff7fe960f8ed14627d81277c97",
            "title": "fix: return arrays from conformance partition",
            "file": "Conform/Main.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Convert the partition result to the array type required by Lean 4.31.",
            "diff_summary": "1 file changed, 1 insertion(+), 1 deletion(-).",
            "trust_impact": "Low; preserves partition membership and ordering.",
        },
        {
            "sha": "01f260fe7cbffce47b7babe7d55e4e4f41bdec7a",
            "title": "fix: use product keys with Lean 4.31 JSON objects",
            "file": "Conform/Main.lean, Conform/TestParser.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Project JSON object key/value products using the Lean 4.31 object API.",
            "diff_summary": "2 files changed, 2 insertions(+), 2 deletions(-).",
            "trust_impact": "Low; preserves the same JSON keys and values.",
        },
        {
            "sha": "f7e4ee0dc8f8d5265ce822a937ab5be771f182e9",
            "title": "Merge pull request #3 from lfglabs-dev/codex/lean-4.31.0",
            "file": "merge commit",
            "category": "merge",
            "semantic_change": False,
            "rationale": "Merge commit landing the ten individually audited Lean 4.31 compatibility commits.",
            "diff_summary": "Merge-only history node; content is enumerated by its parent commits.",
            "trust_impact": "Zero beyond the individually audited parent commits.",
        },
        {
            "sha": "0ff72b2db35302305fccb1d4f42b480434b77bfe",
            "title": "feat: make D_J total via structural recursion (#4)",
            "file": "EvmYul/EVM/Semantics.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Replace partial D_J_aux with structural recursion on fuel bounded by ByteArray.size so D_J is kernel-reducible.",
            "diff_summary": "1 file changed, 14 insertions(+), 5 deletions(-).",
            "trust_impact": "Improves kernel transparency of JUMPDEST scanning without changing jumpdest set.",
        },
        {
            "sha": "9d8eda705793eba448fd67850168af515e7fdc7a",
            "title": "feat(evm): add proof-facing step runs (#5)",
            "file": "EvmYul.lean, EvmYul/EVM/Proof/Execution.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Add proof-facing XStep/XRuns step decomposition for EVM execution.",
            "diff_summary": "2 files changed, 493 insertions(+).",
            "trust_impact": "Additive proof module; zero sorry, zero new axioms.",
        },
        {
            "sha": "d164b61b995f4f553e975db9cfe3640d0aeefafa",
            "title": "feat(evm): F4d runUntil, basic-block composition, and block tactics (#8)",
            "file": "EvmYul.lean, EvmYul/EVM/Proof/Block.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Add basic-block RunUntil/XReaches composition and block tactics.",
            "diff_summary": "2 files changed, 735 insertions(+).",
            "trust_impact": "Additive proof module; zero sorry, zero new axioms.",
        },
        {
            "sha": "b62586650b4f96cc6da25f36574aaa8f329a6420",
            "title": "feat(evm): memory read-over-write lemmas for MSTORE/MSTORE8/RETURN (#9)",
            "file": "EvmYul.lean, EvmYul/EVM/Proof/Memory.lean, EvmYul/EVM/Proof/MemoryStep.lean, EvmYul/UInt256.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Add memory read-over-write lemmas and fixed-width byte expansion bridges.",
            "diff_summary": "4 files changed, 1074 insertions(+).",
            "trust_impact": "Additive proof modules and byte-encoding lemmas; zero sorry, zero new axioms.",
        },
        {
            "sha": "b615ceca315c63059461f7a7a3085be33d829928",
            "title": "feat(evmyullean-2.0): consolidate Waves E1-E4, F4b/F4c/Osaka proofs, and Yul primCall fixes",
            "file": "EvmYul/UInt256.lean, EvmYul/EVM/Gas.lean, EvmYul/EVM/JumpdestTotal.lean, EvmYul/EVM/PragueOsakaSpecs.lean, EvmYul/EVM/Proof/{Interpreter,Observation}.lean, EvmYul/Specs/*, EvmYul/MetaSpecs/*, EvmYul/Yul/{GasInterpreter,MessageCallCombinator,Interpreter}.lean",
            "category": "semantic-change",
            "semantic_change": True,
            "conformance_fix": {
                "eip": "EIP-214",
                "tests": ["yulSemanticsTests test₃", "yulSemanticsTests test₁₀"],
            },
            "rationale": "Consolidate EVMYulLean 2.0 Waves E1-E4 (BitVec 256, total multi-fork Gas.lean, 7 Specs, 4 MetaSpecs), F4b/F4c/Osaka proof layers, and Yul primCall EIP-214/frame restoration fixes.",
            "diff_summary": "31 files changed, 4500 insertions(+), 342 deletions(-).",
            "trust_impact": "A static child violation fails the child and restores the caller frame. The cited tests cover that behavior, not all gas or fork changes in this commit.",
        },
        {
            "sha": "a132798069be50e8b03f88d6a96f2618c128ae7f",
            "title": "feat(yul): deduplicate primCall message-call return via finishChildCallOutcome and wire consumeYulGas (primCallWithGas)",
            "file": "EvmYul/Yul/Interpreter.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Factor the four identical CALL/STATICCALL/CALLCODE/DELEGATECALL child-outcome blocks into finishChildCallSuccess/finishChildCallOutcome, and add the gas-accounting wrapper primCallWithGas with its lemmas. The STATICCALL success path previously also re-applied setStatic with the parent's perm, which restoreParentCallEnv already restores; its depth-limit and missing-contract branches returned setStatic (setStatic s0 false) s0.perm, which is s0. primCallWithGas is not called by exec/eval.",
            "diff_summary": "1 file changed, 116 insertions(+), 165 deletions(-).",
            "trust_impact": "None: the message-call return semantics are unchanged; the gas wrapper and lemmas are additive.",
        },
        {
            "sha": "f78945ce2cf2d522ec037ad1440cd153c3086064",
            "title": "ci: install Python precompile dependencies before lean-action (#11)",
            "file": ".github/workflows/lean_action_ci.yml",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "CI-only: install the Python precompile dependencies and run yulSemanticsTests in the Lean Action workflow.",
            "diff_summary": "1 file changed, 13 insertions(+).",
            "trust_impact": "None: no Lean source changes.",
        },
        {
            "sha": "eb0b6ddfab7daacbc3963f8fbb765853fee6ccb0",
            "title": "fix(yul): halt on out-of-bounds RETURNDATACOPY (EIP-211) (#12)",
            "file": "EvmYul/Semantics.lean, EvmYul/Yul/Exception.lean, EvmYul/Yul/Interpreter.lean, EvmYul/Yul/YulSemanticsTests/Main.lean",
            "category": "semantic-change",
            "semantic_change": True,
            "conformance_fix": {
                "eip": "EIP-211",
                "tests": ["yulSemanticsTests test₆", "yulSemanticsTests test₇"],
                "upstream_pr": "https://github.com/lfglabs-dev/EVMYulLean/pull/12",
            },
            "rationale": "The Yul RETURNDATACOPY step zero-padded a read past the return-data buffer, while the EVM (and EvmYul's own EVM semantics) halt exceptionally. The Yul step now raises InvalidMemoryAccess, mapped to the exceptional-halt state. This narrows the set of successful Yul executions to those a real EVM accepts.",
            "diff_summary": "4 files changed, 27 insertions(+), 2 deletions(-).",
            "trust_impact": "Closes a soundness gap: Layer-3 theorems no longer admit runs that a real EVM aborts. Verity proofs that used the unconditional step lemma now carry the in-bounds hypothesis.",
        },
        {
            "sha": "cdbb9b8aa1e9afbd30190332fe6d7e57facad48d",
            "title": "feat(yul): Yul.Exception.Revert carries the bytes REVERT returns (#13)",
            "file": "EvmYul/Semantics.lean, EvmYul/Yul/Exception.lean, EvmYul/Yul/Interpreter.lean, EvmYul/MetaSpecs/DialectCommutation.lean",
            "category": "semantic-change",
            "semantic_change": True,
            "conformance_fix": {
                "eip": "EIP-140",
                "tests": ["yulSemanticsTests test₈"],
                "upstream_pr": "https://github.com/lfglabs-dev/EVMYulLean/pull/13",
            },
            "rationale": "Yul REVERT computed its returned bytes (H_return after evmRevert) and then threw an argument-less Revert, so the bytes were unobservable. Revert now carries them. Control flow is unchanged: every consumer still treats a Revert as a rollback.",
            "diff_summary": "4 files changed, 10 insertions(+), 8 deletions(-).",
            "trust_impact": "Adds an observation, removes none: Verity's .Revert matches and revert lemmas state the bytes (native revert(0, 0) returns none from a running state).",
        },
        {
            "sha": "45b9fd069c1f2f9651f95ef2b67edfe05bb4bc78",
            "title": "fix(yul): a reverted child call exposes its revert data to the caller (#14)",
            "file": "EvmYul/Yul/Interpreter.lean",
            "category": "semantic-change",
            "semantic_change": True,
            "conformance_fix": {
                "eip": "EIP-211",
                "tests": ["yulSemanticsTests test₉"],
                "upstream_pr": "https://github.com/lfglabs-dev/EVMYulLean/pull/14",
            },
            "rationale": "A Yul call whose callee reverted left the caller's returndata empty and its output area untouched, while EvmYul's own EVM CALL (and the EVM) copies the callee's output to the output area and makes it the returndata whether or not the callee reverted. finishChildCallRevert now does the same; a static-mode violation still yields empty returndata.",
            "diff_summary": "1 file changed, 25 insertions(+), 4 deletions(-).",
            "trust_impact": "Closes a conformance gap: Layer-3 runs that bubble a callee's revert reason now see its bytes instead of an empty buffer.",
        },
        {
            "sha": "efca6fc7c85b4fc37612c477b43ee601a5c4099d",
            "title": "test(yul): REVERT returns its memory slice; a reverted child exposes it (#15)",
            "file": "EvmYul/Yul/YulSemanticsTests/Main.lean",
            "category": "lemma-addition",
            "semantic_change": False,
            "rationale": "Test-only: yulSemanticsTests test₈ (REVERT bytes) and test₉ (reverted child call returndata and output area).",
            "diff_summary": "1 file changed, 19 insertions(+).",
            "trust_impact": "None: no semantics source changes.",
        },
        {
            "sha": "ae4a91a1988ce743685fd22889a089e880c4f907",
            "title": "ci: run yulSemanticsTests and fail on any failed check; fix test₃ (#16)",
            "file": ".github/workflows/lean_action_ci.yml, EvmYul/Yul/YulSemanticsTests/Main.lean, README.md",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "CI and tests only: the Lean Action workflow runs yulSemanticsTests and fails on any failed check, and test₃'s expectation is corrected.",
            "diff_summary": "3 files changed, 54 insertions(+), 12 deletions(-).",
            "trust_impact": "None: no semantics source changes.",
        },
        {
            "sha": "36c20dd054723f9003b1c956bb793828c0d5c912",
            "title": "fix(evm): no precompile fixture runs Python at module initialisation (#17)",
            "file": "EvmYul/EVM/PrecompiledContracts.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Four private closed fixtures (bn_addOutput₀/₁, bn_mulOutput, snarkvOutput) ran the BN precompiles' Python scripts through unsafePerformIO during module initialisation, so every executable importing EvmYul panicked at start-up outside the package root. They now take (_ : Unit); nothing outside the file uses them.",
            "diff_summary": "1 file changed, 5 insertions(+), 5 deletions(-).",
            "trust_impact": "None: the precompile definitions are unchanged; only when the private fixtures are evaluated changes.",
        },
        {
            "sha": "89cfc376f49f2b460c158cc8386d775ff93b4ca2",
            "title": "fix(lake): look for EthereumTests in this package, not in the working directory (#18)",
            "file": "lakefile.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "libleanffi checked for EthereumTests and ran a bare `git submodule update --init` relative to the working directory, which for a dependent project is that project's root: every FFI build fetched the dependent's submodules, failing under a network-free build. The check and the command now use the package directory and name the EthereumTests submodule only.",
            "diff_summary": "1 file changed, 7 insertions(+), 2 deletions(-).",
            "trust_impact": "None: build script only; no Lean or C source changes.",
        },
        {
            "sha": "bd2b3b3fe62d05ae0ba1f374dcf2b4be54216bfb",
            "title": "chore: upgrade to Lean 4.36.0 and Mathlib v4.36.0 (#19)",
            "file": "lean-toolchain, lakefile.lean, lake-manifest.json, EvmYul/{Semantics,EVM/Semantics,UInt256,Wheels,Pretty,Yul/SizeLemmas}.lean, Conform/{Main,Model,Wheels}.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Update Lean, Mathlib, and Lake metadata from 4.31 to 4.36 and adapt the sources: drop the removed Mathlib.Data.Array.Defs import; remove the no-op Id.run/debug wrapper around Semantics.step (definitionally unchanged); dispatch precompiles on p.val, which is equivalent for every AccountAddress because each precompile number is below AccountAddress.size; add @[simp] UInt256.toBitVec_inj; make Identifier an abbrev of String so Expr.Var string literals stay type-correct at instance transparency; rename IsAntisymm/IsTotal to Std.Antisymm/Std.Total and String.trim to trimAscii.",
            "diff_summary": "12 files changed, 38 insertions(+), 30 deletions(-).",
            "trust_impact": "None: no EVM/Yul execution semantics change; the reviewed equivalences (step, precompile dispatch) are definitional or pointwise.",
        },
        {
            "sha": "1f547b6c00c188135438900286d31ae3122bc183",
            "title": "feat(keccak,yul): pure Keccak-f[1600] sponge and Yul Checkpoint/leave semantics (#20)",
            "file": "EvmYul/FFI/{ffi.c,ffi.lean}, EvmYul/MachineStateOps.lean, EvmYul/Specs/PureKeccak256.lean, EvmYul/SpongeHash/Keccak256.lean, EvmYul/Yul/{Interpreter,LeaveRegressionTest,YulNotation,YulSemanticsTests/Main}.lean, README.md, lakefile.lean",
            "category": "semantic-change",
            "semantic_change": True,
            "conformance_fix": {
                "spec": "Solidity-Yul-Spec",
                "tests": [
                    "EvmYul/Yul/LeaveRegressionTest.lean (switch_selected, loop_leave, call_leave)",
                    "EvmYul/Specs/PureKeccak256.lean (machine_keccak256_eq, machine_keccak256_result)",
                    "yulSemanticsTests",
                ],
                "upstream_pr": "https://github.com/lfglabs-dev/EVMYulLean/pull/20",
            },
            "rationale": "Replace external C Keccak FFI with a pure Lean Keccak-f[1600] sponge (with machine correspondence proofs over zero-padded memory slices), zero-initialize Yul function return variables on call, propagate Yul Checkpoint states through blocks and statements, evaluate only the selected switch branch, and parse an omitted switch default as empty rather than break per the Solidity Yul specification.",
            "diff_summary": "11 files changed, 549 insertions(+), 108 deletions(-).",
            "trust_impact": "Eliminates external C Keccak FFI in favor of a kernel-visible pure Lean sponge and aligns Yul leave/checkpoint/switch/return-init execution with the Solidity Yul specification; downstream Verity proofs unfolding Yul exec guard on non-Checkpoint states.",
        },
        {
            "sha": "30f68bbe0f1e198132d5fcfd540d6e5341372a71",
            "title": "Move Mathlib imports behind public module boundaries for Lean 4.37.1",
            "file": "lean-toolchain, lakefile.lean, lake-manifest.json, EvmYul/Imports/*.lean, EvmYul/**/*.lean, Conform/Wheels.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Update Lean toolchain and Mathlib to v4.37.1 (58f6e1ab) and re-export narrowly grouped Mathlib modules under EvmYul/Imports/ for Lean 4.37 module-system compatibility on top of #20, with zero EVM/Yul semantic changes.",
            "diff_summary": "29 files changed, 74 insertions(+), 49 deletions(-).",
            "trust_impact": "None: toolchain and import-boundary refactoring only; no EVM/Yul semantics or interpreter logic changes.",
        },
        {
            "sha": "f98f1a3c04ebfff56cae2ec03e71c42933912a19",
            "title": "Merge pull request #21 from lfglabs-dev/codex/lean-4371",
            "file": "merge commit",
            "category": "merge",
            "semantic_change": False,
            "rationale": "Merge commit landing the audited Lean 4.37.1 and Mathlib v4.37.1 migration (#21) on lfglabs-dev/EVMYulLean main.",
            "diff_summary": "Merge-only history node; content is enumerated by its parent commits.",
            "trust_impact": "Zero beyond the individually audited parent commits.",
        },
        {
            "sha": "5a8e79e6a019cee775ba23ab1a48e10a18d7bb0b",
            "title": "fix(lake): split semicolon-joined statements in cloneWithCache (#22)",
            "file": "lakefile.lean",
            "category": "toolchain",
            "semantic_change": False,
            "rationale": "Split the single-line `dbg_trace ...; GitRepo.clone ...` in `cloneWithCache` into an equivalent indented `do` block so static Lakefile parsers (turbo-lean) accept `evmyul/lakefile.lean`.",
            "diff_summary": "1 file changed, 3 insertions(+), 1 deletion(-).",
            "trust_impact": "None: pure Lakefile formatting change with identical build behavior and zero EVM/Yul semantics impact.",
        },
    ],
    "audit_methodology": [
        "1. Clone lfglabs-dev/EVMYulLean at pinned commit into a local worktree.",
        "2. Add NethermindEth/EVMYulLean as `upstream` remote and fetch.",
        "3. Compute `git merge-base upstream/main origin/main` to find the divergence point.",
        "4. For each commit in `upstream/main..origin/main`, record SHA, title, touched files, and categorize as {visibility, toolchain, lemma-addition, builtin-addition, semantic-change, merge}.",
        "5. Reject a `semantic-change` commit unless it is an EVM/Yul-conformance fix: it must cite the EIP or allowlisted Yul specification it brings the semantics in line with and the tests that check it (`conformance_fix`). Any other semantic change needs explicit Issue #1722 scope expansion.",
        "6. Commit this artifact alongside Verity's lake-manifest.json pin bump.",
    ],
    "reproduction": {
        "script": "scripts/generate_evmyullean_fork_audit.py",
        "steps": [
            "git clone https://github.com/lfglabs-dev/EVMYulLean",
            "cd EVMYulLean",
            "git remote add upstream https://github.com/NethermindEth/EVMYulLean.git",
            "git fetch upstream",
            "git log --oneline upstream/main..origin/main",
            "git diff --stat upstream/main..origin/main",
        ],
    },
    "trust_boundary": (
        "Verity's effective trust boundary for Yul/EVM semantics is "
        "(upstream NethermindEth/EVMYulLean at commit "
        "047f63070309f436b66c61e276ab3b6d1169265a) plus the 37 fork commits "
        "enumerated above. The semantic ones are EVM/Yul-conformance fixes "
        "(each cites its EIP or Solidity Yul spec and tests); the others do "
        "not touch EVM/Yul execution semantics, so upstream Ethereum "
        "conformance test coverage applies transitively to them."
    ),
}

ALLOWED_CATEGORIES = frozenset({
    "visibility",
    "toolchain",
    "lemma-addition",
    "builtin-addition",
    "semantic-change",
    "merge",
})
ALLOWED_CONFORMANCE_SPECS = frozenset({
    "Solidity-Yul-Spec",
})


def _read_evmyul_package(manifest_path: Path) -> dict[str, object]:
    """Extract the ``evmyul`` package entry from a Lake manifest."""
    with manifest_path.open("r", encoding="utf-8") as f:
        manifest = json.load(f)
    for pkg in manifest.get("packages", []):
        if pkg.get("name") == "evmyul":
            return pkg
    raise RuntimeError(f"evmyul package not found in {manifest_path.relative_to(ROOT)}")


def _is_conformance_fix(commit: dict[str, object]) -> bool:
    """A semantic change admitted because it aligns the semantics with the EVM
    or Yul specification: category `semantic-change`, the EIP or allowlisted
    spec it follows, and at least one test."""
    fix = commit.get("conformance_fix")
    if commit.get("category") != "semantic-change" or not isinstance(fix, dict):
        return False
    eip, spec, tests = fix.get("eip"), fix.get("spec"), fix.get("tests")
    has_eip = isinstance(eip, str) and re.fullmatch(r"EIP-\d+", eip) is not None
    has_spec = isinstance(spec, str) and spec in ALLOWED_CONFORMANCE_SPECS
    return (has_eip or has_spec) and isinstance(tests, list) and len(tests) > 0


def _validate_audit() -> None:
    """Validate internal invariants of the audit record."""
    if FORK_AUDIT["fork_ahead_by"] != len(FORK_AUDIT["commits"]):
        raise RuntimeError(
            f"fork_ahead_by ({FORK_AUDIT['fork_ahead_by']}) does not match "
            f"number of enumerated commits ({len(FORK_AUDIT['commits'])})"
        )
    if FORK_AUDIT["fork_behind_by"] != 0:
        raise RuntimeError(
            "fork_behind_by must be 0 to guarantee upstream conformance "
            "coverage applies transitively"
        )
    bridge = FORK_AUDIT["solidcore"]
    if bridge["branch_point"] not in {c["sha"] for c in FORK_AUDIT["commits"]}:
        raise RuntimeError("SolidCore must branch from an audited fork commit")
    if not bridge["commits"] or bridge["commits"][-1]["sha"] != bridge["pinned_commit"]:
        raise RuntimeError("SolidCore pin must match its audited tip")
    if bridge["manifest"] != SOLIDCORE_MANIFEST.relative_to(ROOT).as_posix():
        raise RuntimeError("SolidCore fork scope must match its exact package manifest")
    for commit in FORK_AUDIT["commits"] + bridge["commits"]:
        if commit.get("category") not in ALLOWED_CATEGORIES:
            raise RuntimeError(
                f"commit {commit['sha'][:10]} has unsupported category "
                f"{commit.get('category')!r}"
            )
        if commit.get("semantic_change") is not False and not _is_conformance_fix(commit):
            raise RuntimeError(
                f"commit {commit['sha'][:10]} must be non-semantic; "
                f"semantic changes require Issue #1722 scope expansion, unless "
                f"they are EVM-conformance fixes with an EIP and tests (conformance_fix)"
            )
        if not re.match(r"^[0-9a-f]{40}$", commit["sha"]):
            raise RuntimeError(
                f"invalid SHA format: {commit['sha']}"
            )
    pinned = FORK_AUDIT["pinned_commit"]
    expected_tip = (
        FORK_AUDIT["commits"][-1]["sha"]
        if FORK_AUDIT["commits"]
        else FORK_AUDIT["upstream_base"]
    )
    if pinned != expected_tip:
        raise RuntimeError(
            f"pinned_commit {pinned} must match the audited fork tip "
            f"{expected_tip}"
        )


def _cross_check_manifest_pin() -> None:
    """Verify every tracked Lake manifest pins the audited fork commit."""
    expected_url = FORK_AUDIT["fork_url"] + ".git"
    for manifest_path in [*LAKE_MANIFESTS, SOLIDCORE_MANIFEST]:
        expected = (FORK_AUDIT["solidcore"] if manifest_path == SOLIDCORE_MANIFEST
                    else FORK_AUDIT)["pinned_commit"]
        pkg = _read_evmyul_package(manifest_path)
        pinned = pkg.get("rev", "")
        input_rev = pkg.get("inputRev", "")
        label = str(manifest_path.relative_to(ROOT)) if manifest_path.is_relative_to(ROOT) else str(manifest_path)
        if pinned != expected:
            raise RuntimeError(
                f"{label} pins evmyul at {pinned} but the fork "
                f"audit records pinned_commit={expected}. "
                f"The audit must be regenerated whenever the pin moves."
            )
        if input_rev != expected:
            raise RuntimeError(
                f"{label} records evmyul inputRev={input_rev} but the fork "
                f"audit records pinned_commit={expected}."
            )
        if pkg.get("url") != expected_url:
            raise RuntimeError(
                f"{label} points evmyul at {pkg.get('url')} "
                f"but audit records fork_url={expected_url}"
            )
    for manifest_path in EVMYUL_FREE_MANIFESTS:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        pkgs = [
            p.get("name", "")
            for p in manifest.get("packages", [])
            if isinstance(p, dict)
        ]
        if "evmyul" in pkgs or "mathlib" in pkgs:
            label = str(manifest_path.relative_to(ROOT)) if manifest_path.is_relative_to(ROOT) else str(manifest_path)
            raise RuntimeError(
                f"{label} is an evmyul/mathlib-free package but lists {pkgs}"
            )


def _serialize() -> str:
    """Render the audit as stable, sorted JSON."""
    return json.dumps(FORK_AUDIT, indent=2, sort_keys=True) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify the on-disk artifact matches what would be generated.",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help="Output path for the artifact.",
    )
    args = parser.parse_args()

    _validate_audit()
    _cross_check_manifest_pin()
    payload = _serialize()

    if args.check:
        if not args.output.exists():
            print(
                f"fork audit artifact missing: {args.output}",
                file=sys.stderr,
            )
            return 1
        on_disk = args.output.read_text(encoding="utf-8")
        if on_disk != payload:
            print(
                f"fork audit artifact drift: regenerate with\n"
                f"  python3 {Path(__file__).relative_to(ROOT)}",
                file=sys.stderr,
            )
            return 1
        return 0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(payload, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
