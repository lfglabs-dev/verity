"""Protocol, determinism and failure classification tests (stdlib only)."""
import importlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from types import ModuleType, SimpleNamespace
from unittest.mock import patch

from solidity_differential import denote
from solidity_differential.cases import generate, canonical
from solidity_differential.engine import (
    HarnessError,
    _direct_lean_invocation,
    parse_evm,
    execute,
    command,
    run_bounded,
    source_compiler,
)
from solidity_differential.programs import generated_campaign, source, smaller_expressions
from solidity_differential.reduce import reduce_failure, signature
from solidity_differential.mutations import mutation_campaign, snapshot, release
from solidity_differential.suite import (
    STORAGE_FIXTURES, pipeline_checks, run_checks, stateful_campaign)


# Every check `stateful_campaign` schedules. One name per line (kept sorted,
# but order is not checked, so union-merged rebases stay valid).
EXPECTED_CAMPAIGN_CHECKS = (
    "abi",
    "abi-decode-enum-struct",
    "abi-encode-stateful",
    "abi-encode-string-helper",
    "abi-encode-udvt",
    "abi-event-composition",
    "abi-rejections",
    "anvil",
    "assert-statement",
    "assignment-arguments",
    "assignment-siblings",
    "assignment-siblings-legacy",
    "baseline",
    "block-rejections",
    "bytes-member-struct",
    "call-result-assignment-0.8.24-legacy",
    "call-result-assignment-0.8.24-via-ir",
    "call-result-assignment-0.8.28-legacy",
    "call-result-assignment-0.8.28-via-ir",
    "call-result-assignment-0.8.34-legacy",
    "call-result-assignment-0.8.34-via-ir",
    "call-result-assignment-rejections",
    "calldata-narrow-array-copy",
    "calldata-narrow-array-copy-solc0810",
    "calldata-slice-selector-arg",
    "calldata-slice-selector-arg-legacy",
    "calldata-slice-selector-arg-legacy-solc0834",
    "calldata-slice-selector-arg-negative",
    "calldata-slice-selector-arg-solc0834",
    "checked-arguments",
    "checked-oracle-mock",
    "contract-constant",
    "contract-constant-legacy",
    "create2-parent-opcode",
    "create2-struct-emit",
    "create2-struct-emit-rejections",
    "custom-error-dynamic",
    "custom-error-dynamic-legacy",
    "custom-error-dynamic-legacy-solc0828",
    "custom-error-dynamic-solc0827",
    "custom-error-dynamic-legacy-solc0827",
    "custom-error-dynamic-legacy-solc0838",
    "custom-error-dynamic-negative",
    "custom-error-dynamic-solc0838",
    "conditional-bytes-tuple-return",
    "conditional-bytes-tuple-return-legacy",
    "conditional-bytes-tuple-return-rejections",
    "discarded-bytes-call",
    "discarded-bytes-call-legacy",
    "discarded-bytes-call-rejections",
    "dispatched-spill",
    "early-return",
    "ecrecover",
    "ecrecover-rejections",
    "emit-rejections",
    "encoded-call-argument-0.8.24-legacy",
    "encoded-call-argument-0.8.24-via-ir",
    "encoded-call-argument-0.8.28-legacy",
    "encoded-call-argument-0.8.28-via-ir",
    "encoded-call-argument-0.8.34-legacy",
    "encoded-call-argument-0.8.34-via-ir",
    "encoded-call-argument-rejections",
    "encoding-arg-super-override",
    "encoding-argument-order",
    "encoding-scalar-unordered",
    "encoding-scalar-unordered-legacy",
    "enum-flat-struct",
    "environment",
    "errors",
    "eval-order-typed-call-0.8.24-legacy",
    "eval-order-typed-call-0.8.24-via-ir",
    "eval-order-typed-call-0.8.28-legacy",
    "eval-order-typed-call-0.8.28-via-ir",
    "eval-order-typed-call-0.8.34-legacy",
    "eval-order-typed-call-0.8.34-via-ir",
    "eval-order-typed-call-0.8.38-legacy",
    "eval-order-typed-call-0.8.38-via-ir",
    "eval-order-typed-call-rejections",
    "event-mutations",
    "events-baseline",
    "events-early-return",
    "events-scoped",
    "extcodecopy-struct-decode",
    "extcodecopy-struct-decode-rejections",
    "extcodehash",
    "extcodehash-rejections",
    "external-code-low-level-call",
    "external-code-low-level-call-rejections",
    "forwarded-bytes-tuple-call",
    "forwarded-bytes-tuple-call-legacy",
    "forwarded-bytes-tuple-call-negative",
    "forwarded-bytes-tuple-call-rejections",
    "forwarded-tuple-modifiers",
    "forwarded-tuple-modifiers-legacy",
    "general-while-helper-continue",
    "general-while-helper-continue-legacy",
    "general-while-helper-continue-legacy-solc0838",
    "general-while-helper-continue-negative",
    "general-while-helper-continue-solc0838",
    "interface-string-return",
    "interface-string-return-legacy",
    "interface-string-return-legacy-solc0834",
    "interface-string-return-negative",
    "interface-string-return-solc0834",
    "value-call-options",
    "value-call-options-legacy",
    "value-call-options-legacy-solc0834",
    "value-call-options-negative",
    "value-call-options-solc0834",
    "bool-bytes-call",
    "bool-bytes-call-legacy",
    "bool-bytes-call-legacy-solc0834",
    "bool-bytes-call-negative",
    "bool-bytes-call-solc0834",
    "batch-calldata-array",
    "batch-calldata-array-legacy",
    "batch-calldata-array-legacy-solc0834",
    "batch-calldata-array-negative",
    "batch-calldata-array-solc0834",
    "struct-array-bytes-arg",
    "struct-array-bytes-arg-legacy",
    "struct-array-bytes-arg-legacy-solc0834",
    "struct-array-bytes-arg-negative",
    "struct-array-bytes-arg-solc0834",
    "mixed-struct-params",
    "mixed-struct-params-legacy",
    "mixed-struct-params-legacy-solc0834",
    "mixed-struct-params-negative",
    "mixed-struct-params-solc0834",
    "calldata-slice-concat",
    "calldata-slice-concat-legacy",
    "calldata-slice-concat-legacy-solc0834",
    "calldata-slice-concat-negative",
    "calldata-slice-concat-solc0834",
    "yul-header-word-load",
    "yul-header-word-load-legacy",
    "yul-header-word-load-legacy-solc0834",
    "yul-header-word-load-negative",
    "yul-header-word-load-solc0834",
    "static-struct-tuple-return",
    "static-struct-tuple-return-legacy",
    "static-struct-tuple-return-legacy-solc0834",
    "static-struct-tuple-return-negative",
    "static-struct-tuple-return-solc0834",
    "struct-array-memory-assign",
    "struct-array-memory-assign-legacy",
    "struct-array-memory-assign-legacy-solc0834",
    "struct-array-memory-assign-negative",
    "struct-array-memory-assign-solc0834",
    "struct-array-memory-copy",
    "struct-array-memory-copy-legacy",
    "struct-array-memory-copy-legacy-solc0834",
    "struct-array-memory-copy-negative",
    "struct-array-memory-copy-rejections",
    "struct-array-memory-copy-solc0834",
    "payable-dispatch",
    "payable-dispatch-legacy",
    "payable-dispatch-legacy-solc0834",
    "payable-dispatch-negative",
    "payable-dispatch-solc0834",
    "payable-root",
    "payable-root-legacy",
    "payable-root-legacy-solc0834",
    "payable-root-negative",
    "payable-root-solc0834",
    "root-loop-jump",
    "root-loop-jump-legacy",
    "root-loop-jump-legacy-solc0834",
    "root-loop-jump-negative",
    "root-loop-jump-solc0834",
    "interval-search", "interval-search-legacy", "interval-search-legacy-solc0834",
    "interval-search-negative", "interval-search-solc0834",
    "struct-string-copy-delete",
    "struct-string-copy-delete-legacy",
    "struct-string-copy-delete-legacy-solc0828",
    "struct-string-copy-delete-solc0827",
    "struct-string-copy-delete-legacy-solc0827",
    "struct-string-copy-delete-negative",
    "struct-string-copy-delete-solc0828",
    "struct-string-member-write",
    "struct-string-member-write-legacy",
    "struct-string-member-write-legacy-solc0828",
    "struct-string-member-write-negative",
    "struct-string-member-write-solc0828",
    "struct-bytesn-member",
    "struct-bytesn-member-legacy",
    "struct-bytesn-member-legacy-solc0828",
    "struct-bytesn-member-negative",
    "struct-bytesn-member-solc0828",
    "computed-key-member-write",
    "computed-key-member-write-legacy",
    "computed-key-member-write-legacy-solc0828",
    "computed-key-member-write-solc0827",
    "computed-key-member-write-legacy-solc0827",
    "computed-key-member-write-negative",
    "computed-key-member-write-solc0828",
    "struct-array-return",
    "struct-array-return-legacy",
    "struct-array-return-legacy-solc0828-noopt",
    "struct-array-return-solc0827",
    "struct-array-return-legacy-solc0827",
    "struct-array-return-negative",
    "struct-array-return-solc0828",
    "nested-memory-arrays",
    "nested-memory-arrays-legacy",
    "nested-memory-arrays-legacy-solc0828",
    "nested-memory-arrays-negative",
    "nested-memory-arrays-solc0828",
    "hashing-programs",
    "hashing-rejections",
    "immutable-lowering",
    "immutable-self-address-proxy",
    "immutable-self-address-proxy-legacy",
    "interface-multi-return-and-receiver",
    "interface-multi-return-and-receiver-legacy",
    "interface-static-call",
    "interface-static-call-rejections",
    "interface-void-call",
    "interface-void-call-flag",
    "interface-word-static-call",
    "interface-word-static-call-rejections",
    "linked-library-call",
    "linked-library-call-negative",
    "loops-storage-guards-enum-decode",
    "low-level-delegatecall",
    "low-level-delegatecall-legacy",
    "low-level-delegatecall-legacy-solc0828",
    "low-level-delegatecall-negative",
    "low-level-delegatecall-solc0828",
    "low-level-staticcall",
    "low-level-staticcall-rejections",
    "mapping-dirty",
    "mapping-write-order",
    "mocks",
    "modifier-placeholder",
    "modifier-placeholder-legacy",
    "msg-data-return",
    "msg-data-return-legacy",
    "msg-data-return-legacy-solc0838",
    "msg-data-return-negative",
    "msg-data-return-rejections",
    "msg-data-return-solc0838",
    "multi-return-buffers",
    "multiple-dynamic-abi",
    "mutable-nested-memory-structs",
    "mutable-nested-memory-structs-legacy",
    "mutable-nested-memory-structs-legacy-solc0838",
    "mutable-nested-memory-structs-negative",
    "mutable-nested-memory-structs-rejections",
    "mutable-nested-memory-structs-solc0838",
    "mutations",
    "named-arguments",
    "namespaced-mapping-array",
    "namespaced-mapping-array-legacy",
    "namespaced-mapping-bytes",
    "namespaced-mapping-bytes-legacy",
    "namespaced-mapping-keys",
    "namespaced-mapping-keys-legacy",
    "namespaced-struct-array-member",
    "namespaced-struct-array-member-legacy",
    "narrow-event-16",
    "narrow-event-248",
    "narrow-event-8",
    "nested-dynamic-struct-abi",
    "nested-dynamic-struct-abi-rejections",
    "nested-storage-struct",
    "nonview-typed-call-narrow",
    "nonview-typed-call-rejections",
    "nonview-typed-call-stateless",
    "nonview-typed-call-word",
    "overloaded-roots",
    "overloaded-roots-legacy",
    "overloaded-roots-legacy-solc0838",
    "overloaded-roots-negative",
    "overloaded-roots-solc0838",
    "pinned-sequence",
    "pinned-sequence-corpus",
    "post-call-state-access",
    "post-delegatecall-events",
    "post-delegatecall-events-legacy",
    "post-delegatecall-events-legacy-solc0828",
    "post-delegatecall-events-negative",
    "post-delegatecall-events-solc0828",
    "protocol",
    "proxy-factory",
    "proxy-factory-legacy",
    "proxy-factory-legacy-solc0838",
    "proxy-factory-negative",
    "proxy-factory-rejections",
    "proxy-factory-solc0838",
    "raw-slot-2d-struct-mapping",
    "reassigned-storage-ptr",
    "reentrant-callback",
    "reentrant-callback-rejections",
    "reference-arguments",
    "reference-rejections",
    "rejections",
    "scalar-array-abi",
    "scalar-array-abi-rejections",
    "scalar-mapping-helper",
    "scalar-mapping-helper-legacy",
    "scoped",
    "scratch-output-batch",
    "scratch-output-batch-legacy",
    "scratch-output-call",
    "scratch-output-call-legacy",
    "selector-responder",
    "self-balance-order-0.8.34-legacy",
    "self-balance-order-0.8.34-via-ir",
    "self-balance-order-0.8.38-legacy",
    "self-balance-order-0.8.38-via-ir",
    "self-code-length",
    "self-code-length-rejections",
    "yul-extcodecopy",
    "yul-extcodecopy-legacy",
    "self-code-7702",
    "self-code-7702-legacy",
    "self-code-7702-legacy-solc0828",
    "self-code-7702-solc0827",
    "self-code-7702-legacy-solc0827",
    "self-code-7702-negative",
    "self-code-7702-solc0828",
    "governor-votes-helper-receiver",
    "governor-votes-helper-receiver-legacy",
    "governor-votes-helper-receiver-legacy-solc0828",
    "governor-votes-helper-receiver-negative",
    "governor-votes-helper-receiver-solc0828",
    "self-delegate-batch",
    "self-delegate-batch-legacy",
    "self-delegate-batch-legacy-solc0838",
    "self-delegate-batch-negative",
    "self-delegate-batch-solc0838",
    "self-delegate-call",
    "signature-calldata",
    "signature-calldata-rejections",
    "blockhash-0.8.24-legacy",
    "blockhash-0.8.24-via-ir",
    "blockhash-0.8.28-legacy",
    "blockhash-0.8.28-via-ir",
    "blockhash-0.8.34-legacy",
    "blockhash-0.8.34-via-ir",
    "blockhash-rejections",
    "calldata-element-call-argument-0.8.24-legacy",
    "calldata-element-call-argument-0.8.24-via-ir",
    "calldata-element-call-argument-0.8.28-legacy",
    "calldata-element-call-argument-0.8.28-via-ir",
    "calldata-element-call-argument-0.8.34-legacy",
    "calldata-element-call-argument-0.8.34-via-ir",
    "calldata-element-call-argument-rejections",
    "calldata-view-helper-results",
    "calldata-view-helper-results-via-ir-solc0834",
    "calldata-view-helper-results-via-ir",
    "calldata-view-helper-results-legacy-solc0834",
    "calldata-view-helper-results-negative",
    "calldata-view-helper-results-rejections",
    "slice-two-calldata-views",
    "slice-two-calldata-views-via-ir-solc0834",
    "slice-two-calldata-views-via-ir",
    "slice-two-calldata-views-legacy-solc0834",
    "slice-two-calldata-views-negative",
    "signature-checker-calldata",
    "signature-checker-calldata-rejections",
    "state-count-invariance",
    "stateful-binary-call-args",
    "stateful-binary-call-args-legacy",
    "stateful-binary-call-args-legacy-solc0838",
    "stateful-binary-call-args-negative",
    "stateful-binary-call-args-rejections",
    "stateful-binary-call-args-solc0838",
    "stateful-call-constant-operand",
    "stateful-call-constant-operand-solc0810",
    "stateful-call-operand",
    "stateful-call-operand-solc0810",
    "stateful-comparison-struct-map-rhs",
    "stateful-comparison-struct-map-rhs-rejections",
    "storage-text-struct-local",
    "storage-text-struct-local-legacy",
    "storage-text-struct-local-legacy-solc0834",
    "storage-text-struct-local-negative",
    "storage-text-struct-local-solc0834",
    "storage-text-struct-return",
    "storage-text-struct-return-legacy",
    "storage-text-struct-return-legacy-solc0834",
    "storage-text-struct-return-negative",
    "storage-text-struct-return-solc0834",
    "storage-pointer-mapping-helper",
    "storage",
    "storage-byte-constant-conversions",
    "storage-bytes",
    "storage-bytes-array-param",
    "storage-bytes-concat-rebind-encode-call",
    "storage-bytes-conversion-order",
    "storage-bytes-conversion-order-legacy",
    "storage-calldata-bytes-wrapped-offset",
    "storage-memory-struct-array-signed",
    "storage-bytes-named-return-slice-struct",
    "storage-bytes-named-return-stateless",
    "storage-constant-arrays",
    "storage-dynamic-array-root-returns",
    "storage-dynamic-array-root-returns-stateless",
    "storage-dynamic-memory-arrays",
    "storage-event-nested-mapping-read",
    "storage-fixed-bytes-conversions",
    "storage-fixed-bytes-widths",
    "storage-fixed-memory-arrays",
    "storage-helper-loop-break",
    "storage-helper-loop-return",
    "storage-for-loop-stride",
    "storage-helper-name-independence",
    "storage-call-arg-side-effects",
    "storage-struct-param-slot",
    "storage-if-else",
    "storage-imported-event",
    "storage-inline-array-literals",
    "storage-mapping",
    "storage-modulo",
    "storage-msg-sig",
    "storage-named-string-return",
    "storage-narrow-event",
    "storage-narrow-for-counters",
    "storage-nested-memory-struct-return",
    "storage-numeric-literals",
    "storage-packed-signed-int",
    "storage-predeclared-for-counters",
    "storage-short-circuit",
    "storage-signed-compound-assignment",
    "storage-signed-custom-errors",
    "storage-signed-modulo",
    "storage-signed-narrow-values",
    "storage-yul-narrow-bool-address",
    "storage-struct-static-array-gaps",
    "storage-struct-nested-mappings",
    "storage-signed-struct-compound",
    "storage-storage-array-length-bound",
    "storage-struct-array-param",
    "storage-struct-bytes-array-param",
    "storage-struct-param-fields",
    "storage-struct-memory-array-helpers",
    "struct-mapping-memory-key",
    "struct-mapping-memory-key-legacy",
    "storage-struct-string-member-param",
    "storage-signed-struct-member-read",
    "storage-signed-mapping-values",
    "storage-storage-string-members",
    "storage-tuple-destructuring",
    "storage-unchecked-blocks",
    "storage-void",
    "storage-yul-empty-revert",
    "storage-yul-mcopy",
    "storage-yul-buffer-mcopy",
    "storage-yul-revert-memory",
    "storage-yul-numeric",
    "storage-yul-switch",
    "storage-yul-for-loop",
    "storage-yul-continue",
    "storage-yul-leave",
    "struct-abi",
    "struct-abi-rejections",
    "struct-copy-write-order",
    "struct-fixed-storage-array",
    "struct-fixed-storage-array-legacy",
    "transient-structured-assembly",
    "try-catch-clauses",
    "try-catch-clauses-legacy",
    "try-catch-clauses-legacy-solc0838",
    "try-catch-clauses-negative",
    "try-catch-clauses-solc0838",
    "try-in-helper-0.8.24-legacy",
    "try-in-helper-0.8.24-via-ir",
    "try-in-helper-0.8.27-legacy",
    "try-in-helper-0.8.27-via-ir",
    "try-in-helper-0.8.28-legacy",
    "try-in-helper-0.8.28-via-ir",
    "try-in-helper-0.8.34-legacy",
    "try-in-helper-0.8.34-via-ir",
    "try-in-helper-rejections",
    "try-named-args",
    "try-named-args-legacy",
    "try-named-args-legacy-solc0838",
    "try-named-args-negative",
    "try-named-args-solc0838",
    "value-call-post-state-call-value-then-foreach-storage-read",
    "value-call-post-state-call-value-then-foreach-storage-read-observed",
    "value-call-post-state-call-value-then-value-loop",
    "value-call-post-state-call-value-then-write",
    "value-call-post-state-second-call-value",
    "value-call-post-state-typed-value-call-then-state",
    "value-call-post-state-value-call-before-struct-mapping-write",
    "value-call-post-state-value-call-then-write",
    "value-free-low-level-call",
    "low-level-call-assignment",
    "root-mutable-slice",
    "early-return-helper",
    "early-return-helper-rejections",
    "terminal-forward",
    "terminal-forward-rejections",
    "terminal-input-window-rejections",
    "byte-exact-return",
    "byte-exact-return-rejections",
    "yul-byte-buffer-load",
    "yul-byte-store",
    "cross-base-overload",
    "overload-dispatch",
    "yul-constant-binding",
    "yul-buffer-cursor-sum",
    "yul-byte-pointer-reassign",
    "yul-bytes-cursor-load-keccak",
    "fallback-root-rejections",
    "fallback-root",
    "nonpayable-fallback",
    "import-check-cli",
    "yul-array-length-shrink",
    "yul-array-length-shrink-negative",
    "yul-array-length-shrink-rejections",
    "batch-permit-approval",
    "batch-permit-approval-negative",
    "batch-permit-approval-rejections",
    "yul-memory-call",
    "yul-memory-call-rejections",
    "yul-memory-arena",
    "yul-memory-arena-legacy",
    "yul-memory-arena-legacy-solc0838",
    "yul-memory-arena-negative",
    "yul-memory-arena-solc0838",
    "yul-memory-value-call",
    "yul-narrow-result",
    "yul-returndata-copy",
    "yul-returndata-copy-legacy",
    "yul-scratch-call-input",
    "yul-scratch-call-input-legacy",
    "yul-scratch-call-input-rejections",
    "yul-scratch-calldatacopy",
    "yul-scratch-calldatacopy-legacy",
    "yul-scratch-calldatacopy-legacy-solc0834",
    "yul-scratch-calldatacopy-negative",
    "yul-scratch-calldatacopy-rejections",
    "yul-scratch-calldatacopy-solc0834",
    "yul-guarded-staticcall-scratch",
    "yul-guarded-staticcall-scratch-legacy",
    "yul-scratch-keccak",
    "yul-scratch-keccak-legacy",
    "yul-scratch-position-key",
    "yul-scratch-revert",
    "yul-scratch-revert-legacy",
)


def importable_campaign_modules():
    """Let campaign modules load without the differential virtualenv: stub the third-party
    modules they import at load time, only when absent, for the duration of the context
    (`patch.dict` also drops every module imported inside it)."""
    stubs = {}
    for name in ("eth_abi", "eth_utils", "rlp"):
        try:
            importlib.import_module(name)
        except ImportError:
            stub = ModuleType(name)
            stub.encode = lambda *args, **kwargs: b""
            stub.keccak = lambda *args, **kwargs: bytes(32)
            stubs[name] = stub
    return patch.dict(sys.modules, stubs)


def scheduled_checks(transactions, shard_index=0, shard_count=1):
    """`(name, argv)` of every check `stateful_campaign` schedules for `transactions`."""
    captured = []

    def fake_run_checks(output, checks, transactions, seed, jobs):
        captured.extend(checks)
        return {"checks": [name for name, _ in checks], "divergences": []}

    with tempfile.TemporaryDirectory() as directory, importable_campaign_modules(), \
         patch("solidity_differential.suite.command", lambda argv, **kwargs: ""), \
         patch("solidity_differential.suite.run_checks", fake_run_checks):
        stateful_campaign(Path(directory) / "stateful", transactions, 2449, jobs=6,
                          shard_index=shard_index, shard_count=shard_count)
    return captured


class SolidityDifferentialTests(unittest.TestCase):
    def test_reference_compiler_selection_is_exact(self):
        for unsupported in ("0.7.6", "0.7.6+commit.00000000", "0.8.35+commit.00000000"):
            with self.subTest(unsupported=unsupported), self.assertRaisesRegex(HarnessError, "unpinned"):
                source_compiler({"solc": unsupported})

    def test_missing_reference_compiler_cannot_be_semantic_rejection(self):
        with tempfile.TemporaryDirectory() as directory, \
             patch("solidity_differential.engine.WORKSPACE", Path(directory)):
            with self.assertRaisesRegex(HarnessError, "missing or checksum mismatch"):
                source_compiler({"solc": "0.7.6+commit.7338295f"})

    def test_tampered_reference_compiler_is_not_executed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binary = root / ".lake/solidity-import/solc-0.7.6"
            binary.parent.mkdir(parents=True)
            binary.write_text("not the pinned compiler")
            with patch("solidity_differential.engine.WORKSPACE", root), \
                 patch("solidity_differential.engine.command") as execute_compiler:
                with self.assertRaisesRegex(HarnessError, "checksum mismatch"):
                    source_compiler({"solc": "0.7.6+commit.7338295f"})
                execute_compiler.assert_not_called()

    def test_mutant_build_is_private_with_a_sticky_cache(self):
        for sticky in (False, True):
            with self.subTest(sticky=sticky), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary) / 'workspace'
                lake = root / '.lake'
                (lake / 'packages').mkdir(parents=True)
                (lake / 'solidity-import').mkdir()
                (lake / 'solidity-import/solc-0.8.34').write_text('compiler')
                (root / 'Example.lean').write_text('original')
                build = Path(temporary) / 'persistent-build' if sticky else lake / 'build'
                build.mkdir()
                artifact = build / 'Example.olean'
                artifact.write_text('pristine')
                if sticky:
                    (lake / 'build').symlink_to(build, target_is_directory=True)

                def snapshot_command(argv, **kwargs):
                    if argv[0] == 'git':
                        return 'Example.lean\0'
                    return command(argv, **kwargs)

                with patch('solidity_differential.mutations.ROOT', root), \
                     patch('solidity_differential.mutations.WORKSPACE', root), \
                     patch('solidity_differential.mutations.command', snapshot_command):
                    first = Path(temporary) / 'first'
                    snapshot(first)
                    self.assertFalse((first / '.lake/build').is_symlink())
                    (first / '.lake/build/Example.olean').write_text('mutated')
                    self.assertEqual(artifact.read_text(), 'pristine')
                    (first / 'baseline.log').write_text('baseline evidence')
                    release(first)
                    self.assertFalse((first / '.lake/build').exists())
                    self.assertEqual((first / 'baseline.log').read_text(), 'baseline evidence')
                    self.assertEqual((first / 'Example.lean').read_text(), 'original')
                    second = Path(temporary) / 'second'
                    snapshot(second)
                    self.assertEqual((second / '.lake/build/Example.olean').read_text(), 'pristine')
                    release(second)
                    self.assertEqual(artifact.read_text(), 'pristine')

    def test_existing_divergence_does_not_kill_a_mutant(self):
        def fake_snapshot(directory):
            directory.mkdir(parents=True)
            (directory / "Example.lean").write_text("original")
            (directory / ".lake/build").mkdir(parents=True)

        def failing_baseline(argv, **kwargs):
            directory = Path(argv[argv.index("--output") + 1])
            directory.mkdir(parents=True)
            (directory / "results.json").write_text(json.dumps({
                "cases": 1, "divergences": [{"preexisting": True}]}))
            return SimpleNamespace(returncode=1, stdout="baseline diverged", stderr="")

        with tempfile.TemporaryDirectory() as output:
            with patch("solidity_differential.mutations.MUTANTS", {
                    "probe": ("Example.lean", "original", "mutated")}), \
                 patch("solidity_differential.mutations.snapshot", fake_snapshot), \
                 patch("solidity_differential.mutations.subprocess.run", failing_baseline):
                with self.assertRaisesRegex(HarnessError, "positive control failed") as failure:
                    mutation_campaign(output)
                self.assertIn("exit 1", str(failure.exception))
                self.assertIn("baseline.log", str(failure.exception))
                self.assertIn("baseline diverged", str(failure.exception))
            self.assertEqual((Path(output) / "probe/Example.lean").read_text(), "original")
            self.assertFalse((Path(output) / "mutation-results.json").exists())
            # The private build copy is released even when the campaign aborts.
            self.assertFalse((Path(output) / "probe/.lake/build").exists())

    def test_seed_reproduces_every_input(self):
        config = {"variables": {"a": 8, "b": 16}, "ordered_pairs": []}
        first = generate(config, 100, 17, [])
        self.assertEqual(first, generate(config, 100, 17, []))
        self.assertNotEqual(first, generate(config, 100, 18, []))
        self.assertTrue(all(0 <= v["a"] < 256 and 0 <= v["b"] < 65536 for _, v in first))
        self.assertEqual(len({name for name, _ in first}), 100)

    def test_corpus_and_defaults_are_preserved(self):
        result = generate({"variables": {"id": 256, "x": 8}, "defaults": {"id": 7}}, 0, 0, [{"name": "A", "x": "3"}])
        self.assertEqual(result, [("A", {"id": 7, "x": 3})])

    def test_nested_abi_signature(self):
        self.assertEqual(canonical({"type": "tuple[]", "components": [{"type": "uint256"}, {"type": "address"}]}), "(uint256,address)[]")

    def test_missing_bad_or_truncated_results_are_errors(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "results"
            for text in ("", "0 timeout 0x\n", "1 revert 0x\n", "0 ok 0x01\n", "0 revert 0x 1\n"):
                path.write_text(text)
                with self.assertRaises(HarnessError):
                    parse_evm(path, [{"id": "A", "observe": []}])
            path.write_text("0 revert 0x\n")
            self.assertEqual(parse_evm(path, [{"id": "A", "observe": []}])[0]["status"], "revert")

    def test_empty_or_stale_campaign_cannot_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / "manifest.json").write_text(json.dumps({"implementationHashes": {}}))
            with patch("solidity_differential.engine.implementation_hashes", return_value={"changed": "x"}):
                with self.assertRaisesRegex(HarnessError, "implementation changed"):
                    execute(path, [])
            with patch("solidity_differential.engine.implementation_hashes", return_value={}):
                with self.assertRaisesRegex(HarnessError, "empty campaign"):
                    execute(path, [])

    def test_modified_bytecode_is_rejected_before_execution(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / "source.bin").write_bytes(b"changed")
            (path / "manifest.json").write_text(json.dumps({
                "implementationHashes": {}, "artifactHashes": {"source.bin": "original"}}))
            with patch("solidity_differential.engine.implementation_hashes", return_value={}):
                with self.assertRaisesRegex(HarnessError, "campaign artifact changed"):
                    execute(path, [{"id": "A"}])

    def test_program_reduction_preserves_typed_tree(self):
        tree = {"kind": "binary", "op": "*", "left": {"kind": "x"}, "right": {"kind": "y"}}
        self.assertIn({"kind": "x"}, list(smaller_expressions(tree)))
        rendered = source({"bits": 248, "expression": tree, "helper": True, "renamed": False, "projection_collision": True})
        self.assertIn("uint248(x)", rendered)
        self.assertIn("_verity_slice.tmp_0", rendered)
        self.assertIn("L.work", rendered)

    def test_reducer_distinguishes_status_and_return_mismatches(self):
        a = {"status": "ok", "words": ["1"], "storage": [], "data": "0x01"}
        wrong_return = {**a, "words": ["2"]}
        reverted = {**a, "status": "revert", "words": []}
        self.assertNotEqual(signature({"source": a, "model": wrong_return, "compiled": a}),
                            signature({"source": a, "model": reverted, "compiled": a}))

    def test_metamorphic_divergence_is_recorded_and_not_reduced(self):
        def fake_campaign(fixture, run, cases, seed):
            out = Path(run) / "out"
            out.mkdir(parents=True, exist_ok=True)
            rows = "0 ok 0x01\n" if "program-0-0" in str(run) else "0 revert 0x\n"
            (out / "source.txt").write_text(rows)
            return {"cases": 1, "divergences": []}

        with tempfile.TemporaryDirectory() as directory:
            with patch("solidity_differential.programs.campaign", fake_campaign):
                report = generated_campaign(directory, 1, 0, 0)
            evidence = json.loads((Path(directory) / "metamorphic-divergence.json").read_text())
            self.assertEqual(report["divergences"], [evidence])
            self.assertEqual(evidence["rows"], [{"line": 0, "reference": "0 ok 0x01", "variant": "0 revert 0x"}])
            (Path(directory) / "results.json").write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "metamorphic"):
                reduce_failure(directory)

    def test_stateful_checks_print_progress_before_each_command(self):
        seen = []

        def fake_command(argv, **kwargs):
            seen.append(argv)
            return ""

        checks = [("protocol", ["-m", "unittest"]), ("errors", ["-m", "check_stateful"])]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            with patch("solidity_differential.suite.command", fake_command), \
                 patch("builtins.print") as printed:
                report = run_checks(output, checks, 64, 2449)
            self.assertEqual(report["checks"], ["protocol", "errors"])
            self.assertEqual(json.loads((output / "completed.json").read_text()), ["protocol", "errors"])
            messages = [call.args[0] for call in printed.call_args_list]
            protocol_at = messages.index("stateful check 1/2: protocol")
            errors_at = messages.index("stateful check 2/2: errors")
            self.assertLess(protocol_at, errors_at)
            self.assertTrue(all(call.kwargs.get("flush") for call in printed.call_args_list))
            self.assertEqual(len(seen), 2)
            self.assertIn("unittest", seen[0])
            self.assertIn("check_stateful", seen[1])


    def test_stateful_checks_report_every_failure(self):
        seen = []

        def fake_command(argv, **kwargs):
            seen.append(argv[3])
            if argv[3] in ("bad-a", "bad-b"):
                raise RuntimeError(f"{argv[3]} broke")
            return ""

        checks = [(name, ["-m", name]) for name in ("bad-a", "good", "bad-b")]
        with tempfile.TemporaryDirectory() as directory:
            with patch("solidity_differential.suite.command", fake_command), \
                 patch("builtins.print") as printed:
                with self.assertRaisesRegex(Exception, "2 stateful checks failed") as raised:
                    run_checks(Path(directory), checks, 64, 2449, jobs=1)
            messages = [call.args[0] for call in printed.call_args_list]
            self.assertIn("stateful check 1/3: bad-a FAILED", messages)
            self.assertIn("stateful check 3/3: bad-b FAILED", messages)
            self.assertIn("bad-a broke", str(raised.exception))
            self.assertIn("bad-b broke", str(raised.exception))
            self.assertEqual(sorted(seen), ["bad-a", "bad-b", "good"])
            self.assertEqual(json.loads((Path(directory) / "completed.json").read_text()), ["good"])

    def test_run_bounded_kills_grandchild_processes_on_timeout(self):
        import os
        import subprocess
        import sys
        import time

        with tempfile.TemporaryDirectory() as directory:
            pid_file = Path(directory) / "grandchild.pid"
            code = (
                "import pathlib, subprocess, sys, time; "
                "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)']); "
                f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid)); "
                "time.sleep(60)"
            )
            with self.assertRaises(subprocess.TimeoutExpired):
                run_bounded([sys.executable, "-c", code], timeout=0.4)
            grandchild_pid = int(pid_file.read_text().strip())
            deadline = time.monotonic() + 2.0
            alive = True
            while time.monotonic() < deadline:
                try:
                    os.kill(grandchild_pid, 0)
                    time.sleep(0.05)
                except ProcessLookupError:
                    alive = False
                    break
            self.assertFalse(alive, f"grandchild {grandchild_pid} leaked after timeout")

    def test_stateful_campaign_schedules_heaviest_checks_first(self):
        captured = []

        def fake_command(argv, **kwargs):
            return ""

        def fake_run_checks(output, checks, transactions, seed, jobs):
            captured.extend(name for name, _ in checks)
            return {"checks": captured, "transactionsPerVariant": transactions, "seed": seed, "divergences": []}

        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "stateful"
            with importable_campaign_modules(), \
                 patch("solidity_differential.suite.command", fake_command), \
                 patch("solidity_differential.suite.run_checks", fake_run_checks):
                stateful_campaign(out, 64, 2449, jobs=6)
        self.assertEqual(
            captured[:6],
            [
                "extcodecopy-struct-decode",
                "create2-struct-emit",
                "hashing-programs",
                "nested-dynamic-struct-abi",
                "multiple-dynamic-abi",
                "scalar-array-abi",
            ],
        )
        # Exactly the expected checks, each once. EXPECTED_CAMPAIGN_CHECKS is one
        # name per line, so PRs adding different checks do not conflict.
        self.assertEqual(len(captured), len(set(captured)))
        self.assertEqual(sorted(captured), sorted(EXPECTED_CAMPAIGN_CHECKS))
        for fixture in STORAGE_FIXTURES:
            self.assertIn("storage-" + fixture, captured)

    def test_stateful_campaign_shards_partition_every_check(self):
        # CI's 4-way compiler-regressions matrix (verify.yml): stride
        # interleaving must partition the ordered checks so that the union of
        # the shards' scheduled names is disjoint and equals the exact full
        # EXPECTED_CAMPAIGN_CHECKS set, with every shard roughly even.
        scheduled = []
        for shard_index in range(4):
            names = [name for name, _ in scheduled_checks(64, shard_index=shard_index, shard_count=4)]
            self.assertEqual(len(names), len(set(names)), f"shard {shard_index} repeats a check")
            scheduled.append(names)
        union = sorted(name for names in scheduled for name in names)
        self.assertEqual(union, sorted(EXPECTED_CAMPAIGN_CHECKS))
        # Every non-empty shard carries a within-one share of the campaign.
        sizes = [len(names) for names in scheduled]
        self.assertLessEqual(max(sizes) - min(sizes), 1)
        # Stride interleaving spreads the heaviest checks across the shards:
        # no shard owns two of the first four (heavy-first) checks.
        for names in scheduled:
            self.assertLessEqual(
                sum(name in names for name in (
                    "extcodecopy-struct-decode", "create2-struct-emit",
                    "hashing-programs", "nested-dynamic-struct-abi")),
                1,
            )

    def test_stateful_campaign_records_shard_fields_in_report(self):
        for shard_index, shard_count in ((0, 1), (2, 4)):
            with self.subTest(shard_index=shard_index, shard_count=shard_count):
                captured = []

                def fake_run_checks(output, checks, transactions, seed, jobs):
                    captured.extend(name for name, _ in checks)
                    return {"checks": list(captured), "transactionsPerVariant": transactions,
                            "seed": seed, "divergences": []}

                with tempfile.TemporaryDirectory() as directory, importable_campaign_modules(), \
                     patch("solidity_differential.suite.command", lambda argv, **kwargs: ""), \
                     patch("solidity_differential.suite.run_checks", fake_run_checks):
                    report = stateful_campaign(Path(directory) / "stateful", 64, 2449,
                                               shard_index=shard_index, shard_count=shard_count)
                self.assertEqual(report["shard_index"], shard_index)
                self.assertEqual(report["shard_count"], shard_count)

    def test_stateful_campaign_rejects_invalid_shards(self):
        for shard_index, shard_count in ((4, 4), (-1, 4), (0, 0), (3, 1)):
            with self.subTest(shard_index=shard_index, shard_count=shard_count), \
                 self.assertRaisesRegex(HarnessError, "invalid shard"):
                scheduled_checks(64, shard_index=shard_index, shard_count=shard_count)

    def test_cli_rejects_shard_options_outside_stateful(self):
        root = Path(__file__).resolve().parents[1]
        script = root / "scripts" / "solidity_import_differential.py"
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "stateful"
            cases = [
                ["--stateful", "--shard-index", "4", "--shard-count", "4", "--output", str(output)],
                ["--stateful", "--shard-index", "0", "--shard-count", "0", "--output", str(output)],
                ["--config", "x.json", "--output", str(output), "--shard-index", "1", "--shard-count", "4"],
            ]
            for argv in cases:
                with self.subTest(argv=argv):
                    result = subprocess.run(
                        [sys.executable, str(script), *argv],
                        capture_output=True, text=True, cwd=root,
                    )
                    self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                    self.assertIn("shard", result.stderr)

    def test_cli_accepts_valid_stateful_shard_options(self):
        # A valid shard request passes argparse validation (the campaign itself
        # is not executed here: --cases 3 fails the minimum-transactions guard
        # after parsing, proving validation succeeded).
        root = Path(__file__).resolve().parents[1]
        script = root / "scripts" / "solidity_import_differential.py"
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "stateful"
            result = subprocess.run(
                [sys.executable, str(script), "--stateful", "--cases", "1",
                 "--shard-index", "3", "--shard-count", "4", "--output", str(output)],
                capture_output=True, text=True, cwd=root,
            )
            self.assertNotIn("shard", result.stderr)

    def test_registered_transactions_meet_each_campaign_minimum(self):
        # CI runs the stateful suite with `--cases 64` (verify.yml); 3 is the smallest count the
        # suite accepts. A campaign module that declares MINIMUM_TRANSACTIONS must get at least
        # that many, or it fails as a tool error ("at least N transactions ...") on main only.
        declaring = {
            "check_custom_error_dynamic",
            "check_conditional_bytes_tuple_return",
            "check_calldata_view_helper_results",
            "check_slice_two_calldata_views",
            "check_general_while_and_helper_continue",
            "check_struct_string_copy_delete",
            "check_struct_string_member_write",
            "check_struct_bytesn_member",
            "check_computed_key_member_write",
            "check_struct_array_return",
            "check_interface_static_call",
            "check_nonview_typed_call",
            "check_eval_order_typed_call",
            "check_call_result_assignment",
            "check_encoded_call_argument",
            "check_calldata_element_call_argument",
            "check_blockhash",
            "check_discarded_bytes_call",
            "check_try_catch_clauses",
            "check_try_in_helper",
            "check_try_named_args",
            "check_calldata_slice_selector_arg",
            "check_root_loop_jump",
            "check_interval_search",
            "check_interface_string_return",
            "check_value_call_options",
            "check_bool_bytes_call",
            "check_batch_calldata_array",
            "check_struct_array_bytes_arg",
            "check_mixed_struct_params",
            "check_static_struct_tuple_return",
            "check_struct_array_memory_copy",
            "check_struct_array_memory_assign",
            "check_payable_dispatch",
            "check_payable_root",
            "check_self_balance_order",
        }
        for transactions in (64, 3):
            checked = set()
            for name, argv in scheduled_checks(transactions):
                if "--transactions" not in argv or "-m" not in argv:
                    continue
                module = argv[argv.index("-m") + 1].rsplit(".", 1)[-1]
                source = Path(__file__).parent / "solidity_differential" / f"{module}.py"
                if "\nMINIMUM_TRANSACTIONS = " not in source.read_text():
                    continue
                with importable_campaign_modules():
                    minimum = importlib.import_module(
                        f"solidity_differential.{module}").MINIMUM_TRANSACTIONS
                checked.add(module)
                given = int(argv[argv.index("--transactions") + 1])
                with self.subTest(check=name, transactions=transactions):
                    self.assertGreaterEqual(given, minimum)
            self.assertTrue(declaring <= checked, declaring - checked)

    def test_storage_models_match_stateful_selector_order(self):
        # Every extra root function imported by a `check_storage` model driver must appear in
        # `check_stateful.py`'s selector list in the same relative order; otherwise the campaign
        # fails at setup with "Selector count mismatch" without the smoke build or `make check`
        # noticing.
        import ast
        import re
        from solidity_differential import check_stateful, check_storage

        stateful_src = (Path(__file__).parent / "solidity_differential" / "check_stateful.py").read_text()
        tree = ast.parse(stateful_src)
        extras = None
        for node in ast.walk(tree):
            if (isinstance(node, ast.For) and isinstance(node.target, ast.Name)
                    and node.target.id == "extra_name" and isinstance(node.iter, ast.Tuple)):
                resolved = []
                for elt in node.iter.elts:
                    if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                        resolved.append(elt.value)
                    elif isinstance(elt, ast.Name):
                        resolved.append(getattr(check_stateful, elt.id))
                    elif isinstance(elt, ast.Starred) and isinstance(elt.value, ast.Name):
                        resolved.extend(getattr(check_stateful, elt.value.id))
                    else:
                        self.fail(f"Unexpected extra_name element: {ast.dump(elt)}")
                extras = resolved
                break
        self.assertIsNotNone(extras, "extra_name selector tuple not found in check_stateful.py")
        extra_idx = {sig: i for i, sig in enumerate(extras)}
        by_name = {}
        for i, sig in enumerate(extras):
            by_name.setdefault(sig.split("(", 1)[0], []).append((i, sig))

        elementary = re.compile(
            r"^(?:u?int(?:8|16|24|32|40|48|56|64|72|80|88|96|104|112|120|128|136|144|152|160|168|176|184|192|200|208|216|224|232|240|248|256)?|address|bool|bytes(?:[1-9]|[12][0-9]|3[0-2])?|string)(?:\[\d*\])*$"
        )
        root = Path(__file__).resolve().parent.parent
        checked = 0
        for fixture_name, stem in sorted(check_storage.FIXTURE_CONTRACTS.items()):
            model = root / "Contracts" / "SolidityImportSmoke" / f"{stem}Model.lean"
            if not model.exists():
                continue
            fns = re.findall(r"^\s+function\s+([A-Za-z0-9_]+)\(([^)]*)\)", model.read_text(), re.M)
            if not fns:
                continue
            checked += 1
            prev_idx = -1
            for fn_name, raw_params in fns[3:]:
                params = [p for p in re.sub(r"[«»\s]+", "", raw_params).split(",") if p]
                sig = f"{fn_name}({','.join(params)})"
                with self.subTest(fixture=fixture_name, function=sig):
                    if all(elementary.match(p) for p in params):
                        self.assertIn(sig, extra_idx, f"{stem}Model.lean imports {sig} missing from check_stateful.py")
                        idx = extra_idx[sig]
                        self.assertGreater(idx, prev_idx, f"Selector order mismatch for {stem} at {sig}")
                        prev_idx = idx
                    else:
                        matches = [i for i, _ in by_name.get(fn_name, [])]
                        self.assertTrue(matches, f"{stem}Model.lean imports {sig} missing from check_stateful.py")
                        after = [i for i in matches if i > prev_idx]
                        self.assertTrue(after, f"Selector order mismatch for {stem} at {sig}")
                        prev_idx = after[0]
        self.assertGreater(checked, 100)


    def test_flag_plan_is_exact(self):
        # The flag campaign's coverage is stated by construction, not left to the seed: 12
        # successful relays, 20 expected reverts and 8 reads over exactly 40 transactions.
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.check_interface_void_call")
            oracles = ["0x" + "11" * 20, "0x" + "22" * 20, "0x" + "33" * 20]
            sinks = ["0x" + "44" * 20, "0x" + "55" * 20]
            calls, expectations = module.flag_transactions(40, 7, "0x" + "00" * 20, oracles, sinks)
            self.assertEqual(len(calls), 40)
            self.assertEqual(len(expectations), 40)
            kinds = {"success": 0, "revert": 0, "read": 0}
            for call, expect in zip(calls, expectations, strict=True):
                if expect is None:
                    kinds["read"] += 1
                elif expect["kind"] == "flag":
                    kinds["success"] += 1
                else:
                    kinds["revert"] += 1
            self.assertEqual(kinds, {"success": 12, "revert": 20, "read": 8})
            for sink in sinks:
                flags = {e["word"] for c, e in zip(calls, expectations)
                         if e and e.get("kind") == "flag" and e.get("sink") == sink}
                self.assertEqual(flags, {0, 1}, f"{sink} must record both true and false")
            with self.assertRaises(Exception):
                module.flag_transactions(41, 7, "0x" + "00" * 20, oracles, sinks)

    def test_flag_campaign_refuses_an_existing_output_directory(self):
        # A caller-supplied directory is never deleted or reused: the campaign writes fixed
        # subpaths, so a stale tree would be indistinguishable from this run's output.
        with tempfile.TemporaryDirectory() as directory:
            sentinel = Path(directory) / "sentinel"
            sentinel.write_text("keep me")
            with importable_campaign_modules():
                module = importlib.import_module("solidity_differential.check_interface_void_call")
                argv = sys.argv
                sys.argv = ["check_interface_void_call", "--part", "flag", "--transactions", "40",
                            "--output", directory]
                try:
                    with self.assertRaises(SystemExit) as raised:
                        module.main()
                finally:
                    sys.argv = argv
            self.assertEqual(raised.exception.code, 2)
            self.assertEqual(sentinel.read_text(), "keep me")
            self.assertEqual(sorted(p.name for p in Path(directory).iterdir()), ["sentinel"])

    def test_direct_lean_invocation_defaults_none_cwd_to_current_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            root_lib = Path(directory) / ".lake" / "build" / "lib" / "lean"
            pkg_lib = Path(directory) / ".lake" / "packages" / "evmyul" / ".lake" / "build" / "lib" / "lean"
            root_lib.mkdir(parents=True)
            pkg_lib.mkdir(parents=True)
            with patch("solidity_differential.engine.shutil.which", return_value="/usr/bin/lean"), \
                 patch("solidity_differential.engine.Path.cwd", return_value=Path(directory)):
                argv, env = _direct_lean_invocation(
                    ["lake", "env", "lean", "--run", "Driver.lean"],
                    None,
                    {"EXISTING": "1"},
                )
            self.assertEqual(argv, ["lean", "--run", "Driver.lean"])
            self.assertEqual(env["EXISTING"], "1")
            self.assertEqual(
                env["LEAN_PATH"].split(":"),
                [str(root_lib.resolve()), str(pkg_lib.resolve())],
            )

    def test_pipeline_checks_register_four_pipelines_and_a_negative_control(self):
        with patch("solidity_differential.suite.campaign_minimum", return_value=10):
            checks = pipeline_checks(Path("out"), "feature", "check_feature", 64, 2449, 40, floor=12)
        self.assertEqual([name for name, _ in checks],
                         ["feature", "feature-legacy", "feature-solc0834",
                          "feature-legacy-solc0834", "feature-negative"])
        flags = {}
        for name, argv in checks:
            self.assertEqual(argv[:2], ["-m", "solidity_differential.check_feature"])
            self.assertEqual(argv[argv.index("--transactions") + 1], "40")
            self.assertEqual(argv[argv.index("--output") + 1], str(Path("out") / name))
            flags[name] = argv[2:argv.index("--transactions")]
        self.assertEqual(flags, {"feature": [], "feature-legacy": ["--legacy"],
                                 "feature-solc0834": ["--solc", "0.8.34"],
                                 "feature-legacy-solc0834": ["--legacy", "--solc", "0.8.34"],
                                 "feature-negative": ["--negative-control"]})
        # A cap below the campaign's own minimum never lowers it.
        with patch("solidity_differential.suite.campaign_minimum", return_value=50):
            argv = pipeline_checks(Path("out"), "feature", "check_feature", 3, 2449, 40)[0][1]
        self.assertEqual(argv[argv.index("--transactions") + 1], "50")

    def test_two_route_driver_is_rendered_for_each_pipeline(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            anchor = 'from "Contracts/SolidityImportSmoke" entry "F.sol"'
            template = f"solidity_import imported {anchor}\n  {module.PROFILE}\n  contract C\n"
            for version, commit in (("0.8.35", "0.8.35+commit.47b9dedd"),
                                    ("0.8.34", "0.8.34+commit.80d5c536")):
                for legacy in (False, True):
                    with self.subTest(version=version, legacy=legacy):
                        rendered = module.render_driver(template, anchor, Path("/work/dir"),
                                                        version, legacy)
                        self.assertIn(f'solc := "{commit}"', rendered)
                        self.assertIn(f'viaIR := {"false" if legacy else "true"}', rendered)
                        self.assertIn('from "/work/dir" entry "Sequence.sol"', rendered)
                        self.assertNotIn("Contracts/SolidityImportSmoke", rendered)
            for broken in (template + template, template.replace(module.PROFILE, "")):
                with self.assertRaises(HarnessError):
                    module.render_driver(broken, anchor, Path("/work/dir"), "0.8.35", False)

    def test_two_route_negative_control_site_must_be_unique(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            self.assertEqual(module.apply_mutant("a b a", ("b", "c")), "a c a")
            for missing in (("a", "x"), ("zzz", "x")):
                with self.assertRaises(HarnessError):
                    module.apply_mutant("a b a", missing)

    def test_two_route_shrinker_skips_candidates_the_oracle_cannot_answer(self):
        # A deletion on which route B leaves its oracle domain has no verdict: it is not a
        # reduction, and it does not end the run. Anything else that fails still propagates.
        domain = HarnessError(
            "tool_failure (1): lake env lean --run Driver.lean in.json out.json\n"
            "uncaught exception: byte call request outside adversary domain")

        def divergence(transactions):
            ids = [tx["id"] for tx in transactions]
            if "setup" not in ids:
                raise domain  # without its setup the call has a target the oracle does not know
            return [{"signature": "mismatch"}] if "bug" in ids else []

        sequence = [{"id": name} for name in ("setup", "noise", "bug", "tail")]
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            from solidity_differential.stateful import shrink_sequence
            with self.assertRaises(HarnessError):
                shrink_sequence(sequence, divergence)
            reduced = shrink_sequence(sequence, module.answerable(divergence))
            self.assertEqual([tx["id"] for tx in reduced["transactions"]], ["setup", "bug"])
            self.assertTrue(reduced["deletion_minimal"])

            def broken(transactions):
                raise HarnessError("tool_failure (1): lake env lean --run Driver.lean\n"
                                   "uncaught exception: something else")

            with self.assertRaises(HarnessError):
                module.answerable(broken)(sequence)
            with self.assertRaises(HarnessError):  # a sequence that does not diverge stays an error
                shrink_sequence(sequence[:2], module.answerable(divergence))

    def test_two_route_replay_triple_reduces_through_the_oracle_domain(self):
        def replay(transactions, adapters):
            ids = [tx["id"] for tx in transactions]
            if "setup" not in ids:
                raise HarnessError("tool_failure (1): lake env lean --run Driver.lean\n"
                                   "uncaught exception: byte call request outside adversary domain")
            return {"divergences": [{"signature": "mismatch"}] if "bug" in ids else []}

        calls = [{"id": name} for name in ("setup", "noise", "bug")]
        built = {"helpers": [], "sourceCode": "0x", "compiledCode": "0x", "runtimes": [],
                 "driver": Path("Driver.lean")}
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            with patch.object(module, "EVM", lambda *args, **kwargs: None), \
                    patch.object(module, "Denote", lambda *args, **kwargs: None), \
                    patch.object(module, "replay_three_routes", replay):
                result, reduced = module.replay_triple(
                    Path("unused"), "tag", calls, built, "0x00", [], module.Setup(), 50)
            self.assertEqual(len(result["divergences"]), 1)
            self.assertEqual([tx["id"] for tx in reduced["transactions"]], ["setup", "bug"])

    def test_two_route_plans_keep_aligned_calls_aligned(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            target = "0x" + "00" * 20
            aligned = module.Plan(target, 2, aligned=True)
            call = aligned.raw("f", bytes(4 + 64))
            self.assertEqual((call["args"], call["blockNumber"], call["value"]), ([0, 0], 4, "0x0"))
            with self.assertRaises(HarnessError):
                aligned.raw("f", bytes(4 + 5))
            free = module.Plan(target, 0, aligned=False)
            self.assertNotIn("args", free.raw("f", bytes(4 + 5)))
            self.assertEqual(free.raw("g", bytes(4), value=255)["value"], "0xff")
            self.assertEqual([c["id"] for c in free.calls], ["0", "1"])

    def test_two_route_helpers_are_compiled_by_their_pinned_solc_on_every_pipeline(self):
        with importable_campaign_modules(), tempfile.TemporaryDirectory() as tmp:
            module = importlib.import_module("solidity_differential.two_route_campaign")
            work = Path(tmp)
            fixture, driver, mock = work / "F.sol", work / "D.lean", work / "H.sol"
            fixture.write_text("contract C {}")
            driver.write_text('solidity_import imported from "Contracts/SolidityImportSmoke" '
                              f'entry "F.sol"\n  {module.PROFILE}\n  contract C\n  function f()\n')
            mock.write_text("pragma solidity 0.8.34;\ncontract H {}")
            campaign = module.Campaign(
                "x", "scope", fixture, driver, "C", lambda *args: [], 1, 1,
                helpers=(module.Helper("H.sol", "H"),), helper_sources={"H.sol": mock})
            requests = []

            def fake_solc(request, directory, output, solc):
                requests.append((sorted(request["sources"]), request["settings"]["viaIR"],
                                 Path(solc).name))
                artifact = {"evm": {"bytecode": {"object": "00"},
                                    "deployedBytecode": {"object": "11"},
                                    "methodIdentifiers": {"f()": "26121ff0"}}}
                return {"contracts": {name: {"C": artifact, "H": artifact}
                                      for name in request["sources"]}}

            for version, legacy in (("0.8.35", False), ("0.8.35", True), ("0.8.34", False),
                                    ("0.8.34", True)):
                with self.subTest(version=version, legacy=legacy):
                    requests.clear()
                    with patch.object(module, "solc_compile", fake_solc):
                        built = module.build(work / f"out-{version}-{legacy}", campaign, version,
                                             legacy, model=False)
                    # The fixture is built by the pipeline under test, the mock by the pinned solc.
                    self.assertEqual(requests, [(["Sequence.sol"], not legacy, f"solc-{version}"),
                                                (["H.sol"], True, "solc-0.8.34")])
                    self.assertEqual((built["helpers"], built["runtimes"]), (["0x00"], ["0x11"]))

    def test_two_route_roots_taking_structs_are_matched_by_their_abi_signature(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            template = ('solidity_import imported from "a" entry "F.sol"\n  contract C\n'
                        "  function put(Batch, uint256)\n  function get()\n")
            self.assertEqual(module.driver_functions(template, {}),
                             ["put(Batch, uint256)", "get()"])
            mapped = {"put(Batch, uint256)": "put((uint256,bytes),uint256)"}
            self.assertEqual(module.driver_functions(template, mapped),
                             ["put((uint256,bytes),uint256)", "get()"])

    def test_two_route_receive_is_listed_by_the_driver_but_is_no_function(self):
        # `receive()` has no selector: solc's method identifiers omit it and the compiler takes
        # none for it, so the driver may import it and the campaign does not count it.
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            template = ('solidity_import imported from "a" entry "F.sol"\n  contract C\n'
                        "  function put(uint256)\n  function receive()\n  function get()\n")
            self.assertEqual(module.driver_functions(template, {}), ["put(uint256)", "get()"])

    def test_two_route_build_still_requires_every_external_function(self):
        with importable_campaign_modules(), tempfile.TemporaryDirectory() as tmp:
            module = importlib.import_module("solidity_differential.two_route_campaign")
            work = Path(tmp)
            fixture, driver = work / "F.sol", work / "D.lean"
            fixture.write_text("contract C {}")
            driver.write_text('solidity_import imported from "Contracts/SolidityImportSmoke" '
                              f'entry "F.sol"\n  {module.PROFILE}\n  contract C\n'
                              "  function put(S)\n")
            campaign = module.Campaign("x", "scope", fixture, driver, "C", lambda *args: [], 1, 1)

            def fake_solc(identifiers):
                artifact = {"evm": {"bytecode": {"object": "00"},
                                    "deployedBytecode": {"object": "11"},
                                    "methodIdentifiers": identifiers}}
                return lambda request, directory, output, solc: {
                    "contracts": {name: {"C": artifact} for name in request["sources"]}}

            ident = {"put((uint256))": "01020304", "get()": "26121ff0"}
            mapped = campaign._replace(signatures={"put(S)": "put((uint256))"})
            # The struct root is renamed, and a function the driver omits is still an error.
            with patch.object(module, "solc_compile", fake_solc({"put((uint256))": "01020304"})):
                built = module.build(work / "mapped", mapped, "0.8.35", False, model=False)
            self.assertEqual(built["functions"], ["put((uint256))"])
            with patch.object(module, "solc_compile", fake_solc(ident)):
                with self.assertRaises(HarnessError):
                    module.build(work / "omitted", mapped, "0.8.35", False, model=False)
            # Without the mapping the source name of a struct is not an ABI signature.
            with patch.object(module, "solc_compile", fake_solc({"put((uint256))": "01020304"})):
                with self.assertRaises(HarnessError):
                    module.build(work / "unmapped", campaign, "0.8.35", False, model=False)

    def test_two_route_campaign_routes_are_never_silently_a_c_only(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            campaign = module.Campaign(
                "x", "scope", Path("f.sol"), Path("d.lean"), "C",
                lambda count, seed, target, accounts, aligned: [{"id": "0"}], 1, 1)
            args = (4, 1, "0x00", [])

            def routes(campaign, setup):
                return [(tag, routes) for tag, routes, _ in
                        module.campaign_passes(campaign, setup, *args)]

            # A fixture without callees runs A/B/C, and A/C on raw calldata when asked.
            self.assertEqual(routes(campaign, module.Setup()), [("aligned", "ABC")])
            self.assertEqual(routes(campaign._replace(raw=True), module.Setup()),
                             [("aligned", "ABC"), ("raw", "AC")])
            # Helpers need a Denote environment, or a written reason to run A/C only.
            helped = campaign._replace(helpers=(module.Helper("h.sol", "H"),))
            with self.assertRaises(HarnessError):
                module.campaign_passes(helped, module.Setup(), *args)
            self.assertEqual(routes(helped, module.Setup(environment={"program": "p"})),
                             [("aligned", "ABC")])
            reasoned = helped._replace(no_b_reason="the helper has no Denote program")
            self.assertEqual(routes(reasoned, module.Setup()), [("raw", "AC")])

    def test_two_route_plans_mark_calls_that_select_no_function(self):
        with importable_campaign_modules():
            module = importlib.import_module("solidity_differential.two_route_campaign")
            plan = module.Plan("0x" + "00" * 20, 0, aligned=True)
            # Empty calldata is a call of an aligned plan only as a call that selects no function.
            with self.assertRaises(HarnessError):
                plan.raw("empty", b"")
            call = plan.raw("empty", b"", value=3, default=True)
            self.assertEqual((call["data"], call["args"], call["default"], call["value"]),
                             ("0x", [], True, "0x3"))
            call = plan.raw("unknown", bytes.fromhex("deadbeef") + bytes(32), default=True)
            self.assertEqual((call["args"], call["default"]), ([0], True))
            self.assertNotIn("default", plan.raw("f", bytes(4)))
            # Unaligned calldata stays an error of an aligned plan, default or not.
            with self.assertRaises(HarnessError):
                plan.raw("short", b"\x01", default=True)
            free = module.Plan("0x" + "00" * 20, 0, aligned=False)
            call = free.raw("short", b"\x01\x02", default=True)
            self.assertEqual((call["default"], "args" in call), (True, False))

    def test_denote_adapter_sends_a_call_that_selects_no_function_without_a_selector(self):
        with importable_campaign_modules(), tempfile.TemporaryDirectory() as tmp:
            denote = importlib.import_module("solidity_differential.denote")
            # Empty calldata has no selector; any other default call keeps the one it has.
            self.assertIsNone(denote._calldata({"data": "0x", "args": [], "default": True}))
            self.assertEqual(denote._calldata({"data": "0xdeadbeef", "args": [], "default": True}),
                             str(0xdeadbeef))
            for broken in ({"data": "0x", "args": []},
                           {"data": "0x", "args": [1], "default": True},
                           {"data": "0x01", "args": [], "default": True}):
                with self.subTest(broken=broken), self.assertRaises(HarnessError):
                    denote._calldata(broken)
            work = Path(tmp)
            driver = work / "Driver.lean"
            driver.write_text("def main := pure 0")
            sent = {}

            def fake_command(argv, **kwargs):
                sent.update(json.loads(Path(argv[-2]).read_text()))
                Path(argv[-1]).write_text(json.dumps([
                    {"id": tx["id"], "status": "revert", "data": "0x", "touched": [],
                     "storage": [], "events": []} for tx in sent["transactions"]]))

            account = "0x" + "00" * 20
            base = {"args": [], "sender": "0x" + "11" * 20, "target": account, "timestamp": 1,
                    "blockNumber": 2}
            calls = [{**base, "id": "0", "function": "empty", "value": "0x5", "data": "0x",
                      "default": True},
                     {**base, "id": "1", "function": "f()", "value": "0x0", "data": "0x26121ff0"}]
            adapter = denote.SequenceAdapter(work / "run", driver, account,
                                             identity=SimpleNamespace(verify=lambda: None))
            with patch.object(denote, "command", fake_command):
                adapter(calls, [[], []])
            empty, selected = sent["transactions"]
            self.assertEqual((empty["calldataLength"], empty["defaultDispatch"], empty["value"]),
                             ("0", True, "5"))
            self.assertNotIn("selector", empty)
            self.assertEqual(selected["selector"], str(0x26121ff0))
            self.assertNotIn("defaultDispatch", selected)
            self.assertNotIn("calldataLength", selected)

    def test_two_route_hand_written_driver_is_used_as_it_is(self):
        with importable_campaign_modules(), tempfile.TemporaryDirectory() as tmp:
            module = importlib.import_module("solidity_differential.two_route_campaign")
            work = Path(tmp)
            fixture, driver = work / "F.sol", work / "D.lean"
            fixture.write_text("contract C {}")
            text = "def main (args : List String) : IO UInt32 := pure 0\n"
            driver.write_text(text)

            def fake_solc(request, directory, output, solc):
                artifact = {"evm": {"bytecode": {"object": "00"},
                                    "deployedBytecode": {"object": "11"},
                                    "methodIdentifiers": {"f()": "26121ff0"}}}
                return {"contracts": {name: {"C": artifact} for name in request["sources"]}}

            campaign = module.Campaign("x", "scope", fixture, driver, "C", lambda *args: [], 1, 1,
                                       functions=("f()",))
            for legacy in (False, True):
                with self.subTest(legacy=legacy), patch.object(module, "solc_compile", fake_solc):
                    built = module.build(work / f"out-{legacy}", campaign, "0.8.35", legacy,
                                         model=False)
                    # No source anchor and no profile to rewrite: the driver is copied as written.
                    self.assertEqual(built["driver"].read_text(), text)
                    self.assertEqual(built["functions"], ["f()"])
            # The listed functions are still every external function of the fixture.
            with patch.object(module, "solc_compile", fake_solc):
                for functions in (("f()", "g()"), ()):
                    with self.subTest(functions=functions), self.assertRaises(HarnessError):
                        module.build(work / "out-wrong", campaign._replace(functions=functions),
                                     "0.8.35", False, model=False)

    def test_two_route_variants_merge_their_reports_and_every_variant_must_pass(self):
        with importable_campaign_modules(), tempfile.TemporaryDirectory() as tmp:
            module = importlib.import_module("solidity_differential.two_route_campaign")
            campaigns = {name: module.Campaign(name, "scope", Path("f.sol"), Path("d.lean"), "C",
                                                lambda *args: [], 10, 7)
                         for name in ("a", "b")}
            diverging = set()
            negative = []

            def fake_run(directory, campaign, transactions, seed, shrink, solc, legacy,
                         negative_control=False):
                directory.mkdir(parents=True, exist_ok=True)
                negative.append(negative_control)
                divergent = (campaign.name in diverging) != negative_control
                if campaign.name in diverging:
                    (directory / "reduced.json").write_text("[]")
                report = {"campaign": campaign.name, "noBReason": None, "passes": {
                    "aligned": {"routes": "ABC", "transactions": [{"id": campaign.name}],
                                "divergences": [{"id": campaign.name}] if divergent else []}}}
                module.summarize(report)
                return (divergent if negative_control else not divergent), report

            def run_main(output, *flags):
                argv = ["x", "--output", str(Path(tmp) / output), *flags]
                with patch.object(module, "run", fake_run), patch.object(sys, "argv", argv):
                    return module.main_variants("feature", campaigns, "doc")

            self.assertEqual(run_main("pass"), 0)
            merged = json.loads((Path(tmp) / "pass" / "campaign.json").read_text())
            self.assertEqual(sorted(merged["passes"]), ["a/aligned", "b/aligned"])
            self.assertEqual((merged["transactions"], merged["divergences"]),
                             ([{"id": "a"}, {"id": "b"}], []))
            summary = json.loads((Path(tmp) / "pass" / "summary.json").read_text())
            self.assertEqual((summary["passed"], summary["routes"], summary["variants"]),
                             (True, "ABC", ["a", "b"]))
            # A divergent variant fails the run, but the other variants still run, and its
            # witness is the one the mutation driver reads.
            diverging.add("a")
            with self.assertRaises(SystemExit) as raised:
                run_main("fail")
            self.assertIn("variants ['a']", str(raised.exception))
            merged = json.loads((Path(tmp) / "fail" / "campaign.json").read_text())
            self.assertEqual([d["id"] for d in merged["divergences"]], ["a"])
            self.assertEqual(sorted(merged["passes"]), ["a/aligned", "b/aligned"])
            self.assertTrue((Path(tmp) / "fail" / "reduced.json").exists())
            # The negative control must diverge in every variant.
            diverging.clear()
            self.assertEqual(run_main("negative-ok", "--negative-control"), 0)
            self.assertEqual(negative[-2:], [True, True])
            with patch.object(module, "run", lambda *args, **kwargs: (False, {
                    "passes": {}, "noBReason": None, "transactions": [], "divergences": []})), \
                    patch.object(sys, "argv", ["x", "--output", str(Path(tmp) / "negative-bad"),
                                               "--negative-control"]):
                with self.assertRaises(SystemExit) as raised:
                    module.main_variants("feature", campaigns, "doc")
            self.assertIn("the negative control did not diverge", str(raised.exception))



class RawAdapterRequestTest(unittest.TestCase):
    """The raw opt-in is explicit, so a legacy transaction that carries `data` stays legacy."""

    CALLER = "0x" + "11" * 20
    SLOT = "0x" + "22" * 32

    def _tx(self, **overrides):
        base = {"id": "0", "sender": self.CALLER, "target": self.CALLER, "value": "0x0",
                "timestamp": 100, "blockNumber": 2}
        base.update(overrides)
        return base

    def test_legacy_transaction_keeps_carrying_data(self):
        tx = self._tx(function="named", args=[7], data="0x80812f27" + format(7, "064x"))
        converted = denote._convert_transaction(tx, [(self.CALLER, self.SLOT)])
        self.assertNotIn("raw", converted)
        self.assertEqual(converted["function"], "named")
        self.assertEqual(converted["args"], ["7"])

    def test_raw_transaction_is_selected_by_bytes(self):
        converted = denote._convert_transaction(self._tx(raw=True, data="0x80"), [])
        self.assertTrue(converted["raw"])
        self.assertEqual(converted["data"], "0x80")
        self.assertNotIn("function", converted)

    def test_raw_transaction_refuses_entrypoint_hints(self):
        for hint in ("function", "args", "selector"):
            with self.subTest(hint=hint), self.assertRaisesRegex(HarnessError, "entrypoint from the payload"):
                denote._convert_transaction(self._tx(raw=True, data="0x80", **{hint: "named"}), [])

    def test_raw_transaction_refuses_malformed_hex(self):
        for data in ("0x8", "0xAB", "0xzz", "80", "0x8081 2f"):
            with self.subTest(data=data), self.assertRaisesRegex(HarnessError, "canonical even-length"):
                denote._convert_transaction(self._tx(raw=True, data=data), [])

    def test_raw_transaction_accepts_the_empty_payload(self):
        converted = denote._convert_transaction(self._tx(raw=True, data="0x"), [])
        self.assertEqual(converted["data"], "0x")


if __name__ == "__main__":
    unittest.main()
