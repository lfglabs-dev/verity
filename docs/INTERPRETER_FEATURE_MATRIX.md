# Interpreter Feature-Support Matrix

This document describes the feature coverage of Verity's reference interpreters,
the EVMYulLean builtin bridge, and their proof status.

Machine-readable version: [`artifacts/interpreter_feature_matrix.json`](../artifacts/interpreter_feature_matrix.json).

---

## Interpreters

| Interpreter | File | Entry Point | Purpose |
|---|---|---|---|
| **IRInterpreter** | `Compiler/Proofs/IRGeneration/IRInterpreter.lean` | `execIRStmts` | Layer-2 preservation proofs |
| **EVMYulLean bridge** | `Compiler/Proofs/YulGeneration/Backends/EvmYulLeanBridgeTest.lean` | `evalBuiltinCallViaEvmYulLean` | Pure builtin evaluation via EVMYulLean UInt256 |

The old YulSemantics fuel-based executor was removed as part of the EVMYulLean
transition (DoD-5); the native EvmYulLean dispatcher is now the sole runtime
authority.

The old `SpecInterpreter` module has been removed. Source semantics now live in
`Verity/Core.lean`, with the supported whole-contract Layer-2 source-side model
assembled in `Compiler/Proofs/IRGeneration/SourceSemantics.lean`. This matrix
uses `Source (basic)` / `Source (fuel)` column names. The machine-readable
artifact uses `SourceInterpreter_*` keys; sync scripts accept retired
`SpecInterpreter_*` keys only as a one-shot compatibility path for old local
fixtures and downstream migration checks.

---

## Expression Features

| Feature | Constructor | Source (basic) | Source (fuel) | IR | EVMYulLean | Proof |
|---|---|:---:|:---:|:---:|:---:|:---:|
| Literals | `Expr.literal` | ok | ok | ok | -- | proved |
| Parameters | `Expr.param` | ok | ok | -- | -- | proved |
| Constructor args | `Expr.constructorArg` | ok | ok | -- | -- | proved |
| Storage read | `Expr.storage` | ok | ok | ok | -- | proved |
| Mapping read | `Expr.mapping` | ok | ok | ok | -- | proved |
| Mapping + word offset | `Expr.mappingWord` | ok | ok | -- | -- | proved |
| Packed mapping | `Expr.mappingPackedWord` | ok | ok | -- | -- | proved |
| Double mapping | `Expr.mapping2` | ok | ok | -- | -- | proved |
| Double mapping + word | `Expr.mapping2Word` | ok | ok | -- | -- | proved |
| Uint256-keyed mapping | `Expr.mappingUint` | ok | ok | -- | -- | proved |
| Struct member (single) | `Expr.structMember` | ok | ok | -- | -- | proved |
| Struct member (double) | `Expr.structMember2` | ok | ok | -- | -- | proved |
| `caller` | `Expr.caller` | ok | ok | ok | ok | proved |
| `msg.value` | `Expr.msgValue` | ok | ok | ok | -- | proved |
| `address(this).balance` / `selfbalance()` | `Expr.selfBalance` | ok | ok | -- | -- | partial |
| `block.timestamp` | `Expr.blockTimestamp` | ok | ok | ok | -- | proved |
| `block.number` | `Expr.blockNumber` | **0** | **0** | ok | -- | partial |
| `address(this)` | `Expr.contractAddress` | **0** | **0** | ok | ok | partial |
| `chainid` | `Expr.chainid` | **0** | **0** | ok | -- | partial |
| `mload` | `Expr.mload` | **0** | **0** | ok | -- | partial |
| Returndata size | `Expr.returndataSize` | ok | ok | ok | ok | proved |
| `returndataOptionalBoolAt` | `Expr.returndataOptionalBoolAt` | **0** | **0** | -- | -- | partial |
| `keccak256` | `Expr.keccak256` | **0** | **0** | -- | -- | n/m |
| `call` | `Expr.call` | **0** | **0** | -- | -- | n/m |
| `staticcall` | `Expr.staticcall` | **0** | **0** | -- | -- | n/m |
| `delegatecall` | `Expr.delegatecall` | **0** | **0** | -- | -- | n/m |
| Arithmetic | `add/sub/mul/pow/div/mod` | ok | ok | ok | ok | proved |
| Bitwise | `and/or/xor/shl/shr` | ok | ok | ok | ok | proved |
| Bitwise | `not` | ok | ok | ok | ok | partial |
| Comparison | `eq/lt/gt/le/ge` | ok | ok | ok | ok | proved |
| Logical | `logicalAnd/Or/Not` | ok | ok | -- | -- | proved |
| Fixed-point math | `mulDivDown/Up, wMulDown/wDivUp, min/max` | ok | ok | -- | -- | proved |
| Full-precision mulDiv modeling | `mulDiv512Down?/Up?` | -- | -- | -- | -- | EDSL/proof helper |
| Internal call (expr) | `Expr.internalCall` | **0** | ok | -- | -- | proved |
| Local variable | `Expr.localVar` | ok | ok | ok | -- | proved |
| External call (linked) | `Expr.externalCall` | ok | ok | -- | -- | assumed |
| Array length | `Expr.arrayLength` | ok | ok | -- | -- | proved |
| Array element | `Expr.arrayElement` | ok | ok | -- | -- | proved |
| Dynamic struct-array head word | `Expr.arrayElementDynamicWord` | **0** | **0** | -- | -- | n/m |
| Direct dynamic-struct param head word | `Expr.paramDynamicHeadWord` | **0** | **0** | -- | -- | n/m |

Legend: **ok** = supported, **0** = returns 0 (not modeled), **del** = delegated to Verity path, **--** = not applicable at this layer, **n/m** = not modeled in proofs.

---

## Statement Features

| Feature | Constructor | Spec (basic) | Spec (fuel) | IR | Proof |
|---|---|:---:|:---:|:---:|:---:|
| Let binding | `Stmt.letVar` | ok | ok | ok | proved |
| Assignment | `Stmt.assignVar` | ok | ok | ok | proved |
| Storage write | `Stmt.setStorage` | ok | ok | ok | proved |
| Mapping write | `Stmt.setMapping` | ok | ok | ok | proved |
| Mapping + word write | `Stmt.setMappingWord` | ok | ok | -- | proved |
| Packed mapping write | `Stmt.setMappingPackedWord` | ok | ok | -- | proved |
| Double mapping write | `Stmt.setMapping2` | ok | ok | -- | proved |
| Double mapping + word | `Stmt.setMapping2Word` | ok | ok | -- | proved |
| Uint256-keyed write | `Stmt.setMappingUint` | ok | ok | -- | proved |
| Struct member write | `Stmt.setStructMember` | ok | ok | -- | proved |
| Struct member 2 write | `Stmt.setStructMember2` | ok | ok | -- | proved |
| Require | `Stmt.require` | ok | ok | ok | proved |
| Require (custom error) | `Stmt.requireError` | ok | ok | -- | proved |
| Revert (custom error) | `Stmt.revertError` | ok | ok | -- | proved |
| Return (single) | `Stmt.return` | ok | ok | ok | proved |
| Return (multi) | `Stmt.returnValues` | ok | ok | -- | proved |
| Return (array) | `Stmt.returnArray` | ok | ok | -- | proved |
| Return (bytes) | `Stmt.returnBytes` | ok | ok | -- | proved |
| Return (storage words) | `Stmt.returnStorageWords` | ok | ok | -- | proved |
| Stop | `Stmt.stop` | ok | ok | ok | proved |
| If/else | `Stmt.ite` | ok | ok | ok | proved |
| For-each loop | `Stmt.forEach` | **rev** | ok | ok | partial |
| Event emission | `Stmt.emit` | ok | ok | -- | proved |
| Internal call (stmt) | `Stmt.internalCall` | **rev** | ok | -- | proved |
| Internal call assign | `Stmt.internalCallAssign` | **rev** | ok | -- | proved |
| Manual full-word storage write | `Stmt.setStorageWord` | ok | ok | -- | n/m |
| Memory store | `Stmt.mstore` | **rev** | **rev** | ok | partial |
| Calldatacopy | `Stmt.calldatacopy` | ok | ok | ok | proved |
| Returndatacopy | `Stmt.returndataCopy` | ok | ok | ok | partial |
| Revert returndata | `Stmt.revertReturndata` | **rev** | **rev** | -- | proved |
| Return returndata | `Stmt.returnReturndata` | ok | ok | -- | partial |
| Revert memory range | `Stmt.revertMemory` | **rev** | **rev** | -- | proved |
| Raw log | `Stmt.rawLog` | **rev** | **rev** | -- | n/m |
| External call bind | `Stmt.externalCallBind` | **rev** | **rev** | -- | n/m |
| ECM (`callWithValue` / `callWithValueBytes` included) | `Stmt.ecm` | **rev** | **rev** | -- | n/m |

Legend: **ok** = supported, **rev** = reverts (not modeled), **nop** = no-op (codegen concern), **--** = not applicable, **n/m** = not modeled.

`Stmt.forEach` proof coverage is intentionally partial: zero-bound loops with
supported bodies are proved, arbitrary literal-bound empty-body loops are
proved, and positive literal loops with non-empty bodies remain future work.
This is the current IR-generation proof boundary, not a claim about arbitrary
non-empty loop-body preservation.

`Stmt.forEachWhile i n guard body` (#2916) is `forEach` with an early-exit guard
re-evaluated before every iteration check; it lowers to the `forEach` loop with
the test `and(lt(idx, cnt), iszero(iszero(guard)))`. It is outside the generic
proof fragment (like non-literal `forEach` and `forEachSetBit`).
`Compiler/Proofs/IRGeneration/ForEachWhile.lean` proves that a constant nonzero
guard gives exactly `forEach`, that a guarded flag loop
`forEach i n [ite guard inner []]` equals `forEachWhile i n guard [ite guard inner []]`
up to the loop-scoped `i`, and that the lowered test is `1` exactly when
`idx < cnt` and the guard is nonzero. The Denote and source interpreters agree
on it (`DenoteAgreement.execStmt_eq`). Gas is not modeled. The early exit's gas
behaviour (no empty iterations after the exit) is checked by differential tests.

The EDSL executable that `verity_contract` generates (the Lean function contract
theorems are stated about) runs loops like the compiled Yul: `forEach i n body`
runs `body` once for each `i` in `0 … n-1` (`n` evaluated once), and
`forEachSetBit i bitmap body` once for each set bit of `bitmap`, highest bit
first. Locals declared with `let mut` before the loop and reassigned in its body
are threaded through the iterations (`Contracts.loopList`); an early `return`
inside a loop body is rejected by type checking. `Contracts.Smoke.LoopSemanticsSmoke`
pins this with theorems and `test/LoopSemanticsSmoke.t.sol` checks the same values
on the bytecode.

ECMs include standard Verity-core modules for generic external-call mechanics,
including `Compiler.Modules.Calls.bubblingValueCall`, which lowers
Solidity-style `call{value: v}(data)` wrappers to Yul `call` and forwards exact
revert returndata on failure. `bubblingValueCallNoOutputModule` exposes the
same no-output adapter/router shape directly to `verity_contract` `ecmDo` call
sites. `Compiler.Modules.Calls.selfDelegateMulticallBytes` adds the scoped
`multicall(bytes[])` shape for same-contract `delegatecall(address(), data)`
iteration with exact revert bubbling. These mechanics remain explicit
trust-report surfaces: Verity models the generic call choreography, while
package-specific callee behavior and protocol assumptions belong in dependent
packages.

The standard ECM library also includes static-word packed hashing helpers:
`Compiler.Modules.Hashing.abiEncodePackedWords` and
`Compiler.Modules.Hashing.sha256PackedWords`. These model contiguous 32-byte
word preimages. For static mixed-width preimages, such as an address-sized
segment followed by a 32-byte value, use
`Compiler.Modules.Hashing.abiEncodePackedStaticSegments` or
`Compiler.Modules.Hashing.sha256PackedStaticSegments` with explicit 1- to
32-byte widths. Dynamic `bytes` / `string` packed encoding remains outside the
current core surface.

One-off raw instruction surfaces should not be added to this statement table by
default. Use `Stmt.unsafeYul` with a small `UnsafeYulFragment` helper, such as
`UnsafeYulFragment.rawRevert`, when the feature is just an explicit Yul escape
hatch. Keep common typed primitives such as `Stmt.mstore` and
`Stmt.calldatacopy` first-class when they have stable Verity semantics and are
useful for proofs.

---

## Builtin Bridge (Verity vs EVMYulLean)

| Builtin | Verity | EVMYulLean | Agreement Proved |
|---|:---:|:---:|:---:|
| `add` | ok | ok | yes |
| `sub` | ok | ok | yes |
| `mul` | ok | ok | yes |
| `div` | ok | ok | yes |
| `mod` | ok | ok | yes |
| `addmod` | ok | ok | yes |
| `mulmod` | ok | ok | yes |
| `lt` | ok | ok | yes |
| `gt` | ok | ok | yes |
| `slt` | ok | ok | yes |
| `sgt` | ok | ok | yes |
| `eq` | ok | ok | yes |
| `iszero` | ok | ok | yes |
| `and` | ok | ok | yes |
| `or` | ok | ok | yes |
| `xor` | ok | ok | yes |
| `not` | ok | ok | yes |
| `shl` | ok | ok | yes |
| `shr` | ok | ok | yes |
| `byte` | ok | ok | yes |
| `exp` | ok | ok | yes |
| `sdiv` | ok | ok | yes |
| `smod` | ok | ok | yes |
| `sar` | ok | ok | yes |
| `signextend` | ok | ok | yes |
| `sload` | ok | ok | yes |
| `caller` | ok | ok | yes |
| `address` | ok | ok | yes |
| `callvalue` | ok | ok | yes |
| `calldataload` | ok | ok | yes |
| `timestamp` | ok | ok | yes |
| `chainid` | ok | ok | yes |
| `calldatasize` | ok | ok | yes |
| `number` | ok | ok | yes |
| `blobbasefee` | ok | ok | yes |
| `mappingSlot` | ok | ok | yes |

Legend: **ok** = native evaluation.

36/36 builtins have universal bridge agreement proofs between Verity and EVMYulLean evaluation paths. 36 are discharged by universal symbolic lemmas in `Compiler/Proofs/YulGeneration/Backends/EvmYulLeanBridgeLemmas.lean`. Of those, 25 are discharged by universal symbolic lemmas for the pure fragment, and none still require concrete-only regression coverage. No builtin remains delegated to the Verity-only evaluation path.

---

## Proof Status Summary

| Category | Proved | Assumed | Partial | Not Modeled |
|---|---|---|---|---|
| Expression features | 25 | 1 (`externalCall`) | 6 | 6 (`keccak256`, `call`, `staticcall`, `delegatecall`, `arrayElementDynamicWord`, `paramDynamicHeadWord`) |
| Statement features | 26 | 0 | 4 (`forEach`, `mstore`, `returndataCopy`, `returnReturndata`) | 3 (`rawLog`, `externalCallBind`, `ecm`) |
| Builtins (agreement) | 36 | 0 | 0 | 0 (delegated) |

Proof-boundary features split across two buckets. `returndataSize` reads a first-class EIP-211 buffer carried on both `Verity.ContractState` and `IRState`: it is empty at frame entry and replaced wholesale by each call-family instruction with that call's return data, on the success and failure paths alike. Source and IR evaluations agree on `32 * buffer.length` wrapped to a word, tied together by the `runtimeStateMatchesIR` returndata conjunct. Partially modeled features currently include runtime introspection (`blockNumber`, `contractAddress`, `chainid`) and single-word linear-memory forms (`mload`, `mstore`, `returndataOptionalBoolAt`). `returndataCopy` is partially modeled: the source and IR interpreters execute it, and an in-bounds extent `src + size ≤ 32 * buffer.length` now copies the buffer's bytes into memory on all three lanes (source semantics, compiler-free denotation, IR interpreter) — the physical byte memory receives exactly those bytes (`copyPhysicalMemory` over `wordListByte`) and the word view is recomputed from it, so it is exact at any offset — tied together by `runtimeStateMatchesIR_returndatacopyBothMemory`; `compiledStmtStep_returndatacopy_bounded_single` proves the compiled single-step correspondence on both the fitting and out-of-bounds branches. Out-of-bounds extents are conservatively modeled as the EVM's exceptional halt (a reverting frame) on every layer. The executable EDSL stub `Contracts.returndataCopy` remains a no-op, and the generic proof fragment still admits only the zero-extent copy, so full fragment coverage remains downstream work. `revertReturndata` is fully proved in the proof-oriented source semantics: the copy and the following `revert` both land in a reverting result whatever the EIP-211 buffer holds, so it models the exact revert. The executable EDSL `Contracts.revertReturndata` reverts too, with the exact bytes in `rawReturndata` (a failed call's or a caught payload's), else the word view (`Denote.returndataRevertBytes`), so EDSL control flow and revert bytes after a failed call match the compiled code; the executable source interpreter remains unsupported because `Contracts.returndataSize` is still the constant-zero EDSL stub; wider copies remain downstream work because only the zero-extent shape is admitted to the generic proof fragment, not because the EVM rejects them. `selfBalance` is also partially modeled: it is compiler-supported and source-executable, but not yet included in the generic proof interpreter fragment. `returnReturndata`, the success twin of `revertReturndata` (`returndatacopy(0, 0, returndatasize())` then `return(0, returndatasize())`), is partially modeled: the source semantics, the compiler-free denotation and the executable EDSL all end the call successfully with the same bytes (`rawReturndata`, else `Denote.returndataRevertBytes` of the words; `observedReturnBytes`, `ContractState.rawReturn`), whatever their length, while every proof fragment still excludes it as an unsupported low-level surface, so the compiled step is trusted and checked by `test/ReturndataForwardSmoke.t.sol`. Fully not-modeled features currently include `keccak256`, low-level call plumbing (`call`, `staticcall`, `delegatecall`), event emission (`rawLog`), and external call modules (`externalCallBind`, `ecm`). Dynamic struct-array head-word decoding (`arrayElementDynamicWord`) and direct dynamic-struct parameter head-word decoding (`paramDynamicHeadWord`) are also not modeled by proof interpreters yet. These features are still compiler-supported and are validated by differential testing (70,000+ test vectors against actual EVM execution).

---

## Known Limitations

1. **Nested dynamic ABI decoding**: The compiler can read checked static leaf words from calldata arrays whose tuple/struct elements contain nested dynamic members via `Expr.arrayElementDynamicWord`, and from direct struct parameters whose ABI encoding is dynamic via `Expr.paramDynamicHeadWord` (#1832). These are compilation-level ABI decoder surfaces for Unlink-style transaction arrays and the `Transaction` / `WithdrawalTransaction` / `AdapterTransaction` direct-parameter shapes; proof interpreters do not model those decoded words yet.

2. **Runtime environment reads**: `address(this).balance` lowers to Yul `selfbalance()` and runs against `ContractState.selfBalance` on the executable source path, with Foundry differential coverage against Solidity. The current generic proof interpreters do not model this balance read yet.

3. **Linear memory**: The IRInterpreter has single-word memory support. `mload`, `mstore`, and `returndataOptionalBoolAt` therefore remain only partially modeled in the proof interpreters today. `calldatacopy` is the exception: both the source and IR sides copy the frame's calldata bytes into physical memory (`copyPhysicalMemory`, `DynamicAbi.calldataPhysicalByte`) and recompute the word view, so it is fully proof-covered at any offset. `returndataCopy` copies the frame's EIP-211 buffer bytes the same way on both sides, with the zero-extent copy still the only one the admitted generic fragment exercises. Full linear memory coverage requires EVMYulLean semantic integration.

4. **Low-level calls**: `call`/`staticcall`/`delegatecall` and `externalCallBind`/`ecm` are compiler-only features validated by Foundry testing, not modeled in proof interpreters. The standard `Calls.callWithValue`, `Calls.callWithValueBytes`, `Calls.bubblingValueCall`, and `Calls.bubblingValueCallNoOutput` ECMs are part of this compiler-only surface for generic `call{value:v}` adapter/router flows and are surfaced as assumed ECMs in trust reports. ERC-20 optional-return helpers, including the OpenZeppelin-style and Solmate SafeTransferLib variants, also live in this ECM bucket. The EVM precompile ECMs (`Precompiles.ecrecover` 0x01, `Precompiles.sha256Memory`/`sha256` 0x02, and the BN254 curve precompiles `Precompiles.bn256Add` 0x06, `Precompiles.bn256ScalarMul` 0x07, `Precompiles.bn256Pairing` 0x08) also fall in this compiler-only ECM bucket; each precompile carries its own `evm_*_precompile` trust assumption documented in [`docs/EXTERNAL_CALL_MODULES.md`](EXTERNAL_CALL_MODULES.md) and [`AXIOMS.md`](AXIOMS.md). The Solidity importer's closed `YulMemoryDelegateCall` transport is the exception on the Denote side: it runs against an unknown callee (the byte-call adversary sees the pre-call world and may commit any world on success), so nothing about the delegate's code is assumed (a runtime target equal to the executing account with a configured self-dispatcher runs this contract's own entry points instead). `delegatecall`, in either form, additionally remains a dedicated proxy / upgradeability trust boundary; use `--trust-report` / `--deny-proxy-upgradeability` when those semantics must stay outside the selected verification envelope (issue [#1420](https://github.com/lfglabs-dev/verity/issues/1420)).

5. **Internal helper compositional proofs**: `Stmt.internalCall` / `Expr.internalCall` / `Stmt.internalCallAssign` execute in the fuel-based interpreter path. Helper-level summary reuse is now surfaced as a first-class proof interface: `SupportedSpecHelperProofs.helperCallSummarySound` delivers a helper's proved summary (from the shared `hProofs` catalog) at any call site of a selector-dispatched function, and the three call-shape corollaries `evalInternalCallObeysSummary` / `execInternalCallObeysSummary` / `execInternalCallAssignObeysSummary` land that summary's postcondition directly on the interpreter result for the expression, void-statement, and assigning-statement shapes respectively. The `verity_contract` user surface for these remains ordinary direct function-name calls; `internalCall` / `internalCallAssign` are the lower-level compilation-model constructors. Broader Layer 2 completeness work continues under [#1630](https://github.com/lfglabs-dev/verity/issues/1630), with the interface/boundary refactor in [#1633](https://github.com/lfglabs-dev/verity/pull/1633).

---

**Last Updated**: 2026-06-02
**Machine-readable artifact**: `artifacts/interpreter_feature_matrix.json`
