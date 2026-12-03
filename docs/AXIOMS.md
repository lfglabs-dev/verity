# Axioms in Verity

This file is the authoritative registry of axioms used by Verity proof code.

## Solidity import

`smoke.covered` and `smoke_step_credit` are ordinary theorems. The import
path adds no project axiom, `sorry`, or `native_decide`. `covered` is
`decide` on the whitelist. `smoke_step_credit` is `simp` plus `decide` on the
concrete packed read. Interpreter `#eval` checks are not theorems. The frontend that
builds the model from solc JSON remains a trust assumption; see
`TRUST_ASSUMPTIONS.md`.

The literal-zero custom-error guard refinement classifies only
`requireError (literal 0)` as terminal, retaining its argument expressions for
validation. `Verity/Core/Model/DenoteErrorGuard.lean` establishes metadata
consistency, exact existing Denote outcomes and no continuation, including
argument-evaluation and error-encoding failures. It adds no axiom or cryptographic
premise. These local lemmas do not prove the complete control-flow analysis or
source/compiler correspondence; statement execution and compiler lowering are
unchanged.

`EntryPointInvariants.lean` proves rollback and composition of per-entry-point
invariants over finite model-call sequences, including explicit environment
preparation. These theorems and the executable-model example in
`EntryPointInvariantChecks.lean` are included in `PrintAxioms.lean`; they add no
project axiom, `sorry`, or `native_decide`.

The experimental Solidity 0.7.6 scalar importer adds no theorem or project
axiom. Its generated `covered` certificates use the existing coverage check;
legacy semantics and source correspondence remain frontend trust assumptions.
Differential and mutation outcomes are execution evidence, not proofs of source
or deployed-bytecode equivalence.

## Policy

Axioms are exceptional. When an axiom exists, it must have:

1. Explicit documentation in this file.
2. Source comment marking it as an axiom and linking to this file.
3. CI checks that validate usage assumptions.
4. A clear elimination path, when practical.

CI itself is an operational trust boundary rather than a Lean axiom. External
GitHub Actions are full-SHA pinned and repository policy rejects mutable Action
references; see `TRUST_ASSUMPTIONS.md` under “CI execution and Action supply
chain.”

## Current Axioms

- Active axioms: 0

C5 step 3 (`ContractState.storageWords` over injective `StorageKey`) does
not add a keccak-injectivity axiom. Source lens laws use constructor
injectivity; Solidity slot derivation remains compiler-side. The G24 hop
namespace constructor `StorageKey.scoped` (#2440) likewise adds no axiom:
its hop lemmas are definitional or constructor case splits. The hashed
mapping-chain constructors `StorageKey.mapChain` / `transientMapChain`
(G2 residual) likewise add no axiom and make nested / struct mapping
separation a constructor fact.

C5 step 4 mapping-write preservation is restricted to finite accessed
footprints with explicit non-alias certificates. `CollisionFreeOn accessedPairs`
only covers ABI pairs in the supplied list; it is never assumed for every list.
`LayoutNonAliasOn fields accessed` covers cross-channel mapping separation and
reserved scalar slots included in `accessed`. Lone `writeSlot` still takes an
image-avoidance hypothesis. `writeAddrSlot` and `writeArray` add no axiom.
`FieldStorageKey` is a
constructor match on `FieldType` / `isTransient`; struct-member
slots add `wordOffset` via `mappingSlotLocation`. Compatibility
`aliasSlots` are extra compiler slots, not extra source keys.
bytes32-keyed maps use the same keccak preimage as uint256 keys
and do not add a `StorageKey` constructor. Remaining `MappingType.nested` pairs likewise add no constructor. Packed extract is a shift and
mask on that word, not a new axiom. Equality with `compiledPackedRead`
is a `width < 256` calculation. `FieldCoherence` adds no axiom:
it instantiates `MappingCoherent*` / `MappingCoherentOn*` at the
named field's derived slot. `encodeStorageAt` on an unoccupied
mapping slot is the same shadow, still under an explicit
non-occupation hypothesis. Lone `writeSlot` preservation of a
finite list is the same explicit slot inequality. Lone
`writeTransient` preservation adds no axiom: constructor
injectivity separates transient from persistent keys.
`FieldEncode` adds no axiom: `findResolvedFieldAtSlot` is derived
from no write-slot conflict plus constructor facts.
The all-keys relation (`MappingCoherentGlobal.MappingCoherentAllKeys`)
remains useful for initialization and mapping-free contracts such as
OwnedCounter. Aligned mapping writes conclude `MappingCoherentOnKeys`,
not global all-keys preservation. Distinct declared bases alone do not
establish distinct hash images. Dynamic-array element slots are **not** covered: the
source and Yul derivations diverge and the collapse returns `none` at
dynamic-array roots rather than claiming an equality — see the
`unsupported` row in `TRUST_ASSUMPTIONS.md` and
`docs/VERIFICATION_STATUS.md`.

FunctionSpec call denotation (`DenoteFunctionCalls`), ETH-valued
`externalCallBindTo`, `withPayableCallContext` crediting
`selfBalance`, and `MultiContract` add no axiom: callee behaviour
is an explicit `AdversaryModel` / `calleeStep` parameter, not an
assumed transition.

## Eliminated Axioms

### `solidityMappingSlot_injective` (removed in `#2663`; footprint-scoped certificates)

`solidityMappingSlot` (`Compiler/Proofs/MappingSlot.lean`) interprets
`keccak256(abi.encode(key, baseSlot))` through the kernel-computable Keccak
engine, and `solidityMappingSlot_lt_evmModulus` (`Compiler/Proofs/MappingSlot.lean`)
proves that every result is below `2^256`. The former global axiom asserting
injectivity over every in-range `(base, key)` pair below that modulus was
removed by `#2663`: a function into a `2^256`-element codomain cannot inject all
`2^512` in-range `(base, key)` pairs (`Fin (2^256) × Fin (2^256) → Fin (2^256)`).
This is a finite-domain cardinality fact, not a claim that a concrete hash
collision has been found or that deployed Solidity contracts are exploitable;
concrete Solidity safety remains the standard computational collision-resistance
assumption for the accessed keys.

The replacement scopes collision freedom and slot distinctness to the caller's
finite accessed footprint:
- `CollisionFreeOn` (`Compiler/Proofs/MappingSlot.lean`) is an explicit
  hypothesis over a caller-supplied finite list of accessed `(base, key)` pairs.
- `mappingSlot_pair_eq_of_collisionFreeOn` (`Compiler/Proofs/MappingSlot.lean`)
  derives pair equality only for pairs covered by that certificate.
- `LayoutNonAliasOn fields accessed`
  (`Compiler/Proofs/Storage/MappingCoherentAllKeys.lean`) and
  `StorageSlotNonAliasCertificate` (`Compiler/Proofs/MappingSlot.lean`) likewise
  scope layout separation and storage-slot distinctness to one finite location
  list (including both inner and outer ABI pairs for nested mappings, plus any
  reserved scalar slots).
- The constructive finite-domain explanation and finite-footprint pattern are
  recorded in `Th0rgal/lean-specs#1` (`06222a8b073b315c50c60808c3a7141508b9f27c`).

Concrete certificates may be discharged by kernel computation; symbolic theorems
carry them as explicit hypotheses. No theorem asserts collision freedom for
every finite footprint, and only `propext`, `Classical.choice`, and `Quot.sound`
(plus the explicitly allowlisted `native_decide` reduction origins documented
below under `Trusted Reduction and Codegen Surface (Non-Axiom)`) are permitted
by the population axiom gate (`scripts/VerityUnionAxioms.lean`,
`scripts/check_axioms.py`).

### 1. `solidityMappingSlot_lt_evmModulus` (eliminated)

**Former location**: `Compiler/Proofs/MappingSlot.lean:125`

**Former statement**:
```lean
axiom solidityMappingSlot_lt_evmModulus (baseSlot key : Nat) :
    solidityMappingSlot baseSlot key < Compiler.Constants.evmModulus
```

**How it was eliminated**:
1. `solidityMappingSlot` was redefined to use `KeccakEngine.keccak256` (kernel-computable)
   instead of `ffi.KEC` (opaque FFI).
2. `squeeze256_size` proves the output is always exactly 32 bytes.
3. `fromByteArrayBigEndian_lt_of_size` proves a ≤32-byte big-endian value is < 2^256.
4. The axiom became a theorem: `solidityMappingSlot_lt_evmModulus` is now proved,
   not assumed.

**Runtime performance**: An `@[implemented_by]` annotation optionally redirects to
the FFI version at runtime for speed, without affecting proof soundness.

### 2. Selector computation (eliminated earlier)

Function selector derivation (`bytes4(keccak256(signature))`) was previously
axiomatic. It is now kernel-computable via the vendored unrolled Keccak engine
in `Compiler/Keccak/` and `Compiler/Selectors.lean`.

### 3. Layer 2 body-simulation axiom (eliminated earlier)

The generic body-simulation axiom in Layer 2 was eliminated through explicit
proof work (issue #1618). `supported_function_correct` is now a real theorem.

### 4. Layer 3 dispatch bridge (eliminated earlier)

The dispatch bridge in Layer 3 was converted from a Lean axiom to an explicit
theorem hypothesis (in the former `Compiler/Proofs/YulGeneration/Preservation.lean`, since removed).

## Non-Axiom: Generic Native Layer 3 Body Hypothesis

The generic native EndToEnd theorem
`compile_preserves_native_evmYulLean_of_compile_ok_supported_generated_callDispatcher`
and its private `..._via_result` wrapper (`Compiler/Proofs/EndToEnd/Base.lean`)
introduce no Lean axiom, but retain the explicit theorem premise
`hUserBodyResult : NativeGeneratedSelectedUserBodyResultBridgeAtFuel irContract tx state observableSlots`.
Compilation derives syntactic closure and dispatcher lowering rather than this
semantic premise, and `Compiler/Proofs/EndToEnd/Base.lean` records that generic
native user-body simulation remains missing. Results are projected onto the
caller-selected finite `observableSlots : List Nat`, the semantic target is the
native Yul AST `EvmYul.Yul.callDispatcher` rather than EVM bytecode (`solc`
remains trusted), and the concrete SimpleStorage theorem
(`Compiler/Proofs/EndToEnd/SimpleStorage.lean`) discharges its body cases
separately without retaining `hUserBodyResult`.

## Trusted Reduction and Codegen Surface (Non-Axiom)

Verity currently has zero project-level Lean axioms, but some proofs and tests
intentionally rely on Lean mechanisms that sit outside ordinary kernel
elaboration:

- `native_decide` proofs depend on Lean's native code generation. Depending on
  the generated proof shape, `#print axioms` reports either the builtin
  `Lean.ofReduceBool` or a Lean 4.31 generated per-proof constant whose name has
  the form `…._native.native_decide.ax_<digits>`. Both forms rely on the native
  compiler trust boundary (`Lean.trustCompiler`); the generated constants are
  not Verity project axioms. They are acceptable for executable smoke tests,
  concrete bridge checks, and explicitly documented reduction witnesses, and
  are tracked as trusted reduction surface.
  Lean 4.31 exposes `String.startsWith_string_iff` and
  `String.startsWith_string_eq_false_iff`. The closed compatibility scratch-name
  facts in `Compiler/CompilationModel/ReservedScratchNames.lean` now use those
  lemmas and kernel `decide`; their former Lean 4.24 native-code trust boundary
  has been eliminated.
- `@[implemented_by ...]` may redirect runtime execution to a faster
  implementation (or isolate an elaborator-only `Meta.evalExpr` /
  `evalConstCheck` bridge in `Compiler/SolidityImport/Import.lean` and
  `Verity/Macro/Translate/Expr.lean` behind a `private opaque` `TermElabM` /
  `CommandElabM` signature so safe elaborator helpers emit no synthesized
  `.unsafe_impl_*` overrides). The proof term still sees the kernel-computable
  definition (and elaborator `opaque` bridges live in `TermElabM`/`CommandElabM`
  outside proof/specification terms), so this is a runtime/codegen trust
  boundary rather than a Lean axiom, enforced against the explicit allowlist in
  `scripts/AxiomAudit.lean` and `scripts/check_axioms.py`.
- `partial def` marks recursive executable helpers whose termination is not
  kernel-proved. These helpers are allowed in macro, codegen, reporting, and
  native-test infrastructure, and their presence is registry-gated.

CI runs `scripts/check_trust_surface_registry.py` to ensure these mechanisms and
all explicit ECM assumptions (`axioms := [...]`) remain documented when their
source footprint changes.

## Trusted Cryptographic Primitives (Non-Axiom)

### Kernel-computable selector Keccak-256

**Location**: `Compiler/Selectors.lean`, `Compiler/Keccak/*.lean`

**Role**:
Computes function selectors (`bytes4(keccak256(signature))`) inside Lean's
kernel using a vendored unrolled Keccak-256 engine. This is now a definitional
computation, not a Lean axiom.

**Soundness controls**:
- Fixed selector examples in `Compiler/Selectors.lean`.
- CI cross-checks selectors against `solc --hashes`.
- Selector fixture checks still run as defense in depth.

### Kernel-computable mapping-slot Keccak-256

**Location**: `Compiler/Proofs/MappingSlot.lean`, `Compiler/Keccak/*.lean`

**Role**:
Computes mapping storage slots as `keccak256(abi.encode(key, baseSlot))` using
the same kernel-computable Keccak engine. The output-length bound is proved
structurally via `Compiler/Keccak/SpongeProperties.lean`.

**What we trust**:
- The kernel Keccak implementation matches the EVM's keccak256 (CI cross-checked).
- Two different inputs won't hash to the same slot (standard cryptographic
  assumption — Solidity makes the same one).

**Soundness controls**:
- Mapping-slot abstraction boundary checks in CI.
- End-to-end regression suites that exercise mapping reads/writes.
- CI cross-checks kernel Keccak output against FFI Keccak output.

### Kernel-computable source-semantics `keccak256(offset, size)`

**Location**: `Compiler/Proofs/IRGeneration/SourceSemantics.lean`
(`keccakMemorySlice`, `memorySliceBytesBE`, and the `.keccak256` arms of
`evalExpr` / `evalExprWithHelpers`).

**Role**:
The executable source semantics evaluates `Expr.keccak256 offset size` by reading
the `RuntimeState` memory as 256-bit words at `offset, offset+32, …`,
concatenating them big-endian, truncating the result to `size` bytes, and hashing
with the in-tree `KeccakEngine.keccak256`. Previously this expression evaluated to
`none` (modeled as a revert), so any contract performing a native `keccak256` fell
outside the modeled fragment; it is now executably modeled.

**What we trust** (`keccak256_memory_slice_matches_evm`):
Verity's compiled output writes scratch memory in whole 32-byte words (`mstore`),
so reading whole words and truncating the big-endian concatenation to `size` bytes
reproduces the EVM's byte-addressed `keccak256(offset, size)` preimage exactly. The
`RuntimeState` memory is word-keyed, so sub-word / byte-granular aliasing is not
modeled; this is faithful for the word-aligned access shape Verity emits and is the
same assumption already surfaced in `--trust-report` for `Expr.keccak256`.

**Soundness controls**:
- Reuses the same kernel-computable `KeccakEngine.keccak256` that CI cross-checks
  against FFI/EVM keccak; no new hash implementation is introduced.
- `keccakMemorySlice` is an ordinary computable definition, not an axiom: it adds
  no `axiom`/`sorry` to the trust surface.

## EVMYulLean Runtime Semantics (Non-Axiom)

**Location**:
`Compiler/Proofs/YulGeneration/Backends/EvmYulLean*.lean`,
`lake-manifest.json`, `artifacts/evmyullean_fork_audit.json`

**Role**:
EVMYulLean is the authoritative Yul runtime target for the safe-body EndToEnd
retargeting path. This is not a Lean axiom: Verity proves the adapter, builtin
bridge, recursive target equality, safe-body closure, and public EndToEnd
wrappers in Lean, then trusts that the pinned EVMYulLean execution model matches
the EVM.

**What we trust**:
- The pinned `lfglabs-dev/EVMYulLean` fork matches the intended EVM/Yul
  semantics inherited from upstream `NethermindEth/EVMYulLean`.
- The audited fork delta remains non-semantic unless explicitly reviewed.

**Soundness controls**:
- `make check` validates the fork-audit artifact against `lake-manifest.json`.
- `make test-evmyullean-fork` rechecks the fork audit, checks the adapter
  report, rebuilds the native transition harness, the public EndToEnd
  EVMYulLean target, and the concrete `native_decide` bridge-equivalence
  tests.
- `.github/workflows/evmyullean-fork-conformance.yml` runs the conformance probe
  weekly; scheduled or manual failures fail the workflow and
  open or update a GitHub issue for drift triage.

## External Call Module (ECM) Assumptions

When your contract calls an external contract (like an ERC-20 token), Verity
can't prove that the *other* contract works correctly. Instead, it documents
the assumption: "we assume this address implements the expected interface."

These are **not** proof-system axioms — they are interface assumptions scoped
to contracts that use the module. The compiler lists all of them at compile
time in `--verbose` output. Use `--deny-unchecked-dependencies` to make
compilation fail if any assumption hasn't been reviewed.

### Caller-frame preservation theorems

Independently of the ECM interface assumptions above, the *EVM frame
condition* that an external `CALL` cannot mutate the caller's storage,
transient storage, or memory outside the declared output buffer is now a
**theorem** of `Verity.EVM.Frame`, no longer an assumption. The relevant
results are:

- `Verity.EVM.Frame.external_call_preserves_caller_storage`
- `Verity.EVM.Frame.external_call_preserves_caller_transient_storage`
- `Verity.EVM.Frame.external_call_preserves_caller_memory_outside_output_buffer`
- `Verity.EVM.Frame.external_call_preserves_caller_memory` (disjoint-region form)
- their iterated-CALL variants `Verity.EVM.Frame.external_calls_preserve_*`

The theorems quantify universally over `Verity.EVM.Frame.CalleeResult`,
which is the observational interface of any EVM callee program. Downstream
contract proofs can consume these theorems directly to discharge the EVM
frame condition without re-stating it.

The abstract memory model on which these theorems compose lives at
`Verity.EVM.MemoryModel`; the standard solc memory-layout schema and the
call-buffer-disjoint-from-heap theorem live at `Verity.EVM.Layout`.

### Standard Module Assumptions

| Module | Assumption | Meaning |
|--------|------------|---------|
| `ERC20.safeTransfer` | `erc20_transfer_interface` | Target implements ERC-20 `transfer(address,uint256)` |
| `ERC20.safeTransferFrom` | `erc20_transferFrom_interface` | Target implements ERC-20 `transferFrom(address,address,uint256)` |
| `ERC20.safeApprove` | `erc20_approve_interface` | Target implements ERC-20 `approve(address,uint256)` |
| `ERC20.solmateSafeTransfer` | `erc20_solmate_safe_transfer_interface` | Target implements ERC-20 `transfer(address,uint256)`; optional-return acceptance follows Solmate SafeTransferLib |
| `ERC20.solmateSafeTransferFrom` | `erc20_solmate_safe_transferFrom_interface` | Target implements ERC-20 `transferFrom(address,address,uint256)`; optional-return acceptance follows Solmate SafeTransferLib |
| `ERC20.legacyStringSafeTransfer` | `erc20_legacy_string_safe_transfer_interface` | Target implements ERC-20 `transfer(address,uint256)`; uses legacy string `Error("...")` reverts + extcodesize check (Morpho-style) |
| `ERC20.legacyStringSafeTransferFrom` | `erc20_legacy_string_safe_transferFrom_interface` | Target implements ERC-20 `transferFrom(address,address,uint256)`; uses legacy string `Error("...")` reverts + extcodesize check (Morpho-style) |
| `ERC20.balanceOf` | `erc20_balanceOf_interface` | Target implements `balanceOf(address)` and returns a `uint256` |
| `ERC20.allowance` | `erc20_allowance_interface` | Target implements `allowance(address,address)` and returns a `uint256` |
| `ERC20.totalSupply` | `erc20_totalSupply_interface` | Target implements `totalSupply()` and returns a `uint256` |
| `ERC4626.previewDeposit` | `erc4626_previewDeposit_interface` | Target implements `previewDeposit(uint256)` and returns a `uint256` |
| `ERC4626.previewMint` | `erc4626_previewMint_interface` | Target implements `previewMint(uint256)` and returns a `uint256` |
| `ERC4626.previewWithdraw` | `erc4626_previewWithdraw_interface` | Target implements `previewWithdraw(uint256)` and returns a `uint256` |
| `ERC4626.previewRedeem` | `erc4626_previewRedeem_interface` | Target implements `previewRedeem(uint256)` and returns a `uint256` |
| `ERC4626.convertToAssets` | `erc4626_convertToAssets_interface` | Target implements `convertToAssets(uint256)` and returns a `uint256` |
| `ERC4626.convertToShares` | `erc4626_convertToShares_interface` | Target implements `convertToShares(uint256)` and returns a `uint256` |
| `ERC4626.totalAssets` | `erc4626_totalAssets_interface` | Target implements `totalAssets()` and returns a `uint256` |
| `ERC4626.asset` | `erc4626_asset_interface` | Target implements `asset()` and returns an `address` |
| `ERC4626.maxDeposit` | `erc4626_maxDeposit_interface` | Target implements `maxDeposit(address)` and returns a `uint256` |
| `ERC4626.maxMint` | `erc4626_maxMint_interface` | Target implements `maxMint(address)` and returns a `uint256` |
| `ERC4626.maxWithdraw` | `erc4626_maxWithdraw_interface` | Target implements `maxWithdraw(address)` and returns a `uint256` |
| `ERC4626.maxRedeem` | `erc4626_maxRedeem_interface` | Target implements `maxRedeem(address)` and returns a `uint256` |
| `ERC4626.deposit` | `erc4626_deposit_interface` | Target implements `deposit(uint256,address)` and returns a `uint256` |
| `Oracle.oracleReadUint256` | `oracle_read_uint256_interface` | Target implements the selected oracle read interface and returns a `uint256` |
| `Precompiles.ecrecover` | `evm_ecrecover_precompile` | EVM precompile at address 0x01 behaves per Yellow Paper |
| `Precompiles.sha256Memory` / `Precompiles.sha256` | `evm_sha256_precompile` | EVM precompile at address 0x02 behaves per Yellow Paper |
| `Precompiles.bn256Add` | `evm_bn256_add_precompile` | EVM precompile at address 0x06 behaves per EIP-196 (BN254 point addition) |
| `Precompiles.bn256ScalarMul` | `evm_bn256_scalar_mul_precompile` | EVM precompile at address 0x07 behaves per EIP-196 (BN254 scalar multiplication) |
| `Precompiles.bn256Pairing` | `evm_bn256_pairing_precompile` | EVM precompile at address 0x08 behaves per EIP-197 (BN254 optimal-Ate pairing) |
| `Callbacks.callback` | `callback_target_interface` | Callback target processes ABI-encoded arguments correctly |
| `Calls.withReturn` / `Calls.withReturnsModule` / `Calls.noReturn` | `external_call_abi_interface` | Target contract function matches declared selector and ABI (`Calls.noReturn` enforces `extcodesize(target) > 0` with an empty revert before the call; `Calls.withReturn` and `Calls.withReturnsModule` enforce canonical `solc` 0.8 ABI-v2 `ReturnWordCheck` validation with an empty revert on malformed narrow return words) |
| `Calls.abiCallModule` | `external_call_abi_interface` | Target contract function matches declared selector and ABI (`extcodesize(target) > 0` enforced before void calls; `ReturnWordCheck` enforced on narrow static word returns); the head/tail calldata it sends equals the executable plane's journaled `Contracts.abiCallBytes` (checked against Solidity by `test/InterfaceBytesCallSmoke.t.sol`, not proved) |
| `Calls.callWithValue` / `Calls.callWithValueBytes` | `generic_call_with_value_interface` | Target accepts caller-provided calldata and ETH value; failures bubble returndata |
| `Calls.bubblingValueCall` / `Calls.bubblingValueCallNoOutput` | `generic_low_level_value_call_interface` | Generic low-level `call` mechanics are emitted; calldata and successful returndata meaning remain package assumptions |
| `Calls.selfDelegateMulticallBytes` | `self_delegate_multicall_bytes_revert_bubbling` | Trusted ECM boundary for Solidity-style `multicall(bytes[])`: generated Yul is audited to reject malformed/wrapping offsets, self-`delegatecall` each calldata payload, and bubble revert returndata exactly; full non-empty multicall semantics remain assumed. First-class `denoteSelfDelegateCalls` is a separate Lean denotation (no new axiom). |
| `Hashing.abiEncodeStaticWords` | `keccak256_memory_slice_matches_evm`, `abi_standard_static_word_layout` | Static ABI words are laid out contiguously before Keccak |
| `Hashing.abiEncodePackedWords` / `Hashing.abiEncodePacked` | `keccak256_memory_slice_matches_evm`, `abi_packed_static_word_layout` | Static packed words are laid out contiguously before Keccak |
| `Hashing.abiEncodeStaticArray` | `keccak256_memory_slice_matches_evm`, `abi_standard_dynamic_array_static_element_layout` | Single dynamic-array ABI encoding with static-width elements is laid out before Keccak |
| `Hashing.abiEncodePackedStaticSegments` | `keccak256_memory_slice_matches_evm`, `abi_packed_static_segment_layout` | Static packed byte-width segments are laid out before Keccak |
| `Hashing.eip712Digest` | `keccak256_memory_slice_matches_evm` | Keccak/EVM equivalence only: the preimage layout `0x1901 || domainSeparator || structHash` is proved by `Compiler.Proofs.Eip712DigestLayout.eip712Digest_preimage_layout` (bytes: `slice_eip712LayoutMemory`; Keccak input: `abstractKeccakMemorySlice_eip712`) |
| `Hashing.sha256PackedWords` / `Hashing.sha256Packed` | `evm_sha256_precompile`, `abi_packed_static_word_layout` | Static packed words are laid out before SHA-256 precompile call |
| `Hashing.sha256PackedStaticSegments` | `evm_sha256_precompile`, `abi_packed_static_segment_layout` | Static packed byte-width segments are laid out before SHA-256 precompile call |

### Test-Only ECM Assumptions

| Fixture | Assumption | Meaning |
|---------|------------|---------|
| `Compiler.CompileDriverTest` | `test_call_interface` | Synthetic compile-driver fixture for ECM trust reporting |
| `Compiler.CompileDriverTest` | `ctor_hook_interface` | Synthetic constructor fixture for ECM trust reporting |

### Third-Party Module Assumptions

Third-party ECMs (external Lean packages) document their assumptions in their own
`AXIOMS.md`. All assumptions — standard and third-party — are listed at compile
time. See `docs/EXTERNAL_CALL_MODULES.md` for details.

**Risk**: Low. These are interface assumptions (not proof-system extensions)
scoped to contracts that use the module.

## Non-Axiom: Arithmetic

All 25 pure EVM arithmetic builtins have universal bridge equivalence lemmas
(all 25 fully proven).
The proofs show that Verity's arithmetic matches EVM arithmetic (wrapping at
2^256) for *all* possible inputs, not just test cases. The EVMYulLean bridge
currently has universal equivalence lemmas for 25 of them (`add`, `sub`, `mul`,
`div`, `mod`, `addmod`, `mulmod`, `exp`, `sdiv`, `smod`, `lt`, `gt`, `slt`, `sgt`, `eq`, `iszero`, `and`, `or`,
`xor`, `not`, `shl`, `shr`, `sar`, `signextend`, `byte`),
with no remaining pure builtins relying only on concrete bridge checks.

Additionally, 8 higher-level expression operators have proven compilation
correctness in the `ExprCompileCore` fragment: `min`, `max`, `ceilDiv`, `ite`
(conditional), `wMulDown`, `wDivUp`, `mulDivDown`, and `mulDivUp`. See
[`docs/ARITHMETIC_PROFILE.md`](ARITHMETIC_PROFILE.md) for the full
specification.

The structured checked-arithmetic panic migration adds **no project-level
axiom**. The closed `Verity.Core.PanicCode` type maps `.arithmeticOverflow` to
`0x11` and `.divisionByZero` to `0x12`; unsigned checked arithmetic carries those
constructors through `Stmt.panic` and typed IR before converting explicitly at
canonical `Panic(uint256)` payload lowering. General runtime panic expressions
and generated `0x21` enum guards remain on the raw `Stmt.panicCode Expr`
compatibility path. The abstract IR memory/revert result has the general theorem
`Compiler.Proofs.IRGeneration.execIRStmts_solidityPanicPayload` in `PanicPayloadIR`
and typed specializations for both constructors. That result does not observe
the returned bytes. The byte-level theorem
`Compiler.Proofs.YulGeneration.observePanicPayloadBytes_solidityPanicPayload`
and its `_size` companion in `PanicPayloadBytes` prove the emitted AST returns
the exact 36-byte payload. They use
`Compiler.Proofs.YulGeneration.Backends.Panic.machineState_panicPayload_bytes`
to establish the byte-addressed memory and revert result for arbitrary initial
memory. These proofs use kernel-checked reduction, add no project-level axiom,
and do not use `native_decide`. They cover the local panic sequence, not a
whole-contract or solc-bytecode preservation theorem.
The checked-arithmetic rewrite admits only numeric-literal and variable-reference
operands; this executable safety check adds no axiom or preservation theorem.
ECM output is automatically eligible under that operand check and exact-pattern
matching, provided each emitted section has all six canonical helper definitions
without duplicate or shadowing bindings. Explicit unsafe-Yul stays opaque;
malformed markers disable rewriting and reserved ECM marker text forces opacity.
The ECM wrapper's bridge-support lemma is kernel-checked but establishes only
syntactic support, not semantic preservation of the optimizer. No ECM opt-in or
additional project axiom is introduced.
The `compiler-regressions` CI job explicitly builds `Compiler.PanicCodeRegressionTest`;
its required workflow step is enforced by the synchronized specification. This
adds regression enforcement, not a new axiom or semantic-preservation proof.
The macro-shape and post-codegen rewrite regression tests use `native_decide`;
that mechanism is reported in `artifacts/trust_surface_report.json` under the
documented native-code trust boundary above and does not change the active
axiom set. Unsafe-Yul fragments are marked as optimizer-opaque at the lowering
boundary, so this provenance guard also introduces no axiom. There are no
active custom Lean axioms.

## Consumer Intrinsic Obligations (from verity_intrinsic)

Intrinsics do not add project-level Verity axioms. Each `verity_intrinsic`
declaration names a consumer-owned obligation in its `obligation [...]` clause
and records that obligation next to the generated consumer semantic wrapper.
While that obligation is `assumed`, the consumer repository must document it in
its own `AXIOMS.md` or equivalent trust-boundary document.

For example, a Tamago CLZ intrinsic should document the consumer-side
`clz_matches_eip7939` assumption: the Lean `semantics` function used by Tamago
proofs matches the EIP-7939 opcode emitted as `verbatim_1i_1o(hex"1e", x)` on
chains that support Osaka-or-later execution semantics.

These obligations are outside this registry because they are not axioms in the
Verity project. Future consumer trust reports should surface them
machine-readably; until that integration exists, review them by grepping
consumer code for `verity_intrinsic`.

The Verity-side proof module `Compiler.Proofs.IRGeneration.IntrinsicProofs`
proves only compiler-owned plumbing around the generic intrinsic path:
argument scope accounting, verbatim/builtin lowering shape, fork-order facts,
arity rejection, and the fail-closed `min_fork` predicate used by the compiler
fork gate. It adds no axiom asserting that any emitted opcode implements the
declared consumer semantics. The current end-to-end proven fragment remains
fail-closed over intrinsics: `SupportedSpec` and helper-aware source semantics
classify `Expr.intrinsic` as unsupported/unmodeled until an opcode semantics
proof exists.

## Trust Summary

- Active project-level axioms: 0
- Production blockers from project-level axioms: 0
- Consumer intrinsic obligations: owned and documented by consumer packages
- Enforcement: `scripts/check_axioms.py` ensures this file tracks exact source locations.
- All internal compiler functions are proven to terminate (no axioms involved).
- The macro front-end and typed-IR pipeline do not use any
  axioms. The typed-IR compiler has zero `sorry`.

## Maintenance Rule

Any commit that adds, removes, renames, or moves a project-level axiom must
update this file in the same commit. Any commit that changes intrinsic trust
semantics must update this file and [TRUST_ASSUMPTIONS.md](TRUST_ASSUMPTIONS.md).

If this file is stale, trust analysis is stale.

**Last Updated**: 2026-11 (zero project axioms; footprint-scoped mapping-slot certificates and native Layer 3 body hypothesis boundary)

The bounded-loop invariant rule and its concrete storage/panic checks in
`Compiler/SolidityImport/LoopInvariants.lean` and
`Contracts/SolidityImportSmoke/LoopInvariantChecks.lean` are included in the
generated axiom inventory. They introduce no project axioms.
