# External Call Modules (ECM)

External Call Modules are Verity's extension mechanism for external call patterns.
They replace the former hardcoded `Stmt` variants (`safeTransfer`, `callback`,
`ecrecover`, etc.) with a single generic `Stmt.ecm` variant backed by typed,
auditable Lean structures.

## Motivation

Verity's EDSL deliberately restricts raw external calls for safety. Every call
pattern must be explicitly known to the compiler. Before ECMs, adding a new
pattern (e.g., `safeApprove`, `permit`, Uniswap swaps) required modifying the
core `Stmt` inductive type and updating pattern matches across 11+ functions.

ECMs decouple call patterns from the compiler core. Standard patterns ship
in-tree under `Compiler/Modules/`. Third parties can publish their own as
separate Lean packages.

## Architecture

```
ExternalCallModule (Compiler/ECM.lean)
  ├── name : String
  ├── numArgs : Nat
  ├── resultVars : List String
  ├── writesState : Bool
  ├── readsState : Bool
  ├── compile : CompilationContext → List YulExpr → Except String (List YulStmt)
  ├── axioms : List String
  ├── proofStatus : proved | assumed | unchecked
  ├── targetArg : Option Nat := none
  ├── valueArg : Option Nat := none
  ├── failurePayload : Option RevertPayload := none
  ├── fixedTarget : Option Nat := none
  └── onFailure : revert | bindZero := revert

Stmt.ecm (mod : ExternalCallModule) (args : List Expr)
```

`failurePayload` says what the compiled Yul reverts with when the call fails.
`none` (the default) means the module bubbles the callee's returndata
(`returndatacopy` then `revert`); `some p` means it reverts with its own payload
`p`. The precompile modules set `some .empty` (`revert(0, 0)`), and the legacy
string ERC-20 modules set their `Error(string)`. The executable EDSL reverts a
failed call with `Contracts.ecmFailedPayload` and an unfunded one with
`Contracts.ecmUnfundedPayload`. An unfunded value call fails on the EVM with
empty returndata, so a bubbling module reverts with no bytes
(`test/EcmFailurePayloadSmoke.t.sol`).

`onFailure` says what the compiled Yul does when the callee fails: `.revert`
(the default), or `.bindZero` for the modules that bind a success flag and
continue (`YulMemoryCall` with and without `static`, `YulMemoryValueCall`,
`YulMemoryDelegateCall`, and the canonical try and low-level modules).

A contract that declares `strict_calls` (on the line after `where`) swallows no
callee failure: compilation (`validateStrictCalls`) rejects any `.ecm` module
with `onFailure = .bindZero`, and any low-level `call`, `staticcall` or
`delegatecall` whose success flag goes unchecked, naming the function and the
construct. A low-level call is checked when it is the whole value of a `let`
whose next statement branches on that local, which is how `tryCall … catch`
lowers. `tryExternalCallBind` stays allowed too: its source handles the failure
explicitly. A contract is strict when it or any `is`
ancestor declares it (`Contracts/Smoke/StrictCallsSmoke.lean`).

`fixedTarget` is the callee when the compiled Yul calls a constant address
rather than an argument: the precompile modules set their precompile address
(`1` for ecrecover and eip712Ecrecover, `2` for the sha256 modules, `6`, `7`,
`8` for bn256 add, scalar multiplication and pairing). The EDSL
(`Contracts.ecmTargetWord`) and Denote (`ExternalCallModule.callTarget`) record
it as `CallSite.target` when `targetArg = none`, so an adversary sees the
address the compiled code calls; without either, the target is 0.

Every name in `resultVars` must be bound by a top-level `let` in the Yul that
`compile` returns: the caller emits nothing for it, and a `let` inside a
`block` goes out of scope at the closing brace. The compiler checks this
before code generation (`firstEcmUnboundResultVar`).

## Foreign Link Modes

Foreign dependencies must declare whether they are a deployed boundary or code
that becomes part of the generated artifact. Verity records this on every
`linked_externals` declaration and surfaces it in trust and assumption reports:

| Mode | Syntax | Use case | Artifact meaning |
|------|--------|----------|------------------|
| External ABI boundary | `linked_as := external` | Permit2, routers, verifier contracts, oracles | The dependency remains a real call boundary; adapters must preserve ABI return decoding and returndata bubbling. |
| Object-linked Yul | `linked_as := internal_yul` or `linked_as := object_linked` | Poseidon-style deterministic helpers and imported Yul libraries | Matching helper functions are injected into the runtime artifact from `--link` libraries, and into the creation code when it calls them. |
| Inline helper | `linked_as := inline` | Small pure helper bodies that a frontend/backend may inline | The helper remains visible as a foreign surface while the implementation is expected to be included at compile time. |
| Compiler runtime | `linked_as := compiler_runtime` | ABI/runtime helpers owned by the Verity compiler | The helper is part of the compiler-owned runtime surface, not a protocol deployment boundary. |

Omitting `linked_as` preserves the historical behavior and is equivalent to
`linked_as := internal_yul`.

Contracts compiled through the driver also emit one Yul comment per linked
external, for example `verity linked external PoseidonT3_hash
linkMode=objectLinked`, so the generated artifact carries the same mode
metadata as the trust reports. A dependency declared `linked_as := external`
must be lowered through an ABI-call ECM such as `Calls.withReturn`; raw
`externalCall` / `externalCallBind` helper lowering is rejected for that mode.

Source-level typed interfaces provide a higher-level wrapper over this same ECM
path:

```lean
interfaces
  interface IERC20 where
    function balanceOf(Address) view returns (Uint256)
  end

function readBalance (token : IERC20, owner : Address) : Uint256 := do
  let bal ← token.balanceOf owner
  return bal
```

The interface-typed parameter is ABI-encoded as `Address`. A bound `view` dot
call with one static ABI-word return emits
`Compiler.Modules.Oracle.typedReadWordSummaryModule`, which lowers to
`staticcall` and records a source-shaped oracle summary name such as
`IERC20.balanceOf` plus the exact ABI selector in trust reports. Non-`view`
single-return calls continue to use `Compiler.Modules.Calls.withReturnModule`
and select `call`. Interface methods with no `returns` clause lower to
`Compiler.Modules.Calls.noReturnModule` in statement position (`call` for
non-`view` methods, `staticcall` for `view` methods): before the call it checks
`iszero(extcodesize(target))` and reverts with empty data (`revert(0, 0)`),
matching `solc` 0.8 high-level void calls so a code-less target (EOA or
undeployed address) cannot silently succeed and commit post-call state (#3015).
Tuple
destructuring binds (`let (a, b) ← s.m x`) over static single-word returns use
`Compiler.Modules.Oracle.typedReadWordsSummaryModule` for `view` methods and
`Compiler.Modules.Calls.withReturnsModule` (ABI `call`, several return words)
for state-changing methods. For every static single-word return leaf (including
discarded `_` tuple slots), `withReturnModule`, `withReturnsModule`,
`abiCallModule` (`.words`), `typedReadWordSummaryModule`, and
`typedReadWordsSummaryModule` enforce canonical `solc` 0.8 ABI-v2 validation
(`Compiler.Modules.Calls.ReturnWordCheck`) and revert with empty data
(`revert(0, 0)`) when a narrow return word (`Bool`, `Address`, `uint8`/`uint16`/`uintN`,
`intN`, `bytesN`, `enum`, or a narrow `newtype`) is malformed (#3016).
Full-width `uint256`, `int256`, and `bytes32` return words remain unchecked.
An `enum` return word must be below the enum's member count (`lt(word, n)`, as
`solc`'s `validator_revert_t_enum`), which is why enum-valued typed-interface
returns are now admitted.
Interface parameter lists are type-only.

Typed-interface parameters are static ABI values (single words such as
`Uint256`, `Int256`, `Uint8`, `Uint16`, `Address`, `Bytes32`, `Bool`, newtypes
over those values, and static tuples / fixed arrays of them), or `Bytes`.

A method taking `Bytes`, or returning `(Bool, Bytes)` (as Safe's
`execTransactionFromModuleReturnData`), is an ABI-frame call: it lowers to
`Compiler.Modules.Calls.abiCallModule`, which encodes the arguments with
Solidity's head/tail layout (a `Bytes` head is its tail offset; a tail is the
length word, the data, and zero padding to 32 bytes). Its other parameters must
be single words. A `Bytes` argument is a `Bytes` parameter of the calling
function, forwarded unchanged, `emptyBytes` (Solidity's `""`: a zero length
word, no data), or a payload built in place, `abiEncodeCall <selector> [items]`
(Solidity's `abi.encodeWithSelector(selector, items...)`), whose items are
single-word values, `Bytes` parameters or `emptyBytes`. The selector is a
numeric literal or a contract constant (`Uint256` holding it, or `Bytes32`
holding it left-aligned) whose body is a numeric literal. `let (ok, ret) ← safe.exec…` binds the flag and a
memory copy of the returned bytes, validated with solc's checks (at least two
head words, a flag in `{0, 1}`, an offset and a length below `2^64` that fit in
the returndata; otherwise `revert(0, 0)`); `ret` is read with `bytesLength ret`,
`bytesWord ret k` (the big-endian word at byte `32 * k`, zero past the end, `k` a
literal) and `revertBytes ret` (revert with exactly those bytes,
`Compiler.Modules.Calls.revertMemoryBytesModule`). A failed call bubbles its
revert data exactly; when a method declares no return values (`AbiCallReturnShape.words []`),
`abiCallModule` likewise reverts with empty data before the call when
`iszero(extcodesize(target))` (#3015). `view` ABI-frame methods use `staticcall` through the same
module, not the oracle summary. In the executable plane the call journals
`Contracts.abiCallBytes selector args`, the same bytes, and the adversary
answers it (`Contracts.externalCallAbiTo`, `Contracts.externalCallAbiBoolBytesTo`;
at `arity = 0`, `Contracts.externalCallAbiTo` mirrors `Contracts.externalCallEffectWordsTo` /
`Contracts.externalStaticCallEffectWordsTo` by reverting with `.empty` before the call when
`state.codeSize target.toNat = 0`;
returndata stays word-granular there, and `revertBytes` reverts with exactly
the returned bytes, `.raw`, as the compiled `revert(offset, length)` does).
`test/InterfaceBytesCallSmoke.t.sol` checks the compiled calldata against
Solidity's `abi.encodeCall` / `abi.encodeWithSelector`.

Other dynamic or composite parameter shapes (`String`, arrays, structs, a static
composite next to `Bytes`), and other dynamic returns, are rejected at
elaboration time (#1982).

When the compiler encounters `Stmt.ecm mod args`, it:

1. Validates argument count matches `mod.numArgs`
2. Checks `mod.writesState`/`mod.readsState` against function mutability
3. Validates result variable scoping (no shadowing, no redeclaration)
4. Compiles each `Expr` argument to `YulExpr`
5. Calls `mod.compile ctx compiledArgs` to get `List YulStmt`
6. Injects the result

## Using ECMs in Contract Specs

```lean
import Compiler.Modules.ERC20
import Compiler.Modules.Precompiles

def vaultSpec : CompilationModel := {
  name := "Vault"
  fields := [{ name := "token", ty := .uint256 }]
  functions := [{
    name := "withdraw"
    params := [⟨"to", .address⟩, ⟨"amount", .uint256⟩]
    body := [
      Modules.ERC20.safeTransfer
        (Expr.storage "token")
        (Expr.param "to")
        (Expr.param "amount"),
      Stmt.stop
    ]
  }]
}
```

## Standard Modules

Standard modules ship in `Compiler/Modules/`:

| Module | Function | What it does | Axioms |
|--------|----------|--------------|--------|
| `ERC20.safeTransfer` | `transfer(to, amount)` | ERC-20 transfer with optional-bool-return handling: accepts exactly `true` or no returndata from a contract address | `erc20_transfer_interface` |
| `ERC20.safeTransferFrom` | `transferFrom(from, to, amount)` | ERC-20 transferFrom with optional-bool-return handling: accepts exactly `true` or no returndata from a contract address | `erc20_transferFrom_interface` |
| `ERC20.safeApprove` | `approve(spender, amount)` | ERC-20 approve with optional-bool-return handling: accepts exactly `true` or no returndata from a contract address | `erc20_approve_interface` |
| `ERC20.solmateSafeTransfer` | `transfer(to, amount)` | Solmate SafeTransferLib semantics: accepts no returndata or first returned word equal to `true` when `returndatasize() > 31` | `erc20_solmate_safe_transfer_interface` |
| `ERC20.solmateSafeTransferFrom` | `transferFrom(from, to, amount)` | Solmate SafeTransferLib semantics: accepts no returndata or first returned word equal to `true` when `returndatasize() > 31` | `erc20_solmate_safe_transferFrom_interface` |
| `Hashing.abiEncodeStaticWords` | Static-word `abi.encode` Keccak | Writes full 32-byte ABI words contiguously at the Solidity free-memory pointer and binds `keccak256(ptr, wordCount * 32)` | `keccak256_memory_slice_matches_evm`, `abi_standard_static_word_layout` |
| `Hashing.abiEncodePackedWords` / `Hashing.abiEncodePacked` | Static-word packed Keccak | Writes 32-byte words contiguously at the Solidity free-memory pointer and binds `keccak256(ptr, wordCount * 32)` | `keccak256_memory_slice_matches_evm`, `abi_packed_static_word_layout` |
| `Hashing.abiEncodeStaticArray` | Standard dynamic-array Keccak | Writes ABI head offset, binds array length once, writes contiguous fixed-width static elements, and hashes the ABI frame | `keccak256_memory_slice_matches_evm`, `abi_standard_dynamic_array_static_element_layout` |
| `Hashing.sha256PackedWords` / `Hashing.sha256Packed` | Static-word packed SHA-256 | Writes 32-byte words contiguously, calls precompile 0x02, and binds digest word | `evm_sha256_precompile`, `abi_packed_static_word_layout` |
| `Hashing.abiEncodePackedStaticSegments` | Static byte-width packed Keccak | Writes 1- to 32-byte static segments at byte-precise offsets from the Solidity free-memory pointer and binds `keccak256(ptr, totalBytes)` | `keccak256_memory_slice_matches_evm`, `abi_packed_static_segment_layout` |
| `Hashing.sha256PackedStaticSegments` | Static byte-width packed SHA-256 | Writes 1- to 32-byte static segments, calls precompile 0x02 over the exact byte length, and binds digest word | `evm_sha256_precompile`, `abi_packed_static_segment_layout` |
| `Hashing.eip712Digest` | EIP-712 digest | Writes `hex"1901"`, `domainSeparator`, and `structHash` to a 66-byte preimage and binds `keccak256(preimage)`; the layout is proved by `Compiler.Proofs.Eip712DigestLayout.eip712Digest_preimage_layout` | `keccak256_memory_slice_matches_evm` |
| `Precompiles.ecrecover` | Precompile 0x01 | ECDSA recovery, binds result address | `evm_ecrecover_precompile` |
| `Precompiles.sha256Memory` / `Precompiles.sha256` | Precompile 0x02 | SHA-256 over an existing memory slice, binds digest word | `evm_sha256_precompile` |
| `Precompiles.bn256Add` | Precompile 0x06 (EIP-196) | BN254 (alt_bn128) point addition; binds two output coordinate words and reverts on precompile failure | `evm_bn256_add_precompile` |
| `Precompiles.bn256ScalarMul` | Precompile 0x07 (EIP-196) | BN254 scalar multiplication; binds two output coordinate words and reverts on precompile failure | `evm_bn256_scalar_mul_precompile` |
| `Precompiles.bn256Pairing` | Precompile 0x08 (EIP-197) | BN254 optimal-Ate pairing check over a caller-supplied input region; binds the single 32-byte boolean word | `evm_bn256_pairing_precompile` |
| `Callbacks.callback` | Parameterized | ABI-encode selector + static args + bytes, call target | `callback_target_interface` |
| `Calls.withReturn` | Parameterized | Generic call/staticcall with single static ABI-word return (`returndatasize >= 32`) and optional canonical narrow-type `ReturnWordCheck` (`revert(0, 0)` on malformed word) | `external_call_abi_interface` |
| `Calls.withReturnsModule` | Parameterized | Generic call/staticcall binding several static ABI return words (`returndatasize >= 32 * n`) with per-word canonical narrow-type `ReturnWordCheck` (`revert(0, 0)` on malformed word) | `external_call_abi_interface` |
| `Calls.noReturn` / `Calls.noReturnModule` | Parameterized | Void typed-interface call/staticcall: checks `extcodesize(target) > 0` (empty revert when zero), ABI-encodes selector + static args, bubbles revert returndata on failure, ignores successful returndata | `external_call_abi_interface` |
| `Calls.abiCallModule` | Typed-interface ABI-frame call | Head/tail ABI encoding with `bytes` arguments (forwarded parameters or `abi.encodeWithSelector` payloads), pre-call `extcodesize(target) > 0` check on empty returns, call/staticcall, exact revert bubbling, validated static word returns (`ReturnWordCheck`) or a validated `(bool, bytes)` return | `external_call_abi_interface` |
| `Calls.revertMemoryBytesModule` | `revertBytes` | `revert(offset, length)` of the bytes of an ABI-frame `(bool, bytes)` return | none |
| `Oracle.typedReadWordSummary` | Typed-interface `view` read | ABI-encode selector + static args, `staticcall` target, bind one static ABI-word return with optional canonical narrow-type `ReturnWordCheck`, and surface the source-shaped summary name and selector | `oracle_summary:<Interface.method>` (`oracle_summary:{summaryName}` in the module template) |
| `Oracle.oracleReadUint256` | Legacy generic oracle read | ABI-encode selector + static args, `staticcall` target, bind one uint256 return | `oracle_read_uint256_interface` |
| `Calls.callWithValue` | Parameterized | Generic `call{value:v}` over an already prepared calldata slice, with revert bubbling | `generic_call_with_value_interface` |
| `Calls.callWithValueBytes` | Parameterized | Generic `call{value:v}` over a `bytes` parameter, with revert bubbling | `generic_call_with_value_interface` |
| `Calls.bubblingValueCall` / `Calls.bubblingValueCallNoOutput` | `call{value: v}(data)` shape | Generic low-level value call over caller-provided memory slices; bubbles exact revert returndata on failure | `generic_low_level_value_call_interface` |
| `Calls.selfDelegateMulticallBytes` | Parameterized | Self-delegatecall `multicall(bytes[])`; checks each bytes-array element offset, copies payload calldata, delegatecalls `address()`, and bubbles exact revert returndata | `self_delegate_multicall_bytes_revert_bubbling` |
| `Create2SSTORE2.create2Deploy` | Parameterized | `create2(value, offset, size, salt)` over caller-prepared initcode | `create2_initcode_layout`, `create2_address_derivation` |
| `Create2SSTORE2.sstore2ReadCode` | Parameterized | `extcodecopy(pointer, dest, codeOffset, size)` for code-as-data reads | `sstore2_pointer_code_layout` |

See `Compiler/Modules/README.md` for the full checklist on adding new standard modules.

### Generic `callWithValue` Adapters

`Calls.callWithValue target value inOffset inSize` is the low-level adapter
escape hatch for patterns such as arbitrary DeFi routers: the caller prepares
calldata in memory, the ECM emits `call(gas(), target, value, inOffset, inSize,
0, 0)`, and failures bubble returndata. Successful returndata is intentionally
ignored; wrappers that need typed return decoding should build a narrower ECM.
`Calls.callWithValueBytes target value "data"` is the higher-level
`(target, value, data)` wrapper: it copies the named `Bytes` parameter payload
to memory offset 0 and then emits `call(gas(), target, value, 0, data_length,
0, 0)`. Trust reports surface raw slice calls as `callWithValue` and bytes
wrapper calls as `callWithValueBytes` so audit manifests can distinguish which
adapter surface a contract used.

### Generic Value Calls

`Compiler.Modules.Calls.bubblingValueCall` is the standard Verity-core surface
for Solidity-style arbitrary low-level calls:

```lean
Compiler.Modules.Calls.bubblingValueCall
  (Expr.param "target")
  (Expr.param "ethValue")
  (Expr.param "inputOffset")
  (Expr.param "inputSize")
  (Expr.param "outputOffset")
  (Expr.param "outputSize")
```

It lowers to `call(gas(), target, ethValue, inputOffset, inputSize,
outputOffset, outputSize)`. On failure, it copies `returndatasize()` bytes from
offset zero into memory offset zero and reverts with that exact payload. The
module is marked state-writing and state-reading, so normal mutability and CEI
checks still apply; in particular, it is rejected from `view` / `pure`
entrypoints rather than being treated as a read-only interface.

This module models only generic EVM call mechanics. The meaning of the calldata,
the callee's behavior, and protocol-specific postconditions remain assumptions
of the package that uses the call.

For adapter/router calls that intentionally ignore successful returndata, use
`Compiler.Modules.Calls.bubblingValueCallNoOutput target value inputOffset
inputSize`. It is backed by the four-argument
`bubblingValueCallNoOutputModule`, which is suitable for `verity_contract`
`ecmDo` call sites. Trust reports surface the distinct
`bubblingValueCallNoOutput` module name with the same
`generic_low_level_value_call_interface` assumption.

All four value-carrying call modules (`callWithValueModule`,
`callWithValueBytesModule`, `bubblingValueCallModule`, and
`bubblingValueCallNoOutputModule`) set `targetArg := some 0` and
`valueArg := some 1`. In both the executable EDSL (`Contracts.ecmCallTypedWords` /
`ecmDo`) and the compilation-model denotation
(`Verity.Core.Model.DenoteFunctionCalls.execStmtWithCalls`), `Stmt.ecm` extracts
the target address and ETH value from those argument indices and runs
`Verity.Core.Model.debitSelfBalance` before dispatching the external call:
calls with `selfBalance < value` revert (with `ecmUnfundedPayload`: no bytes for
these bubbling modules) before entering the adversary/callback window, failed calls roll back the debit along with the pre-call state, and
non-self calls (`target != thisAddress`) enter the callback window with
`selfBalance` already debited by `value` (`Contracts.ecmDoWords_selfBalance_le`,
`Contracts.ecmDoWords_callbackBounded_preserves`, and
`Contracts.vaultWithdraw_callbackBounded_preserves_solvency`, #2561).

### Self-Delegate Multicall

`Compiler.Modules.Calls.selfDelegateMulticallBytes "calls"` is the standard
source-level helper for Solidity-style `multicall(bytes[] calldata calls)` when
each payload is executed against the current contract with the current storage
context. It expects a named `bytes[]` ABI parameter, walks the checked dynamic
array offset table, copies each element payload to the free-memory region, and
emits `delegatecall(gas(), address(), ptr, size, 0, 0)`.

On failure, the helper copies `returndatasize()` bytes from returndata offset
zero to memory offset zero and reverts with that exact payload. The helper does
not expose an implementation address, so trust reports surface it as the
`selfDelegateMulticallBytes` ECM assumption rather than as a general
proxy/upgradeability `delegatecall` mechanic.

### ERC-20 Optional Return Policies

`Compiler.Modules.ERC20.safeTransfer`, `safeTransferFrom`, and `safeApprove`
use an OpenZeppelin-style optional-return policy: a successful call is accepted
only if it returns exactly one ABI bool word equal to `true`, or if it returns no
data and the token address has code. Malformed short or oversized returndata,
`false`, and no-return EOAs revert with `SafeERC20FailedOperation(address)`.

`Compiler.Modules.ERC20.solmateSafeTransfer` and
`solmateSafeTransferFrom` are provided for contracts that need Solmate
`SafeTransferLib` parity. They accept successful empty returndata without an
`extcodesize` check, and accept non-empty returndata when
`returndatasize() > 31` and the first returned word is `true`. Failed calls
bubble returndata before the optional-return guard runs.

`Compiler.Modules.ERC20.legacyStringSafeTransfer` and
`legacyStringSafeTransferFrom` implement the "legacy string error" style used by
Morpho Blue's `SafeTransferLib` (and some other older custom SafeTransferLib
libraries). They always perform an `extcodesize` check (reverting with the classic
`Error("no code")` string), and on failure or bad optional bool they revert with
specific `Error("transfer reverted")` / `Error("transfer returned false")` etc.
strings (using the classic `Error(string)` encoding). Inner returndata is not
bubbled on call failure. This produces byte-compatible observable behavior with
contracts that chose this particular SafeTransferLib flavor.

These reusable helpers can be used with typed-interface token parameters; the
interface parameter still lowers as an address, while the helper selects the
appropriate Safe* ECM instead of the ordinary typed-interface `transfer` call:

```lean
interfaces
  interface IERC20 where
    function transfer(Address, Uint256) returns (Bool)
  end

function pushTokens (token : IERC20, to : Address, amount : Uint256) : Unit := do
  safeTransfer token to amount
```

For the legacy string style used by Morpho, use the explicit legacy helpers:

```lean
function pushTokensLegacy (token : IERC20, to : Address, amount : Uint256) : Unit := do
  legacyStringSafeTransfer token to amount
```

Use the direct helper form when a token boundary needs optional-return
semantics. A dot call such as `let ok ← token.transfer to amount` remains the
ordinary typed-interface call path and requires exactly one returned word.

The choice of helper determines the exact revert data and guard semantics. This
keeps the three common real-world SafeTransferLib styles (OZ, Solmate, legacy
string) first-class and explicitly named, rather than hidden behind a generic
"policy" parameter.

### Callback Helpers

`Compiler.Modules.Callbacks.callback` builds callback calldata at the Solidity
free-memory pointer, advances the pointer by the padded ABI frame, performs a
plain `call`, and bubbles exact revert returndata on failure. The helper fixes
the selector/static-argument/dynamic-bytes ABI layout, while the callback
target's protocol-specific behavior remains the `callback_target_interface`
assumption.

### CREATE2 and SSTORE2 Helpers

`Compiler.Modules.Create2SSTORE2.deployModule` lowers a source-level ECM call to
`create2(value, offset, size, salt)` and binds the returned address word. The
caller is responsible for preparing the initcode memory slice and for proving or
assuming the `create2_initcode_layout` and `create2_address_derivation`
boundaries.

`Compiler.Modules.Create2SSTORE2.readCodeModule` lowers to `extcodecopy` for
SSTORE2-style code-as-data reads. The helper only models the copy mechanic; the
meaning of the pointer's bytecode layout remains the
`sstore2_pointer_code_layout` assumption.

### Typed CodeData Facade (#1967)

`Compiler.Modules.CodeData` is the typed source-level facade over the
CREATE2 / SSTORE2 helpers above. It pairs each write/read site with a
`Compiler.ABI.Frame.FrameLayout` so the payload shape is statically
typed, materialises the payload into memory via `Frame.materializePayloadToMemory`,
and routes through the underlying ECMs:

- `Compiler.Modules.CodeData.writeTyped resultVar base write` — typed
  write. The `write : CodeDataWrite` carries a `FrameLayout` payload, an
  optional ETH value, and a salt. Static payloads are ABI-materialized
  from their typed fields. Runtime-sized payloads are accepted when the
  layout carries `runtimeSize`; the payload is treated as a pre-encoded
  ABI byte slice, copied from memory/calldata/code, and deployed as
  `SSTORE2_PREFIX ++ abiPayload`.
- `Compiler.Modules.CodeData.readTyped read` — typed read. Lowers to the
  underlying `extcodecopy` ECM after a matching layout-sources check.
  SSTORE2 payload reads use code offset `1`, matching the observable
  prefix byte written by `writeTyped`.
- `Compiler.Modules.CodeData.roundtripShape resultVar base write read` —
  combined write+read, useful for tests and Midnight-style
  `toId`/`toMarket`/`touchMarket` round-trip patterns.

Coverage in `Compiler.Modules.CodeDataTest` exercises the typed surface
on (a) the full multi-field blob+meta payload, (b) an empty payload (no
fields), (c) a one-word short payload, and (d) a dynamic runtime-sized
payload over `ParamType` with an observable `STOP ++ abi.encode(...)`
byte layout.

### Packed Hashing Helpers

`Compiler.Modules.Hashing.abiEncodeStaticWords` covers
`keccak256(abi.encode(...))` when every argument is already represented as a
complete 32-byte ABI word. This is the common static preimage shape for
`uint256` / `bytes32` hashes and EIP-712 struct hashes after the caller has
constructed any nested field hashes. Dynamic values, nested dynamic tails, and
sub-word normalization remain explicit caller responsibilities or should use a
more specific helper.

`Compiler.Modules.Hashing.abiEncodePackedWords` and
`Compiler.Modules.Hashing.sha256PackedWords` cover the audit-critical static
word subset of packed preimage construction. The shorter
`Compiler.Modules.Hashing.abiEncodePacked` and
`Compiler.Modules.Hashing.sha256Packed` aliases expose the same semantics. They
are intended for values that already occupy complete ABI words, such as
`uint256`, `bytes32`, and address values after the model has chosen its
word-level representation.

The current helpers deliberately do not claim full Solidity
`abi.encodePacked` parity for dynamic bytes/strings. For static mixed-width
preimages, `Compiler.Modules.Hashing.abiEncodePackedStaticSegments` and
`Compiler.Modules.Hashing.sha256PackedStaticSegments` accept explicit byte
widths from 1 to 32:

```lean
Compiler.Modules.Hashing.abiEncodePackedStaticSegments
  "digest"
  [(Expr.param "who", 20), (Expr.param "amount", 32)]
```

Sub-word segments are masked to their requested width and left-aligned before
`mstore`, then subsequent segments are placed at byte-precise offsets so later
writes overwrite the unused tail bytes from earlier sub-word stores. These
segment helpers expose
`abi_packed_static_segment_layout` separately from the word-only layout
assumption. Dynamic packed inputs should still be spelled out explicitly or
added through a focused helper with its own tests and trust-report assumption.

For EIP-712 typed-data digests, use `Compiler.Modules.Hashing.eip712Digest`.
It fixes the standard `keccak256(abi.encodePacked(hex"1901",
domainSeparator, structHash))` preimage layout at 66 bytes, and
`Compiler.Proofs.Eip712DigestLayout.eip712Digest_preimage_layout` proves that
the emitted Yul hashes exactly those 66 bytes (free pointer `p` with
`96 ≤ p` and `p + 96 < 2^256`). Domain separator
and struct-hash construction remain explicit model code, and `ecrecover`
cryptographic correctness remains the EVM precompile assumption surfaced by
`Compiler.Modules.Precompiles.ecrecover`.

## Writing Your Own ECM

### Minimal Example

```lean
import Compiler.ECM
import Compiler.CompilationModel

namespace MyProtocol

open Compiler.Yul
open Compiler.ECM
open Compiler.CompilationModel (Stmt Expr)

def myCallModule : ExternalCallModule where
  name := "myCall"
  numArgs := 2  -- token, amount
  writesState := true
  readsState := false
  axioms := ["my_protocol_interface"]
  proofStatus := .assumed
  compile := fun _ctx args => do
    let [token, amount] := args | throw "myCall expects 2 arguments"
    -- Your Yul generation logic here
    pure [YulStmt.expr (YulExpr.call "call" [
      YulExpr.call "gas" [], token, YulExpr.lit 0,
      YulExpr.lit 0, YulExpr.lit 0, YulExpr.lit 0, YulExpr.lit 0
    ])]

def myCall (token amount : Expr) : Stmt :=
  .ecm myCallModule [token, amount]
```

### CompilationContext

The `compile` function receives a `CompilationContext` with:

- `isDynamicFromCalldata : Bool`, whether dynamic data (bytes, arrays) comes
  from calldata (external functions) or memory (internal functions). Use this
  to emit `calldatacopy` vs `mcopy` as appropriate.

### Validation

Module-specific validation (selector bounds, parameter name checks, etc.)
should be performed in the `compile` function, which returns `Except String`.
The generic `Stmt.ecm` path handles:

- Argument count validation
- View/pure mutability enforcement via `writesState`/`readsState`
- Result variable shadowing and redeclaration checks

### Testing

Add compile-time tests in `Compiler/CompilationModelFeatureTest.lean` using
`#eval! do` blocks. At minimum, test:

1. Successful compilation (smoke test)
2. Mutability rejection (if `writesState = true`, test view rejection)
3. Any module-specific validation (e.g., selector overflow)

## Third-Party Modules

Protocol-specific modules should live in external Lean packages:

```
my-verity-ecm/
├── MyProtocol/
│   ├── Swap.lean
│   └── Oracle.lean
├── AXIOMS.md        -- Document all trust assumptions
└── lakefile.lean    -- depends on verity (specifically Compiler.ECM)
```

In `lakefile.lean`:
```lean
require verity from git "https://github.com/lfglabs-dev/verity.git" @ "main"
```

Import path: `import MyProtocol.Swap`.

## Axiom Aggregation

Every ECM declares its trust assumptions in the `axioms` field and tags the
surface with `proofStatus`. When compiling with `--verbose`, the compiler
aggregates both the assumptions and the status buckets, emitting a
localized `Usage-site trust report` section before the contract-level reports:

```
ECM axiom report:
  MorphoBlue:
    [safeTransfer] erc20_transfer_interface
    [safeTransferFrom] erc20_transferFrom_interface
    [callback] callback_target_interface
    [ecrecover] evm_ecrecover_precompile
```

Each assumption is tagged `proved`, `assumed`, or `unchecked`, localized to the
constructor or function that introduced it, and classified with a
machine-readable `boundaryClass`. Current classes include `compilerIntrinsic`,
`abiBoundary`, `externalCall`, `oracleSummary`, `tokenModel`, `callback`,
`event`, `gate`, and `storageLayoutAssumption`.

For a machine-readable version, run `verity-compiler --trust-report <path>`. The JSON covers ECM assumptions, linked externals, axiomatized primitives, low-level mechanics, proof-gap categories, boundary classes, and a `hasUncheckedDependencies` flag for CI gating. Use `--assumption-report <path>` when audit tooling needs a flat inventory of every localized obligation. See [VERIFICATION_STATUS.md](./VERIFICATION_STATUS.md#solidity-interop-support-matrix-issue-586) for the full trust-report schema.

When contract proofs discharge external calls under reentrancy rely-guarantee (`CallbackBounded`) or use packaged EVM environment invariants (`Verity.EVMHyp` / `s.EVMHyp`, such as `s.sender ≠ 0`), `collectTheoremAssumptions` / `withTheoremAssumptions` surfaces those theorem-level assumptions in the assumption report as:
- `name: "CallbackBounded"`, `assumption: "CallbackBounded"`, `boundaryClass: "callback"` (`status: "assumed"`)
- `name: "EVMHyp"` / `"msgSender_ne_zero"`, `assumption: "EVM facts assumed"`, `boundaryClass: "compilerIntrinsic"` (`status: "assumed"`)

See `docs/TRUST_ASSUMPTIONS.md` ("CallbackBridge Ergonomics, EVMHyp, and Worked `Vault.withdraw` Pattern (#2564)") and `Verity/Proofs/Model/GeneratedEntrypointRegistry.lean` (`Vault.keeps_withdraw`) for a complete worked example.

To discharge an obligation, replace the relevant linked external / ECM / local
obligation status with a proved surface and keep its axiom name stable so audit
manifests can track the proof. To intentionally assume a boundary, keep the
status as `assumed`, document the assumption beside the module or contract, and
archive the trust or assumption report. For proof-strict runs, use the
fail-closed flags below so any remaining assumed or unchecked boundary aborts
compilation with the exact usage site.

**Fail-closed flags**: a set of `--deny-*` flags lets you reject specific trust surfaces at compile time. Each flag fails the build and reports the exact usage site. See the [full flag table in VERIFICATION_STATUS.md](./VERIFICATION_STATUS.md#solidity-interop-support-matrix-issue-586) for the complete list. The most relevant for ECM users:

| Flag | Rejects |
|------|---------|
| `--deny-unchecked-dependencies` | Any `unchecked` linked external or ECM module |
| `--deny-assumed-dependencies` | Any `assumed` or `unchecked` linked external or ECM module |

## Trust Model

- The compiler trusts that `mod.compile` produces Yul that correctly implements
  the pattern described by the module's name, documentation, and axioms.
- This trust is scoped: a bug in one module does not affect contracts that don't
  use it.
- Standard modules in `Compiler/Modules/` are maintained and audited alongside
  the compiler.
- Third-party modules are outside the Verity team's trust boundary.
- Verity core owns generic Solidity/EVM mechanics such as low-level call
  lowering, returndata bubbling, mutability flags, CEI tracking, and trust
  reporting. Protocol-specific assumptions, including Unlink's Permit2,
  Poseidon, Lazy-IMT, and Groth16 verifier boundaries, should live in the
  dependent package as linked externals or package-local ECMs.

See `TRUST_ASSUMPTIONS.md` section 7 and `AXIOMS.md` for details.
