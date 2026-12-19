# Uniswap v4 (`v4-core`) Model Support

Verity's Solidity importer (`Compiler/SolidityImport/Import.lean` + `Compiler/SolidityImport/InlineAssemblyShims.lean`) measured **30 of 38 probes** importable (8 rejected, 0 errors) on Uniswap v4's `PoolManager.sol` (`Uniswap/v4-core` commit `46c6834698c48bc4a463a86d8420f4eb1d7f3b75`, `solc 0.8.26+commit.8a97fa7a`, Cancun EVM, `viaIR := true`, `optimizerRuns := 44444444`, `bytecodeHash := "none"`) in hosted scheduled run `47268710419` ("Solidity import coverage", Verity head `398b40045`). An earlier run (#2694) reported 35 of 38 on a different `v4-core` commit (`3779387e5ef296f39df54cd2bb1dca9a6eff46f8`), so the two counts are not directly comparable. Since #2847 a closed low-level CALL must be the last state interaction of its function, and `CurrencyLibrary.transfer`, `TickBitmap.flipTick` and `Hooks.callHook` are no longer replaced by shortcuts (see below). In run `47268710419`, the 8 rejected probes stop at: `src/types/PoolKey.sol:13:5` (`Currency` struct field in ABI schema) for `initialize`, `modifyLiquidity`, `swap` and `donate`; `src/types/Currency.sol:48:44` (`Yul call with a nonzero value is outside this slice`) for `take` and `collectProtocolFees`; `src/libraries/Pool.sol:270:9` (`ABI schema: unsupported scalar int256`) for `_swap`; and `src/PoolManager.sol:110:18` (`external bytes result assigned to a byte buffer requires dynamic return decoding`) for `unlock`.

## 1. Trusted shortcuts (`InlineAssemblyShims.lean`)

Three `v4-core` inline-assembly blocks are not translated: [`Compiler/SolidityImport/InlineAssemblyShims.lean`](../Compiler/SolidityImport/InlineAssemblyShims.lean) registers them in `trustedImporterShortcuts`, each with the fingerprint of the exact block, the fixed lowering that replaces it and the tests that back it. These shortcuts are trusted, not verified: no Lean proof relates a lowering to its block (see "Trusted shortcuts" in [`docs/SOLIDITY_IMPORT.md`](SOLIDITY_IMPORT.md#trust-boundary)).

| Block (`v4-core` `46c6834`) | Fingerprint constant | `TrustedShortcutLowering` | Fixed lowering |
| --- | --- | --- | --- |
| `Exttload.exttload(bytes32[])` | `exttloadBatchYulFingerprint` | `.batchTransientRead` | `lowerBatchArrayLoadShim` (`Stmt.forEach` + `Expr.tload` + `SolidityReturnMemory`) |
| `Extsload.extsload(bytes32,uint256)` | `extsloadRangeYulFingerprint` | `.rangeStorageRead` | `lowerBatchRangeSloadShim` (`Stmt.forEach` + `Expr.storageArrayElement` + `SolidityReturnMemory`) |
| `Extsload.extsload(bytes32[])` | `extsloadBatchYulFingerprint` | `.batchStorageRead` | `lowerBatchArrayLoadShim` (`Stmt.forEach` + `Expr.storageArrayElement` + `SolidityReturnMemory`) |

Every other `v4-core` function, including the single-slot `exttload` / `extsload`, `FullMath`, `BitMath`, `TickMath`, `SqrtPriceMath`, `SwapMath`, `Pool.updateTick` and `unlockCallback`, has no shortcut: it is lowered through the ordinary Solidity and Yul lowering, or rejected. The former registry `uniswapV4VerifiedShims` listed 15 "verified" entries whose flags were set by hand; 12 of them selected no lowering. It and its theorems were removed (#2828).

`lowerBatchArrayLoadShim` is applied only to a tail `assembly` block whose `yulBlockFingerprint` (sha256 of its solc Yul AST without source positions) is `extsloadBatchYulFingerprint` or `exttloadBatchYulFingerprint`, taken from `v4-core` `46c6834`, and whose Solidity references all resolve to the bound calldata array. Any other tail block of a `bytes32[]`-returning function that references the one array bound in scope is rejected with `shortcut fingerprint mismatch`; a tail block that does not reference it takes the ordinary assembly lowering (`Contracts/SolidityImportSmoke/TailAssemblyArrayReadChecks.lean`). Both rules hold whatever the contract's state-variable count (formerly only with more than one state variable; `Contracts/SolidityImportSmoke/RootArrayReturnStateCountChecks.lean`, #2830).

`lowerBatchRangeSloadShim` is applied only to a tail `assembly` block whose `yulBlockFingerprint` is `extsloadRangeYulFingerprint` (same `v4-core` commit) and whose Yul identifiers `startSlot` and `nSlots` resolve, through `externalReferences`, to one unshadowed `bytes32` and one `uint256` variable, and the block references no other declaration (`rangeReadBindings?`). It used to apply whenever Solidity variables with those two names were in scope. Any other block takes the ordinary assembly lowering (`Contracts/SolidityImportSmoke/TailAssemblyRangeReadChecks.lean`). The fingerprint selects the block; it does not by itself show that the lowering agrees with it.

`Hooks.callHook` has no shortcut: a helper of that name is lowered through its own body like any other helper (`Contracts/SolidityImportSmoke/BytesHelperNameIndependenceChecks.lean`). It used to be replaced by a fixed low-level CALL (`lowerHooksCallShim`, removed) whenever a two-argument string/bytes helper was named `callHook`, whatever its body. v4's body has a named `bytes memory` result and inline assembly, which the ordinary helper lowering rejects on a simplified fixture (`BytesHelperNameIndependenceChecks.lean`). In run `47268710419` (`v4-core` `46c6834`, Verity `398b40045`), `initialize`, `donate`, `modifyLiquidity` and `swap` reject earlier at `src/types/PoolKey.sol:13:5` (`ABI schema: unsupported struct field type Currency (user-defined value type)`), so `Hooks.callHook` itself is not reached in that run (unmeasured on `PoolManager.sol`).

`CurrencyLibrary.transfer` has no shortcut: a three-argument `transfer` of a library named `CurrencyLibrary` is lowered through its own body like any other library function (`Contracts/SolidityImportSmoke/LibraryHelperNameIndependenceChecks.lean`). It used to be replaced by a fixed native-value or ERC-20 `transfer` CALL with an empty revert (`lowerCurrencyTransferShim`, removed) whatever its body, in a contract with more than one state variable. The ordinary Yul lowering admits a `call` only when its value argument is the literal 0. In run `47268710419` (`v4-core` `46c6834`, Verity `398b40045`), both `take` and `collectProtocolFees` reject at `src/types/Currency.sol:48:44` (`YulIdentifier: Yul call with a nonzero value is outside this slice`).

`TickBitmap.flipTick` has no shortcut: a three-argument `flipTick` of a library named `TickBitmap` is lowered through its own body like any other library function (`Contracts/SolidityImportSmoke/MappingLibraryNameIndependenceChecks.lean`). It used to be replaced by a fixed bitmap XOR with an empty misalignment revert (`lowerTickBitmapFlipShim`, removed) whatever its body, in a contract with more than one state variable; v4's own body reverts with `TickMisaligned(tick, tickSpacing)` data instead and reads the free-memory pointer (`mload(0x40)`) to build that revert payload (imported directly through the bounded scratch-base `revert` lowering in `MappingLibraryNameIndependenceChecks.lean`). Only `Pool.modifyLiquidity` calls it. In run `47268710419` (`v4-core` `46c6834`, Verity `398b40045`), `modifyLiquidity` rejects earlier at `src/types/PoolKey.sol:13:5` (`ABI schema: unsupported struct field type Currency (user-defined value type)`), so `TickBitmap.flipTick` itself is not reached in that run (unmeasured on `PoolManager.sol`).

## 2. General Importer Enhancements Supporting `v4-core`

Alongside the trusted shortcuts in `InlineAssemblyShims.lean`, `Compiler/SolidityImport/Import.lean`, `StorageLayout.lean`, `Coverage.lean`, and `Quote.lean` support:

1. **Signed Mapping Keys & Signed Struct Members in `StorageLayout.lean`**:
   - Decodes `mapping(int24 => TickInfo) ticks` and `mapping(int16 => uint256) tickBitmap` in `Pool.State` as `.uint256` word keys and `int128 liquidityNet` as packed signed struct members.
2. **Storage Mapping Reference Forwarding (`mapping(...) storage`)**:
   - `lowerRef`, `lowerCallArgs`, and `bindHelperParams` propagate `mapping(...) storage` references (`self.ticks`, `self.tickBitmap`) as `.rawSlot` storage paths across internal library helper calls (`TickBitmap.flipTick`, `TickBitmap.nextInitializedTickWithinOneWord`, `Pool.clearTick`).
3. **Internal Storage-Struct Pointer Root Parameters & Returns (`_getPool`)**:
   - `bindRoot` and `lowerRootStatements` lower internal functions taking or returning `Pool.State storage` as raw base-slot `uint256` words without shadowing `SPath.rawSlot` in `env.values`.
4. **Conditional Placeholder Modifiers (`Hooks.noSelfCall`)**:
   - On entry points, lowered by substitution since #2846 (the body runs only when `msg.sender != address(this)`); on internal helpers, rejected at the modifier (`only a single top-level _; placeholder is supported in modifiers`) whatever the state-variable count (#2830). With more than one state variable, `lowerModifier` used to lower `if (msg.sender != address(this)) _;` to a no-op `if` after the body, which only `inlineVoidFn` turned into a conditional around a void helper body; roots and value helpers ran the body unconditionally. In run `47268710419` (`v4-core` `46c6834`, Verity `398b40045`), the `PoolManager` entry points that reach `Hooks.noSelfCall` (`initialize`, `modifyLiquidity`, `swap`, `donate`) stop earlier at `src/types/PoolKey.sol:13:5`, so `noSelfCall` is not reached in that run (unmeasured on `PoolManager.sol`).
5. **Dynamic `bytes` Arguments in `abi.encodeCall` (the hook calldata built for `Hooks.callHook`)**:
   - `lowerEncodedBytes` encodes `abi.encodeCall(IHooks.beforeInitialize, (...))` and dynamic `bytes calldata hookData` arguments using `AbiEncoding.Spec` (`AbiEncoding.Field.word` + `AbiEncoding.Field.bytes`).
6. **`msg.value` Support in `Coverage.lean` and `Quote.lean`**:
   - `exprCovered` covers `Expr.msgValue` (`evalExpr_msgValue_arm`), and `Quote.lean` quotes `Expr.msgValue`.

## 3. `PoolManager.sol` Function Inventory (run `47268710419`)

In hosted scheduled run `47268710419` ("Solidity import coverage", Verity head `398b40045`, `Uniswap/v4-core` `46c6834698c48bc4a463a86d8420f4eb1d7f3b75`), **30 of 38** probed functions were importable and **8** were rejected (0 errors). The coverage tool's 38 probes differ from the 41-row table below: they also probe `_swap(Pool.State,PoolId,Pool.SwapParams,Currency)` (**rejected** at `src/libraries/Pool.sol:270:9`, `ElementaryTypeName: ABI schema: unsupported scalar int256`), `_burn(address,uint256,uint256)`, `checkNotDelegateCall()` and `_updateProtocolFees(Currency,uint256)` (all three importable), and they do not probe rows 19, 20, 24, 25, 27, 28 and 29 (generated getters and `_fetchProtocolFee`):

| # | Function Signature | Category |
| --- | --- | --- |
| 1 | `unlock(bytes)` | **Rejected** at `src/PoolManager.sol:110:18` (`FunctionCall: external bytes result assigned to a byte buffer requires dynamic return decoding`). |
| 2 | `initialize(PoolKey, uint160)` | **Rejected** at `src/types/PoolKey.sol:13:5` (`UserDefinedTypeName: ABI schema: unsupported struct field type Currency (user-defined value type)`). |
| 3 | `modifyLiquidity(PoolKey, ModifyLiquidityParams, bytes)` | **Rejected** at `src/types/PoolKey.sol:13:5` (`UserDefinedTypeName: ABI schema: unsupported struct field type Currency (user-defined value type)`). Downstream `LiquidityMath` / `Position.calculatePositionKey` / `Hooks.callHook` / `TickBitmap.flipTick` sites are not reached in this run (unmeasured). |
| 4 | `swap(PoolKey, SwapParams, bytes)` | **Rejected** at `src/types/PoolKey.sol:13:5` (`UserDefinedTypeName: ABI schema: unsupported struct field type Currency (user-defined value type)`). Downstream `Pool.swap` / `Hooks.callHook` sites are not reached in this run (unmeasured); `_swap` separately rejects at `src/libraries/Pool.sol:270:9` (`ElementaryTypeName: ABI schema: unsupported scalar int256`). |
| 5 | `donate(PoolKey, uint256, uint256, bytes)` | **Rejected** at `src/types/PoolKey.sol:13:5` (`UserDefinedTypeName: ABI schema: unsupported struct field type Currency (user-defined value type)`). |
| 6 | `sync(Currency)` | Transient Reserve Sync (`Reserves.setSyncedReserves`) |
| 7 | `take(Currency, address, uint256)` | **Rejected** at `src/types/Currency.sol:48:44` (`YulIdentifier: Yul call with a nonzero value is outside this slice`) in `CurrencyLibrary.transfer`. |
| 8 | `settle()` | Native Currency Settlement (`msg.value` + `_settle`) |
| 9 | `settleFor(address)` | Delegated Settlement (`_settle`) |
| 10 | `clear(Currency, uint256)` | Exact Balance Delta Clearing (`NonzeroNativeValue`, `MustClearExactPositiveDelta`) |
| 11 | `mint(address, uint256, uint256)` | ERC-6909 Claims Mint + `CurrencyDelta.applyDelta` |
| 12 | `burn(address, uint256, uint256)` | ERC-6909 Claims Burn + `CurrencyDelta.applyDelta` |
| 13 | `updateDynamicLPFee(PoolKey, uint24)` | Dynamic LP Fee Update (`onlyValidCaller` hook check) |
| 14 | `_settle(address)` | Internal Settlement Helper (`CurrencyLibrary.balanceOfSelf`) |
| 15 | `_accountDelta(Currency, int128, address)` | Internal Transient Delta Accounting (`NonzeroDeltaCount`) |
| 16 | `_accountPoolBalanceDelta(PoolKey, BalanceDelta, address)` | Internal Two-Currency Delta Accounting |
| 17 | `_getPool(PoolId)` | Internal `Pool.State storage` Base-Slot Lookup |
| 18 | `_isUnlocked()` | Internal `Lock.isUnlocked()` View |
| 19 | `protocolFeesAccrued(Currency)` | `ProtocolFees` Public Getter |
| 20 | `protocolFeeController()` | `ProtocolFees` Public Getter |
| 21 | `setProtocolFeeController(address)` | `ProtocolFees` Setter (`onlyOwner`) |
| 22 | `setProtocolFee(PoolKey, uint24)` | `ProtocolFees` Pool Update |
| 23 | `collectProtocolFees(address, Currency, uint256)` | **Rejected** at `src/types/Currency.sol:48:44` (`YulIdentifier: Yul call with a nonzero value is outside this slice`) in `CurrencyLibrary.transfer`. |
| 24 | `_fetchProtocolFee(PoolKey)` | `ProtocolFees` Internal `IProtocolFeeController` Call (`try/catch` / low-level call) |
| 25 | `owner()` | `Owned` Public Getter |
| 26 | `transferOwnership(address)` | `Owned` Ownership Transfer (`onlyOwner`) |
| 27 | `balanceOf(address, uint256)` | `ERC6909` Public Getter |
| 28 | `allowance(address, address, uint256)` | `ERC6909` Public Getter |
| 29 | `isOperator(address, address)` | `ERC6909` Public Getter |
| 30 | `transfer(address, uint256, uint256)` | `ERC6909` Transfer |
| 31 | `transferFrom(address, address, uint256, uint256)` | `ERC6909` Delegated Transfer |
| 32 | `approve(address, uint256, uint256)` | `ERC6909` Approval |
| 33 | `setOperator(address, bool)` | `ERC6909` Operator Update |
| 34 | `supportsInterface(bytes4)` | `ERC6909` ERC-165 Introspection |
| 35 | `_mint(address, uint256, uint256)` | `ERC6909Claims` Internal Mint |
| 36 | `_burnFrom(address, uint256, uint256)` | `ERC6909Claims` Internal Burn |
| 37 | `extsload(bytes32)` | `Extsload` Single-Slot Storage Introspection |
| 38 | `extsload(bytes32, uint256)` | `Extsload` Contiguous-Range Storage Introspection |
| 39* | `extsload(bytes32[])` | `Extsload` Batch-Array Storage Introspection |
| 40* | `exttload(bytes32)` | `Exttload` Single-Slot Transient Introspection |
| 41* | `exttload(bytes32[])` | `Exttload` Batch-Array Transient Introspection |

*(The count includes distinct overloads: `extsload` has three and `exttload` has two.)*

Revert helpers now inline through their bodies. A nonempty literal range below `0x40` lowers to `Stmt.revertMemory` when the same Yul block wrote every byte on every path. The body determines whether a selector revert returns four bytes or a selector plus a 32-byte argument; the error declaration does not. Helpers that use `mload(0x40)` to allocate a wrapped error, including `CustomRevert.bubbleUpAndRevertWith`, reject at the unsupported assembly rather than importing as empty reverts.
