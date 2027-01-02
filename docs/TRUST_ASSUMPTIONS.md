# Trust Assumptions and Verification Boundaries

This document states what Verity proves and what it still trusts.

## Experimental Solidity translation validation

The prototype in `experiments/solidity-translation-validation` proves scoped
properties of captured solc Yul and imported model execution; it does not prove
whole-function equivalence. Its `MemoryGuardExtension` retains a distinct
`memoryguard` declaration and specifies literal binding semantics. Kernel proofs
show that lowering this extension to native literal declarations preserves the
complete EVMYulLean result, and that native statements keep their original
semantics. The correspondence between that specified extension and solc's C++
`appendConstant` generator is justified by inspected, pinned source, not a Lean
proof of the C++ compiler. The pinned native EVMYulLean interpreter itself still
has no `memoryguard` builtin. The exact captured AST remains unchanged. Complete
ABI/dispatcher composition and failure-byte equivalence remain unproved; see
[the feasibility memo](SOLIDITY_TRANSLATION_VALIDATION.md).

## Solidity import

`Compiler/SolidityImport/Import.lean` selects functions from a solc project,
closes over the definitions solc's declaration ids actually reach, and elaborates
a `CompilationModel` (see `docs/SOLIDITY_IMPORT.md`). Execution of an accepted import is
`Compiler.CompilationModel.Denote.execStmt`, restricted by
`stmtListCovered` in `Compiler/SolidityImport/Coverage.lean`. That predicate is
not `SupportedFunction`: the slice uses `panic`, `returnValues`, packed
`structMember` / `structMember2`, and checked arithmetic, which the IR raccord
does not cover. `DenoteAgreement.execStmt_eq` still holds, including
`Stmt.returnValues`, which records source-order words on `DenoteState` and
finishes as `.stop`. `Stmt.panic` and resolved `Stmt.panicCode` retain their
36-byte ABI payload in `StmtOutcome.revertWithData`; statement lists and loops
propagate those bytes. The agreement projection explicitly erases them to the
older SourceSemantics result, so that theorem does not establish byte equality.
The differential runner compares the bytes on all three routes and treats a
payload-free Denote failure as an instrumentation error. Legacy scalar accessors
still expose only success versus failure. The call-composition interface retains
local panic bytes separately from its legacy word-return result; full byte-level
external-call composition is not yet certified.

Literal-message `require` retains the exact ABI `Error(string)` payload,
including UTF-8 byte length and padding. The importer checks solc's resolved
builtin signature and literal bytes; dynamic messages are rejected. Denote
also encodes declared static scalar custom errors with a unique declaration,
matching arity and canonical arguments. Imported custom-error `require` calls
accept only decimal numeric literals or scalar-binding arguments; general expressions are
rejected until their evaluation order, including competing panics, is covered.
Explicit `revert CustomError(...)` statements use literal-zero custom-error guards. Error
declarations travel with the execution state. The differential oracle computes
signature Keccak over a temporary word-chunk memory buffer; this does not
establish general Solidity memory or ABI-decoder correctness. The proof-layer
source semantics carries the same bytes as the payload of `StmtResult.revert`
(`.raw` of Denote's bytes; `.empty` where Denote's data-free `.revert` marks an
unsupported or failed evaluation), so `DenoteAgreement` relates revert bytes
exactly. The source-to-IR theorem compares them with the IR's `revertData`: the step
relations per statement (`require`, `revertEmpty`, `revertMemory`, `revertReturndata`,
failed evaluations) and the contract result relation (`sourceResultMatchesIRResult`,
`SourceContractResult.revertData`), so a reverted call returns the same bytes. Composed
with the IR-to-native comparison, `sourceResultMatchesNativeOn` compares them end to end.
Custom errors are outside the proved fragment.

`returnReturndata` is the success twin of `revertReturndata`: it ends the call with
the same bytes (`rawReturndata`, else the bytes of the `returndata` words) as a
successful return. The executable EDSL records them in `ContractState.rawReturn`,
Denote in `DenoteState.observedReturnBytes` (surfaced as `DenoteResult.returnData`),
and the source semantics in `RuntimeState.observedReturnBytes`; `DenoteAgreement`
relates the last two exactly. Every proof fragment excludes it as an unsupported
low-level surface, so that the compiled `returndatacopy(0, 0, returndatasize())` /
`return(0, returndatasize())` returns these bytes is trusted, not proved;
`test/ReturndataForwardSmoke.t.sol` checks it for odd and even lengths.

A failed external call reverts the source semantics with `.raw` of the call
oracle's bytes (`ExternalCallOutcome.revertData`, mirrored by
`DenoteState.externalCallRevertData`). A failed ECM call does the same for a
module that bubbles the callee's returndata, and reverts with the module's own
`failurePayload` otherwise (no data for the precompiles), whatever the oracle
says (`ExternalCallModule.failedRevertBytes`). Calls are outside the proved fragment, so
that these bytes are what the compiled call step reverts with is trusted, not
proved; `test/RevertBubbleSmoke.t.sol` checks it for typed interface calls. The
source semantics and Denote keep a caught failure's exact bytes
(`tryExternalCallBind` sets `rawReturndata`), so `returndatasize`,
`returndatacopy` and `revertReturndata` after it see them unpadded. The
executable EDSL keeps a caught payload exactly too (`Contract.tryCatch` /
`tryWith` hand the handler `withCaughtRevert`, whose `rawReturndata` holds the
payload's bytes; `revertReturndata`, `returndataSizeLive` and
`returndataCopyLive` read it first). An uncaught failed typed call re-raises
the callee's returndata as the post-call buffer holds it
(`Contracts.failedCallPayload`): the exact bytes when the adversary supplies them
(`AdversaryModel.revertBytes`, stored in `rawReturndata`), else the word view of
its word-list answer. A failed ECM call does the same for a module that bubbles,
and reverts with the module's own `failurePayload` otherwise (no data for the
precompiles); an unfunded ECM value call reverts with no bytes, as the failed EVM
call does (`Contracts.ecmFailedPayload`, `Contracts.ecmUnfundedPayload`;
`test/EcmFailurePayloadSmoke.t.sol` checks `callWithValue`).
`tryCall … catch err =>` copies the returndata to memory on catch entry and
`revert err` re-raises that copy exactly (`test/TryCatchSmoke.t.sol`).

Only a syntactic `requireError (literal 0)` receives terminal custom-error
metadata. `Verity/Core/Model/DenoteErrorGuard.lean` establishes metadata
consistency, exact existing Denote outcomes and no continuation, including
argument-evaluation and error-encoding failures. Argument inspection, imported
statements, compiler lowering and the final return-path check remain intact.
These local lemmas add no axiom or cryptographic premise and do not establish
whole-analysis soundness or source/compiler correspondence. Nonzero and unknown
guards retain their existing potentially falling-through classification.

The entry-point invariant infrastructure in
`Compiler/SolidityImport/EntryPointInvariants.lean` composes actual
`Transactions.executeBody` steps with explicit bindings, effective model
fields and custom errors. It proves rollback and finite-sequence invariant
preservation from per-public-entry obligations; environment preparation and
frame reset have explicit preservation premises. It introduces no project
axiom. It does not establish the ABI/dispatch boundary, deployment, value
transfer, loop correctness, reentrant external-call correctness, or a
Midnight invariant. Instrument errors are excluded by successful `Except`
observations, rather than treated as Solidity reverts.

The experimental stateful instrument in `scripts/solidity_differential` runs
separate real Anvil transactions against solc and Verity bytecode, and invokes
`SequenceRunner` for Denote. Its scalar trace calls the actual statement
executor; `traceStraightLine_agrees` proves equality of the complete outcome,
including the resulting world and rich revert bytes, whenever tracing succeeds.
The transaction wrapper clears transient storage and frame-local observations,
commits successful execution, and restores the initial world on rich reverts.
Unsupported statements and foreign storage observations fail the scalar adapter;
a call's value is credited to the executing account at frame entry (see the
validation instrument on value-bearing calls and default entry points). The raw
transaction entry runs only against a dispatch surface certified from solc's own
`evm.methodIdentifiers` and ABI on the same pinned compilation, re-checked
against the model before execution (name resolution, selector equality,
payability equality, no duplicate selectors). Certification is withheld for a
partial or explicit import, a survey, a projected or overloaded surface, and any
contract with a `receive` entrypoint; incoming raw transaction value is
credited to the executing account before execution and rolled back on revert.
Named events with uint256 parameters are encoded from the
actual Denote emission and the model declaration: signature Keccak topic, indexed
word topics, and unindexed word data. The current executor retains emission
arguments in source order, so the observation layer partitions them using the
declaration. Unknown or ambiguous declarations, arity mismatches, other parameter
types and more than three indexed arguments fail explicitly. Anonymous events
and foreign emitters are outside this instrument. No synthetic event or revert
observations fill unsupported gaps.

Storage comparison samples the cumulative union of accessed slots after every
transaction using fresh discovery and replay worlds. The EVM access inventory
and observations trust Foundry's call/prestate tracers and historical storage
RPC. Calldata and model arguments are paired by the campaign generator; this
is not a proof of ABI decoding or dispatch. The handwritten sequence fixture
is an instrument test, not evidence of additional importable Solidity. Mock
ERC20/oracle/callback tests currently validate only the EVM adapter; their
Denote external-world counterparts remain an integration obligation. Sequence
reduction proves deletion-1-minimality by replay within its stated budget,
not global minimality of arguments or programs.

The imported `EnvironmentSequence` fixture additionally exercises multiple entry
points and the dedicated caller, current-contract, timestamp, block-number, and
chain-id expressions. Solc builtin declaration ids and type identifiers select
these lowerings; names alone do not identify a builtin. The stateful harness
provides the same transaction context to each route and compares returned ABI
bytes. Direct, local-binding, and helper variants are separately imported and
checked for identical observations. This remains sampled differential evidence,
not a proof of frontend correctness. Payable roots compile payable (they omit the callvalue
check that every other external function starts with, as solc does) and are compared on all
three routes with non-zero values, `receive()` imports as the receive entrypoint, and
unsupported context members fail import rather than inheriting incomplete behavior.
The campaign identity includes the actual imported Solidity fixture alongside
the Lean driver and implementation artifacts, detecting local source edits or
removal during replay. It does not defend against a malicious filesystem.

The imported scalar storage slice trusts solc's slot/byte-offset layout and the
importer's conversion to packed bit ranges. Unsigned integers, addresses and
bytes32 are represented by physical uint256 fields; their source types govern
casts and ABI results. Writes and deletes use the existing masked Denote write
semantics. The imported packed-storage sequence supplies sampled A/B/C evidence,
including rollback and sibling retention, not a frontend equivalence theorem.
Write-aware coverage does not extend the old read-only preservation theorem.
Separate kernel-checked frame lemmas cover other persistent slots, not arbitrary
contract invariants. Void root fallthrough uses the compiler's dedicated stop instruction. Denote
records an explicit-stop marker separately from the legacy return-word
projection. The transaction adapter emits empty bytes only for that marker;
missing observations still fail. This replaces no
compiler return-shape check. Helpers with storage writes are rejected because
the importer does not yet validate solc's nested expression evaluation order.
Constructor execution and state-variable initialization remain outside the
runtime-slice claim. The import reports, located, every part of the deployment code whose
effect the model's constructor does not perform (`ImportReport.unmodelledDeployment`, a
warning unless the import says `deployment_not_modelled`; `docs/SOLIDITY_IMPORT.md`,
*Deployment code*), so this exclusion is visible on each import it affects.

Scalar mappings reuse the model's mapping-to-struct representation with one
internal member at word zero. The importer trusts solc's mapping key types and
value widths, checks the reported byte size, and preserves upper bits on narrow
writes. Boolean values occupy one byte and reads normalize nonzero to true.
This representation is an importer lowering, not a proof of solc equivalence.
The mapping sequence and its three variants provide sampled real A/B/C evidence.
Their Denote route uses the actual Keccak oracle. Slot instrumentation evaluates
keys in the current state and records the nested hash plus member offset; this
instrumentation remains part of the differential harness trust boundary.

Storage access tracing now follows only the selected conditional branch and
advances branch-local state through the actual executor, stopping at return or
revert. Pure arithmetic/bitmask operands are recursively inventoried. Unsupported
expressions still fail observation; no accesses are inferred from execution
success. The original full-outcome trace agreement theorem is unchanged.

The typed accessors that the import also generates (`example.f`,
`example.position.credit`, ...) add no trust: they are Lean definitions over
the model, through `runFunction` and `readMember` in
`Compiler/SolidityImport/Access.lean`. A theorem stated with them is
kernel-checked against those definitions. They inherit the model's layout, so
they mean the Solidity storage member only as far as the imported layout does.

The source digest hashes every module in the import closure of
`Compiler/SolidityImport/Import.lean` (including the `Verity.Core.Model.Denote`
semantics) and every non-test file under `Compiler/SolidityImport/`
(`docs/SOLIDITY_IMPORT.md` gives the exact set), from
the active package that contains them: the Verity tree itself, or
the active downstream Lake dependency (`verity` or `verity-core`, resolved via
`lake-manifest.json` — honoring `packagesDir`, git `subDir`, and `path`
dependencies — and cross-checked against the active `Import.olean` search path,
failing closed on missing, ambiguous, or mismatched source roots). The
pinned solc binary stays in the elaborating package's
`.lake/solidity-import/solc-<version>` for the explicitly selected release.

The experimental 0.7.6 scalar slice adds a version-dependent arithmetic default,
per-source-unit ABI coder admission, and non-`payable` ABI coder v1 `bytes memory`
root parameters (aliases/reassignments, `.length`, internal-helper forwarding, and
in `pure`/`view` functions read-only assembly: `mload` at a constant offset and the
pointer assignment `x := e`; decoded with inclusive `2^32` bounds, `0x` revert, word-rounded `0x40` allocation,
and a trailing zero word at `data + length`). Its conservative declaration boundary
rejects coder v2 `bytes memory` (whose 0.7.6 allocator can execute `INVALID`),
`bytes` returns/indexing/literals/storage/constants/events/mappings/modifier parameters,
`new bytes`, `delete`, `abi.decode`, `bytes calldata`, `string`, unmodeled legacy
exceptional halts, and remaining composite/dynamic ABI rather than interpreting
them with 0.8 semantics. It also admits read-only scalar
member reads of state-variable storage structs and one- or two-key mappings to
them (`s.f`, `m[k].f`, `g[k1][k2].f`) plus public auto-generated getters whose
keys and members are all admitted scalars, copying packed slot and byte-offset
layouts from solc 0.7.6 `storageLayout` and normalizing `bool` reads while
continuing to reject struct writes, storage pointers, calldata structs,
storage-to-memory copies, nested structs, struct arrays, and mappings of three
or more keys; unread non-scalar sibling fields remain unaccessed and are
exercised only for layout isolation. Inside `pure`/`view`/`nonpayable`
functions and internal/private helpers, it additionally admits flat scalar
`memory` structs (resolved by `StructDefinition` AST id) via the shared
scalarized flat-struct lowering, while keeping public/external struct ABI,
struct event parameters, non-scalar/signed/narrow-fixed-bytes/enum fields,
`delete`, whole-struct rebinding, aliasing, and `abi.decode` rejected. Its
differential comparisons observe
0.7.6/Istanbul source bytecode on an Osaka EVM and exclude gas. These are sampled
execution checks; they establish neither frontend equivalence nor historical
fork/deployed-bytecode equivalence. See `SOLIDITY_IMPORT.md` for the subset and
reproduction commands. No proof axiom is added by this importer extension.
Nonpayable 0.7.6 roots reuse the existing storage-write, scalar-event, and
revert-rollback semantics; value-bearing calls are rejected by the nonpayable
check, and `payable` functions remain rejected. Modifiers on 0.7.6 roots and
internal calls to `public` functions (including `super.` and qualified base
calls) reuse the existing modifier and helper inlining semantics with 0.7.6
wrapping restored at declaration boundaries, while each reached modifier and
callee remains gated by the 0.7.6 declaration boundary (rejecting `payable`,
division/modulo, builtins outside `require`/`revert`/`assert`, non-scalar types,
and overridden modifiers, including virtual ones with several same-name
definitions in the bases). Read-only
`InlineAssembly` blocks in `pure`/`view` functions on `evmVersion := "istanbul"`
reuse the shared Yul lowering over an explicit allowlist of read-only
Istanbul-or-earlier builtins and Yul AST node types (excluding `mstore8`,
`sstore`, external-call builtins, `extcodecopy`, raw exits, `selfbalance`,
`origin`, `callvalue`, post-Istanbul builtins, and `keccak256` when
`optimizerRuns` is set due to solc 0.7.6's optimizer Keccak caching bug);
`InlineAssembly` in `nonpayable`/`payable` functions or modifiers and
user-defined Yul functions (`YulFunctionDefinition`/`YulLeave`) are rejected so
0.7.6 identifiers cannot shadow post-Istanbul builtins. Constants referenced via
`InlineAssembly.externalReferences` are traversed by the legacy declaration gate
and bound by declaration, and a helper starts with an empty Yul scope. Scalar
words observed by 0.7.6 assembly assume ABI coder v1 cleaning (or v2 validation)
at entry and the shared legacy dirty-bit stack rules, backed by `check_legacy.py`
and the `import-legacy-asm-*` mutants.

The frontend is in the trust base. A covered model is not a proof that the
model matches the Solidity source or solc's bytecode. `storageLayout` slots and
packed offsets are copied from the pinned solc release selected by `Profile.solc`
(`0.8.38+commit.1835d247`, `0.8.35+commit.47b9dedd`, `0.8.34+commit.80d5c536`,
`0.8.33+commit.64118f21`, `0.8.30+commit.73712a01`, `0.8.28+commit.7893614a`,
`0.8.27+commit.40a35a09`, `0.8.26+commit.8a97fa7a`, `0.8.24+commit.e11b9ed9`, `0.8.20+commit.a1b79de6`,
`0.8.19+commit.7dd6d404`, `0.8.10+commit.fc410830`, or `0.7.6+commit.7338295f`;
linux-amd64 and macosx-amd64 SHA-256 pins in `Import.lean`). Because `solc`
`0.8.20`, `0.8.19`, `0.8.10`, and `0.7.6` lack `--no-import-callback`, the
importer invokes them without that flag and verifies that every key in
`parsed["sources"]` was explicitly collected into the hashed standard-JSON
input; because `solc 0.8.10` also silently ignores unknown standard-JSON
settings such as `"viaIR"`, the importer rejects `viaIR := true` on
`0.8.10+commit.fc410830` and restricts `evmVersion` to pre-Paris releases up to
`"london"`. The importer never asks solc for the target contract's bytecode, so
on `0.8.27+commit.40a35a09`, which lays out `transient` state variables without
generating code for them, it rejects a target that declares or inherits one; on
`0.8.26+commit.8a97fa7a` with `viaIR := false`, whose legacy code generator
cannot compile `require(bool, Error)`, it rejects any such call in the
compilation. `mappingSlot` in the denotation oracle is not Keccak. Numeric
claims are about the values `structMember` reads back.

The pinned-digest check of the solc binary (before and after each run) and the
`importerSources` hashes of `sourceDigest` are computed by the host's SHA-256
tool, run as a subprocess from a fixed absolute path
(`Compiler/SolidityImport/HostSha256.lean`): on Linux the first of
`/usr/bin/sha256sum`, `/bin/sha256sum`, `/run/current-system/sw/bin/sha256sum`
(NixOS) and `/run/current-system/profile/bin/sha256sum` (Guix System) that exists
as a file, on macOS `/usr/bin/shasum -a 256`. `PATH`, environment variables and
the working directory are never consulted. Trusted: that tool prints the true
SHA-256 of its input, and only the system administrator can write these
locations (`/usr/bin` and `/bin`; `/run`, whose `current-system` link NixOS and
Guix point into their root-owned, read-only stores, and which other systems do
not let users create). Anyone who can replace one of these files can make a wrong
compiler pass the check. SHA-256 is not computed in Lean: the importer runs in
the Lean interpreter during elaboration, where the pure-Lean `Sha256Engine` takes
about 12 s per MB (Lean 4.31.0), and every import hashes an 11–17 MB compiler
three times.

Checked `uint256` and narrower unsigned arithmetic is lowered to `Stmt.ite` plus
`Stmt.panic`, not to a second interpreter. Explicit `uint128(x)` is truncation
(`bitAnd` with `2^128-1`). Ternaries are `Stmt.ite`, so the untaken branch is
not evaluated. Library helpers and inherited contract helpers in an accepted
acyclic slice are inlined: unqualified internal/private calls in the target
contract's `linearizedBaseContracts` resolve to the most-derived implemented
override in the same transitive `baseFunctions` family, `super.fn(...)` resolves
across the C3 suffix after the calling contract, and explicit `Base.fn(...)`
calls verify base membership and static declaration ownership. Void internal/private
helpers are inlined via continuation-passing so nested early `return;` inside
`if`/`else` runs the post-conditional continuation only on fallthrough paths
with restored lexical scope. `revert CustomError(...)` lowers through the same
static custom-error encoding as `require(false, CustomError(...))`. Scalar `bool`
storage fields use 8-bit packed storage with `logicalNot (logicalNot ...)`
normalization on read and write, and prefix `!` on `bool` lowers to `logicalNot`.
Root functions whose return parameters are all named scalars initialize each to
zero and return them on bare `return;` or fallthrough, while empty-body scalar
hooks return zero words. Modifiers with a single top-level `_;` (without `virtual`
or internal `return;`) are inlined around root and helper bodies with their own
lexical scope and `unchecked := false`, wrapping multiple modifiers outside-in;
when a modifier has statements after `_;`, return values on explicit return or
fallthrough paths are captured before running the post-placeholder statements.
Internal function-pointer locals initialized at declaration to a direct
internal/private helper or a conditional `cond ? f : g` over internal/private
helpers evaluate any selector condition once at declaration, reject reassignment,
and lower calls by inlining the target helper(s) after evaluating arguments once in
caller source order. Whole-struct `delete` on one/two-key mapping structs clears
every decoded scalar/packed member to zero after rejecting structs with `opaque`
or array members.
`UncheckedBlock` switches unsigned `+`, `-`, `*` and `+=`/`-=` within its lexical
block to wrapping `2^bits` arithmetic while preserving division/modulo-by-zero
panics and resetting across call boundaries. In value helpers, an
`UncheckedBlock` without block-level declarations whose `if` returns early is
flattened into the continuation; a synthetic end marker, not a Lean proof,
restores checked arithmetic, and that lexical tracking is validated only by the
`UncheckedSequence` differential evidence and mutants. Scalar assignment expressions
`(x = rhs)` require order-independent binary siblings and single-argument call
contexts. Unnamed multi-return scalar helpers are inlined via continuation-passing
into fresh zero-initialized result bindings and consumed only by matching tuple
destructuring declarations or assignments (evaluating converted components before
committing non-elided local or scalar storage targets and rejecting duplicate
targets). Unsigned scalar parameters modified by `+=` or `-=` are copied into
declaration-bound local bindings at frame entry so call-by-value compound updates
remain frame-local. Narrow `.uintN bits` event parameters accept canonical integer
constant literals `n < 2 ^ bits` alongside matching direct parameters. Full-width
`int256` scalar parameters, locals, returns, storage fields, and mapping values use
two's-complement 256-bit words (`slt`/`sgt`/`sdiv`), with `Panic(0x11)` on checked
signed `+`, `-`, `*`, `/`, and unary `-` overflow (including `-type(int256).min` and
`type(int256).min / -1`) and wrapping two's-complement arithmetic inside
`UncheckedBlock` (preserving division-by-zero `Panic(0x12)`).
One- and two-key narrow signed scalar mapping values (`int8`–`int248`, including UDVTs wrapping them) store the low `N` two's-complement bits in an offset-0 packed lane (so writes and `delete` preserve unused upper slot bits) and sign-extend on read, public-getter return, compound update, increment/decrement, and one-key `storage` mapping helper parameters (checked `+=`, `-=`, `*=`, `++`, `--` emit `Panic(0x11)` on overflow/underflow, with `*=` checking both 256-bit `checkedSignedMul` and `intN` width; `UncheckedBlock` wraps); three-key and struct-member mappings with narrow signed values, two-key/outer-sliced mapping `storage` helper parameters, and standalone narrow signed scalar storage fields remain rejected. Contract/interface
and `address payable` scalar values use 160-bit address representations for
parameters, locals, returns, storage fields, mapping values, and explicit
`Contract(addr)` / `address(contractVal)` casts. Empty-body root functions without
modifiers that return a single `T[] memory` (`T` in `uint256`, `int256`, `address`,
`bool`, `bytes32`) emit `Stmt.returnValues [.literal 32, .literal 0]` (the 64-byte
ABI encoding of an empty dynamic array); root `bytes calldata` parameters (named or
unnamed) use `AbiLowering.bytesCalldataHead` under `.explicitPrelude` to validate
the offset, header, `uint64` length bound, and payload tail bound at entry and
expose `.length`. An overloaded function reference is accepted in `refInt` when the
declaration `solc` names in `referencedDeclaration` is one of the candidates in
`overloadedDeclarations` and every candidate is a function, in one contract or several;
overloaded events are rejected. Virtual and `super` calls of the contract's own bases dispatch
by name and parameter types, as `solc` does; library, free and foreign functions run as named.
Custom-error arguments accept pure compile-time
constant scalar expressions (`address(0)`, `type(T).max`/`min`, and named numeric
constants) that lower to canonical literals with empty preludes alongside direct
scalar bindings and literals. Conditional tuple expressions (`cond ? (...) : (...)`)
in tuple declarations and assignments convert leaf components to the target types
and join branches through fresh temporaries and `Stmt.ite`, rejecting stateful or
assignment tuple components. Single-assignment inline assembly supports `tload(slot)`
via `Expr.tload` over `DenoteState.transientStorage`. Fixed-size unsigned scalar
array members inside mapping structs (`encoding == "inplace"`, `byteOffset == 0`) are
expanded on demand into synthetic `StructMember` entries with `Panic(0x32)` bounds
guards on element reads, writes, `delete`, and memory snapshot copies, and unnamed
root fixed-size scalar array returns (`T[L] memory`) lower to `L` ABI return words.
`msg.data.length` and `_msgData().length` lower to `Expr.calldatasize`, and
zero-parameter root functions returning `msg.data` or `_msgData()` copy the whole
calldata into memory and return it through `Stmt.returnBytes` with
`returns := [.bytes]` (`0x20 || calldatasize || data`, zero padded). Solidity `enum` types (`1..256` members) lower to `.uintN 8`
scalars with tighter `< members.size` root calldata entry guards, `Panic(0x21)`
bounds checks on explicit `Enum(x)` casts from integer types, and `0` / `members.size - 1`
bounds for `type(Enum).min` / `type(Enum).max` (while rejecting fallible `Enum(x)`
casts inside `abi.encode` / `abi.encodePacked` and `enum` struct or storage members).
Unsigned exponentiation (`**`) lowers to `Expr.externalCall "exp" [a, b]` (masked to
`2^bits - 1` when `bits < 256` in `unchecked` mode, and guarded by `maxSafeExponent`
or `maxSafeBase` with `Panic(0x11)` in checked mode when either base or exponent is a
canonical literal, rejecting checked dynamic-base-and-exponent `**`). Bit shifts
(`<<`, `>>`), bitwise `&`, `|`, `^`, unary `~` (masked to `2^bits - 1` on narrow
`uintN`), and compound assignments (`<<=`, `>>=`, `&=`, `|=`, `^=`, `/=`, `%=`) lower
to `.shl`/`.shr`/`.sar`/`.bitAnd`/`.bitOr`/`.bitXor`/`.bitNot` and checked division/modulo
helpers, and single-assignment inline assembly supports `sub`, `div`, `mod`, `and`, `or`,
`shl`, `shr`, `sar`, `gt`, `eq`, `iszero`, `not`, and `clz` (lowered as an 8-step binary
search over `[128, 64, 32, 16, 8, 4, 2, 1]` returning `256` on zero, including `UtilsLib.zeroFloorSub`
and `BitMapLib.msb`). Bounded unsigned `while` loops on a writable `uintN` local `v` (`v != 0` /
`v > 0`) ending with a strictly decreasing bit-clearing (`v &= v - 1` or `msb(v)` + `clearBit`)
or positive constant right-shift (`v >>= k`) update lower to `Stmt.forEach` with bound `bits`
and per-iteration condition check; guarded interval-narrowing `while (true)` (any equal-width writable `uintN` locals `(lo, hi)`, with `break`/`continue`/`return`) and conditional `while (lo <= hi)` / `while (lo < hi)` loops (`uint256` with `break`/`continue` or helper `return`; narrow `uintN` conditional `while` jumps stay rejected) computing floor midpoint `mid` (`(lo+hi)/2`, `lo+(hi-lo)/2`, `>> 1`, or `(lo&hi)+((lo^hi)>>1)`) with a dominating order guard before every non-exiting narrowing update (wrapping `unchecked` midpoints/steps and unguarded or non-shrinking paths fail closed) lower to `Stmt.forEachWhile` with an importer-checked (not Lean-proved) constant bound of at most `bits + 3` iterations: each update at least halves `hi - lo` (rounding up only for `lo = mid`), giving `bits` iterations, plus 1 for `lo = mid` mixed with a weaker guard, 1 for the single-element interval under `lo <= hi`, and 1 for the exit iteration,
and `memory`/`calldata` struct locals and `calldata`-to-`memory`
struct conversions materialize schema-checked structs and struct-array elements into memory
while rejecting `memory`-to-`calldata` conversions, reassigned struct locals, and `immutable`
state variables. Root and helper `T[] calldata` / `T[] memory` scalar array parameters
(`uint8`–`uint256`, `int256`, `address`, `bool`, `bytes32`) validate ABI heads, `uint64` lengths,
and `32 * length` tails via `AbiLowering.scalarArrayCalldataHead` / `scalarArrayMemoryHead`,
materialize `calldata`-to-`memory` helper arguments via `materializeCalldataScalarArray`, and
enforce `Panic(0x32)` bounds checks and calldata element validation on `arr[i]` via
`readScalarArrayElement`. Root and helper `bytes calldata` / `bytes memory` and `string calldata` / `string memory`
parameters and non-reassigned `bytes memory` / `string memory` locals decode via
`bytesCalldataHead` / `bytesMemoryHead` and retained `(pointer, size)` byte buffers
(`byteBuffers` / `stringBuffers`), supporting `.length` on any `bytes` buffer (`b.length`,
`bytes(s).length`, and inline `abi.encode*` / `bytes.concat` expressions), `bytes calldata`-to-`bytes memory`
local and helper-argument copies, `bytes.concat` / `string.concat` (lowered via `lowerPacked`),
`abi.encodeWithSignature` (computing the 4-byte `keccak256` signature selector prefix and
concatenating `32 * n` scalar argument words via `encodeSelectorAndWords`), `abi.encodeCall`
(resolving the target `FunctionDefinition` selector via `lowerMemberFunctionSelector` and
converting the argument tuple components to their declared parameter types), and single-return
`bytes memory` / `string memory` helpers (`inlineStringFn`). Unnamed root functions returning
`bytes` or `string` (`functionDynamicBytesReturn?`) lower admitted byte/string return expressions
(`canLowerDynamicBytesReturnExpr`) via `lowerEncodedBytes` into `_verity_memret_<stem>` bindings
and `Stmt.returnBytes`, reading 32-byte words from memory and right-zero-padding the final partial
word (`32 :: length :: paddedWords`) in both `Denote.returnBytesWords` and `Compile.compileStmt`.
`address(this).balance`, `payable(address(this)).balance`, and Yul `selfbalance()` lower to
`Expr.selfBalance`, and `tx.origin` and Yul `origin()` lower to `Expr.txOrigin`, while external
`<addr>.balance` reads and `tx.gasprice` are rejected.
`UtilsLib`-style `min` is the Yul term `xor`/`mul`/`lt`, not a renamed `Expr.min`.
Generated scalar bindings are hygienic, and helper-local bindings are scoped.
Only reached storage fields are decoded; state variables whose label appears
multiple times in `storageLayout.storage` (such as shadowed private state
variables) are rejected when referenced, while unreferenced duplicate private
`__gap` arrays do not block import. Namespace-qualified output names and
framed-JSON provenance are deterministic. Unnamed non-empty root fallthrough, named call
arguments, external contract calls, external or reassigned function pointers, and narrow signed types are rejected.
The slice makes no dynamic ABI-head claim: that unrelated denotation extension
is not part of this change. Solidity sources are Lake inputs only when the
consumer declares them (`input_dir` + `needs`); consumers should also
re-elaborate in CI to verify freshness against a compiled import.
In `lowerCallArgs`, one-key scalar-valued `mapping(K => V) storage` state variables (and forwarded helper parameters bound to them) are also admitted for `mapping(K => V) storage` helper parameters by reusing the existing `SPath.zero name` binding (`bindHelperParams` / `lowerRef`) already used for one-key struct mappings, keeping `<param>.slot` erased in Yul and rejecting nested, `string`/`bytes`-valued, fixed-array-valued, outer-sliced, ternary, stateful-key, and local-alias forms fail-closed; this adds no new axiom, `Denote` constructor, or ECM summary, and is backed by `ScalarMappingHelperSequence` A/B/C differential tests (0.8.34 via-IR and legacy), `ScalarMappingHelperChecks`, `scalar-mapping-helper-*-rejected`, and `import-scalar-mapping-helper-{slot,nested-guard}` / `import-storage-pointer-mapping-helper-value-guard`.

Zero-argument inline-assembly `basefee()` (gated on London and later `evmVersion` values per
EIP-3198, matching `solc`) and `gasprice()` reuse the existing `Expr.baseFee` and `Expr.gasPrice`
expressions (with no new `Expr` constructor or trust assumption). `YulFeeContext` runs A/B/C across
pinned 64-bit `baseFee` / `gasPrice` inputs (via-IR and legacy; Foundry's `vm.fee` / `vm.txGasPrice`
bound), `YulFeeContextChecks` covers full 256-bit wrapping in Denote, and
`check_environment_mutations.py` (`import-yul-basefee`, `import-yul-gasprice`,
`import-yul-basefee-evm-guard`) pins lowering and the London+ guard.

Top-level 1-D fixed-size storage arrays of flat value-member structs (`S[N]`, `FieldInfo.fixedArrayStructId`) verify `solc`'s inplace element and array byte footprints against `resolveRawStructInfo` and lower `arr[i]` via `storageFixedStructElementPath` (checking `i < N` with `Panic(0x32)`, or empty revert in synthesized public getters, then computing `baseSlot + i * wordCount` into `SPath.rawSlot`), reusing the existing raw-slot packed read/write/compound/delete and non-aliasing `S memory` snapshot paths while rejecting structs with mappings, dynamic/fixed arrays, `string`/`bytes`, nested structs, or enums, >1D arrays, whole-array memory copies/returns/deletes, and `S storage` / `S[N] storage` aliasing pointers fail-closed; this adds no new axiom, `Denote` constructor, or ECM summary, and is backed by `StructFixedStorageArraySequence` A/B/C differential tests (0.8.34 via-IR and legacy), `StructFixedStorageArrayChecks`, `struct-fixed-storage-array-*-rejected`, and `import-struct-fixed-array-{slot,base-slot,bound,tuple-order,elem-storage-guard,member-kind-guard}`.

A Yul function that has the name of a builtin the importer knows, of any EVM version, is renamed
in its definition and calls before the AST is read (`Lowering/YulFunctionNames`), so a name in a `YulFunctionCall` stands
for the builtin only where `solc` has one. This relies on `yulBuiltinNames` listing every name that
the lowering or an analysis recognises. `check_yul_function_names.py` compares own `clz`, `mcopy`,
`tload`, `tstore`, `blobhash`, `blobbasefee`, `basefee` and `prevrandao` functions with `solc`.

### Trusted importer shortcuts

Three inline-assembly blocks are not translated by the importer. When a block's
`yulBlockFingerprint` (SHA-256 of its solc Yul AST without source positions) equals the
fingerprint of an entry of `trustedImporterShortcuts`
(`Compiler/SolidityImport/InlineAssemblyShims.lean`), the block is replaced by that entry's fixed
lowering: `extsloadBatchYulFingerprint` and `exttloadBatchYulFingerprint` (the
`Extsload`/`Exttload` `bytes32[]` batch reads of `Uniswap/v4-core` `46c6834`) by
`lowerBatchArrayLoadShim`, and `extsloadRangeYulFingerprint` (`Extsload.extsload(bytes32,
uint256)`) by `lowerBatchRangeSloadShim`. Selection is by exact code fingerprint only, never by
a name: the lowerings take a `TrustedShortcutMatch`, which only a registry fingerprint match
builds, and `scripts/check_importer_name_selection.py` (in `make check`) rejects importer code
(`Compiler/SolidityImport/`) holding a literal that names something other than a builtin, a solc
AST or JSON name or one of the importer's own names (exact-name literals anywhere, longer ones in
comparisons and patterns), and any fingerprint use or shortcut lowering outside the registry (a
text check; its exemptions and blind spots, such as names built at run time or selection by a
function selector, are listed in the script and left to review). The model of a replaced
block is the fixed lowering. No Lean proof relates it to the block; each registry entry names
the tests that compare the lowering's results with solc's (`TrustedShortcut.evidence`). A proof
about an imported root whose model uses a shortcut relies on the lowering and the block
agreeing, which is a trusted assumption (tested, not verified). The import report lists the
shortcuts each root uses, per function (`FunctionStatus.shortcuts`, the `shortcut` lines of
`report.toText`); see `docs/SOLIDITY_IMPORT.md`, "Trust boundary".

## CI execution and Action supply chain

GitHub Actions and the machines that execute them are operational trust
boundaries, not part of the Lean proof kernel. Every external Action reference
under `.github/` is pinned to a full commit SHA; local composite Actions remain
reviewed repository code. Repository policy rejects mutable external Action
tags, gives workflows read-only default token permissions, and requires manual
approval before workflows from every external fork contributor may run.

Self-hosted runners remain trusted infrastructure. Pull-request code is
untrusted even after approval and must not share credentials, writable data, or
network reachability with production services. These controls reduce Action
supply-chain drift and accidental execution; they do not make a persistent
self-hosted runner a security boundary.

## Compilation Pipeline

```
EDSL (Lean)
  ↓ [Layer 1: PROVEN FOR CURRENT CONTRACTS, generic core, contract bridges]
CompilationModel
  ↓ [Layer 2: SUPPORTED-FRAGMENT GENERIC THEOREM -- CompilationModel → IR]
IR
  ↓ [Layer 3: GENERIC SURFACE, explicit bridge hypothesis, IR → Yul]
Yul
  ↓ [trusted: solc]
EVM Bytecode
```

The repository currently has 0 `sorry` placeholders across the `Compiler/**/*.lean` and `Verity/**/*.lean` proof modules that participate in the verified compiler stack. Layer 2 (Source → IR) and Layer 3 (IR → Yul) proof scripts contain no placeholders, but the generic native Layer 3 theorem still requires the semantic body-bridge premise described below, and it now has 0 custom Lean axioms. See [AXIOMS.md](AXIOMS.md) for details. Generated trust-boundary artifacts live in `artifacts/`.

## What's Verified

- **Layer 1**: A generic typed-IR compilation-correctness core exists, but the active contract-level bridges are still instantiated per contract and internal-helper proof reuse is not yet a first-class generic interface.
  This names the frontend EDSL-to-`CompilationModel` bridge only; the
  contract-specific specification theorems in `Contracts/<Name>/Proofs/` are a
  separate proof layer about human-readable contract behavior.
- **Layer 2**: A generic whole-contract theorem is proved for the current supported `CompilationModel` fragment. `supported_function_correct` is now a real theorem, the initial-state normalization step is proved, the former generic body-simulation axiom has been eliminated, and the theorem surface makes explicit that the observed transaction-context fields must already be normalized to the bounded source-side `Address`/`Uint256` domains. Remaining Layer 2 work is now about widening the supported fragment and helper-aware completeness, not repairing `sorry` placeholders.
- **Layer 3**: IR → Yul preservation is generic at the proof surface, and the remaining dispatch bridge now lives as an explicit theorem hypothesis rather than a Lean axiom. The checked contract-level theorem surface makes the dispatch-guard safety preconditions explicit: non-payable cases must see word-level zero `msg.value`, and each selected function case must have a non-wrapping calldata-width guard. The generic native theorem `compile_preserves_native_evmYulLean_of_compile_ok_supported_generated_callDispatcher` and its private `..._via_result` wrapper (`Compiler/Proofs/EndToEnd/Base.lean`) still take `hUserBodyResult : NativeGeneratedSelectedUserBodyResultBridgeAtFuel irContract tx state observableSlots`; compilation derives syntactic closure and dispatcher lowering rather than discharging this semantic premise, and `Compiler/Proofs/EndToEnd/Base.lean` records that generic native user-body simulation remains missing. Results are compared only on the caller-selected finite `observableSlots : List Nat`, the target is native Yul AST execution through `EvmYul.Yul.callDispatcher` rather than bytecode, and `solc` remains trusted. The concrete SimpleStorage theorem (`Compiler/Proofs/EndToEnd/SimpleStorage.lean`) discharges its body cases separately and does not retain the generic hypothesis.

Current theorem totals, property-test coverage, and proof status live in [docs/VERIFICATION_STATUS.md](VERIFICATION_STATUS.md).

## Trusted Components

### 1. Solidity Compiler (`solc`)
- **Role**: Compiles Yul → EVM bytecode.
- **Version**: 0.8.33+commit.64118f21 (pinned).
- **Mitigation**: CI enforces pin and Yul compileability checks.

### 2. Lean Axioms
- **Role**: Bridge remaining proof obligations not yet fully discharged.
- **Status**: 0 custom Lean axioms. `solidityMappingSlot` (`Compiler/Proofs/MappingSlot.lean`) computes `keccak256(abi.encode(key, baseSlot))` through the kernel-computable Keccak engine, and `solidityMappingSlot_lt_evmModulus` proves every output is `< 2^256`. Removing the former global pair-injectivity axiom (`#2663`) reflects a finite-domain cardinality fact (`2^512` in-range `(base, key)` pairs cannot inject into `2^256` slots), not a demonstrated concrete hash collision or deployed-contract vulnerability; concrete Solidity safety remains the standard computational collision-resistance assumption for accessed keys. Mapping-write proofs use footprint-scoped hypotheses (`CollisionFreeOn`, `mappingSlot_pair_eq_of_collisionFreeOn`, `StorageSlotNonAliasCertificate` in `Compiler/Proofs/MappingSlot.lean`, and `LayoutNonAliasOn` in `Compiler/Proofs/Storage/MappingCoherentAllKeys.lean`; see `Th0rgal/lean-specs#1`, commit `06222a8b073b315c50c60808c3a7141508b9f27c`). Selector computation is kernel-computable, the former generic body-simulation axiom has been eliminated, and the Layer 3 dispatch bridge remains an explicit theorem hypothesis rather than a Lean axiom. See [AXIOMS.md](AXIOMS.md).
- **Mitigation**: CI axiom reporting and location checks enforce explicit tracking.

### 3. Keccak-based Selector Computation
- **Role**: Function selector derivation (`bytes4(keccak256(signature))`).
- **Status**: kernel-computable in `Compiler/Selectors.lean` via the vendored unrolled Keccak engine in `Compiler/Keccak/`.
- **Mitigation**: CI cross-checks against `solc --hashes`, selector fixtures, and fixed selector examples.

### 4. Linked Yul Libraries
- **Role**: External functions injected at compile time (e.g., Poseidon hash).
- **Trust**: Semantic correctness of linked code. Compiler validates names, arities, collisions.

### 5. Mapping Slot Derivation
- **Role**: `keccak256(abi.encode(key, baseSlot))` for Solidity-compatible storage (`activeMappingSlotBackend = .keccak`).
- **Trust**: external keccak implementation (`ffi.KEC` via EVMYul FFI, paired with kernel-computable `solidityMappingSlot` and `solidityMappingSlot_lt_evmModulus` in `Compiler/Proofs/MappingSlot.lean`) + standard computational collision-resistance assumptions on accessed keys (same trust class as Solidity/EVM). Proof theorems never assume global pair injectivity over all `2^512` in-range `(base, key)` pairs; instead they scope non-aliasing to the finite accessed footprint via `CollisionFreeOn`, `mappingSlot_pair_eq_of_collisionFreeOn`, `StorageSlotNonAliasCertificate` (`Compiler/Proofs/MappingSlot.lean`), and `LayoutNonAliasOn` (`Compiler/Proofs/Storage/MappingCoherentAllKeys.lean`; see `Th0rgal/lean-specs#1`, `06222a8b073b315c50c60808c3a7141508b9f27c`).
- **Mitigation**: Abstraction-boundary CI, selector/hash cross-checks.
- **Audit surface**: machine-readable trust reports now emit the explicit primitive assumption `keccak256_memory_slice_matches_evm` whenever a contract uses `Expr.keccak256`.
- **Source-semantics realization**: the executable source interpreter
  (`Compiler/Proofs/IRGeneration/SourceSemantics.lean`) now evaluates
  `Expr.keccak256 offset size` via `keccakMemorySlice` — reading the `RuntimeState`
  word view at `offset, offset + 32, …`, concatenating big-endian, truncating to
  `size`, and hashing with the in-tree `KeccakEngine.keccak256` (previously it
  returned `none`/revert). `mstore`, `calldatacopy` and `returndatacopy` write
  physical bytes and recompute that word view, so after them the slice is the
  physical bytes at any offset. The trust assumption
  `keccak256_memory_slice_matches_evm` is the faithfulness of that memory slice. See AXIOMS.md
  "Kernel-computable source-semantics `keccak256(offset, size)`".

### 6. EVM/Yul Semantics and Gas
- **Role**: Runtime execution model.
- **Status (native transition complete)**: native builtin dispatch lives in `Compiler/Proofs/YulGeneration/Backends/EvmYulLeanBuiltinSemantics.lean` and `Compiler/Proofs/YulGeneration/Backends/EvmYulLeanNativeLowering.lean`; `EvmYulLeanBridgeLemmas.lean` records native routing facts for the 36 covered builtin cases, including 25 universal pure bridge theorems. All pure bridge cases are now covered by universal symbolic lemmas. The legacy runtime-oracle stack and builtin comparison oracle have been removed as part of the EVMYulLean transition (DoD-5). The public EndToEnd composition surface in `Compiler/Proofs/EndToEnd.lean` targets native `EvmYul.Yul.callDispatcher` execution through `Compiler.Proofs.YulGeneration.Backends.EvmYulLeanNativeHarness`: the public surface is `nativeResultsMatchOn`, `sourceResultMatchesNativeOn`, the source/native result-composition theorem over that native result surface, and the concrete SimpleStorage native theorem. The fuel-indexed `nativeIRRuntimeMatchesIR` seams are file-local. Gas is not modeled.
- **Trust boundary (EVMYulLean EndToEnd target)**: For the native EndToEnd path, the runtime authority is EVMYulLean dispatcher execution after Verity Yul is lowered by the native harness and projected onto the observable result surface. There is no longer a legacy preservation/equivalence stack; only the native chain remains.
- **Fork dependency**: Verity pins [`lfglabs-dev/EVMYulLean`](https://github.com/lfglabs-dev/EVMYulLean), a fork of [`NethermindEth/EVMYulLean`](https://github.com/NethermindEth/EVMYulLean). The pinned commit is recorded in `lake-manifest.json` under the `evmyul` package. The exact divergence from upstream is enumerated in [`artifacts/evmyullean_fork_audit.json`](../artifacts/evmyullean_fork_audit.json), regenerated by `scripts/generate_evmyullean_fork_audit.py` and validated by `make check`. As of the current pin, the fork is 37 commits ahead of `upstream/main` and 0 behind. Most audited changes are non-semantic (visibility, FFI-body exposure, Lean 4.22/4.24/4.31/4.36/4.37.1 compatibility, proof-facing layers, tests, CI, and keeping precompile test fixtures from running Python at module initialisation), and upstream Ethereum conformance test coverage applies transitively to them. Five are EVM/Yul-conformance fixes to the Yul semantics, each citing its EIP or Solidity Yul spec and tests in the audit: Yul `primCall` EIP-214/frame restoration, an out-of-bounds `RETURNDATACOPY` halts (EIP-211), `REVERT` carries the bytes it returns (EIP-140), a reverted child call exposes them as the caller's returndata and output (EIP-211), and pure Lean Keccak-f[1600] sponge plus Yul `Checkpoint`/`leave`/lazy-`switch`/zero-initialized-return conformance (#20). In addition to the `make check` validation, a weekly scheduled GitHub Actions workflow ([`.github/workflows/evmyullean-fork-conformance.yml`](../.github/workflows/evmyullean-fork-conformance.yml)) runs `make test-evmyullean-fork`, which re-verifies the fork audit artifact against `lake-manifest.json`, checks the EVMYulLean native lowering report, rebuilds the native transition harness, rebuilds the public EndToEnd EVMYulLean target, and rebuilds the native builtin routing lemmas together with the native bridge smoke tests and 0 concrete bridge tests, surfacing any upstream drift as a red workflow plus an automatically opened or updated GitHub issue for scheduled/manual failures.
- **Remaining gap for whole-program retargeting**: The public EndToEnd native surface is in place, but the per-`BridgedStraightStmt` IR↔native observation-equivalence framework that would land truly unconditional S1–S8 / F2/F4/F6/F7 / true S8 has not been built yet — that work is multi-week and tracked separately. The external-call/function-table family now has function-table-aware closure scaffolding in `Compiler/Proofs/YulGeneration/Backends/EvmYulLeanCallClosure.lean` (per-family source-level predicates, per-family `compileStmt`/`compileStmtList` closure theorems, `ECMBridgeable` per-module obligation, and a `BridgedStmts`-preserving `pfx ++ sfx` composition lemma); end-to-end wiring through `SupportedFragment`/`SupportedSpec` for whole contracts using these constructors is the next milestone.
- **Implication**: Semantic correctness does not imply gas-safety.
- **Proxy note**: `delegatecall`-based proxy / upgradeability flows still sit outside the current native verified runtime model. Archive `--trust-report` and use `--deny-proxy-upgradeability` when proxy semantics must remain outside the selected verified subset (issue `#1420`). The gate sees the `Expr.delegatecall` expression, a `delegatecall` mechanic declared by an `unsafeYul` fragment, and the Solidity importer's closed `YulMemoryDelegateCall` transport (`target.delegatecall(data)`, inline-assembly `delegatecall(...)`, `address(this).delegatecall(data)`), which Denote runs against an unknown callee (the byte-call adversary commits an arbitrary world; a runtime target equal to the executing account with a configured self-dispatcher runs this contract's own entry points, exact only while the account's code is this contract) and which the trust report lists under `notModeledProxyUpgradeability` at its usage site. It does not see a `DELEGATECALL` made by `Calls.selfDelegateMulticallBytes` (reported as an assumed module instead, although it too is exact only while the account's code is this contract), by an `Expr.intrinsic` lowered to the Yul builtin, by an `unsafeYul` fragment that does not declare the mechanic, or by a hand-written module: check those by hand (issue `#3282`).

### 6b. Modeled-callee `linked_contracts` bindings

- **Role**: A `linked_contracts name : IFace := Callee` section tells the
  model plane that an interface-typed value is the named `verity_contract`.
- **Trust**: model-level assumption that the runtime address holds that
  contract. There is **no bytecode claim**: compilation-model lowering of a
  bound call is the same ABI/ECM call as an unbound interface call.
- **Semantics**: hops in `Verity.MultiContract.MultiWorld` (`ModeledCall.lean`).
  The executable plane of a bound call is `Contract.hopCall` /
  `Contract.hopCallView`: every word-valued storage channel is namespaced
  per contract across a distinct-address hop — scalar slots move through
  `StorageKey.contractSlot`, and address slots, transient slots and all
  mappings (`addr` / `transient` / `map` / `mapUint` / `map2` /
  `mapChain` / `transientMapChain`) through
  `StorageKey.scoped` (G24, #2440; `ContractState.switchSlotWorld`,
  `enterHop_readAddrSlot` / `enterHop_readMap` / …,
  `exitHop_enterHop_storageWords_plain`). A callee never sees or clobbers the
  caller's same-numbered address slot or mapping entry. Success commits the
  callee world, revert restores the pre-call snapshot, and view hops discard
  callee writes. Unbound interfaces still use the adversary-oracle stub.
  **Remaining boundary**: `storageArray` (dynamic-array storage, a separate
  `ContractState` field) is *not* namespaced and stays global across hops,
  so a cross-contract statement that reads a dynamic array inside a hop is
  not sound in this plane.
  Named-callee bindings cannot be cyclic (the callee must be declared
  first); cyclic pairs use `deferred` bindings (below). `callEntry` is
  unchanged (still rejects `caller = callee`); self-calls use the isolated
  CALL-shaped `selfCallEntry` / `Contract.selfCall`.
- **Public getters (G23, #2439)**: a bound typed call whose method names a
  public storage field of the callee (Solidity auto-generated getter) lowers
  to `Contract.hopCallView target (<typed read of that field>)`:
  `getStorage` (Uint256; a `Bool` interface return decodes the 0/1 word as
  `word != 0`, the same decoding `ExternalResult Bool` applies to an ABI
  word), `getStorageAddr`, `getMapping`, `getMappingUint`, `getMapping2`.
  Packed, transient, and other field shapes are rejected at elaboration.
  The compilation-model lowering is unchanged (ABI getter call).
- **Deferred bindings (G15, #2415)**: `linked_contracts name : IFace :=
  deferred` binds an interface to a contract declared later (cyclic
  pairs). No callee body is linked: executable typed calls keep the ABI
  external-call lowering (`external*CallContractWordsTo` / effect variants)
  but always consume the threaded `ExecutableCallContext` (the enclosing
  function, and every helper that transitively calls it, takes the context
  binder like a reentrancy-window function; it never falls back to the fixed
  stub). **Trust boundary**: a deferred call is only as faithful as the
  responder the proof instantiates the context with. With
  `ExecutableCallContext.stub` it returns the fixed stub word (unchanged
  behaviour). The faithful responder is
  `AdversaryModel.withViewLinks` / `ExecutableCallContext.withViewLinks`,
  which answers selected static sites (keyed by interface method name and
  target address) by running a linked Verity body in `Contract.hopCallView`;
  `Contracts.externalStaticCallContractWordsTo_withViewLinks` proves the call
  then returns exactly the decoded hop words and leaves caller storage
  unchanged. `AdversaryModel.withLinks` / `ExecutableCallContext.withLinks`
  extends this to state-changing sites: a linked `.call` site runs the body
  in `Contract.hopCall` at the target (success commits the post-hop state,
  with one caller-controlled journal entry; a reverting body answers
  `.revert []` and supplies the hop's payload bytes as `revertBytes`, so the
  typed call reverts with the caller state restored, re-raising the linked
  body's payload bytes exactly).
  Fidelity: `Contracts.externalCallContractWordsTo_withLinks`,
  `Contracts.externalCallEffectWordsTo_withLinks` (requiring
  `s.codeSize target.toNat ≠ 0` so the target holds deployed code, matching the
  compiled pre-call `extcodesize` guard),
  `Contracts.externalStaticCallContractWordsTo_withLinks` (each with
  `_revert`). The hop installs `msgValue := 0` (typed interface calls carry
  no value). Unlinked mutable sites are still answered by the base
  adversary. Compilation-model lowering is unchanged.
- **Context forwarding into bound callees (G26)**: a bound hop into a callee
  function that takes the `ExecutableCallContext` (it reaches a `deferred`
  link or opens a reentrancy window) forwards the caller's context. The
  caller itself then takes the context binder (same propagation as deferred
  calls, through the helper fixed point), so the callee's nested calls are
  never answered by the fixed stub merely because the caller had no external
  call of its own. Bound hops into context-free callees and storage-field
  getters keep the context-free signature.
- **Mutable typed tuple calls (G14 residual)**: `let (a, b) ← s.m x` on a
  state-changing interface method (static single-word returns). Bound
  (named): `Contract.hopCall target (Callee.m x)` (callee revert bubbles);
  unbound / deferred: the mutable ABI external call with arity = number of
  results, answered by the threaded context. Compilation model:
  `Compiler.Modules.Calls.withReturnsModule` (ABI `call`, requires
  `returndatasize >= 32 * n`, binds word `i` to result `i`; trust surface
  `abiBoundary`, assumption `external_call_abi_interface`). View tuple calls
  keep the static oracle-summary ECM.
- **Void typed-interface code-existence guard (#3015)**: statement-position
  void typed-interface calls (`Compiler.Modules.Calls.noReturnModule`, both
  `call` and `view` `staticcall`, and `Compiler.Modules.Calls.abiCallModule`
  with `AbiCallReturnShape.words []`) check `iszero(extcodesize(target))` and
  revert with empty data (`revert(0, 0)`) before allocating/encoding memory or
  executing `call` / `staticcall`, matching `solc` 0.8 high-level void calls
  and `solidity_import`'s void-call lowering (#2842). In the executable plane,
  `Contracts.externalCallEffectWordsTo`,
  `Contracts.externalStaticCallEffectWordsTo`, and
  `Contracts.externalCallAbiTo` (when `arity = 0`) likewise revert with
  `RevertPayload.empty` without invoking the adversary when
  `state.codeSize target.toNat = 0`. Whether a non-empty code account actually
  implements the declared ABI method remains covered by
  `external_call_abi_interface`.
- **Canonical narrow return-word validation (#3016)**: typed-interface calls
  returning narrow static types (`Bool`, `Address`, `uint8`/`uint16`/`uintN`
  for `N < 256`, `intN` for `N < 256`, `bytesN` for `N < 32`, `enum` with
  `memberCount`, and narrow `newtype`s — including composite/tuple leaves and
  discarded `_` tuple slots) validate every bound 32-byte return word against
  its canonical `solc` 0.8 ABI coder v2 encoding (`Compiler.Modules.Calls.ReturnWordCheck`
  in `withReturnModule`, `withReturnsModule`, `abiCallModule` `.words`,
  `typedReadWordSummaryModule`, and `typedReadWordsSummaryModule`) and revert
  with empty data (`revert(0, 0)`) on malformed words before any post-call
  storage writes commit, instead of silently normalizing dirty words.
  Full-width `uint256`, `int256`, and `bytes32` return words are unchanged.
  In the executable plane, `ExternalResult.validWords` (and the macro's
  `withDeclaredExternalResultDecoder` validator) mirrors the same per-leaf
  check in `Contracts.externalCallContractWordsTo`,
  `Contracts.externalStaticCallContractWordsTo`, and
  `Contracts.externalCallAbiTo`, reverting with `RevertPayload.empty` on
  malformed narrow words. Enum-valued typed-interface returns, previously
  rejected at elaboration, are admitted with this check (`lt(word, memberCount)`,
  the same empty revert as `solc`'s `validator_revert_t_enum`); enum-valued
  `linked_externals` results stay rejected. On-chain parity against `solc` 0.8
  is checked by `test/NarrowReturnValidationSmoke.t.sol`.
- **ABI-frame typed-interface calls (#1982 progress)**: a method taking
  `Bytes` or returning `(Bool, Bytes)` lowers to
  `Compiler.Modules.Calls.abiCallModule` (Solidity head/tail calldata, pre-call
  `extcodesize(target) > 0` check when the return shape is empty, exact
  revert bubbling, solc's `(bool, bytes)` returndata checks; trust surface
  `abiBoundary`, assumption `external_call_abi_interface`), `view` methods
  included (`staticcall`, no oracle summary). The executable plane journals
  `Contracts.abiCallBytes selector args` (`Contracts.abiCallSite_journal`,
  `Contracts.externalCallAbiTo_journal`,
  `Contracts.externalCallAbiBoolBytesTo_journal`), answered by the threaded
  context; that the compiled Yul sends exactly these bytes is assumed, and
  tested against Solidity (`test/InterfaceBytesCallSmoke.t.sol`). Executable
  returndata stays word-granular, and `revertBytes` reverts with exactly the
  returned bytes there (`.raw`); the smoke pins them against the compiled
  code's revert data (`testInnerCallFailureRevertsWithItsData`).
- **Runtime-target dispatch and G25 (one interface, several runtime
  contracts)**: a bound hop always runs at the call's runtime target
  address. A receiver named after a binding selects it; otherwise the
  interface's bindings decide: one binding, or several bindings that all
  resolve to the same callee contract, run that callee's body at the
  runtime target (two tokens of one contract type stay distinct through
  per-address namespacing); several `deferred` bindings use the deferred
  lowering; bindings to different callees, or a mix of named and `deferred`
  bindings, **fail closed** at elaboration. **Trust boundary (author rule)**:
  a named binding asserts that every target of that interface holds the
  named contract. If one interface is called on addresses that hold
  different contracts, use `deferred` and instantiate the context with
  `withLinks` (or `withViewLinks`) keyed by target address
  (`links "IFace.method" target`).

### 7. External Call Modules (ECMs)
- **Role**: Reusable typed external call patterns (ERC-20 writes/reads including `totalSupply`, ERC-4626 preview/conversion helpers plus `totalAssets`, `asset`, `max*` limit reads, and `deposit`, oracle reads, precompiles 0x01 / 0x02 / 0x06 / 0x07 / 0x08 — `ecrecover`, `sha256`, BN254 `bn256Add`, `bn256ScalarMul`, `bn256Pairing` — callbacks, and same-contract `selfDelegateMulticallBytes`).
- **Trust**: Each module's `compile` produces correct Yul. Bug in one module doesn't affect others. `selfDelegateMulticallBytes` is an explicitly trusted ECM boundary under `self_delegate_multicall_bytes_revert_bubbling`: the compiler emits concrete bounds checks for ABI element offsets, including a pre-add overflow guard before forming the calldata head offset, but full non-empty multicall revert-bubbling semantics are not yet machine-proven. First-class self-delegate sequences (`Verity.MultiContract.denoteSelfDelegateCalls`) are ordinary Lean functions: success threads one world, failure/revert restores the sequence-entry world and records returndata; they do not discharge the ECM assumption. There are 0 custom Lean axioms; mapping coherence uses explicit finite-footprint non-alias hypotheses.
- **Mitigation**: Axiom aggregation at compile time (`--verbose`), machine-readable trust-surface emission via `--trust-report <path>`, and a fail-closed verification gate via `--deny-unchecked-dependencies` when unchecked foreign surfaces must be excluded. See [docs/EXTERNAL_CALL_MODULES.md](EXTERNAL_CALL_MODULES.md).
- **Summary conformance bridge**: `Verity.Core.Model.SummaryBridge` defines `Conforms`, connecting `StatefulExternal.Summary` (the typed ECM interface contract) to the executable `AdversaryModel` boundary: caller proofs may quantify over summary-conforming adversaries, in which case each summary's `pre`/`post`/`revert` relations and its declared mutability become *proof obligations on the modeled adversary*, not axioms. The staticcall no-external-mutation law is derived from conformance. An adversary's `failure` response carries no summary obligation (opaque exceptional failure; never committed). Whether a given real callee satisfies its summary remains the per-summary trust assumption listed via `assumptionNames`.
- **Caller-frame preservation**: The EVM frame condition (external `CALL` cannot mutate caller storage / transient storage / memory outside the declared output buffer) is now a *theorem* of `Verity.EVM.Frame` rather than an assumption. Downstream proofs consume `external_call_preserves_caller_storage` etc. directly. The abstract memory model used by these theorems is `Verity.EVM.MemoryModel`; the solc memory-layout schema and call-buffer-disjoint-from-heap result are in `Verity.EVM.Layout`. EvmYul ↔ abstract-model correspondence remains the open follow-up.
- **Value-carrying ECM `selfBalance` debit (#2561)**: `ExternalCallModule` carries optional `targetArg` and `valueArg` indices (`some 0` and `some 1` on `callWithValueModule`, `callWithValueBytesModule`, `bubblingValueCallModule`, and `bubblingValueCallNoOutputModule`). Both `Contracts.ecmCallTypedWords` (`ecmDo`) and `Verity.Core.Model.DenoteFunctionCalls.execStmtWithCalls` debit `selfBalance` via `debitSelfBalance` before entering `commonExternalCall`, reverting when `selfBalance < value`, rolling back the debit on call failure, and preserving `selfBalance` on self-calls (`target == thisAddress`).

### 8. Lean Kernel
- **Role**: Proof checker soundness. Foundational assumption for all Lean-based verification.
- **Native decision proofs**: none. The `native_decide` count across `Verity/`,
  `Compiler/` and `Contracts/` is 0, tests and smoke modules included, and
  `scripts/check_lean_hygiene.py` rejects new occurrences. The in-kernel axiom
  audit (`scripts/VerityUnionAxioms.lean`) allows only `propext`,
  `Classical.choice` and `Quot.sound` with an empty `native_decide` origin list,
  so it accepts neither `Lean.ofReduceBool` nor a generated
  `…._native.native_decide.ax_<digits>` constant in the verified population. Executable checks use `#guard`: they are tests evaluated
  by the Lean interpreter at elaboration time, not kernel-checked theorems.
- **Lean 4.31 kernel string facts**: The closed scratch-name facts
  `Compiler.CompilationModel.compatScratch_startsWith_reserved` and
  `Compiler.CompilationModel.compatScratch_not_internalImmutable` are proved
  with Lean 4.31's public `String.startsWith_string_iff` and
  `String.startsWith_string_eq_false_iff` lemmas followed by kernel `decide`.
  They remain grouped in
  `Compiler/CompilationModel/ReservedScratchNames.lean`, and no longer add
  `Lean.ofReduceBool` or `Lean.trustCompiler` to the trust surface.

### 9. Macro Elaborator (`verity_contract`)
- **Role**: Generates both EDSL `Contract` monad value and `CompilationModel` from one syntax tree.
- **Status**: Trusted unverified metaprogram ([Verity/Macro/Translate.lean](../Verity/Macro/Translate.lean)).
- **Risk**: A translation bug would silently cause EDSL and CompilationModel to diverge.
- **Mitigation**: The generic Layer 2 whole-contract theorem, macro-generated `_semantic_preservation` body-alignment checks, and differential tests catch divergence on the current contract set.

### 10. Local Unsafe / Refinement Obligations
- **Role**: Let a function or constructor declare a localized proof obligation for an unsafe/assembly-shaped boundary without marking the whole contract as opaque.
- **Status**: Surfaced explicitly in `--trust-report`, `--verbose`, and `proofStatus.*.localObligations`.
- **Mitigation**: `verity-compiler --deny-local-obligations` fails closed on any obligation that remains `assumed` or `unchecked`.

### 10a. Raw Yul Escape Hatch
- **Role**: Model ad-hoc handwritten Yul through `Stmt.unsafeYul` and
  `UnsafeYulFragment` when the surface is only a single instruction or otherwise
  too local to justify a first-class `Stmt` constructor.
- **Status**: Raw Yul fragments lower through the single
  `unsafeYulToEVMYul` bridge and carry their own mechanics, termination
  metadata, and local obligations. The bridge emits comment-only provenance
  markers around each fragment; checked-arithmetic optimization treats those
  marked regions as opaque and copies them unchanged. Raw memory reverts use
  `UnsafeYulFragment.rawRevert` through `Stmt.unsafeYul`.
- **Mitigation**: Keep common typed primitives such as `mstore` and
  `calldatacopy` first-class only when Verity has stable semantics and they are
  useful for proofs. Treat other raw Yul as an explicit trust-report surface,
  and use `--deny-local-obligations` / low-level deny gates for strict builds.
- **Reference**: See [docs/LOW_LEVEL_YUL.md](LOW_LEVEL_YUL.md).

### 11. Consumer-Declared Intrinsics
- **Role**: Let downstream packages bind a source-level Verity function to a
  target EVM opcode or Yul builtin without adding opcode-specific code to
  Verity. The first use case is Tamago's EIP-7939 `CLZ` binding, which lowers
  to `verbatim_1i_1o(hex"1e", x)`.
- **Trust**: While an intrinsic obligation is `assumed`, the consumer owns the
  claim that the declared Lean `semantics` matches the emitted opcode on the
  selected chain fork. The declaration records the obligation in the consumer
  namespace next to the generated semantic wrapper, and the consumer must
  document it in its repository rather than treating it as a Verity project-level
  axiom. In a contract body, a call to the generated wrapper and the explicit
  `intrinsic_<fork>` form both compile to the declared lowering and both take
  `semantics` as their EDSL meaning; the compiled code never embeds `semantics`.
- **Status**: This change introduces a generic intrinsic lowering path and
  keeps Verity's own `AXIOMS.md` at zero project-level axioms.
  `min_fork` checks are enforced against the compiler target fork, defaulting
  to Cancun because the pinned EVMYulLean fork declares
  `EvmYul.TargetSchedule := "Cancun"`. Machine-readable intrinsic trust-report
  entries remain follow-up hardening. The Verity-owned proof fragment now
  covers intrinsic argument scope accounting, generic verbatim/builtin lowering
  shape, fork-order facts, arity rejection, and fail-closed exclusion from the
  current end-to-end proven fragment; it does not assert any opcode semantics.
- **Mitigation**: Audit every `verity_intrinsic` declaration in consumer code.
  Check opcode bytes, fork requirement, semantic edge cases, and the obligation
  status. Fork enforcement is fail-closed: a contract targeting a fork lower
  than an intrinsic's `min_fork` errors unless
  `--allow-future-fork-intrinsics` is passed.
- **Reference**: See [docs/INTRINSICS.md](INTRINSICS.md).

### 12. Yul Stack Spill Pass (`TempReuse`)
- **Role**: After Yul emission and before `solc`, `Compiler/Yul/TempReuse.lean` rewrites blocks
  with more than `--max-stack-locals` (default 12) `let` bindings: it turns some `let`s into
  assignments to dead stack variables of the same block, and moves others to fixed 32-byte memory
  words from `0x1000` (`mstore(slot, rhs)`, uses become `mload(slot)`). Two entry points split
  by compile path:
  - `writeContract` (`Compiler/CompileDriverCommon.lean`, every contract the CLI compiles) calls
    `reuseAndSpillTempsStaticObject` (whole-section static memory gate on deploy and runtime
    code);
  - `Compiler.emitYulSpilled` (`Compiler/Codegen.lean`, Solidity import model drivers) calls
    `reuseAndSpillTempsDispatchedObject` (whole-section static gate on deploy code, and
    whole-section or per-dispatch-case gate on runtime code).
  Its output is what `solc` compiles, so it sits between the Layer 3 Yul and the bytecode.
- **Trust**: Trusted and tested only. No theorem states that the rewritten Yul means the same as
  the emitted Yul. Not proven: the choice of slots and dead variables (`findFreeSpillSlot`,
  `findDeadStackVar`, liveness by syntactic use), the nested-block slot rule, the handling of
  functions, loops and `for` initialisers, the whole-section and per-dispatch-case static memory
  gates (`sectionMemoryStaticBelow`, `caseMemoryFreePtrSafe`), the checked-allocation pattern
  and 256-bit wraparound bounds, and the absence of overlap between spill words and the program's
  own memory (including `[64, 96)` and heap allocations). `reuseBlockTemps_eq_self_of_le` and
  `applyTempReuseToObject_eq_self_of_le` are about functions no compile path calls;
  `reuseDeadLetStep_eval_eq` and `spillLetStep_eval_eq` are single-step lemmas over a word-keyed
  toy state; the `computedSpillBase` theorems in `Compiler/Codegen/Profile.lean` are about a
  spill base no compile path uses.
- **Bound (fail-closed static gates)**:
  - *Whole-section static gate (`reuseAndSpillTempsStaticSection`, used by `writeContract` and
    first tried by `emitYulSpilled`)*: a code section is rewritten as a whole only when every
    memory access in it, its functions included, has a literal address and literal length ending
    at or below `0x1000`, `msize` is unused, and every call is a memory-free builtin (including
    `loadimmutable` and `clz`) or a function defined in the section (`sectionMemoryStaticBelow`).
    The free-memory pointer is never changed.
  - *Per-dispatch-case gate (`reuseAndSpillTempsDispatchedSection`, fallback for `runtimeCode` in
    `emitYulSpilled`)*: runs only when the runtime section matches the exact
    `[funcDefs..., mstore(64, 128), buildSwitch]` shape emitted by `CodegenCommon.runtimeCode`,
    every helper `funcDef` stays statically within `[0, 64)`, and `noSelectorDefault` does not
    assign `__has_selector`. Each selector arm and each whole default (`fallback`/`receive`) arm
    is checked independently and rewritten only if it unconditionally halts the call frame
    (`stmtsAlwaysTerminate`) and satisfies either `stmtsMemoryStaticBelow 0x1000` (free pointer
    untouched) or `caseMemoryFreePtrSafe`:
    1. When at least one word spills (`highWater > 0`), `mstore(64, highWater)` is prepended at
       case entry only; no `mstore(64, ...)` inside the case body is ever rewritten, and any
       literal write overlapping `[64, 96)` marks `fpClean := false` (never restored on that
       path).
    2. Static memory accesses must end at or below `0x80` (`128`, the unspilled initial free
       pointer, so shifting the heap from `128` to `highWater` cannot change aliasing between
       static slots and heap allocations), and static reads must be disjoint from `[64, 96)`
       (checked semantically via `litConstExpr`, including hex literals and constant `add`s) unless
       all 32 bytes `[64, 96)` were overwritten on every path reaching the read.
    3. Free-pointer locals (`let p := mload(64)` while `fpClean`) may appear only in the checked
       allocation idiom and as heap address bases `p + offset` with `offset` and access length
       proven `< 2^64` (preventing 256-bit wraparound onto `[0, highWater)` and forbidding
       pointer leaks via `sstore`, `mstore` values, `return`, `log` topics, or comparisons).
    4. Updates `mstore(64, next)` are accepted only in the compiler's checked-allocation idiom
       (`next ≤ 2^64 - 1` and `next ≥ base`, reverting otherwise) outside `for` loops, with an
       allocation size upper bound `ub < 2^64` such that the cumulative path ceiling
       `maxFp + ub ≤ 2^64 - 1` starting from `maxSpillHighWater = 2^32` (guaranteeing the
       `2^64 - 1` overflow guard never fires in spilled code when unspilled code would succeed);
       non-call `.exprStmt`s (including Yul `break`, `continue`, and `leave`) and `.leave` are
       rejected and excluded from `stmtsAlwaysTerminate`.
  - Any section or dispatch case that fails its gate reaches `solc` unchanged (no dead-variable
    reuse either), so a case that remains too deep fails closed with `StackTooDeep`. Function
    bodies and `for` initialisers never spill, and a `for` initialiser never reuses its own
    variables.
- **Not preserved**: gas. A spilling section or case expands memory to at least its highest spill
  word (about 4.1 KB, or higher when heap allocations start from `highWater`) and executes extra
  `mstore`/`mload`s, so `gas()` and out-of-gas behaviour can differ from the emitted Yul (see
  "EVM/Yul Semantics and Gas": gas is not modeled).
- **Mitigation**: `Compiler/TempReuseAndLinkerTest.lean` spill cases (static and dispatched gates, positive
  per-case heap spill next to an unspilled dynamic return, `loadimmutable`/`clz`, negative
  reproducers for in-case `mstore(64, 128)`, 256-bit wraparound, observable `mem[64]`, inner
  switches / non-terminating cases, static-`128` vs heap aliasing, near-`2^64` checked-allocation
  reserve bounds, `break`/`continue`/`leave` non-local exits, and `msize`), the Foundry regressions
  `test/SpillReturnArraySmoke.t.sol`, `test/SpillStaticMemorySmoke.t.sol`, and
  `test/SpillFreeMemorySmoke.t.sol`, `Contracts/SolidityImportSmoke/DispatchedSpillChecks.lean`
  and `scripts/solidity_differential/check_dispatched_spill.py` (`emitYul` vs `emitYulSpilled` on
  `anvil`), the Solidity import differential campaigns, and `solc` itself, which rejects any
  unchanged case that is still too deep.
- **Reference**: [LOW_LEVEL_YUL.md](LOW_LEVEL_YUL.md#yul-temporary-slot-reuse-and-scratch-memory-spilling---max-stack-locals).

## Semantic Caveats

### Wrapping Arithmetic
`Uint256` arithmetic is **wrapping modulo 2^256**, matching the EVM. This is
proven, not assumed (see `Compiler/Proofs/ArithmeticProfile.lean`). Checked
operations (`safeAdd`, `safeSub`, `safeMul`, `safeDiv`) are available for
explicit overflow and division-by-zero protection.

The unsigned Solidity-0.8-style `addPanic`/`subPanic`/`mulPanic`/`divPanic` bind forms
use the closed `PanicCode` domain: the macro emits a matching failure predicate
plus `Stmt.panic .arithmeticOverflow` or `Stmt.panic .divisionByZero`, which
compiles to the canonical 36-byte `Panic(uint256)` ABI payload (selector
`0x4e487b71`, followed by code `0x11` or `0x12`). Direct Lean helper execution
reverts with the same `Panic(uint256)` payload (`ContractResult.revert (.panic code)`).
`Compiler.Proofs.IRGeneration.PanicPayloadIR` proves the complete physical
poststate after the two overlapping stores, including all overlapping word
observations, and the revert result for every in-range code and both typed
constructors. The former isolated-word-map result is not valid for physical
memory. The IR interpreter records the bytes of `revert(offset, size)` from
physical memory (`IRState.revertData`, carried to `IRResult.revertData`), so the
panic poststate includes the 36 returned bytes and the regression tests check
that a `revert(0, 0)` after the same stores returns none. The source-to-IR
theorem does not yet compare these bytes. Separately,
`Compiler.Proofs.YulGeneration.PanicPayloadBytes` proves the exact 36-byte
payload for the emitted panic AST, using EVMYulLean's byte-addressed `mstore`
and `evmRevert` operations for arbitrary initial memory. This local fragment
states the bytes that the native Yul revert exception now carries
(`Exception.Revert data`, projected into `YulResult.revertData` and compared
with `IRResult.revertData` by `nativeResultsMatchOn`); it is not a
proof of full native Yul execution or solc-generated bytecode. These proofs are
kernel-checked and introduce no new axiom or native-code reduction dependency.
General runtime panics and enum guards such as `0x21` remain on
the raw `Stmt.panicCode Expr` path; raw lookalikes are not optimizer evidence.

This does not widen the current generic whole-contract proof fragment:
typed and raw panic statements remain excluded by its typed-revert
effect-surface gate. Separately, the post-codegen `CodegenCommon` peephole that
replaces the exact pair of adjacent statements—a guarded typed panic followed
by its arithmetic result binding, together forming the guard/panic/arithmetic
sequence—with the corresponding checked helper call is not covered by an
end-to-end preservation theorem. Its present assurance is fail-closed
structural matching plus positive and negative feature tests.
The `compiler-regressions` CI job explicitly builds `Compiler.PanicCodeRegressionTest`,
and the workflow sync specification requires that step. CI enforcement does not
replace the missing optimizer-preservation theorem.
All four rewrites require numeric-literal or variable-reference operands;
calls and compound expressions are excluded to preserve operand evaluations.
ECM regions are inspected automatically, without an author opt-in. Each emitted
deployment/runtime section independently requires exactly one canonical definition
of all four arithmetic and both panic helpers and no conflicting bindings, including
nested locals, parameters, returns, and functions. ECM does not itself insert
helpers. Explicit unsafe-Yul regions stay opaque, matches cannot cross region
markers, and malformed regions disable the pass. Reserved ECM marker text in
module output forces opacity. The ECM wrapper lemma preserves bridge syntactic
support, not execution semantics; these checks introduce no new proof claim.
This is an existing compiler-validation boundary whose behavior changed with
the structured-panic migration; it introduces no new Lean axiom. See
[docs/ARITHMETIC_PROFILE.md](ARITHMETIC_PROFILE.md).

### Revert-State Modeling
High-level semantics can expose intermediate state in reverted computations. EVM reverts discard state. Contracts should use checks-before-effects. See [REVERT_STATE_MODEL.md](REVERT_STATE_MODEL.md).

### Top-Level Transaction Rollback (`denoteTransaction`)
`Verity.Core.Model.CallProgramRollback.denoteTransaction` restores the pre-transaction caller world on a top-level `.revert` *by construction*: the `denoteTransaction_revert_*` theorems characterize this wrapper's behavior, they do not derive rollback from lower-level EVM semantics. That the EVM's actual transaction-revert behavior matches this model (full world restoration, gas remains charged, returndata exposed) is a trusted modeling assumption, on par with §6 (EVM/Yul Semantics).

### External-Call Gas Discipline (short-term model)
`Verity.Core.Model.GasCoupling` ties the modeled callee cost to the call's gas allowance: a `GasFaithful` adversary can only succeed within the allowance, must fail (never commit) when over budget, and cannot claim more gas than forwarded. Failure causes (`outOfGas` vs. opaque exceptional halt) are modeling artifacts: `denoteCall_congr`/`denote_congr` prove observations are determined by the adversary's responses alone, so causes cannot leak to the caller — matching the EVM's zero-success-bit observability. The caller-has-enough-gas-for-its-handler assumption is the explicit `CallerCoversAllowance` hypothesis. Opcode-level gas accounting (EIP-150, warm/cold, refunds, stipend) is out of scope for this model and remains a dedicated roadmap lane.

### Event Emission (preserved observable, scalar fragment)
Final-result event preservation — `encodeEvents source.events = ir.events` in
the transaction's observable result, not merely an intermediate state — is
**proven** for the scalar fragment by
`Compiler.Proofs.IRGeneration.Contract.compile_preserves_semantics_with_scalar_events`
and, for the guarded (`nonreentrant`-aware) pipeline, by
`Compiler.Proofs.IRGeneration.compile_preserves_semantics_guarded_with_scalar_events`
(`Compiler/Proofs/IRGeneration/GuardedScalarEvents.lean`; on the scalar
fragment every supported function is lock-free, so the guarded source
semantics provably collapses to the plain one). Outside the proven fragment:
- `Stmt.rawLog` emission is not modeled — this is what the machine-readable
  trust-report slice `notModeledEventEmission` and the `--deny-event-emission`
  gate flag.
- Declared `Stmt.emit` outside the scalar fragment (nested under
  `ite`/`forEach`, non-scalar or more than 3 indexed params, non-atomic
  args, or inside a function that carries a `nonreentrant` lock) is
  excluded by the support witness (`SupportedBodyInterfaceWithScalarEvents`)
  rather than reported in `notModeledEventEmission`: the boundary is
  machine-checked at the theorem surface, but the trust-report slice does
  **not** enumerate it — the slice only ever names `rawLog`.

### Executable EDSL memory, hashing and CREATE2

On the executable EDSL path (`Contracts/Common.lean`), memory is byte-addressed. Every
memory write (`mstore`, `calldatacopyLive`, `copyBytes`, `returndataCopyLive`, and a raw
call's output, `evmWriteOutput`) updates the physical bytes `ContractState.byteMemory` and
recomputes the word view `ContractState.memory` (`installPhysicalMemory`), so overlapping and
unaligned writes behave as on the EVM. The readers `mloadLive`, `keccak256Live` and a raw
call's calldata (`evmCalldata`, exactly `inSize` bytes, the last word zero-padded) read that
word view; in every `PhysicalMemory.Coherent` state (each state an EDSL write produces) they
read the physical bytes at any offset (`Contracts.ProofKit.mloadLive_physical`,
`keccak256Live_physical`, `evmCalldataWord_byte_physical`). A state that assigns `memory` directly is
not coherent, and the next write replaces its word view. `keccak256Live` hashes the slice
with the in-tree Keccak (`Compiler.Keccak.MemorySlice.keccak`), proved equal by `rfl` to the
proof IR's `abstractKeccakMemorySlice`. `copyBytes data dest`
/ `bytesLength data` copy and measure a `Bytes` parameter, or a `Bytes` member of a struct
parameter (`copyBytes s.field dest`, read through the checked dynamic-member helpers). `ecmCall
Create2SSTORE2.deployModule` returns the EIP-1014 address
(`Verity.Core.Model.Create2.create2Address` of `this`, the salt and the initcode hash);
the deployment's effects (deployed code, its constructor) are not modelled, and a failed
deployment (address 0 on the EVM) is not distinguished.

The proof IR (`execIRStmt`), the source semantics and the model (`Denote.execStmt`) write
memory the same way: `mstore` (`IRState.writePhysicalMemoryValue`,
`ContractState.writePhysicalMemoryValue`), `calldatacopy` and `returndatacopy`
(`IRState.copyPhysicalMemory`, `ContractState.copyPhysicalMemory`) update the physical bytes
and recompute the word view. In a coherent IR state (`IRPhysicalMemory.Coherent`, which
these writes produce) the IR's `mload` and `keccak256` read the physical bytes at any offset
(`IRPhysicalMemory.evalIRCall_mload_physical`, `evalIRCall_keccak256_physical`). The model's
raw calls (`DenoteFunctionCalls.evalExprCall`, `applyRawCall`) send exactly the `inSize`
physical bytes at `inOffset` (`readCallInput`) and copy exactly `min(outSize, returndata)`
output bytes into physical memory (`writeCallOutput`), as the EDSL's `evmCalldata` and
`evmWriteOutput` do. The byte-slice lemmas (`toBE`, `bytesBE_physical`, `physicalSlice`, …)
live in `Compiler/Keccak/PhysicalSlice.lean` and are re-exported by `Contracts.ProofKit`.
Not physical: the IR evaluates `mstore8` as a no-op, and the model's SHA-256 precompile
output (`DenoteSha256.writeDigest`) writes the word view only.
`calldatacopyLive` and the IR/model `calldatacopy` take calldata bytes from
`DynamicAbi.calldataByte` (`calldataPhysicalByte`), which reads the selector bytes 1-3 as
zero.
Checks: `MemoryHashSmoke`, `Create2AddressSmoke`, `UnalignedMemorySmoke` and
`IRMemoryCopySmoke` (executable checks against keccak256, the EIP-1014 vector and an
independent byte-array EVM memory, including Safe's selector-prefixed EIP-1271 call frame,
unaligned IR `calldatacopy`/`returndatacopy` and an unaligned model raw-call frame) and their
Foundry tests (compiled code against Solidity's `keccak256`, `vm.computeCreate2Address` and
shifted words, fuzzed).

### Canonical `StorageKey` backing (`ContractState.storageWords`)
Word-valued source storage is one map `StorageKey → Uint256`. The key is
an injective inductive (`slot` / `contractSlot` / `transient` / `addr` /
`map` / `mapUint` / `map2` / `scoped`); public accessors keep the old channel
names. `scoped c k` is contract `c`'s parked copy of a non-slot key `k` across
hops; it has no flat compiler-channel counterpart (`storageKeySlot` maps it to
`none`).
This is a representation change, not a new trust boundary: lens laws use
constructor injectivity. Solidity keccak slot derivation lives in
`Compiler.Proofs.Storage.MappingCoherence.storageKeySlot`. Address-,
uint-, and nested-address shadow-vs-flat agreement
(`MappingCoherent` / `MappingCoherentUint` / `MappingCoherentMap2`) is
defined there and proved for `defaultState` and for an aligned
`writeMap*`+`writeSlot` pair; other pairs require an explicit
non-alias hypothesis. A CompilationModel field list collapses to those
keys via `FieldStorageKey` (root plus typed `map`/`mapUint`/`map2`
entries). Address-keyed `mappingStruct` / `mappingStruct2` members
collapse to `mappingSlotLocation` / `nestedMappingSlotLocation`
(base mapping slot plus `wordOffset`). Compatibility `aliasSlots`
are extra compiler write targets; only the resolved head has a
`StorageKey`. bytes32-keyed maps collapse to `solidityMappingSlot`
of the 32-byte word; there is no `StorageKey.mapBytes32`. Mixed
All nine `MappingType.nested` key-type pairs collapse to
`abstractNestedMappingSlot`.
Packed subfields extract from the same `storageKeySlot` word; they
are not a different slot. For `width < 256` that extract is the
`compiledPackedRead` of the storage word. A named mapping field's
derived `storageKeySlot` is the flat slot `MappingCoherent*`
compares against, including a finite listed pair
(`MappingCoherentOn`). An unoccupied keccak-derived mapping slot
encodes as that shadow via `encodeStorageAt`. A lone flat
`writeSlot` keeps a listed pair coherent when the written word
is distinct from that pair's derived slot. A lone
`writeTransient` keeps every listed pair coherent because
transient keys are a different `StorageKey` constructor. `encodeStorageAt` at a persistent unpacked uint256 or address field
is the corresponding lens once `firstFieldWriteSlotConflict` is
none; `findResolvedFieldAtSlot` is derived, not hypothesized.
A finite list of address-, uint-, or nested-address pairs
stays coherent under an aligned write when the list carries an
explicit pairwise derived-slot certificate (`MappingCoherentOn` /
`MappingCoherentUintOn` / `MappingCoherentMap2On`); that is not a
global (all-keys) claim. Cross-channel preservation of another
list likewise takes an explicit derived-slot inequality. C5 step 4
uses explicit finite accessed-footprint non-alias certificates: aligned
`writeMap*`+`writeSlot` preserves finite coherence;
`writeTransient` preserves them by constructor injectivity; a lone
`writeSlot` needs an image-avoidance `∀`. That `∀` is discharged
for `writeAddrSlot` and `writeArray` (they never write
`StorageKey.slot`). Keccak injectivity on
arbitrary byte strings is **not** assumed.
The all-keys (`∀ StorageKey`) form of that claim is
`Compiler.Proofs.Storage.MappingCoherentGlobal.MappingCoherentAllKeys`,
stated against the field-list collapse
`storageKeySlot : List Field → StorageKey → Option (Channel × Nat)`
(`Channel` = `persistent` / `address` / `transient` / `contract c`; the
model does not identify `contractSlot 0` with `slot`). The declared
layout is load-bearing, not decoration: a mapping key collapses only
when the resolved field at its base slot declares the matching
`MappingType`. Distinct bases do not imply distinct hash images.
Aligned `writeMap` / `writeMapUint` / `writeMap2` + `writeSlot` conclude
`MappingCoherentOnKeys fields accessed`, requiring `LayoutNonAliasOn fields accessed`
and membership of the written key. Include reserved non-mapping keys in the
finite accessed list to certify their separation. `CollisionFreeOn accessedPairs`
similarly covers only supplied ABI pairs, including inner and outer pairs for
nested mappings; it is never assumed for every finite set. `writeAddrSlot` and
`writeTransient` still preserve global coherence; a lone `writeSlot` takes
image-avoidance (`DerivedMappingSlotsAvoid`). Under the global relation
(available for initialization and mapping-free layouts), the lens read equals the
flat `encodeStorageAt` read at the derived slot
(`readMap_eq_encodeStorageAt_of_coherent` and the `mapUint` / `map2`
variants), reusing the same non-occupation hypotheses `FieldEncode`
already takes.

**Known divergence — dynamic-array element slots (`unsupported`).**
The source model and the Yul model derive dynamic-array element
addresses differently and are **not** reconciled here.
`Compiler/Proofs/IRGeneration/SourceSemantics.lean:330-350`
(`findDynamicArrayElementAtSlot`) places element `i` of the array
rooted at slot `s` at `solidityMappingSlot s i` =
`keccak256(abi.encode(i, s))`, a 64-byte mapping preimage.
`Compiler/Proofs/Storage/StructArrayStorage.lean:666-671`
(`storageArrayBasePointer` / `storageArrayElementPointer`) uses the
real Solidity layout `keccak256(bytes32(s)) + i`, a 32-byte preimage
plus an arithmetic offset. Missing feature, precisely: *the source
semantics has no array-element slot derivation of the form
`keccak256(bytes32(slot)) + index`* — it reuses the mapping
derivation. No shim asserts the two equal. Containment:
`storageKeySlot` returns `none` at a persistent root whose resolved
field is a `dynamicArray`
(`storageKeySlot_slot_dynamicArray`), so `MappingCoherentAllKeys`
claims nothing about dynamic-array roots; `encodeStorageAt` reads a
list length there, not a word.
`storageArray` and `knownAddresses` are still separate fields;
word-channel / array-channel independence is proved in
`Compiler.Proofs.Storage.SeparateChannels`.

### External-Call Journal (`ContractState.calls`)
`ContractState.calls` is an append-only journal of observed external calls
(`Verity.ExternalCall`: site id, kind, target, value, calldata, control,
returndata). It is a **proof-side observable, not EVM state**: the EVM keeps
no such record, so nothing about it is claimed by semantic preservation.
Two deliberate modeling choices in
`Verity.Core.Model.DenoteExternalCalls.denoteCallJournaled` and the source
primitive `externalCall` (`Verity.Core.Model.ContractExternalCall`):
1. **The journal survives caller-side rollback.** A failed or reverted call
   restores the caller world *except* `calls` — otherwise reverted calls
   would be unobservable and per-iteration reasoning over retrying loops
   would be impossible. Consequently `externalCall` never raises a monadic
   revert; the callee's outcome is reported in-band via
   `ExternalCallResult.control` (a full monadic revert through
   `Contract.run` still discards the journal with the rest of the snapshot,
   matching EVM top-level semantics — `externalCallRequireSuccess` opts into
   that deliberately).
2. **The adversary cannot write the journal.** Even a committed
   `call`/`delegatecall` transition has its `calls` field overwritten with
   `pre.calls ++ [entry]`: the journal is the caller's observation record,
   not adversary-controlled state.
`denoteCall` itself is unchanged; all previously proven world/gas laws hold
verbatim.

The **EDSL executable plane** journals through the same field: the linked-call
primitives (`Contracts.externalCallBind`, `Contracts.callResultWords`,
`Contracts.tryExternalCallWords`, the `safeTransfer` family) append one entry
per call. General linked calls are name-keyed (`Contracts.linkedCallEntry`,
`siteId`/`target` = 0). ERC-20 writes record the token as `target`, their actual
wrapper arguments as `calldata`, and the wrapper name. `ExternalArg.toWords`
retains scalar values and length-prefixes arrays/byte arrays before their full
recursive content; this is a deterministic journal-word encoding, not a claim
of byte-for-byte EVM ABI layout. Trust boundaries of that plane:
- **Return values are deterministic stubs, not adversary models.** In-band
  words come from `externalCallStubWord`; the success bit is
  `externalCallStubSuccess` (`false` only for the reserved callee name
  `"fail"`). These are closed Lean definitions, not feature-flag, env-var, or
  backend overrides. Supported single-word results decode that same word;
  aggregate and no-result stubs use their inhabited default. Executable-plane
  theorems about call *outcomes* are therefore claims about the stub, not about
  a real callee; adversarial reasoning lives in the model plane
  (`DenoteExternalCalls`).
- **`ExecutableCallContext.ofAdversary` pins `target = 0` and `value = 0`.**
  It is a convenience context, not a general linker: a nonzero target or value
  requires `ofCallEnv` or a custom `resolve`. The generated registry predicate
  does not depend on it: each `*_entrypoint` existentially quantifies the
  executable resolver, so a transition produced by any `ExecutableCallContext`
  carrying the registry adversary (including `ofCallEnv`) is a registered
  transition. `CallbackBounded` therefore covers executable linked calls that
  resolve a nonzero target/value, not only the zero boundary.
- **Registry callback calldata is compiled-dispatch ABI, not the journal
  encoder.** Generated `*_entrypoint` predicates constrain
  `CallbackContext.calldata` with `abiEncodeDispatchArgs` /
  `ToDispatchVal` (offset/length/packed-bytes layout matching
  `genParamLoads`). `ExternalArg.toWords` remains the executable journal
  encoding and is not an ABI decoder. Public `calldatasize`/`calldataload`
  stay deterministic stubs (`0` and the offset); generated `*_registry`
  bodies rewrite those intrinsics to `calldatasizeLive`/`calldataloadLive`,
  which read `ContractState.calldata` installed by `withCallbackContext`.
- **`externalCallWords` (pure expression form) does not journal.** It is not
  monadic, so `externalCall name [args]` used as a pure expression remains
  observationally silent; only the monadic forms journal. Specs that need
  call observability must use the monadic primitives.
- **`callExternal name(args)` surface** remains an unmodeled no-op at this
  plane.
- **Hashed mapping accessors are executable, on a symbolic channel.**
  `getMappingN`/`setMappingN`, `getMappingWord`/`setMappingWord` and the
  generated `structMember`/`setStructMember` family read and write
  `StorageKey.mapChain baseSlot keyWords wordOffset`
  (`ContractState.readMapChain`/`writeMapChain`); `transient` mapping chains
  use `StorageKey.transientMapChain baseSlot keyWords`
  (`readTransientMapChain`/`writeTransientMapChain`).
  `structMembers`/`structMembers2` destructuring lowers to those reads.
  Entries with different `(baseSlot, keyWords, wordOffset)` are independent
  by constructor injectivity, and the channel is disjoint from the scalar
  `.slot` channel and from the `storageMap`/`storageMapUint`/`storageMap2`
  channels behind `getMapping`/`getMappingUint`/`getMapping2`, so executable
  plane non-aliasing (key vs key, member vs member, mapping entry vs scalar
  slot) uses no axiom. The Solidity keccak slot
  (`Compiler.Proofs.mappingChainSlotLocation`: keccak folded over the key
  path plus the word offset modulo `2^256`) is an interpretation: the
  executable channel agrees with the flat `.slot` channel the model plane
  reads under `Compiler.Proofs.Storage.HashedMappingLayout.HashedCoherentOn`,
  preserved by aligned writes given a finite layout non-alias certificate
  (a hypothesis, not `solidityMappingSlot_injective`). A field is accessed
  through exactly one family, fixed by its declared storage type. Hops
  namespace both hashed keys per contract (`StorageKey.scoped`), and
  `Contract.run` rollback restores them with the rest of `storageWords`. The
  pure expression form `structMembers` outside `let (..) :=` / `return` still
  yields `default`.
- **`externalCallBindTo` journals target and value and debits ETH
  on success.** It is still a stub for the callee return word
  (`externalCallStubWord`). Real callee state is the model-plane
  `AdversaryModel` / `Verity.MultiContract` hop, not this stub.
- **Base `FunctionSpec` denotation (`Denote.evalExpr` /
  `execStmt`) still treats raw `Expr.call` and
  `Stmt.externalCallBind` as outside the SourceSemantics-agreeing
  fragment.** The widened fragment is
  `DenoteFunctionCalls.denoteFunctionWithCalls`.
- **Base `withTransactionContext` still does not credit
  `selfBalance`.** Payable FunctionSpec denotation uses
  `withPayableCallContext`. Multi-contract hops use
  `MultiContract.withCallContext`. A call that uses neither still
  has a stale balance.
- **`MultiContract` Bus → Gateway → Vault → (Lido | request) is a
  model ensemble**, not a compiled protocol and not an L2
  preservation claim. The generic `CallFrame` / `executeCall` boundary now
  obtains control, returndata, the committed callee post-state, and the caller
  journal from one `CalleeExecution`; failed/reverted executions restore the
  caller/callee snapshots apart from the caller observation. The first
  official adapter executes a source-shaped `FunctionSpec` through
  `DenoteFunctionCalls.callFunction`; unlike the lower-level executor callback,
  that entrypoint does not accept injected control, returndata, or post-state.
  This boundary currently rejects
  `staticcall`, `delegatecall`, self-calls, and target/address mismatches;
  admitting those requires their distinct frame invariants rather than
  pretending ordinary-call semantics apply.
- A full monadic revert through `Contract.run` rolls the journal back with
  the rest of the snapshot (top-level EVM semantics), unlike the model
  plane's caller-side rollback survival described above.

### Reentrancy Guard (`nonreentrant(lockField)`)
Functions annotated `nonreentrant(lockField)` are compiled with a
**transient-storage** reentrancy guard prologue (#1893): an
`if tload(lockSlot) { revert(0, 0) }; tstore(lockSlot, 1)` pair runs
before any user-authored Yul. Transient storage (EIP-1153, Cancun+) auto-clears
at end-of-transaction, so the guard does not need an explicit release path —
early `return`, `revert`, or panic cannot leak the lock across transactions.
The guard exempts the function from CEI ordering enforcement, so state writes
after external calls are permitted within reentrancy-protected entry points.

`Verity.Core.Model.NonReentrantGuard.guarded` now gives this transformation a
*proved source semantics*: lock free ⇒ the body runs with the lock observably
set and successful exits release it; lock held ⇒ revert with the pre-call
state unchanged; and whole reentry schedules of same-lock guarded entrypoints
collapse to the identity on locked states (`runSeq_guarded_locked_id`) — the
reentry window is closed at the model level. On the compiled side,
`Compiler.Proofs.IRGeneration.NonReentrantGuardIR` proves the emitted
prologue/release statements under the IR interpreter: locked entry reverts
untouched, free entry acquires the lock and changes nothing else, the spliced
release resets it (acquire/release round-trips the transient store), and the
Yul decision `if tload(slot)` (nonzero is true) agrees with the model's `lock ≠ 0` for every
stored lock value, not only the binary `{0,1}` acquire/release cycle. `Compiler.Proofs.IRGeneration.SpliceSimulation` now proves the full guarded
unit end to end for the loop/switch-free fragment with compiler-emitted
exits: the general splice simulation (`execIRStmts_spliced`), both
`applyLockReleaseOnExits` branches, and
`execIRStmts_guardedUnit_fallthrough`/`_halting` — the compiled
prologue + release-wrapped body mirrors `guarded` exactly (locked entry
reverts untouched; free entry runs from the acquired state with successful
outcomes released). Still trusted: `switch` bodies and loops in guarded
functions, `selfdestruct` in guarded bodies (excluded from the simulation fragment: the
splice inserts no release before it, and a self-destructed contract's lock is
moot — `invalid` is now modeled as a frame halt and covered by `ModeledHalt`),
and the `compile_preserves_semantics`
threading that would lift the supported-fragment `noNonReentrant`
restriction.
**Fork requirement**: the compile driver rejects any contract carrying a
`nonreentrant(<lock>)` annotation when the targeted EVM fork predates
Cancun (the `validateNonReentrantForkCompatibility` pre-check in
`Compiler.CompilationModel.Dispatch`); on pre-Cancun chains the synthesised
TLOAD/TSTORE opcodes would not be available, so silently emitting them
would leave the post-external-call reentry window open while validation
still treated the function as CEI-exempt (#1968). Either raise the target
fork to Cancun+ or drop the annotation; manual reentrancy guards (e.g.
SSTORE-based) on pre-Cancun chains remain the caller's responsibility.
Trust boundary: the guard's correctness reduces to EVM TLOAD/TSTORE
semantics (already in the trusted EVM target) plus the macro-level invariant
that the lock field is a scalar `uint256` storage field used solely by the
guard. Guarded functions sit outside `SupportedSpec` in this version, and
this boundary is now machine-checked rather than prose-only: the
`SupportedFunction.noNonReentrant` field (`fn.nonReentrantLock = none`)
makes any attempt to include a guarded function in the proven fragment a
type error, and `ContractShape.guardedFunctionsMapM_eq` discharges the
guard attachment as the identity on the lock-free fragment. Proof-side
guard preservation lemmas (modelling the TLOAD/TSTORE prologue itself)
remain deferred follow-up work.

### Reentrancy Rely-Guarantee Framework (`Verity.Core.Reentrancy`)
A proof-level companion to the runtime `nonreentrant` guard above. Where the
guard *prevents* reentry at runtime (transient storage), this framework lets an
author *prove* that reentry — even when permitted — cannot break a declared
global invariant `I : ContractState → Prop`.

- **What it adds (all additive, all proven in-kernel)**:
  - `Verity.Core.Invariant` — a state-polymorphic rely-guarantee library
    (`Preserves`, `runSeq`, `runSeq_preserves`); no imports, no axioms.
  - `Verity.Core.Reentrancy` — grounds the library against the real
    `ContractState`/`Contract` monad: `reentrantCall` (adversarial reentry as a
    `Contract Unit` effect), `ContractPreserves`, and `ReentrancySpec` (a global
    invariant + entrypoint registry + one preservation obligation per
    entrypoint). The meta-theorem `ReentrancySpec.schedule_preserves` discharges
    the *entire* adversarial interleaving space from those per-entrypoint
    obligations — no interleaving enumeration.
  - `Env.reenter` — a hook on `Env` (default `id`, the no-reentry case) so the
    adversary transformer threads through semantics like any other effect.
  - A forward-compatible multi-contract layer (`System` / `lift` / `Isys` /
    `cross_contract_schedule_preserves`) that reuses the same library at
    `σ := System` with no single-contract proof redone.
- **Proven, not assumed**: every theorem closes in the Lean kernel
  (`decide` / structural induction); the framework adds **zero project-level
  axioms** and uses no `native_decide`. The Midnight `take`/`liquidate` worked
  example (`Contracts/ReentrancyRelyGuarantee`) machine-checks both that the
  no-lock `take` admits a permanent bad-debt liquidation and that the locked
  `take` admits none for any lock-respecting adversary.
- **Trust boundary (author obligations)**:
  1. **Registry completeness** — `ReentrancySpec.entrypoints` must list *every*
     externally reachable state transformer an adversary can invoke during a
     reentry window. Omitting a reachable entrypoint voids the guarantee
     (analogous to declaring the lock field for `nonreentrant`). The
     macro-emitted entrypoint registry (`entrypointRegistry` and per-function
      `*_registry` / `*_registry_unguarded` executables generated by
      `verity_contract`) is the source of this list on the macro path.
      Registry-mode `linked_contracts` hops use the bound callee's `*_registry`
      executable (and thread the current `ExecutableCallContext`) when that
      definition takes the context. Public hopCall bodies forward the caller's
      context to a bound callee whose public definition takes it: every
      executable (entry point, internal helper or constructor) whose body
      consults the adversary, directly or through a helper, takes the context,
      view/static calls and ECMs included. Callees that never consult the
      adversary (a linked hop runs the callee's generated body) keep the
      ctx-free public definition. Generated `*_entrypoint` predicates require
      Lean arguments to match compiled-dispatch ABI words of
      `CallbackContext.calldata` (`abiEncodeDispatchArgs` into
      `dispatchCalldataMatches`); `receive` is registered only for empty
      calldata, `fallback` for any calldata. Both are registered like every
      external function, and with `nonreentrant(<lock>)` their `*_registry`
      executable is `guarded <lock slot> …`, so they discharge `LockedInv`
      by `guarded_callback_preserves_locked`; an unlocked fallback writing
      the protected slot makes `RegistryPreserves` false
      (`Contracts/Smoke/FallbackNonReentrantSmoke.lean`). Registry-mode executables observe that same calldata through
      `calldatasizeLive`/`calldataloadLive`, including the selected
      entrypoint selector at `calldataload 0` (`CallbackContext.selector` /
      `ContractState.selector`). `dispatchCalldataMatchesKinds` rejects
      noncanonical Bool / uintN / address / bytesN words, on which compiled
      dispatch reverts.
      `FixedArray` encodes as a length-free composite (tuple of members);
      source `Tuple` encodings are flattened before `abiEncodeDispatchArgs`.
      Helpers whose bodies (transitively) read `calldatasize`/`calldataload`
      are routed through `*_registry` so they observe live calldata.
      Completeness of the generated
      list is still an author obligation: the kernel checks consumers of
      `entrypointRegistry`, it does not independently re-enumerate compiled
      dispatcher cases. Same-contract `selfCall` hops keep the guarded public
      / `*_registry` path so they still observe the nonReentrant tload
      prologue. The Lean toolchain is pinned by `lean-toolchain`;
      `threadAdversaryThroughExecutableSyntax` consults no IO or env vars.
      Existing `unsafe qualifiedTupleBindTypedLocals` is elaborator-only
      typed-local inference, not a kernel skip.
     Author-supplied lists remain only for hand-written `ReentrancySpec`
     consumers.
  2. **Adversary-model fidelity** — reentry is modeled as an arbitrary
     `ContractState → ContractState` over *this* contract's persistent channels
     (`adv` in `reentrantCall`). This captures self- and cross-contract reentry
     that affects only this contract's storage. It does **not** model, in this
     version: unbounded mutual A↔B recursion, or read-only / oracle-return-value
     precision. Those are explicit `System`-layer follow-ups.
  3. **Invariant adequacy** — the safety claim is only as strong as the chosen
     invariant `I`. The lock-as-disjunct idiom (`I s := healthy s ∨ locked s`)
     is the recommended pattern for trade-window safety, but `I` itself is
     author-chosen and not verified against any external specification.
- **Reference**: [Verity/Core/Reentrancy.lean](../Verity/Core/Reentrancy.lean),
  [Contracts/ReentrancyRelyGuarantee/Contract.lean](../Contracts/ReentrancyRelyGuarantee/Contract.lean),
  [Verity/Core/Model/CallbackBridge.lean](../Verity/Core/Model/CallbackBridge.lean),
  [Verity/Proofs/Model/GeneratedEntrypointRegistry.lean](../Verity/Proofs/Model/GeneratedEntrypointRegistry.lean).

#### `CallbackBridge` Ergonomics, `EVMHyp`, and Worked `Vault.withdraw` Pattern (#2564)

`Verity.Core.Model.CallbackBridge` and the `verity_contract` macro provide four
building blocks so reentrancy proofs against a contract's generated
`entrypointRegistry` require no manual unfolding of callback context plumbing
and no custom `axiom` declarations:

1. **Macro-generated registry lemmas (`Verity/Macro/Bridge.lean` + `Elaborate.lean`)**:
   - `@[simp] theorem <fn>_registry_eq`: equates `<fn>_registry ectx args...`
     with the public executable `<fn> [ectx] args...` by `rfl` whenever the
     registry and public bodies coincide.
   - `theorem entrypointRegistry_cases`: rewrites `entrypointRegistry adv g`
     into the clean disjunction `fn₁_entrypoint adv g ∨ ... ∨ fnₖ_entrypoint adv g`
     (stripping the trailing `∨ False`).
   - `theorem entrypointRegistry_preserves`: composes per-entrypoint
     `RegistryPreserves Inv <fn>_entrypoint adv` obligations directly into
     `RegistryPreserves Inv entrypointRegistry adv`.
2. **`CallbackBridge` compositors and `@[simp]` frame lemmas (`Verity/Core/Model/CallbackBridge.lean`)**:
   - `@[simp]` frame lemmas for `withCallbackContext` and
     `restoreCallbackContext` on every storage channel (`storageWords`,
     `storage`, `storageAddr`, `storageMap`, `storageMapUint`, `storageMap2`,
     `storageArray`, `transientStorage`), `selfBalance` (including
     `withCallbackContext_selfBalance_of_msgValue_zero`), and transaction
     context fields.
   - `callbackContractTransition_preserves` / `registry_of_preserves`: lift a
     body preservation proof `∀ s, Inv s → Inv ((c.run s).snd)` across
     `callbackContractTransition ctx c` without unfolding `restoreCallbackContext`.
   - `LockedInv Inv lockSlot`, `UnlockedInv Inv lockSlot`,
     `guarded_callback_preserves_locked`, `preserves_under_lock`,
     `guarded_preserves_of_locked_body`, and
     `Contracts.ecmDoWords_callbackBounded_preserves_registry_of_success`:
     any `nonreentrant(lock)` entrypoint automatically preserves
     `LockedInv Inv lockSlot` across `callbackContractTransition` because the
     transient lock is nonzero (`s.transientStorage lockSlot ≠ 0`) and `guarded`
     reverts before touching storage or `selfBalance`.
3. **Packaged EVM environment hypotheses (`Verity.EVMHyp`)**:
   - `Verity.EVMHyp s` (aliased as `s.EVMHyp`) bundles standard EVM call-context
     facts (`msgSender_ne_zero : s.sender ≠ 0`,
     `thisAddress_ne_zero : s.thisAddress ≠ 0`, and
     `chainId_ne_zero : s.chainId ≠ 0`) together with `s.msgSender_ne_zero` and
     storage-write preservation lemmas (`EVMHyp.writeSlot`,
     `EVMHyp.writeAddrSlot`, `EVMHyp.writeTransient`, `EVMHyp.setLock`).
   - Theorems take `(hevm : s.EVMHyp)` as an explicit hypothesis rather than
     introducing a custom `axiom`, keeping `#print axioms` restricted to
     `[propext, Classical.choice, Quot.sound]`.
4. **Assumption-report surfacing (`Compiler/CompilationModel/TrustSurface.lean`)**:
   - `LocalObligation.callbackBounded`, `LocalObligation.evmHyp`, and
     `LocalObligation.msgSenderNeZero` (plus `theoremAssumptionsFromUsedConstants` /
     `collectTheoremAssumptions` / `CompilationModel.withTheoremAssumptions`)
     surface `CallbackBounded` with `boundaryClass := "callback"` and
     `assumption := "CallbackBounded"`, and `EVMHyp` / `msgSender_ne_zero` with
     `boundaryClass := "compilerIntrinsic"` and
     `assumption := "EVM facts assumed"` in `emitAssumptionReportJson` and
     `emitTrustReportJson`.

**Worked example (`Contracts.ReentrancyRelyGuarantee.Vault.keeps_withdraw` in
`Verity/Proofs/Model/GeneratedEntrypointRegistry.lean`)**:

```lean
verity_contract Vault where
  storage
    lock : Uint256 := slot 0
    totalTracked : Uint256 := slot 1
    lastActor : Address := slot 2

  function payable nonreentrant(lock) deposit () : Unit := do
    let sender ← msgSender
    require (sender != zeroAddress) "zero sender"
    let amount ← msgValue
    let current ← getStorage totalTracked
    let bal ← selfBalance
    require (current + amount <= bal) "accounting overflow"
    setStorage totalTracked (current + amount)
    setStorageAddr lastActor sender
    return ()

  function nonreentrant(lock) withdraw
      (recipient : Address, amount : Uint256) : Unit := do
    let sender ← msgSender
    let current ← getStorage totalTracked
    require (amount <= current) "insufficient tracked"
    setStorage totalTracked (current - amount)
    ecmDo Compiler.Modules.Calls.callWithValueModule [addressToWord recipient, amount, 0, 0]
    setStorageAddr lastActor sender
    return ()

  function view peekTracked () : Uint256 := do
    let current ← getStorage totalTracked
    return current
```

The end-to-end proof in `Verity/Proofs/Model/GeneratedEntrypointRegistry.lean`
proceeds in three short steps:
1. Discharge each entrypoint in `Vault.entrypointRegistry` on
   `LockedInv VaultInv 0`: `deposit_entrypoint` and `withdraw_entrypoint` close
   in two lines via `rw [<fn>_registry_eq]; exact guarded_callback_preserves_locked ...`,
   and the unguarded `view` entrypoint `peekTracked_entrypoint` closes via
   `callbackContractTransition_preserves`.
2. Combine them with the generated `Vault.entrypointRegistry_preserves` theorem
   to obtain `registry_preserves_locked : RegistryPreserves (LockedInv VaultInv 0) Vault.entrypointRegistry adv`.
3. In `Vault.keeps_withdraw`, apply `guarded_preserves_of_locked_body`, cross the
   `callWithValue` interaction via
   `Contracts.ecmDoWords_callbackBounded_preserves_registry_of_success`, and
   discharge the post-interaction write `setStorageAddr lastActor sender` using
   `hevm.msgSender_ne_zero`. `#guard_msgs in #print axioms keeps_withdraw`
   confirms zero custom axioms.

### Cross-Function Reentrancy Gate (fail-closed)
Every function whose body opens a reentrancy window (`externalCallBind`,
`tryExternalCallBind`, a state-changing `call`-summarised `ecm`, a non-builtin
`externalCall` expression, or an `unsafeYul` fragment carrying an external-call
mechanic) and that is **not** `view`/`pure` must declare a reentrancy
disposition or compilation fails (`validateReentrancyDisposition`, keyed on
`stmtOpensReentrancyWindow`, in
[Compiler/CompilationModel/Validation.lean](../Compiler/CompilationModel/Validation.lean)).
This is a dedicated pass that runs *after* call well-formedness validation, so a
malformed external call surfaces its structural error first and the reentrancy
policy only judges otherwise well-formed calls. It is also independent of the
single-function CEI check (in `validateFunctionSpec`), which runs earlier in the
per-function pipeline; a CEI-violating function is therefore rejected by the CEI
check before this gate is consulted.
An external call hands control to an untrusted callee that may re-enter a
*different* entrypoint while this contract's state is mid-update — the Midnight
`take`/`liquidate` class of bug. Single-function CEI ordering does **not**
prevent this, so `cei_safe` and `allow_post_interaction_writes` are
intentionally **not** accepted by this gate; only the two dispositions below
are:

- `nonreentrant(<lock>)` — synthesises the runtime transient-storage guard
  documented above (#1893), closing the window at the external-dispatch
  boundary. Sound by construction (reduces to TLOAD/TSTORE semantics).
- `reentrancy_trusted` — a **metadata-only, unproven author assertion** that
  every external callee reachable from this function is trusted not to re-enter.
  It emits no code and carries no proof obligation: it is a recorded trust
  boundary, the audited opt-out for functions whose external targets are
  known-safe (e.g. a hard-coded protocol-owned contract) or which run in a
  context where no exploitable reentry exists. The author owns this assertion;
  the compiler does not verify it. `view`/`pure` functions need no disposition
  because a read-only (`staticcall`) context cannot mutate state and so cannot
  open a state-corrupting reentry window.

For the same EVM-static-context reason, a `staticcall`-summarised External Call
Module (`ecm` whose `summaryMutability = .staticcall`: precompiles such as
`sha256`/`bn256`, `keccak`, ABI-encoding helpers, and view-only cross-contract
reads) is **not** treated as window-opening and needs no disposition — any
state-mutating opcode in the callee reverts under STATICCALL. Only a
state-changing `call`-summarised ECM (e.g. an ERC-20 transfer) is gated. This
keeps the gate precise rather than flooding hash/precompile-using contracts with
vacuous `reentrancy_trusted` tags.

Trust boundary: a `reentrancy_trusted` annotation is exactly as strong as the
author's audit of the called targets — it is the reentrancy analogue of trusting
a linked Yul library. The gate guarantees only that *no* external-call function
silently ships without a disposition; it does not, for `reentrancy_trusted`,
prove the assertion. Functions carrying a proof-level guarantee should instead
use the rely-guarantee framework above and/or the `nonreentrant` runtime guard.

Internal-call interaction: the `nonreentrant(<lock>)` guard is synthesised
**only** at the external dispatch boundary (`attachNonReentrantGuard`, #1893), so
its protection does not survive on the internal-helper *shadow* the macro emits
for direct intra-contract calls (the shadow drops the lock to avoid
double-guarding the already-guarded public chain). Consequently a *lock-only*
`nonreentrant(<lock>)` function (one that does **not** also carry
`reentrancy_trusted`) **cannot be invoked as an internal helper**: such a call is
rejected at macro lowering (`ensureCallableAsInternalHelper`,
[Verity/Macro/Internal.lean](../Verity/Macro/Internal.lean)), because routing it
through the lock-free shadow would run the guarded body without the lock and
silently bypass the only reentrancy protection it had. Calling a function that
*also* carries `reentrancy_trusted` is accepted — that disposition is a global
author assertion covering every entry path, including the lock-free internal one.
This mirrors the parse-time rejection of an `internal nonreentrant(<lock>)`
helper (`NonreentrantInternalHelperRejected`, #1971).

- **Reference**: [Compiler/CompilationModel/Validation.lean](../Compiler/CompilationModel/Validation.lean)
  (`validateReentrancyDisposition`, the cross-function reentrancy gate — a
  dedicated pass run after call well-formedness, distinct from the
  single-function CEI check in `validateFunctionSpec`);
  [Verity/Macro/Internal.lean](../Verity/Macro/Internal.lean)
  (`ensureCallableAsInternalHelper`, the lowering-time rejection of internal
  calls to lock-only `nonreentrant` entries).
- **Regression evidence**: [Contracts/Smoke/SecurityCombos.lean](../Contracts/Smoke/SecurityCombos.lean)
  pairs `ReentrancyDispositionRequired` (a CEI-clean `take` rejected by the gate,
  asserted via `#guard_msgs`) with `ReentrancyDispositionDeclared` (the identical
  body accepted once it carries `reentrancy_trusted`) — the Midnight
  `take`/`liquidate` shape cannot pass `#check_contract` undeclared. The
  internal-helper rule is pinned by `NonreentrantCalledAsInternalHelperRejected`
  (a public `nonreentrant` entry called from another body, rejected at lowering)
  and `NonreentrantTrustedInternalHelperAccepted` (the same call accepted once the
  callee adds `reentrancy_trusted`).

## Security Audit Checklist

1. Confirm deployment uses the supported EDSL CLI path.
2. Review [AXIOMS.md](AXIOMS.md); ensure the axiom list is unchanged and justified.
3. If linked libraries are used, audit each linked Yul file as trusted code.
4. Validate selector, Yul compile, and storage-layout CI checks.
5. Confirm arithmetic and revert assumptions are acceptable for the target contract.
6. Review the low-level mechanics / external assumption report (`--verbose`) and archive `--trust-report <path>` for audit evidence when external calls or linked externals are used. For verification-oriented builds, also pass `--deny-unchecked-dependencies` so any remaining unchecked foreign surface fails closed.

## Planned Hardening

- **Issue #967**: Proof-carrying Yul rewrite rules, versioned parity packs, AST identity gates.
- **Issue #998**: Per-function machine-checked `EDSL execution ≡ EVMYulLean(compile(CompilationModel))` theorems.

## Related Documents

- [AXIOMS.md](AXIOMS.md) | [INTRINSICS.md](INTRINSICS.md) | [ARITHMETIC_PROFILE.md](ARITHMETIC_PROFILE.md) | [REVERT_STATE_MODEL.md](REVERT_STATE_MODEL.md)
- [EXTERNAL_CALL_MODULES.md](EXTERNAL_CALL_MODULES.md) | [ROADMAP.md](ROADMAP.md) | [VERIFICATION_STATUS.md](VERIFICATION_STATUS.md)

---

**Last Updated**: 2026-05 (intrinsics addition)
**Maintainer Rule**: Update on every trust-boundary-relevant code change.

### Call-summary storage observation

`DenoteExternalCalls.externalWorldOf` includes contract namespace **0**,
which has aliased the caller's unqualified storage since #2243. It is not
filtered out: doing so would hide callback/delegatecall writes from summary
postconditions and the staticcall preservation law. Positive namespaces
remain observable too. Namespace IDs are model identities, not a claim that
namespace 0 is the EVM address zero. This projection covers the `contractStorage`
view; it does not establish preservation of balances, transient storage,
events, or other state channels.

`Contracts.Examples.SummaryConformance` specifies an exact caller-slot update
on non-static calls and complete projected-storage preservation on static
calls. Its transaction example still executes real writes before rollback.
CI builds the entire `Contracts` library, including this conformance proof.

The pinned-corpus coverage tool uses separately checksum-pinned legacy solc
binaries solely to inventory unchanged upstream sources and their inheritance
chains. These do not become accepted `solidity_import` compiler versions.
Importability is measured by the actual Lean importer; coverage percentages
and first-blocker histograms neither establish EVM equivalence nor expand any
compiler proof boundary. Missing or failed measurements are reported explicitly.

Solidity logical `&&`/`||` imports use `Stmt.ite`, whose selected-branch
semantics is pinned in `SolidityImport.Coverage`. They do not use the eager
model logical operators. Differential fixtures compare skipped and executed
guards, mapping accesses and helper calls against solc, plus conditional and
De Morgan variants. This is tested lowering, not a Solidity semantics proof.

### Scalar ABI head validation

The generic parameter loader (`genScalarLoad`) validates every scalar head
parameter as solc's ABI coder v2 does (`validator_revert_t_<type>`): it binds
the type's cleanup (`and` mask for `address`/`uintN`/`bytesN`, `signextend` for
`intN`, `iszero(iszero(..))` for `bool`) and reverts with empty data unless the
cleanup equals the raw word. Full-width `uint256`/`int256`/`bytes32` words are
bound as is. The source semantics (`decodeSupportedParamWord`) rejects the same
words, so binding fails and the call reverts; the IR proofs cover both outcomes
(`ParamLoading.exec_genParamLoads_supported_then` /
`exec_genParamLoads_supported_revert`).

Remaining divergence: a dirty narrow member of a static tuple or fixed-array
parameter. solc reverts when the member is read; Verity masks it
(`genScalarCleanLoad`, `cleanSupportedParamWord`) and continues. Validating
eagerly at entry would not match either, since solc never rejects an unread
member of a calldata composite. `test/ScalarAbiValidationSmoke.t.sol` pins the
current behaviour (`accountOfPair`).

### Imported scalar ABI entry guards

Scalar `uintN`, address and bool parameters also receive importer entry checks
against raw calldata words, before any source statement, which carry the
importer's own bounds (enum ordinals). On a standard entry the generic loader
rejects a dirty word first; on an explicit-prelude entry (for instance one with
a `bytes calldata` parameter) the loader binds nothing, and these checks are the
only scalar validation. The ABI probe covers both (`preludeValue` in
`AbiCanonicality.sol`), so the importer guard mutants stay observable. Failed guards use the fresh EIP-211 return-data buffer, which
is empty at external-call entry; `Denote.returndata_withTransactionContext`
pins that initialization. Imported functions record this low-level boundary
as the explicit `solidity_scalar_abi_entry` local obligation with status
`unchecked`: differential evidence is not a Lean proof of solc equivalence.
The compiler's unsafe-boundary validation remains enabled. Semantic coverage
pins the calldataload arm and the exact revertReturndata bytes arm; it does not assert
correctness of arbitrary use of returndata after external calls.

The raw-word ABI probe includes public Denote parameter binding as well as
actual solc and Verity bytecode. This instrument currently covers complete
scalar words; it does not establish dynamic-struct or partial-byte calldata
validation. The existing stateful scalar runner supplies the same argument
words as calldata when executing imported entry guards.

The ABI observer also executes the same bound frame and reads its actual
return/revert bytes, checking public `denoteFunction` status and successful
return words against that frame. `revertReturndata` now preserves the actual
buffer as `revertWithData` bytes: the exact bytes in `rawReturndata` when a failed call
left them, else the word view; the observer never synthesizes empty bytes for an
unclassified Denote failure. Entry guards run before any external call, so partial-byte
external returndata is outside this entry-guard instrument. A noncanonical
scalar head word fails public Denote binding, which the probe reports as a
revert with empty data; every row is compared with solc, so a missing semantics
arm (binding failure on a canonical row) still shows up as a divergence.

Scalar guard positions use the sum of preceding model ABI head sizes, not
source parameter ordinals or one word per model parameter. Flat structs whose
members all have supported scalar types use the full tuple ABI, including
unused fields. Public Denote binds their indexed fields with the same head
layout as the compiler. Memory parameters validate all narrow fields before
source execution; calldata parameters validate a narrow field at its read.
This preserves which revert wins when a source `require` precedes that read.
The A/B/C fixture exercises this distinction with noncanonical words, and the
binder has separate kernel-checked flat/nested offset and rejection witnesses.
These finite checks are not a general solc ABI-decoder equivalence proof.

The importer currently lowers only flat scalar structs through this full ABI
path. Nested structs, arrays, nested dynamic struct parameters and partial-byte
calldata remain outside it. Dynamic structs use the experimental explicit-prelude boundary described
below; historical scalar projections are no longer an import fallback. Read-time guards use the empty returndata buffer
within the present fragment, which has no external calls; adding external calls
requires an explicit empty-revert lowering that cannot inherit stale returndata.

### Experimental explicit source ABI preludes

`FunctionSpec.abiDecoding` now distinguishes the default generic decoder from
an explicit source-compatible prelude. `params` remains the complete ABI
signature in both modes; `bindingParams` is empty only for an explicit prelude.
The compiler and Denote therefore execute the body's raw-calldata checks before
any conflicting generic dynamic-tuple check. SourceSemantics uses the same
binding policy. This is an explicit trust boundary, not a solc equivalence proof.

Compilation requires a `solidity_explicit_abi` local obligation, rejects internal
functions and automatic locks in this mode, and checks the body against an empty
parameter scope as well as the ordinary signature scope. Body locals cannot
silently refer to unloaded parameters or shadow declared signature parameters.
The generic SupportedFunction profiles now require the standard ABI policy;
explicit-prelude compiler correctness needs a separate decoder proof. Updating
the consumers preserves the existing standard-policy theorem conclusions.
The complete `Verity Contracts SolidityImportSmoke` library build now passes in
this experimental checkout. That establishes elaboration compatibility, not
correctness of the explicit decoder or completion of its validation gates.

The experimental importer now uses the checked AST schema and explicit ABI
prelude for dynamic struct roots, retaining every member in the declared ABI.
The legacy scalar projection fallback has been removed: an unsupported schema
fails at its original AST node. Complete memory structs, scalar arrays and flat struct arrays are
materialized before source statements; calldata scalar members and array
headers are checked at reads. Computed array indices and mixed static/dynamic
struct parameter lists remain rejected until their ordering/loading is covered.
The imported twelve-function nested dynamic struct fixture passes 408 A/B/C controls,
including eager/lazy address checks and malformed array payloads. Scalar-array
and two-dynamic-root fixtures pass 96 and 132 controls respectively. Their
three, four and four equivalent variants pass strict observation comparisons;
the corrected nested-struct generated-name collision additionally checks that all six
memory decoders rename the colliding temporary. Twenty runtime lowering mutants
have successful positive controls and reproduced deletion-minimal divergences.
The permanent axiom audit includes the bounded full-state smoke proofs, which
use only `propext` and `Quot.sound`. These are working-tree preflight results,
not exact-head merge receipts. They do not establish arbitrary nested types,
partial-byte Denote inputs, whole Midnight support, general decoder correctness
or completion of the required publication gates.

The legacy function-correctness lemmas explicitly require the standard decoder
when their statements assume automatic binding of declared parameters. Supported
function profiles supply this fact; it is not inferred from the ABI signature.
Structural metadata lemmas continue to retain the full signature under either
policy, while guarded body-shape lemmas use the parameters actually loaded.
The same standard-policy prerequisite is explicit in the generic dispatch and
contract-correctness wrappers. Their supported-profile callers derive it from
the function inventory. Native body-shape lemmas use the actual loaded parameter
list; an empty declared list remains empty under either policy. Whole-library
compilation passes, including the end-to-end native examples. The bounded smoke
proof checks every decoder instruction and the entire resulting state, avoiding
a single large kernel reduction. These results do not establish a general
correctness theorem for the explicit decoder, which remains a separate proof
obligation.

Imported scalar event declarations feed both compilation and the stateful
observer. Denote retains source-order event arguments; `SequenceRunner` performs
ABI scalar cleanup and partitions indexed topics using the imported declarations,
with Keccak of the canonical event signature. This observer encoding is tested,
not a proof that Denote's legacy event representation is already EVM log bytes.
Anonymous/dynamic event encodings and arguments with guards or effects fail
closed. Existing backend restrictions on direct narrow parameters remain intact.

### Solidity importer bounded-loop proofs

The indexed invariant rule in `Compiler/SolidityImport/LoopInvariants.lean`
is proved by induction over Denote's actual bounded-loop executor. It requires
body preservation after index binding, initial-state validity, and an explicit
postcondition for every early-exit outcome. Its `.forEach` corollary also
requires successful count evaluation. Unclassified interpreter failure is
not identified with an empty EVM revert. These kernel-checked theorems add no
axioms, source-loop lowering, EVM correspondence, gas guarantee or assumption
of callback correctness. Concrete smoke proofs cover storage writes and exact
panic propagation; they do not prove Midnight's whole-contract invariants.

### Stateful source ABI identity and ordinary blocks

The Solidity import sequence adapter checks that canonical source calldata words
and the four-byte selector agree with transaction metadata. It resolves selectors
from complete model signatures, rejects ambiguous dispatch, and uses the public
external-parameter decoder with the full transaction context. A malformed ABI
payload produces the contract's empty revert; inconsistent harness metadata is
a harness error. Traced status and successful return bytes are checked against
public Denote execution; exact revert bytes, touched slots, rollback and events
are compared through the A/B/C harness. These executable checks do not constitute
a general proof of importer or decoder correctness.

Ordinary root blocks flatten into existing ordered model statements. The importer
restores lexical lookup maps while retaining globally fresh binding names and
propagates unconditional returns; it still rejects unsupported nested constructs.
This introduces no new Denote primitive or trusted axiom. Composition fixtures
exercise dynamic ABI decoding, lexical scopes, writes and indexed events, including
rollback and aliased ABI offsets. The block-effect deletion mutant must produce
a reproduced deletion-minimal runtime divergence.


### Internal root-struct reference arguments

The importer distinguishes scalar helper arguments from root memory/calldata
references. Same-declaration, same-location helper parameters reuse the source
root descriptor (including ABI head and memory stem); they do not allocate a
copy or synthesize a projected scalar. Helper exit restores caller bindings.
Cross-location copies, storage references and unsupported subobjects remain
located rejections. Existing restrictions on helper effects and single returns
remain in force. No Denote semantics or proof axiom is added by this lowering.
The source-EVM-first corpus checks eager/lazy validation, dirty unused members,
independent and aliased roots, nested/library calls, storage, events and revert
bytes. The wrong-root mutation must compile, diverge and produce a minimal
transaction witness. These differential checks do not constitute a general
proof of Solidity memory aliasing or a full-Midnight equivalence theorem.

External library reference calls are rejected before helper inlining: their ABI/
delegatecall boundary cannot share a caller descriptor. Memory helper parameter
names mask caller scalar Yul bindings; raw pointer use remains unsupported.
Mutations removing this masking, the external-call guard and the location guard
must first admit the unsupported source, then fail the located rejection suite.
A compiler or harness error never counts as mutation detection.


### ABI encoding and packed Keccak buffers (experimental)

The new encoding lowering consumes complete admitted schemas; it does not
recognize library names or substitute a struct-member projection. A dynamic root
is encoded with its top-level offset, tuple heads and inline array element
words. Memory arrays of structs contain pointers on input and inline words in
the encoded output. Calldata fields are checked when consumed; memory fields
were checked when the root was materialized.

Keccak uses the existing DenoteOracle.keccakMemorySlice boundary. The concrete
A/B/C adapter hashes bytes reconstructed from word chunks. Packed lowering
therefore allocates separate buffers, initializes output words to zero, and
inserts each byte with aligned mload/mstore and shifts. It never assumes the
word-memory model implements overlapping unaligned EVM stores. The arithmetic
lemmas in AbiByteLanes prove that insertion into a zero byte lane preserves
all other byte lanes, yields the selected byte, and stays within the EVM word
bound. AbiMemory proves the complete actual copyBytes statement for local buffer
pointers and start/index bindings, including all iterations, empty copies and
source preservation under disjointness. It proves the complete packedBuffer
reserve-and-clear sequence for a stable local size binding, with exact memory
including the free-pointer write at64. Both proofs require explicit freshness,
alignment and allocation bounds. The proof extracts the actual emitted copy
body rather than maintaining a second lowering. The oversized nonwrapping
reserve case also proves exact Panic(0x41) bytes. The wrapped-addition reserve case proves the same exact panic payload.
Integration of these local obligations across the full importer remains a
separate obligation; no solc equivalence proof is claimed.

The focused differential compares exact outputs to independent eth_abi and
eth_hash calculations as well as all three execution routes, including the
85-byte library key-derivation outer preimage and prefixes spanning word
boundaries. The two construct-generic imported hashing dependencies are
byte-pinned in imported-types/manifest.json and the harness. No pilot golden
or pilot provenance is changed.
These focused results are not full Midnight import coverage or release gates;
the focused mutation, generated-equivalent and rejection campaigns have local
receipts, but complete representation proof obligations and exact-head release
validation remain pending for this family.

Solidity `if`/`else` imports use `Stmt.ite`, whose selected-branch semantics
is pinned in `SolidityImport.Coverage`; root returns inside a branch rely on
`Stmt.returnValues` stopping execution in both Denote and compiled Yul.
Helper conditionals are restructured so that exactly one branch computes the
inlined result; locals remain immutable single-assignment bindings, so no
branch can update state visible to the other. Differential fixtures compare
early returns, nested and chained conditionals, branch-local guards and
storage/mapping effects against solc, plus inverted-branch and ternary
variants. This is tested lowering, not a Solidity semantics proof.

### Numeric literals and units (development)

Decimal, hexadecimal and scientific literals are parsed into exact natural
numerator/denominator pairs; digit separators are removed and a missing whole
part in leading-dot fractions means zero. Time/currency scaling occurs before the integral
check, so fractional amounts such as 0.5 hours retain their exact value. No
floating-point arithmetic is used. Nonintegral results, oversized runtime words
and unsupported constant expressions reject with source locations. Named unsigned/bool constants resolve by declaration ID and their initializers
use the same exact lowering. General rational constant-expression evaluation
remains unsupported. Sums of exact natural constant operands are evaluated with
unbounded natural arithmetic and admitted only when the result fits uint256.
The frontend parser remains trusted; no solc-equivalence theorem is claimed.
The focused development campaign passed 96 A/B/C transactions across three
equivalent variants, 56 acceptance/rejection controls and 16 semantic mutants
with positive controls and minimal witnesses. The numeric parent `b0fa7b0e2`
subsequently passed all 12 exact-head gates.


### Exact natural constant products (development)

Constant multiplication is admitted only for `int_const` operands that lower
to exact natural literals without preludes. Multiplication uses unbounded Lean
naturals and rejects results outside uint256. This adds no runtime wraparound
or floating-point approximation. Fractional operands and other rational
operations remain unsupported. The solc frontend is still trusted; no
Solidity-equivalence theorem is claimed. Focused validation at `bbc8fe0ad`
passed 96 A/B/C transactions across three equivalent variants, 60
acceptance/rejection controls (including an oversized intermediate), and a
product mutant detected after a positive control and reduced to a replayed
single-call deletion-minimal witness. Full exact-head gates remain pending.


### Inline constant array reads (development)

Direct unsigned fixed-array reads require each element to lower to an exact
natural literal without a prelude and to fit the array element width. The
index is lowered once; an out-of-bounds access panics with code 0x32 before
value selection. This slice materializes no memory array, so the array cannot
escape or participate in observable memory operations. Nonconstant elements,
guarded initializers and unsupported types reject rather than choosing an
evaluation order for their effects. Focused validation at `674cd89cd` passed
96 A/B/C transactions across three generated variants and 67 acceptance/rejection
controls. Element, selection and bounds mutants each passed an unmodified
positive control, diverged and were reduced to replayed deletion-minimal
witnesses; the bound witness retains `change(7)` followed by `fail()`, exercising
the index-eight panic. Full exact-head release gates remain pending; this is
not a Solidity semantics proof.


### Unsigned modulo (development)

Typed unsigned modulo lowers to the existing Denote/EVM remainder arm with
an explicit zero-divisor arithmetic panic (0x12), preserving operand preludes
and bindings. This differs from the raw EVM MOD zero-divisor result, which
must not replace Solidity's panic. Narrow unsigned operands use their
canonical values; signed and general constant-expression modulo remain
unsupported. Quotient-identity variants transform the defined-value arithmetic
and retain the zero-divisor probe verbatim. Expanding that probe to a quotient
produced identical panic bytes but different actual EVM storage reads under
solc optimization, so it is not an equivalent variant for this instrument.
The strict touched-slot comparison remains enabled. The fixture additionally
checks the reachable-state invariant `value <= 15` before the original
zero-divisor probe, preserving an actual storage read across global solc
optimization of each variant. This strengthens the fixture; the original
zero-divisor assertion and all observation comparisons remain intact. The coverage arm has a reflexive semantics lemma;
differential and mutation validation remains pending.

Modulo quotation corruption is tested as an exact model-integrity rejection
after a successful unmodified A/B/C control: it cannot produce an executable
model because the importer compares the reified model with the original.
Generic compilation failures do not count. Value and zero-guard mutations
remain runtime differential tests requiring replayed minimal witnesses.


### ABI array length (development, unvalidated)

The candidate lowering reuses the existing schema and memory materialization.
Calldata accesses invoke the lazy static-array header with the schema-derived
element stride. Correct validation and revert ordering for length-only accesses
remain to be established against pinned solc; no new verified support or
Solidity-equivalence theorem is claimed. Both memory and calldata fixtures
retain all existing controls and add length probes and semantic mutations.

### Default scalar local initialization (development)

The importer lowers Solidity default locals of supported unsigned integer,
address, bool and bytes32 types to zero in a fresh model local. This uses the
existing local-binding semantics and does not add an oracle or proof axiom.
Uninitialized memory/storage references and unsupported scalar types reject
at the declaration. Differential fixtures, explicit-initializer variants and
a nonzero-default mutation are added; validation remains pending.

### Scalar local writes (development)

Assignment and deletion of materialized scalar locals use the existing
`assignVar` semantics, preserving declaration identities and conversions.
The RHS prelude executes before assignment; deleting assigns zero. Parameter
expressions and aggregate/reference targets are not treated as writable locals.
No new oracle or axiom is introduced. Focused differential validation is pending.

### Invariant scalar loops (development)

A Solidity loop is lowered to existing `forEach` only with a zero uint256
counter, strict counter < bound condition and unit increment. Structural
analysis traverses all nested steps and rejects writes to the counter or
source local bound. Since iteration i satisfies i < bound <= 2^256-1, the
post-body increment is representable. Supported bodies cannot modify
parameters indirectly. Array-length hoisting, break and continue remain
outside this rule. Native differential and proof checks are still pending.

### ABI array-length loops (development)

Hoisting is admitted only for a schema-resolved ABI array and a body whose
recursive statement whitelist excludes memory writes and external calls. The
length decoder still executes at the first condition even for zero iterations.
This relies on preservation of the decoded header and calldata; memory-frame
proofs and native differential validation remain pending. No new oracle or
axiom is introduced. Future memory/call support must preserve this check.

### Development helper-loop lowering

The helper-loop draft shares existing bounded-loop validation and ABI memory-frame requirements. Its nonreturning body dispatcher rejects helper-loop returns instead of substituting root-return semantics. Helper results continue through the existing scalar inlining mechanism. No new oracle or trusted semantics arm is introduced. Native differential, rejection and mutation validation remains pending.

### Development mapping-struct member writes

This draft uses the existing pinned-solc storage layout and existing Denote/compiled `setStructMember`/`setStructMember2` semantics. Unsigned members must be present in the resolved layout; opaque members and key preludes at assignment are rejected. Alias keys are frozen at declaration to preserve storage-pointer identity. The alias issue is currently a source-audit concern awaiting runtime reproduction; tests, mutation witnesses and full release validation are pending.

### Development internal helper expression effects

The helper continuation delegates expression statements to the same exact assignment/delete/require lowering as root entry points. It introduces no new Denote instruction, oracle or trusted semantics arm. Helper scope restoration and scalar-result continuation remain unchanged. The draft fixture, generated variants, rejection controls and effect-drop mutation still require native and full release validation.

Stateful helper calls in ordinary binary operands or call arguments are not assigned an unverified Solidity evaluation order. A declaration-based source check precisely rejects those contexts; pure/view calls retain their existing behavior. The new guards and short-circuit write fixture are not yet kernel or runtime validated. The prior tuple-return require-helper audit establishes only its own pinned fixture's observation order.


### Development mapping fixed arrays

The importer uses pinned solc's resolved layout base/length/rounded footprint and
the existing masked mapping-struct instructions. Element i uses word
i / floor(256/width) and bit offset (i % floor(256/width))*width. This introduces
no new Denote semantics or oracle. Readonly memory copies materialize element
values at declaration; descriptors are restored at helper/block/loop scope
boundaries and reset between entry points. Unsupported memory uses and write
operand effects reject precisely. Preliminary recorded-hash A/B/C tests passed;
new-head focused variants, controls, mutation detections and full release gates
remain outstanding. No whole-contract or solc-Yul equivalence proof is claimed.

A separate fixed-array key/index helper audit on `2a448958` observed identical
stamp/order, revert bytes and rollback across32transactions on the pinned
A/B/C routes. This is fixture-scoped differential evidence, not a proof about
all key/index expressions or other solc settings. Existing rejection controls
and the full release gates remain required.


### Development fixed-array assignment order

The candidate lowering evaluates and captures RHS values before evaluating
mapped fixed-array key/index preludes and before bounds checks. This relies on
the pinned solc 0.8.34 via-IR profile; the retained A-only order fixture observed
RHS/key/index stamp `312`, exact RHS error priority and rollback. The fixture
is not a universal compiler-order proof. Dedicated A/B/C variants, mutation
witnesses and full release gates are pending. Existing unsupported-expression
and storage-layout checks remain applicable; external effects/calls are not
admitted by this change. No Denote semantics arm is added: capture, control
flow, panics and masked storage writes use the existing model semantics.


### Development discarded helper expression statements

Resolved internal/private scalar-result calls reuse the existing inliner and its
scope, recursion, argument-order and reference guards. The result is materialized
before being discarded; every prelude instruction, storage read, event and revert
remains observable. No new Denote semantics, oracle or ECM is introduced. This
statement rule does not model CREATE2 or replace deployment effects. Differential
fixtures, generated variants, near-miss rejections and the registered effect-drop
mutation remain pending native validation; no whole-contract equivalence is claimed.

Helper-result continuations also reuse the exact root `emit` lowering, keeping events
before the continuation and rollback intact. The fixture retains helper events;
a separate event-drop runtime mutation and anonymous/dynamic event rejection
controls are registered. Native validation remains pending.

### Development encoded-byte-local descriptors

The importer reuses existing ABI encoding, memory-copy and real Keccak paths.
An initialized bytes local records a declaration-id payload pointer/length after
evaluating its initializer once. Aliases reuse the descriptor. No new Denote
instruction or oracle is introduced. These descriptors do not expose a Solidity
length-header pointer, mutating byte operations, reference helper arguments or
CREATE2; those source forms remain rejected. Branch, loop, helper and root scopes
restore descriptor bindings together with existing reference environments.

The 64-transaction uncommitted draft fixture passed A/B/C; generated variants,
runtime mutants and located controls await final native/exact-head validation.
This does not establish general bytes memory equivalence or deployment semantics.

### Development named-helper result contexts

Named scalar helper results are lowered to fresh declaration-bound local slots
initialized before body effects. Existing scalar-write/branch/require/event
semantics are reused. Implicit fallthrough observes the result slot; explicit
returns terminate the helper path. Nested helper inlining restores the caller's
result context, return declaration id, lookup maps and scalar types. Existing
full-word single-terminal assembly keeps its direct expression lowering.

Assembly result assignments must resolve their target identifier through
`InlineAssembly.externalReferences` to the active helper return declaration id
(`!isOffset`, `!isSlot`, no suffix, `valueSize == 1`); shadowed local targets
with the same spelling reject. Reference-local declarations erase their name from
the Yul identifier map for their lexical scope. Assembly result assignments keep
the raw word they write, as solc's stack slot does; Solidity reads clean narrow
words where solc does, and Yul reads of narrow named results observe the raw word
(#2912). This is a lowering choice checked against solc 0.8.34 (legacy and via-IR,
clean and dirty words), not a new assumption. No new Denote arm, axiom or Yul
builtin is introduced; code deployment and general raw memory remain unsupported.
Expanded type/scope/shadowing cases, runtime and guard mutants, generated
variants, located controls, exact-head release gates and the pilot check remain
pending.

### Development numeric Yul expressions

Untyped decimal and hexadecimal Yul numeric literals are parsed without rounding
or word truncation; out-of-range values reject. Two-argument Yul `add` lowers to
the existing wrapping word addition expression. Neither rule adds a Denote arm,
oracle, external effect or project axiom. General assembly, raw memory and
deployment remain unsupported. In particular, accepting literals does not make
CREATE2 executable or make an encoded-byte descriptor a Solidity object pointer.

Generated variants, two runtime mutation rules and eight located controls are
registered in the draft. Native A/B/C validation and all exact-head release gates
remain pending; no new semantic-equivalence or Midnight-unlock claim is made.

### Development struct fixed-size array members and root fixed-size array returns

Fixed-size inplace unsigned scalar array members inside mapping-backed structs
are expanded into synthetic `StructMember` entries only for slices that touch
the array member (`usedStructFixedArrays`), preserving existing `opaqueMembers`
reporting and layout declarations for slices that only access scalar struct
fields. Element reads and writes reuse the existing `structMember` /
`structMember2` / `setStructMember` / `setStructMember2` Denote and compiler
arms with explicit `Panic(0x32)` bounds guards; whole-struct `delete` and
whole-array `delete` remain rejected. Unnamed root fixed-size scalar array
returns (`T[L] memory`) lower to `L` static ABI return words (`returnValues`)
from either an inline array literal or a local fixed-size array snapshot
without introducing new Denote instructions or project axioms.

### Development `abi.encodeWithSelector`, `.selector` byte buffers, and extended Yul builtins

`lowerSelectorBytes` and `abi.encodeWithSelector` reuse the existing word-memory
allocation and byte-lane copy primitives (`AbiEncoding.staticWords`,
`AbiEncoding.packedBuffer`, `AbiEncoding.copyBytes`) and require a pure selector
receiver (`type(contract ...)`, `this`, literal, or local/parameter variable) so
storage-variable receivers cannot introduce optimizer-dependent `SLOAD` trace
differences. `lowerYul` extends the single-assignment inline assembly subset
with `sdiv`, `smod`, `exp`, `byte`, `signextend`, `slt`, `sgt`, `caller`,
`address`, `timestamp`, `number`, and `chainid`, pinning `Expr.smod`,
`Expr.byte`, and `Expr.signextend` in `Coverage.lean` by `rfl` without adding
project axioms or `native_decide`. External contract calls, `<addr>.code`, and
`abi.decode` remain explicitly rejected with source-located diagnostics.

### Development `string` and `bytes` storage variables (`encoding == "bytes"`)

Top-level `string` and `bytes` storage variables (`layout.encoding == "bytes"`,
`numberOfBytes == 32`) reuse the existing `Expr.storageArrayElement` and
`Stmt.setStorageArrayElement` AST constructors on scalar `FieldType.uint256`
fields to represent computed-slot `sload`/`tload` and `sstore`/`tstore` at
`keccak256(abi.encode(uint256(slot))) + i` without adding new `Expr` or `Stmt`
constructors, project axioms, or `native_decide`. Both reads, writes, and
`delete` enforce `solc`'s `Panic(0x22)` storage-encoding invariant on the base
slot word (`(raw & 1) == ((raw & 255) / 2)` when `0 < (raw & 255) < 64`), clean
trailing bytes of the final word on long writes, and zero out stale long-storage
words when shrinking or transitioning from long (`>= 32` bytes) to short (`< 32`
bytes) encoding. Storage `bytes` indexing (`b[i]`), `.push` / `.pop`, and
storage-pointer locals remain rejected with located diagnostics.

### Physical memory migration carrier

`ContractState.byteMemory` and the pure operations in `PhysicalMemory` provide
byte-addressed memory with exact overlapping-write and outside-byte frame proofs.
Canonical memory stores now update physical bytes and recompute the complete
legacy `memory` observation. Arbitrary supplied initial fields are not
automatically coherent: preservation of pre-existing word observations requires
the explicit `PhysicalMemory.Coherent` predicate. The `DenoteMemory` store
soundness law states the actual physical update; its historical isolated-word
helper is not asserted to model overlapping writes. Basic byte-memory laws are
shared from `Verity.Core.ByteMemory`. Legacy word-valued external calls clear
the raw byte-return buffer, as recorded by their complete-state success law. These carrier proofs do not expand
the importer support set or establish physical-memory execution equivalence. The executable
EDSL writes memory only through this carrier (see "Executable EDSL memory, hashing and
CREATE2").

# Byte-exact external-call boundary prototype

`Verity.Core.Model.ByteExternalCall` defines requests and responses using
`List UInt8`, retaining arbitrary-length return and revert payloads. Its
adversary is an explicit parameter with a proved static-success world
preservation obligation. Failure has no committed world by construction;
access traces survive call failure and outer rollback. The world parameter
must contain all account state and logs, and accesses must identify accounts
and slots when connected to execution.

`Verity.Core.Model.DenoteByteExternalCalls` attaches that carrier to the actual
`DenoteState`, `ContractState` and account-qualified `StorageKey` types. Its
executable call step preserves caller bindings, retains failed-call accesses,
and rolls back all storage keys and events on an outer frame failure. Raw
returndata goes to the exact byte buffer `ContractState.rawReturndata`; it does not
update the legacy word-valued `ContractState.returndata`.

`Compiler.SolidityImport.ByteCallTransactions.bubble` connects failed raw
responses to the existing `Transactions.finishFrame` using
`StmtOutcome.revertWithData`. It restores the entire entry world and retains
the touched-access trace. A successful child response is explicitly rejected
by this bubbling operation. It does not decode a successful interface return
or implement a call instruction.

`Compiler.Modules.SolidityStaticCall.uint256Module` is a development ECM
transport for static interface calls with one `uint256` result. Unlike the
exact-size Oracle module, it accepts at least 32 return bytes, decodes the
first word, rejects shorter successful data and bubbles failure bytes. No
callee interface behavior is assumed (`axioms := []`); the adversary determines
the response. Its compilation `proofStatus` remains `.assumed`: 17 real-EVM
solc-versus-generated-Yul cases validate the transport, but no Yul translation
proof or importer integration is claimed. Quotation reconstructs the closed descriptor. Canonical Denote dispatch is
being validated on the physical-memory branch; importer admission is still absent.

`DenoteByteExternalCalls.decodeStaticUint256` now uses the byte response to
produce the canonical Denote return/revert outcome. Through the unchanged
transaction finisher, its status and exact return/revert bytes agree with all
17 recorded A/C oracle-transport cases. Three compiled decoder mutations are
detected. This is a response-decoder check; B request construction, adversary
dispatch, cross-account traces, and complete imported-function A/B/C execution
are still unverified.

The composed static step now constructs the request using bounded selector,
address and ABI-word types and supplies it to the adversary. The readonly mock
constructor can depend on the complete request and current world, and preserves
the world by construction. Focused tests check calldata encoding, request-dependent
target dispatch, raw failure bytes and account-qualified touched slots. The separate helper is retained for boundary proofs. The physical-memory
branch now also dispatches the closed descriptor through canonical Denote;
the full imported-function replay adapter is still incomplete.

Closed ECM transport data now participate in module identity, quotation and
canonical compiler dispatch. Metadata must match the descriptor's canonical
module; for tagged modules the compiler ignores the opaque closure and compiles
from the descriptor. Quotation reconstructs that same module. This closes the
function-quotation gap without selecting semantics by module name. Canonical Denote dispatch uses an explicit byte adversary and gas allowance,
not the legacy word-return/call-index oracle. Missing instrumentation and
contradictory descriptor metadata fail closed. Scratch names avoid capturing
argument identifiers; ordinary transport output retains its original names.

This is an independent boundary prototype. The importer, EVM gas accounting, full cross-account replay adapter, and
compiled-model equivalence proof remain incomplete. No new external Solidity construct
is admitted by this module, and its lemmas do not prove an external contract's
behavior. Real-EVM observations remain separate validation evidence until
the same requests and responses execute through all three routes.

On the physical-memory branch, the canonical staticcall arm performs selector
and argument stores in emitted-Yul order, updates the allocation word, evaluates
the target afterwards and constructs calldata from the resulting physical bytes.
It copies the first response word into the same scratch region and retains the
entire raw response separately. Raw returndata size, optional-bool checks,
returndata copying and revert forwarding use that buffer; a legacy call clears it on
success and stores the oracle's revert bytes on failure.
Transaction initialization clears both byte memory and its word observation.
The trace instrument observes argument expressions in their actual intermediate
states and retains explicit foreign accesses even on failure or short success.

Gas is a required explicit boundary input, not a computed gas() value or a
proof of EIP-150/allocation/OOG behavior. Memory address-space/resource limits
are not yet related to real EVM execution. Canonical replay fixtures use explicit
request-dependent response/access mocks; comparing against preserved real-EVM
observations does not independently verify the foreign callee's implementation
or trace generation. Full source-import A/B/C and mutation/generator/rejection
registration remain prerequisites to publishing new supported Solidity calls.

The public function, transaction, and sequence runners now accept an explicit
byte-call environment. Foreign initial storage and account-qualified observations
are permitted only with that environment; neither callee code nor responses are
inferred from a reference execution. `StaticOracleMocks` supplies a deliberately
limited fallback-only program: three storage reads produce the return value,
failure flag and byte length, and a fresh private memory produces the response.
Its 66-case real-EVM check covers exact success/revert bytes, all three accesses,
unchanged storage and absent events, including bytes crossing the Solidity memory
preamble. Other configured behavior still requires a separate program model.
The mock request domain explicitly lists oracle code and known empty accounts.
Unknown targets, the caller, and reserved precompiles (1–17 and 256) are rejected
as instrumentation errors, never synthesized as Solidity success or revert.
Canonical Denote execution checks this domain before invoking the response
program. The total response algebra used by generic frame proofs does not
establish that a request belongs to a configured program's domain.
This functional check does not establish gas/resource equivalence, callbacks,
arbitrary external code or imported-function correctness. The manual whole-model
sequence fixture explicitly records an unchecked local obligation for its ABI memory preamble;
that development fixture is not source-import admission or a proof discharge.

`Stmt.revertEmpty` is a separate terminating instruction whose compiler emits
`revert(0,0)` and whose Denote arm returns `revertWithData []`, without reading
memory or either return-data carrier. The byte-level frame finisher restores the
complete entry world. Generic payload/frame lemmas kernel-check without project
axioms, and a compiled mutant that propagates stale bytes is detected by the
runtime fixture. The manual whole-model A/B/C caller also exercises this revert
after a successful staticcall. ABI guards and bare builtin `revert()` now use the
new instruction, retaining their original conditions and evaluation positions.
The proof grammar also has a direct empty-revert singleton, requiring no
no-call/empty-buffer premise. Kernel-checked equations cover compilation in every
context, source and IR reverted status, exact Denote bytes, and whole-world frame
rollback. The source status observation erases payloads and the IR one records the
empty returned bytes; their equations do not establish byte-exact EVMYulLean
equivalence. General byte-call agreement and
broader proof consumers still require migration and full exact-head validation
before release; the unchanged golden and boundary tests are not that gate.

### Imported typed-interface word staticcall

`solidity_import` admits one typed external-call form: `I(a).f(args)` where `f`
is a `view` function declared in an interface whose parameters are `address`,
`uint256`, `bytes32` or `bool` and which returns one `uint256`, `bytes32` or
`bool`, `a` has type `address`, every argument has its parameter's type (or is a
non-negative integer constant for `uint256`) and lowers without prelude
statements, and the call is a whole single-variable initializer, the right-hand
side of `=` to an identifier, an expression statement, a builtin `require`
condition, or (recursively) an operand of a short-circuit `&&`/`||` in one of
those positions. Every other external call, call option, receiver form,
argument or placement still fails closed with a located diagnostic. The call
lowers to the closed `SolidityStaticCall.uint256Module` transport with solc's
`functionSelector` and the arguments as ABI head words (`address` masked to 160
bits and `bool` normalised to `0`/`1`, as solc's encoder does; importer values of
those types are already clean, so the masks are defensive and have no
differential witness). A `bool` result is followed by an importer-emitted
`revertEmpty` when the decoded word exceeds `1`, mirroring solc's
`validator_revert_t_bool`; `bytes32` and `uint256` results are the raw word.
A root containing such a call starts from solc's free pointer `0x80`
(`mstore(64, 128)`), so the transport's pre-call pointer bump never overlaps
its own argument words in Denote. Its
Denote arm (pinned by `execStmt_ecm_staticUint256_arm` and admitted by the
`staticUint256Covered` coverage predicate) runs the byte request against the
explicit adversary and reports instrumentation failures as a payload-free
`.revert`, never as a Solidity revert observation.

Trust boundary changes:
- The callee is arbitrary: no interface behavior is assumed (`axioms := []`).
  Denote is parameterised by the adversary; validation uses explicit mocks
  (`checked-static-oracle-v1`, whose bytes, status and accesses are compared with
  real EVM by `check_checked_static_oracle_mock.py`, and `word-static-oracle-v1`,
  whose response folds the calldata size, selector and every argument word in
  order and is compared with `WordStaticOracle` through the A/B/C campaign) and
  one account without code. The mocks do not establish behavior of any deployed
  oracle.
- Gas is not modelled. Solidity forwards `gas()` (all but 1/64); Denote passes
  the instrument's explicit allowance. Callee out-of-gas, call-depth and
  memory-expansion failures are outside the validated domain.
- solc 0.8.34's omission of the code-existence check for calls with return data
  is relied on: an account without code is a successful empty response, hence a
  zero-byte revert. This is checked differentially, not proved.
- Evaluation order is only admitted where it is source order by construction
  (whole statement values); helper composition such as `q(a) + q(b)` relies on
  left-to-right inlining, which matches via-IR and is exercised by the fixture's
  failing/overflowing oracle pairs in both orders. Short-circuit operands reuse
  the importer's `&&`/`||` lowering, which places the right operand's call inside
  the branch Solidity evaluates. A `require` condition containing a call is
  lowered before the custom-error arguments, matching solc 0.8.34 via-IR, which
  evaluates those arguments unconditionally after the condition. Arguments
  without prelude statements cannot revert or write, so their order relative
  to the receiver is unobservable.
- Verity's CEI checker counts every ECM as an interaction barrier. Imported
  functions whose only barriers are these closed staticcalls (erasing them leaves
  a CEI-clean body) carry `allowPostInteractionWrites` and the unchecked local
  obligation `solidity_static_call_cei`: STATICCALL cannot change state, so no
  reentrant write window opens. Such functions consequently do not qualify for
  `CEIProofBackedExecution`. The cross-function reentrancy gate already exempts
  staticcall-summarised ECMs and is unchanged.
- The transport's compilation `proofStatus` remains `.assumed`; agreement of the
  compiled model with solc and Denote is differential evidence
  (`InterfaceStaticCallSequence` and `InterfaceWordStaticCallSequence`, three
  equivalent variants each), not a proof.

### Imported SSTORE2-style `create2` and struct event parameters

`solidity_import` now admits Yul `create2(0, add(buf, 0x20), mload(buf), salt)`
as the whole value of a Yul assignment or `let`, where `buf` is a never-reassigned
`bytes memory` local initialised by `abi.encodePacked` / `bytes.concat` whose
leading hex literal starts a checked `DenoteCreate2.templateCost` initcode
template, and `emit` of events with non-indexed struct parameters passed as
memory struct variables next to indexed value-type parameters. Every other
`create2` value/offset/size/buffer/prefix shape, `create`, indexed structs and
other event shapes fail closed with a located diagnostic. The constructs lower
to two new closed byte transports, `SolidityCreate2.module` and
`SolidityLog.module`, whose Denote arms are pinned by `execStmt_ecm_create2_arm`
and `execStmt_ecm_log_arm` and admitted by `closedTransportCovered`.

Trust boundary changes:
- Denote's CREATE2 is `Create2Opcode.execute` (#2504) over the frame's physical
  byte memory (#2508): initcode bytes are read from memory, never supplied, and
  only the checked templates execute. Other initcode, a missing gas allowance or
  unsupported opcodes are payload-free instrumentation `.revert`s, never
  Solidity reverts or fabricated deployments. Keccak comes from the model oracle.
- Gas is not tracked across the frame. The parent gas at the opcode is the
  instrument's explicit `ByteCallEnvironment.gas`; outcomes that depend on the
  gas consumed before the opcode (parent or child out-of-gas, deposit-gas
  failure) are outside the validated domain. Memory size, and so expansion
  cost, follows Denote's physical memory, which `mload` does not expand.
- The importer's template check inspects the initializer literal only; a Yul
  `mstore8` lowered before the `create2` drops the template of every buffer it
  may write. When its address is a local variable, that variable is also
  checked against every `create2` of the root, whatever their order; any other
  write that runs later is not tracked. Denote rechecks the
  actual initcode bytes at execution; the compiled model executes whatever
  initcode is in its memory.
- Verity's CEI checker counts every ECM as an interaction barrier, and a
  `create2` ECM (call-summarised) opens a cross-function reentrancy window.
  Imported functions whose only barriers are closed transports carry
  `allowPostInteractionWrites` with the unchecked obligation
  `solidity_closed_transport_cei`; functions whose only windows are closed
  `create2`s carry `reentrancyTrusted` with `solidity_create2_initcode_reentrancy`.
  Both rest on the templates copying and returning their payload without a
  call; this is checked by the importer and Denote, not proved for compiled
  code. Such functions do not qualify for `CEIProofBackedExecution`.
- Logs carry the declaration's `eventSelector` as topic 0, cleaned indexed
  topics and the `abi.encode` payload of the non-indexed arguments; Denote
  records them as `Verity.Event` values whose `indexedArgs` hold every topic,
  which only the closed log transport produces. Non-word payloads are
  instrumentation errors.
- Both transports keep compilation `proofStatus := .assumed`; agreement of the
  compiled model with solc and Denote is differential evidence
  (`Create2BytecodeAndStructEmitSequence`, three equivalent variants, accounts
  discovered from EVM CREATE2 traces), not a proof. `DenoteAgreement` excludes
  every closed byte transport, so no source-semantics agreement is claimed.

### Imported `type(C).creationCode` and adversarial constructor `create2`

`solidity_import` admits `type(C).creationCode` for a concrete, non-abstract contract `C`
whose `solc` `evm.bytecode.object` is non-empty and free of unlinked library placeholders
(`__$...$__`), together with Yul `create2(amount, add(buf, 0x20), mload(buf), salt)` where
`amount` is constant `0` and `buf` is an un-reassigned `bytes memory` buffer whose bytes
begin with `type(C).creationCode` (alone or via `bytes.concat` / `abi.encodePacked`,
including through internal `bytes memory` helpers and OpenZeppelin `Create2.deploy`). It
lowers to the closed byte transport `SolidityCreate2Dynamic.module resultVar`, executed in
Denote by `executeByteCreate2Dynamic`, pinned by `execStmt_ecm_create2Dynamic_arm`, and
admitted by `closedTransportCovered`.

Trust boundary changes:
- `solc` compiles `C`'s creation bytecode under the exact import `Profile` (`evmVersion`,
  `viaIR`, `optimizerRuns`, `bytecodeHash`, `remappings`); interfaces, libraries, abstract
  contracts, empty creation bytecode, and unlinked library placeholders fail closed with a
  located diagnostic.
- Because `C`'s constructor executes arbitrary EVM initcode (which may call external
  contracts, deploy contracts, revert with custom error data, or re-enter the factory),
  `SolidityCreate2Dynamic` is **never** `reentrancyTrusted`. Every root containing it is
  classified under `onlyClosedCallStateWindows` with `reentrancyAdversarial := true` and
  `solidity_post_call_state_access`.
- `executeByteCreate2Dynamic` enforces EIP-3860 (`size ≤ 49152`), physical memory expansion,
  creator balance and 64-bit nonce pre-checks, creator nonce increment, deterministic
  EIP-1014 address derivation `keccak256(0xff ++ thisAddress ++ salt ++ keccak256(initcode))[12:]`,
  Osaka collision (`collidesOsaka`), and EIP-170 / EIP-3541 runtime code bounds (`≤ 24576`
  bytes, non-`0xef` prefix), while routing constructor execution (`ByteExternalCall.Kind.create2`,
  `calldata := initcode`) to the explicit `ByteExternalCall` adversary:
  - On constructor success, `observed.world` is committed with `target`'s returned runtime
    code and `nonce ≥ 1` (so a second `CREATE2` with the same `(salt, initcode)` collides),
    `rawReturndata` is cleared to `[]` (EIP-211), and `resultVar` binds `target`.
  - On constructor revert or exceptional halt, child state rolls back to the post-nonce-increment
    parent world, `rawReturndata` holds `observed.returndata` (exact revert bytes for
    `LowLevelCall.bubbleRevert()`, or `[]` on collision / exceptional halt), and `resultVar`
    binds `0`.
- Compilation keeps `proofStatus := .assumed`, backed by smoke checks, located fail-closed
  controls, and the 4-cell A/B/C differential campaign `check_proxy_factory` (`0.8.34`/`0.8.38`
  × `via-IR`/`legacy` + negative control).

### Imported inline-assembly `call` / `staticcall` over memory

`solidity_import` admits, inside inline assembly, `call(gas(), target, 0, inOffset,
inSize, outOffset, outSize)` and `staticcall(gas(), target, inOffset, inSize, outOffset,
outSize)` with effect-free operands, as the OpenZeppelin 5 `SafeERC20` and
`AuthorityUtils` blocks and Solady's `SafeTransferLib` write them; with them,
`returndatasize()`, `extcodesize(a)` (of an account other than the executing contract,
as for `<addr>.code.length`), `mload`/`mstore` at fixed addresses below `0x80`
(scratch space, free-memory pointer, zero slot), and the bubbling pair
`returndatacopy(p, 0, returndatasize())` + `revert(p, returndatasize())`, which lowers to
`Stmt.revertReturndata`, as well as a contiguous `returndatacopy(copyDst, src, len)` +
`revert(revDst, len + (copyOff - revOff))` pair (plus an optional adjacent `mstore(0x40, bump)`
advancing past the copied bytes when targeting a non-escaping `let p := mload(0x40)` scratch
base) over scratch memory (`revOff ≤ copyOff ≤ 0x40`) or a `yulScratchBase` (`revOff ≤ copyOff
≤ 0x1000`), provided every prefix byte in `[revOff, copyOff)` was unconditionally written, `src`
and `len` are pure scalar expressions with compile-time literals below `2^64`, and no earlier
free-pointer write dirtied `0x40`. A call with a nonzero value, without `gas()`, or with
effectful operands, any other `returndatacopy`, and a block that leaves the zero slot
nonzero fail closed with a located diagnostic. The calls lower to the closed byte
transport `YulMemoryCall.module isStatic resultVar`, whose Denote arm is pinned by
`execStmt_ecm_yulMemoryCall_arm` and admitted by `closedTransportCovered`.

Trust boundary changes:
- The callee is the explicit byte adversary of `ByteExternalCall`, as for the other
  call transports: a successful `call` may commit any world, including the caller's
  storage and memory, so re-entrant effects are part of the Denote semantics. A
  `staticcall` must preserve the world (`Response.valid`). Proofs that rely on a callee
  not re-entering, or not changing the caller's memory (which no EVM callee can), state
  it as a hypothesis on the adversary.
- As on the EVM, the first `min(outSize, returndatasize)` bytes of the returned or
  revert data are copied to `outOffset` whether or not the call succeeds, the return
  data buffer is replaced, and the transport binds `0`/`1` and never reverts by itself.
  A nonempty calldata or output range ending beyond `2^32` bytes is an exceptional halt
  with empty return data, standing for the memory-expansion cost no allowance covers. An
  empty range expands no memory, so its offset is unconstrained, as on the EVM.
- Gas is not tracked: the transport forwards `gas()` in compiled code and the
  instrument's `ByteCallEnvironment.gas` in Denote.
- Writes below `0x80` act on the same physical memory the rest of the frame uses; the
  importer's free-pointer prologue makes `mload(0x40)` start at `0x80` on every route.
- Reads below `0x80` see only what the block itself wrote: a fixed-address `mload` must
  read a scratch word an `mstore` at exactly that address in the same block wrote, or the
  zero slot. solc's code generator leaves mapping-slot hashes and other data in the
  scratch space, and the importer's allocations are not solc's, so the free-memory pointer
  is read only into a variable that restores it, places a bubbled revert (a
  `returndatacopy(p, 0, returndatasize())` + `revert(p, returndatasize())` pair), or acts as a
  non-escaping `yulScratchBase` for bounded `keccak256` or a prefixed `returndatacopy` + `revert`
  (lowering to `Stmt.returndataCopy`, which enforces EIP-211 `src + len ≤ returndatasize` in
  `Nat`, producing an exceptional halt `.revert` on out-of-bounds/wraparound rather than a
  `REVERT` payload, followed by `Stmt.revertMemory`), and a block that overwrites it with an
  `mstore` must restore it (unless the `mstore(0x40, bump)` immediately borders the terminal
  `returndatacopy` + `revert` and advances `p` past the copied bytes).
- The memory a call sends or receives obeys the same rule. A nonempty input range must be
  the payload of a `bytes memory` local (`add(buf, 0x20)` with size `mload(buf)`), literal
  bytes below `0x80` that fixed-address `mstore`s of the block wrote unconditionally, or a
  statically bounded non-bumping scratch-base slice `(ptr [+ off], size)` (`off + size <= 4096`)
  with clean `0x40` whose every byte in `[off, off + size)` is marked written (`mstore`/`mstore8`)
  on every reaching path, writes inside a plain nested block excepted (admitted only as `inOffset`/`inSize` of `staticcall`, value-free `call`,
  or `delegatecall`, never as `outOffset`, `target`, `value`, `gas`, or `outSize`); a
  nonempty output range must be such a payload or written scratch bytes below `0x40`, so a
  call never writes the free-memory pointer or the zero slot. Writes inside an `if` body do
  not count after it. `add(buf, 0x20)` is admitted only as a call operand: the model's
  allocation addresses are not solc's.
- One output range may be a word the block did not write: `call(gas(), t, 0, in, inSize,
  0x00, 0x20)` followed by `mload(0x00)`. A return (or revert) of fewer than 32 bytes leaves
  the end of that word as solc's code generator left it, usually the last mapping key or array
  slot it hashed. Those bytes are arbitrary in the model: `YulScratchLeftover.module` binds
  `ByteExternalCall.Adversary.leftoverWord entry index`, which is stored at `0x00` before the
  unchanged `YulMemoryCall` copies the returned prefix over it. The first
  `min(32, returndatasize())` bytes are exact, so a return of 32 bytes or more does not depend
  on the word. No axiom and no assumption about the callee is involved.
  - `leftoverWord` is a new field, not a new axiom. `entry` is everything the frame started from
    (`FrameEntry`: the world at entry, the selector, the exact raw calldata if any, the decoded
    parameters and the immutables), recorded once by `DenoteState.enter`; `index` is the frame's
    `externalCallIndex`, which every read advances and nothing resets inside a frame. The
    adversary may give any word to any `(entry, index)` (`leftover_words_free`). A hypothesis on
    `respond` does not constrain it.
  - Why the real words are among them: for each real execution there is an adversary whose run
    gives the same words. The adversary is a function, so two reads with equal arguments must
    really hold equal words. Two frames of one contract with equal entries run the same code on
    the same inputs, and the adversary answers their calls alike, so they run the same way up to
    the same read. The world at the read would not do: a frame may have overwritten the storage
    from which it computed the word. The argument uses two assumptions already made for every
    byte call. Gas is not modelled: a frame or callee that behaves differently only because of
    its remaining gas is outside the domain. And a callee's answer is a function of the request
    and the world, which holds every account's storage. One statement concerns one deployed
    contract, whose selector and calldata pick the entry point, with each frame's selector and
    calldata set as in the call; two contracts or two compilations are two adversaries. Imported
    code reads no other frame input: `Denote`'s index-based call results (`externalCallSucceeded`
    and the like) are unreachable from it, so a hand-written model that uses them with this read
    is outside the argument when runs that share an adversary differ in them.
  - What a theorem over every adversary covers, for a property it proves of every run, under the
    model's other assumptions. For the source contract: one frame, with a word per call,
    loops and inlined helpers included; a transaction whose frames are entered by
    self-delegation, such as a batch; several transactions run under one environment, or under
    one environment per step (`CalleeEntryPointSequence`); and re-entered frames, whether they
    share the outer frame's adversary or have their own (`ReentrantEntryPointSequence`). For the
    compiled contract: the same statements, with the words its own `mload(0x00)` reads, so by
    another adversary. It does not cover a statement that relates the source's words to the
    compiled contract's, or a theorem about one fixed adversary.
    `scratch_leftover_binds_any_word` proves the freedom of one read,
    `leftover_words_of_distinct_entry_worlds` that of two frames. That a real run's words are a
    function of `(entry, index)` is the argument above, not a theorem;
    `check_scratch_output_call.py` fails if two traced frames with equal entries hold
    different words.
  - The default `none` never stands for zero, and neither does a frame without a recorded entry.
    `Transactions.executeBody` and the self-delegate handlers report an error. `execStmt`, and
    `denoteFunction` and the raw entry `denoteRaw` above it, give a payload-free `.revert`, as for
    the transports' other instrumentation errors. So a theorem over a fixed adversary that does
    not set the word says nothing about the call, "it reverted" included. The widened fragment
    `DenoteFunctionCalls` (`executeFunctionWithCalls`, `denoteFunctionWithCalls`) has no leftover
    word: it refuses every such read with the same payload-free `.revert`
    (`leftover_refused_with_calls`), so a theorem about it says nothing about this call either.
  - No existing source of arbitrary values fits. The world a callee commits covers successful
    non-static calls only, and the true hypothesis that a callee cannot change its caller's
    memory would fix the bytes. `externalCallReturnValues` is absent from
    `ByteCallEnvironment`, so every such call would revert and theorems would hold vacuously.
    The model's own memory holds determinate bytes that differ from solc's.
  - The compiled contract reads its own `mload(0x00)` there, one of the allowed words, and
    storing it back changes nothing. It need not be solc's word, so for a return of 1 to 31
    bytes, all zero, source and compiled contract may accept or reject differently; both are
    allowed by the model. `check_scratch_output_call.py` checks each against the model run with
    the word that contract really held, and claims no agreement between the two there.
  - Any other output range over unwritten bytes, a `staticcall` or value call, a partly written
    word (also after an `mstore8` that may have written a byte of it), a second such call in the
    block and a read of part of the word reject. Only a write that is a statement of the block
    itself counts. A word written in a branch, a loop body, a nested block or a Yul function the
    block calls counts as unwritten, even if that write always runs: the model allows every word,
    which includes the written one.
  - A direct assignment or declaration `x := staticcall(gas(), t, in, inSize, 0x00, 0x20)` over
    unwritten scratch `0x00` (outside Yul function bodies and `for`-loop `pre`) is admitted via
    `YulScratchLeftover` (`YulMemoryCall.module true`) when every subsequent `mload` in the block
    (until unconditional `mstore(0, ...)`) uses a number literal offset ≥ `0x20` or `0` guarded by
    unsigned `returndatasize() >= 0x20` (`eq` ≥ `0x20`, `gt`/`lt` ≥ `0x1f`, `iszero(lt/gt)` ≥ `0x20`
    via eager `and` over pure builtins or structured `if`/`switch`), with at least one guarded read
    and no intervening call, user-defined Yul function (even shadowing a builtin name), or partial
    `[0x00, 0x20)` write clobbering `returndatasize()`. Unguarded `staticcall(..., 0x00, 0x20)`
    stays rejected unchanged (`GuardedStaticcallScratchSequence`, `--variant guarded-staticcall`).
- A non-static call opens a cross-function reentrancy window and is classified with the
  closed low-level calls (`isClosedLowLevelCall`); a `staticcall` with the closed static
  calls (`isClosedStaticCall`).
- Compilation keeps `proofStatus := .assumed`; agreement with solc and Denote is
  differential evidence (`YulMemoryCallSequence` against recording call responders, an
  account without code and an EOA), not a proof.

### Imported linked library calls (`linkedLibrariesMatchSource`)

Off by default: a `public` or `external` library function called from outside its
library compiles to a `DELEGATECALL` into the account linked at deployment, and the
importer rejects it. A profile that sets `linkedLibrariesMatchSource := true` adds this
assumption:

- **Assumed (not checked)**: every library such a call reaches, directly or through a
  nested linked call, is linked to an account whose code behaves as solc's compilation
  of that library from the same solc input. The import cannot see the `--libraries`
  linking step or the deployed code. A deployment can discharge it by comparing each
  linked account's runtime code with solc's `deployedBytecode` of the library, after
  linking the libraries it calls itself (`__$…$__` placeholders) and masking the library's
  own address, which is written at deploy time: the leading `PUSH20` on the legacy
  pipeline, the `immutableReferences` ranges on via-IR. With different code (for example a
  stub source for a library built by another toolchain) every proof that uses the root
  is void.
- **Model**: a direct runtime `L.f(...)` call in an imported function (`immutable` inline
  initializers stay outside this slice) is replaced by `f`'s body in the caller's frame,
  with value-type arguments and results ABI-cleaned across the call and `bytes memory`
  arguments and results copied into fresh 32-byte-aligned memory on entry and return
  (preserving copy-in and copy-out isolation, `Panic(0x41)` allocation bounds, and
  trailing-byte zeroing).
  Admitted only for value-type, `storage` and `bytes memory` arguments, value-type and
  `bytes memory` results, and bodies
  that reach no `msg.data`, `msg.sig`, `gasleft()` or frame-dependent inline assembly
  (only flat Yul `let` / single-target assignment blocks over `extcodesize` and pure word
  arithmetic/bitwise/comparison builtins referencing mutable value-type locals or
  parameters of the enclosing callable are admitted, with `checkCodeReadTargets` still
  rejecting any `extcodesize` operand that may hold `address(this)`; everything else in
  helpers, user-defined operators, nested linked calls and modifiers rejects), in a root
  that reads no Yul `returndatasize()` (the DELEGATECALL sets the return-data buffer, the
  inlined body does not); everything else rejects with its location. The frame equivalence relied on (same storage, transient
  storage, `msg.sender`, `msg.value`, `address(this)`, logs, block context; the library's
  revert data forwarded; cleaned value-type and fresh-copied `bytes memory` ABI round
  trips) is EVM and solc
  behaviour, checked differentially, not proved.
- **Not preserved**: gas and the call depth limit (as for every call transport); the
  free pointer and unallocated memory after the call, since the library's allocations
  are made in the caller's memory.
- **Surfaced**: each root lists its linked calls in the import report
  (`FunctionStatus.linkedLibraryCalls`), its model carries the local obligation
  `solidity_linked_library_matches_source` with status `assumed`, and the flag is part of
  the import digest.
- **Evidence**: `LinkedLibraryCallSequence` (A/B/C with both libraries deployed and linked:
  storage effects, events, `bytes memory` copy-in/copy-out isolation and multi-return
  disjointness, forwarded custom-error, `Error(string)` and panic data,
  nested library-to-library calls; via-IR and legacy on solc 0.8.34 and 0.8.38) and
  `check_linked_library_call_rejections` (located rejections, frame-check,
  return-data-check, alias-copy-in and drop-copy-out mutants).

### Imported Solidity low-level `staticcall`

`solidity_import` admits `(bool ok, bytes memory ret) = target.staticcall(payload)` (and the
forms that omit `ok` or `ret`) with a `bytes memory` payload. It adds no transport and no
trust assumption: the call is the closed `YulMemoryCall.module true` transport above, with the
payload's data pointer and length as input range and an empty output range, so the same
byte-adversary boundary applies (a `staticcall` callee must preserve the world,
`Response.valid`; gas is not tracked; the result is `0`/`1` and the transport never reverts
by itself). The return data is then copied by `Stmt.returndataCopy` from the raw return
data the transport recorded, into an allocation that mirrors solc's `extract_returndata`
(zero-length array for empty return data). The model's allocation addresses are not solc's,
and inline-assembly word loads from `ret` or any alias of `ret` (`mload(add(ret, 0x20))`)
are rejected (`checkYulByteWordLoads`); only the `returndatasize` bytes of `ret` and its
length are observable to imported code. Agreement with solc (via-IR and legacy) and Denote
is differential evidence (`LowLevelStaticcallSequence` against calldata-folding and
storage-writing responders, an account without code and an EOA), not a proof.

### Imported bounded dynamic/unaligned Yul `mload` over `bytes`/`string memory`

A word of a buffer at a literal multiple of `0x20` (`yulPayloadWordLoad`) imports only when the
bytes observed are proved to lie in the payload; for a buffer that solc ends in zeros, its first
byte is enough. Which kinds of buffers those are is claimed where each is created
(`markZeroPadded`), follows a pointer only through assignments that all have it
(`zeroPaddedPointers`), and is differential evidence, not a proof: each kind was created over
memory filled with nonzero bytes, on both pipelines and every pinned release that compiles it, and
`check_yul_payload_word_load.py` repeats it behind an event with solc 0.8.34. A kind that is not
recorded needs all its bytes. A tail word `mload(add(buf, sub(lhs, k)))`
(`yulTailWordLoad`) only when `k ≤ lhs` and the bytes observed end inside it; the part of a tail
word before the payload is taken from the buffer's size. What solc keeps past a payload is not
modelled, so an unproved load is rejected with its location. Two facts feed these proofs besides
the source's guards: the calldata size is one value for a whole call, and an `abi.encode` with
dynamic arguments is at least as long as its head and the length words of its tails
(`Env.encodingSizeFloors`). `check_yul_payload_word_load.py` compares both forms on buffers of 0
to 69 bytes and holds the rejection rows.

### Narrow storage array indexes after inline assembly

Through via-IR solc compares a storage array index with the length before it cleans it; the model
cleans it first. An index narrower than `uint256` whose value may still be a word that an assembly
block put in a local is therefore refused there (`Lowering.dirtyStorageIndexes`). Which operations
clean a narrow value is differential evidence, not a proof (`check_dirty_storage_index.py`, with
the legacy pipeline, which cleans the index, as the control).

In addition to `mload(buf)` and these forms in `yulByteBufferLoad?`, `solidity_import` admits `mload(add(buf, ...))` (with arbitrary
`add` nesting and operand order, including commuted `add(off, buf)`) on an unshadowed modelled
`bytes memory` or `string memory` buffer (`yulDynamicByteBufferLoad?`) whenever the whole-root
exact-`Nat` forward verifier (`unprovedByteLoadSites` in `YulBufferMcopy`) proves over
`abiGuards ++ body` that `buf.size < 2^128`, `32 ≤ rawOff`, and `rawOff + readEnd ≤ buf.size + 32`
(where `rawOff` is the exact `Nat` sum of the flattened literal `< 2^64` and scalar offset terms,
ruling out 256-bit wraparound, header reads below `0x20`, and out-of-bounds reads), and that `buf`
does not alias a `ShortStrings` 32-byte allocation (`shortStringPtrVars`). For an unmasked `mload`,
`readEnd = 32`; for a literal-indexed `byte(k, mload(...))` (`k < 32`) or `shr(s, mload(...))`
(`s < 256`), `readEnd` narrows to `k + 1` or `ceil((256 - s) / 8)` because only bytes
`[0, readEnd)` of the loaded word are observable (`yulNarrowedByteBufferLoad?`; memory-expansion
gas of the trailing unused bytes is outside the model, as for all other `mload`s). Low-level
`staticcall` return data, `0x60`-default or struct `bytes` buffers (`checkYulByteWordLoads`),
linked-library `bytes` returns (`checkLinkedReturnByteWordLoads`), reassigned or escaping cursor
bindings, unproved or wrapping offsets, and non-literal offsets below `0x20` fail closed with located diagnostics.
A literal offset `0 < k < 32` reads `size << 8k | payload >> (256 - 8k)`, and the payload bytes
it observes need the same proof (`yulHeaderStraddlingLoad`). One source of bytes past the
payload is accepted without it: the root's last `memory` parameter, at a literal offset up to
`0x1000`, when two independent conditions hold (`Lowering.readsFreshParamTail`). (1) For `solc`,
on the source: every node the root reaches is of a listed kind, and the only expressions of a
reference type are names of the root's parameters, names of the `bytes memory` parameters of the
helpers they are passed to, and locals of the root declared once as that last parameter and never
assigned; any other one is refused wherever it stands, except in a value whose evaluation ends
the execution and calls no function. (2) For the model, on the lowered root
(`loadBeforeAnyWrite`): from the end of that parameter's decoding to the load, on every path that
reaches it and with a loop around it counted whole, there are only listed `Stmt` and `Expr` forms,
none of which writes memory at or above `0x40` or moves the free memory pointer. That these bytes
are then zero in `solc` (the store at `data + length`, then memory nothing has written) is read
off its ABI decoder, and that the listed source forms write no heap memory is read off its code
generators; both are tested, for empty payloads too, by `check_yul_header_word_load`, not proved. Root
`bytes`/`string memory` decoding (`AbiLowering.bytesMemoryHead`) also emits `solc`'s trailing
32-byte zero store at `data + length` so dirty calldata padding bytes match `solc` (matching
`AbiLowering.memoryBytesAt`). Agreement with `solc` 0.8.34 (via-IR and legacy) and Denote is
differential evidence (`check_yul_byte_buffer_load`, `YulByteBufferLoad`, and the
`import-yul-byte-load-*` / `import-yul-header-load-*` / `import-bytes-memory-head-tail-zero` mutants), not a proof.

### Imported bounded Yul `bytes memory` pointer reassignment

`solidity_import` admits `p := rhs` on mutable, unshadowed `bytes memory` locals (incl. uninitialized), helper
params, and root params (`lowerYulBytePtrAssign?`) for a modelled `bytes`/`string memory` buffer (`p := buf` /
`add(buf, 0)`) or nested/commuted `add(buf, ...)`. For sub-slices, `unprovedBytePtrSites` proves
`src.size < 2^128`, `32 ≤ ptrOff`, and `ptrOff + newLen ≤ src.size` in exact `Nat` over `abiGuards ++ body`,
reusing `memLoads` only across read-only statements (cleared on `.mstore`, `.calldatacopy`, `.returndataCopy`,
calls, non-halting `.ecm`, `.emit`, `.unsafeYul`, and writing branches/loops), and excludes `ShortStrings`.
`clobberedBytePtrSites` rejects aliasing with in-place writes (`mcopy` dst, `mstore8`, `b[i] = x`/`delete b[i]`, Yul call
outputs on locals or root params, struct-bytes writes). `staticcall` returndata, linked-library returns, arbitrary/`0`/`mload(0x40)`
repoints, raw escapes, `< 0x20` offsets, unproved/wrapping bounds, and unguarded `mload(add(p, ...))` (incl.
loop back-edges via `repointedBytePtrVars`) fail closed; proved non-empty sites (`size ≥ 1`) cannot run on `0x60`
defaults (`size = 0`). Agreement with `solc` 0.8.34 (via-IR/legacy) and Denote is differential evidence
(`check_yul_byte_pointer_reassign`, `YulBytePointerReassign`, `import-yul-byte-ptr-*` mutants), not a proof.

### Imported bounded Yul byte-buffer cursor `mload` and `keccak256`

`solidity_import` extends `yulDynamicByteBufferLoad?` (and `yulNarrowedByteBufferLoad?`) and adds
`yulDynamicByteBufferKeccak?` to admit un-reassigned `YulBufferCursor` bindings (`let cur := add(buf, add(off, 0x20))`
and commuted/chained forms, snapshotting `buf.pointer`, `buf.size`, and dynamic offset summands into fresh SSA
bindings at declaration so subsequent overwrites of offset locals or pointer reassignments of `buf` do not alter
`cur`) for `mload(cur)` / `mload(add(cur, c))` and `keccak256(addr, len)` over `bytes`/`string memory` payloads
(via cursor or direct `add(buf, ...)`). Every `mload` site continues to be proved in exact non-wrapping `Nat` by
`unprovedByteLoadSites`, except a literal offset into the root's last `memory` parameter that
`Lowering.readsFreshParamTail` accepts (described above; the rule is the same through a cursor), and checked by
`checkYulByteWordLoads` / `checkLinkedReturnByteWordLoads`; every `keccak256` site is proved by
`unprovedByteKeccakSites` (`len = 0 ∨ (32 ≤ rawOff ∧ rawOff + len ≤ size + 32)` with `size < 2^128`) and excludes
`ShortStrings` allocations via `shortStringPtrVars` taint closure. A hash, unlike a word load, is also accepted over
low-level `staticcall` return data when its range is proved (`LowLevelReturnDataFixture.hashReturnSlice`). Unmasked
Yul assignments of `keccak256` to narrow `address` locals remain via-IR-only via `cleanYulNarrowWord?` and
`checkYulCleanedNarrowReads` (rejected on legacy, except when the target is the single named return of an internal
helper, which both pipelines accept). Unproved/wrapping/below-`0x20` ranges, reassigned or escaping
cursors, and `ShortStrings` fail closed with located diagnostics. Agreement with `solc` 0.8.34 (via-IR/legacy) and
Denote is differential evidence (`check_yul_bytes_cursor_load_keccak`, `YulBytesCursorLoadKeccak`,
`import-yul-bytes-{cursor,keccak}-*` mutants), not a proof.

### Imported typed external calls without return values

`solidity_import` admits `I(a).f(args...)` as a whole expression statement when `f` is
`nonpayable` or `payable`, is called without value and returns nothing. solc 0.8.34
(via-IR) evaluates the receiver and then the arguments, reverts with no data when
`extcodesize(a)` is zero, encodes the selector and arguments at the free pointer,
calls with `gas()`, forwards a failed call's return data and ignores a successful
call's return data. The importer evaluates the same operands in the same order (effectful
operands reject), reads the code size through the closed `SolidityExtCodeSize` transport,
assembles the calldata in a fresh allocation and calls through the closed
`YulMemoryCall.module false` transport with an empty output range, followed by
`Stmt.revertReturndata` on failure.

Trust boundary changes:
- The callee is the explicit byte adversary of `ByteExternalCall`, as for the other
  call transports; a successful call may commit any world, so re-entrant effects are
  part of the Denote semantics, and the call is classified with the closed low-level
  calls (`isClosedLowLevelCall`).
- solc writes the calldata above the free pointer without advancing it; the import
  allocates it, so the free pointer after the call and the contents of unallocated
  memory differ from the source. Neither is observable to code that only reads memory
  it allocated or wrote.
- An earlier lowering sent these calls through the optional-bool low-level call
  transport, which binds `1` for an account without code and reverts on return data
  that is not a `bool`; solc reverts for the former and accepts the latter. That
  lowering is removed.
- Compilation keeps `proofStatus := .assumed`; agreement with solc and Denote is
  differential evidence (`InterfaceVoidCallSequence` against recording call responders
  of every response shape, an account without code and an EOA), not a proof.

### Imported external `try` with a return value or a revert-data catch clause

`solidity_import` also admits `try I(a).f(args...) returns (T v) { A } catch { B }` for an
interface function with one return value `T` among `uint*`, `int256`, `bool`, `address`,
contract types, `bytes1`, `bytes4` and `bytes32` (as a `staticcall` when `f` is `view` or
`pure`), and `catch (bytes memory reason) { B }` as the catch clause of either form. The
call goes through the same closed `YulMemoryCall` transport, without the code-existence
check, as solc omits it when return data is expected.

Trust boundary changes:
- On success the first return word is read with `returndatacopy` and validated before `A`
  (`abiDecodeScalarGuard?`): fewer than 32 bytes or a word outside `T` revert with no data
  and are not caught, as solc's decoder does. Types the guard does not fully validate
  (narrow signed integers, other `bytesN`, enums) reject at import.
- `reason` is materialized from the raw return data as solc's `extract_returndata` does;
  only its bytes and length are observable, not the address of the model's allocation.
- No new transport and no change to the callee model: the evidence is the Denote
  observations of `TryCatchChecks` (valid, dirty, short and wrong-selector responses,
  reverts with and without data, an account without code) and the located positive and
  negative controls of `check_interface_static_call_rejections.py`, not a proof or an
  A/B/C campaign.

### Imported low-level calls with a value

`solidity_import` admits `(bool success, bytes memory returndata) = target.call{value: v}(data);`
(either component may be omitted) on an `address`-typed receiver, where `data` is any
admitted `bytes` value. It lowers to the closed byte transport
`YulMemoryValueCall.module resultVar`, compiled to `call(gas(), target, v, p, len, 0, 0)`
and executed in Denote by `executeByteYulMemoryValueCall`, pinned by
`execStmt_ecm_yulMemoryValueCall_arm` and admitted by `closedTransportCovered`.

Trust boundary changes:
- A call whose value exceeds `selfBalance` fails before any account runs, with empty
  return data, as on the EVM. Otherwise the value is debited from `selfBalance` (unchanged
  for a call to the executing account) and the request, carrying the value, goes to the
  explicit byte adversary on the debited world. A failed call keeps the pre-call world,
  so the value is refunded. The target's credit, and any balance it moves, is part of the
  world the adversary commits; the importer does not model other accounts' balances.
- Gas is not tracked, as for the other call transports; the `gas` call option is
  rejected because its stipend semantics are not modeled.
- The call is classified with the closed low-level calls (`isClosedLowLevelCall`), so it
  is a trailing reentrancy window: only storage-free statements may follow it, now
  including copies of the return data (`Stmt.returndataCopy`) and memory reverts
  (`Stmt.revertMemory`), which touch no storage.
- A named `returndata` is materialized after the call as solc's `extract_returndata`
  does; reassigning it rejects.
- Compilation keeps `proofStatus := .assumed`. The evidence is the Denote observations of
  `ValueCallChecks` (value and calldata delivery, debit, underfunded and failed calls,
  error forwarding, the helper form), located controls in
  `check_external_code_and_low_level_call_rejections.py` and
  `check_storage_rejections.py`, the A/B/C differential campaign
  `check_yul_memory_call --variant value` (against `RecordingValueCallResponder` and
  `recording-value-call-responder-v1`, covering funded transfers, refunds, underfunded
  failures and empty accounts), and the value-call mutation anchor in
  `check_memory_call_mutations.py`.

### Imported inline-assembly value calls and `LowLevelCall.returnData()`

`solidity_import` also admits the OpenZeppelin v5 `LowLevelCall` / `Address` inline-assembly
shapes: `call(gas(), t, v, add(buf, 0x20), mload(buf), 0, 0)` with an effect-free, possibly
nonzero value `v` over a `bytes memory` payload (lowering to the same closed
`YulMemoryValueCall.module` transport above; literal `0` keeps `YulMemoryCall`), and the
`returnData()` block `r := mload(0x40)`, `mstore(r, returndatasize())`,
`returndatacopy(add(r, 0x20), 0, returndatasize())`, `mstore(0x40, <end of r>)` over a
`bytes memory` return variable (admitting any order of those three non-overlapping statements,
an optional `let size := returndatasize()` before or after `mload(0x40)`, and a temporary
`let p := mload(0x40)` assigned to `r := p` at the end, since `p ≥ 0x80` keeps `0x40`, `[p, p+0x20)`
and `[p+0x20, p+0x20+len)` disjoint).

Trust boundary changes:
- The `returnData()` block lowers to a fresh zeroed buffer (`AbiEncoding.packedBuffer`) of
  `returndatasize()` bytes filled by `Stmt.returndataCopy`; only its bytes and length are
  observable, not the address of the model's allocation. Other block shapes keep their
  existing located rejections.
- Inline-assembly value calls inherit the exact `YulMemoryValueCall` balance/refund and
  trailing-call reentrancy boundary above (`isClosedLowLevelCall`, `stmtAfterTrailingCall`);
  `delegatecall` is not part of that value-call family: an inline-assembly
  `delegatecall(gas(), target, in, inSize, out, outSize)` lowers through
  `YulMemoryDelegateCall.module` and runs against the explicit byte-call adversary with the
  caller, `msg.value` and storage context preserved, and Solidity-level
  `target.delegatecall(...)` lowers through the same closed transport (see below).
- Compilation keeps `proofStatus := .assumed`. The evidence is `LowLevelReturnDataChecks`
  and the A/B/C campaign `check_low_level_returndata.py` (solc bytecode, Lean Denote,
  Verity Yul) against recording, reverting, underfunded and empty-code targets; it is
  differential evidence, not a proof. The prefixed `returndatacopy` + `revert` and reordered /
  temporary-pointer `bytes memory` copy shapes are additionally exercised on both via-IR and
  legacy (`0.8.34`) by `check_yul_memory_call.py --variant returndata-copy`, located rejections in
  `check_yul_memory_call_rejections.py`, and targeted mutants in `check_memory_call_mutations.py`.

### Imported self-dispatch delegatecall

`solidity_import` admits `(bool success, bytes memory result) = address(this).delegatecall(data);`
(either component may be omitted) on `address(this)` without call options, both standalone,
inside a storage-free `multicall` batch loop, and inside a batch loop followed by transient
resets (`tstore`), storage/transient reads, and closed `STATICCALL`/`CALL` deferred checks
(`onlySelfDelegatePostCheckWindows`). It lowers to the closed byte transport
`YulMemoryDelegateCall.module resultVar`, compiled to
`delegatecall(gas(), address(), p, len, 0, 0)` and executed in Denote by
`executeByteYulMemoryDelegateCall`, pinned by `execStmt_ecm_yulMemoryDelegateCall_arm` and
admitted by `closedTransportCovered`.

Trust boundary changes:
- **In-place self-`delegatecall` dispatch (`Denote.buildSelfDelegateHandler` /
  `TransactionAccess.buildTracedSelfDelegateHandler`):** when `target % 2^160 == thisAddress`
  and `DenoteState.selfDelegate` is configured (wired automatically by `SequenceRunner.execute`
  and `ModelResponders.selfDelegateEnvironment`), `executeByteYulMemoryDelegateCall` dispatches
  in-place to the model's own external entry points rather than routing to an opaque external
  adversary. It preserves `CALLER` (`sender`), `CALLVALUE` (`msgValue`), `ADDRESS`
  (`thisAddress`), `immutables`, persistent and transient storage, logs, balance, account
  world, and nested external `byteCallAdversary`/`byteCallGas`, while isolating child memory
  and returndata, swapping `(calldata, calldataSize, selector)` to the subcall payload, and
  rolling back all persistent, transient, log, and account-world state on subcall revert.
  - **Self-code assumption:** in-place dispatch assumes that `address(this)` holds the
    imported contract's own runtime code during execution (consistent with `#2936`'s `selfCode`
    boundary; proxy/delegatecall contexts where `address(this)` executes different bytecode are
    outside this assumption).
  - **Termination and fail-closed domain:** dispatch recurses structurally on an explicit
    recursion-depth `fuel : Nat` (`defaultSelfDelegateFuel := 8`). Fuel exhaustion, ambiguous
    selectors, and `< 4`-byte or unknown-selector payloads on a model with fallback/receive
    return `.error` (failing closed as `.revert`, never silently returning `success = false`).
    When no fallback/receive exists, `< 4`-byte payloads, unknown selectors, and ABI decode
    failures revert with empty data `[]` (matching Solidity/EVM and compiled Yul).
- `payable` callers containing a self-delegatecall are rejected at import: a `payable` batch
  loop reuses `msg.value` across every sub-call, which the lowering does not model.
- Call options (`{gas: ...}`) on `delegatecall` reject; Solidity-level `target.delegatecall(...)` lowers through the same closed `YulMemoryDelegateCall` transport (see below).
- A standalone self-delegatecall is a trailing reentrancy window (`isClosedLowLevelCall`);
  a storage-free batch loop is admitted under `onlySelfDelegateLoopCEIClean`
  (`stmtAfterTrailingSelfDelegate` / `stmtAfterTrailingCall`).
- A self-delegatecall followed by transient resets (`tstore`), storage/transient reads, and
  closed `STATICCALL`/`CALL` deferred checks (with **no** persistent `SSTORE` writes or logs at
  or after the self-delegatecall, and no non-closed interactions) is admitted under
  `onlySelfDelegatePostCheckWindows` (checked by the importer, not proved). Such functions
  carry `reentrancyAdversarial` (never `reentrancyTrusted`), `allowPostInteractionWrites`, and
  the unchecked obligation `solidity_post_call_state_access`. An arbitrary-target
  `YulMemoryDelegateCall` is excluded from `onlySelfDelegatePostCheckWindows` (it never gains
  post-delegatecall storage or transient reads/writes), and persistent `SSTORE` writes after any
  delegatecall stay rejected (storage-free event logs after a delegatecall to any target,
  including `address(this)`, are admitted separately under `onlyClosedPostDelegateLogWindows` below).
- Parameterized `tload`/`tstore` wrappers (such as UDVT `TransientSlot` libraries used by
  `ReentrancyGuardTransient`) are admitted in closures with Solidity `transient` state
  variables only when the lowered slot expression resolves to a hashed constant base
  `≥ 2^128` (disjoint from linear transient state slots); runtime or `< 2^128` slots fail
  closed.
- Gas is not tracked, as for the other call transports.
- Compilation keeps `proofStatus := .assumed`. The evidence is `SelfDelegateAndRawSlotEip712Checks`,
  `SelfDelegateBatchChecks` (in-place `msg.sender`/`msg.value`/`immutables` preservation,
  fuel exhaustion, fallback/receive fail-closed, `onlySelfDelegatePostCheckWindows` positive
  and negative guards), the A/B/C campaign `check_self_delegate_call`, and the 4-cell A/B/C
  campaign `check_self_delegate_batch` (`0.8.34`/`0.8.38` × `via-IR`/`legacy` + negative
  control).

### Imported storage-free events and pre-delegatecall closed calls with `delegatecall`

`solidity_import` admits storage-free event logs (`Stmt.emit`, `SolidityLog`) and late
`require`/revert/return after a closed `YulMemoryDelegateCall` to any target — including
`address(this)` — (inline-assembly `delegatecall(gas(), ...)`, Solidity `target.delegatecall(data)`,
conditional `delegatecall`/`call` branches), as well as earlier closed `CALL`s with storage
reads/writes, logs, or value calls before the `delegatecall` (even with no post-delegatecall
event), under `onlyClosedPostDelegateLogWindows` (`TransportBarriers.lean`, checked by the
importer, not proved). A `delegatecall` target runs in the caller's frame and may write any
storage slot and emit any log of this contract directly (not bounded by `ReentrantCallees`).
Post-delegatecall storage reads/writes, transient writes, `selfBalance`/`codehash` reads,
follow-up calls, and `delegatecall` loops stay rejected under this rule (after a
self-delegatecall, `onlySelfDelegatePostCheckWindows` above admits storage and transient reads
and closed calls); admitted functions carry `reentrancyAdversarial`,
`solidity_post_call_state_access`, and `--deny-proxy-upgradeability` visibility, with no new axiom,
ECM, or Denote change (`PostDelegatecallEventChecks`, `check_low_level_delegatecall --variant post-events`, `transport-post-delegate-log-*`).

### Imported raw transaction dispatch and its assumed ECMs

`Verity/Core/Model/DenoteRawDispatch.lean` runs a transaction whose calldata is raw bytes rather
than `4 + 32*n` words: `SourceDispatch.selectRaw` selects by the physical four-byte prefix (a
shorter payload reaches the fallback, or reverts with exactly `0x` when there is none),
`planRaw` refuses a value a nonpayable entrypoint cannot accept, `decodeRaw` binds the physical
ABI head, and `denoteSelected` executes the selected body on the payload's own frame. Raw mode
runs only against a `CertifiedDispatch` — a surface certified from solc's own
`evm.methodIdentifiers` and ABI on the same pinned compilation, re-checked against the model by
`SequenceRunner.certifiedSourceDispatch` (name resolution, selector equality, payability
equality, no duplicate selectors) — so a partial import, a survey, a projected or overloaded
surface, and a contract with a `receive` entrypoint carry no certificate and are refused, while
ordinary payable roots certify when their `isPayable` flag matches solc's ABI.

Incoming value: `denoteRawWithWorld` credits `tx.msgValue` to the executing account
(`creditIncomingValue`, which fails closed with `incoming transaction value overflows uint256
balance` rather than wrapping past `2^256`) before the body runs, and `denoteSelectedWithWorld`
restores the transaction frame on any revert — `denoteRawWithWorld_revert_restores` proves that a
reverted raw transaction leaves the world exactly as it was entered, so the credit is rolled back
with the rest of the execution. `denoteRaw` drops the post-state for callers that do not need it.
`PaddedCalldataInputChecks` pins a 7-wei forwarding call from a zero balance, the same call
reverting (0 → 0 and 10 → 10) and the overflow refusal.

Three ECMs back the raw paths and keep `proofStatus := .assumed`; each is pinned by an `rfl`
coverage lemma in `Compiler/SolidityImport/Coverage.lean`:

- **`SolidityReturnRawMemory.module`** — a terminal inline-assembly `return(offset, size)` over a
  literal slice of scratch bytes the block wrote on every path below `0x40` (or a zero size at
  any literal offset) returns those physical bytes without ABI packing
  (`execStmt_ecm_returnRawMemory_arm`). A nonempty range whose natural end exceeds
  `yulMemoryCallRangeLimit` is an exceptional halt with no return data — never an allocation, a
  truncation into a success or an empty return. `EntryPointInvariants.finishFrame_failed_world`
  keeps a failed frame's world. The observed bytes land in `observedReturnBytes`.
- **`RawCalldataCopy.module`** — a fixed `calldatacopy(dst, 0, calldatasize())` copies the frame's
  own calldata into memory (`execStmt_ecm_rawCalldataCopy_arm`). It is admitted only on a raw
  frame whose calldata is present and whose size matches, and a range past
  `yulMemoryCallRangeLimit` halts as above.
- **`PaddedCalldataInput.module`** — materializes one fixed ABI/memory layout for the padded
  calldata call: `[0..4)` selector, `[4..36)` `address()`, `[36..68)` `caller()`, `[68..100)`
  `callvalue()`, `[100..132)` offset `128`, `[132..164)` `n = calldatasize() - 64`,
  `[164..164+n)` the raw calldata copy, and `[164+n..164+n+32)` a trailing zero word, returning
  `164 + ceil32(n)` (`execStmt_ecm_paddedCalldataInput_arm`). Preconditions are checked, not
  assumed: `64 ≤ frameSize`, `164 + n + 32 ≤ rangeLimit = 2^32`, a compiled `invalid()` guard
  before the wrapping arithmetic and memory writes, a raw frame, and
  `PaddedCallInputBounds.fullPadStoreExtendsPastInput`. The importer admits it only for the
  constant 64-byte trailer shape it can prove unwritten (`Yul mstore requires a fixed address`
  otherwise).

### Validation instrument: imported-model static responder

`imported-model-static-v1` (`ModelResponders.lean`) lets the Denote route of a
pinned-sequence campaign (`scripts/solidity_differential/pinned_sequence.py`)
answer `STATICCALL`s from the tested contract to a dependency deployed next to it.
The dependency runs as its solc bytecode on the source and compiled routes; on the
model route its own imported model executes the selected external `view`/`pure`
function in Denote over the dependency account's storage (`.contractSlot account _`
read as that model's plain slots) and the dependency account's own balance, with
fresh transient storage and every other storage channel (including storage arrays)
empty, and returns its
exact return or revert bytes and qualified storage accesses without changing the
caller world. It is a validation instrument, not an importer feature and not a
semantic claim about external calls: no Solidity construct is admitted by it.
Requests outside its domain (value-carrying or non-static calls, other targets,
calldata that is not a selector plus whole words or does not bind, selectors that
do not pick one imported read-only function, executions that log, change a stored
word, access another storage channel through a traced read or do not finish) are instrumentation errors, never a Solidity success or
revert. Models with immutables are rejected.
`test/ByteExternalCall/ModelResponderDomain.lean` checks each of these
rejections and an in-domain answer from the callee's own storage. The responder's answers are trusted
only as far as the dependency's imported model is: corpus configurations require
the dependency to be another sequence of the same project and settings, whose own
A/B/C campaign runs in the same check, and every dependency slot the source or
compiled route touches is observed and compared on the model route too.

### Validation instrument: selector-dispatched call responder

`selector-call-responder-v1` (`SelectorResponderMocks.lean`) is the Denote twin of
`SelectorCallResponder.sol`, for campaigns whose contract calls several functions of one
account, some by `STATICCALL`. It answers from a table in the account's storage: the first
entry whose selector matches the calldata answers, a view entry without writing, a recording
entry after counting the call and recording its calldata (a `STATICCALL` to it is an
exceptional halt), and a failing entry by reverting with its data; no match is an empty
revert. `respond_staticcall_valid` proves that a `STATICCALL` commits only the world it
started from. The mock establishes nothing about any deployed contract; its agreement with
the Solidity responder is differential evidence (`check_selector_responder.py` over five
tables, an account without code and an EOA).

### Validation instrument: reply-recording call responder

`recording-reply-responder-v1` (`CallResponderMocks.lean`) is the Denote twin of
`RecordingReplyResponder.sol`, for campaigns whose contract decodes the return data of a typed
external call (`(bool, bytes memory)` results, `BoolBytesCallSequence`) and for campaigns that
only need real callees that answer or revert and record what they were sent
(`BatchCalldataArraySequence`, `StructArrayBytesArgSequence`,
`EncodedCallArgumentSequence`). Every call to a
configured account is answered with one raw reply of at most 256 bytes held in the account's
storage (the first `length` bytes of eight stored words), returned or reverted with exactly as
stored, so a campaign can answer with any well-formed or malformed return data. A recording
answer first increments a call counter and records the calldata size, its first four words
and the call value in the account's storage, so a wrong selector, argument order or value is
a storage difference between the routes; a view answer (flag bit 1) is given without
recording, so a `STATICCALL` gets it; with flag bit 2, calldata of exactly four bytes (a
parameterless selector) is answered with the call counter as one word, also without recording,
so a view call shows how many recorded calls came before it; any other `STATICCALL` to a
recording answer is an exceptional halt, as the Solidity responder's `SSTORE` is. An account listed as empty answers every call
with empty success and touches nothing. A request is accepted only for a `CALL`, or a
value-free `STATICCALL`, to such an account or to a configured account whose configuration is
well formed (`replyWellFormed`: a reply length of at most 256 and an unsaturated counter), and
never to the executing contract or a reserved precompile. `respondWithReply_staticcall_valid`
proves that a `STATICCALL` commits only the world it started from. The mock establishes
nothing about any deployed contract; its agreement with the Solidity responder is differential
evidence (`check_bool_bytes_call.py`, over replies of several sizes, heads and malformations,
reverting replies, view replies, an account without code and underfunded value calls;
`check_batch_calldata_array.py` and `check_struct_array_bytes_arg.py` compare what the callees
recorded, as storage, across the routes).

### Validation instrument: value-bearing calls and default entry points

`Transactions.executeBody` and `executeTracedBody` run a top-level body in `enterFrame world`:
`beginTransaction world` (a fresh frame, the persistent world kept) with the call's value
credited to the executing account (`creditCallValue`: `selfBalance`, which the statements read,
and the balance of the account entry, which the `CREATE` paths debit, both gain `msgValue`). A
reverting frame rolls back to `beginTransaction world`, the world before the value moved, so
`executeBody_failed_world` and the `resetPreserves` obligations of `EntryPointInvariants` keep
their statements; a successful frame keeps the value. The model credits the callee only: the
caller's debit, whether the sender holds the value, and the transfer of value to a frame
below the top one (credited to `selfBalance` only, as before) are not part of it, and the
differential harness funds the sender on the EVM routes, so an underfunded sender is outside
the validated domain. `Denote.denoteFunction` is unchanged: it starts from the world it is given,
and `SequenceRunner` hands it `creditCallValue initial` after its own revert checks.

`SequenceRunner` is an independent statement of the dispatcher, not a use of the compiled one,
and is validated against it and against solc: a transaction whose calldata selects a function of
the model runs it, after the revert that a nonzero value gives a function that is not `payable`
(empty revert data, nothing credited, no storage touched); a transaction with `defaultDispatch`
(calldata that selects no function of the model, checked against the model's selectors) runs
`receive` when the calldata is empty (`calldataLength` `0`), else `fallback` (which also takes
empty calldata when there is no `receive`), else reverts with empty data, with the same revert for a
nonzero value sent to an entry point that is not payable. The runner rejects, with a located
message, a default call whose selector is a function of the model, empty calldata that is not a
default call, argument words or a length other than zero with empty calldata, and a model with two
`receive` or two `fallback` functions; `receive` and `fallback` are never reached by name.
The public `denoteFunction` derives `calldatasize` from the selector and the argument words (four
bytes plus whole words), so the body of an entry point reached with empty calldata cannot read
`calldatasize()` or `msg.data` consistently with the traced frame: that is outside the validated
domain, and the fixtures of this instrument do not read them. The importer admits payable roots,
`receive()`, and parameterless `fallback()` roots (with `receive()` excluded from whole-contract
`CertifiedDispatch` raw mode), while the four combinations of default entry points are validated on
hand-written models in `PayableDispatchSequence`, imported payable roots and `receive()` run on the
same route B in `PayableRootSequence` (`check_payable_root.py`), and imported parameterless
`fallback()` roots are validated by `FallbackRootChecks` / `check_fallback_root.py`. The validation is
`PayableDispatchSequence` (four contracts: neither default entry point, `fallback` only,
`receive` only, and both with a `fallback` that is not payable), whose hand-written models run
A/B/C against solc and the Verity-compiled model (`check_payable_dispatch.py`, with an
independent model of the fixture and of solc's dispatcher on every call), `PayableDispatchChecks`
(the dispatch tables of the four models and the frame itself) and the controls of
`check_denote_rejections.py`. It establishes the semantics of the sequence instrument, nothing about
any deployed contract.

### Imported `<address>.code.length` and optional-bool low-level calls

`solidity_import` now admits `<addr>.code.length` on `address`-typed accounts
other than `address(this)`, and the Solady/OpenZeppelin `SafeTransferLib`
sequence of a value-free `(bool success, bytes memory returndata) =
target.call(abi.encodeCall(f, (args...)))`, the returndata-forwarding
`if (!success) { assembly { revert(add(returndata, 0x20), mload(returndata)) } }`
and `require(returndata.length == 0 || abi.decode(returndata, (bool)), reason)`,
where `f`'s parameters are `address`, `bool`, `bytes32` or `uint256`. Call
options, unbound or unvalidated returndata, other validations or reads of the
results, other calldata encodings, other placements, `staticcall`/`delegatecall`
and other `.code` reads fail closed with a located diagnostic. The constructs
lower to two new closed byte transports, `SolidityExtCodeSize.module` and
`SolidityLowLevelCall.optionalBoolModule`, whose Denote arms are pinned by
`execStmt_ecm_extCodeSize_arm` and `execStmt_ecm_optionalBoolCall_arm` and
admitted by `closedTransportCovered`.

Trust boundary changes:
- Code length reads the runtime code recorded in `ContractState.accountWorld`
  (`DenoteExternalCode.extCodeSize`), not the legacy `ContractState.codeSize`
  view read by `Expr.extcodesize`; the two views agree only where accounts are
  written through `writeAccount`. Differential campaigns install the deployed
  runtime code of every foreign account they call (`accountCode` input); the
  executing contract's own code differs between the routes, so its code length
  rejects outside a zero test (see the zero-test section below); an operand equal
  to the executing contract only at runtime is outside the validated domain.
- The callee is the explicit byte adversary of `ByteExternalCall`: a successful
  `CALL` may commit any world, including writes to the caller's own storage, so
  re-entrant effects are part of the Denote semantics rather than excluded.
  `DenoteLowLevelCall` proves that the request is
  `DenoteByteExternalCalls.callBytesRequest` from the prepared frame and that the
  transport's result is `1` exactly when `decodeOptionalBoolCall` accepts; a
  decoded `false` fails the source's own `reason`, every other rejection is a
  revert of the transport (forwarded child bytes, or empty for malformed
  returndata). Missing instrumentation or requests outside the configured
  adversary's domain are payload-free instrumentation `.revert`s.
- Gas is not tracked: the transport forwards `gas()` in compiled code and the
  instrument's `ByteCallEnvironment.gas` in Denote. Outcomes that depend on the
  gas consumed before the call (out-of-gas in the callee or caller, the 63/64
  rule) are outside the validated domain.
- Calldata is written at the free pointer, which is advanced only after the
  call. Denote frames start with zeroed memory while compiled code initialises
  the free pointer, so the transport's scratch addresses differ between routes;
  the request bytes do not, and no admitted construct reads the scratch area.
- A low-level `CALL` opens a cross-function reentrancy window. Imported
  functions whose only windows are these calls, followed by no storage read or
  write and no log, carry `reentrancyTrusted` with the unchecked obligation
  `solidity_trailing_low_level_call_reentrancy`; this trailing position is
  checked by the importer, not proved, and such functions do not qualify for
  `CEIProofBackedExecution`. Code-length reads are erased for the CEI check
  (`solidity_closed_transport_cei`) because they hand control to no account.
- Storage reads, storage writes and logs may follow such a call (and a typed
  void interface call or its `try`) when every interaction of the function is
  a closed transport (`onlyClosedCallStateWindows`, checked by the importer,
  not proved). Denote runs the post-call statements against the world the
  callee's response committed, which an unconstrained adversary chooses
  freely, including by re-entering, so the model makes no assumption about
  the callee. What is trusted is only that the compiled code does not cache
  storage across the call either, which the A/B/C campaigns
  `check_post_call_state_access.py` (wired in `suite.py`) and
  `check_reentrant_callback.py` (with real re-entrant callbacks via
  `ReentrantCallbackHook`) check differentially. Such functions carry
  `reentrancyAdversarial` (reported as `reentrancy_adversarial` in trust
  reports, never overloading `reentrancyTrusted` / `reentrancy_trusted`),
  `allowPostInteractionWrites` when the body violates CEI, and the unchecked
  obligation `solidity_post_call_state_access` recording that the source's
  post-call window is open: a proof about them must assume a callee
  hypothesis (`Denote.CallKeepsCallerStorage`, framing both `storageWords`
  and `storageArray`) or account for re-entry (`ReentrantCallees`). They do
  not qualify for `CEIProofBackedExecution`.
- Both transports keep compilation `proofStatus := .assumed`; agreement of the
  compiled model with solc and Denote is differential evidence
  (`ExternalCodeAndLowLevelCallSequence`, three equivalent variants against
  recording call responders, an account without code and an EOA), not a proof.
  `DenoteAgreement` excludes every closed byte transport.

### Imported `<address>.code` and dynamic-struct `abi.decode` returns

`solidity_import` now admits `<addr>.code` on `address`-typed accounts other
than `address(this)` as the `bytes` operand of `abi.decode` or the initializer of
a `bytes memory` local, `abi.decode(data, (S))` from `bytes memory` buffers for
structs whose complete ABI schema holds unsigned scalars and dynamic arrays of
unsigned scalars or flat scalar structs, and unnamed root `returns (S memory)`
of such structs returning `abi.decode(...)` or a memory struct variable. Other
`.code` uses, calldata sources, other members, named/tuple/helper returns and
calldata-struct returns fail closed with a located diagnostic. The constructs
lower to two new closed byte transports, `SolidityExtCodeCopy.module` and
`SolidityReturnMemory.module`, whose Denote arms are pinned by
`execStmt_ecm_extCodeCopy_arm` and `execStmt_ecm_returnMemory_arm` and admitted
by `closedTransportCovered`; decoding itself is ordinary model code generated by
`AbiMemoryDecode`. `DenoteExternalCodeCopy` proves that the code-copy arm reads
exactly `DenoteExternalCode.accountCode` (with `Panic(0x41)` exactly beyond the
64-bit allocation domain) and that the return arm stops with exactly the
buffer's words.

Trust boundary changes:
- Code reads use the runtime code recorded in `ContractState.accountWorld`
  (`DenoteExternalCode.accountCode`). In the differential campaign every code
  account is created by the model's own checked CREATE2 transport, so no code is
  supplied to Denote; `address(this).code` reads the executing account's own
  `selfCode` in `ContractState.accountWorld` (see the self-code section below),
  while aliases of `address(this)` still fail closed via `lowerCodeReadTarget`.
- The decoder mirrors solc 0.8.34's `abi_decode_*_fromMemory` checks as model
  statements, including their order relative to `Panic(0x41)` allocation
  failures. This mirroring is differential evidence over the A/B/C fixture and
  its malformed payloads, not a proof of equivalence with solc.
- The memory `return` transport halts the frame; Denote records the buffer's
  words in `observedReturnWords`. `Stmt.ecm` metadata cannot express
  termination, so the importer appends an unreachable `Stmt.revertEmpty` to keep
  the compiler's exhaustive return analysis (#738) sound; it never executes on
  either route.
- Memory expansion and allocation sizes follow the free pointer; gas is not
  tracked, so outcomes that depend on the gas consumed by large code copies are
  outside the validated domain (fixture payloads are small).
- Both transports keep compilation `proofStatus := .assumed`; agreement of the
  compiled model with solc and Denote is differential evidence
  (`ExtCodeCopyStructDecodeSequence`, three equivalent variants with accounts
  discovered from EVM CREATE2 traces), not a proof. `DenoteAgreement` excludes
  every closed byte transport.

### Imported computed `Error(string)` revert messages

`solidity_import` admits `revert(message)` and `require(condition, message)`
whose message is a computed `string memory` expression (packed encodings,
`string.concat`, string helpers, string locals and parameters). The message is
evaluated into a byte buffer by the existing byte-buffer lowering; the
`Error(string)` payload is assembled in fresh memory and reverted by a new closed
byte transport, `SolidityRevertMemory.module` (`revert(offset, size)`), whose
Denote arm is pinned by `execStmt_ecm_revertMemory_arm` and admitted by
`closedTransportCovered`. Literal and literal-constant messages keep the
existing `Stmt.require` path.

Trust boundary changes:
- Denote reverts with exactly the bytes `[offset, offset + size)` of physical
  memory (`DenoteMemory.Memory.slice`). As for the memory `return` transport, the
  importer appends an unreachable `Stmt.revertEmpty` after it so the compiler's
  exhaustive return analysis (#738) sees the terminal branch.
- The evaluation order (condition, then message, both unconditionally) mirrors
  solc 0.8.34 via-IR, established by executing solc output; it is differential
  evidence (`DynamicRevertStringSequence`, three equivalent variants), not a
  proof. The transport keeps `proofStatus := .assumed`; `DenoteAgreement`
  excludes every closed byte transport.

### Imported inline-assembly free-memory-pointer `revert` payloads

`solidity_import` extends the block-scoped `YulScratchBase` lowering (`let p := mload(0x40)`)
to admit statically bounded `revert(p [+ off], size)` payloads built via `mstore(p [+ k], v)`
and `mstore8(p [+ k], v)` (including overlapping writes, `revert(p [+ off], 0)` as `Stmt.revertEmpty`, plain and
`memory-safe` assembly, internal helpers, and an optional single terminal free-memory-pointer
advance `mstore(0x40, add(p, bump))` with `off + size <= bump <= 4096` followed strictly by
`mstore`s targeting `p` and the unconditional `revert` in the same statement list). Nonzero
payloads lower to `Stmt.revertMemory`.

Trust boundary changes:
- Memory above `mload(0x40)` is never assumed zero-initialized: a path-sensitive byte bitmask
  (`YulScratchBase.writtenBytes`, starting at `0`) requires every byte in `[off, off + size)`
  to be unconditionally written on every reaching path, 32 bytes by `mstore` and exactly
  one by `mstore8` (`if` and `for` bodies do
  not survive after the construct; `switch` intersects across arms only when `default` is
  present). `off`, `size`, and `bump` must be compile-time constants satisfying
  `off + size <= 4096` (non-wrapping `Nat` arithmetic) so no address addition wraps 256 bits.
- Unwritten bytes, dynamic offsets or lengths (including dynamic-window reverts reading past
  written words), conditional-only writes, non-terminal `0x40` bumps, bumps smaller than
  `off + size`, dirtied `0x40`, pointer escape/aliasing/reassignment, `mload(p)`,
  and mixing with a bumping Yul arena fail closed with located diagnostics.
- On the EVM and in Denote, `Stmt.revertMemory` emits exact bytes `[p + off, p + off + size)`
  and rolls back storage and events; on non-reverting paths of a conditional `revert`, `0x40`
  is unchanged and memory below `mload(0x40)` is untouched. Evidence is differential across
  solc 0.8.34 via-IR and legacy (`yul-scratch-revert`, `yul-scratch-revert-legacy`), located
  negative controls (`check_yul_memory_call_rejections.py`, `YulRevertDataChecks`), and
  mutation checks (`import-yul-scratch-revert-*`), not a source-equivalence proof.

### Imported `<address>.codehash`

`solidity_import` now admits `<addr>.codehash` on `address`-typed accounts other
than `address(this)`, as a `bytes32` value. It lowers to a new closed byte
transport, `SolidityExtCodeHash.module` (`let r := extcodehash(addr)`), whose
Denote arm is pinned by `execStmt_ecm_extCodeHash_arm` and admitted by
`closedTransportCovered`. `address(this).codehash` fails closed with a located
diagnostic, and so does a read whose lowered operand may be the executing
contract (`lowerCodeReadTarget` / `checkCodeReadTargets`): a local, helper or
modifier parameter, tuple component, conditional result or inlined helper result
bound or assigned `address(this)` anywhere in the root (on any branch, later in a
loop body, in inline assembly), directly or through another such binding, or an
operand expression that mentions either. The marks are a fixpoint over every
binding statement of the lowered root body, reset for each imported root. The same
lowered-operand rule applies to `<addr>.code.length` and `<addr>.code`.

Trust boundary changes:
- Denote answers `DenoteExternalCode.extCodeHash` over
  `ContractState.accountWorld` with EIP-1052 semantics: `0` when the account is
  empty in the EIP-161 sense (`accountEmpty`: nonce `0`, balance `0`, no code;
  storage does not count), otherwise the hash of its runtime code, so an
  existing account without code observes `keccak256("")`. The hash is the
  model Keccak oracle over the code bytes (`oracleBytesHash`, the same
  `keccakMemorySlice` boundary as error selectors and CREATE2), not a new hash.
  `DenoteLowLevelCall.executeByteExtCodeHash_eq` proves the arm binds exactly
  this value.
- Existence is read from the account world, which Denote does not populate for
  accounts it never writes. Differential campaigns install the runtime code of
  every coded account they probe (`accountCode` input), the balance of every
  funded EOA (`accountBalance` input, anvil's genesis balance) and the nonce of
  an account created from initcode that returns empty runtime code
  (`foreignNonce` input: nonce 1, no balance, no code). The probes pin both
  halves of EIP-161 existence: a balance alone and a nonce alone each make an
  account without code answer `keccak256("")`. The EOAs' nonces and gas
  payments are not modeled. The executing contract's own code and nonce differ
  between the routes and are not modeled: `address(this).codehash` and reads
  through locals or parameters bound to `address(this)` reject. The importer
  does not track the executing contract's address through storage, calldata,
  memory, or a constructor-argument immutable whose deployment write does not
  itself mention `this` (`is Q(address(this))`, a local, a helper result, a copy
  of another immutable), so an operand that reaches the read
  that way, like a runtime argument equal to the executing contract's own
  address, is outside the validated domain.
- The transport hands control to no account, so `eraseClosedTransports` erases
  it for the CEI check. A call or `create2` can change what it observes (a value
  transfer makes an empty account exist and moves its hash from `0` to
  `keccak256("")`; `create2` gives an address code). The model's account world
  does not follow what a called account does, and no A/B/C case covers a read
  after `create2` (Denote commits its code, nonce and balance), so a code-hash
  read that runs after such a statement in program order rejects
  (`codeHashesAfterChange`, checked per root; either branch of a conditional and
  every later loop iteration count). Reads before the call are admitted.
  `stmtAfterTrailingCall` (the `reentrancyTrusted` classifier) does not count a
  code-hash read as trailing-call-safe.
- Compilation keeps `proofStatus := .assumed`; agreement of the compiled model
  with solc and Denote is differential evidence (`ExtCodeHashSequence`, three
  equivalent variants over coded accounts, an account that exists through its
  nonce alone, two funded EOAs, a never-touched address and a precompile
  address), not a proof. `DenoteAgreement` excludes
  every closed byte transport.

### Imported `blockhash(n)`

`solidity_import` admits the global `blockhash(n)`. It lowers to a new closed byte
transport, `SolidityBlockHash.module` (`let r := blockhash(n)`), whose Denote arm is
pinned by `execStmt_ecm_blockHash_arm` and admitted by `closedTransportCovered`.

Trust boundary changes:
- **New environment input.** `ContractState.blockHashes : Nat → Option Uint256` gives
  the hash of a block by its number, an input of the world like `blockTimestamp`. The
  default supplies no hash. Nothing is assumed about the values: not that a hash is
  nonzero, unpredictable, or different from another block's. A theorem over every world
  covers every assignment of hashes; one that needs more has to say so as a hypothesis.
- The 256-block window is computed by the model, not assumed of the input:
  `DenoteBlockHash.blockHashWord?` answers the supplied hash exactly when
  `block.number - 256 <= n < block.number`, over natural numbers, and `0` otherwise
  (`blockHashWord?_of_mem_window`, `_of_le`, `_of_old`), whatever was supplied for a
  block outside it.
- A hash inside the window that the world does not supply is never read as `0`. It is an
  instrumentation error of the traced runner, and in the public semantics, like every
  instrumentation error, a payload-free `.revert`. A statement that a call reverts
  therefore needs the hashes it reads to be supplied to say anything about the EVM.
  This holds for Denote. The proof-side evaluators of `SourceSemantics` answer the read
  from their external-call oracle, like every closed transport except `extCodeSize`, with
  neither the window nor `blockHashes`; `DenoteAgreement` excludes such statements.
- The hash is fixed for the transaction and the read hands control to no account:
  `eraseClosedTransports` erases it for the CEI check, it opens no reentrancy window, and
  `blockHashWord?_congr` proves that it depends on the block number and the hashes alone.
  `commitCalleeWorld` keeps the caller's hashes across an external call. As for
  `block.timestamp`, the world an adversarial callee returns is not otherwise constrained
  to keep the block's fields.
- Compilation keeps `proofStatus := .assumed`; agreement of the compiled model with solc
  and Denote is differential evidence (`check_blockhash.py`: both contracts on one chain,
  its hashes read by RPC and given to Denote), not a proof. `DenoteAgreement` excludes
  every closed byte transport.

### Imported zero tests of `address(this).code.length`

`solidity_import` now admits `address(this).code.length` compared with zero
(`== 0`, `!= 0`, `> 0`, and `0 == x`, `0 != x`, `0 < x`), the shape of
OpenZeppelin's `Initializable.initializer` guard. It lowers to the existing
closed `SolidityExtCodeSize.module` transport on `address()` and exposes only
the zero test (`lowerThisCodeLengthZeroTest?`). Every other use of the executing
contract's code length (the value, a local, arithmetic, other comparisons,
named constants) still fails closed with a located diagnostic, and so do reads
through aliases of `address(this)` and inline-assembly `extcodesize` whose operand mentions `address()` or a
Yul local bound to it (admitted on `main` before, outside every A/B/C case).

Trust boundary changes:
- Denote answers from the executing account's runtime code in
  `ContractState.accountWorld`. No other imported statement reads it through
  `address(this)` or a binding of it; an operand equal to it only at runtime (a
  parameter or a value read from storage) is outside the validated domain, as for
  `codehash`, and a `CALL` or self-`DELEGATECALL` adversary may replace it (see
  below).
  A statement about the model must say whether that account has code: it has
  none while its constructor runs, including when that constructor
  delegatecalls an imported root (OpenZeppelin's proxy deploys run `initialize`
  this way), and has code in every later transaction. The source and compiled
  routes' codes differ in content and length; only emptiness is observable
  through the admitted shape, and both routes have code exactly when the
  account is deployed.
- On the EVM an account's code cannot change while its own frame runs, but a
  successful `CALL` or self-`DELEGATECALL` adversary may commit any world,
  including code for the executing account; a zero test after such a call reads
  that world. A statement proved for every adversary also covers the EVM's
  unchanged code, as for `<addr>.code.length` after a call
  (`Denote.CallKeepsCallerStorage` frames storage only, so a post-`CALL` proof
  relying on unchanged self-code emptiness must also frame
  `(accountWorld thisAddress).code`); no A/B/C case exercises it.
- Differential campaigns install the source route's runtime code for the
  executing account in Denote (`selfCode` input) for runtime transactions, and
  none for the construction replay, where both EVM routes run the sequence by
  `DELEGATECALL` from a probe's constructor.
- Compilation keeps `proofStatus := .assumed`; agreement is differential
  evidence (`SelfCodeLengthSequence`: OpenZeppelin's guard admits `initialize`
  once at runtime and twice during construction), not a proof.

### Imported `address(this).code` (EIP-7702 delegation designator check, #3107)

`solidity_import` also admits `address(this).code` (and parenthesized / `payable`
forms) as the initializer of a `bytes memory` local or the `bytes` operand of
`abi.decode` (`lowerExtCodeCopy`), lowering to the existing closed
`SolidityExtCodeCopy.module` transport on `Expr.contractAddress` (`address()`).
Other `.code` uses (`address(this).code[0]` directly, `keccak256(address(this).code)`)
and aliases of `address(this)` (`address self = address(this); self.code`) still
fail closed with a located diagnostic through `lowerCodeReadTarget` /
`checkCodeReadTargets`.

Trust boundary changes:
- Denote answers `address(this).code` from `(accountWorld thisAddress).code`
  (`selfCode` input in `SequenceRunner`), the exact same code byte list read by
  `address(this).code.length` zero tests (`SolidityExtCodeCopy` and
  `SolidityExtCodeSize` both read `DenoteExternalCode.accountCode` at
  `thisAddress`), so `bytes memory c = address(this).code; c.length == 0` and
  `address(this).code.length == 0` can never disagree in Denote.
- For EIP-7702 delegated EOAs (`0xef0100 || impl`, 23 bytes), ordinary
  delegatecall proxies, and construction (`empty`), `selfCode` is identical
  across `solc` and Verity deployments. For direct calls to an ordinary deployed
  contract, `selfCode` equals that deployment's runtime bytecode — which never
  starts with `0xef` per EIP-3541, but whose exact length and bytes differ
  between `solc` and Verity compilations. Cross-compiler differential
  equivalence therefore holds for EIP-7702 designator, emptiness, and EIP-3541
  checks, and whenever Denote's `selfCode` is instantiated with the deployed
  runtime code; exposing raw `address(this).code` bytes or length on a direct
  call to an ordinary deployed contract observes the route's own runtime
  bytecode.
- As for `address(this).code.length` zero tests, runtime-only aliases of
  `address(this)` remain outside the validated domain, and a post-`CALL` or
  self-`DELEGATECALL` adversary in Denote may commit any `(accountWorld
  thisAddress).code` unless framed by the proof.
- Compilation keeps `proofStatus := .assumed`; agreement is differential
  evidence (`SelfCode7702Sequence` via `check_self_code_7702.py` across direct
  calls, real EIP-7702 `0xef0100 || impl` execution on Anvil `osaka`, ordinary
  delegatecall proxy, and construction probe, on `solc` 0.8.28 and 0.8.34,
  legacy and via-IR), not a proof.

### Imported inline-assembly `extcodecopy` into scratch memory

`solidity_import` admits `extcodecopy(target, dst, codeOffset, size)` when `dst`,
`codeOffset`, and `size` are compile-time constants (`< 2^256`) with
`dst + size <= 0x40`, where `target` is either syntactic `address()` (lowered to
`Expr.contractAddress`) or an effect-free expression checked by
`lowerCodeReadTarget` / `checkCodeReadTargets` (aliases of `address(this)` fail
closed). For nonzero `size` with `codeOffset < 2^64`, lowering reuses the
existing closed `SolidityExtCodeCopy.module` transport, extracts the at most
three overlapping 32-byte code words with dynamic length-bounded zero-padding,
clears the temporary allocation via `calldatacopy(savedFp, calldatasize(),
mload(0x40) - savedFp)`, restores `0x40` to `savedFp`, merges only `[dst, dst +
size)` into the aligned scratch words `0x00` and `0x20` (preserving surrounding
bytes), and marks `[dst, dst + size)` in `yulWrittenBytes` (updating
`yulScratch0`/`yulScratch32` when a full word is covered). Nonzero copies fail
closed while the free-memory pointer is dirtied or while an unbumped scratch-base
pointer is active. A partially written `mload(0)` / `mload(0x20)` is also
admitted when directly wrapped in a literal `shr`, `shl`, `byte`, or nonzero
`and` mask that discards every byte absent from `yulWrittenBytes`.

Trust boundary changes and caveats:
- **Direct-call raw self-code bytes (`address()`):** Denote answers
  `extcodecopy(address(), ...)` from `(accountWorld thisAddress).code` (`selfCode`
  in `SequenceRunner`), matching the `address(this).code` precedent (#3107). In
  EIP-7702 delegated EOAs (`0xef0100 || impl`), forwarding/clone proxies, and
  construction (`empty`), `selfCode` agrees across routes; on a direct call to an
  ordinary deployed contract, however, raw `extcodecopy(address(), ...)` bytes
  observe the executing route's own runtime bytecode (which differs between `solc`
  legacy, `solc` via-IR, and Verity-compiled deployments, though none starts with
  `0xef` per EIP-3541). Cross-compiler differential equivalence therefore holds
  for EIP-7702 designator, proxy/clone, construction, and EIP-3541 prefix checks
  (and whenever Denote's `selfCode` is instantiated with the deployed runtime
  code), not for arbitrary raw self-code bytes on a direct call. Inline-assembly
  `extcodesize(address())` remains rejected because it always observes the
  deployment-specific total bytecode length across routes (only the zero-emptiness
  tests on `address(this).code.length` are route-independent), whereas bounded
  `extcodecopy(address(), ...)` is required for fixed-prefix/delegation/clone
  probes and shares the explicitly documented direct-call self-bytecode caveat
  with `address(this).code`. Runtime-only aliases of `address(this)` remain
  outside the validated domain, and post-`CALL` / self-`DELEGATECALL` adversaries
  in Denote may commit any `(accountWorld thisAddress).code` unless framed.
- **Not preserved — gas growth with target code size:** Because the lowering
  reuses `SolidityExtCodeCopy.module`, it copies all `extcodesize(target)` bytes
  into temporary memory above `0x40` and clears them afterward, whereas `solc`
  copies only `size` bytes into scratch memory. Memory expansion and execution
  gas therefore grow with the target's full runtime code size rather than `size`
  alone, so `gas()` and out-of-gas behavior can differ from `solc` — notably in
  gas-capped probes such as ERC-165-style `staticcall`s against large-code
  targets (see §6 "EVM/Yul Semantics and Gas": gas is not modeled, matching the
  memory-expansion caveat in §12 "Yul Stack Spill Pass").
- **Validation and ECM status:** Compilation keeps `proofStatus := .assumed`
  (no new axiom or ECM); agreement is differential evidence
  (`YulExtCodeCopySequence` via `check_yul_extcodecopy.py` on `solc` 0.8.34,
  via-IR and legacy, across direct, dirty-heap, delegated, minimal-clone, and
  construction contexts, plus located rejections and mutation tests in
  `check_self_code_length_{rejections,mutations}.py`), not a proof.

### Imported inline-assembly non-bumping scratch `calldatacopy` + `keccak256`

`solidity_import` extends `YulScratchBase` (`let p := mload(0x40)`, clean `0x40`, non-bumping) to admit `calldatacopy(p [+ off], d.offset, d.length)` + `keccak256(p [+ off], d.length)` for validated `bytes`/`string calldata` parameters `d` (`!inMemory`, `!signedTail`, `offsetBinding != ""`) and compile-time constant `off <= 4096`. Lowering emits existing `Stmt.calldatacopy` and `Expr.keccak256` with `encodingMemory := true` and adds no axiom, `sorry`, `native_decide`, or ECM.

Trust boundary changes:
- Only exact `(off, d.lengthBinding)` pairs copied unconditionally on the reaching path are recorded in `YulScratchBase.copiedSlices` (`writtenBytes` bits are not set, since `d.length` may be `0`, so fixed-size `keccak256`/`revert` never relies on a dynamic copy, and dynamic `revert(p, d.length)` remains rejected). Slices recorded inside `if`/`for`/`switch`/`{ ... }` are discarded on exit. `AbiLowering.bytesCalldataHead` (`offset, length < 2^64`, `data = 4 + offset + 32`, `data + length <= calldatasize()`) and `off <= 4096` prevent selector `0..3` reads and 256-bit wrap.
- Subsequent `mstore`/`mstore8`/`calldatacopy` overwrites preserve byte-definedness of previously copied slices; `0x40` stays clean, leaving live allocations intact. Mismatched parameters/offsets, uncopied/arithmetic/constant lengths, arbitrary/`calldatasize()` sources, `off > 4096`, dirty `0x40`, raw `mload(0x40)` escapes, `mload(p)`, calldata slices/views, and bumping arenas remain rejected.
- Evidence is differential across `solc` 0.8.34 and 0.8.35 via-IR and legacy (`check_yul_scratch_calldatacopy.py`, A/B/C aligned + A/C raw), located rejections (`check_yul_scratch_calldatacopy_rejections.py`), and mutations (`import-yul-scratch-calldatacopy-*`), not a source-equivalence proof.

### ABI memory proof integration

The ABI reserve, clearing and byte-insertion proofs use the canonical physical
memory update. Disjoint word observations require nonoverlapping 32-byte
windows and a coherent input world; different starting addresses alone do not
establish a frame. Whole-world postconditions retain overlapping word windows,
allocation-word writes and zero-length copy behavior. The former aligned-grid
algebra is retained in `AbiMemoryGrid` and connected to physical byte reads by
`ByteMemoryInverse` and `AbiPhysicalCopy`; it is never substituted for actual
execution. `AbiPhysicalMemory` supplies bounded loop and allocation composition.
These modules are explicitly enrolled in the generated axiom inventory. This
proof integration adds no importer admission, Solidity approximation, oracle,
project axiom, or EVM resource-equivalence claim.


### Physical memory resources in frame proofs

`Compiler.Proofs.Frames.Resource.mem lo hi` denotes physical bytes in the
half-open interval `[lo, hi)`. Its store footprint spans 32 bytes. The previous
interpretation as word starting offsets, with a one-entry footprint, is false
for overlapping EVM stores and is not retained as a frame claim. All binding,
static context, coupling composition and execution obligations remain explicit.
`ownedEq_word_window` recovers a complete contained 32-byte word observation
when both supplied worlds satisfy the physical/word coherence relation; the
physical byte frame itself requires no coherence assumption.


### Physical Error(string) payload proof

`PhysicalPayloadStores` describes sequential stores through the actual byte
carrier, with complete poststates, preserved storage/events and byte frames.
`ErrorStringPayloadIR` uses this operation for literal and pointer-relative
stores rather than the historical isolated word-map update. The pure
`applyWrites` helper and its header facts remain facts about that old algorithm;
they no longer certify interpreter execution.

The executed Error(string) theorem preserves all three original header claims
and adds the exact physical poststate. Its nonwrapping extent premise is
necessary: logical string lengths and offsets are unbounded naturals, while
actual stores normalize words and addresses. Recovered bounded chunk/header
lemmas prove every UTF-8 message byte and zero-padding byte, and
`execIRStmts_revertWithMessage_payload_slice` connects the complete physical
slice to actual compiler-emitted execution, and
`execIRStmts_revertWithMessage_revertData` proves the IR revert data is exactly
`Denote.errorStringBytes message`. The source-to-IR theorem does not yet compare
revert bytes. The native Yul revert exception carries them and `projectResult`
exposes them as `YulResult.revertData`, which `nativeResultsMatchOn` compares
with the IR's `revertData`. The
existing EVM differential checks remain required. No golden or pilot provenance changes are included.

`PhysicalMemory` supplies exact source store and transient-store head/continuation
equations. Its physical-memory correspondence requires equality of the byte
carriers explicitly; legacy word-view equality alone cannot justify an arbitrary
physical write. `FunctionBody.Base` now includes byte-carrier equality in both public and
constructor runtime/IR relations, and frame initialization copies the physical
carrier explicitly. The whole-function statement proofs now carry that stronger
relation: `runtimeStateMatchesIR_writePhysicalMemoryValue` replaces the former
isolated-word memory update for `mstore`, `return` and their compiled IR, and
requires no word-view coherence because both sides recompute the complete word
view from the same written carrier. A compiled `mstore` reduces its offset modulo
`2^256`, while the source store does not, so each source/IR store step uses the
evaluated offset's EVM-word bound.

Source and canonical Denote `return` now perform the same physical 32-byte store
at offset 0 that the compiled `mstore(0, v); return(0, 32)` performs; previously
Denote updated only the legacy word view and disagreed with the source semantics
on the byte carrier. The source `emit` scratch stores
(`SourceSemantics.eventScratchWorldAfterEmit?`) are likewise physical stores of
the signature chunk words and normalized unindexed heads at
`(ptr + 32 * i) mod 2^256`. The event bridge proves that every such key keeps the
residue of the free-memory pointer modulo 32, so distinct keys below the scratch
limit address disjoint byte extents and read back exactly. Compiled `calldatacopy`
still updates only the legacy word view on both the source and IR sides; it
preserves the byte-carrier relation but is not a physical copy.

The ABI event observables (`AbiEventObservable`, `AbiDynamicEventObservable`)
read physical memory: their log payload is the ABI word block reduced to EVM
words (`yulLogDataWords_applyStores_abiBlockWrites`), which equals the encoded
words whenever they are below `2^256`. The pure `applyWrites` layout lemmas remain
facts about the historical word-map algorithm.

### Byte-call scope of the Denote/source agreement

`Denote` executes closed byte transports against an explicit byte adversary;
`SourceSemantics` has no byte adversary. The exact return buffer lives in the
shared world (`ContractState.rawReturndata`), so both semantics carry it: a byte
transport or a caught failed call installs the callee's bytes, a successful
legacy call resets it, a transaction frame starts without one, and every
returndata reader consults it first. `DenoteAgreement.denote_evalExpr_eq` therefore holds on
every frame, and `execStmt_eq` / `execStmtList_eq` only require
`stmtByteFree` / `stmtListByteFree`. `denote_eq_sourceSemantics` keeps its
statement: the supported contract surface rejects every ECM, which implies
byte-freeness (`stmtListByteFree_of_contractSurfaceClosed`). Theorems quantified
over arbitrary function bodies (`denoteFunction_eq`, `denote_sound`,
`denote_sound_with_helpers` and the EndToEnd denote-headed wrappers) take
`stmtListByteFree fn.body = true` explicitly; without it they would equate a byte
adversary's response with the legacy word oracle, which is false.

# Initcode execution prerequisite

The bounded functional executor in `Verity/Core/Model/InitCodeExecution.lean`
decodes actual opcode bytes and does not accept an oracle-supplied runtime code.
Its nine-step theorem proves the pinned Midnight prefix returns its payload;
it does not prove equivalence with the full EVM or complete deployment semantics.
The EVM/Lean instrument tests actual runtime bytes and a semantically identical
PUSH1-zero variant. It is not an A/B/C campaign and does not extend the import
trust boundary. Gas, call depth, size/deposit/prefix checks, collisions, nonce
changes and rollback are separate deployment-transition obligations. The new
transition below addresses them as a prerequisite; its integration is still
required before source admission. CODECOPY with zero size preserves memory
without expansion.

`DenoteCreate2` now supplies a concrete account transition using typed
`ContractState.accountWorld` metadata. Its byte-hash parameter is instantiated
with the actual Keccak implementation; runtime code and successful deployment
are computed, not supplied by an adversary. The calibration derives child gas
from actual CREATE2 opcode stack/memory/gas and validates the EIP-150 allowance,
including prechecks without a traced child frame. It threads the model from the
same initial ledger and compares code, nonce, balance, sampled storage, status,
returned address and observed child gas with the real EVM. It does not yet
compare fixture ABI revert bytes/events or a model-compiled C route. Parent
opcode charging and the source-storage/account-storage representation bridge
remain explicit integration obligations; no CREATE2 importer admission is made.

The pinned Foundry 1.5.0 Osaka EVM permits creation at an address with nonzero
storage and empty code/nonce, then clears its storage. EVMYulLean at
`f7e4ee0dc8f8d5265ce822a937ab5be771f182e9` instead applies the EIP-7610
storage-collision rule in its creation semantics. This measured fork mismatch
prevents reusing that creation rule as an Osaka translation-validation target
without a fork-correct refinement. The account transition follows the pinned
real Osaka EVM and rejects only nonzero nonce/code as collisions.

`BytesObjectMemory.materialize` writes a bytes object's length, payload and
zero padding into the byte-memory layer at a supplied base address. Kernel
lemmas prove the representation and frames for later disjoint objects. The
base is not claimed to equal solc's allocator result: EVM/Lean calibration
compares relative object bytes, without establishing numeric pointer equality,
free-memory-pointer behavior, allocation overflow/panic/gas ordering, canonical
Denote word-memory refinement or a compiled-model C route. The importer still
rejects these unsupported pointer observations. A length word is encoded in
256 bits; importer integration must prove the length bound before using it.


The immutable bytes-header Yul rule exposes only the object's logical length,
resolved by the identifier occurrence's solc declaration reference. It does not
use an encoding payload pointer as an object pointer: the descriptor observes
the length word justified by `BytesObjectMemory.materialize_header`. Existing
encoding allocation and failure checks execute at the source declaration; no
header read moves or repeats those effects. Objects remain immutable, and
unrestricted numeric pointer observations and memory writes are rejected.
This does not establish a source allocator identity or admit CREATE2; the
world/account/storage/gas/compiler integration obligations remain unchanged.


### CREATE2 parent opcode composition prerequisite

`Create2ParentGas` charges the Osaka base cost, six-gas Keccak and two-gas
EIP-3860 initcode words, and quadratic memory expansion. Zero-length ranges
do not expand memory. Kernel lemmas establish the EIP-150 gas split,
conservation and bounded child refunds. `Create2Opcode.execute` derives the
child allowance from parent gas, reads initcode from actual byte memory,
executes the concrete account transition and refunds unused child gas. The
expanded memory zero-extends inactive bytes; no backing-function contents
beyond the old active range become visible. Static/size violations abort,
parent out-of-gas aborts, and nonaligned instrument memory is rejected.

`check_deployment_world --parent-opcode` compares actual EVM opcode memory,
parent continuation gas, child allowance and account transitions against Lean,
including nonce-limit prechecks. It supplies neither initcode bytes nor a child
gas allowance to the Lean opcode driver. This remains A/B calibration, not an
imported or compiled-model C campaign. Canonical Stmt integration, complete
frame gas tracking, source allocator/memory refinement, account/storage bridge,
ABI/revert/event observations and all exact-head release gates remain required.
No new Solidity construct or whole-EVM equivalence is claimed here.


### Canonical flat-storage/account coherence

Concrete account storage uses `Std.TreeMap` with kernel-checked read-after-write
and outside-frame laws. `writePhysicalSlot`, `writePhysicalSlots` and
`modifyPhysicalSlots` update flat persistent storage and the self account's
finite storage together. Batch transformers read the original world, including
when targets alias. These APIs preserve code, nonce, balance, caller metadata,
transient keys and legacy shadow channels. Legacy `writeSlot` and bulk lenses
retain their previous account-world frame; their regression is unchanged.

Canonical Denote flat scalar, packed, mapping-word and fixed-array write helpers
use the physical APIs. The reference `SourceSemantics` uses the same exact
physical transitions; the statements of `DenoteAgreement` and
`DenoteFunctionAgreement` are unchanged. `AccountStorageBridge` proves coherence
for single/batch/transformed writes and runtime-code commits to another account.
Old shadow-mapping/channel-wide compatibility operations are not asserted to
preserve this relation and must not be used as an exact deployment bridge.

The scalar differential adapters initialize finite storage through the physical
API. The sequence adapter verifies flat/account agreement for every touched or
requested persistent slot after each transaction, including rollback. This
seeds storage only: it does not fabricate creator nonce, balance or code, model
external account effects, admit CREATE2, or establish full deployment A/B/C
equivalence. Those account inputs, complete gas/memory integration and the
remaining source-admission obligations still have to be implemented.

`Compiler.SolidityImport.AdversarialEntryPointInvariants` lifts explicit per-entry-point invariants to finite sequences with a separately selected permitted Denote oracle at each call. Permission and context preservation are hypotheses, not trusted axioms or claims that arbitrary external behavior preserves an invariant. The execution relation is the real `Transactions.executeBody`; unobserved instrumentation failures cannot form steps. This is a frame-level rule, with ABI/dispatch/value-transfer obligations left explicit.

In addition to `isOrderIndependentSibling` atoms and `Expr.selfBalance`, eager binary expressions in `lowerBinary` now admit a prelude-free sibling beside a single `assignmentIn` operand when `preservesAssignmentSibling` holds (`Compiler/SolidityImport/Lowering/EvalOrderHazards.lean`): either a `.localVar` read or a (possibly singly negated) total scalar comparison of literals and `.localVar`/`.param` reads (allowing `cleanHelperResultExpr` mask/`signextend`/double-`logicalNot` wrappers) whose read binding names are untouched across every branch of the assignment's `preludePreserves` prelude (`.letVar`, `.assignVar` to other names, `.ite`, and `.panic`, mirroring `SolidityImport.prefixStmt`). Because the sibling is total and effect-free and the prelude preserves the world and read bindings on continuation, operand evaluation order between legacy and via-IR is unobservable. No new project axiom, `Denote` constructor, or ECM summary is added; AST lowering, declaration-to-binding separation, and bytecode correspondence remain trusted frontend assumptions backed by `AssignmentSiblingSequence` A/B/C differential tests (via-IR and legacy), `AssignmentSiblingChecks` negative controls, and guard mutants (`import-assignment-sibling-{self-write,comparison,prelude}-guard`, `import-modifier-unchecked-sibling-guard`).

### Solidity 0.7.6 closed `INVALID` (`0xfe`) halt transport (`Compiler.ECM.SolidityInvalid`)

`solidity_import` admits Solidity 0.7.6 `assert(cond)` by lowering a failing
condition to a new closed byte transport, `Compiler.ECM.SolidityInvalid.module`
(`ByteTransport.invalid`, emitting Yul `invalid()` / EVM `0xfe`), while Solidity
0.8.x `assert(cond)` keeps emitting `Panic(0x01)`. Its Denote arm is pinned by
`execStmt_ecm_invalid_arm` and admitted by `closedTransportCovered`.

Trust boundary changes:
- `Denote` represents an explicit `INVALID` halt with `StmtOutcome.invalid`
  (`DenoteResult.invalid = true`, `FrameResult.invalid = true`), strictly
  distinct from both `StmtOutcome.revertWithData []` (empty `REVERT`, `0xfd`)
  and payload-free `StmtOutcome.revert` (unsupported evaluation). The enclosing
  frame rolls back to the pre-call world with empty return bytes (`finishFrame_invalid`).
  Self-`delegatecall` child frames (`selfDelegateChildOutcome`) fail closed on
  `.invalid` rather than conflating child `INVALID` with `REVERT`.
- `SolidityInvalid.module` models the gas-free halt kind (`0xfe` vs `0xfd`) and
  frame rollback, not gas consumption. When one imported model answers another
  model's call (`ModelResponders`, `ReentrantCallResponderMocks`), an inner
  `INVALID` surfaces to the caller as a failed call with empty return data
  without debiting forwarded gas from the caller. It keeps
  `proofStatus := .assumed` and `axioms := []`; `DenoteAgreement` excludes every
  closed byte transport.
- Verity's conservative CEI checker treats every ECM statement (including
  `SolidityInvalid.module`) as an interaction barrier, so a function with a
  storage write after a `0.7.6` `assert` carries `allowPostInteractionWrites`
  with the unchecked `solidity_closed_transport_cei` obligation; `INVALID` hands
  control to no account and halts the frame, so erasing it leaves a CEI-clean
  body (checked by the importer, not proved).
- Three-route A/B/C differential evidence (`check_legacy_invalid`, opt-in
  `allow_invalid=True` on `Anvil.observe` requiring exact `invalid opcode: INVALID`,
  `structLogs[-1].op == 'INVALID'`, `depth == 1`, and `gasUsed == tx.gas`, while
  default `Anvil.observe` continues rejecting unexpected exceptional halts) and
  mutation coverage (`import-legacy-assert-as-revert`,
  `ecm-solidity-invalid-as-revert`, `import-legacy-builtin-guard`) confirm that
  substituting empty `REVERT` for `INVALID` in either lowering or Yul codegen is
  detected; this is sampled differential evidence, not a compiler simulation proof.
