# Pareto Credit Vault model support

This note tracks the four Verity language features needed to model the Pareto
Credit Vault (`IdleCDOCreditVault`, `IdleCDOEpochVariant`, `IdleCreditVault`)
as `verity_contract` sources that read one-to-one against the Solidity.

The inheritance chain in Solidity is

```
IdleCDOEpochVariant
  is IdleCDOCreditVault
    is PausableUpgradeable,
       GuardedLaunchUpgradable(Initializable, OwnableUpgradeable, ReentrancyGuardUpgradeable),
       IdleCDOStorage
```

and the strategy is

```
IdleCreditVault is Initializable, OwnableUpgradeable, ERC20Upgradeable, ReentrancyGuardUpgradeable
```

The vault calls the strategy about forty times, the strategy reads vault
getters about a dozen times, both call ERC20 tokens, and the vault wraps
three external self-calls in `try/catch`. Signed `int256` arithmetic appears
in the price waterfall and in withdraw-request adjustments.

## Feature 1: checked Int256 arithmetic and int256 storage

**Syntax.** `Int256` is already a word-like value type. New operations:

| Surface | Meaning |
|---------|---------|
| `Int256.safeAdd` / `safeSub` / `safeMul` / `safeDiv` / `safeNeg` / `safeMod` | `Option Int256`; `none` on the Solidity 0.8 failure boundary |
| `addPanic` / `subPanic` / `mulPanic` / `divPanic` | `Contract` wrappers, overloaded on `Uint256` and `Int256` |
| `negPanic` / `modPanic` | signed-only `Contract` wrappers |
| `slt` / `sgt` / `sle` / `sge` / `isNeg` | signed comparisons; lower to Yul `slt`/`sgt` |
| `Uint256.toInt256` / `Int256.toUint256` | bit-reinterpretation; **no range check** |

`ofNatChecked` / `toNatChecked` are omitted: Pareto's `uint256(int256(x))`
pattern is the bit-reinterpretation already provided by `toUint256`.

**Storage.** `storage last : Int256 := slot 0` now emits
`FieldType.int256` (one EVM word, layout-identical to `uint256`) so the
field round-trips through `Storage.lean`, layout reports, and
`#check_contract`. The executable slot remains a `Uint256` word; the DSL
and compilation model keep the signed tag. In the executable plane
`let x ← getStorage f` on an unpacked persistent `Int256` field binds
`Int256.ofUint256 word`, so later `addPanic`/`subPanic`/... resolve to the
signed instances exactly as in the compilation model (G28: before, `x` was
the raw `Uint256` word and `addPanic x delta` silently used the unsigned
check through the `Int256 → Uint256` coercion, reverting on valid
`int256 +=` with a negative operand and missing real signed overflow).

**Compilation model.** Bound `let x ← addPanic a b` with `Int256`
operands lowers to wrapping `add`/`sub`/`mul` plus an `slt`-based overflow
guard, or to `sdiv`/`smod` with divide-by-zero and `minValue / -1` guards.
The panic codes match the unsigned wrappers: `Panic(0x11)` overflow,
`Panic(0x12)` division by zero.

**Proofs.** Option-level success/failure is definitional in
`Verity/Core/Int256.lean`. Wrapping ≡ unbounded `Int` on the success side
is in `Verity/Proofs/Stdlib/Int256.lean` (mathlib): two's-complement
residues modulo `2^256` are unique in range, so `add`/`sub`/`mul`/`neg`
agree with `Int` exactly when the mathematical result is in range.
`divPanic`/`modPanic` success is `Int.tdiv`/`Int.tmod` (towards-zero,
sign-of-dividend remainder). No `sorry`, no new axioms.

**Alternative considered.** Putting the `Contract` wrappers in
`Verity/Core/Int256.lean` would import the `Contract` monad into the core
numeric module (circular with `Verity.Core`). Option-level `*Panic` lives
in `Int256.lean`; `Contract` wrappers live next to the unsigned ones in
`Verity.Stdlib.Math` and dispatch through small typeclasses so the source
spelling stays `addPanic`. Heavy wrapping proofs live under
`Verity.Proofs.Stdlib` rather than Core so the numeric module stays
mathlib-free.

## Feature 2: modeled-callee calls

**Syntax.** Keep the existing `interfaces` block. Add a binding:

```
linked_contracts strategy : IStrategy := IdleCreditVault
```

The name may also match an interface-typed storage field or parameter.
The callee contract must already be declared. Duplicate binding names fail
closed.

**Public getters (G23).** If the interface method names a public storage
field of the callee (a Solidity `public` state variable's auto-generated
getter), the bound call lowers to a view hop reading that field:
`getStorage` / `getStorageAddr` / `getMapping` / `getMappingUint` /
`getMapping2`. A `Bool` return decodes the 0/1 storage word as `word != 0`.
Fields declared in a parent (`Callee is Parent`) resolve through the child's
flattened storage. Packed/transient fields are rejected.

**Deferred bindings (G15).** For cyclic pairs (the callee is declared after
the caller) write

```
linked_contracts cdo : IIdleCDO := deferred
```

Typed calls on a deferred binding keep the ABI external call, answered by the
threaded `ExecutableCallContext` (the enclosing function takes the context).
Proofs choose the responder: `ExecutableCallContext.stub` reproduces the
fixed stub word; `ctx.withViewLinks links` answers static sites
`links "IFace.method" target = some body` by running `body` (e.g.
`viewLinkWord Callee.method`) in `Contract.hopCallView`, with
`Contracts.externalStaticCallContractWordsTo_withViewLinks` as the fidelity
lemma. `ctx.withLinks links` also answers **state-changing** sites: a linked
`.call` site runs `body` in `Contract.hopCall` at the call-site target (commit
on success with one journal entry for the site; a reverting body makes the
typed call revert, re-raising the linked body's payload bytes exactly
(`AdversaryModel.revertBytes`), with the caller state restored); static sites
behave as under `withViewLinks`. Adapters:
`linkUnit Callee.m` (no results), `linkWord`, `viewLinkWord`; for arguments
decode the calldata words, e.g.
`| [to, amt] => linkUnit (Token.mint (wordToAddress to) amt) []`. Fidelity
lemmas (namespace `Contracts`): `externalCallContractWordsTo_withLinks`,
`externalCallEffectWordsTo_withLinks` (requiring `s.codeSize target.toNat ≠ 0`),
`externalStaticCallContractWordsTo_withLinks`, each with a `_revert`
variant. A contract literally named `deferred` must be bound by a qualified
name.

**Runtime-target dispatch.** A bound typed call always runs the callee body
at the call's runtime target address (`Contract.hopCall target body` /
`hopCallView`), so storage is namespaced per target. Binding resolution:

1. a receiver named after a binding of the interface uses that binding;
2. otherwise, if the interface has one binding, or several bindings that all
   resolve to the same callee contract (e.g. `AATranche` and `BBTranche :
   IdleCDOTranche := IdleCDOTranche`), that callee's body runs at the
   runtime target, so `_tranche.mint _to _shares` on a parameter lowers to
   `Contract.hopCall _tranche (IdleCDOTranche.mint _to _shares)` and two
   tranches stay distinct tokens (previously: the fixed stub);
3. several bindings that are all `deferred`: the deferred lowering (answered
   per target by `withLinks` / `withViewLinks`);
4. bindings to different callees, or a mix of named and `deferred` bindings
   (G25): elaboration fails closed with an "ambiguous" error.

**One interface, several contracts (G25).** If one interface is called on
addresses holding different contracts, bind it as `deferred` and answer the
calls with `withLinks` (mutable and static) or `withViewLinks` (static
only), whose `links` function is keyed by target address. A single named
binding still runs its callee's body for every target of that interface.

**Context forwarding (G26).** A bound call into a callee function that takes
the call context (it reaches a `deferred` link or opens a reentrancy window)
makes the caller, and helper chains calling it, take the context too, so a
view wrapper such as `let (a, b) ← _s.preview x` forwards the context the
proof instantiates instead of the fixed stub.

**Mutable tuple calls (G14).** `let (a, b) ← s.prepare x` on a
state-changing interface method is supported: bound calls run
`Contract.hopCall target (Callee.prepare x)` (reverts bubble), unbound or
deferred calls use the mutable ABI external call with arity = number of
results, and the compilation model emits `Calls.withReturnsModule`.

**Model plane.** A bound call is a CALL-shaped hop in
`Verity.MultiContract.MultiWorld` (`Verity/Core/Model/ModeledCall.lean`):
install `sender := caller.thisAddress`, `thisAddress := callee`,
`msgValue := 0`, empty returndata; run the callee body against the callee
account; success commits callee storage and journals the caller; revert
restores the pre-call world and bubbles. `view` hops run the body and
discard callee writes.

The `Contract` monad still carries one `ContractState`. Cross-contract
hops are a MultiWorld state transformer (`hop` / `hopContract`) **and** an
executable combinator (`Contract.hopCall` / `Contract.hopCallView`) that
namespaces every word-valued storage channel per contract: scalar slots
through `StorageKey.contractSlot`, and address / transient / mapping keys
through `StorageKey.scoped` (G24). `storageArray` (dynamic arrays) is still
global across hops. Generated bound
calls run the callee body; they do not go through the adversary-oracle
stub. Unbound interfaces keep the stub; deferred bindings use the threaded
call context (`withLinks` / `withViewLinks` responders). Same-contract `this.f(...)` uses
`Contract.selfCall` (new frame, sender replaced) so try/catch can wrap it.
That is distinct from DELEGATECALL `selfDelegateEntry`.

**Compilation model.** Bound calls still lower to the existing interface
ABI/ECM shape (`oracleSummary` / `externalCallWithReturn` /
`externalCallWithReturns`). The binding is
a model-level assumption that the address holds the named contract; no
bytecode claim (see `TRUST_ASSUMPTIONS.md`).

**Alternative considered.** Putting `MultiWorld` inside `ContractState`
(world field) or namespacing peer storage onto `StorageKey.contractSlot`.
Rejected as more invasive than a hop combinator over the existing
multi-contract world.

## Feature 3: real try/catch

**Syntax.**

```
tryCall (selfCall failHop) then
  (do setStorage last 1)
catch
  (do setStorage last 2)
```

`catch err => (do ...)` binds the hop's revert payload; inside the body
`revert err` re-raises it unchanged (Solidity's `catch (bytes memory r)` then
`assembly { revert(add(r, 32), mload(r)) }`). `err` has no other use, and the
binder needs a `selfCall` attempt.

`selfCall f(a, b)` passes arguments to the hop (Solidity `this.f(a, b)`);
`selfCall f` is the zero-argument form. A hop may make external calls: the
executable plane threads the call context into it. Argument count and types
are checked against `f`'s declaration.

`tryCatch attempt handler` remains the word-level stub (`tryCatchWord`
branches on `attempt == 0`) so existing low-level `call(...)` tests keep
working. Prefer `try`/`selfCall` for modeled hops.

**Model plane.** `Contract.tryWith` runs the attempt with `Contract.run`
snapshot rollback. On revert the failure continuation starts at that
snapshot, with the payload's exact bytes in the returndata buffer
(`ContractState.withCaughtRevert`), so `revertReturndata` re-raises them. On success the success continuation runs from the hop's
post-state; a revert there is **not** caught. The failure continuation
receives the hop's `RevertPayload`; `revert err` is `Verity.revertWith err`.

**Compilation model.** `selfCall f` / `selfCall f(args)` ABI-encode `f`'s
selector and arguments at the free memory pointer, then lower to `Expr.call`
targeting `contractAddress` with all available gas (a `2^256 - 1` request,
capped by EIP-150). The target must be an external function whose parameters
are single-word static types; anything else is a compile-time error. The `try`
form is `let successBit := call(...); ite (successBit == 0) failure success`.
With `catch err =>`, the failure branch first copies the returndata to the free
memory pointer and advances it past the copy, and `revert err` lowers to
`Stmt.revertMemory` of that copy, so calls later in the catch body cannot change
what it re-raises.
The status-bearing CALL plus conditional matches `docs/REVERT_STATE_MODEL.md`
bubbling (failure does not revert the outer frame). Refinement of the CALL
against the EDSL hop (`Contract.selfCall`) remains a manual obligation.

**Alternative considered.** Replacing `tryCatch` in place would break
`LowLevelTryCatchSmoke`. Keeping the stub as an alias is simpler.

## Feature 4: multi-parent `is A, B, C`

**Syntax.** `verity_contract Child is A, B, C where`. Single-parent `is A`
is unchanged.

**Flatten.** Left-to-right: merge sibling parents with fail-closed
collisions, then reuse the existing single-parent flatten so the child can
`override` a virtual from any parent. No C3 linearization.

**Diamonds.** If the same ancestor is reached twice (`Child is Left, Right`
where both inherit `Base`), elaboration fails:
`diamond inheritance: ancestor 'Base' is reached twice (via 'Left' and 'Right')`.

**Collisions.** Duplicate storage slot numbers, function signatures,
modifiers, roles, errors, and events across sibling parents fail closed and
name both parents.

**Constructors.** The child names each parent that has a constructor, in
`is` order: `constructor (x) A() B(x) C() := do ...`.

**Alternative considered.** Solidity C3 MRO. Rejected: Pareto's chain is a
list of mixins plus a storage parent, not a diamond, and C3 would need a
new linearization proof story.

## Feature 5: executable hashed nested and struct mappings (G2, #2416)

**Problem.** `IdleCreditVault` keeps its receipts in
`mapping(address => mapping(uint256 => uint256))` and its APR-0 bucket in a
struct-valued mapping. The compilation model of those fields was right, but
the executable plane read `0` from every `getMappingN` and dropped every
`setMappingN`, so no executable-plane theorem about claims could be trusted.
A mixed key list (`[user, epoch]` with an `Address` and a `Uint256`) did not
even typecheck.

**Storage model.** `Contracts.getMappingN` / `setMappingN` /
`getMappingWord` / `setMappingWord` and the struct-mapping accessors read and
write a dedicated symbolic channel of `ContractState`,
`StorageKey.mapChain baseSlot keyWords wordOffset`
(`ContractState.readMapChain` / `writeMapChain`). Separation is constructor
injectivity: different keys, different struct members, different fields, and
a mapping entry vs a plain scalar slot never alias, with no keccak
assumption (G2 residual, follow-up to #2432). The Solidity slot below is the
*interpretation* of each entry, shared with the proof model's
`Compiler.Proofs.abstractMappingSlot` (`keccak256(key ‖ slot)`):

| Solidity | Symbolic entry | Solidity slot (interpretation) |
|----------|----------------|--------------------------------|
| `m[k]` at `p` | `mapChain p [k] 0` | `keccak256(k ‖ p)` (`mappingChainSlot p [k]`) |
| `m[k₁][k₂]` at `p` | `mapChain p [k₁, k₂] 0` | `keccak256(k₂ ‖ keccak256(k₁ ‖ p))` |
| `m[k].member` at `p`, word `w` | `mapChain p [k] w` | `(keccak256(k ‖ p) + w) mod 2²⁵⁶` (`structSlot p k w`) |
| `m[k₁][k₂].member` | `mapChain p [k₁, k₂] w` | `(keccak256(k₂ ‖ keccak256(k₁ ‖ p)) + w) mod 2²⁵⁶` (`structSlot2`) |

All rows are `Compiler.Proofs.mappingChainSlotLocation p keys w`
(`mappingChainSlot_eq_location`, `structSlot_eq_location`,
`structSlot2_eq_location`), and `mappingChainSlot_single` / `_pair`,
`structSlot_eq_mappingSlotLocation` and
`structSlot2_eq_nestedMappingSlotLocation` are `rfl` against the compiler's
`MappingSlot` definitions. `Compiler.Proofs.Storage.HashedMappingLayout`
relates the executable channel to the flat `.slot` channel the model plane
reads (`HashedCoherentOn`, preserved by aligned writes under a finite
`LayoutNonAlias` certificate), without `solidityMappingSlot_injective`.

**Keys.** `getMappingN` / `setMappingN` take a `List MappingKeyWord`;
`Address`, `Uint256`, `Bytes32` and `BytesN n` (`Bytes1`..`Bytes31`, left-aligned
like Solidity) coerce through `StorageKey.toWord`, so
`getMappingN withdrawsRequestsByEpoch [user, epoch]` typechecks.

**Transient chains.** A `transient` mapping chain routes to
`getTransientMappingN` / `setTransientMappingN`, which use
`StorageKey.transientMapChain baseSlot keyWords` (EIP-1153; cleared by the
import harness' `beginTransaction` like `.transient`); the macro inserts the
rewrite, matching `readFieldWord` in the model plane.

**`structMembers`.** `let (a, b) := structMembers f k [m₁, m₂]` and
`return structMembers f k [..]` lower to one generated `structMember` read
per member in the executable plane. The pure expression form elsewhere is
still the `default` stub.

**Channels.** The hashed channel is disjoint from the scalar `.slot`
channel and from the constructor-keyed `storageMap` / `storageMapUint` /
`storageMap2` channels behind `getMapping` / `getMappingUint` /
`getMapping2`. A field is accessed through exactly one family, chosen by its
declared storage type, so no contract observes two channels for one slot.
Both hashed keys are plain non-slot keys: distinct-address hops
(`enterHop` / `exitHop`, `hopCall`, `hopCallView`) park and load them per
contract via `StorageKey.scoped`, and revert rollback restores them.

**Proofs.** `Contracts/Smoke/HashedMappings.lean` proves, through the
generated functions and using only `propext` / `Classical.choice` /
`Quot.sound`, that a nested-mapping write is read back at the same keys,
that other keys are unchanged (key inequality), that nested-mapping writes
leave a plain scalar slot untouched and vice versa, that a struct receipt
destructures to the written words, that a transient lock is read back and
leaves persistent storage untouched, and that a callee's write in a hop does
not reach the caller's entries. Lens laws: `ContractState.readMapChain_writeMapChain(_same)`,
`readMapChain_writeMapChain_keys_ne` / `_offset_ne` / `_slot_ne`,
`readMapChain_writeSlot`, `storage_writeMapChain`,
`readMapChain_exitHop_enterHop_of_frame`.

**History.** #2432 first stored these words in the `.slot` channel at the
keccak slot. That made key-vs-key separation depend on
`solidityMappingSlot_injective` and mapping-vs-scalar separation unprovable;
the symbolic `mapChain` channel replaces it.

## How to translate an OpenZeppelin-style contract chain

1. Declare each parent as its own `verity_contract` (storage-only parents
   with explicit slots, `Pausable`-like parents with modifiers, `Ownable`-like
   parents with an owner slot).
2. Flatten with `is A, B, C` in Solidity declaration order. Give each parent
   disjoint slots; Verity rejects overlapping slot numbers instead of packing
   them.
3. Bind cross-contract interfaces with `linked_contracts`; keep unbound
   `interfaces` for ERC-20 tokens whose bodies are not modeled.
4. Replace Solidity `try this.f(...) catch` with
   `tryCall (selfCall f) then (do ...) catch (do ...)`.
5. Use `addPanic` / `subPanic` / `Int256` storage for signed price math.

See `Contracts/Smoke/Int256CheckedSmoke.lean` for Feature 1,
`Contracts/Smoke/ModeledCall.lean` and `Contracts/Smoke/LinkedRuntimeTarget.lean`
(runtime-target dispatch, mutable deferred links) for Feature 2,
`Contracts/Smoke/TryCatch.lean` for Feature 3, and
`Contracts/Smoke/MultiParent.lean` (`ParetoChild`) for Feature 4.
