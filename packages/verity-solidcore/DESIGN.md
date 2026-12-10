# SolAST → SolidCore proof bridge: design

This package proves that Verity's proof-friendly Solidity semantics (**SolAST**,
`Compiler/Proofs/SolidityImport/SolAST/`) agrees with **SolidCore**, the
independent executable Solidity 0.8.35 semantics of `solidity-lean` (used here
through its Lean 4.31 port), and composes the result with Verity's certificate
soundness so that the statement reads "the Verity compilation model agrees with
SolidCore on the contract SolidCore's own front end produces".

Status at a glance:

| Piece | State |
|---|---|
| Value / state / result relations (`Relations.lean`) | defined; word types (`uintN`, `address`, `bool`) with range facts |
| Correspondence relations + τ (`Translation.lean`) | defined |
| Expression simulation `expr_sim` / `atom_sim` | **proved**: core fragment + typed locals, narrow cleanups, reads through ERC-7201 storage pointers |
| Storage-pointer paths `slot_sim`, `leafRead_sim`, `pathRead_sim` (`PathSim.lean`) | **proved** (struct members, mappings keyed by word types, packed lanes) |
| Statement simulation `stmt_sim` / `stmtList_sim` / `branch_sim` | **proved**; `return` of typed value lists |
| ERC-7201 getter prelude (`Prelude.lean`, `Core/StorageSteps.lean`) | **proved** (SolidCore's internal getter call vs SolAST's inlined root) |
| Entry simulation `entry_sim` (`evalEntry` vs `FunctionDef.call?`) | **proved** for `uint256`/`address` parameters, word-typed return lists, getter preludes |
| Composition with `verifySolAstCert_sound` (`Compose.lean`) | **proved**, typed ABI encoding of the returned values |
| Bool checker `fnCorr?` + `fnCorr?_sound` (`Checker.lean`) | **proved**; per-function `FnCorr` by `decide` |
| Walking skeleton: counter, three behaviours (`Examples/CounterBridge.lean`) | **proved**, `FnCorr` by the checker |
| ERC-7201 vault, composed across links C and B (`Examples/VaultBridge.lean`) | **proved**: `vault_total_agrees`, `vault_amountOf_agrees` |
| Keccak hypotheses jointly satisfiable (`Examples/KeccakOracle.lean`) | **proved** (`KeccakLocal`, `MappingSlotConsistent`, `MappingSlotAgrees`); selectors by evaluation |
| Extension families (`Stubs.lean`) | stated, `sorry` (`-- STUB(<family>)`) |
| Direct route, no SolAST (`Direct/`, `Direct/DIRECT_DESIGN.md`) | **proved**: direct statement `DirectAgrees`, derivation from the two links (`direct_of_twoLink`), direct certificate checker `chkFn` + `directCert_sound`, kernel-run generator `genFn`; vault and imported counter |

All proved theorems depend only on `propext`, `Classical.choice`, `Quot.sound`
(`Examples/CounterAxioms.lean`, `Examples/VaultAxioms.lean` print them). There is no
`axiom` and no `native_decide` in the package. `sorry` appears only in `Stubs.lean`.

The fragment: unsigned words (`uintN`, `address`, `bool`); literals; typed locals;
top-level unpacked `uint256` state variables (read and write); state reached through a
storage pointer bound to a constant slot by an ERC-7201 getter (struct members, mappings
with word-typed keys, packed and whole-word members; reads); checked/unchecked `+`; `>`;
`uintCleanup N` of in-range values; `if`/`else`; custom-error `revert`, `require`,
`assert`; `return` of word-typed values; external functions with `uint256`/`address`
parameters and unnamed word-typed returns, without modifiers.

---

## 1. Architecture of the argument

For a contract source `src`:

```
src ──solc──► standard JSON ──ReifyJson──► S : SolContract           (Verity)
src ──solc AST──► importer ──► SourceUnit ──typecheck──► lower ──► P (SolidCore core)
```

The bridge is a **forward simulation** from SolAST to SolidCore, proved once per
construct over a correspondence relation, plus a **per-contract obligation**
that `S` and `P` are related:

* `ExprCorr L Γ e ce ty`, `StmtCorr L Γ errs rets s cs`, `FnCorr L table m errs fn cfn`
  relate SolAST terms to SolidCore core terms. `L` is SolidCore's storage layout
  (`P.storageFields`), `Γ` the typed locals and storage pointers in scope, `errs` the
  SolAST error declarations the body may raise, `rets` the function's return types,
  `table` SolidCore's function table (for getter lookups), `m` whether mapping reads occur.
* `expr_sim`, `stmt_sim`, `entry_sim`: whenever SolAST evaluates (to anything but
  `outOfFuel`), SolidCore evaluates the related term to the related result.
* Per contract: `FnCorr L table m errs fnS fnP` for each external function, proved in
  the kernel on the two literals by the checker `fnCorr?` (§6).

### Why a relation and not `τ(S) = P`

Syntactic equality is unrealistic. The counter's lowered `add` (see
`Examples/CounterCore.lean`, produced by SolidCore's own front end) contains, with
no SolAST counterpart:

* a parameter re-cleanup prologue `v := uintCleanup 256 v` followed by `skip`;
* two nested scope `block`s around the body;
* `uintCleanup 256` wrappers on every read and a *double* one on the stored sum
  (`uintCleanup 256 (uintCleanup 256 (a + b))`);
* `StorageReadMode.ref` reads in `add` but `StorageReadMode.header` in the getter;
* a synthesised getter `total()` (SolAST models user functions only) and an
  `__internal_add(uint256)#[…]` duplicate for internal dispatch;
* two error declarations, `TooLarge` and the qualified alias `Counter.TooLarge`.

A τ that reproduced these would be a re-implementation of SolidCore's lowering
(and would break on every lowering change). Instead τ (`tauAtom`, `tauExpr`)
produces the *canonical* core term, and the relations accept τ's output and every
lowering variant that differs from it only administratively (`AtomCorr.cleanup`,
`StmtListCorr.skipC`, `BranchCorr.{empty,single,block}`, `ParamPrologue`). The
per-contract check is then "`S` and `P` are related", which is still a purely
syntactic, kernel-checkable obligation on two literals.

---

## 2. Relations (`Relations.lean`)

### 2.1 Values: `ValRel ty w v`

| SolAST type (`ty.base`) | SolAST word `w` | SolidCore value `v` |
|---|---|---|
| `uintN`, `address`, `bool`, `enumTy` | canonical (in range) | `Value.word w.val` |
| `intN` | two's complement, sign-extended | `Value.int w.val` |
| `bytesN n` | **left**-aligned | `Value.fixedBytes n (w.val >>> 8(32-n))` or untagged `Value.word` of the same payload (SolidCore keeps bytesN **right**-aligned internally and re-aligns only at the ABI boundary) |
| `storagePtr`, `opaqueDynamic` | slot word / opaque | none (see §3, §5) |

`ArgRel` extends this to ABI-decoded arguments wrapped in `Value.abiLazy c v`
(deferred validation): related once `forceAbiLazy` succeeds. Storage-loaded
out-of-range enums arrive as `Value.abiLazy (AbiCleanup.enumStorage m) …` and
are handled the same way (forcing yields `Panic(0x21)` exactly where SolAST's
cast does).

### 2.2 State: `StateRel Γ st ctx rt`

* **Storage** `StorageRel`: `∀ slot, rt.state.loadSlot slot.val = (st.exec.sload slot).val`.
  SolAST storage is a slot-keyed account in a `WorldState`; SolidCore's is a
  `Std.HashMap` keyed by normalised words. Both are slot-level, so the relation
  is pointwise on slots and independent of the name-based access paths (§3.2).
* **Transient storage** `TransientRel`: same, on `tload` / `loadTransientSlot`.
* **Locals** `LocalsRel Γ`: every `(x, ty) ∈ Γ.vars` has a SolidCore binding related by
  `ValRel ty`, and its SolAST word is in range of `ty` (`SolType.inRange`; parameters are
  cleaned on entry, so `ty.clean` is the identity on them — `clean_of_inRange`). SolAST locals are a flat map; SolidCore's are a scope stack
  (`pushScope`/`popScope`). Only names in `Γ` are constrained, so SolidCore's
  scoping and SolAST's leftover bindings after a block are both harmless. The
  fragment's statements do not write locals; the `ContOut` record of
  `stmt_sim` carries `rt'.locals = rt.locals` and `st'.exec.locals = st.exec.locals`,
  which is what makes `block` (scope pop) compositional. Declarations need an
  output environment (stub `declLocal_sim`).
* **Environment** `EnvRel`: `ctx.checked = !st.inUnchecked` (SolAST's lexical
  `unchecked` flag is SolidCore's `Context.checked`), `ctx.sender/value/self` =
  `msgSender/msgValue/thisAddress`. The other `SolTxEnv` fields map to
  `ctx.txEnv` / `ctx.blockEnv` (`origin`, `timestamp`, `number`, `chainid`,
  `basefee`, `gasprice`); `selfBalance` is the exception (risk R8).
* **Storage references** `PtrRel Γ` (proved family): `Γ.ptrs` lists the pointers bound by
  ERC-7201 getters at function entry. Each `PtrBinding` names the SolidCore local holding
  `Value.storageSlotRef slot layout` (`cname`) and, when SolAST kept a `storagePtr` local
  for it, that local (`sname`, holding the slot word). When SolAST inlined the getter into
  a path there is no SolAST local: the path starts with the constant `erc7201Root slot`.
* **Events**: not related yet. SolAST's `emitEvent` records
  `emitLog argWords (hash eventName)`, i.e. the arguments as *topics* and the
  hash of the bare event *name* as the payload; that is not the EVM log
  (topic₀ = keccak(signature), indexed arguments as further topics, ABI-encoded
  non-indexed data) and not SolidCore's `Event`/`Log.Entry`. Relating them needs
  a SolAST change (§9); until then events are blocked.
* **Rollback**: a SolAST revert carries the frame checkpoint
  `st.exec.checkpoint`, which the fragment never changes (`ContOut.checkpoint`);
  `FunctionDef.callBodyResult` reverts to the *entry* `State`. `EntryResultRel`
  therefore states `cs = cs₀` for SolidCore and the SolAST side keeps the
  checkpoint, which the Verity side (`SolOutcomeRefinesFrameResult`) relates to
  its own rolled-back world.

### 2.3 Results

* Statement level `StmtOut`: `cont` ↔ `Result.normal` (with `ContOut`);
  `ret vals` ↔ `Result.returned rt' vs` with `TypedVals rets vals vs` (pointwise `ValRel`
  and in range of the function's return types `rets`); `rev bytes cp` ↔ `Result.reverted rt' rd` with
  `RevertRel P bytes rd` and `cp = checkpoint`; `outOfFuel` ↔ nothing claimed.
* `RevertRel P bytes rd := ABI.Contract.encodeRevertData? P rd.untagFixedBytes = some (bytes.map toNat)`:
  * `Panic(code)`: `RevertData.panic code`; agreement for every `code < 2^256` is
    `encodeRevertData_panic` (SolidCore's ABI word encoder is `Denote.wordBytes`,
    `encodeWord_eq_wordBytes`).
  * `Error(string)`: `RevertData.error msg` vs `Denote.errorStringBytes msg`
    (stub `reqString_sim`).
  * Custom errors: `RevertData.custom name vs`, encoded with the selector that
    SolidCore's front end stored in `ErrorDecl.selector`; SolAST computes the
    selector with its Keccak oracle. `CustomErrorsAgree` packages the per-error
    agreement *for the errors the correspondence lets the body raise* (`FnCorr`'s `errs`,
    a sublist of the contract's declarations: a function that raises none needs no
    selector fact); `ErrorSelectorAgrees oracle sig sel` is the only Keccak fact it
    needs (§2.5).
  * Empty revert: `RevertData.empty` ↔ `[]`.
* Entry level `EntryResultRel P retTys cs₀`: `.ret vals st` ↔ `some (returned cs vs)`
  with `StorageRel st.exec cs` and `TypedVals retTys vals vs` (the range facts make the
  ABI encoding of `address`/`bool` values succeed in the composition); `.rev bytes _` ↔
  `some (reverted cs₀ rd)` with `encodeRevertData? P rd = some bytes`.

### 2.4 Bytes and words

SolAST/Verity produce `List UInt8`; SolidCore `List Nat`. All byte relations go
through `map UInt8.toNat`. `Core/AbiSteps.lean` proves the encodings agree on the
static word fragment (`wordToBytesBE_eq`, `encodeWord_eq_wordBytes`,
`encodeValues_uint256`, `encodeRevertData_panic`, `encodeRevertData_custom_uint256`).

### 2.5 Keccak

SolAST never computes Keccak: `DenoteOracle` (`mappingSlot`, `keccakMemorySlice`)
is a parameter, constrained by Verity's `KeccakLocal`/`MappingSlotConsistent`.
SolidCore has a pure Keccak (`SolidCore/Solidity/Keccak.lean`, byte-parity-checked
against the FFI hash) and its front end bakes selectors into the lowered program.
The bridge needs exactly two Keccak facts, stated as named predicates on the
oracle:

* `ErrorSelectorAgrees oracle signature selector` (custom errors the body raises);
* `MappingSlotAgrees oracle := ∀ base key : Word, oracle.mappingSlot base key % 2^256 =
  SolidCore.mappingStorageSlot base key` — SolidCore's slot is its pure Keccak of
  `key ‖ base` (`keccakWord (storageWordBytes key ++ storageWordBytes base)`), so this
  relates SolAST's oracle to SolidCore's Keccak explicitly. Required only when the
  correspondence reads through a mapping (`TyEnv.mappings`, the `m` of `FnCorr`).

Both hold for the oracle that *is* SolidCore's Keccak; they are hypotheses only
because neither Keccak reduces in the kernel (R4). `Examples/KeccakOracle.lean` defines
that oracle (`keccakOracle`: every memory-slice query is SolidCore's Keccak-256 of the
slice's bytes) and proves it satisfies `KeccakLocal`, `MappingSlotConsistent` (Verity's
link-C hypotheses) and `MappingSlotAgrees`; `ErrorSelectorAgrees keccakOracle` is checked
by evaluation (`#guard`) for the examples' error signatures against the selectors in the
lowered contracts. So no Keccak hypothesis is vacuous, and what remains assumed is exactly
"the oracle is Keccak-256".

---

## 3. The translation τ, construct by construct

Legend: **D** direct (one rule, no new idea), **DD** needs a design decision
(stated), **B** blocked (reason). "Done" = rule present and simulation proved.

### 3.1 `SolExpr`

| Constructor | SolidCore core target | Status |
|---|---|---|
| `lit w ty` | `Expr.word` (unsigned/address/bool/enum), `Expr.intWord` (signed), `Expr.word` of the right-aligned payload (bytesN) | **D**; done for `uint256` (`AtomCorr.lit`) |
| `var x ty` | `Expr.var x`, usually under `castOp uintCleanup/intCleanup` | done for word types (`AtomCorr.var`, `.cleanup`, `.cleanupN`); an atom of `uintN` is also one of `uintM`, `N ≤ M` (`AtomCorr.widen`: solc's implicit widening, e.g. a `uint128` member returned as `uint256`) |
| `immutable x ty` | `Expr.immutable x` | **D** given `StateRel` for immutables (`txEnv.immutables x` ↔ `state.immutables`/`immutableFields`) |
| `env v` | `caller`, `callValue`, `self`, `env EnvWord.*`; `selfBalance` ↔ `envLookup balance self` | **D** except `selfBalance` (**DD**, R8) |
| `erc7201Root c name` | `var h` where `h` holds `storageSlotRef c layout`, bound by the getter call (§3.2.1) | done (`SlotCorr.root`) |
| `topSlot c ty` | resolved through a named field `f ∈ L` with `f.slot = c` | **DD** (§3.2); done for unpacked `uint256` |
| `mapIndex base key kty vty` | through a pointer: `index cp key` (`SlotCorr.map`); top-level: `storageRead .element name [key]` | done through a pointer; top-level stub `read_mapping_sim` |
| `structFieldSlot base off ty` | through a pointer: `index cp (word ordinal)` (`SlotCorr.field`) | done through a pointer |
| `storageRead slot packed ty` | through a pointer: the `index` chain itself, read at the end of the layout walk (`LeafRead`); top-level: `storageRead mode name path` | done through a pointer (packed lanes at `uintN`/`address`/`bool`, whole `uint256` words) and for top-level unpacked `uint256`; top-level packed stub `read_packed_sim` |
| `unOp op ty chk e` | `Expr.unary` + width cleanup | **D** |
| `binOp op ty chk a b` | `Expr.binary op` + width cleanup (narrow types: 256-bit op then checked `uintCleanup N`) | **D** for pure operands; done for `+`, `>` on `uint256`; **DD** when an operand can revert or has effects (evaluation order, R1) |
| `binOp logAnd/logOr` | `binary boolAnd/boolOr` (short-circuit on both sides) | **D** |
| `cast from to e` | `castOp uintCast/intCast/fixedBytes`, `enumFromUInt` | **D** (alignment shift for bytesN↔uint) |
| `cond c t f` | `Expr.ternary` | **D** |
| `internalCall f args tys` | hoisted by SolidCore's lowering to `Stmt.internalCall`/`captureReturn` before the using statement (ANF) | ERC-7201 getters: done (SolAST inlines them, §3.2.1); general calls: **DD**, stub `internalCall_stmt_sim` |
| `assumedExpr tag args tys` | per category (§5) | **DD**/**B** |

### 3.2 Storage: slot arithmetic vs named paths (central decision)

SolAST addresses storage by **slot arithmetic**: `topSlot c`, `mapIndex`
(`oracle.mappingSlot base key`), `structFieldSlot base off` (`base + off`),
`erc7201Root c`, and packed `(offset, width)` bit lanes. SolidCore addresses it by
**state-variable name + index path**, resolved through the layout
(`Context.storageFields`: `slot`, `layout?`, `packedOffset`, `packedBytes`,
`transient`) by `State.resolveStoragePathSlot` / `mappingStorageSlotForKey` /
`StorageLayoutCursor`.

Decision: **τ targets SolidCore's named paths, using the layout carried by the
SolidCore contract; the correspondence is semantic per access.** Concretely:

1. The relations are parameterised by `L = P.storageFields`. A top-level access
   `topSlot c` with packing `pb` is related to the field `f` that SolidCore will
   resolve for `f.name` (`FieldFor L f.name f`, a first-match `find?`, which is
   exactly `Context.storageField?`) and that realises the slot: `ScalarU256At f c`
   (unpacked) or `PackedScalarAt f c pb` (offset/width in bytes ↔ bits).
2. For paths, the rule carries the key/ordinal expressions and requires, as a
   *semantic* lemma (proved once per layout constructor), that SolidCore's path
   resolution computes the slot SolAST's arithmetic computes. For mappings this
   reduces to `MappingSlotAgrees oracle` (Keccak of key ‖ slot); for structs to
   a lemma about `StorageLayoutCursor` member offsets vs SolAST's
   `SolStructLayout.wordOffset` (both are solc's layout algorithm, so this is a
   layout-algorithm agreement theorem, checked per struct by `decide` on the two
   layout literals).
3. The *state* relation stays slot-level (`StorageRel`), so writes through
   different paths that alias the same slot are handled for free.

Rejected alternative: making the relation purely semantic ("SolAST's slot
expression and SolidCore's path denote the same slot in every state") with no
syntactic link. It would move the per-contract check from a kernel `decide` on
two literals to a proof per access, and lose the guarantee that the contract
literally uses the layout solc reports.

### 3.2.1 Storage pointers bound by an ERC-7201 getter (proved)

The pattern of namespaced storage (OpenZeppelin 5.x): `function _s() private pure returns
(S storage $) { assembly { $.slot := C } }`, used as `_s().a[k].f` or
`S storage $ = _s(); … $.f`. The two semantics treat it differently:

* **SolAST** (`ReifyJson`) inlines the getter: the root is the constant `erc7201Root C`,
  either directly inside the path or as the initialiser of a `storagePtr` local; struct
  members are word offsets (`structFieldSlot p off`, slot `p + off`), packed members carry
  `(offset, width)` in bits, mapping slots come from the oracle (`mapIndex`).
* **SolidCore** keeps the getter as an internal function whose body is the assembly idiom
  `storageAliasAssignSlot "$" C layout` (`docs/assembly-idioms.md` of `solidity-lean`), and
  at each use site emits `storageAlias R U; captureReturn [R] (internalCall [R] G []);
  storageAliasFrom H R`, after which `H` holds `Value.storageSlotRef C layout`. Reads are
  `Expr.index` chains on `var H` with struct-member **ordinals** (`word k`) and key
  expressions; `Expr.evalFuel` resolves the chain to `storageSlotPath C layout idxs`,
  walks `State.resolveStoragePathSlot` (member offsets by the layout cursor, mapping slot
  `keccak256(key ‖ slot)`), and loads the member's byte lane.

Relations: `PreludeCorr` matches each getter call to SolAST's inlining (`inlined`: nothing;
`declared`: the `storagePtr` declaration) and records a `PtrBinding`; `SlotCorr Γ p cp b lay`
relates a SolAST slot expression to an index chain rooted at `b.cname`, with the layout walk
ending at `lay`; the struct step requires `fieldOffsetAndLayout? ord 0 ls = some (off, lay)`
— the layout cursor's slot offset for ordinal `ord` *is* SolAST's word offset `off` (a side
condition on the two literals, decided by the checker); `LeafRead lay pb ty` relates the
member's layout to SolAST's packing and type (byte lanes `packedScalar offB wB` ↔ bits
`(8 offB, 8 wB)`).

Proofs: `slot_sim` (SolAST's slot = SolidCore's walk; struct step `structFieldStorageSlot?`,
mapping step `MappingSlotAgrees` + `mappingStorageSlotForKey` on word keys); `leafRead_sim`
(`(raw >> 8 offB) & (2^{8 wB} - 1)` then the type's cleanup = `wordBitRange` then
`storageValueFromWord?`, for `uintN` (`N = 8 wB`), `address` (`wB = 20`), `bool` (`wB = 1`,
both canonicalise to 0/1), and whole words); `exprEvals_ptrPathRead` (SolidCore's `index`
arm on a storage-ref-rooted base); `stmtListEvals_getterPrelude` (the three statements and
the framed internal call, evaluated once and for all). Writes through pointers are not
related yet (§9).

### 3.3 `SolStmt`

| Constructor | SolidCore core target | Status |
|---|---|---|
| `skip` | `skip` | **D**, done |
| `block ss` | `block css` (fresh scope) | **D**, done |
| `uncheckedBlock ss` | `unchecked (block css)` | **D** (`EnvRel.checked`) |
| `declLocal x ty init` | `varDecl ty x init` | **D**; needs output environments (stub `declLocal_sim`) |
| `assignLocal x ty e` | `assign (LValue.var x) e'` | **D** (`stmtEvals_assign` + `write_local_word` exist; `stmtEvals_selfCleanup` is the prologue instance) |
| `assignTuple names e` | `assignTuple` / `captureReturn` targets | **D** once internal calls are related |
| `storageWrite slot packed ty e` | `assign (LValue.storage name / storageIndex / index …) e'` | **DD** as §3.2; done for unpacked `uint256` when the right-hand side is a cast (SolidCore's plain write path). A bare storage read on the right selects SolidCore's deep-copy path (`storeStorageFieldWithDeepClear`), a separate lemma |
| `ifStmt c t e` | `ifElse c' t' e'` with branch shapes `skip` / single statement / `block` | **D**, done |
| `reqString c msg` | `requireStmt c' (some msg)` | **D**; stub `reqString_sim` (needs the `Error(string)` ABI-encoding lemma) |
| `reqError c name args` | `requireCustom c' name args'` | **D**, done (`StmtCorr.requireCustom`): both sides evaluate `c`, then the arguments, then test (solc's order, measured; R1). Arguments are `ExprListCorr` lists and may revert (checked `add`) |
| `revertError name args` | `revert name args'` | **D**, done for word arguments |
| `assertStmt c` | `assertStmt c'` (`Panic(0x01)`) | **D**, done (`StmtCorr.assertStmt`) |
| `emitEvent name args` | `emitEvent name args'` | **B**: SolAST's event encoding (§2.2) |
| `exprStmt e` | `exprStmt e'`, or the hoisted `internalCall` | **D** / **DD** with internal calls |
| `returnStmts vals` | `returnValues vals'` | done for word-typed value lists (`TAtomListCorr` at the function's return types) |
| `placeholder` | SolidCore inlines modifiers in the lowered body | **DD**: `FnCorr` relates SolAST's `prepareModifiedBody` result to the inlined body |
| `assumedStmt tag args outs` | per category (§5) | **DD**/**B** |

### 3.4 Functions and contracts

`FnCorr L table m errs fn cfn` (implemented): payability; parameters `uint256`/`address`
(SolidCore `Ty.uint256`/`Ty.address`; prologue `v := uintCleanup 256 v` resp. `skip`);
unnamed word-typed returns whose SolidCore declaration types are `cTyD` of them (narrow
`uintN` returns are `Ty.uint256`, cleaned by the body), fresh and distinct binding names;
the body shape `block (ParamPrologue params ++ [skip, block (cprel ++ cbody)])` with a
`PreludeCorr table` prelude `cprel` (getter lookups in `table`), SolAST body
`sdecls ++ sbody`, fresh prelude names, and `StmtListCorr … sbody cbody` in the scope
`⟨params, ptrs, m⟩`. `errs` are the error declarations the body may raise. Because `table`
is read only for the getters, `FnCorr.mono_table` moves a correspondence to any table with
the same getter entries. Contract level (to do): every SolAST function has a SolidCore function
with the same selector and `FnCorr`; SolidCore-only functions (getters,
`__internal_*`, `__receive`/`__fallback`) are unconstrained except that external
dispatch must not reach them for SolAST selectors (`findFunctionBySelector?`).

---

## 4. Fuel

* **SolAST** `evalEntry fuel`: fuel decreases only at internal calls and modifier
  placeholders; on the fragment the result is fuel-independent. The simulation
  claims nothing when SolAST returns `outOfFuel`.
* **SolidCore**: expression evaluation is fuel-closed (structural fuel
  `Expr.orderFuel e + 1`; exhaustion is `Panic(0)`, never `outOfFuel`); the
  statement group (`Stmt.eval`, loops) is the only fuel-indexed part.
* Bridge predicates:
  * `ExprEvals ctx rt e v rt'` — `∀ f > orderFuel e, evalFuel f … = pure (v, rt')`.
    Composite rules descend with `f - 1`, which still exceeds each operand's need.
  * `StmtEvals table ctx rt s r` — `∃ n, Stmt.eval n … = pure r`.
    `StmtEvals.mono` lifts it to every `m ≥ n` with SolidCore's own
    `Stmt.eval_fuel_mono` (`FuelMonotonicity.lean`): a `pure` leaf has no
    reachable `outOfFuel`, so `SolI.NoFuelStop` holds trivially. This is the
    only use of `FuelMonotonicity`, and it is what makes sequencing
    compositional (each half at its own fuel, combined at the max).
  * Entry: `∃ n, ∀ m ≥ n, … FunctionDef.call? m …` (`call?_of_bodyEvals`).
* Internal calls (stub): SolidCore spends one statement fuel per call frame plus
  the callee's nesting depth; the induction is on SolAST's call fuel with
  SolidCore's fuel existential, as `internalCall_stmt_sim`'s hypothesis shows.
* Loops: SolidCore's loop fuel is the same statement fuel; a terminating SolAST
  loop semantics (if added) maps to an `∃ n` as above.

---

## 5. Assumed leaves (`AssumedTag`)

SolAST evaluates assumed leaves with an `AssumedSemantics` oracle; the Verity side
constrains it by `AssumedOracleConsistent`. SolidCore executes all
categories itself (external calls as interaction-tree requests).

* **External calls** (`externalCall`). SolidCore's `SolI` tree emits
  `Query.external world request` and continues with the answer; `SolI.runWith
  responder` folds it. Plan: state the simulation for **every responder** `R`,
  with SolAST's oracle *instantiated from `R`* (`assumedOf R`: decode `R`'s
  answer to return words and the post-state via `adoptWorld`). Then the
  SolAST↔SolidCore step is a theorem (no hypothesis), and the remaining
  assumption is Verity's `AssumedOracleConsistent (assumedOf R) …`, i.e. that the
  environment behaves like the Verity model's `ByteCallEnvironment` — the same
  trust boundary Verity already has. Stronger form (tree level): a `ForwardRel`-
  style relation on interaction trees, so the theorem quantifies over all
  answers at once (`Interaction.AllDone`). What stays a named hypothesis: the
  environment model on the Verity side.
* **Loops** (`loop`). SolidCore runs `whileLoop`/`forLoop`/`doWhile` with fuel.
  To become a theorem SolAST needs a loop semantics (Verity has
  `LoopSimulation`); with it, the per-iteration simulation is `stmt_sim` plus an
  induction on iterations and fuel monotonicity. Until then: named hypothesis
  "the oracle's loop result is SolidCore's loop result".
* **Dynamic ABI** (`dynamicAbi`: bytes, strings, dynamic arrays). SolidCore has
  `Value.bytes`/`dynamicArray`/`memoryRef`; SolAST is word-only and opaque here.
  Blocked by SolAST's value model; named hypothesis per tag until SolAST gains
  byte-valued expressions.
* **Unresolved internal calls** (`unresolvedInternalCall`). Calls through an
  internal function-type value (and the value itself), and library/free
  functions with modifiers. Internal library and free functions are otherwise
  reified as SolAST functions and called with `SolExpr.internalCall`, so they
  fall under the `internal-call` family rather than under an assumed leaf; a
  public/external library function is a `DELEGATECALL` and stays `externalCall`.
* **Inline assembly** (`inlineAssembly`). SolidCore's importer rejects
  `InlineAssembly`; the parallel task adds named assembly-idiom intrinsics to
  SolidCore. Each idiom becomes a SolidCore construct with a given meaning and a
  `StmtCorr`/`ExprCorr` rule keyed on `tag.id`. Where SolAST already has a
  semantics for the idiom (e.g. `erc7201Root` for `$.slot := CONST`) the rule's
  lemma is a theorem; otherwise the named hypothesis is "the oracle's meaning for
  this tag is the intrinsic's meaning" (`IdiomOracleAgrees tag intrinsic`).

---

## 6. Theorem statements

Main theorem (`EntrySim.lean`):

```lean
theorem entry_sim {P : SolidCore.Solidity.Source.Contract} {L : Layout} {table : FunctionTable}
    {m : Bool} {c : SolContract} {errs : List ErrorDef} {fn : SolFunction} {cfn : FunctionDef}
    {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics} {ctx : Context}
    {st : SolState} {cs : State} {argWords : List SWord}
    (hFn : FnCorr L table m errs fn cfn) (hL : ctx.storageFields = L)
    (hCE : CustomErrorsAgree oracle c errs ctx P) (hMap : m = true → MappingSlotAgrees oracle)
    (hChecked : ctx.checked = true)
    (hSender : ctx.sender = st.txEnv.msgSender.val) (hValue : ctx.value = st.txEnv.msgValue.val)
    (hSelf : ctx.self = st.txEnv.thisAddress.val)
    (hSto : StorageRel st.exec cs) (hTr : TransientRel st.exec cs)
    (hRange : paramsInRange fn.params argWords = true)
    (hNF : evalEntry fuel c oracle assumed fn argWords st ≠ .outOfFuel) :
    ∃ n, ∀ k, n ≤ k → EntryResultRel P (fn.returns.map (·.ty)) cs
      (evalEntry fuel c oracle assumed fn argWords st)
      (cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val)))
```

`hRange` is the ABI-decoding validity of the argument words (an `address` argument below
`2^160`); link C assumes the same predicate.

Composition (`Compose.lean`): the hypotheses of `verifySolAstCert_sound` plus those of
`entry_sim` give

```lean
∃ frameRes, executeBody oracle (Denote.effectiveFields model) world bindings
    fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
  ∃ n, ∀ k, n ≤ k → FrameAgreesWithCall P (cfn.returns.map (·.ty)) frameRes
    (cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val)))
```

(`verity_model_agrees_with_solidcore`), where `FrameAgreesWithCall` says: same
success flag, and SolidCore's ABI encoding of its returned values at its declared return
types (`encodeValues_words`) / of its revert datum is the Verity frame's byte string.
Storage agreement is available through `StorageRel` (SolidCore ↔ SolAST) and
`WorldMatchesSolExec`/`SnapshotMatchesWorld` (SolAST ↔ Verity). The invariant form
(proposed, follows by the same composition): a `StorageOnlyInvariant` proved on the Verity
model with `denote_invariant_lifts_to_solAST` holds of SolidCore's final storage, because
`StorageRel` transports slot-level predicates.

Per-contract obligation: for each external function,
`FnCorr P.storageFields S.errors fnS fnP` and `CustomErrorsAgree oracle S ctx P`
(from one `ErrorSelectorAgrees` per error). Discharge:

1. `S` is a literal checked against `ReifyJson` on the embedded solc JSON by
   `#guard`; `P` is a literal checked against SolidCore's front end by `#guard`
   (`Examples/CounterSol.lean`, `Examples/CounterCore.lean`). The front end does
   not reduce in the kernel (well-founded recursion, `String.splitOn`), so this
   link is checked by *evaluation*: it is the one trusted step between the front
   end and the theorems and does not enter any theorem's axioms.
2. `FnCorr` is proved in the kernel on the literals by the Bool checker:
   `fnCorr?_sound (by decide)` (`Checker.lean`). The checker recurses structurally on the
   SolidCore statement (so the kernel reduces it), computes the layout a path ends at from
   the binding and the layout literal, parses the getter prelude off the SolidCore body
   (`parsePrelude?`, explicit fuel), and compares only types with lawful equality
   (`String`, `Nat`, `Fin`, `decide` on `SolType`); SolidCore's `Ty`/`StorageLayout`/`Expr`/
   `Stmt` are only pattern-matched. SolidCore's layout cursor (`StorageLayout.cursorStep`) is
   defined by well-founded recursion and does not reduce under `decide`, so the checker walks
   struct members with its own structural cursor for flat members (`flatStep`,
   `memberSlot?`), proved equal to SolidCore's (`memberSlot?_sound`); a nested struct or
   fixed array *before* the accessed member is not yet handled by the checker. Checks run with
   `decide +kernel`; the counter's takes about 0.1 s, each vault function's under 1 s.
3. Selector hypotheses: see R4.

ERC-7201 vault (`Examples/VaultBridge.lean`): the public imported example of link C
(`Contracts/SolidityImportSmoke/SolAstCert/Vault.sol`, solc 0.8.35 on both links). For
`total()` and `amountOf(address)`: `FnCorr` by the checker, `CustomErrorsAgree` over the
empty error list, and `vault_total_agrees` / `vault_amountOf_agrees` = the composition
instantiated, with the certificate `vault_cert_valid` and `assumedOracleConsistent_of_body_empty`.

Walking skeleton (`Examples/CounterBridge.lean`): `counter_add_success`,
`counter_add_tooLarge`, `counter_add_overflow`. Each is `counter_entry_sim`
(= `entry_sim` with `counter_fnCorr` and `counter_errorsAgree`) applied to a SolAST
outcome computed with SolAST's own step lemmas; the SolidCore result is derived,
never executed symbolically. The only ad hoc parts are the SolAST-side
computations (`addSol_body_*`) and the signature-bytes `decide` in
`counter_errorsAgree`.

---

## 7. Risks and open questions (ranked)

1. **R1 Evaluation order.** SolAST evaluates binary operands left to right,
   SolidCore right to left (`Expr.evalFuel`, citing solc's
   `ExpressionCompiler`); SolidCore evaluates indexed event arguments in reverse
   order first. These agree when operands cannot revert or have effects (hence
   `ExprCorr.add` takes atoms), and disagree otherwise (e.g. `a / b + (c + d)`
   with both failing: different panic codes). *Experiment*: compile `f() + g()`
   (internal functions that each emit a log and can revert) with solc 0.8.35
   `--via-ir` and legacy and compare. *Settled for `require(c, E(args))`*:
   measured with Foundry on solc 0.8.35, legacy and via-IR identical: `c` is
   evaluated first, then the arguments left to right *even when `c` holds* (an
   argument's side effect persists; a reverting argument makes the `require`
   revert), then `c` is tested. SolidCore's `requireCustom` already had that
   order; SolAST's `reqError` was changed to it, and the bridge rule
   `StmtCorr.requireCustom` accepts reverting arguments. The same experiment:
   a computed `require(c, msgExpr)` message is also evaluated eagerly (SolAST's
   reifier now makes such a `require` an assumed `dynamicAbi` leaf instead of
   dropping the message expression), `revert E(a, b)` evaluates left to right,
   and `assert(c)` evaluates only `c`.
2. **R2 SolAST events.** `emitLog argWords (hash name)` is not EVM log encoding
   (§2.2). *Experiment*: none needed; fix in SolAST (§9) before relating events.
3. **R3 SolAST flat locals.** A shadowing inner declaration
   (`uint x = 1; { uint x = 2; } return x;`, a solc warning, not an error)
   overwrites SolAST's flat map unless `ReifyJson` renames. *Experiment*: reify
   that function and evaluate both semantics.
4. **R4 Keccak in the kernel.** Selectors and mapping slots need Keccak facts.
   *Status*: the hypotheses are now exactly "the oracle is Keccak-256 on these queries"
   and `Examples/KeccakOracle.lean` exhibits such an oracle (mapping/word queries proved,
   selector queries by evaluation).
   *Tried*: `example : ABI.selectorFromSignature "TooLarge(uint256)" = 525163198 := by decide`
   fails (maximum recursion depth, even at `maxRecDepth 100000`). So
   `ErrorSelectorAgrees`/`MappingSlotAgrees` stay per-contract hypotheses on the
   oracle. *Next experiment*: a kernel-friendly Keccak (structural rounds over
   `UInt64`/`Nat` with `Nat` bit operations, proved equal to SolidCore's) and
   `decide` on one 17-byte message; if that is fast enough, instantiate the
   oracle with it and discharge both predicates by `decide`.
5. **R5 Symbolic-execution cost on storage paths.** *Settled for reads through
   ERC-7201 pointers*: the resolution and the layout walk are proved once
   (`Core/StorageSteps.lean`, `PathSim.lean`) and per contract only the layout side
   conditions remain (decided by the checker). Writes through pointers (packed
   read-modify-write, `State.storeStorageLayoutAt`) are the next cost centre.
6. **R6 Lowering churn.** The relation must accept every administrative idiom of
   the pinned lowering (ANF hoisting, modifier inlining, getters, duplicates,
   materialisation flips `header`/`ref`/`load`). *Experiment*: run the front end
   on a handful of corpus contracts and list the idioms not yet covered by a
   relation rule.
7. **R7 bytesN alignment and lazy enums.** Direct but fiddly (right- vs
   left-aligned; `abiLazy enumStorage`). *Experiment*: prove the bytes32 and enum
   rows of `ValRel` through `uintCleanup`/`fixedBytesCast`.
8. **R8 Self balance.** SolidCore re-bases `selfBalance` at entry
   (`balanceAt … self + value`) and moves it through adoption; SolAST reads a
   constant `txEnv.selfBalance`. *Decision needed*: relate at entry only and
   forbid balance reads after external calls, or give SolAST a balance field.
9. **R9 Calldata endpoint.** The bridge's endpoint is `FunctionDef.call?`;
   SolidCore's top level is `ABI.Contract.callCalldata*?` (selector dispatch,
   lazy decoding, output encoding). *Experiment*: prove `callCalldata_of_call`.

---

## 8. Extending the bridge

* SolidCore step lemmas live in `Core/` (`ExprSteps`, `StmtSteps`, `EntrySteps`,
  `StateSteps`, `AbiSteps`) as introduction rules for `ExprEvals`, `StmtEvals`,
  `StmtListEvals`; they never ask the caller to unfold `Expr.evalFuel` or
  `Stmt.eval`. Monad and word facts go in `Core/SimpSet.lean` tagged
  `@[solidcore_simps]` (`SolI` has no `LawfulMonad`; the laws there are `rfl` on
  leaves). Patterns that recur: `rw [Expr.evalFuel]` (or `Stmt.eval`) once, then
  `simp [sub-results, solidcore_simps]`; equation lemmas of `evalFuel` for
  generic operators carry side goals `op ≠ boolAnd` etc. (close with
  `nomatch`); `2 ^ 256` often appears as a literal after `simp` (`pow256_eq`).
* Protocol per family (`Stubs.lean` header): prove the stub, add the relation
  constructor, add the case to the simulation, add an example.
* Stub families: `narrow-arith`, `signed-arith`, `storage-packed` (top-level packed
  variables), `storage-mapping` (top-level mappings), `require-assert` (`Error(string)`),
  `locals`, `internal-call` (general calls), `abi-dispatch`, `tau`.
* Proved this round (no longer stubs): word types and typed returns, `address`
  parameters, reads through ERC-7201 pointers (struct members, mappings, packed lanes),
  the ERC-7201 getter call, the `fnCorr?` checker.
* Next families, by what real contracts need: writes through pointers (packed
  read-modify-write and whole words), `declLocal`/`assignLocal` of word values (output
  environments), general internal calls (SolidCore `captureReturn`/`internalCall` vs
  SolAST inlining with fuel), reads through pointers bound to non-constant slots
  (`storageAliasAssignSlotOf`), external calls (§5).

---

## 9. Changes proposed outside this package (not made)

* **SolAST events** (`Eval.lean`, `emitEvent`): record the EVM log — topic₀ =
  oracle Keccak of the event *signature*, indexed arguments as topics in source
  order, non-indexed arguments ABI-encoded — and carry `indexed` flags in
  `SolStmt.emitEvent` (from the AST). Needed before events can be related.
* **SolAST evaluation order** (R1): `evalStmt .reqError` is aligned (done). Once
  the binary-operand experiment resolves via-IR's order, align `evalExpr .binOp`
  or SolidCore.
* **SolAST locals** (R3): rename shadowing locals in `ReifyJson`, or scope
  `declLocal` in `block`.
* **Port pin**: done; the port and its `evmyul` are git pins (§10).

---

## 10. Build arrangement

* `require «solidity-lean» from git "https://github.com/lfglabs-dev/solidity-lean.git"
  @ "38c9b1bf880d266b04505dd879ba6db73aff78c0"` (branch `lfg/verity`). The port pins
  `evmyul` by git itself (`lfglabs-dev/EVMYulLean` @ `7f67eca`: Verity's pinned `36c20dd`
  plus one commit adding `PersistentAccountState.codeBytes`, `State.accountCodeImage`,
  `MachineState.finishExternalCall`); the manifest lists it as an inherited dependency.
  To avoid recompiling Mathlib, `.lake/packages/<dep>` may be symlinks to already-built
  checkouts of the same commits whose `origin` URL matches the manifest (Lake re-clones
  a checkout whose URL differs).
* Both sides use Mathlib `fabf563` (`v4.31.0`), toolchain `v4.31.0`.
* `lean_lib VerityCertExamples` builds Verity's imported certified examples the bridge
  composes with (`Contracts.SolidityImportSmoke.SolAstCert.Vault`) from the repository
  root; `solidity_import` locates the repository's `lakefile.lean` and its pinned solc
  under `.lake/solidity-import`. Building it compiles the importer once in this package.
* There is no second `evmyul`: the SolAST import cone (`Eval`, `ReifyJson`,
  `CertSound`, …) imports neither EVMYulLean nor Mathlib. The package therefore
  does not `require` `verity-compiler`/`verity-edsl` (whose `evmyul` git pin
  would be a second source); it compiles the needed Verity sources itself
  (`lean_lib VeritySolAST`, `srcDir := "../.."`), which is the sibling packages'
  convention. If a future SolAST module imports EVMYulLean it will be compiled
  against the port's branch, a superset of Verity's pin, except that code
  constructing `PersistentAccountState` positionally would break.
* Local artefact reuse (not committed): `.lake/packages/<dep>` symlinked to the
  port's already-built checkouts; the port and `EVMYulLean-lfg` are path
  dependencies and reuse their own builds in place. A clean checkout instead
  clones and builds Mathlib normally.
