# Certifying models produced by `solidity_import` against SolAST

This note covers the link "imported model ≈ SolAST": a kernel-checked certificate that a
`CompilationModel` emitted by the `solidity_import` macro agrees with the SolAST reading of the
same Solidity source (`verifySolAstCert_sound`). Until now the certificates had only been
exercised on hand-written models shaped the way `CertGen` expects. On models emitted by the
importer, nothing certified.

Contents: what the importer emits, the gap table, the options and the decision, what is
implemented, the trusted base, results, the worklist, and scaling.

## 1. What `solidity_import` emits

All snippets below are real macro output for the public examples in
`Contracts/SolidityImportSmoke/SolAstCert/` (`tN` stands for `_verity_slice_tmp_N`).

| Solidity construct | Importer output (model `Stmt`/`Expr`) |
|---|---|
| any operand | let-normal form: `letVar tN e` for each subexpression, read back as `localVar tN`; copies `let t3 := t2` are common |
| `return count;` (named field) | `letVar t0 (storage "count"); returnValues [localVar t0]` |
| `count = count + d;` | `letVar t1 (storage "count"); letVar t2 0; ite (lt (add t1 d) t1) [panic 0x11] [assignVar t2 (add t1 d)]; letVar t3 t2; setStorage "count" t3` |
| `require(c, E(x))` | `letVar t0 c; requireError t0 "E" [x]` |
| ERC-7201 root `$.slot := C` | `letVar raw_slot (literal C)`, then `localVar raw_slot` at every use; all state through `_verity_raw_storage` |
| mapping index | `mstore 0 key; mstore 32 base; letVar t (keccak256 0 64)` |
| packed field read | `(sload slot) & mask`, then masked again by the type cleanup |
| packed field write | value let-bound first, then the slot (`mstore`/`keccak256`), then `letVar cur (sload slot); setStorageArrayElement slot (cur & keep \| value & mask << off)` |
| function entry | `mstore 64 128` and one `ite (calldataload (4+32i) < 2^bits) [] [revertEmpty]` per narrow parameter |
| `msg.value` check | none in the body: the dispatcher rejects call value for a spec with `isPayable = false` |
| internal call `f(x)` | inlined by substitution: the callee's code with its parameters replaced by the caller's arguments. No call frame, no parameter or return variables. An early `return` becomes a conditional temporary |
| external call | `ecm` call modules |
| loops, some assembly | `forEach` blocks |
| error table | the custom errors the imported functions use, in the importer's order |

## 2. What the certificate side expected, and the gaps

| # | Gap | Where | Status |
|---|---|---|---|
| G1 | Let-bound operands (`tN`) | `CertGen` | **closed**. The checker already accepts them: the first disjunct of `ExprCert.withDeadTempLet` is exactly "operand bound by the last prelude statement". Only `CertGen` lacked the matching; it now emits it |
| G2 | Copies `let t3 := t2` | `CertGen` | **closed** (same rule) |
| G3 | Named-field writes `setStorage f v` | checker | **closed**: `StmtCert.directStorageWrite` |
| G4 | No `msg.value` guard in the body | checker + theorem | **closed**: `FnCert.callvalueInDispatcher` (the theorem then assumes `msg.value = 0`; see §5) |
| G5 | Entry prologue | checker | **closed**: `FnCert.entryPrologue` (`CertEntry.lean`) |
| G6 | ERC-7201 root bound to `raw_slot` | `CertGen` | **closed** (by G1) |
| G7 | Double masks | checker | **closed**: `ExprCert.cleaned` |
| G8 | Inlined internal calls: single return, void, early return | checker | **closed** for callees `ret = e`, `if (c) return x; ret = y`, and void callees made of storage writes, with caller-variable arguments (`ExprCert.inlinedCall`, `StmtCert.inlinedVoidCall`, `Inline.lean`) |
| G9 | Error table: exact ordered list equality | checker + relation | **closed** (§10.1): compared per referenced error at each use site |
| G10 | Parameters read unmasked | SolAST transform | **closed** for the `Retype` fragment (§10.3) |
| G11 | Packed write: value before slot | Eval + checker | **closed** (§10.2): SolAST was wrong; it now evaluates the value first, as solc does |
| G12 | `ecm` external calls | checker | **partly closed** (§10.7): one-word `view` interface calls (`solidityStaticUint256`); void, multi-word, value and low-level calls open |
| G13 | `forEach` loops | checker | **open** (W5) |
| G14 | Linear search for split points | checker | **open** (§8) |

## 3. Options

**(A) Importer-emitted certificates.** The importer would record which model statements it
emitted for which AST node and output the certificate or its split points. Proof
obligations: none, since the importer stays untrusted. Cost: invasive in a 24k-line importer.
It would also have to be kept in sync with every lowering change, and it only replaces
`CertGen`'s search, not missing checker rules. Robustness: good for alignment, no help for
semantics.

**(B) Proved normalisation of the model** (copy propagation of temporaries, mask
simplification, prologue stripping) into the shape the old checker accepts. Obligations: a
semantics-preservation theorem for `Denote.execStmtList` over the whole Verity `Stmt`
language. That means substitution and frame lemmas for every statement form (internal calls,
`forEach`, `ecm`, memory). Cost: high, and it does not help with inlined calls, where the
mismatch is on the SolAST side.

**(C) Generalise the checker's relation** to the importer's shapes. Obligations: one soundness
case per new rule, local to the rule. Cost: moderate per rule. Robustness: an importer change
can make certificates fail (fail closed), never unsound.

**Decision: C, with a SolAST-side normalisation for calls, and A deferred.**

* Most ANF gaps needed no checker change at all: the existing let-bound-operand rule covers
  them, so the work was in the untrusted `CertGen`.
* The importer inlines calls by substitution, so the right normalisation is on the *SolAST*
  side. Inlining a SolAST call is proved once, as an exact equality of SolAST outcomes
  (`Inline.lean`), and used inside a checker rule. It needs none of the Verity-language
  metatheory option B would.
* (A) becomes worthwhile only for scaling (split points, §8). The importer can then emit
  alignment hints as untrusted provenance; no change to its model output is needed.

## 4. What is implemented

| File | Content |
|---|---|
| `CertTypes.lean` | `StmtCert.directStorageWrite`, `StmtCert.inlinedVoidCall`, `ExprCert.inlinedCall`, `ExprCert.cleaned`; `FnCert.callvalueInDispatcher`, `FnCert.entryPrologue` (both default `false`) |
| `CertChecker.lean` | the rules; `entryCoreBody` (guard or dispatcher mode, then optional `stripEntryPrologue`) used by `verifyFnCert` clause 6 |
| `CertEntry.lean` | soundness of the entry clauses: prologue checks pass under `paramsInRange` and the calldata alignment (`calldataParamsBounded_of_entry`), the `mstore` only touches memory (`entryPrologue_reduces`), and `evalEntry_refines_executeBody_entryCore` |
| `Inline.lean` | `substExpr` / `substStmts`, `substExpr_sound`, `evalExpr_internalCall_inline`, `evalStmtList_voidCall_inline` |
| `CertSound.lean` | the new cases of the mutual soundness proof; `verifySolAstCert_sound` with the call-value hypothesis; `verifySolAstCert_sound_bodyGuarded` |
| `Compose.lean` | `SolAstCertRefines` (the named conclusion) and `verifySolAstCert_refines` |
| `CertGen.lean` | let-bound operands, named writes, inlined calls, re-cleaned values, the entry flags; fixes the checked-arithmetic matcher mistaking an operand let for an auxiliary temporary |

### The inlining rule (G8)

`Inline.paramSubstOf` maps each callee parameter `p : ty` to a caller variable read at the same
type. `inlineCallee` turns `ret = e` into `e[σ]` and `if (c) return x; ret = y` into
`c[σ] ? x[σ] : y[σ]`. `evalExpr_internalCall_inline` proves:

```
evalExpr (n+1) c o a B (.internalCall f args retTys) = oneOutcome (evalExpr (n+1) c o a B e').toOne
```

This holds when the caller is not in an `unchecked` block (the callee runs checked), the
parameter names are distinct, the callee has no modifiers, and every result expression is
always clean at the return type. The last condition is checked with `solExprAlwaysCleanFor`,
because a call cleans its return words. The proof runs the callee frame and the caller frame
side by side (`FrameAgree`: equal except for locals, parameters equal to their arguments after
cleaning) and shows that leaving the frame restores the caller state exactly. The void case
(`evalStmtList_voidCall_inline`) is the same for a body of storage writes.

## 5. Change to the soundness statement

Before:

```
verifySolAstCert c model cert = true → ∀ fc ∈ cert.fnCerts, verifyFnCert c model fc = true ∧
  ∀ …, findFn… → find… → KeccakLocal → MappingSlotConsistent → AssumedOracleConsistent … →
    InitialWorldAligned … → DecodedCall … → paramsInRange … → (calldata alignment) →
    ∃ frameRes, executeBody … fnSpec.body … = .ok frameRes ∧ SolOutcomeRefinesFrameResult …
```

After, one extra hypothesis before the conclusion:

```
    (fc.callvalueInDispatcher = true → world.msgValue.val = 0) →
```

It is needed because `executeBody` runs the model body, and an imported body has no call-value
check: the compiled dispatcher performs it for a `FunctionSpec` with `isPayable = false`, which
`entryCoreBody` requires. For `msg.value ≠ 0`, SolAST's `evalEntry` reverts at entry, and so
does the compiled dispatcher. The latter is a fact about Verity's compiler, outside this
theorem.

The new statement is at least as strong as the old one on every old certificate. They all have
`callvalueInDispatcher = false`, so the hypothesis is vacuous, and
`verifySolAstCert_sound_bodyGuarded` restates the old form verbatim under
`∀ fc ∈ cert.fnCerts, fc.callvalueInDispatcher = false`. `verifyFnCert` accepts exactly the same
certificates as before when both new flags are `false`. The existing kernel examples
(`Examples/LibraryCalls.lean`, the `Compose` end-to-end test) are unchanged and still pass. The
invariant-lifting theorems of `Compose.lean` and the SolidCore bridge
(`packages/verity-solidcore`) take the same extra hypothesis.

## 6. Trusted base

* **Proved** (no `sorry`, no new axiom; `#print axioms` gives `[propext, Classical.choice,
  Quot.sound]`): `verifySolAstCert_sound`, `verifySolAstCert_sound_bodyGuarded`,
  `Inline.evalExpr_internalCall_inline`, `Inline.evalStmtList_voidCall_inline`, and every
  example's `_refines` theorem.
* **Checked by the kernel** (`decide +kernel`, `[propext, Quot.sound]`): the per-contract
  `verifySolAstCert … = true` and the mutant rejections.
* **Untrusted**: `solidity_import` (its output is the object of the theorem), `CertGen`,
  `ReifyJson` (its output is a *definition* in the example, compared to the JSON by `#guard`),
  and solc.
* **Assumed by the theorem**, unchanged except for the call value: the oracle hypotheses, the
  `assumed` leaves, the initial alignment, `paramsInRange`, and the calldata alignment.
* **Not covered**: the compiled dispatcher's call-value revert (§5). SolAST's own fidelity to
  solc, in particular evaluation order (W3).

## 7. Results on public contracts

All three are imported by the real `solidity_import` macro (solc 0.8.34, via-IR). The
certificates are generated by `CertGen` from that output and checked by the kernel in about
0.2 s each.

| Example | Certified entry points | Theorems | Mutants rejected |
|---|---|---|---|
| (a) `Counter`: `uint256` field, view getter, checked add, custom-error `require` | `get`, `add` | `counter_cert_valid`, `counter_refines`, `counter_add_refines` | `mutant_model_bound_rejected` (model bound off by one), `mutant_source_store_rejected` |
| (b) `Vault`: ERC-7201 root via `$.slot := C`, `mapping(uint256 => Position)` of a packed struct | `total`, `amountOf` (read); **not** `open` (writes, G11) | `vault_cert_valid`, `vault_refines` | `mutant_field_rejected` (wrong packed field), `mutant_model_key_rejected` (model hashes the wrong key) |
| (c) `Helpers`: single-return, void and early-return helpers | `doubled`, `put`, `clamped`, `putClamped` | `helpers_cert_valid`, `helpers_refines` | `mutant_double_rejected`, `mutant_clamp_rejected` (early return removed), `mutant_model_put_rejected` |
| (d) external call through an interface | not attempted (G12) | | |

Example (b) uses a `uint256` key: with an `address` key, `amountOf` gets a certificate that is
rejected because of G10. This was measured; it is the expected blocker.

## 8. Worklist

* **W1. Error tables as sets (G9).** `customErrorBytes` only reads
  `errors.filter (·.name == n)`. Replace the relation field `errors_eq : errors = dState.errors`
  by agreement on every error name that is unique in the SolAST table. The checker then
  compares the model table against the SolAST errors referenced by the certified functions,
  not the whole declared list. About 25 construction sites in `StateBridge`, `ControlFlow`,
  `ModularCalls` and `StorageLayout` carry the field unchanged. The two consumers rewrite
  through it. The entry theorems must take the model's table for `dState0.errors`. This is the
  cheapest remaining item with the largest effect.
* **W2. Clean-parameter invariant (G10).** Needed for every `address` or narrow parameter that
  the model reads unmasked, for example as a mapping key. Preferred design: a SolAST-only
  lemma that `evalEntry fn` equals `evalEntry` of `fn` with reads of never-assigned parameters
  retyped to an identity-clean type. Proof: a frame induction over the SolAST evaluator, using
  `paramsInRange` at entry and the absence of writes to the parameter in the body and in
  inlined modifiers. The certificate then checks the retyped function. The alternative,
  threading a `ParamsClean` predicate through `StmtSliceSound`, touches the whole mutual proof.
* **W3. Value-first storage writes (G11).** The importer, like solc's via-IR code generator,
  evaluates the right-hand side before the slot; SolAST's `storageWrite` evaluates the slot
  first. A variant of the unpacked and packed write rules can accept the model's order when the
  SolAST slot expression is total and state-preserving (mapping, struct field, root, variable,
  literal) and the value is state-preserving; the existing lemmas adapt with the order swapped.
  Separately, **SolAST's order should be checked against solc** with a differential test where
  both sides revert differently. If via-IR is value-first, SolAST's `storageWrite` is wrong for
  such programs, and its semantics, not only the checker, should change.
* **W4. External calls (`ecm` modules, G12).** Relate each
  `ecm` module to SolAST's `assumedExpr` / `assumedStmt` with the call's argument slices, so
  the assumed leaf carries the same `AssumedTag`. Today `assumedExpr` absorbs a prelude only if
  the call result is the whole expression. Shared with the SolidCore bridge's external-call
  class.
* **W5. Loops (`forEach`, G13).** A loop rule whose body certificate is checked once against
  the `forEach` body, with the loop-carried locals in the binding map. Soundness by induction
  on the iteration count (fuel), reusing the existing statement-slice judgement.
* **W6. More call shapes.** Tuple returns (the model binds several temporaries: relate them to
  `assignTuple`). Callees with local declarations (rename the callee's locals into fresh caller
  names). Literal and expression arguments: extend `paramSubstOf` to pure total arguments,
  which may then be duplicated or dropped. Void callees beyond storage writes: `require`,
  `emit`, `if`. Callees with modifiers. The checker's existing frame-based `internalCall` rule
  remains for hand-written models.
* **W7. Events.** `emitEvent` exists; check the importer's log lowering (topics, `mstore` of the
  data) against it.
* **W8. Dynamic ABI data** (strings, bytes, arrays in parameters or returns). Out of scope of
  the current SolAST fragment (`opaqueDynamic`); needs SolAST support first.
* **W9. Error tables and reifier output.** Independently of W1, the reifier could emit only the
  errors referenced by reified code, in a canonical order.

## 9. Throughput

Measured: about 0.2 s of kernel time per contract for the examples (2 to 4 entry points, up to
about 10 model statements per certified body).

Expected bottlenecks on large contracts (hundreds of entry points, thousands of lets):

1. **Split-point search.** `StmtCert.seq`, the checked-arithmetic, storage-write and mapping
   rules search all split points of the model slice (`findSomeUpTo`, `anyUpTo`). Each candidate
   re-runs the sub-checks, so a body of n statements costs O(n²) per `seq` node and can be
   worse when nested. With a certificate that records its split points (`seqAt i j` and
   indexed variants of the expression rules), checking is linear in the body. This is where
   importer provenance (option A) pays: the importer knows the boundaries. Without it,
   `CertGen` records the split points its search found.
2. **Structural equality.** `exprEq` / `stmtEq` encode terms to a tree before comparing; the
   cost is linear but carries a large constant on deep `Expr`s in the kernel. Replacing the
   encoding by a direct structural `BEq` with a `LawfulBEq` proof would remove it.
3. **Certificate size.** The certificate repeats every right-hand side of the model's lets
   (`withDeadTempLet tmp rhs`). These could be read from the model instead of stored.
4. **Granularity.** One kernel theorem per entry point (`verifyFnCert … fc = true`) keeps each
   `decide` small and parallel across files. The contract-level theorem is then a conjunction.
   The imported model is shared, but the kernel re-reduces it in each theorem: keep the model a
   single definition (as the macro does) and avoid unfolding the whole function list
   (`find?` walks it once per check).

Estimate: with linear certificates (item 1), per-function theorems, and the model shared, the
cost should be linear in total body size. Real bodies of 30 to 140 statements look feasible at
seconds per entry point. This estimate is not measured: no real body has been kernel-checked
yet, because none certifies (W1, W2, W4 first).

## 10. Follow-up work

### 10.1 Error tables (G9, W1)

**What changed.** `verifyFnCert` no longer requires `c.errors = model.errors`. The checker
takes the model's table as a parameter (`errs`, instantiated with `model.errors`) and, at
every custom-error use site (`reqErrorIte`, `reqErrorDirect`, `revertError`), checks in
addition to `validCustomErrorBool c.errors errName k`:

```
errorTableAgreesAt c.errors errs errName :=
  c.errors.filter (·.name == errName) = errs.filter (·.name == errName)   -- decided
```

`customErrorBytes` only reads `errors.filter (·.name == errName)`
(`customErrorBytes_congr_filter`), so at a checked use site both sides compute the same bytes.
A referenced error that is missing from the model, declared with other parameters, or
declared twice there fails the check. Errors declared in the source and never referenced by
certified code are ignored.

**Relation.** `SolStateRefinesDenote localMap errors …` is unchanged (`errors_eq : errors =
dState.errors`), but it is now instantiated with the model's table `errs` instead of
`c.errors`. Every judgement (`StmtSliceRefines`, `ExprSliceRefines`, `StmtSliceSound`,
`ExprCoreSound`, `AssumedOracleConsistent`, …) takes `errs` explicitly after `c`; the SolAST
evaluator still reads `c.errors`. The revert lemmas take the agreement hypothesis
(`hTab`).

**Statements, before → after.**

* `verifyFnCert`: clause 1 `errorDefListEq c.errors model.errors` removed; the use-site
  check above added. Every certificate accepted before is accepted now: with
  `c.errors = model.errors` every `errorTableAgreesAt` holds.
* `verifySolAstCert_sound` / `verifyFnCert_sound`: the hypothesis
  `AssumedOracleConsistent assumed c oracle fields world fc` becomes
  `AssumedOracleConsistent assumed c model.errors oracle fields world fc`. The conclusion is
  unchanged (`executeBody … fnSpec.body model.errors … ∧ SolOutcomeRefinesFrameResult …`).
  For a certificate with no assumed leaves the hypothesis is `True` either way. For one with
  leaves, the leaf obligation is stated with the model's table in the relation; when the
  tables are equal (all old certificates) it is the old obligation.
* `Compose.denote_invariant_lifts_to_solAST`, the bridge's
  `verity_model_agrees_with_solidcore`: same change of the `hAss` hypothesis.

**Example.** `Counter.sol` now declares `error Unused(address)` before `TooLarge`, so the
SolAST table (`[Unused, TooLarge]`) differs from the model's (`[TooLarge]`) in length and
order; `counter_cert_valid` still holds. Mutants: `mutant_model_error_signature_rejected`
(model declares `TooLarge(address)`), `mutant_model_error_missing_rejected`,
`mutant_model_error_duplicate_rejected`.

### 10.2 Assignment evaluation order (G11, W3): a SolAST fidelity fix

**What solc does.** `test/SolAstEvalOrder.t.sol` (Forge; identical results with solc 0.8.35
via-IR, 0.8.35 legacy codegen, and 0.8.33 via-IR). Each sub-expression pushes its id to a
trace; each can be made to revert with its own error.

| Statement | Measured order | Both revert |
|---|---|---|
| `m[k()].b = v();` (packed field), `n[k()] = v();` | `v`, `k`, write | `v`'s error |
| `m[k()].b += v();` | `v`, `k`, read of the old value, op, write | `v`'s error |
| `m[k()].b += vWrites();` (`vWrites` stores 100 into `m[7].b`) | old value read after `vWrites`: result 105 | |
| `mm[k()][w()] = v();` | `v`, `k`, `w` | |
| `(n[k()], n[w()]) = (v(), w());` | `v`, `w`, `k`, `w`; writes right to left (`(n[3], n[3]) = (11, 22)` leaves 11) | |
| `delete m[k()];`, `m[k()].b++;` | `k`, then read/write | |
| local `x += v();` | `x` cannot be changed by `v`; no observable order | |

**SolAST before → after.**

* `evalStmt (.storageWrite slot packed ty rhs)`: before, `slot` then `rhs`; after, `rhs` then
  `slot`, then the read of the current word (packed) and the write. `evalStmt_storageWrite`
  states the new order.
* `ReifyJson` emitted the slot's prelude and, for an effectful slot, a slot temporary *before*
  the right-hand side, independently of the evaluator. Now: for `=`, the right-hand side is
  emitted first; when the slot has a prelude of its own, the value is bound to a temporary
  first. For `op=`, an effectful right-hand side is bound to a temporary first, then the slot
  (bound to a temporary if effectful), then `storageWrite slot (old op tmp)`. Tuples: the
  right-hand side, then every slot that reads state bound to a temporary left to right, then
  the writes right to left.
* Proofs updated: `StorageLayout` (`storageWrite_*_refines`, `directMapping*Write_refines`,
  `directStorageWrite_*_refines`), `ModularCalls` (fuel monotonicity), `Inline`
  (`substStmts_sound`), `CertSound` (`verifyStmt_storageWrite{Unpacked,Packed}_sound`,
  `verifyStmt_directStorageWrite_sound`), the bridge's `StmtSim`.

**Checker before → after.** `storageWriteUnpacked` and `storageWritePacked` split the model
prelude as `preVal ++ preSlot` (was `preSlot ++ preVal`) and require
`exprPreservedAcrossStmts preSlot vValExpr` (was `preVal vSlotExpr`): the value computed by
`preVal` must still be the one the final write reads. The soundness lemmas take the slices in
the new order. Since the old rule matched the old (wrong) SolAST order, no certificate of a
model in slot-first order can be kept; the three public imported examples and the hand-written
`Compose` and `LibraryCalls` tests all still check (their slot preludes are empty or their
value is a temporary). The packed-write splice check also accepts the unmasked splice the
importer emits for fields whose cleaned values already fit (`cleanFitsWidth`:
`bool`, `uintN` with `N ≤ width`, `address`), via `packedWritePrecleanedExpr_eq_packedWriteWord`.

**Model.** The importer already emits value-first code, so the model was right and SolAST was
wrong. `CertGen` now tries splits with the longest value prelude first and recognises the
two-statement packed tail whose slot temporary belongs to the slot prelude.

**Result.** `Vault.open` (three packed writes into one mapping entry, a `bool` among them, and
a checked add on a field) certifies: `vault_cert_valid` now covers `total`, `amountOf`,
`open`. Mutants: `mutant_model_packed_offset_rejected`, `mutant_model_bool_value_rejected`,
`mutant_source_packed_target_rejected`.

### 10.3 Clean-parameter invariant (G10, W2)

**The invariant.** A parameter's local is always clean at its declared type:

* at entry, SolAST's `bindParams` stores `p.ty.clean w` (and `evalEntry` has already rejected
  arguments outside `paramsInRange`); cleaning is idempotent (`rawInv_bindParams`);
* a statement that does not write the parameter's name leaves its local unchanged: storage
  writes, logs, `unchecked`, writes to other locals (`rawInv_setLocal`, `rawInv_of_locals`).

So `.var p ty` (`ty.clean (getLocal p)`) and `.var p uint256` (`getLocal p`) evaluate to the
same word, and the model's raw `Expr.param p` can be related to the latter by the existing
identity-clean variable rule.

**Construction (`Retype.lean`).** `retypeStmts P body` rewrites every read `.var p ty` with
`(p, ty) ∈ P` to `.var p uint256` and fails outside a fragment: call-free expressions (those
of `Inline.substExpr`); `skip`, blocks, `unchecked` blocks, local declarations and assignments
to names outside `P`, storage writes, `if`, `require` (string and custom error), custom-error
`revert`, `assert`, `emit`, expression statements, `return`. No modifiers, no placeholders, no
tuple assignments, no assumed leaves, no internal calls.

* `retypeExpr_sound`, `retypeStmt_ok` / `retypeStmts_ok` (mutual): equal outcomes, invariant
  kept on normal completion.
* `evalEntry_retype`: `evalEntry fuel c o a { fn with body := body' } args st =
  evalEntry fuel c o a fn args st` whenever `retypeStmts (rawParamsOf names fn.params) fn.body
  = some body'`, `fn.modifiers = []` and named parameters are distinct.

**Checker.** `FnCert.rawParams : List String` (default `[]`). `verifyFnCert` is now
`verifyFnCertCore` (the previous body, for a given SolAST function) applied to
`retypedFn fc fn`: `fn` itself when `rawParams = []`, the retyped function otherwise (or
rejection when retyping fails). `verifyFnCert_sound` derives the original statement from
`verifyFnCertCore_sound` and `retypedFn_spec` (same parameters, same `evalEntry`). The
statement of `verifyFnCert_sound` / `verifySolAstCert_sound` is unchanged, and with
`rawParams = []` the checker accepts exactly the certificates it accepted before.

**What the model's prologue checks (fidelity).** Measured on the importer's output for a
probe contract with one parameter of each kind: `address` (`calldataload < 2^160`), `bool`
(`< 2`), `uint8` (`< 256`), `int8` (`x = signextend(0, x)`), `bytes4` (low 28 bytes zero),
enum with three members (`< 3`); every failing check is `revert(0, 0)`. This is what solc's
ABI decoder v2 does (empty revert data), and it is the same predicate as SolAST's
`SolType.inRange`, which `paramsInRange` uses. No fidelity finding. Note: the soundness theorem
only speaks about in-range calldata (`paramsInRange` is a hypothesis); `CertEntry` only strips
the `lt` checks (`address`, `uintN`, `bool`), so functions with `intN`/`bytesN` parameters still
need the prologue rule extended (completeness, not soundness).

**Result.** `Vault.sol` now keys the mapping by `address owner`; `amountOf` and `open` certify
with `rawParams := ["owner"]`. Mutant: `mutant_source_param_written_rejected` (a body that
overwrites `owner` before reading it cannot be retyped).

**Not covered yet.** Reads of a raw parameter passed to an internal call (the inlining rule
needs the caller variable at the callee's parameter type) and bodies with modifiers.

### 10.4 Reifier: struct layouts keyed by qualified name

**Bug.** `ReifyJson` indexed struct definitions by their bare name (`structNameMap`), named
`storagePtr` types after it, and kept the *first* layout for each name (`structLayouts`). Two
structs named alike in different scopes (two libraries each declaring `Pair`) collided: every
access through either type used the first layout found, silently.

**Fix.** The key is solc's `canonicalName` (`LibPacked.Pair`), with `#<declaration id>`
appended when two definitions still share it. Layouts, `storagePtr` types and the struct
table of the reified contract all use it. Effect on the public examples: Vault's structs are
now `Vault.Position` and `Vault.VaultStorage` (the certificates are unchanged).

**Regression example** (`Shadowed.sol`, `Shadowed.lean`): `LibPacked.Pair { uint128 lo; uint128
hi; }` (one word) and `LibWide.Pair { uint256 lo; uint128 hi; }` (two words), one state variable
of each. `shadowed_cert_valid` certifies `wideHi` and `packedHi`; `mutant_old_keying_rejected`
replaces `wideHi`'s SolAST by what the bare-name keying produced (word 0, bits 128..255, the
`LibPacked` layout) and the same certificate is rejected.

**Checker side.** The importer flattens struct members at constant slots into named fields
(`_verity_struct_wide_hi`), while SolAST reads `structFieldSlot (topSlot s) off`. `Retype` now
also folds that into `topSlot (s + off)` (`foldField`, exact: `evalExpr_foldField`), enabled
per certificate by `FnCert.foldSlots` (default `false`, so older certificates are unchanged);
the existing named-field read rule then applies.

### 10.5 Revert data without a message

**What solc does** (`test/SolAstRevertData.t.sol`, solc 0.8.35, via-IR and legacy alike):
`require(c)` and `revert()` revert with **empty** data; `require(c, "")` and `revert("")`
revert with `Error("")` (selector `0x08c379a0` and an empty string).

**SolAST before → after.** The reifier read `require(c)` as `reqString c ""` and `revert()` as
`reqString false ""`, i.e. `Error("")`: wrong for both. New constructor
`SolStmt.reqEmpty (cond)`: `cond` true continues, false reverts with `[]`
(`evalStmt_reqEmpty`). `require(c)` ↦ `reqEmpty c`, `revert()` ↦ `reqEmpty false`;
`require(c, "lit")` is unchanged.

**Model.** The importer emits `if c {} else revert(0, 0)` for `require(c)`, `revert(0, 0)` for
`revert()`, and `Stmt.require c ""` (`Error("")`) for `require(c, "")`: it matches solc. No
fidelity finding.

**Checker.** `StmtCert.reqEmptyIte` (`[.reqEmpty c]` against `pre ++ [ite c' [] [revertEmpty]]`,
`verifyStmt_reqEmptyIte_sound`) and `StmtCert.revertEmpty` (`[.reqEmpty (lit 0 bool)]` against
`[revertEmpty]`, `verifyStmt_revertEmpty_sound`).

**Example** (`Reverts.sol`): `reqNoMsg`, `reqEmptyMsg`, `bareRevert` certify
(`reverts_cert_valid`); `mutant_old_encoding_rejected` shows the old `Error("")` reading of
`require(c)` no longer matches the model.

### 10.6 External calls (G12, W4): design

Status: the design as written before implementation. §10.7 records what was built, where
it departs from this design, and why.

**What the importer emits** (measured on its output for interface calls, `staticcall` getters
and SafeERC20-style helpers). An external call is lowered to the Yul level, not to a typed
call:

1. the ABI encoding is written to memory word by word (`mstore` of the selector word and of
   each static argument at the free-memory pointer);
2. for a high-level call without return data: `ecm solidityExtCodeSize [target]`, then
   `if size == 0 { revert(0, 0) }`;
3. `ecm yulMemoryCall [target, inOff, inSize, outOff, outSize]` (or `yulMemoryStaticCall`)
   binding a success flag;
4. `if success == 0 { revertReturndata }` (bubbling);
5. decoding by `mload` from the output area, with the ABI decoder's checks (returndata size,
   value range) as explicit `if … revert(0, 0)` statements;
6. `access-manager`-style `canCall` checks are the same shape (a `staticcall` returning two
   words, then a branch on the first).

`Denote` gives step 3 its meaning through `DenoteState.byteCallAdversary` (a
`ByteExternalCall.Adversary` over the whole `Verity.ContractState`, including physical memory
and every account) and `byteCallGas`: the request carries `kind`, caller, `target % 2^160`,
value, gas and the calldata bytes read from memory; a failed response keeps the pre-call world
and its exact bytes become `rawReturndata`; a successful `staticcall` must preserve the world
(`Response.valid`). Step 2 reads `DenoteExternalCode.extCodeSize` of the model world.

**SolAST construct.** A typed expression

```
SolExpr.extCall (spec : ExtCallSpec) (target : SolExpr) (args : List SolExpr) (value : Option SolExpr)
structure ExtCallSpec where
  selector : Word            -- from solc's `functionSelector`
  argTys : List SolType      -- static types only (dynamic ABI is W8)
  retTys : List SolType
  isStatic : Bool
  checksCode : Bool          -- solc ≥ 0.8.10: true iff `retTys = []`
```

evaluated as solc does (to be measured with a Forge trace like §10.2: target, then arguments
left to right):

1. evaluate `target`, the arguments, the value;
2. `checksCode`: `extCodeSize target = 0` → `.rev []`;
3. calldata = selector (4 bytes) ++ `abiEncodeStatic argTys args`;
4. `resp := env.call { kind, caller := this, target, value, calldata, gas }` on the SolAST world;
5. failure → `.rev resp.returndata` (exact bytes, checkpoint of the caller frame);
6. success → adopt `resp.world` (for a static call the environment must return the same world),
   then decode: `returndatasize < 32 * |retTys|` → `.rev []`; a word out of range for its type
   → `.rev []`; otherwise the decoded words.

The meaning is the explicit parameter `env : ExtCallEnv` of the evaluator (next to
`AssumedSemantics`), with `env.call : Request → SolcoreWorld → Response SolcoreWorld` and
`env.codeSize : Address → SolcoreWorld → Nat`, the same shape as `ByteExternalCall.Adversary`.

**Checker rule.** `ExprCert.extCall` relates `SolExpr.extCall spec t args v` to a model slice of
the shape 1–5 above: it checks the encoding writes (offsets, selector constant, one `mstore` per
argument certified by the argument certificates), the `ECM` module identity and its argument
list, the code-size guard iff `checksCode`, the bubbling statement, and the decoder's checks
against `retTys`. Soundness obligations, local to the rule:

* encoding: the bytes the model's `mstore`s leave in physical memory at `[inOff, inOff+inSize)`
  are `selector ++ abiEncodeStatic` (a lemma over `Denote`'s `mstore`/`physicalByte`);
* request: the model's request equals the SolAST request (caller, target mod 2^160, value,
  gas, calldata);
* bubbling: `.revertWithData rawReturndata` equals `.rev resp.returndata`;
* decoding: `mload` of the copied output words equals the SolAST decoded words, and the range
  checks coincide with the ABI decoder's;
* state: after a success the related states are the environment's two committed worlds.

**What stays a hypothesis.** The callee's behaviour, as one named hypothesis relating the two
environments: `ExtCallEnvAgrees env adversary R` — for every request and every pair of worlds
related by `R`, `env.call` and `adversary.respond` succeed or fail together, with equal
returndata and `R`-related committed worlds; same for `codeSize`. This is where reentrancy is
made explicit: the committed world may change the caller's own storage, and `R` must then hold
of the new pair; nothing else assumes the callee is non-reentrant. A non-reentrancy assumption
(for proofs of invariants, not of this refinement) would be an extra hypothesis that the
committed world agrees with the pre-call world on the caller's storage.

**Obstacle found in the current relation.** `SolStateRefinesDenote` relates the caller's
storage, transient storage, locals and the log count; it says nothing about other accounts,
code, balances or physical memory. The adversary receives the whole `ContractState`, so
`ExtCallEnvAgrees` has to quantify over every Verity world refining a SolAST state, which
forces the Verity adversary's answer to depend only on the related part plus the request. Two
ways forward: (a) extend the relation with the external part of the world (code map, other
accounts' storage, balances), which every existing construction site must then preserve
(frame lemmas, mostly `rfl`); (b) let `ExtCallEnvAgrees` quantify over the related part and
state, as a hypothesis, that the adversary is insensitive to the rest (memory outside the
call's input, unrelated accounts). (a) is the sound and reusable choice; (b) is quicker but
pushes a non-trivial assumption into the trust base. In both cases the bridge package can
relate the same `env` to SolidCore's `Query.external` requests (`DESIGN.md` §5: instantiate the
SolAST environment from the SolidCore responder).

**Order of implementation.** (1) measure solc's order for target/arguments/value; (2) the
construct and evaluator rule, with fuel monotonicity and the `Retype`/`Inline` cases; (3) the
relation extension (a); (4) the `staticcall` returning one word (`canCall`-like getter):
encoding, request, decoding lemmas, checker rule, soundness; (5) the state-changing call without
return data (code-size guard, bubbling, adopted world); (6) example (d) with an interface call
and mutants (wrong selector, missing code-size check, decoding without range check).

### 10.7 External calls: what is built

**Measured solc behaviour** (`test/SolAstExternalCalls.t.sol`, solc 0.8.35, via-IR and legacy
codegen alike, seven tests):

| Case | solc |
|---|---|
| callee reverts with data | the caller reverts with exactly those bytes (`view` call, void call, two-word call) |
| callee returns fewer bytes than the return types need | empty revert |
| callee returns more bytes | extra bytes ignored |
| target without code, call with return values | no code-size check; the empty return data fails decoding: empty revert |
| target without code, call without return values | `extcodesize` check: empty revert |
| decoded `bool` other than 0/1, `address` with high bits | empty revert; in-range values returned unchanged |
| two return words | decoded in order |

**SolAST.** The construct is a statement, not an expression:
`SolStmt.extCall (outs : List String) (spec : ExtCallSpec) (target : SolExpr) (args : List SolExpr)`
binds the decoded results to locals. `ExtCallSpec` carries the selector, argument and return types
and `isStatic`; `checksCode` is `retTys.isEmpty`. `evalExtCall` (in `Eval.lean`) evaluates target
then arguments, checks the code size iff there are no return values, sends
`selectorBytes ++ wordBytes (argTy.clean aᵢ)…`, passes failure bytes through as `.rev`, adopts the
environment's post-call world for a state-changing success (a static call keeps the caller state),
and decodes with `decodeReturn` (length, then `inRange` per word; empty revert otherwise). The
environment is the new field `AssumedSemantics.ext : ExtCallEnv` (default: every call fails with
empty data), not a new evaluator parameter: every existing statement keeps its exact meaning and no
signature changes.

The reifier emits `extCall` only where it is exact: a `view`/`pure` interface call returning one
value word that is a whole right-hand side, return value or initializer (`return I(o).f(x)`,
`v = I(o).f(x)`, `T v = I(o).f(x)`), bound to a fresh `__reify_call_N`. Everything else stays an
assumed leaf. `I(x)` of an address variable `x` reads as `x` (an interface conversion is a no-op on a
clean address).

**Environment hypothesis** (`ExtCall.lean`). `ExtCallEnvAgrees env byteCalls` says the model's call
boundary is configured (`byteCalls = ⟨some A, some gas⟩`) and `AdversaryAgrees env A gas`: for every
request and every pair of caller states that are `ExtCallCoupled` (caller storage, transient storage,
log count, transaction context), `A` accepts the request and both answer alike: same failure bytes
(an exceptional halt is a failure with empty bytes), same success bytes, and for a state-changing
success `PostAgrees`: the adopted SolAST state and `A`'s committed world are coupled again, and the
committed world is `commitCalleeWorld w callee` (the callee changed only persistent channels, not
the caller's memory, calldata or context). Reentrancy is in the general form: the post-call caller
storage is whatever the environment supplies; nothing assumes the callee does not re-enter. A
witness: `constWord_envAgrees` (a callee answering the word 42 to every request).

What the hypothesis does not relate: other accounts' storage, code and balances. A model adversary
whose answer depends on them satisfies the hypothesis only through an environment that ignores
them. Lifting this needs those parts in `ExtCallCoupled` and their preservation along call-free
segments (both sides: SolAST statements touch only the caller's account, model statements only
`storageWords`/memory), which the segment layer below can carry without touching the existing
judgements.

**Why not a field of `SolStateRefinesDenote`.** The call rule needs the model state's adversary
to be the one the hypothesis is about. Every existing judgement (`StmtSliceSound`,
`ExprCoreSound`, …) quantifies over *all* related state pairs, and the relation says nothing about
`DenoteState.byteCallAdversary`; a related model state may carry another adversary, or none (then
the transport reverts without data). A pinning field would have to be established at entry for
every certificate, including call-free ones, which needs either a new hypothesis on every theorem or
a new parameter on the relation (255 occurrences) and on every judgement. Instead the calls are
handled one level up:

* **Segment layer** (`CallLayer.lean`). A body with calls is a list of `CallSeg`s: `.plain nSol
  nModel cert` (the ordinary checker, model part restricted to the `plainSafe` fragment: lets, storage
  writes, checks, reverts, panics, returns, scratch `mstore` below offset 64, `ite` of these) and
  `.staticWord nModel cc`. `SegsSound` threads, besides the relation, the call-boundary invariant
  `CallInv A gas k d`: `d.byteCallAdversary = some A`, `d.byteCallGas = some gas`, coherent memory,
  `128 ≤ freePtr ≤ 128 + 2^16·k` after `k` calls. Plain segments keep it (`execStmtList_plainFrame`,
  `CallFrames.lean`); a call increases `k` by one. The pointer bound is what makes the calldata
  bytes exact: the transport writes arguments at `wordNormalize (p + 4 + 32 i)`, which wraps only
  near `2^256`; the bound needs the count of calls, which a state-only relation cannot carry (the
  transport bumps the pointer without a check) but the finite segment list does
  (`segCalls ≤ 2^16`).
* **Call rule** (`checkStaticWordCall`, `staticWordCall_sound`). `outs = [out]`, `retTys = [ty]`
  with `ty ∈ {uint256, bool, address}`; the model slice is `pre ++ [ecm mod (tE :: aEs)] ++ tail`
  where `pre` is certified for `target :: args` by `checkExprCertListExplicit`, `mod` is exactly
  `uint256Module r sel n` (byte transport `staticUint256 r sel n`), the operands are literals,
  locals or parameters not reading `r`, arguments are always clean at their ABI types, and `tail`
  is the decoder's validation (`bool`: `ite (r > 1) [revertEmpty] []`; `address`:
  `ite (r < 2^160) [] [revertEmpty]`). Proved: the request bytes are equal
  (`CallBytes.transport_calldata`: selector word and argument words in byte memory read back as
  `selectorBytes ++ wordBytes …`), caller and target agree, a failure reverts with the same bytes on
  both sides, short data and rejected words revert empty on both sides, and otherwise the word read
  back from memory is SolAST's `abiWordAt data 0` (`copied_word_eq_abiWordAt`) and is bound to `out`
  ↦ `r`.
* **Function level** (`CallFn.lean`). `SegFnCert` = the function-level fields of `FnCert` and the
  segments; `verifySegFnCertCore` requires no modifiers, the free-pointer prologue
  `mstore(64, 128)` (which starts `CallInv` at `k = 0`), the same parameter checks, and either an
  always-exiting body or a void body ending in `stop`. `ContractCertX` adds `segCerts` to a
  `ContractCert`.

**Statements.** Unchanged: `verifySolAstCert_sound`, `verifySolAstCert_sound_bodyGuarded`,
`Compose.verifySolAstCert_refines` and the bridge theorems (their certificates have no calls; their
proofs were not touched except for the new `SolStmt` case in total functions). New:

```
verifySegFnCertCore_sound :
  verifySegFnCertCore c model sfc fn fnSpec = true → KeccakLocal oracle → MappingSlotConsistent oracle →
  ExtCallEnvAgrees assumed.ext byteCalls →                       -- the one new hypothesis
  InitialWorldAligned sState world immutables → DecodedCall fnSpec world bindings →
  paramsInRange fn.params argWords = true → (calldata alignment) →
  (sfc.base.callvalueInDispatcher = true → world.msgValue.val = 0) →
  ∃ frameRes, executeBody … fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
    SolOutcomeRefinesFrameResult sState.exec.contractAddress
      (evalEntry sfc.base.fuel c oracle assumed fn argWords sState) frameRes

verifySolAstCertX_sound : verifySolAstCertX c model cert = true →
  verifySolAstCert c model cert.base = true ∧ ∀ sfc ∈ cert.segCerts, (the statement above)
```

The first conjunct of `verifySolAstCertX_sound` feeds the unchanged `verifySolAstCert_sound`, and
`verifySolAstCertX_of_base` shows the new check is the old one for a certificate without
`segCerts`: for call-free functions nothing changes. Compared with `verifyFnCert_sound`, the new
theorem has no `AssumedOracleConsistent` hypothesis (segmented certificates are leaf-free) and one
more, `ExtCallEnvAgrees`. Axioms of every theorem above and of the example's: `propext`,
`Classical.choice`, `Quot.sound`.

**Example** (`Contracts/SolidityImportSmoke/SolAstCert/ExternalCalls.{sol,lean}`, real
`solidity_import`). Certified: `readPrice` (`uint256`), `readLive` (`bool`), `readOwner`
(`address`), `readRatio` (two arguments), `storePrice` (storage write after the call),
`sumPrices` (two calls, checked addition). `readPrice_refines` instantiates the theorem; its
hypotheses show `ExtCallEnvAgrees`. Mutants rejected: wrong selector, swapped arguments, model
without the `bool` range check, SolAST reading the `bool` as `uint256`. Not certified: `setRemote`
(void call: `abi.encode` into memory, a copy loop, `extcodesize`, `yulMemoryCall`,
`revertReturndata`) and `readQuote` (two words: the same encoding, `yulMemoryStaticCall`,
`returndatasize` check, `mload` decoding).

**Model fidelity.** On every case of the table the imported model agrees with solc: the typed
transport passes failure bytes through (`revertWithData returndata`), rejects short data with an
empty revert, and the importer emits the `bool`/`address` validation; for the void path it emits
`extcodesize` and `revertReturndata`. Two divergences, neither reachable in a real transaction:
the typed transport bumps the free-memory pointer without solc's `finalize_allocation` check
(panic `0x41` beyond `2^64`), and the byte-call boundary lets an adversary's committed world replace
the caller's memory and context (`Response.valid` constrains only static calls); the hypothesis
excludes the latter through `PostAgrees.frame`. `{value: v}` on an interface call is rejected by
the importer.

**Existing design, found on the way.** `AssumedExprRefines`/`AssumedStmtRefines` (the obligations
of assumed leaves) quantify over every related state pair. For a leaf whose model slice contains a
byte-call transport they cannot hold: a related model state with `byteCallAdversary = none` exists
(the relation does not mention it) and makes the transport revert without data. A certificate with
such a leaf therefore proves its function only under an unsatisfiable hypothesis. The segment layer
avoids this for typed calls; leaves over transports should move to it.

**Remaining** (ordered by priority):

1. Void high-level calls (`IRegistry(r).set(x)`): a rule for the `abi.encode`-into-memory sequence
   (free-pointer checks, a `forEach` copy loop over a constant count, `extcodesize`, `yulMemoryCall`,
   `revertReturndata`) and the post-call adoption (`PostAgrees`), plus code sizes in the coupling.
2. Multi-word returns and `staticcall` over memory (`yulMemoryStaticCall` + `returndatasize` +
   `mload`), same encoding as 1.
3. Calls inside `if` branches and in modifiers (the segment layer is top-level only), and calls in
   operand positions (the reifier only hoists whole right-hand sides).
4. Other accounts' state in the coupling (see above), then balances for `{value: v}` and
   low-level `call{value: v}("")` (`yulMemoryValueCall`; needs SolAST's `selfBalance` to become
   state, it is in `txEnv`).
5. `delegatecall`, `try`/`catch`, low-level `call` with raw bytes, token-transfer helpers written in
   assembly, the access-control `canCall` assembly `staticcall` (two words), loops (W5).
