# The direct route: Verity model ↔ SolidCore, with a certificate checker

This directory proves that a Verity `CompilationModel` produced by `solidity_import` agrees
with SolidCore's semantics of the same source **directly**: no intermediate SolAST semantics.
It answers one question with evidence: can a certificate checker relate the imported model to
SolidCore's core program with the same automation the two-link route has (generated
certificate + `decide +kernel`), at comparable or lower cost per construct?

**Answer, on the fragment built here: yes.** One function is discharged by
`chkFn st (genFn st body cfn) body cfn = true := by decide +kernel` and `directCert_sound`.
The generator needs no hint. Every direct rule composes over sub-expressions and statement
sequences. For each construct family, the direct rule is smaller than the link-C rule plus the
link-B rule. Part of that gap is generality: link C's checked-arithmetic rule covers every
width and operator; the direct one covers `uint256` addition (§7). The two-link route keeps one
structural advantage: it confines importer changes to link C and lowering changes to link B.
The direct checker absorbs administrative variants on both sides through its views and
search, but both kinds of change land on the same checker (§8).

Contents: 1 statement, 2 derivation from the two links, 3 judgments, 4 rules, 5 certificates,
checker and generator, 6 fragment, 7 sizes, 8 robustness, 9 reuse, 9b–9d later steps (9d:
events, exits, `bool` parameters), 9e external calls (design and obstacles), 9f arithmetic,
`unchecked`, named returns, 9g small tables, folded guards, entry named and captured returns, 10 results, 11 next families, 12 trust.

## 1. The direct statement (`Relations.lean`)

```lean
def StorageAgrees (world : Verity.ContractState) (cs : State) : Prop :=
  ∀ s : Nat, s < 2 ^ 256 → cs.loadSlot s = (world.storageWords (.slot s)).val

structure EnvAgrees (world : Verity.ContractState) (ctx : Context) : Prop where
  sender : ctx.sender = world.sender.val
  value : ctx.value = world.msgValue.val
  self : ctx.self = world.thisAddress.val
  checked : ctx.checked = true

def ResultAgrees (P : Contract) (retTys : List Ty) (oracle : DenoteOracle) (evs : List EventDef)
    (ev0 : List Event) (fr : FrameResult) : Option CallResult → Prop
  | some (.returned cs' vs) => fr.success = true ∧
      ABI.encodeValues? retTys vs = some (fr.data.map UInt8.toNat) ∧ StorageAgrees fr.world cs' ∧
      LogsAgree oracle evs ev0 fr.world.events cs'.events
  | some (.reverted cs' rd) => fr.success = false ∧
      ABI.Contract.encodeRevertData? P rd = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs' ∧ LogsAgree oracle evs ev0 fr.world.events cs'.events
  | none => False

def DirectAgrees oracle fields errors evs body P table cfn world bindings byteCalls immutables ctx
    cs args : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errors byteCalls immutables = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
      (cfn.call? m table ctx cs args)
```

**Logs** (`Relations.lean`, fourth step). `LogsAgree oracle evs ev0 mes ces`: SolidCore's event
series `ces` is its entry series `ev0` followed by one log per model event, in order, each the
same EVM log (`LogAgrees`): `modelLog? oracle evs e = some (ce.topics, ce.dataBytes)`. The model's
`Denote` records an event as its name and raw argument words (the event-less `emit`); its EVM
view `modelLog?` is computed from the model's event declaration `evs` exactly as the compiler
does (`splitEventArgsByParams`/`normalizeEventValue`): topic 0 is the model oracle's Keccak of the
declared signature (as for error selectors), then the indexed words; the data is the non-indexed
words, 32 bytes each, each word cleaned at its declared type. Only value types have a view
(`uintN`, `address`, `bool`); any other parameter type, an undeclared event, or a record with
explicit topics has none and relates to no SolidCore log (fails closed). The Verity event
declaration has no `anonymous` flag, so an anonymous SolidCore event (`topic? = none`) relates to
no model event; the importer rejects anonymous events anyway ("anonymous events are
unsupported"). **Rollback:** on revert `executeBody` returns `beginTransaction world`, whose
`events` is `[]`, and `call?` returns the entry `State` (`FunctionDef.call?_reverted_rolls_back`),
whose series is `ev0`; the conjunct is then `LogsAgree … [] ev0`, which holds
(`logsAgree_nil`): both sides drop the logs of a reverted call. The solc test
`test/SolAstNotices.t.sol` (`test_add_log_and_rollback`) checks the same on the EVM.

`DirectAgrees` is the conclusion of every top-level theorem, whichever route proves it. It
relates success or revert, the exact bytes (SolidCore's ABI encoder on its typed return
values, or on its revert datum), and post-state storage slot by slot. Return types are word
types (`uintN`, `address`, `bool`), declared as SolidCore declares them.

**Explicit TODOs.**
* Logs are related for the contract's own events only; with external calls the series must be
  the canonical EVM log series with emitter addresses (§9e).
* Transient storage: only the two-link derivation needs `TransientClear cs`.
* Dynamic ABI parameters and returns are not related.

**Hypothesis predicates**, each with a satisfiability argument:
* `StorageAgrees`, `EnvAgrees`: relate the two inputs. They are satisfied by taking SolidCore's
  state and context from the Verity world.
* `world.msgValue.val = 0`: the model's dispatcher rejects call value for a nonpayable spec,
  and so does SolidCore (`acceptsValue`).
* `ArgsBound bindings params ws`: each parameter's binding is the argument word, in range of
  its width. It is implied by `DecodedCall` for word parameters, which cleans every scalar.
* `CalldataWords world ws`: the calldata carries the argument words; the importer's entry
  prologue reads them. It is implied by `DecodedCall` for a head-only encoding.
* `MappingKeccakAgrees oracle`: only when a mapping is read. `mappingOracle` satisfies it
  (`mappingOracle_mappingKeccakAgrees`), so it is not vacuous.
* `ErrorAgrees X name widths`: only for the custom errors raised. It is derived from the
  bridge's `ErrorSelectorAgrees` (one Keccak fact per signature, `tooLarge_agrees`).
  `KeccakOracle.selectorAgrees` checks that fact by evaluation for the bridge's oracle.

Eight atomic hypotheses for a mapping getter (`vault_amountOf_direct`: `hS hEnv hV0 hL hb hw
hcd hK`, with `hL` the layout equation); the composed two-link statement had 16.

## 2. The direct statement from the two links (`Derive.lean`)

```lean
theorem direct_of_twoLink … (hVer : verifySolAstCert c model cert = true) (hMem : fc ∈ cert.fnCerts)
    (hFindSol …) (hFindVer …) (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAss …) (hDecoded : DecodedCall fnSpec world bindings) (hRange …) (hArgsEq …)
    (hCallvalue …) (hFn : FnCorr L table m errs fn cfn) (hL : ctx.storageFields = L)
    (hCE : CustomErrorsAgree oracle c errs ctx P) (hMap : m = true → MappingSlotAgrees oracle)
    (hS : StorageAgrees world cs) (hT : TransientClear cs) (hEnv : EnvAgrees world ctx) :
    DirectAgrees oracle (effectiveFields model) model.errors fnSpec.body P table cfn
      world bindings byteCalls immutables ctx cs (argWords.map (fun w => Value.word w.val))
```

The two-link route relates no events, so the derivation concludes `DirectAgreesNL` (the
statement of the previous steps, without the log conjunct; `DirectAgrees.noLogs` shows
`DirectAgrees → DirectAgreesNL`). The SolAST state is constructed
(`mkInitialSolState world immutables`), so it disappears from the statement. Post-state storage comes from link C's `WorldMatchesSolExec` and link B's
`StorageRel`; on revert it comes from the rollback (`executeBody_failure_world`).
`vault_total_direct_twoLink` / `vault_amountOf_direct_twoLink`
(`Examples/VaultTwoLink.lean`) restate the existing composed vault theorems in this form. The
counter has no composed two-link theorem in the repository (the bridge's own counter is a
different contract with no Verity model), so it has only the direct proofs.

## 3. Judgments (`Judgments.lean`)

The model is let-normal: a *prelude* of statements computes the operands, then a pure
expression reads them. So the judgments relate a model pair `(pre, e)` to one SolidCore
expression.

* `DScope`: model bindings linked to SolidCore locals with a width; SolidCore storage pointers;
  model bindings fixed to a constant (an ERC-7201 root).
* `SRel X S d0 d rt`, the direct state relation:
  * storage slot by slot;
  * the linked locals (same word, in range);
  * the pointers;
  * the constants;
  * the transaction environment, fixed from the entry state `d0`;
  * the error table;
  * a non-empty SolidCore scope stack.

  Scratch memory and unlinked model temporaries are unconstrained.
* `ExprOK X S pre e ce bits nr`: from related states, either both sides continue (the prelude
  ends in a related state, the model value is SolidCore's value and lies below `2^bits`, and
  SolidCore's runtime is unchanged), or (unless `nr`, "never reverts") both revert with
  related data.
* `SlotOK`: a model slot computation against a SolidCore pointer path rooted at a pointer local.
  Both resolve to the same slot, with SolidCore's layout at it.
* `StmtOK X S S' ft rv md ms cs` / `StmtListOK` with `OutRel`. Possible outcomes:
  * continue/normal, with the states related in the *output* scope `S'`, allowed only when
    `ft` ("may fall through"), and the SolidCore frames in the shape `Shape (declsOf cs)`:
    same number of frames, no frame gains a name except the head frame, which may gain the
    names the statement declares;
  * stop/returned with the same words, in entry mode (`md = .entry rets`);
  * continue/returned in callee mode (`md = .callee cr`, allowed only when `rv`): SolidCore's
    `return e` inside an internal callee is the model's inlined slice continuing, the words
    being the values of the model expressions `cr`;
  * revert/reverted with related data.
* Scopes now also hold SolidCore locals bound to an environment word (`envs`: `msg.sender`,
  `address(this)`, constants), model constants are environment words, and a pointer link may
  denote the slot held by a model binding (`PtrLink.src`, kept in range by the relation).
  `SRel` relates the context's `sender`/`self` to the entry state.
* `SlotOK X S pre e cp p lay` takes its root from the pointer `p`'s slot in the current state.

## 4. Rules (one lemma each, all for all states)

| family | rule lemmas |
|---|---|
| leaves | `exprOK_lit`, `exprOK_local` (model `localVar`/`param` ↔ SolidCore local) |
| administrative | `exprOK_cleanup` (SolidCore `uintCleanup n` of a value below `2^n`), `exprOK_mask` (model `x & (2^k-1)`), `exprOK_let` (let-bound temporary), `ExprOK.widen` |
| binary operators | `exprOK_binary` + `BinSpec` (`binSpec_lt`, `binSpec_gt`), evaluation-order side condition |
| checked add | `exprOK_checkedAdd` (the model's `t := 0; if (a+b < a) panic(0x11) else t := a+b` against SolidCore's checked `+`) |
| storage | `exprOK_storageField` (top-level `uint256`), `slotOK_root`, `slotOK_member0`, `slotOK_member`, `slotOK_mapping` (scratch-memory Keccak), `exprOK_packedRead` (shift + mask lanes) |
| statements | `stmtListOK_nil/cons/exit`, `stmtOK_skip`, `stmtOK_block`, `stmtOK_selfCleanup` (parameter re-cleanup), `stmtOK_requireCustom`, `stmtOK_ifElse`, `stmtOK_return1`, `stmtOK_setStorage`, `stmtListOK_getter` (ERC-7201 getter prelude) |
| entry | `directAgrees_of_entry`: importer prologue (free-memory pointer, calldata range checks), `call?`, typed returns, `stop` of void functions |
| locals (`LocalRules`) | `stmtOK_varDeclNone`, `stmtOK_declBind` (model `letVar`), `stmtOK_declAlias`, `stmtOK_declEnv`, `stmtOK_assignBind` (model `letVar`/`assignVar`), `stmtOK_assignAliasLocal/Env`; `bool` locals by width (`tyFits`) |
| environment (`LocalRules`) | `exprOK_env`, `exprOK_envLocal`, `exprOK_constEnv` (`msg.sender`, `address(this)`) |
| internal calls (`CallRules`) | `stmtOK_callVoid`, `stmtOK_callOne` (framed call against the model's inlined slice; callee scope from the argument links; caller links survive by a static `stmtListAssignedVars` check), `stmtOK_retCallee`, `stmtOK_retCalleeVar`, `stmtOK_retVoid`, `stmtOK_return1Var` |
| operators (`ArithRules2`) | `binSpec_eq/ne/ge/le`, `exprOK_checkedSub` (Panic 0x11) |
| control (`ControlRules`) | `stmtOK_revertCustom` (`revert E(args)` against the model's `requireError(0, E, args)`) |
| storage writes (`StoreRules`, `CompoundRules`) | `stmtOK_storePath` (whole word through a pointer path), `stmtOK_compoundAdd` (`+=` with the model's slot recomputation checked under key aliases), `exprOK_scalarRead`; mapping keys may be let-bound, environment words, or aliases (`slotOK_mapping` with a key prelude) |
| storage pointers (`PtrRules`) | `stmtOK_aliasDecl`, `stmtOK_aliasFrom`, `stmtOK_aliasAssignPath`, `stmtOK_aliasFromPath`, `stmtOK_aliasAssignSlot`, `stmtOK_retPtr`, `stmtOK_callPtr` (pointer-returning callee, by `return;` or fall-through) |
| callees (`CallRules2`) | `stmtOK_callOneC` (word or `bool` return), `stmtOK_callEnv` (environment-word return), `stmtListOK_mlet` (a model-only `let` of a linked value) |
| operators, casts (`ArithRules3`) | `BitK.spec` (bitwise and, or, xor), `exprOK_castFit`, `exprOK_castMask`, `exprOK_ternaryConst`, `exprOK_immutable` |
| layouts (`Layout`) | `memberSlotN?_sound` (members after nested structs) |
| pure operators (`ArithRules4`) | `ArK.spec`: wrapping `+ - *`, `**` (the model's `exp` builtin), `<<`, `>>`; `exprOK_cleanupWrap` (unchecked narrow cleanup) |
| checked operators (`CheckedRules`) | `exprOK_tail` + `tailOK_mul`, `tailOK_div`, `tailOK_mod`, `tailOK_addN`, `tailOK_exp` |
| modes (`UncheckedRules`) | `stmtOK_unchecked` |
| named returns (`CallRules3`) | `stmtOK_callNamed`; `stmtListOK_mlet` (now: any local holding a word) |

**Evaluation order.** The model runs the left operand's prelude, then the right one's (solc
via-IR). SolidCore evaluates the right operand first (legacy order). `exprOK_binary` and
`exprOK_checkedAdd` require `nl = true ∨ nr = true`: at most one operand can revert. Then
whichever reverts, both sides revert with the same data. They also require that the left
operand's value survives the right operand's prelude (link C's
`exprOnlyEnvAndUnwrittenLocals`). A pair of operands that can both revert is rejected: the
checker has no rule for it, so the certificate fails. "Both can only fail identically" is not
implemented.

## 5. Certificates, checker, generator

* `CertExpr.lean`, `CertStmt.lean`, `CertFn.lean`: certificate trees (`SCert`, `ECert`, `StC`,
  `LC`, `DFnCert`) and the Bool checkers `chkSlot`, `chkExpr`, `chkStmt`, `chkList`, `chkFn`.
  * A certificate carries only what the programs do not determine: prelude split points,
    widths, pointer and local indices, the declared assumptions.
  * The checkers read both programs through partial views (`Views.lean`). Each view has a
    one-line inversion lemma, so no soundness proof case-splits over the two syntaxes'
    constructors.
  * `MV.mexprEq` is a sound Bool equality on operand expressions.
  * Struct-member offsets use the bridge's structural cursor `memberSlot?`. SolidCore's own
    cursor is defined by well-founded recursion and does not reduce in the kernel.
* `CertExprSound.lean`, `CertStmtSound.lean`, `CertFn.lean`: `chkSlot_sound`,
  `chkExpr_sound`, `chkStmt_sound`/`chkList_sound` (mutual), and

```lean
theorem directCert_sound {st : DStatic} {c : DFnCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFn st c body cfn = true)
    {oracle ctx world bindings bc imm cs} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle … ctx …) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle … ctx … st.evs []) e.1 e.2) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx
      cs (ws.map Value.word)
```

(current form; `hImm` is the third step's, `hEv` and the `evs` argument the fourth step's, §9d.)

**Statement change (this step).** `DirectAgrees` is unchanged. `directCert_sound` gains one
hypothesis, `hErr`, needed only by certificates that relate a SolidCore `revert E(args)` (which
looks `E` up in the context's error table): the context's error table is the contract's. It is
satisfied by the contract's own entry context (`Contract.context` sets
`errorDecls := contract.errorDecls`). Every earlier certificate has `reverts = false`, so earlier
results follow with `hErr` discharged by `fun h => absurd h (by decide)` (the Counter and Vault
theorems were updated that way and are otherwise unchanged).

* `Gen.lean`: `genFn st body cfn`, an untrusted generator.
  * It follows SolidCore's structure and consumes the model's statements, validating each
    candidate with the checker and backtracking over split points.
  * It reads the prologue guards, parameter widths, return types, and the mapping and error
    assumptions off the two programs.
  * It is structurally recursive on fuel, so the kernel runs generator and checker together.
  * It uses no SolAST and no hint from the two-link route.

## 6. Fragment

**Covered:**
* literals;
* parameters linked to SolidCore locals, read raw with the prologue's range checks;
* `<`, `>`;
* checked `uint256` `+`;
* let-bound temporaries, double masks, SolidCore cleanups;
* `require(c, E(args))` with linked-atom arguments, `if`/`else`;
* `return` of one word-typed value;
* top-level `uint256` read and write;
* ERC-7201 roots (getter prelude), struct members, nested mappings keyed by
  `uint256`/`address`/`bool`, packed `uintN`/`address` lanes at any byte offset, packed `bool`
  lanes read as `!!(lane)` (SolidCore's canonicalising load coincides with the model's `!!`);
* the importer's entry prologue and the dispatcher's call-value treatment;
* void functions ending in `stop`.

**Not covered yet** (each a missing rule, so the checker fails closed):
* unchecked arithmetic (SolidCore's `Stmt.unchecked` switches `ctx.checked`; the judgments
  would take the context as a parameter of the rule);
* other checked operators (`-`, `*`, narrow widths);
* `==`;
* narrow-parameter re-cleanups (`uintCleanup n` for `n < 256`);
* multi-value returns, `revert E()`, empty `revert`, `assert`;
* storage writes through pointers;
* internal calls other than the getter; loops; events; external calls.

## 7. Sizes (non-blank, non-comment lines; direct = rule lemmas + checker inversion + soundness arm)

| family | direct | link C (model ≈ SolAST) | link B (SolAST ⊑ SolidCore) |
|---|---|---|---|
| checked add | 128 (`uint256` only) | 74 + 52 + 565 (`checkCheckedBinOpGuard_sound`, all widths and operators) + 101 (checker) | 42 (`add_sim`) |
| `<`/`>` and the order condition | 150 (generic `BinSpec` + both comparisons + order) | 50 + 542 (`checkPureBinOpShape_sound`, all pure operators) + 221 (checker) | 26 (`gt_sim`) |
| custom-error `require` | 97 (+ 35 per error for its bytes) | 25 + 49 + 42 + 30 | ≈ 42 (in `stmt_sim`) |
| ERC-7201 root, members, mapping, packed lanes | 448 | 24 + 46 + 56 + 76 + 149 + 120 + 25 (+ `StorageLayout.lean`, 2 990, shared) | `PathSim` 202 + `Prelude` 123 (+ `Core/StorageSteps`, shared) |
| packed `bool` lanes and `!!` | 71 | (`LeafRead.packed`, in the storage rows) | (in `PathSim`) |
| getter prelude | 133 | (absorbed by the reifier's inlining) | `Prelude` (above) |
| top-level field read/write | 121 | 97 + 46 | ≈ 60 (in `atom_sim`, `stmt_sim`) |
| lets, masks, cleanups, leaves | 115 | (`withDeadTempLet`, `cleaned`, `var`, `lit`: ≈ 54 + 32 + 51 + 25) | (`atom_sim` 42) |
| statement structure | 221 | 212 (`verifyStmt_{nil,skip,seq,block,ifStmt,returnSingle}_sound`) | 178 (`stmt_sim`, `stmtList_sim`, `branch_sim`) |
| entry, prologue, returns, `directCert_sound` | 438 | 559 (`CertEntry` 258 + `verifyFnCertCore_sound` 262 + `verifyFnCert_sound` 39) | 607 (`EntrySim`) |
| derivation from the two links | 120 | | |

Total direct development: 3 701 lines (`Direct/*.lean` without examples), of which:
* the generator, ≈ 250;
* the checker definitions and views, ≈ 750;
* soundness and rules, the rest.

**The checked add is a like-for-like comparison** (same operation, `uint256`, compositional
operands): direct 128 against 126 for link C (74 + 52, not counting the shared 565-line guard
library) plus 42 for link B.
**Storage reads:** direct 448 against roughly 500 for link C plus 325 for link B, at equal
generality on the axes exercised (any offset, mappings, nesting); link C's shared
`StorageLayout.lean` is not counted.

**What was harder directly, and why:**
1. **Scratch memory and Keccak.** The model computes mapping slots through scratch memory, so
   the direct rule needs physical-memory read-back (`writePhysicalMemoryWord_outside`) and
   one Keccak predicate exactly equal to SolidCore's (`MappingKeccakAgrees`, `=` not
   `mod 2^256`). The slot is then a SolidCore word with no reduction.
2. **Kernel reducibility.** SolidCore's layout cursor is well-founded and blocked
   `decide +kernel` until the bridge's structural `memberSlot?` was reused.
3. **Order of a do-block with `if`.** `unPackedRead` had to be split into three combinators so
   that the inversion lemmas go through.
4. **Getters with arguments.** SolidCore keeps a storage accessor *with arguments* as an
   internal call (`varDecl` argument temporaries, then `internalCall`), and the model inlines
   it. That is handled by the general internal-call rules.
5. **`2 ^ 256` normalisation.** `simp` normalises `2 ^ 256` to a numeral in goals and not in
   hypotheses (`checkedAddTail_exec`).

None of these was conceptually hard: each cost one helper lemma.

## 8. Robustness

* **Importer changes** (temporary names, let-copies, double masks, prologue shape) are absorbed
  by `letT`, `mask` and the generator's search, as long as the shapes stay in the rule set. A
  new shape fails closed and needs one rule plus its soundness arm.
* **Lowering changes** (extra `skip`/`block`, cleanup towers, `ref`/`header` read modes,
  getter-call idiom) are absorbed by `skip`, `block`, `cleanup` and the getter reader. A change
  to the getter idiom or to a SolidCore construct's evaluation needs a rule change. The step
  lemmas in `Core/` absorb interpreter refactors as they do for link B.
* **Isolation.** The two-link route confines importer churn to link C and lowering churn to
  link B. The direct checker has one rule per pair of shapes, so a change on either side
  touches it. The search generator keeps certificates stable under reordering.

## 9. What was reused as it is

* **Model side (link C):**
  * `Proofs.ControlFlow`: `execStmtList_nil/cons/singleton/append/append_continue/
    append_revertWithData`, `denoteEvalExprList_cons/nil`;
  * `Proofs.ModularCalls`: `stmtListAssignedVars`, `execStmtList_preserves_unwritten_binding`;
  * `CertChecker`/`CertSound`: `exprOnlyEnvAndUnwrittenLocals`,
    `evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals`;
  * `StateBridge`: `wordNormalize_eq_of_lt`, `mkInitialSolState_aligned`;
  * `PhysicalMemory`: `writePhysicalMemoryValue_at`, `writePhysicalMemoryWord_outside`,
    `writePhysicalMemoryWord_coherent`.

  The model's step equations (`ModelSteps.lean`, 113 lines) are new; link C's are stated
  against SolAST evaluation and are not reusable.
* **SolidCore side (bridge `Core/`, unchanged):**
  * `ExprEvals`/`ExprReverts` and their constructors;
  * statement steps (`require`, `if`, `return`, `assign`, `block`, sequencing, fuel
    monotonicity);
  * `call?_of_bodyEvals`;
  * `stmtListEvals_getterPrelude`, `exprEvals_ptrPathRead`, `pathResolves_*`,
    `resolveStoragePathSlot_*`, `loadStorageLayoutAt_packed`;
  * the ABI facts (`encodeRevertData_panic/custom_uint256`, `encodeWord_eq_wordBytes`).
* **Bridge, beyond `Core/`:** `memberSlot?` and `memberSlot?_sound`,
  `loadStorageField_scalarU256`, `storageField?_of_fieldFor`, `storeFieldWord_scalarU256`,
  `encodeValues_words`, `coerceReturnBindings_typed`, `RevertRel`, `ErrorSelectorAgrees`.
  Verity's `SolType` is used as a return-type tag only.
* **New SolidCore facts** (`CoreExtra.lean`, 72 lines): revert propagation through either
  binary operand, `<` on words, a reverting `return`.

## 9b. This step: families and limits

* **Locals.** Declarations with or without initialiser, assignments; links to a model binding, an
  alias, or an environment word; links on a block's declared names are dropped at its end.
  Tuple declarations are not covered.
* **Internal calls.** Non-recursive callees whose parameters are word-typed (`uint256`,
  `address`), void or returning one word (into a target local), arguments that are linked
  locals or environment words, returns in tail position (an early `return` inside a branch of
  the callee is not covered: the model's continuation would have to be empty). Callees taking
  or returning storage pointers are not covered (see §11). Modifiers are covered as SolidCore
  lowers them (blocks around `captureReturn [] (block …)`), except the access-control
  modifier, which needs external calls.
* **Arithmetic.** `==`, `!=`, `<=`, `>=`, checked `-` on words. Not covered: `*`, `/`, `%`,
  bitwise and shifts, narrow-width checked operators, signed, casts and narrowing, `bytesN`,
  enums, ternary, `&&`/`||`, unchecked blocks.
* **Control.** `revert E(args)` with linked-atom arguments and word-typed fields. Not covered:
  string reverts, empty `revert()`, `assert`, multiple and named returns at entry level.
* **Storage writes.** Whole-word members (`scalar uint256` or a full-slot packed member) of
  ERC-7201 structs and mapping entries, `=` and checked `+=`. Not covered: packed lanes (the
  model's read-modify-write with masks against SolidCore's `wordReplaceBitRange`), `delete`,
  `-=` and other compound operators.
* **Events, transient storage.** Not done. `DirectAgrees` relates no logs yet; transient storage
  is still outside `StorageAgrees` (the worklist found no entry point touching it).
* **Evaluation order.** For `$.m[k] = v` and `$.m[k] += v`, both sides follow solc's order (value,
  keys, read, operation, write): SolidCore's `Stmt.assign` and `Expr.assignment` evaluate the
  right-hand side before resolving the l-value, and the imported model computes the value's
  prelude before the slot's. No divergence was found, so no solc test was needed. The binary
  operand order side condition is unchanged (at most one operand may revert).

## 9c. Third step: families, statement changes, limits

SolidCore is pinned at the port's `fba02350` (`lakefile.lean`, `lake-manifest.json`); the
`#guard`-checked literals of the examples are regenerated with that port.

**Storage pointers held by locals (`PtrRules.lean`).**
* Scope: `DScope.refs`, SolidCore locals known to hold *some* storage pointer (a declared
  `T storage x;`, a pointer-typed named return before it is assigned); `SRel.refs` keeps them
  pointer-valued. Pointer links with `src = some m` tie a SolidCore pointer to the model binding
  holding its slot.
* Rules: `stmtOK_aliasDecl` (`storageAlias x t`), `stmtOK_aliasFrom` (copy),
  `stmtOK_aliasAssignPath` (`r = h[i₁]…`, the model's slot prelude checked by `SlotOK` against the
  path `pathOf h is`; indices are literal words or linked locals, `slotOK_atoms` turns the read
  judgment's `PathResolves` into SolidCore's `evalList` of the indices by uniqueness),
  `stmtOK_aliasFromPath` (declaration form), `stmtOK_aliasAssignSlot` (`$.slot := C` against the
  model's `raw := C`), `stmtOK_retPtr` (`return;`), `stmtOK_callPtr` (the call; the callee's
  named return collected by `internalCallFinish` after `return;` *or* a fall-through).
* **Frame shape for abrupt outcomes** (the §11 obstacle): `Mode.calleePtr r m lay`, and for it
  the returned outcome of `OutRel` carries `Shape D rt.locals rt'.locals` and the named return's
  binding. A block keeps it if the block does not declare `r` (`Mode.retFree`, checked by the
  block arm); then the popped head frame cannot bind `r` (`shape_pop`) and the lookup survives
  the pop (`lookup_popScope`). `OutRel.transfer` now takes the inclusion of declared names.
* Not covered: storage-pointer *parameters* of callees (the library-call shape
  `f(S storage self)`), pointer paths with computed (non-atomic) indices.

**Callees.** `stmtOK_callOneC` (one return whose type keeps the word: `uint256`, `address`, and
`bool` at width 1), `stmtOK_callEnv` (a callee returning `msg.sender`, `address(this)` or a
constant, inlined by the model without a binding: the target becomes an environment link).
`stmtListOK_mlet`: a model-only `let t := e` whose value is that of a linked SolidCore local (the
importer evaluates a pure left operand before SolidCore hoists the right operand's call); `t` is
linked to the same local. Not covered: several return values, narrow or `bool` *parameters* that
need a coercion check.

**Judgment changes.** `DScope.refs`; `SRel.refs` and `SRel.imm` (two new fields, preserved by
every rule); `Mode.calleePtr`; `CalleeRet` also carries the immutables frame fact; `declsOf`
counts `storageAliasFromPath` as a declaration. `StmtOK`, `StmtListOK`, `ExprOK` are unchanged in
form.

**Operators and casts (`ArithRules3.lean`).** `BitK.spec` gives a `BinSpec` for `&`, `|`, `^`
(the model's `Uint256.and/or/xor` against EVM `land/lor/xor`), so they compose through
`exprOK_binary` with the operand-order side condition unchanged. `exprOK_castFit` (`uintN(x)` of a
value below `2^n`), `exprOK_castMask` (narrowing against the model's mask), `exprOK_ternaryConst` (a constant condition: folded compile-time constants). Parameter re-cleanups
`x := uintCleanup n x` for any width `n ≥` the link's (`stmtOK_selfCleanup`). Not covered:
checked `*`, `/`, `%`, `**`, narrow checked `+`, shifts, signed types, enums, general ternary,
`&&`/`||`, `unchecked`; the "both operands fail with the same fixed error" order case.

**Struct layouts (`Layout.lean`).** `memberSlotN?`, a structural cursor over nested structs,
proved equal to SolidCore's well-founded one (`memberSlotN?_sound`): members after a nested
struct inside mapping values.

**Immutables.** `DCtx.imm0` (SolidCore's immutables at entry), `DCtx.imms` (the immutables read,
with widths), `SRel.imm` (immutables unchanged, the frame fact, plus `ImmOK` for each declared
one), `exprOK_immutable`.

**Statement change.** `DirectAgrees` is unchanged. `directCert_sound` gains
`hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2`: SolidCore's immutable field keeps
the word, and the entry state holds the model's value (`imm n`) below the declared width. It is
satisfied by building SolidCore's immutables from the model's. A certificate reading no immutable
has `imms = []`, and the earlier results follow with `nofun` (hand certificates) or
`forall_mem_of_isEmpty (by decide +kernel)` (generated ones); the Counter, Vault and Ledger
theorems were updated that way and are otherwise unchanged.

**Generator.** Candidates are thunks tried lazily; a binary operator's prelude is split after the
model's last binding of the left operand (the importer's let-normal form); literal widths are
minimal; pointer-return and environment-return callee modes report what the callee returned
(`GR`).

**Packed writes (`PackedStore.lean`).** `stmtOK_storePacked`: `$.m.x = v` for a `uintN` lane at
byte offset `o` (`b` bytes) against the model's `old := raw[slot];
raw[slot] := (old & laneClear) | shl(8o, v & (2^(8b) - 1))` (no shift at `o = 0`). `replace_bits`
(bit-level, by `testBit`) shows the model's word is `wordReplaceBitRange (8o) (8b) old v`,
SolidCore's. Value, then slot, then read and write: solc's order, as for whole words.

**Entry prologue without the free-memory pointer.** For a function that uses no memory the
importer emits the parameter range guards without `mstore(64, 128)`; `DFnCert.fmp` (default
`true`, so earlier certificates are unchanged) selects that prologue (`prologueOf g fmp`,
`execGuards`).

**Checker cost.** The certificate can be emitted by `#eval` (`DFnCert` has `Repr`) and only
`chkFn` left to `decide +kernel`; the checker now uses `asgL` (`Assigned.lean`), a structural
equivalent of `stmtListAssignedVars` (well-founded, reduced through `Acc.rec`), with `asgL_eq`.
In practice, the generator's search was not the dominant cost: string-literal
equality in the kernel dominates lookups by name (the entry function and
SolidCore's internal-function table). See §9g and §11.

**Not done in this step** (each fails closed): events (no log relation in `DirectAgrees`),
`delete`, packed `bool`/`address` lanes on the write side, compound operators other than `+=`,
string/empty `revert`, `require` with a message, `assert`. The ledger's `send` (event) is still not
certified; `setEpoch` (packed write) is.

## 9d. Fourth step: events, exits, `bool` callee parameters

**Statement change.** Before (third step):

```lean
ResultAgrees P retTys fr r          -- status, bytes, storage
DirectAgrees oracle fields errors body P table cfn world bindings byteCalls immutables ctx cs args
directCert_sound … (hS hEnv hV0 hL hArgs hCd hK hE hErr hImm)
```

After:

```lean
ResultAgrees P retTys oracle evs ev0 fr r    -- status, bytes, storage, logs (LogsAgree)
DirectAgrees oracle fields errors evs body P table cfn world bindings byteCalls immutables ctx cs args
directCert_sound … (hS hEnv hV0 hL hArgs hCd hK hE hErr hImm hEv)
```

* `evs` is the model's event declarations (`model.events`); SolidCore's entry series is
  `cs.events`.
* `hEv : ∀ e ∈ c.assume.events, EventOK X e.1 e.2`: for each event the certificate emits, at
  argument words of the declared widths, SolidCore's `Runtime.emitEvent` succeeds and appends a
  log equal to the EVM view of the model's record. It is discharged per event by
  `eventOK_of_decl` from (i) the context's event table being the contract's
  (`ctx.eventDecls = P.eventDecls`, which `Contract.context` sets), (ii) the two declarations
  agreeing position by position (`evFieldsBits`, decided by the kernel) and (iii) the Keccak fact
  of the model's signature (`EventTopicAgrees oracle sig topic`, like `ErrorSelectorAgrees`;
  `#guard`-checked for the real Keccak oracle in `Examples/Ledger.lean`). A certificate emitting
  no event has `events = []` and `hEv` is `nofun` / `forall_mem_of_isEmpty (by decide +kernel)`.
* **Old results follow.** `DirectAgrees.noLogs : DirectAgrees … → DirectAgreesNL …` where
  `DirectAgreesNL` is the third step's statement verbatim. Every earlier example theorem
  (Counter, Vault, Ledger `mint`, Registry) was re-proved against the new statement by adding the
  `evs` argument and discharging `hEv` as above; nothing else changed. The two-link derivation
  (`direct_of_twoLink`) concludes `DirectAgreesNL`, because neither link relates events.

**Judgment changes.** `DCtx.evs`/`DCtx.ev0`; `SRel.logs : LogsRel X d rt` (the model's events
so far against SolidCore's series after `ev0`); `CalleeRet` and the entry `stop` outcome of
`OutRel` carry `LogsRel`. Every rule threads the field: model statements other than `emit` keep
`world.events`, SolidCore statements other than `emitEvent` keep `state.events`
(`events_storeSlot`, `events_storeFieldWord`, `LogsRel.congr`). The entry relation starts with
`[]` against `ev0` (`initial_sRel`).

**Event rule** (`EventRules.lean`, `CoreEvents.lean`, `EventEncoding.lean`).
* `stmtOK_emit`: model `pre ++ [emit E es]` against SolidCore `emitEvent E ces`, from
  `ExprsOK X S pre es ces bits` (each argument never reverts, its value survives the later
  arguments' preludes, SolidCore evaluates it without effect) and `EventOK X E bits`.
* **Evaluation order.** SolidCore evaluates the indexed arguments in reverse source order, then
  the others (solc's legacy schedule, `emitSched`), and restores the positional order; the model
  evaluates left to right (via-IR). The rule applies the existing side condition in its
  strongest form: no argument may revert, so at most one effectful argument holds trivially and
  the two schedules are indistinguishable (`exprListEvals_select`, `emit_restore`). An argument
  that can revert makes the rule inapplicable (fails closed).
* `eventOK_of_decl`: both sides split the words alike (`encode_split`: indexed words become
  topics through `abiEventTopic?`, the others data words through `abiEncodeValues?`; the model's
  `splitLog?`), words are 32 bytes on both sides (`wordToBytesBE_eq_wordBytes`,
  `bytesToWordBE_wordToBytesBE`). Value types only: `uint256`, `uint8`, `uint16`, `uintN`,
  `address`, `bool` (SolidCore lowers narrow `uintN` fields to `uint256`). Dynamic-typed
  parameters (`string`, `bytes`, arrays), `bytesN`, signed types: `evParamBits` is `none`, so the
  hypothesis cannot be discharged and the certificate cannot be used: rejected, not
  mis-certified.

**Exits** (`ExitRules.lean`).
* `stmtOK_revertEmpty`: `revert()` (SolidCore `revertError none`) against the model's
  `revertEmpty`: no bytes on either side.
* `stmtOK_revertString`: `revert("msg")` (`revertError (some msg)`) against the model's
  `require(0, msg)`; `stmtOK_requireString`: `require(c, "msg")` (`requireStmt c (some msg)`)
  against the model's `require(c, msg)`. `revertAgrees_error`: for **every** message, the model's
  `errorStringBytes msg` is SolidCore's ABI encoding of `Error(string)` (selector, offset 32,
  length, the UTF-8 bytes, zero padding), proved once (`byteArray_toList`, `encodeWord_wordBytes`
  for every natural number).
* `stmtOK_assert`: `assert(c)` (`assertStmt c`) against the model's
  `if c {} else { panic(1) }`: `Panic(0x01)` on both sides.

**Callee parameters** (`CallRules.lean`). `CallOK.params` is now `ParamSrcs G.params srcs`: a
word type, or `bool` from a source known to hold 0 or 1 (a link of width at most 1, or the
constant 0/1). SolidCore's `bool` coercion keeps the word (`coerce_fit`), so the callee frame is
unchanged (`bindArgsRef_fit`). Custom-error arguments may be literal words (`argLinks`), and the
generator links literal argument temporaries (`T _ic_arg = 0;`) as constants.

**Also new:** `errorAgrees_uint256s` (`ErrorLemmas.lean`): `ErrorAgrees` for a custom error with
`n` `uint256` fields from the two declarations and the selector's Keccak fact.

**Fidelity** (`test/SolAstNotices.t.sol`, solc 0.8.35, via-IR and legacy, 7 tests, all pass):
the logs (topic 0, indexed address and `uint8` topics, `bool` and `uint64` data words), the log
rollback on a `Panic(0x11)`, empty `revert()`, `Error(string)` byte layout, `Panic(0x01)`. No
disagreement between the model, SolidCore and solc was found. The importer rejects anonymous
events.

**Mutants** (`Examples/Notices.lean`, all `= false` by `decide +kernel`): the two event topics
swapped; another event emitted; a topic declared as data (`evFieldsBits … = none`); the event
emitted before the storage write; another `require` message; `assert` with `Panic(0x11)`;
`Error("")` for an empty revert; the event dropped (`emitEvent = false`). The mutant "event
emitted before a write that can revert" is rejected by structure: it is observationally
equivalent at the end of the transaction (on revert both sides drop the log), so the checker's
rejection is conservative, not a semantic difference.

**Generator.** `genArgs` splits event argument preludes after the model's last binding of each
argument; candidates for `emitEvent`, `revertError`, `requireStmt`, `assertStmt`; the events of
a body are read off the model (`emittedEvents`, declared widths); a void function that always
exits has no trailing `stop` (`void` now checks for it).

## 9e. External calls: design, and what blocks the direct route today

### What the two sides do

**SolidCore** lowers a high-level interface call to one statement,
`tryExternalCall kind target calldata value gas? gasFirst checkCode returns cleanups successBody
[]` (no catch clauses), inside the usual hoist block:

* it evaluates the target, the options, then the calldata expression
  (`encode withSelector sel [] tys args`), all pure;
* `checkCode` (calls without return values): `envAccountHasCode` false → empty revert;
* `emitLowLevelCall` emits **one request node** `Query.external (snapshotWorld ctx state)
  (.call request)` of the interaction tree, carrying the request (kind, target, calldata,
  value, gas) and an `OpenWorld` snapshot (every account's storage, transient storage, balance,
  nonce, code; the log series, with emitter addresses);
* on the answer it **adopts the post-world wholesale** (`adoptWorld`: self storage, transient,
  balance, nonce replaced; the world kept as `envWorld?`; the log series becomes
  `adoptedLogPrefix`, own events continue in `state.events`);
* failure → the caller reverts with exactly the returned bytes; success → `abiDecodeValuesExcept?`
  with length and range checks (empty revert on failure), then the success body binds the
  decoded values.

`FunctionDef.call?` folds the tree with the **empty** responder (`SolI.runWith []`): any request
ends in `none`, so today `DirectAgrees` is false for every function that makes a call.

**The model** (`solidity_import`): a `view` call returning one word is one statement
`ecm solidityStaticUint256 [target]` (byte transport `staticUint256`): it writes selector and
arguments to memory at the free pointer, builds a `ByteExternalCall.Request` (kind, caller,
`target % 2^160`, value, calldata bytes, the configured gas), asks the adversary
`DenoteState.byteCallAdversary` (`respond : Request → ContractState → Response`), passes failure
bytes through (`revertWithData`), rejects short data with an empty revert, and binds the first
word. A missing adversary is an instrumentation error (`executeBody` returns `.error`). A call
without return data is lowered to an `abi.encode` into memory, a copy loop (`forEach`),
`extcodesize` + empty revert, `yulMemoryCall`, `revertReturndata` (CERT_DESIGN §10.7).

### The statement

```lean
/-- SolidCore's environment: answers every query (it may depend on the whole sent world,
    which records the history of the transaction: storage of every account, logs). -/
abbrev Answerer := (q : Query) → Answer q
def runAns (ans : Answerer) : SolI α → Except SolidityFailure α     -- structural fold

def DirectAgreesE … (world bindings gas imm ctx cs args) : Prop :=
  ∀ (A : ByteExternalCall.Adversary ContractState StorageKey) (ans : Answerer),
    EnvCorr A ans →
    ∃ fr, executeBody … ⟨some A, some gas⟩ … = .ok fr ∧ ∃ n, ∀ m ≥ n,
      ∃ tree r, cfn.call m table ctx cs args = some tree ∧ runAns ans tree = .ok r ∧
        ResultAgreesE … fr r ∧ requestsOf fr = transcript ans tree
```

* **Direction.** A correspondence relation, quantified on both sides (`∀ A ans, EnvCorr A ans →
  …`), plus two coverage lemmas: (i) every *faithful* SolidCore environment (a static call
  answers the sent world; every answer is a function of the sent world and the request, which
  for the EVM is no restriction since the world records every account) has a corresponding
  model adversary (`∀ ans, Faithful ans → ∃ A, EnvCorr A ans`), so a property proved of the
  model for all adversaries holds of the Solidity semantics for every environment; (ii) the
  converse (`∀ A, ∃ ans, EnvCorr A ans`) shows the model is not more permissive. (i) is what a
  user of the model needs; (ii) is what makes "the same calls" two-sided.
* **Requests compared exactly**: `requestsOf fr` (the model world's call journal, or the
  adversary's request log) equals SolidCore's transcript projected to
  (target, calldata bytes, value, kind); gas is excluded (solc forwards `gas()`).
* **`EnvCorr A ans`**: for every model world `w` and `OpenWorld` `ow` with `WorldRel w ow`, and
  every request `req` with its SolidCore image `req'`: `A.accepts req w`; `A.respond req w` and
  `ans (.external ow (.call req'))` agree on success, on the returned or revert bytes (an
  exceptional halt is a failure with empty bytes), and the committed world and the answered
  post-world are `WorldRel`-related again (a static call: both unchanged).
* **Reentrancy, in the general form.** After a call the caller's storage, transient storage,
  balance and log series are whatever the environment answered, on both sides; `SRel` is
  re-established from `EnvCorr` (the post-worlds are related), never preserved across the call.
  No "callee does not re-enter" hypothesis is needed. A user who wants one states it about `ans`
  (post-world self storage = sent self storage) as a separate, visible hypothesis.
* **Non-vacuity**: an echo environment (`ans` answers success, returns the bytes `ret`, and the
  sent world; `A` the same with `commit = before`) satisfies `EnvCorr` for any `ret`; a
  reverting one too. Both are constructive witnesses.

### What blocks building it on the direct route (the precise obstacles)

1. **The judgments are request-free.** `StmtEvals table ctx rt s r := ∃ n, Stmt.eval n … = pure r`
   (bridge `Core/StmtSteps.lean`): the SolidCore tree must be a pure leaf. Every `StmtOK`/
   `StmtListOK`/`OutRel` statement, all composition lemmas (`stmtListEvals_cons_normal`,
   `stmtEvals_block`, `stmtEvals_ifElse_*`, `stmtEvals_internalCall`, `stmtEvals_captureReturn`)
   and `call?_of_bodyEvals` are stated for pure trees, and fuel monotonicity
   (`Stmt.eval_fuel_mono`) needs `NoFuelStop` for **every** answer, which a judgment that knows
   only one answerer's path cannot provide. Needed: `StmtEvalsA ans … r := ∃ n, ∀ m ≥ n,
   runAns ans (Stmt.eval m …) = .ok r` (fuel stability built in, as `ExprEvals` already does),
   the fold law `runAns ans (t >>= k) = (runAns ans t) >>= (runAns ans ∘ k)` (structural, since
   the answerer is a function of the query), a lifting lemma `StmtEvals → StmtEvalsA ans` for
   every `ans`, and answerer-relative versions of the ten composition lemmas above. Expressions
   stay pure: in SolidCore's lowering high-level calls are statements, so `ExprOK` and every
   expression rule are unaffected. The leaf statement rules (about fifty) produce pure
   `StmtEvals` and lift; only the container rules (list cons/exit, block, `if`, the four call
   rules, getter and `mlet` lists) need new proofs. This is mechanical but touches every
   container rule and the entry theorem.
2. **No world relation exists between the two environments' inputs.** `SRel` relates the
   caller's storage, its own logs, locals and the transaction environment. The adversary sees the
   whole `ContractState` (all accounts' `storageWords`, `accountWorld` balances, code, nonces,
   transient storage, physical memory, the call journal); the answerer sees `snapshotWorld`
   (every account from `envWorld?` or the context seeds, the canonical log series). `EnvCorr`
   needs `WorldRel w ow` relating all of it, and `SRel` must carry it so that it holds at the
   call: other accounts' storage (`.contractSlot` keys) against `OpenWorld.accounts`, balances,
   codes and nonces, transient storage (today outside `StorageAgrees`), and the log series. Both
   semantics leave the non-self parts unchanged between calls (model statements touch
   `.slot` storage and memory only; SolidCore statements touch the self account only), so the
   frame lemmas are `rfl`-level, but the entry hypothesis grows (the seeds of `Context` against
   the model world's other accounts) and `snapshotWorld` (with its `worldMutatedSinceAdoption`
   case split and `canonicalLogEntries`) needs an equation per case. A weaker `WorldRel` (self
   storage only) is sound but makes `EnvCorr` restrict the environments to ones that ignore the
   rest of the world — exactly the restriction (b) of CERT_DESIGN §10.6, which pushes an
   assumption into the trust base; the requirement here forbids that.
3. **Logs across a call.** SolidCore keeps the callee's logs in `adoptedLogPrefix` (with emitter
   addresses) and its own in `state.events`; the model's adversary replaces `world.events`
   wholesale, and `Verity.Event` has **no emitter address**. `LogsAgree` (own events after the
   entry series) is therefore not invariant across a call, and the canonical series cannot be
   stated on the model side without an address field in `Verity.Event` (a model change, outside
   this lane) or a hypothesis that callee logs are not compared (a restriction that would have to
   be visible in the theorem). Recommended: add the emitter address to the model's event record
   and state `LogsAgree` on the canonical EVM series `(address, topics, data)`.
4. **Model-side call invariants.** The typed transport writes the calldata at the free-memory
   pointer and bumps it without solc's `finalize_allocation` check; exact calldata bytes need the
   pointer below `2^256 - 64·(args+1)` at each call, which a state relation can only carry with a
   bound on the number of calls (CERT_DESIGN §10.7 used `128 ≤ fmp ≤ 128 + 2^16·k` with `k` the
   calls made so far). In the direct relation this is a new `SRel` field (the pointer and a call
   counter, both model-only), established by the prologue's `mstore(64, 128)`.
5. **Calls without return data** are lowered by the importer through `abi.encode` into memory
   and a `forEach` copy loop, and the access-manager modifier's authority call (SolidCore's
   `staticcallBoolUint32` idiom expansion: `staticcall(data)` with `bytes memory` data, then
   `abi.decode(bytes.concat(ret, new bytes(64)), (uint256, uint256))`) is dynamic-data code on
   the SolidCore side. Both need the loop and dynamic-memory families first; the access-control
   modifier (task (c)) is therefore blocked twice (calls and dynamic data).

### What was built toward it (`Relations.lean`, `Entry.lean`, `CertFn.lean`)

* `Answerer` (an answer to every query), `runAns ans` (the structural fold of an interaction tree
  against it), `runAns_bind` (the fold commutes with the monad's bind: the law every
  answerer-relative composition lemma of obstacle 1 rests on), `callAns` (SolidCore's call under
  an environment).
* `DirectAgreesT`: the direct statement with a **request-free** SolidCore call (for all large
  fuel the call tree is a leaf whose result agrees). `DirectAgreesT.direct` gives
  `DirectAgrees`; `DirectAgreesT.env` gives `DirectAgreesEnv`, the statement **under every
  SolidCore environment** (`∀ ans, … ResultAgrees … (callAns m ans …)`).
* `directCert_soundT` (same hypotheses as `directCert_sound`, which is now its corollary) and
  `directCert_sound_env`: every certified function makes no external request, so its agreement
  holds whatever the environment answers. This is the call-free base case of `DirectAgreesE`:
  the environment correspondence is not needed when no request is made.
* Also the parts that do not depend on the answerer: the log relation and its threading through
  every rule (where obstacle 3's canonical series will land), the exits a callee's failure passes
  through.

The order of the remaining work: (1) `StmtEvalsA` with the lifting lemma (pure → every answerer)
and the container rules over it; (2) `DirectAgreesE`/`directCert_soundE`, with the call-free case
above; (3) `WorldRel` with the other-account and transient channels, and the emitter address in
the model's events; (4) the typed static call rule (`tryExternalCall staticcall` with one return
word against `ecm solidityStaticUint256`), reusing CERT_DESIGN §10.7's
`CallBytes.transport_calldata` and `copied_word_eq_abiWordAt` on the model side; (5) `bool`/
`address` range checks of the decoder; (6) calls without return data (needs the copy-loop rule);
(7) the modifier (needs dynamic data).

**Not covered and listed as next work:** `{value: v}` calls (the importer rejects them on
interface calls), `try`/`catch` (SolidCore's catch clauses, `TryCatchClause.findMatch?`), low-level
`call` with arbitrary bytes and the returndata buffer (`returnDataSizeTo`, `returnDataTo`),
`delegatecall`, `this.f()` self-dispatch (`selfDispatchCall`'s closed-world hook), contract
creation.

## 9f. Arithmetic, `unchecked`, callees with a named return

**Motivation.** The model emits pure EVM `exp` (`10 ** e`) under the reserved builtin
`Expr.externalCall builtinExpName [b, e]`, and SolidCore's lowering has no external-call request
node for it. Supporting unchecked arithmetic, checked `*`/`/`/`%`/`**`, narrow checked `+`/`-`,
shifts, and callees with named returns closes this arithmetic fragment cleanly.

**Statement.** Unchanged (`DirectAgrees`, §1). `directCert_sound` keeps its hypotheses; no new
assumption: the operators are total functions on both sides and their agreement is proved for
all operands.

**Checked mode.** `DStatic.checked` records SolidCore's arithmetic mode where a certificate is
checked; `Conforms.checked` is now `X.ctx.checked = st.checked` (it was `= true`). `chkFn` checks
the body with `{ st with checked := true }`, so entry soundness is unchanged
(`EnvAgrees.checked`). The rules that need checked mode (checked `+`/`-`, the checked tails, the
four call rules, `+=`) test `st.checked`; the wrapping operators and `cleanupWrap` test
`!st.checked`.

* `stmtOK_unchecked`: `Stmt.unchecked body` (SolidCore runs `body` with `checked := false`)
  against the model slice, from the body's judgment in `X.unchk` (the same context in unchecked
  mode). The state relation, outcomes and every declared assumption transfer unchanged
  (`SRel.unchk`, `OutRel.ofUnchk`, `Conforms.unchk`: none depends on the mode). The checker
  re-checks the body with `{ st with checked := false }`; the soundness proof is a mutual
  recursion whose context varies. Internal calls inside `unchecked` are rejected (SolidCore
  runs callees checked again; the call rules require a checked caller).

**Pure operators** (`ArK`, one `BinSpec` each, composed by `exprOK_binary`, so the
evaluation-order side condition is the same as for comparisons):

| operator | model | SolidCore | mode | width |
|---|---|---|---|---|
| `uadd`, `usub`, `umul` | `Uint256` ring operations | `addWord`/`subWord`/`mulWord` | unchecked | 256 |
| `uexp` | `externalCall builtinExpName [b, e]` (`powEff`) | `natPowMod` (`natPowMod_eq`) | unchecked | 256 |
| `shl`, `shr` | `shl(s, v)`, `shr(s, v)` | EVM `SHL`/`SHR` (`shlWord_eq`, `shrWord_eq`) | any | 256 / the value's |

Shifts by 256 or more give zero on both sides (proved for all amounts). `exprOK_cleanupWrap`:
SolidCore's unchecked `uintCleanup n` (truncation) against the model's mask `x & (2^n - 1)`
(narrow wrapping results, e.g. `uint8` `+` in `unchecked`).

**Checked operators** (`CheckedRules`). The importer computes a checked operation as the
operands' preludes then a two-statement *tail* `t := 0; if guard then panic(code) else
t := op(a, b)`. `TailOK` relates a tail to SolidCore's node on operand values; `exprOK_tail`
composes it with the operands (same order condition); `tailOK_guard` builds `TailOK` from the
model's execution and SolidCore's two outcomes. Tails:

* `mulTail` (`a == 0 || (a*b)/a == b`, `mul_guard_iff`): checked `*`, `Panic(0x11)`;
* `divTail .div` / `.mod` (`b == 0`): `/`, `%`, `Panic(0x12)` in either mode;
* `addNTail n` (`2^n - 1 < a + b`): narrow checked `+`; SolidCore adds at 256 bits (no overflow
  below `2^n`) and its checked `uintCleanup n` raises `Panic(0x11)`;
* `expTail K` (`K < e`) for a literal base `B`: checked `B ** e` with `ExpBound B K` (`B^K <
  2^256 ≤ B^(K+1)`, decided by the kernel), against `checkedExp` (`natPowCapped_eq`). solc types
  `10 ** e` at `uint256` for a narrow exponent; the model's bound for base 10 is 77.

Narrow checked `-` needs no new tail: SolidCore's word `-` underflows exactly when the narrow
one does (the existing checked-sub rule, then the masks). Both-operands-revert (the "same fixed
error" case of the order condition) is handled separately in `VscExt.MulP`.

**Named returns** (`CallRules3`). `returns (uint256 value)` with a fall-through: SolidCore binds
`value` to `0` in the callee frame and collects it at the end; the importer writes
`value := 0` and inlines the body. `stmtOK_callNamed` checks the body in `calleeScopeN` (the
parameters, and `value` holding the constant 0), requires the scope after the body to link
`value` to the model binding `m`, and finishes with `finish_normal_one` (a `return e;` inside
the body is handled as in `stmtOK_callOne`). The model's `value := 0` is consumed by
`stmtListOK_mlet`, now stated for any SolidCore local holding a word (`S.holdsWord`). Narrow
callee parameters needed nothing new: SolidCore types them `uint256` and re-cleans them
(`stmtOK_selfCleanup`), the argument link carries the width.

**Views and generator.** `arM?` (the model's pure operators), `unMulTail`/`unDivTail`/
`unModTail`/`unAddNTail`/`unExpTail` (the tails; repeated operands compared with `tEq`, an
equality on the operand fragment), `TK.node?` (SolidCore's node). The generator tries the new
candidates after the old ones; for a call it tries the named-return rule only when the model
initialises the named return (`value := 0`), and for a model `let` with no SolidCore
counterpart it tries environment locals only of the same name: both filters only prune the
untrusted search.

**Limits.** Signed arithmetic, `addmod`/`mulmod` (the model emulates `mulmod` by a 256-step
loop), checked `**` with a variable base, narrow checked `*`, calls inside `unchecked`, `bool`
named returns, several return values.

## 9g. Small function tables, guards folded into `ite`, named and captured returns

SolidCore is pinned at `cadda8a4` (`lfg/verity`). The
only bridge change needed: a storage write now materialises its value with a fuel that also
counts `abiLazy` wrappers (`storageMaterializedValue_word`: a word is stored as it is). Every
earlier example and `#guard`-checked literal is unchanged and green.

**Checking cost (`SubTable.lean`).** Profiling showed that the kernel compares a
string literal byte by byte through its UTF-8 encoding (`String.ofList` → `List.utf8Encode`),
so repeated lookups of library helpers in a large function table dominate check time. The checker now
looks callees up in an optional small table, `DStatic.sub` (`DStatic.lk`), and soundness needs
only that every successful lookup in it is the full table's (`SubTable`, carried by
`Conforms.sub`):

```lean
def SubTable (t T : FunctionTable) : Prop := ∀ g G, t.lookup? g = some G → T.lookup? g = some G
def DStatic.SubOK (st : DStatic) : Prop := ∀ t, st.sub = some t → SubTable t st.table
theorem subTable_subOf (h : ∀ i ∈ is, LookupAtB T i = true) : SubTable (subOf T is) T
```

`subOf T is` takes the entries at indices `is`; `LookupAtB T i` (the entry at `i` is the first
with its name) is one scan of the full table, decided once per callee and reusable by every entry
point that calls it. **Statement change:** `directCert_sound`, `directCert_soundT` and
`directCert_sound_env` gain a last hypothesis `hSub : st.SubOK` with the default
`by exact DStatic.SubOK.of_none rfl`, so every earlier call site (`sub = none`) is unchanged and
the earlier theorems follow verbatim.

**A guard folded into the model's `ite` (`IteMerge.lean`).** `if (v > max) revert E(…); return
uint32(v);` lowers in SolidCore to `ifElse c (block [revert …]) skip` followed by the rest of the
list; the importer inlines it as `t := 0; ite c [requireError …; t := 0] [… t := v & mask]` and
continues after the `ite`. `stmtListOK_iteMerge` relates SolidCore `ifElse cc ct skip :: rest` to
the model's `pc ++ ds ++ ite ec mt me :: post`: the condition (prelude `pc`), literal `let`s `ds`
of fresh names the condition does not read (`SRel.deadLets`), `ct` against a prefix of `mt` that
neither falls through nor returns (`StmtOK.deadSuffix`: the rest of `mt` and `post` are dead), and
`rest` against `me ++ post` (the model's `ite` keeps no scope, `execStmtList_ite_cons`). The
operand-order condition is untouched (the condition is one expression judgment). `exprOK_asg`: a
temporary rebound by `assignVar` (the merged branch's result). The generator records a callee's
returned word at the narrowest width the checker accepts, so the caller keeps the 32-bit range of
a narrowing cast (`narrowWidths`).

**Named returns at entry (`NamedEntry.lean`), captured returns (`CaptureRules.lean`).**
`f() returns (T r) { r = …; }`: SolidCore binds `r` to its default, runs the body to a normal end
and collects `r` (`callBodyResult_named`); the model ends with `return r`. `chkFnN` checks the
body in `namedScope` (the parameters, and every named return holding the constant `0`, from the
entry frame: `lookup_default`), and at a normal end requires the scope to link each named return
to the model's returned expression (`namedLinksB`: a linked binding, or a literal held by the
return local). `directCert_soundN` concludes the same `DirectAgrees` as `directCert_sound`, from
the same hypotheses. `stmtOK_captureLit`: a modifier around `return k;` lowers to
`captureReturn [r] (block [return k])`, which assigns `r := k` and falls through; the model has no
statement for it.

**Example** (`Contracts/SolidityImportSmoke/SolAstCert/Guarded.sol`, `Examples/Guarded.lean`):
`narrow`, `narrowPlus` (the library cast), `named`, `captured` (a modifier with a parameter around
`return 7`): 4 generated certificates (21 s for the file, mutants included), end-to-end
`guarded_narrow_direct` (assumed: the error table is the contract's and the selector's Keccak fact,
`ErrorAgrees`) and `guarded_named_direct` (no assumption beyond the related inputs). Mutants
rejected: the guard bound `2^32 - 2`; the guard without its revert; the named return replaced by
`0`; the captured `7` returned as `8`.

**Fidelity** (`test/SolAstGuarded.t.sol`, solc 0.8.35, via-IR and legacy, 3 tests, all pass): the
cast returns its argument below `2^32` and reverts from `2^32` with `Overflowed(32, x)` (bytes
checked literally), a named return, a captured return and the modifier's `TooLarge(x)`.

**Limits.** `bytesN` return types are outside the entry relation (`isWordTy`): SolidCore encodes
`fixedBytes N` of a right-aligned word left-aligned (`wordToBytesBE N v ++ 0…`), the model returns
the left-aligned word; for `bytes32` both are `wordBytes v`, for `bytes4` one shift lemma is
missing. Storage-pointer callee parameters (`ArgSrc` has no pointer case), callees with several
return values, top-level `bool` state reads, `&&`/`||`, signed types: not built in this step.

## 9h. Additional scalar and storage rules (enums, `bytesN`, pointer params, `bytes32` keys, multi-returns, error preludes)

Five groups of small, self-contained rules extend the non-dynamic, non-loop fragment:

* **Enums, key chains, fixed-array layouts, dead model `let`s (`EnumRules.lean`, `Layout.lean`,
  `CertExpr.lean`, `CertStmt.lean`, `NamedEntry.lean`)**: `exprOK_enumFit` (`ECert.enumFit`)
  relates `Expr.enumFromUInt` and enum constants; `KCert.chain` / `KOp` peel arbitrary
  administrative sequences (`cleanup`, `castFit`, `mask`, `letT`) on mapping keys; `Layout.lean`
  tracks fixed-size array struct fields; `LC.dlet` skips pure dead model `letVar` bindings
  (e.g. zero-initialised named returns before `storageAliasAssignSlot`, getter preludes, or
  top-level `skip`); `NamedEntry.lean` accepts address-masked named returns.
* **`bytesN` returns (`FixedBytesRules.lean`, `CaptureRules.lean`, `NamedEntry.lean`)**:
  `Mode.entry` carries `(bits, shift)` pairs (`retSpec`), relating SolidCore's right-aligned
  `Value.fixedBytes n v` (`wordToBytesBE n v ++ 0…`) to the model's left-aligned `v * 2 ^ (8 * (32 - n))`
  via ABI output bytes (`stmtOK_ret1FB`, `stmtOK_captureLitFB`, `DScope.fb`).
* **Storage-pointer callee parameters and struct-member aliasing (`PtrArgRules.lean`,
  `CallRules.lean`, `StorageRules.lean`)**: `ArgSrc.ptr` passes a linked storage pointer
  (`Value.storageSlotRef`) into an internal library helper; `stmtOK_aliasMember` (`StC.aliasMember`)
  handles zero-cost struct-member pointer projection `T storage x = h[k]` with no model statement.
* **`bytes32`-keyed mappings, multi-value entry returns, env-word cleanups (`FB32Rules.lean`)**:
  `LocalLink.fb32` tags `bytes32`-typed locals (`stmtOK_declBindFB32`, `ArgSrc.paramOK` for
  `Ty.fixedBytes 32`, `slotOK_mappingFB32` / `SCert.mappingFB32` for `bytes32`-keyed mappings);
  `stmtOK_returnMany` (`StC.retMany`) handles multi-value word entry returns via `ExprsOK`;
  `stmtOK_selfCleanupEnv` (`StC.selfCleanupEnv`) handles SolidCore's re-cleanup of an
  environment-word local (e.g. a `0` literal passed to a `uint256` parameter).
* **Two-value internal returns, error-argument preludes, logical negation, unchecked void calls
  (`Round5Rules.lean`, `ArithRules2.lean`, `ArithRules3.lean`, `UncheckedRules.lean`)**:
  `stmtOK_retCalleeMany` + `stmtOK_callTwo` (`StC.retCalleeMany`, `StC.callTwo`, `twoCoeRet`)
  handle internal callees returning two word/`bool` values into distinct locals;
  `stmtOK_revertCustomArgs` (`StC.revertCustomArgs`) and `stmtOK_requireCustomArgs`
  (`StC.requireCustomArgs`) allow non-reverting model preludes on custom-error arguments;
  `exprOK_lnot` / `exprOK_lnotEq0` (`ECert.lnot`), `BitK.bo` (tight `min bl br` width for
  `bitAnd`), `exprOK_neZeroBool` (`ECert.neZeroBool`), and `exprOK_notEq0Bool`
  (`ECert.notEq0Bool`) handle `!x` and 1-bit `!= 0` elision; `DCtx.chk` / `Conforms.chk` and
  `stmtOK_callVoidAny` allow void internal calls inside `unchecked { … }` (SolidCore resets the
  callee's arithmetic mode to checked); `stmtOK_captureVoid` (`StC.captureVoid`) handles void
  `captureReturn [] body` blocks.

**Examples** (all imported via `solidity_import`, `#guard`-checked against SolidCore's front end,
audited in `Axioms.lean` with only `{propext, Classical.choice, Quot.sound}`, and Forge-tested
under both legacy and via-IR solc 0.8.39):
`Flagged` (`test/SolAstFlagged.t.sol`), `Tagged` (`test/SolAstTagged.t.sol`), `Rostered`
(`test/SolAstRostered.t.sol`), `Keyed` (`test/SolAstKeyed.t.sol`), and `Paired`
(`test/SolAstPaired.t.sol`).

**Remaining limits** (in this layer): `block.timestamp`
with multi-branch helpers, signed integer `intCleanup` /
`signextend`, unchecked `+=` / `-=` and modifier `captureReturn []` inlining,
hoisted `Expr.immutable` local declaration, short-circuit `&&` with `storageAliasAssignSlot`,
uninitialised hoist local across branches, packed-lane reads from pointer variables
with narrow `uintCleanup`, 3-deep mapping index into a hoist local, and nested
storage-getter blocks.

## 9i. Automated `AccessManaged.restricted` certification (`Direct.Bytes`)

External calls with dynamic calldata, memory allocation, copy loops, and arbitrary re-entrant
callbacks are now supported for OpenZeppelin 5 `AccessManaged.restricted` entry points via the
three-layer `VeritySolidCore.Direct.Bytes` stack:

* **Layer 1 — Byte-level memory, loops, ABI encoding, and answerer transport**
  (`Digit`, `MemStep`, `ByteObs`, `ZeroFillLoop`, `WordCopyLoop`, `ByteCopyLoop`, `Selector`,
  `CalldataCopy`, `AbiEncode`, `ScMemory`, `FreePtrAlloc`, `ExtCodeAndErrors`,
  `AnswererJudgments`, `CallTransport`, `InternalCallBytesA`, `StmtCallRulesA`, `PackedSlotSteps`,
  `ExecuteBodyEntry`): proves exact byte-for-byte agreement between the model's `ByteMemory`
  (free-pointer allocation, zero-fill, word-copy, byte-copy, calldata copy, ABI encoding of
  `canCall(address,address,bytes4)` and `consumeScheduledOp(address,bytes)`, and
  `YulMemoryCall` / `SolidityExtCodeSize`) and SolidCore's `Answerer`-parameterised evaluation
  (`StmtEvalsA`, `EnvCorr`, `WorldRel`, `adoptWorld`).
* **Layer 2 — OpenZeppelin 5 `AccessManaged` modifier semantics**
  (`AccessManagedCore*`, `AccessManagedModel*`, `ModCoreEntry`, `ModSliceModel`, `ModSliceBridge`,
  `ModSliceSound`):
  * `ozModBody?` recognises SolidCore's lowered `restricted` modifier wrapper (`_msgSender()`,
    `_msgData()`, `_checkCanCall(caller, data)` followed by the post-modifier body) and
    `OzFullTable` packages the contract's internal `AccessManaged` callees (`_msgSender`,
    `_msgData`, `_checkCanCall`, `_getAccessManagedStorage`, `authority`,
    `AuthorityUtils.canCallWithDelay`).
  * `ozModSlice amSlot rawField` defines the canonical 60-statement model modifier slice emitted
    by `solidity_import` after the entry prologue.
  * `ozModSlice_modAgrees` proves all **6 branches** of `_checkCanCall` generically in public
    `Direct.Bytes`: (1) short calldata `< 4` bytes (empty revert), (2) immediate approval
    (`immediate = 1`), (3) unauthorized (`immediate = 0, delay = 0`, custom error
    `AccessManagedUnauthorized(address)`), (4) delayed with empty authority code (empty revert),
    (5) delayed `consumeScheduledOp` revert (raw returndata pass-through), and (6) delayed
    `consumeScheduledOp` success (including arbitrary re-entrant storage mutations committed via
    `adoptWorld`, followed by clearing `_consumingSchedule` back to `0`).
* **Layer 3 — Compositional post-modifier lifting & certificate checker**
  (`LiftPostBody`, `ModEntry`, `CertMod`, `CertModSound`, `GenMod`):
  * `ResultAgreesE` / `DirectAgreesE` relate return status, return/revert bytes, and final
    storage (`StorageAgrees`) universally across all correlated adversaries and answerers
    (`∀ A ans, EnvCorr ctx.self A ans → ...`), requiring **no** `KeepsWF` obligation on the
    pure post-modifier body.
  * `postBody_agrees` lifts any existing `Direct` `StmtOK` certificate into `StmtEvalsA` after
    `MidOK`; `restricted_agrees` composes `ModAgrees` with `postBody_agrees`; `directCertA_sound`
    combines `chkFnA st c body cfn = true` with `hSlice : c.slice body = ozModSlice amSlot` (which
    closes by `rfl`) to discharge `ModAgrees` internally with **zero per-function modifier proof
    obligations**.
  * `genFnA` (untrusted) generates `DFnCertA` certificates automatically.

**Public example & Forge suite (`Examples/Managed.lean`, `test/SolAstManaged.t.sol`):**
`Contracts/SolidityImportSmoke/SolAstCert/Managed.sol` is an ERC-7201 `AccessManaged`-style vault
imported by `solidity_import` and `#guard`-checked against SolidCore. `Managed.lean` proves
end-to-end `DirectAgreesE` for `setQuota(uint256)` and `setCap(uint64)` via `directCertA_sound`
(`decide +kernel` + `hSlice := rfl`), includes a constructive non-vacuity witness
(`managed_setCap_nonvacuous`), and rejects 3 mutants (`mutant_cap_guard_rejected`,
`mutant_quota_slot_rejected`, `mutant_wrong_check_rejected`, all `= false` by `decide +kernel`).
`test/SolAstManaged.t.sol` exercises all 6 modifier paths (including a re-entrant callback inside
`consumeScheduledOp`) and passes 7/7 tests under both `--via-ir` and legacy codegen. All audited
declarations across `Axioms.lean` and `BytesAxioms.lean` depend only on
`{propext, Classical.choice, Quot.sound}`.

### 9j. `restricted` writers and non-void returns

Three targeted extensions expand `restricted` entry-point coverage:

1. **Bitwise `~`, storage-mapping reference callee args, and general ternary:**
   * `SCert.letT` (`StorageRules.slotOK_letT`) binds let-bound slot temporaries in `chkSlot`/`genSlot`,
     unblocking `storageAliasFromPath` for struct-field and mapping-element storage-reference callee
     arguments.
   * `ECert.bitNot` (`ArithRules4.exprOK_bitNot`, `ModelSteps.eval_bitNot`) certifies 256-bit bitwise
     complement `~x` via `notWord_eq`.
   * `ECert.ternary` (`ArithRules4.exprOK_ternary`) certifies general `c ? a : b` expressions against
     the importer's `let t := 0; ite ec (pa ++ [t := ea]) (pb ++ [t := eb])` lowering.
   * `GenMod.genPostA` raises statement fuel from `64` to `128`.
2. **Packed `bool`/`address`/narrow-lane writes, `CV.var` RHS, and negated `if (!c)`:**
   * `CoreStore.stmtEvals_assign_slotPath` and `StoreRules.stmtOK_storePath` remove the `CV.var?` /
     `isStorageRead` restriction on `LValue.index` scalar writes so variable RHS expressions certify
     directly.
   * `PackedStore.write_path_packedTy` and `stmtOK_storePacked` generalize packed lane writes to
     `.uint256`, `.address` (20 bytes), and `.bool` (1 byte, via `!!ev`), also allowing `CV.var` RHS.
   * `StC.ifElseNot` (`StmtRules2.stmtOK_ifElseNot`) certifies `if (!c) t else e` against `ite c e t`;
     `LocalRules.stmtOK_varDeclNone` allows shadowing re-declarations; `Gen.constWord?` handles
     `uintCast` and constant-condition ternaries.
3. **Non-void `restricted` entry points (named and unnamed returns):**
   * `LiftPostBody.ResultAgreesE`, `ModEntry.DirectAgreesE` / `restricted_agrees_post`,
     `LiftPostRet.lean`, `CertMod.DFnCertA` / `chkFnA` / `chkPostRetA`, `CertModSound.directCertA_sound`,
     and `GenMod.genFnA` are generalized from void-only (`returns = []`) to arbitrary scalar/`fixedBytes`
     return lists `rets : List SolType`.
   * `postBody_agrees_captureRet` handles unnamed-return `Stmt.captureReturn ts (.block (pref ++ [.returnValues ces]))`
     bodies by combining `StmtListOK` on `pref`, `ExprsOK` on `ces`, and `assignNamed_namedVals`.
   * `postBody_agrees_named` + `exec_preRets` handle named-return fall-through bodies (including
     pre-slice `letVar r (literal 0)` bindings emitted before `ozModSlice`) by generalizing
     `Round5Rules.stmtOK_captureVoid` to arbitrary `captureReturn ts body` when `rv = false`.

**Updated public example & Forge suite (`Examples/Managed.lean`, `test/SolAstManaged.t.sol`):**
`Managed.sol` now certifies all 6 `restricted` entry points end-to-end via `directCertA_sound`
(`setQuota`, `setCap`, `setFlag` via `FlagLib.setBit`, `setFrozen`, unnamed-return `bumpQuota`,
and named-return `swapQuota`), rejects 7 mutants in the kernel (`decide +kernel`), and passes
**10/10** Forge tests under both `--via-ir` and legacy codegen. All **571** audited declarations
across `Axioms.lean` and `BytesAxioms.lean` depend only on `{propext, Classical.choice, Quot.sound}`.

## 10. Results on public code

| function | certificate | kernel (`decide +kernel`) | mutants rejected |
|---|---|---|---|
| vault `total()` | hand / generated | 0.27 s / 0.59 s | |
| vault `amountOf(address)` | hand / generated | 0.62 s / 2.06 s | wrong member in the certificate, SolidCore reads `since`, model without its range check |
| counter `get()` | hand / generated | 0.68 s / 0.99 s | |
| counter `add(uint256)` | hand / generated | 0.85 s / 2.54 s | model bound off by one, undeclared custom error, unchecked model addition |
| ledger `balanceOf(address)` | generated | (file: 13 s for all ledger theorems) | callee reads the wrong member |
| ledger `mine()` | generated | | model passes `address(this)` for `msg.sender` |
| ledger `canSpend(address,uint256)` | generated | | `<=` for `>=` |
| ledger `check(uint256)` | generated | | revert on `amount == 1` |
| ledger `mint(uint256)` | generated, `ledger_mint_direct` | | write to the wrong member; `+=` without overflow check |
| ledger `setEpoch(uint64)` | generated | | the clear mask keeps a byte of the lane |
| registry `balanceOf(uint256,address)` | generated, `registry_balanceOf_direct` | (file: 22 s for all registry theorems) | the caller reads the member after `balance` |
| registry `isActive(uint256,address)` | generated | | |
| registry `myFlags(uint256)` | generated | | the key is `address(this)` for `_sender()` |
| registry `isPaused()` | generated | | the model tests bit 1 |
| registry `owner()` | generated | | the immutable truncated to 128 bits |
| registry `low(uint256)` | generated | | a 32-bit mask for `uint64(x)` |
| ledger `send(address,uint256)` | generated, `ledger_send_direct` | (ledger file: 28 s) | |
| notices `move(address,uint256)` | generated, `notices_move_direct` | (file: 9 s for all notices theorems) | topics swapped; another event; a topic declared as data |
| notices `flag(uint64)` | generated | | |
| notices `tag(uint8,uint256)` | generated | | |
| notices `add(uint256)` | generated | | event emitted before the write |
| notices `approve(address,uint256)` | generated | | event dropped (`false` for `true`) |
| notices `nothing()` | generated | | `Error("")` for no bytes |
| notices `needs(uint256)` | generated | | another message |
| notices `never()` | generated | | |
| notices `sure(uint256)` | generated | | `Panic(0x11)` for `Panic(0x01)` |
| guarded `narrow(uint256)`, `narrowPlus(uint256)` | generated, `guarded_narrow_direct` | (file: 21 s, mutants included) | guard bound off by one; guard without revert |
| guarded `named(uint256)`, `captured(uint256)` | generated (`chkFnN`), `guarded_named_direct` | | named return replaced by `0`; captured `7` returned as `8` |
| flagged (`Flagged.sol`) | generated, end-to-end | `decide +kernel` | enum/layout/dead-let mutants rejected |
| tagged (`Tagged.sol`) | generated, end-to-end | `decide +kernel` | `bytes4` shift / `bytes32` literal mutants rejected |
| rostered (`Rostered.sol`) | generated, `rostered_isMember_direct` | `decide +kernel` | member offset / `_positions` offset mutants rejected |
| keyed (`Keyed.sol`) | generated, `keyed_isEnabled_direct` | `decide +kernel` | `_positions` slot / swapped tuple mutants rejected |
| paired (`Paired.sol`) | generated, `paired_pairFlags_direct` | `decide +kernel` | swapped flags / wrong bound mutants rejected |
| managed (`Managed.sol`) | generated (`genFnA`/`chkFnA`, `genFn`/`chkFn`), `setQuota`, `setCap`, `setFlag`, `setFrozen`, `bumpQuota`, `swapQuota`, `stampBucket`, `setBounds`, `adjustLedger` | `decide +kernel` + `rfl` | 10 mutants rejected (`uint64` guard, storage slot, wrong check callee, dropped `~`, packed byte offset, wrong unnamed/named return, dropped `usesTime`, unchecked `sub`→`add`, short-circuit `&&`→`||`) |

### Timestamps, shadowing, short-circuit, and compound storage rules

Seven compositional rules were added in `Round6Rules.lean`, `Round7Rules.lean`, `LocalRules.lean`,
and `CertExpr.lean`/`CertStmt.lean`, all checked by `decide +kernel` with zero new axioms:

* **`block.timestamp` (`usesTime`)**: opt-in `DAssume.usesTime : Bool := false` and
  `TimeAgrees world ctx` (with default proof `by intro h; cases h` so existing theorems are
  unchanged), threaded through `directCert_sound`, `directCert_soundN`, and `directCertA_sound`.
* **Local shadowing**: `declBind`, `declAlias`, and `declEnv` drop prior SolidCore links via
  `S.dropC x` before rebinding.
* **Nested struct-member alias offset (`StC.aliasFromPathOff`)**: trailing struct-member word
  offset on `storageAliasFromPath`, yielding `PtrLink ⟨x, off, lay, some m⟩`.
* **Unchecked compound storage `+=` / `-=` (`StC.compoundWrap`)**: wrapping 256-bit `+=` and `-=`
  on whole-word storage slots inside `unchecked` blocks.
* **Short-circuit `&&` / `||` (`ECert.shortCircuit`)** and **hoisted short-circuit statements
  (`LC.iteHoist`)**, plus **redundant enum-range guard (`ECert.guardLt`)** and **non-overflowing
  checked multiplication (`exprOK_mul_safe`, `bl + br ≤ 256`)** returning `nr = true`.

### Zero-external-call views, `keccak256(abi.encode)`, enums, and constant `string` views

Four modular rule families were added across `Round8Rules.lean`, `KeccakEncodeRules.lean`,
`EnumReadRule.lean`, `PackedStore.lean`, and `Bytes/ConstStringEntry.lean`, all checked by
`decide +kernel` with zero new axioms:

* **Fixed-array constant slots, immutable locals, and scalar `bool` reads (`Round8Rules.lean`)**:
  `slotOK_fixedArrayConst` (constant index into a fixed-size storage array with `Panic(0x32)`
  bounds check), `exprOK_immLocal`, `exprOK_notNotBool`, and `exprOK_scalarBool` (whole-word
  `bool` slot read via `!!(sload)`).
* **`keccak256(abi.encode(…))` key-hash helpers (`KeccakEncodeRules.lean`)**: opt-in
  `DAssume.wordEncodeKeccak : Bool := false` and `WordEncodeKeccakAgrees oracle` (with default
  proof `by intro h; cases h` so existing theorems are unchanged), free-memory-pointer tracking
  (`DScope.fmp`), `bytes32` local alias rules (`stmtOK_assignAliasFB32`, `stmtOK_declAliasFB32`,
  `stmtOK_varDeclNoneFB32`), and `stmtOK_callKeccakEncode`.
* **Packed 1-byte `enum` reads and writes (`EnumReadRule.lean`, `PackedStore.lean`)**:
  `stmtOK_ret1Enum` (packed 1-byte `enum` read with live `Panic(0x21)` bounds check when
  `v > maxVal`), `stmtListOK_deadGuard` (`LC.deadGuard` for redundant `Panic(0x21)` checks on
  already-bounded enum parameters), and `PackedTyOK` extended to `Ty.enumStorage maxVal`
  (`maxVal < 256`).
* **Constant dynamic `string` / `bytes` return views (`Bytes/ConstStringEntry.lean`)**:
  `chkConstString` / `genConstString` / `constString_sound` certifying zero-argument
  non-payable `string`/`bytes` constant return views (both direct `return <byteArray>` and
  `memoryLocalize`-wrapped bodies) against the 10-statement free-memory-pointer allocation,
  word-store, and `Stmt.returnBytes` model.

`Keyed.sol` (`Examples/Keyed.lean`, `test/SolAstKeyed.t.sol`) was extended with
`hasTag(uint256,address)` (`keyed_hasTag_direct`, `mutant_tag_slot_rejected`) and `version()`
(`keyed_version_direct`, `mutant_version_len_rejected`); Forge passes 5/5 under both `--via-ir`
and legacy (`FOUNDRY_VIA_IR=false`), and `Axioms.lean` + `BytesAxioms.lean` audit all
declarations with 0 bad axioms.

Two genuine semantic divergences were identified on arbitrary initial storage and left
uncertified by design:
1. **`mapping(bytes32 => bool)` writes on dirty initial slots:** the via-IR model masks only the
   low byte (`old & ~0xff | !!v`), whereas SolidCore's `storeStorageLayoutAt (.scalar .bool)`
   overwrites the full 256-bit slot.
2. **Dynamic storage array `push` at `length == 2^64`:** solc via-IR (confirmed in Forge) checks
   `length < 2^64` and reverts with `Panic(0x41)`, whereas legacy solc codegen (also confirmed in
   Forge) and SolidCore's `storageArrayPushAt` allow lengths up to `2^256 - 1` (`Panic(0x11)`).

**Explicit physical storage invariants + general environment-relative direct checker:**
1. *Opt-in physical storage invariants & static calldata `abi.decode`* (no breaking changes to
   existing theorems; default proofs are `nofun`):
   * `CleanBoolSlots` (`cleanBoolSlots : Bool := false`): resolves the via-IR `(old & ~0xff) | !!v`
     vs SolidCore `!!v` divergence on scalar `bool` mapping slots initialized to canonical `< 256`
     values (`stmtOK_storeBoolClean`).
   * `SmallArraySlot` / `ArrayKeccakAgrees` (`smallArraySlots`, `arrayKeccak`): resolves the
     `length < 2^64` guard on `EnumerableSet.add` (`storageArrayPush`, `stmtOK_arrayPushFB32`)
     and `EnumerableSet.remove` (`storageArrayPop`, `stmtOK_arrayPopFB32`), plus `Expr.incDec`
     on storage slots (`exprEvals_incDec_slot`).
   * Static 1-word `bytes calldata` `abi.decode` (`CalldataDecodeSound.lean`, `cdDecode_sound`)
     for caller-gated calldata decoders.
   * Public example: `Keyed.sol` extended with `clearTag` (`keyed_clearTag_direct`,
     `mutant_clearTag_no_cleanBool_rejected`, Forge `test/SolAstKeyed.t.sol` 6/6 under both
     `--via-ir` and `FOUNDRY_VIA_IR=false`).
2. *General environment-relative direct checker (`Direct/Bytes/CertFnE.lean`, `CertFnESound.lean`,
   `GenFnE.lean`)* — zero edits to `Judgments.lean` / `SRel` / `DCtx`:
   * Lifts request-free read-only `StC`/`LC` prefixes (via `noStateMutCStmtE` in `NoStateMutC.lean`
     and `noStateMutMStmt` in `DirectEJudgments.lean`) and arbitrary request-free `StC`/`LC` tails
     into `StCA`/`LCA` under `SRelEA`.
   * Rule E1 (`ExtCodeRulesE.lean`): `if (target.code.length == 0) revert Err(target);` against
     `SolidityExtCodeSize`.
   * Rule E2 (`StaticCallRulesE.lean`, `StaticCallRuleE2.lean`): mid-body `staticcall` returning a
     `uint256` word (`SolidityStaticCall.uint256Module`) with `EnvCorr`,
     `AdversaryPreservesEvents`, and `AdversaryPreservesTxEnv`.
   * `directCertE_sound` yields `DirectAgreesE` with zero per-function unproved obligations.
   * Public example: `Managed.sol` extended with `balanceVia(address)` (`managed_balanceVia_direct`,
     `managed_balanceVia_nonvacuous`, `mutant_balanceVia_wrong_selector_rejected`, Forge
     `test/SolAstManaged.t.sol` 14/14 under both `--via-ir` and `FOUNDRY_VIA_IR=false`).

**Environment-relative external-call & `restricted` + external-call composition:**
1. *External-call rules (`InitCodeRuleE.lean`, `MutSafeRulesE.lean`, `StaticCallRuleE2b.lean`,
   `StCA.ifElse` meet)* — zero edits to `Direct/*.lean` outside `Bytes/`:
   * `stmtOKA_selfCodeZeroAnd_at` (Rule E1b): `c && address(this).code.length == 0`
     short-circuiting against `SolidityExtCodeSize` for OZ initializer checks.
   * `stmtOK_to_mutOKA` / `stmtListOK_to_mutOKA`: storage-mutating request-free prefix lifting
     preserving `WorldRel` and `StorageMap.WF`.
   * `stmtListOKA_staticWord_at` (Rule E2b): generalized `staticcall` returning `uint256`,
     `uint8`, `address`, or `bool` words (`StaticRetKind`).
   * `StCA.ifElse` two-sided fall-through meet (`DScope.meet`, `max cap1 cap2`, `keepE1 && keepE2`).
2. *`restricted` + external-call composition (`ModEntry.lean`, `ModSliceModel.lean`,
   `ModSliceSound.lean`, `CertModE.lean`, `CertModESound.lean`, `GenModE.lean`,
   `ValueCallRuleE3.lean`)*:
   * `MidExtOK` and `restricted_agrees_postE`: extend the OZ `AccessManaged` `restricted` modifier
     soundness theorem to preserve `WorldRel`, `EnvCorr`, `FMP`, and `code.length < 2 ^ 256` into
     arbitrary post-modifier external-call bodies.
   * `DFnCertAE`, `chkFnAE`, `directCertAE_sound`, `genFnAE`: compose `ozModSlice` with `StCA`/`LCA`
     external-call certificates (including `StCA.captureVoid` and `StCA.callVoid` for void internal
     helpers containing external calls).
   * `ValueCallFaithful` and `stmtListOKA_emptyValueCall` (Rule E3b, `LCA.emptyValueCall`): empty-
     calldata native-value low-level calls (`(bool ok,) = target.call{value: amount}("")`), covering
     both the low-balance short-circuit and correlated adversary execution.
   * Public example: `Managed.sol` extended with `syncQuotaFrom(address token) external restricted`
     (`managed_syncQuotaFrom_direct`, `managed_syncQuotaFrom_nonvacuous`,
     `mutant_syncQuotaFrom_wrong_selector_rejected`, Forge `test/SolAstManaged.t.sol` 15/15 passing
     under both `--via-ir` and `FOUNDRY_VIA_IR=false`).

**Mutating pure-block wiring, black-box `StC2`/`LC2` lift, and Rule E3c (`SafeERC20` non-empty
calldata `.call`)** (`StateEnvSafeC.lean`, `InitSlotPtrE.lean`, `SafeERC20MemE3c.lean`,
`SafeERC20ModelE3c.lean`, `SafeERC20RuleE3c.lean`, `CertFnE.lean`, `CertFnESound.lean`,
`CertModESound.lean`, `GenFnE.lean`, `BytesAxioms.lean`):
* `StateEnvSafeC`: computable SolidCore checker `stateEnvSafeCStmt`/`stateEnvSafeCList`
  (supporting storage writes, `storageAliasFromPath`, `emit`, `revert`, `returnValues`,
  `block`, `ifElse`, `unchecked`, `captureReturn`, and request-free `internalCall` chains
  up to fuel 24), proved sound (`stmtEvals_stateEnvSafeE`, `stmtListEvals_stateEnvSafeE`,
  `stmtOK_to_mutOKAE`, `stmtListOK_to_mutOKAE`) to wire `StCA.mutPure` / `LCA.mutPureList`
  into `CertFnE`/`CertModE` and `GenFnE`.
* Black-box lift of `StC2`/`LC2` (from `Direct/D15b`) into `StCA`/`LCA` (`readPure2`, `mutPure2`,
  `tailPure2`, `readPureList2`, `mutPureList2`, `tailPureList2`), calling `chkStmt2`/
  `chkList2` and `chkStmt2_sound`/`chkList2_sound` without pattern-matching on `StC2`/`LC2`.
* `InitSlotPtrE`: `stmtListOK_callSlotPtr` and `stmtEvals_checkInitializing` for
  initializer/slot-pointer helpers and `ifShortAnd` / `dropC` rules in `CertFnE`/`GenFnE`.
* **Rule E3c (`SafeERC20` `.call`)**: scratch-space byte-memory model (`SafeERC20MemE3c`),
  3-way Verity model semantics (`execStmtList_safeERC20` in `SafeERC20ModelE3c`), and
  SolidCore `SafeERC20.safeTransfer` (68B calldata) / `safeTransferFrom` (100B calldata)
  inline-assembly bridge (`stmtOKA_safeERC20`, `matchSafeERC20MStmts?_exec` in
  `SafeERC20RuleE3c`), wired as `StCA.safeERC20` with `SafeERC20Env` side-conditions.

All audited declarations in `Axioms.lean` and `BytesAxioms.lean` depend on `{propext,
Classical.choice, Quot.sound}` at most.

The ledger (`Contracts/SolidityImportSmoke/SolAstCert/Ledger.sol`), the registry
(`Registry.sol`), notices (`Notices.sol`), flagged (`Flagged.sol`), tagged (`Tagged.sol`),
rostered (`Rostered.sol`), keyed (`Keyed.sol`), and paired (`Paired.sol`) contracts are imported
by the real `solidity_import` macro; their SolidCore literals are `#guard`-checked against the
pinned SolidCore front end. `ledger_send_direct` shows every hypothesis of a state-changing entry
point with an event and a custom error: the storages and environments, the arguments, the mapping
Keccak, the context's error and event tables, and the Keccak facts of the error and event
signatures (both `#guard`-checked for the real Keccak oracle).

Every theorem depends on `propext`, `Classical.choice`, `Quot.sound` at most
(`Axioms.lean`). There is no `sorry`, `admit`, `native_decide` or `axiom`.

## 11. Next families

* **External calls**: §9e (statement, correspondence, obstacles, order of work). Dynamic-memory
  and external-call rules compose with the byte-level layer (`Direct/Bytes` and `VscExt`).
* **Callees**: several return values (`(bool, uint256)` of `trySub`-style helpers, tuples),
  storage-pointer parameters (a struct reference passed to a library function), `bool` named
  returns; entry-level named returns that fall through.
* **Events**: dynamic and `bytesN`/signed parameters; an argument that can revert (the
  schedule-order case with exactly one effectful argument); the canonical log series with
  emitter addresses (§9e, obstacle 3).
* **Exits**: `revert(string-expression)`, `require(c, string-expression)` (`requireErrorExpr`),
  raw revert bytes (the pass-through of a callee's failure).
* **Packed writes.** The model's `bitOr(bitAnd(old, clear), shl(8o, bitAnd(v, mask)))` against
  `wordReplaceBitRange (8o) (8b) old v`; one bit-level lemma.
* **Operators** (beyond §9f): signed types, `addmod`/`mulmod`, checked `**` with a variable
  base, narrow checked `*`, general ternary, `&&`/`||`.
* **Entry-level named returns and captured returns.** A modifier body lowers to
  `captureReturn [ret] (block [return e])` followed by a fall-through that collects `ret`; the
  model stops at `return e`. The entry rule has to accept SolidCore's fall-through with the named
  returns bound to the model's words.
* **Callee parameters that are storage pointers or narrow `uintN`** (a cleanup at binding),
  several return values (`bool` parameters are covered since the fourth step).
* **Kernel cost.** Callee lookups go through a small table (§9g). What remains per function is
  the checker's own name comparisons (scope lookups and freshness checks on local names) and the
  equal-name comparison at each call site; interning names would need a proved renaming of both
  programs' semantics and was not attempted.
* **`bytesN` returns and values** (§9g limits), storage-pointer callee parameters, callees with
  several return values, top-level `bool` reads.
* **Dynamic data, loops**: separate steps.

## 12. Trust

* **Proved:** `directCert_sound`, `direct_of_twoLink`, every example theorem.
* **Checked by the kernel:** each `chkFn … = true` and each mutant `= false`.
* **Untrusted:** `solidity_import` (its output is the object of the theorem), SolidCore's front
  end (its output is the other object, `#guard`-checked against it), `genFn`, solc.
* **Assumed:** the hypotheses of §1, stated as named predicates.
