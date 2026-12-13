# Stateful differential adapter protocol

The stateful instrument is under construction. `stateful.py` defines strict
observations and replay/reduction; `anvil.py` executes real transactions on an
owned Foundry Anvil node. `denote.py` invokes the actual Lean sequence runner;
`check_stateful.py` compares all three routes on a handwritten scalar model
paired with Solidity, with configurable seed and transaction count. Passing the adapter checks is not evidence
that an imported non-view function agrees across all three routes.

Run the complete instrument from the repository root (also run in CI):

```sh
scripts/check_solidity_differential.sh --stateful --cases 64 --seed 2449 --output .lake/import-differential/stateful
```

This builds the Lean smoke modules, then runs protocol, adapter, mock, rejection,
mutation and all three equivalent-source campaigns. Each run requires a fresh
output directory and retains its evidence. Individual checks use the same Python
environment as the differential campaigns:

```sh
PYTHONPATH=scripts python3 -m unittest scripts/test_solidity_stateful.py
PYTHONPATH=scripts python3 -m solidity_differential.check_anvil
PYTHONPATH=scripts python3 -m solidity_differential.check_mocks
PYTHONPATH=scripts python3 -m solidity_differential.check_stateful --transactions 256 --seed 2449
PYTHONPATH=scripts python3 -m solidity_differential.check_stateful_mutations
PYTHONPATH=scripts python3 -m solidity_differential.check_denote_rejections
```

These checks require the pinned solc used by the existing differential harness,
Foundry Anvil, and the harness Python dependencies. They preserve solc inputs,
outputs, receipts, call traces, prestate traces and observations under `.lake`.
The Solidity files in `fixtures/` test the adapters and configurable mocks;
they are not presently imported CompilationModel conformance fixtures.

The campaign hashes local Lean sources, executable build artifacts (including
package and toolchain libraries), the driver and Python adapters before model
compilation. It records the Git revision and rechecks the complete file inventory
and stat identities before and after Denote runs. Any edit or rebuild invalidates
the campaign; this protects against concurrent local changes, not a malicious
filesystem that can forge inode and ctime metadata.

## Observations and replay

Every transaction observation has exactly `id`, `status`, `data`, `touched`,
`storage` and `events`. Data is canonical lowercase hex bytes. Storage identity
is an actual 20-byte account address and 32-byte slot; values are 32 bytes.
Events contain their actual emitting address, ordered topics and exact data.
Reverted transactions retain no committed events or writes, but their accessed
slots remain in the observation plan. Exceptional halts and instrumentation
failures are errors, not fabricated contract reverts.

`replay_three_routes` runs each adapter twice from its original fixture state.
Discovery collects the cumulative union of accessed and configured observation
slots across source, model and compiled routes. Replay samples every slot in
that plan after each transaction. Changes in an individual route between its
discovery and replay passes invalidate the run. Equality compares status,
return/revert bytes, post-storage and ordered events; optimized access traces
need not be identical across routes.

Each Anvil sequence specifies concrete deployment bytecode, initial storage,
and transaction sender, target, calldata, value, timestamp and block number.
Each call is a separate mined transaction so transient storage resets between
calls. A reduction deleting earlier calls fills the missing block positions
with empty blocks and preserves surviving timestamps/heights. It does not
preserve the deleted history's block hashes. Block-hash-sensitive fixtures will
need an explicit history policy shared by all three adapters.

`shrink_sequence` replays each candidate from the initial state. It preserves
the first divergence's observation categories and route equality pattern.
After exhausting deletion candidates it reports deletion-1-minimality, not a
globally smallest program or minimal argument values. A budget-limited result
explicitly declines that claim. The final candidate must reproduce the failure
in another replay; infrastructure errors propagate.

## Remaining integration requirements

The scalar Denote route retains reverted-path accesses and rolls back failed
transactions. Its trace is proved to agree with actual statement execution.
It rejects unsupported statements. Named uint256 events now preserve exact
signature/indexed topics and data using the actual model declarations; other
event parameter types and anonymous events remain unsupported. Its existing legacy event representation
and payload-erasing result projections cannot serve as exact EVM observations.
The campaign must also pin adapter/tool/configuration provenance, connect the
mock behaviors to Denote's external-world semantics, extend generated source variants and semantic mutation coverage to the
remaining construct families. The scalar generator supplies scoped-local and
early-return equivalents; the write-zero model mutation must disagree on real
storage and reduce to a single replayed transaction. The scalar campaign generates random transactions and automatically
replays and reduces any observed A/B/C divergence. No current adapter-only result discharges these gates.


## Shared campaign skeleton (`two_route_campaign.py`)

An importer feature that needs a fixture contract replayed against real callees (responders,
oracles, policies) defines a `Campaign` in a `check_<feature>.py` module and calls
`two_route_campaign.main(CAMPAIGN, __doc__)`. The skeleton compiles the fixture with solc (A),
runs the model driver's `compile` command and compiles the generated Yul (C), deploys the
`Helper` contracts after the fixture at nonces 1, 2, ..., and replays every transaction on
owned anvil nodes, comparing status, return / revert data, logs and touched storage. With a
Denote environment (`Setup.environment`) the word-aligned plan also runs on Denote (B); a
`raw` campaign adds an A/C plan with arbitrary calldata. A campaign without an environment
must give `no_b_reason`, which is written into `campaign.json` and `summary.json` and printed
with the verdict: A/C-only evidence is never silent.

The four pipelines are solc 0.8.35 (the default) and 0.8.34, each via-IR or `--legacy`; the
driver template's one profile literal and source anchor are rewritten for the pipeline, so the
importer asks the same compiler and pipeline as route A. `--negative-control` replaces route C
with solc's bytecode for the fixture with the campaign's one source mutation (`Campaign.mutant`)
applied; it passes only when the routes diverge. `suite.pipeline_checks` registers the five
variants (`name`, `-legacy`, `-solc0834`, `-legacy-solc0834`, `-negative`) of a module, and each
must also be listed in `EXPECTED_CAMPAIGN_CHECKS` (`scripts/test_solidity_differential.py`).

A divergence is found on the whole sequence and then shrunk to a deletion-minimal one. A
byte call that route B's program does not answer stops the Lean driver with "byte call request
outside adversary domain" (an out-of-domain request is never a Solidity revert, so the model has
no verdict for it). On the whole sequence that is a harness error, never a detection. On a
shrink candidate, a deletion that leaves the domain (the setup transaction that gave a call its
target, say) simply does not reproduce the divergence and is skipped (`answerable`); any other
failure of a candidate replay still ends the run.

## Event observations

The event fixture emits `Changed(uint256 indexed previous,uint256 next)` on a
successful write and also before a panic. Actual A/B/C replay checks both exact
committed logs and their removal on revert. `EventRejections.lean` exercises
ambiguous/missing declarations, arity mismatches, unsupported types and excess
topics; `check_event_mutations` tests omission, indexing and argument ordering
through executable mutated models. These are instrument fixtures, not Solidity
importer acceptance claims.

## Pinned multi-entry-point sequences

`pinned_sequence.py` runs the same A/B/C replay against a complete contract in
a clean Git checkout at an exact revision, selected by a JSON configuration
(entry, contract, imported signatures, solc settings, labelled initial storage,
a deterministic transaction prefix and per-argument pools for seeded random
calls). Tracked-file edits, untracked sources, symlinks escaping the checkout
and revision drift are rejected before and after execution. All routes start
from the same explicit storage world. The source route runs the source
constructor with the configured `constructorArgs`; a probe deployment requires
every storage word a constructor changes to equal the configured initial storage
of its account (initial rows may also name mapping entries and struct-member
mapping paths by `keys`; a write that leaves a word unchanged is not traced, and
the configured world is set after deployment on every route), and rejects a
constructor that changes any other account (storage, including a word set to
zero, code, nonce or balance), except the deployer's nonce and balance and the
fee recipient's balance. A configuration may also pin a non-default corpus `solc`
release (with `osaka` or `cancun` `evmVersion`; the compiled model Yul still
targets `osaka` with the default `0.8.34` compiler), pass fixed `bytes1`..`bytes32`
or dynamic `bytes` arguments, or enable `precompiles: ["ecrecover"]` so the model
route answers `STATICCALL`s to `address(1)` through `PrecompileResponderMocks`
(`ecrecover-precompile-v1`, fail-closed outside `address(1)`). The tested
contract's
immutables are read back from its deployed runtime (`immutableReferences`) and
installed by name on the model route; those the model binds to constructor
arguments are passed in order to the compiled model's synthesized constructor,
and the others are recomputed by that constructor, whose storage writes are
probed under the same rule. Every replay must reproduce the probed runtime code
of each deployed account, so a constructor whose result differs between
deployments fails instead of diverging. The model's own constructor logic is
not run on the model route, and constructor equivalence beyond this storage
world and these immutables is not claimed. A configuration
may deploy `dependencies` first (the first sender deploys them at nonces 0, 1, …
and the tested contract after them; `dependency:<i>` and `contract` name their
addresses). A dependency is compiled from the same checkout and settings and
runs as its source bytecode on the source and compiled routes, so those routes
differ only in the tested contract. The model route cannot execute bytecode: it
gets the dependency's runtime code and storage, and the dependency's own
imported model answers the tested model's `STATICCALL`s
(`Compiler/SolidityImport/ModelResponders.lean`, program
`imported-model-static-v1`). Any other request, calldata the model cannot bind,
an execution that changes a stored word or logs, or a selector that is not one
imported view/pure function is an
instrumentation error (`test/ByteExternalCall/ModelResponderDomain.lean`, run by
the corpus check before any campaign with a dependency). The dependency's
accessed storage is observed on every
route, so a wrong answer is a divergence, not a hidden assumption. This
instrument does not validate the dependency model itself; the corpus check
below requires it to be another corpus sequence with its own campaign. The
`drop-events` mutant filters every model `emit`; it must
diverge and shrink to a replayed deletion-minimal witness.
`check_pinned_sequence_fixture` commits the generic `fixtures/pinned-sequence`
role-registry fixture with a fixed identity, so its revision is reproducible,
and runs both the positive campaign and the mutant. Configurations for
contracts of a pinned corpus project live only in that project's `sequences` in
`scripts/solidity_import_corpus/manifest.json` (#2834): the same fields without
`project`/`revision`, which come from the project's clean checkout at its full
commit SHA. Every prefix step there states its documented source outcome
(`expect`), which the source route must reproduce, and every imported signature
must succeed once in the prefix. A solc-only compile first requires the
imported signatures to be exactly the contract's function entry points and
rejects `receive`/`fallback`; a function the importer rejects is listed under
`rejected` with its located rejection, counts as an entry point, and must fail
alone with exactly that first error line, so it is never silently skipped. A
corpus `dependencies` row names another sequence of the same project and
settings (entry and imports are taken from it), so the dependency model that
answers on the model route is validated by its own campaign in the same check.
`check_pinned_sequence_corpus --fetch` then runs, for each sequence, an
irrelevant-context re-import check (`pinned_irrelevant_context.py`, `#2834`
Check 5: copying the pinned sources to a temporary directory without mutating
the cached checkout, appending one fresh `uint256` state variable and one unused
external pure function at the end of the target contract body, proving via
`solc`'s `storageLayout` that every original storage variable keeps its exact
slot/offset/type while the probe takes a strictly fresh slot, and asserting
that the normalized `CompilationModel` after stripping only the probe field is
identical to the base import), the positive campaign, and the `drop-events`
mutant; it is part of the stateful suite. Other benchmark-specific
configurations belong in downstream verification repositories.

# Deployment account observations

`python3 -m solidity_differential.check_deployment --output .lake/deployment-probe`
executes the exact eleven-byte SSTORE2 initcode on a fresh Osaka Anvil node.
It observes runtime code, account nonce and balance, and creator nonce and
balance at each mined transaction block. Boundary payload lengths are
0/1/31/32/33/63/64/65; cases cover successful deployment, parent rollback,
same-address collision and the forbidden runtime-code prefix 0xef.

This command is a **source-only instrument**, not a completed A/B/C campaign
or supported importer lowering. Its deliberately corrupted observation copies
test the comparator only; they are not executable importer or Denote mutations.
`compare_deployment_sequences` requires all three routes and an explicit
cumulative account plan, and compares deployment state in addition to existing
status, return/revert data, storage and event observations. Missing account
state, including a rolled-back/nonexistent account, is an infrastructure error.
The creator's source and compiled bytecode intentionally differ, so only its
nonce/balance are compared; created-account code is compared byte for byte.
`DeploymentSequenceAdapter` discovers attempted CREATE2 addresses using opcode
stack/memory and call frames, including collisions whose call trace has no
destination address. `replay_deployment_routes` unions every route's account and
storage discoveries, replays from the pinned prestate, and rejects any changed
execution or sampled state. Raw opcode traces are retained (gzip-compressed in
`*.create2-raw-trace.json.gz`, referenced from `*.create2-trace.json`). The source probe
calibrates this protocol with six real source executions (three discovery and
three replay adapters); all adapters use source bytecode, so this calibration
is not A/B/C evidence. Missing accounts and replay drift have rejection controls.
CREATE and oversized-initcode discovery explicitly fail until their separate
rules exist. The executable Denote deployment world and its adapter remain
required before this instrument can establish imported CREATE2 equivalence.
