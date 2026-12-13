# Handoff: upstream the `acier/*` importer features to Verity `main`

This file lives only on branch `acier/upstream-handoff` (which is Verity `main` at `c34c3a7` plus this file).
**Never merge this branch.** Create every feature branch from `origin/main`, not from it.

## Goal

Eight `solidity_import` features were built and tested on side branches of `lfglabs-dev/verity` during a client
verification engagement. They are gaps I-1 to I-8 of issue **#3180**, which explains the context. The side branches sit
on old bases (up to 244 commits behind `main`, Lean 4.31 against 4.36), so a plain merge is impossible.

Your job:
1. Check which features `main` already covers.
2. Port the rest onto current `main`, **one PR per feature**, each with its differential campaign.

Out of scope: every other gap in #3180 (S-*, L-*, T-*, A-*, I-9). They have no implementation yet.

## Where the code is

All branches are on `origin`. The numbers below are against `main` `c34c3a7`.

| Branch | Head | Base | Ahead / behind | What it is |
|---|---|---|---|---|
| `acier/calldata-slice-dc6f83e` | `cabfdff5` | `dc6f83e02` | 1 / 34 | **I-1 on the newest base. Start I-1 from here.** |
| `acier/calldata-slice-ac73f500` | `060eb68c` | `ac73f500d` | 1 / 244 | I-1, older port (skip) |
| `acier/calldata-slice-d3e78c8` | `b87a1c57` | `d3e78c8f9` | 1 / 121 | I-1, older port (skip) |
| `acier/periphery-control-ac73f500` | `521f453f` | `ac73f500d` | 4 / 244 | I-1, I-5, I-6, I-7 |
| `acier/periphery-calls-ac73f500` | `2710e6a8` | `ac73f500d` | 3 / 244 | I-1, I-3/I-4 (first half), I-8 |
| `acier/periphery-ac73f500` | `5b2591fa` | `ac73f500d` | 9 / 244 | the two above merged (`4119cd00`), plus I-2 |
| `acier/periphery-timelock-ac73f500` | `44f10770` | `ac73f500d` | 10 / 244 | **everything**: the above plus the I-3 second half |

`git log --reverse origin/main..origin/acier/periphery-timelock-ac73f500` lists every commit. Each commit message is a
precise spec of the feature: it gives the solc behaviour measured, what is admitted, what stays rejected, and the
campaign. Read the messages before the diffs.

## The commits

The structure is the same everywhere: `Compiler/SolidityImport/Import.lean` (the lowering), a fixture under
`Contracts/SolidityImportSmoke/` (`<Name>Sequence.sol`, `<Name>SequenceModel.lean`, `<Name>Checks.lean` pinning
the rejections that stay), an A/C campaign `scripts/solidity_differential/check_<name>.py` registered in `suite.py`,
and a row in `docs/SOLIDITY_IMPORT.md`.

| Gap | Commit(s) | Feature | Fixture / campaign | Extra files | Size |
|---|---|---|---|---|---|
| I-1 | `cabfdff5` (= `060eb68c` on a newer base) | `bytesN(data[a:b])` of a calldata slice as an ordered ABI-encoding argument: the `AccessManaged.restricted` shape `canCall(msg.sender, address(this), bytes4(data[0:4]))` | `CalldataSliceSelectorArg*`, `check_calldata_slice_selector_arg.py` | none | +535 |
| I-2 | `c817e93f` + `5b2591fa` | Payable roots compiled payable (`isPayable` from `stateMutability`); `function receive()` imported as the receive entry point | `PayableRoot*`, `check_payable_root.py` | `Quote.lean`, **`docs/TRUST_ASSUMPTIONS.md`** | +536 |
| I-3 | `826992cf` (call parts) + `44f10770` | `I(a).f{value: v}()` statements; `(ok, ret) = a.call{value: v}(p)` into existing locals; typed calls returning `(bool, bytes memory)`; named arguments behind call options put in declaration order | `ValueCallOptions*`, `BoolBytesCall*`, `check_value_call_options.py`, `check_bool_bytes_call.py` | none | +848, +984 |
| I-4 | `826992cf` (event part) | Event arguments `bytesN(d)` / `keccak256(d)` of a `bytes calldata` identifier (`calldataBytesEventArg`) | part of `ValueCallOptions*` | none | (in `826992cf`) |
| I-5 | `8c1a70d4` | `break` / `continue` in root `for` loops (exit flag onto `Stmt.forEachWhile`) | `RootLoopJump*`, `check_root_loop_jump.py`; adds the shared `two_route_campaign.py` | none | +598 |
| I-6 | `f574819c` | Typed external `view` calls returning `string` / `bytes` inside `string.concat`, `bytes.concat`, `abi.encodePacked` (`lowerInterfaceDynamicBytesCall`) | `InterfaceStringReturn*`, `check_interface_string_return.py` (uses `two_route_campaign.py`) | none | +459 |
| I-7 | `521f453f` | Root `bytes[] calldata` arrays as values (helper aliasing, `abi.encode` tail re-encoding), the conjunctive bound `i < a.length && i < b.length`, event data arguments left to right | `BatchCalldataArray*`, `check_batch_calldata_array.py` (uses `two_route_campaign.py`) | none | +671 |
| I-8 | `2710e6a8` | Arrays of structs with `bytes` members as ABI arguments and in `abi.decode` (`AbiSchema.Member.dynStructArray`, `AbiMemoryDecode.dynStructArray`) | `StructArrayBytesArg*`, `check_struct_array_bytes_arg.py` | `AbiMemoryDecode.lean`, `AbiRootLowering.lean`, `AbiSchema.lean`, `ExprHelpers.lean` | +959 |

`4119cd00` is only the merge of the two branches. Its message explains how to combine I-7 and I-8 in
`lowerAbiEncodingArgs`, which you will need whichever of the two lands second.

## Dependencies between commits

- **`826992cf` and `44f10770` must land together.** `826992cf` alone encodes `I(a).f{value: v}({b: x, a: y})` in
  source order, which is a soundness bug. `44f10770` fixes it by putting named arguments in declaration order.
- **`44f10770` reuses `decodeReturnedBytes`,** which it factors out of I-6's `lowerInterfaceDynamicBytesCall`. Land
  I-6 first, or carry the helper in the I-3 PR.
- **I-6 and I-7 campaigns import `two_route_campaign.py`,** which `8c1a70d4` (I-5) introduces. The first of these PRs to
  land must add it.
- **I-7 and I-8 both edit `lowerAbiEncodingArgs`.** Follow `4119cd00` for the second one.
- **I-2 edits `docs/TRUST_ASSUMPTIONS.md`.** Verity's AGENTS.md requires a justification in the PR description.
  `c817e93f` notes that Denote's sequence runner still rejects transactions with a value. That is gap S-1/S-2,
  out of scope here.
- **The I-3 and I-7 campaigns send no `msg.value`,** because imported roots were nonpayable at that revision. Once I-2
  is on `main`, they may also send value.

## Overlap with `main`: check first

`main` has gained some of the same ground by other routes. None of the side-branch identifiers is on `main`, but the
behaviour may be. Check these:

| Gap | What to compare on `main` |
|---|---|
| I-1 | The `_canCallExtended` row of `docs/SOLIDITY_IMPORT.md`: slices of helper `bytes calldata` parameters. Is the typed-call argument position admitted? |
| I-3 | Low-level `.call{value: v}(data)` declarations; open issue #2703 |
| I-5 | #2709, #2916, #3045. The docs both say root loops are covered and say "root `for` loops still reject `break`". |
| I-7 | #2701: root `bytes[] calldata` for `.length`, indexing, hashing and packed encoding. Are whole-array `abi.encode` and the conjunctive bound still missing? |
| I-8 | Open issue #2917 (structs with `string`, enum or nested-struct members) |

**#2911 is still open:** storage access after an external call is rejected since `acbd50e4f`. The I-1 shape is an
external `canCall` followed by a storage write, so I-1's fixture may fail on `main` because of #2911 rather than I-1.
Read #2911 first. If it blocks, fixing it is PR 0.

## Method

1. **Survey.**
   - Start from `origin/main`.
   - For each gap, take the commit's `<Name>Sequence.sol` fixture, or the example in #3180, and run the import on
     unmodified `main`.
   - Record per gap: imports fully, partly (say which shapes), or not at all (the first rejection message).
   - Post the result as a comment on #3180 before writing code.
2. **Port**, for each gap still open, in the order below:
   - Branch `feat/import-<topic>` from `origin/main`.
   - Re-implement the commit on `main`'s code. A cherry-pick may apply for small commits; expect conflicts in
     `Import.lean`.
   - Keep the fixture, the `Checks` file, the campaign, the `suite.py` entry and the docs row.
   - The campaign must agree on solc 0.8.34 and 0.8.35, and its negative control must diverge.
   - Bring branches up to date with `python3 scripts/rebase_pr_onto_main.py`.
3. **Gates.** Run Verity's gates as written in `AGENTS.md` and `CONTRIBUTING.md`, on the exact PR head:
   - `lake build`, `make check`, `make test-foundry`;
   - the differential campaigns;
   - the PrintAxioms check;
   - `turbo-lean pr-verify`.

   Do not weaken a check or a golden.
4. **PR**, one per feature:
   - "one idea per PR"; the description has Summary, Test Plan and Related Issues;
   - say "Port of `<sha>` from `acier/<branch>`";
   - link #3180, and close or reference the matching open issue (#2703, #2917, …);
   - tick the gap in #3180 when the PR merges.

**Suggested order:**
1. #2911, if it blocks.
2. I-1, from `cabfdff5`.
3. I-2.
4. I-6.
5. I-3, with `44f10770`.
6. I-4.
7. I-7.
8. I-8.
9. I-5, reconciled with `main`'s loop work.

## Rules

- **The client code is private.** Use only the generic fixtures in these commits and the examples in #3180. Never add
  client contract names, client source or links to private repositories in code, commits or PR text.
- No `sorry`, no new `axiom`, no `native_decide` outside smoke tests. Proofs under 30 lines; see Verity's
  `AGENTS.md`.
- Do not delete or rewrite the `acier/*` branches. A client project still pins them.
- End commit messages with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.

## Done when

Each of I-1 to I-8 is either merged into `main` through its own PR with a green CI, or recorded on #3180 as already
covered by `main`, with the survey evidence.

Moving the client project to `main` afterwards is not part of this handoff. It needs #2911 and a release tag.
