# `VscExt`: Byte-Level Certificate Checker Extensions

`VscExt` is an additive Lean 4 library layered on top of `VeritySolidCore.Direct.Bytes`. It extends the byte-level certificate checker (`chkStmtE` / `chkListE`, judgments `StmtOKAE` / `StmtListOKAE`, and entry judgment `DirectAgreesE`) with additional statement rules, list-composition rules, flat value-field memory-struct rules (`VscExt.MemPure`–`VscExt.CertM`), two-word internal returns, signed `SafeCast.toIntN` / checked signed delta / void 2-`intN` external calls, wrapped inner body framing (`VscExt.CallRet2`–`VscExt.CertN`), headroom-aware `restricted` and unrestricted entry-point checkers (with logs-carrying conclusions), and public restatements of composition lemmas.

All proofs depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, or `partial` definitions. No new semantic assumptions are introduced beyond `VeritySolidCore`'s standard hypotheses (`Conforms`, `ExecEnv`, `ModeOK`, and optional `ValueCallFaithful` / `SafeERC20Env` when embedded certificates use them).

## Module Overview

| Module | Summary |
|---|---|
| `VscExt.Public` | Public restatements `X_pub` of `VeritySolidCore` composition lemmas |
| `VscExt.SafeX` | Structural storage-pointer safety `stateEnvSafeX` and byte-level lifts `stmtListOK_to_mutOKAEX` / `stmtOK_to_mutOKAEX` (kernel-reducible under `rfl` / `decide +kernel`) |
| `VscExt.IncDec` | Checked `++` / `--` on whole-word `uint256` storage locations (declaration and assignment forms) |
| `VscExt.Ternary` | Branchless `Math.ternary` lowering with linked 1-bit condition and local/literal operands |
| `VscExt.MulP`, `VscExt.CertMul` | Fixed-panic expression judgment `ExprOKP`, order-free composition (`mulMode`), and expression certificate checker `EX` / `chkEX` / `chkEX_sound` |
| `VscExt.DeclEnv` | Environment-bound declarations (`stmtOKStep_declEnvX`, `chkDeclEnv`) |
| `VscExt.CertX` | Statement/list checker layer `StX` / `LCX` (`chkStX` / `chkListX` and soundness) |
| `VscExt.Downcast` | Unsigned `SafeCast.toUintN` guard-and-return rule (`downcastCert`, `chkDowncast`) and `errorAgrees_u8_u256` |
| `VscExt.SafeEnv` | Environment-reading assignment/declaration lift (`envSafe` / `envPure`, `stmtOK_to_mutOKAE_env`) |
| `VscExt.CertY`, `VscExt.EntryY`, `VscExt.EntryFY`, `VscExt.EntryYLogs` | Checker layer `StY` / `LCY`, declared error width check `errWidthsOK`, and `restricted` / unrestricted entry checkers with logs-carrying conclusions (`directCertAYW_sound_logs`, `directCertEY_sound_logs`) |
| `VscExt.PtrGet`, `VscExt.CertZ`, `VscExt.EntryZ`, `VscExt.EntryFZ`, `VscExt.EntryZLogs`, `VscExt.GenPtr` | Storage-pointer getter calls (`storageAliasAssignFrom`, `SP` / `LP`, `chkPtrX`), layer `StZ` / `LCZ`, entry checkers, and untrusted generator `GenPtr` |
| `VscExt.CopyLink`, `VscExt.CertW`, `VscExt.EntryW`, `VscExt.EntryFW`, `VscExt.EntryWLogs`, `VscExt.GenPtr6`, `VscExt.GenCopy` | Model copy links (`SQ` / `LQ`, `copyOK`, `chkPtrXQ`), layer `StW` / `LCW`, entry checkers, and untrusted generators |
| `VscExt.MemPure`, `VscExt.MemFrame`, `VscExt.MemFrameSound`, `VscExt.MemProd`, `VscExt.MemStruct`, `VscExt.MemCalls`, `VscExt.CertM`, `VscExt.EntryM`, `VscExt.EntryFM`, `VscExt.EntryMLogs` | Flat value-field memory-struct layer (`MRel`, `SRelM`, `StmtOKM`, frozen-on-alias discipline, read-only consumer calls `memCallCons`, fresh-unique producer calls `memCallProd`), checker `StM` / `LCM`, and entry checkers |
| `VscExt.CallRet2` | Two-word, one-word, and void internal calls over `StmtOKM` (`callRet2`, `callRet1N`, `callVoidN`) with scalar and `.ptr` storage-pointer arguments, framed across live memory structs |
| `VscExt.SignedCore`, `VscExt.SignedDowncast`, `VscExt.SignedExtCall` | Signed custom-error byte agreement (`ErrorAgreesInt`, `errorAgrees_u8_i256`), signed-local layer `StmtOKN`, byte-aligned `SafeCast.toIntN`, checked signed delta `signedDiff(uintU, uintU) returns (intN)`, and void 2-`intN` external calls (`extCallVoidInt2`, `callVoidInt2`) |
| `VscExt.CertN`, `VscExt.EntryN`, `VscExt.EntryFN`, `VscExt.EntryNLogs` | Unified checker layer `StN` / `LCN` and headroom-aware `restricted` (`DFnCertAN`, `chkFnANW`, `directCertANW_sound_logs`) and unrestricted (`DFnCertEN`, `chkFnEN`, `directCertEN_sound_logs`) entry checkers |
| `VscExt.Examples*` | Kernel-decided (`rfl` / `decide +kernel`) positive examples and negative mutants covering every layer |

## Usage

Import `VscExt` (or the specific entry-checker module such as `VscExt.EntryNLogs` / `VscExt.EntryFN`) from `packages/verity-solidcore`:

```bash
cd packages/verity-solidcore
lake build VeritySolidCore VscExt
```

Typical workflow: construct or generate a certificate (`DFnCertEN` for unrestricted entry points, `DFnCertAN` with `chkFnANW` for OpenZeppelin 5 `AccessManaged.restricted` entry points), verify the checker returns `true` in the Lean kernel (`decide +kernel`), prove the modifier slice equality (`rfl` for canonical `ozModSlice` on `restricted` entries), and apply `directCertEN_sound_logs` or `directCertANW_sound_logs`.
