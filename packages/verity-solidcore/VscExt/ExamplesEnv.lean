-- Generic library content. See README.md, section "Environment reads".
import VscExt.CertY
import VscExt.ExamplesPtr

/-!
# A packed-lane store of `uint32(block.timestamp)` after a pointer prelude (generic)

Solidity shape (the ERC-7201 namespace of `ExamplesPtr`; `Item.b` is the `uint32` lane at byte 8):

```solidity
Item storage it = _item(id);
it.b = uint32(block.timestamp);
```

The model's packed store: `s1 := timestamp & (2³² - 1); s2 := s1; s3 := s2; s4 := sload(p);
sstore(p, (s4 & clear) | (s3 & (2³² - 1)) << 64)`. The library's `storePacked` accepts the store at
the source level; the v2 byte-level lifts reject it (`noStateMutExprE` has no `Expr.env` case);
`StY.envPure` (`VscExt.SafeEnv`) lifts it. The prelude is the v2 `LCX.mutList`, embedded by
`LCY.pre`. Decided by evaluating the checker (`rfl`).
-/

namespace VscExt.ExamplesEnv

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext VscExt
open VeritySolidCore.Direct.Ext.ExamplesPtr (lc preludeOf ROOT S0 md nsFn itemFnOf cl)

set_option autoImplicit false

def st : DStatic :=
  { fields := [{ name := "_raw", ty := .uint256 }], errs := [], P := {}, table := [nsFn, itemFnOf 0],
    checked := true }
def A : DAssume := { mappings := true, usesTime := true }

/-- Clear mask of the 4-byte lane at byte offset `o`. -/
def clearAt (o : Nat) : Nat := 2 ^ 256 - 1 - (2 ^ 32 - 1) * 2 ^ (8 * o)

/-- The model's packed store of the 32-bit timestamp, shifted by `sh` bits, with clear mask `clr`. -/
def storeM (sh clr : Nat) : List VeritySolidCore.Direct.MStmt :=
  [.letVar "s1" (.bitAnd .blockTimestamp (.literal (2 ^ 32 - 1))), .letVar "s2" (.localVar "s1"),
   .letVar "s3" (.localVar "s2"), .letVar "s4" (.storageArrayElement "_raw" (.localVar "p")),
   .setStorageArrayElement "_raw" (.localVar "p")
     (.bitOr (.bitAnd (.localVar "s4") (.literal clr)) (.shl (.literal sh) (.bitAnd (.localVar "s3") (.literal (2 ^ 32 - 1)))))]

/-- SolidCore: `it.b = uintW(block.timestamp)`. -/
def storeC (w : Nat) : CStmt :=
  .assign (.index (.var "it") (.word 1)) (.castOp .uintCast w (cl (.env .blockTimestamp)))

def prelC : List CStmt :=
  [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "id"))),
   .storageAlias "_ret__item_0" "__solidcore_uninitialized_storage_return",
   .captureReturn ["_ret__item_0"] (.internalCall ["_ret__item_0"] "_item" [.var "_ic_arg_0"]),
   .storageAliasFrom "it" "_ret__item_0"]

def ms (sh clr : Nat) : List VeritySolidCore.Direct.MStmt := preludeOf (.localVar "id") ROOT ++ storeM sh clr
def cs (w : Nat) : List CStmt := prelC ++ [storeC w]

/-- The store's library certificate (source level). -/
def storeCert : StC :=
  .storePacked 3 (.letT (.letT (.letT (.castMask (.cleanup .blockTimestamp))))) (.member0 (.root 0))

/-- The v3 certificate: the prelude by v2's `mutList`, then the store by `envPure`. -/
def cert : LCY := .pre 4 4 (.mutList 4 4 lc (.lca .nil)) (.last (.envPure storeCert))

/-- **Accepted**: prelude + timestamp store as one byte-level list, from `f`'s entry scope. -/
theorem envStore_accepted : (chkListY st A [] S0 0 [] md cert (ms 64 (clearAt 8)) (cs 32)).isSome = true := by
  rfl

/-- … whereas the v2 lift (`mutPureX`, `noStateMutExprE`) rejects the store. -/
theorem envStore_v2_rejected : (chkListX st A [] S0 0 [] md (.mutList 4 4 lc (.last (.mutPureX storeCert)))
    (ms 64 (clearAt 8)) (cs 32)).isSome = false := by rfl

/-- The byte-level judgment. -/
theorem envStore_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkListY st A [] S0 0 [] md cert (ms 64 (clearAt 8)) (cs 32) = some o)
    (hmd : ModeOK md o.rv) :
    StmtListOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S0 o.S o.ft o.rv md (ms 64 (clearAt 8)) (cs 32) :=
  chkListY_sound hX E cert (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- **Mutant** (wrong lane): the model writes the lane at byte 9. -/
theorem mutant_lane_rejected : (chkListY st A [] S0 0 [] md cert (ms 72 (clearAt 9)) (cs 32)).isSome = false := by
  rfl

/-- **Mutant** (wrong width): SolidCore stores `uint16(block.timestamp)`. -/
theorem mutant_width_rejected : (chkListY st A [] S0 0 [] md cert (ms 64 (clearAt 8)) (cs 16)).isSome = false := by
  rfl

end VscExt.ExamplesEnv
