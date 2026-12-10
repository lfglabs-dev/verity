-- Generic library content. See README.md, sections "Void calls" and
-- "Restricted entry points".
import VscExt.EntryY
import VscExt.ExamplesEnv
import VeritySolidCore.Direct.Examples.Managed

/-!
# Void calls and `restricted` entry points with v3 bodies (generic)

**Void call** (`StY.callVoid`). The callee needs a v3 rule (`StY.envPure`, see `ExamplesEnv`):

```solidity
function _stamp(uint256 id) internal { Item storage it = _item(id); it.b = uint32(block.timestamp); }
_stamp(x);
```

**`restricted` entry point** (`chkFnAY`). The library's public `AccessManaged` example
(`VeritySolidCore.Direct.Examples.Managed`, `setQuota`), with the post-modifier body certified
as a v3 `StY` (`StY.captureVoid` around the v2 `LCX.mutList`) instead of the library's own body
certificate. The prologue, the modifier slice and the final `stop` are checked by the library
reasoning that `chkFnAY` reuses. Every result is decided in the kernel (`rfl` / `decide +kernel`).
-/

namespace VscExt.ExamplesEntry

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext VscExt
open VeritySolidCore.Direct.Ext.ExamplesPtr (preludeOf ROOT nsFn itemFnOf cl)
open VscExt.ExamplesEnv (prelC storeC storeM clearAt cert)

set_option autoImplicit false

/-! ## Void call -/

/-- `_stamp(id)`: the pointer prelude and the timestamp store of `ExamplesEnv`. -/
def stampFn : InternalFunction :=
  { name := "_stamp", params := [⟨"id", .uint256, false⟩], returns := [], body := .block (prelC ++ [storeC 32]) }

def stV : DStatic := { ExamplesEnv.st with table := [nsFn, itemFnOf 0, stampFn] }

/-- The call site: `x` a word local (model `id`). -/
def SV : DScope := { locals := [⟨"id", "x", 256, false⟩] }
def mdV : Mode := .callee []

def callC : CStmt :=
  .block [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "x"))),
    .captureReturn [] (.internalCall [] "_stamp" [.var "_ic_arg_0"])]

/-- The model (the callee inlined), with the lane shift `sh` and clear mask `clr`. -/
def msV (sh clr : Nat) : List VeritySolidCore.Direct.MStmt := preludeOf (.localVar "id") ROOT ++ storeM sh clr

def srcsV : List ArgSrc := [.loc ⟨"id", "_ic_arg_0", 256, false⟩]

/-- The certificate: the argument declaration (v2), then the void call whose body is the v3
    list certificate of `ExamplesEnv`. -/
def certV : StY :=
  .block (.item 0 (.x (.mutPureX (.declAlias (.localVar "id") (.cleanup (.local 0)))))
    (.last (.callVoid srcsV [] (.block cert))))

/-- **Accepted.** -/
theorem stampCall_accepted : (chkStY stV ExamplesEnv.A [] SV 0 [] mdV certV (msV 64 (clearAt 8)) callC).isSome = true := by
  rfl

/-- The byte-level judgment. -/
theorem stampCall_sound {X : DCtx} (hX : Conforms X stV ExamplesEnv.A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkStY stV ExamplesEnv.A [] SV 0 [] mdV certV (msV 64 (clearAt 8)) callC = some o)
    (hmd : ModeOK mdV o.rv) :
    StmtOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] SV o.S o.ft o.rv mdV (msV 64 (clearAt 8)) callC :=
  chkStY_sound hX E certV (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- **Mutant** (wrong lane): the model writes the lane at byte 9. -/
theorem mutant_stampLane_rejected :
    (chkStY stV ExamplesEnv.A [] SV 0 [] mdV certV (msV 72 (clearAt 9)) callC).isSome = false := by rfl

/-- **Mutant** (argument): the call passes `x` but the model inlines the callee on another local. -/
def SVother : DScope := { locals := [⟨"id", "x", 256, false⟩, ⟨"other", "z", 256, false⟩] }
def callZ : CStmt :=
  .block [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "z"))),
    .captureReturn [] (.internalCall [] "_stamp" [.var "_ic_arg_0"])]
theorem mutant_stampArg_rejected :
    (chkStY stV ExamplesEnv.A [] SVother 0 [] mdV certV (msV 64 (clearAt 8)) callZ).isSome = false := by rfl

/-! ## `restricted` entry point -/

open VeritySolidCore.Direct.Examples.Managed (certQuota quotaWrongSlot nMS nMD nCheck)
open VeritySolidCore.Direct.Examples.ImportedManagedCore (coreFn)

/-- The library body certificate's list (the post-modifier block). -/
def lcQuota : LC := match certQuota.body with | .captureVoid (.block lc) => lc | _ => .nil

/-- The post-modifier body as a v3 certificate. -/
def bodyY : StY := .captureVoid (.x (.block (.mutList 4 5 lcQuota (.lca .nil))))

def certY (nCk : String) : DFnCertAY :=
  ⟨certQuota.guards, certQuota.slLen, nMS, nMD, nCk, certQuota.params, certQuota.assume, [], bodyY, [], []⟩

/-- **Accepted** (kernel). -/
theorem setQuotaY_chk : chkFnAY Examples.Managed.st (certY nCheck) (Examples.Managed.body "setQuota")
    (coreFn "setQuota") = true := by
  decide +kernel

/-- **Mutant** (the library's): the model writes a different storage slot. -/
theorem mutant_quotaSlotY_rejected :
    chkFnAY Examples.Managed.st (certY nCheck) quotaWrongSlot (coreFn "setQuota") = false := by
  decide +kernel

/-- **Mutant**: the certificate names a different modifier check callee. -/
theorem mutant_checkCalleeY_rejected : chkFnAY Examples.Managed.st (certY nMS) (Examples.Managed.body "setQuota")
    (coreFn "setQuota") = false := by
  decide +kernel

end VscExt.ExamplesEntry
