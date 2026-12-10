-- Generic library content. See README.md, section "Pointer getters (v5)".
import VscExt.CertZ
import VscExt.ExamplesPtr

/-!
# A checked pointer getter with a nested getter call (generic)

Solidity shape (generic; the ERC-7201 namespace and `_item` of `VscExt.ExamplesPtr`):

```solidity
error NotInit(uint256 id);
function _get(uint256 id) internal view returns (Item storage it) {
    Item storage h = _item(id);            // a nested pointer-getter call
    it = h;                                // storageAliasAssignFrom
    if (it.c == 0) revert NotInit(id);     // a field check through the pointer
}
function f(uint256 id, uint256 a, uint256 b, uint256 c, uint256 d) … {
    Item storage p = _get(id);
    uint256 v = (a * b) * (c - d);
}
```

SolidCore keeps both getters as internal calls; the via-IR model inlines them:
`raw := ROOT; mstore(0, id); mstore(32, raw); p := keccak256(0, 64);
 t := ((sload p) >> 96) & 0xffff; requireError(!(t == 0), NotInit, [id])`, then the checked products.

`_get`'s body is certified by `SP` (`VscExt.PtrGet`): the nested call is the library's `callPtr`
(certificate of `VscExt.ExamplesPtr`), `it = h` is `SP.assignFrom`, the check is the library's
`require` with a packed-field read through the pointer. Both outcomes are covered by the byte-level
judgment: the revert (`NotInit(id)`, agreeing bytes) and the fall-through, after which the caller's
pointer local `p` is linked to the model's slot binding `p` (`get_ptrLinked`).
Decided by evaluating the checker (`rfl`).
-/

namespace VscExt.ExamplesGet

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b
open VeritySolidCore.Direct.Ext.ExamplesPtr (ROOT itemLay cl uninit nsFn itemFnOf preludeOf lv msW2 csW2
  certW2 S0 md)
open VscExt

set_option autoImplicit false

/-- The field check (member `fld`, error `err`). -/
def checkOf (fld : Nat) (err : String) : CStmt :=
  .requireCustom (.binary .ne (.index (.var "it") (.word fld)) (.word 0)) err [.var "id"]

/-- `_get(id)`, re-pointing its named return from `src` and checking member `fld` with `err`. -/
def getFnOf (src : String) (fld : Nat) (err : String) : InternalFunction :=
  { name := "_get", params := [⟨"id", .uint256, false⟩]
    returns := [⟨"it", .tuple [.uint256, .uint256, .uint256], true⟩]
    body := .block [.assign (.var "id") (cl (.var "id")), .skip,
      .block [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "id"))),
        .storageAlias "_ret__item_0" uninit,
        .captureReturn ["_ret__item_0"] (.internalCall ["_ret__item_0"] "_item" [.var "_ic_arg_0"]),
        .storageAliasFrom "_sol_hoist_0" "_ret__item_0",
        .storageAliasAssignFrom "it" src,
        checkOf fld err]] }

def stOf (src : String) (fld : Nat) (err : String) : DStatic :=
  { fields := [{ name := "_raw", ty := .uint256 }], errs := [⟨"NotInit", [.uint256]⟩], P := {},
    table := [nsFn, itemFnOf 0, getFnOf src fld err], checked := true }
def st : DStatic := stOf "_sol_hoist_0" 2 "NotInit"
def A : DAssume := { mappings := true, errors := [("NotInit", [256])] }

/-- The model's field check: member `c` (byte offset 12, 2 bytes) of the slot `p`, read into a temporary. -/
def reqOf (err : String) : List VeritySolidCore.Direct.MStmt :=
  [.letVar "t" (.bitAnd (.shr (.literal 96) (.storageArrayElement "_raw" (lv "p"))) (.literal 65535)),
   .requireError (.logicalNot (.eq (lv "t") (.literal 0))) err [lv "id"]]

def msOf (key : VeritySolidCore.Direct.MExpr) (err : String) : List VeritySolidCore.Direct.MStmt := preludeOf key ROOT ++ reqOf err ++ msW2
def ms : List VeritySolidCore.Direct.MStmt := msOf (lv "id") "NotInit"
def cs : List CStmt :=
  [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "id"))),
   .storageAlias "_ret__get_0" uninit,
   .captureReturn ["_ret__get_0"] (.internalCall ["_ret__get_0"] "_get" [.var "_ic_arg_0"]),
   .storageAliasFrom "p" "_ret__get_0",
   csW2]

/-- `_item`'s body certificate (as in `VscExt.ExamplesPtr`). -/
def itemBody : StC :=
  .block (.cons 0 (.selfCleanup 0) (.cons 0 .skip (.exit (.block (.exit (.block
    (.getter "raw" (.cons 3 (.aliasAssignPath "p" (.mapping 0 (.member0 (.root 0)) (.loc 0)))
      (.exit (.retPtr 0))))))))))

/-- The field check: `it.c != 0` against the model's packed read of the slot `p`. -/
def reqCert : ECert := .cmp .ne 1 (.letT (.packed "_raw" 12 2 (.member0 (.root 0)))) (.lit 256)

/-- `_get`'s body certificate (`pi`: the pointer `it` is re-pointed from). -/
def getBodyOf (pi : Nat) : SP :=
  .block (.cons 0 (.lib (.selfCleanup 0)) (.cons 0 (.lib .skip) (.cons 6 (.block
    (.cons 0 (.lib (.declAlias (.localVar "id") (.cleanup (.local 0))))
    (.cons 0 (.lib .aliasDecl)
    (.cons 4 (.callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩] (.lib itemBody))
    (.cons 0 (.lib (.aliasFrom 0))
    (.cons 0 (.assignFrom pi)
    (.cons 2 (.lib (.require reqCert)) .nil))))))) .nil)))

/-- The caller's list certificate. -/
def lcertOf (pi : Nat) : LCZ :=
  .item 0 (.ptr (.lib (.declAlias (.localVar "id") (.cleanup (.local 0)))))
    (.item 0 (.ptr (.lib .aliasDecl))
    (.item 6 (.ptr (.callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩] (getBodyOf pi)))
    (.item 0 (.ptr (.lib (.aliasFrom 0)))
    (.last (.y (.x (.declMul certW2)))))))
def lcert : LCZ := lcertOf 0

/-- **The getter call and the statement after it, as one byte-level list** from `f`'s entry scope. -/
theorem get_accepted : (chkListZ st A [] S0 0 [] md lcert ms cs).isSome = true := by rfl

theorem get_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkListZ st A [] S0 0 [] md lcert ms cs = some o)
    (hmd : ModeOK md o.rv) :
    StmtListOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S0 o.S o.ft o.rv md ms cs :=
  chkListZ_sound hX E lcert (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- After the getter, the caller's pointer `p` is linked to the model's slot binding `p`. -/
theorem get_ptrLinked :
    ((chkListZ st A [] S0 0 [] md lcert ms cs).map fun o =>
      o.S.ptrs.any fun q => q.c == "p" && q.src == some "p" && q.slot == 0) = some true := by rfl

/-- **Mutant** (wrong field checked): SolidCore checks member `b` (index 1), the model member `c`. -/
theorem mutant_wrongField_rejected :
    (chkListZ (stOf "_sol_hoist_0" 1 "NotInit") A [] S0 0 [] md lcert ms cs).isSome = false := by rfl

/-- **Mutant** (wrong error): SolidCore reverts with `Other(id)`, the model with `NotInit(id)`. -/
theorem mutant_wrongError_rejected :
    (chkListZ (stOf "_sol_hoist_0" 2 "Other") A [] S0 0 [] md lcert ms cs).isSome = false := by rfl

/-- **Mutant** (pointer re-pointed from the wrong local): `it = it` (the uninitialised return), for
    every choice of the certificate's pointer index. -/
theorem mutant_wrongSource_rejected :
    (List.range 4).all (fun pi =>
      (chkListZ (stOf "it" 2 "NotInit") A [] S0 0 [] md (lcertOf pi) ms cs).isSome == false) = true := by
  rfl

/-- **Mutant** (nested getter with the wrong key): the model hashes the literal `7` instead of `id`. -/
theorem mutant_nestedKey_rejected :
    (chkListZ st A [] S0 0 [] md lcert (msOf (.literal 7) "NotInit") cs).isSome = false := by rfl

end VscExt.ExamplesGet
