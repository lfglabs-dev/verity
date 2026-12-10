-- Generic library content. See README.md, section "Model copy links (v6)".
import VscExt.CertW
import VscExt.ExamplesGet

/-!
# A model copy made inside a nested getter's slice (generic)

Same Solidity shape and SolidCore bodies as `VscExt.ExamplesGet`:

```solidity
error NotInit(uint256 id);
function _item(uint256 id) internal view returns (Item storage r) { … }    // nested getter
function _get(uint256 id) internal view returns (Item storage it) {
    Item storage h = _item(id); it = h;
    if (it.c == 0) revert NotInit(id);
}
```

The model inlines `_item` with its parameter re-cleanup as a COPY, `letVar idc := id`, keys the
mapping by `idc`, and `_get`'s revert passes `NotInit(idc)`. The copy is consumed inside the nested
call's model slice. In `_item`'s scope it is certified by the library's `assignBind` rule, which
relinks `_item`'s local `id` to `idc`. But that link dies with `_item`'s frame. In `_get`'s scope,
SolidCore's `id` is linked only to the model's `id`, so without a new rule the error argument
`idc` is rejected.

**Copy-link rule** (`VscExt.CopyLink`, `stmtOK_copyExt`): after the nested call's statement has
passed, its slice `[letVar idc := id] ++ prelude` gives the output scope a second link for
SolidCore's `id`, to the model's `idc` (`SQ.copy … 0 li`). The side conditions are those of
`copyOK`: an exact copy at the top level of the slice, the source link in the statement's output
scope, neither name assigned in the rest of the slice, `idc ≠ id`, and `idc` not already a linked
model name.

The positive example is below. Every mutant is rejected for every placement of the model counts
and every choice of the source-link index (`allRejected`). The side conditions are also checked
one by one on `copyOK`.
-/

namespace VscExt.ExamplesCopyLink

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b
open VeritySolidCore.Direct.Ext.ExamplesPtr (ROOT itemLay cl uninit preludeOf lv msW2 csW2 certW2 S0 md)
open VscExt.ExamplesGet (st A cs reqCert)
open VscExt

set_option autoImplicit false

/-- `_item`'s body certificate: the re-cleanup `id = uint256(id)` is `assignBind` against the
    copy (`letVar idc := id`); then `ExamplesGet.itemBody`, keyed by the relinked local. -/
def itemBodyC : StC :=
  .block (.cons 1 (.assignBind (.cleanup (.local 0))) (.cons 0 .skip (.exit (.block (.exit (.block
    (.getter "raw" (.cons 3 (.aliasAssignPath "p" (.mapping 0 (.member0 (.root 0)) (.loc 0)))
      (.exit (.retPtr 0))))))))))

/-- The model: `cp` (the copy) and the nested getter keyed by `idc`, then `mid`, the field check
    reverting with `NotInit(err)`, the statement after the call. -/
def msWith (cp : VeritySolidCore.Direct.MStmt) (mid : List VeritySolidCore.Direct.MStmt) (err : String) :
    List VeritySolidCore.Direct.MStmt :=
  [cp] ++ preludeOf (lv "idc") ROOT ++ mid ++
  [.letVar "t" (.bitAnd (.shr (.literal 96) (.storageArrayElement "_raw" (lv "p"))) (.literal 65535)),
   .requireError (.logicalNot (.eq (lv "t") (.literal 0))) "NotInit" [lv err]] ++ msW2
def copyStmt : VeritySolidCore.Direct.MStmt := .letVar "idc" (lv "id")
def ms : List VeritySolidCore.Direct.MStmt := msWith copyStmt [] "idc"

/-- `_get`'s body certificate: the nested call (model count `nk`), extended by the copy link (source
    link `li` of its output scope) when `cp`, then the field check (`nr`). -/
def getBodyQX (cp : Bool) (li nk nr : Nat) : SQ :=
  let call : SQ := .callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩] (.sp (.lib itemBodyC))
  .block (.cons 0 (.sp (.lib (.selfCleanup 0))) (.cons 0 (.sp (.lib .skip)) (.cons (nk + nr) (.block
    (.cons 0 (.sp (.lib (.declAlias (.localVar "id") (.cleanup (.local 0)))))
    (.cons 0 (.sp (.lib .aliasDecl))
    (.cons nk (if cp then .copy call 0 li else call)
    (.cons 0 (.sp (.lib (.aliasFrom 0)))
    (.cons 0 (.sp (.assignFrom 0))
    (.cons nr (.sp (.lib (.require reqCert))) .nil))))))) .nil)))

/-- The caller's list certificate. -/
def lcertX (cp : Bool) (li nk nr : Nat) : LCW :=
  .item 0 (.ptrq (.sp (.lib (.declAlias (.localVar "id") (.cleanup (.local 0))))))
    (.item 0 (.ptrq (.sp (.lib .aliasDecl)))
    (.item (nk + nr) (.ptrq (.callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩] (getBodyQX cp li nk nr)))
    (.item 0 (.ptrq (.sp (.lib (.aliasFrom 0))))
    (.last (.z (.y (.x (.declMul certW2))))))))
def lcertOf : Nat → Nat → Nat → LCW := lcertX true
def lcert : LCW := lcertOf 1 5 2

/-- **Accepted**: the getter (the copy made inside the nested getter's slice, used by the revert)
    and the statement after it. -/
theorem copyLink_accepted : (chkListW st A [] S0 0 [] md lcert ms cs).isSome = true := by rfl

theorem copyLink_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkListW st A [] S0 0 [] md lcert ms cs = some o)
    (hmd : ModeOK md o.rv) :
    StmtListOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S0 o.S o.ft o.rv md ms cs :=
  chkListW_sound hX E lcert (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- **Control**: without the copy link (the v5 pointer layer, same counts) the revert's argument
    `idc` is rejected. -/
theorem noCopyLink_rejected :
    (List.range 4).all (fun k => (List.range 4).all fun r =>
      (chkListW st A [] S0 0 [] md (lcertX false 0 (k + 4) (r + 1)) ms cs).isSome == false) = true := by rfl

/-- Every placement of the model counts `nk ∈ 4..7`, `nr ∈ 1..4` and source link `li ∈ 0..2`. -/
def allRejected (ms' : List VeritySolidCore.Direct.MStmt) : Bool :=
  (List.range 3).all fun li => (List.range 4).all fun k => (List.range 4).all fun r =>
    (chkListW st A [] S0 0 [] md (lcertOf li (k + 4) (r + 1)) ms' cs).isSome == false

/-- **Mutant** (copy, then the copy reassigned): `idc := 7` before the check. -/
theorem mutant_copyReassigned_rejected :
    allRejected (msWith copyStmt [.assignVar "idc" (.literal 7)] "idc") = true := by rfl

/-- **Mutant** (copy, then the copy shadowed): `letVar idc := 7` before the check. -/
theorem mutant_copyShadowed_rejected :
    allRejected (msWith copyStmt [.letVar "idc" (.literal 7)] "idc") = true := by rfl

/-- **Mutant** (not an exact copy: a mask): `letVar idc := id & (2^160 - 1)`. -/
theorem mutant_maskedCopy_rejected :
    allRejected (msWith (.letVar "idc" (.bitAnd (lv "id") (.literal (2 ^ 160 - 1)))) [] "idc") = true := by
  rfl

/-- **Mutant** (copy of another binding): `letVar idc := ma` (a linked local, not `id`). -/
theorem mutant_wrongSource_rejected :
    allRejected (msWith (.letVar "idc" (lv "ma")) [] "idc") = true := by rfl

/-! ## The side conditions one by one (`copyOK` on a statement's output scope and slice) -/

def S1 : DScope := { locals := [⟨"id", "id", 256, false⟩, ⟨"ma", "a", 256, false⟩] }

/-- Accepted: the copy at the head of the slice, nothing after it writes either name; the new link
    copies `c`, `bits` and `fb32` from the source link. -/
theorem copyOK_ok : copyOK S1 [.letVar "x" (lv "id"), .mstore (.literal 0) (lv "x")] 0 0 =
    some ⟨"x", "id", 256, false⟩ := by rfl
/-- `param` sources are exact copies too. -/
theorem copyOK_param : copyOK S1 [.letVar "x" (.param "id")] 0 0 = some ⟨"x", "id", 256, false⟩ := by rfl
/-- The copy reassigned later in the slice (`x ∈ asgL post`). -/
theorem copyOK_copyReassigned : copyOK S1 [.letVar "x" (lv "id"), .assignVar "x" (.literal 7)] 0 0 = none := by
  rfl
/-- The source reassigned later in the slice (`m ∈ asgL post`). -/
theorem copyOK_sourceReassigned : copyOK S1 [.letVar "x" (lv "id"), .assignVar "id" (.literal 7)] 0 0 = none := by
  rfl
/-- Reassigned inside a nested `ite` of the rest of the slice (structural `asgL`). -/
theorem copyOK_nestedReassigned :
    copyOK S1 [.letVar "x" (lv "id"), .ite (lv "ma") [.assignVar "x" (.literal 7)] []] 0 0 = none := by rfl
/-- Shadowing later in the slice. -/
theorem copyOK_shadowed : copyOK S1 [.letVar "x" (lv "id"), .letVar "x" (.literal 7)] 0 0 = none := by rfl
/-- The copy target already a linked model name (`x ∈ S'.mnames`). -/
theorem copyOK_targetLinked : copyOK S1 [.letVar "ma" (lv "id")] 0 0 = none := by rfl
/-- A self-copy (`x = m`). -/
theorem copyOK_selfCopy : copyOK S1 [.letVar "id" (lv "id")] 0 0 = none := by rfl
/-- The source link's model name differs from the copied binding. -/
theorem copyOK_wrongLink : copyOK S1 [.letVar "x" (lv "id")] 0 1 = none := by rfl
/-- A mask or a cleanup is not an exact copy. -/
theorem copyOK_masked :
    copyOK S1 [.letVar "x" (.bitAnd (lv "id") (.literal (2 ^ 160 - 1)))] 0 0 = none := by rfl
/-- Only a `letVar` at the given top-level index (an `assignVar` copy is not a fresh binding). -/
theorem copyOK_assignVar : copyOK S1 [.assignVar "x" (lv "id")] 0 0 = none := by rfl

end VscExt.ExamplesCopyLink
