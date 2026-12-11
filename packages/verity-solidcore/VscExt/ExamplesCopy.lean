-- Generic library content. See README.md, section "Parameter copies (v6)".
import VscExt.ExamplesGet

/-!
# A pointer getter whose model works on a COPY of the parameter (generic)

Same Solidity shape and SolidCore body as `VscExt.ExamplesGet`:

```solidity
function _get(uint256 id) internal view returns (Item storage it) {
    Item storage h = _item(id); it = h;
    if (it.c == 0) revert NotInit(id);
}
```

Here the model does not read the parameter's binding `id` directly. It first copies it,
`letVar idc := id`, and then uses `idc` for the nested getter's mapping key and the error argument.
That is the shape a via-IR model emits for the getter's parameter re-cleanup `id = uint256(id)`.

**No new rule.** The SolidCore re-cleanup `id = uint256(id)` is certified by the library's proved
`assignBind` rule against `letVar idc := id`. That rule relinks the SolidCore local `id` to the
model's fresh binding `idc`. Its side conditions are checked by `chkStmt`, and its soundness is
the library's `chkStmt_sound`:

* the model name `idc` is fresh: it is not the model name of any link still live after `id`'s old
  links are dropped (`!((S.dropC id).mnames.contains idc)`);
* the right-hand side is certified by `chkExpr` against the copied expression, so for a narrow type
  the copy carries the same cleaned value with the proved width bound (`cleanup` certificate);
* later, any SolidCore write to `id` drops the link (`dropC`), and any later model write to `idc`
  must pass the freshness / link checks of the rule that certifies it.

Positive example and mutants below. Each mutant is rejected for every placement of the model
counts in the certificate (the `(List.range _).all` forms).
-/

namespace VscExt.ExamplesCopy

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b
open VeritySolidCore.Direct.Ext.ExamplesPtr (ROOT itemLay cl uninit preludeOf lv msW2 csW2 certW2 S0 md)
open VscExt.ExamplesGet (st A cs itemBody reqCert getFnOf stOf)
open VscExt

set_option autoImplicit false

/-- The model: copy `id` into `idc`, then the nested getter keyed by `idc`, the field check
    reverting with `NotInit(idc)`, then the statement after the call. `mid` is inserted between the
    nested getter's prelude and the field check (the mutants' extra model statements). -/
def msWith (mid : List VeritySolidCore.Direct.MStmt) : List VeritySolidCore.Direct.MStmt :=
  [.letVar "idc" (lv "id")] ++ preludeOf (lv "idc") ROOT ++ mid ++
  [.letVar "t" (.bitAnd (.shr (.literal 96) (.storageArrayElement "_raw" (lv "p"))) (.literal 65535)),
   .requireError (.logicalNot (.eq (lv "t") (.literal 0))) "NotInit" [lv "idc"]] ++ msW2
def ms : List VeritySolidCore.Direct.MStmt := msWith []

/-- `_get`'s body certificate: `assignBind` for the re-cleanup (model count `nc`), the nested getter
    (`nk`), the field check (`nr`). -/
def getBodyX (key : String) (extra : LP → LP) (nc nk nr : Nat) : SP :=
  .block (.cons nc (.lib (.assignBind (.cleanup (.local 0)))) (extra <| .cons 0 (.lib .skip)
    (.cons (nk + nr) (.block
    (.cons 0 (.lib (.declAlias (.localVar key) (.cleanup (.local 0))))
    (.cons 0 (.lib .aliasDecl)
    (.cons nk (.callPtr "p" itemLay [.loc ⟨key, "_ic_arg_0", 256, false⟩] (.lib itemBody))
    (.cons 0 (.lib (.aliasFrom 0))
    (.cons 0 (.assignFrom 0)
    (.cons nr (.lib (.require reqCert)) .nil))))))) .nil)))
def getBody : Nat → Nat → Nat → SP := getBodyX "idc" id

/-- The caller's list certificate (`extra`: an extra statement certificate after the re-cleanup,
    `ne` its model count). -/
def lcertX (key : String) (extra : LP → LP) (ne nc nk nr : Nat) : LCZ :=
  .item 0 (.ptr (.lib (.declAlias (.localVar "id") (.cleanup (.local 0)))))
    (.item 0 (.ptr (.lib .aliasDecl))
    (.item (nc + ne + nk + nr) (.ptr (.callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩]
      (getBodyX key extra nc nk nr)))
    (.item 0 (.ptr (.lib (.aliasFrom 0)))
    (.last (.y (.x (.declMul certW2)))))))
def lcertOf (nc nk nr : Nat) : LCZ := lcertX "idc" id 0 nc nk nr
def lcert : LCZ := lcertOf 1 4 2

/-- **Accepted**: the getter (with the model's parameter copy) and the statement after it. -/
theorem copy_accepted : (chkListZ st A [] S0 0 [] md lcert ms cs).isSome = true := by rfl

theorem copy_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkListZ st A [] S0 0 [] md lcert ms cs = some o)
    (hmd : ModeOK md o.rv) :
    StmtListOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S0 o.S o.ft o.rv md ms cs :=
  chkListZ_sound hX E lcert (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- Every placement of the model counts `nc ∈ 0..2`, `nk ∈ 3..6`, `nr ∈ 1..4` is rejected. -/
def allRejected (st' : DStatic) (ms' : List VeritySolidCore.Direct.MStmt) (cs' : List CStmt) : Bool :=
  (List.range 3).all fun nc => (List.range 4).all fun k => (List.range 4).all fun r =>
    (chkListZ st' A [] S0 0 [] md (lcertOf nc (k + 3) (r + 1)) ms' cs').isSome == false

/-- **Mutant** (copy, then the copy reassigned): the model overwrites `idc := 7` before the check,
    so its error argument is no longer the parameter. -/
theorem mutant_copyReassigned_rejected : allRejected st (msWith [.assignVar "idc" (.literal 7)]) cs = true := by
  rfl

/-- **Mutant** (copy, then the copy shadowed): the model re-declares `letVar idc := 7`. -/
theorem mutant_copyShadowed_rejected : allRejected st (msWith [.letVar "idc" (.literal 7)]) cs = true := by
  rfl

/-- `_get` with the SolidCore source `id` reassigned (`id = 7`) after the re-cleanup. -/
def getFnSrc : InternalFunction :=
  { getFnOf "_sol_hoist_0" 2 "NotInit" with
    body := match (getFnOf "_sol_hoist_0" 2 "NotInit").body with
      | .block (a :: rest) => .block (a :: .assign (.var "id") (.word 7) :: rest)
      | b => b }
def stSrc : DStatic := { st with table := st.table.map fun f => if f.name == "_get" then getFnSrc else f }

/-- The model for the source-reassigned shape: the copy, then `idn := 7` (SolidCore's `id = 7`), the
    error argument `err`. -/
def msSrc (err : String) : List VeritySolidCore.Direct.MStmt :=
  [.letVar "idc" (lv "id"), .letVar "idn" (.literal 7)] ++ preludeOf (lv "idn") ROOT ++
  [.letVar "t" (.bitAnd (.shr (.literal 96) (.storageArrayElement "_raw" (lv "p"))) (.literal 65535)),
   .requireError (.logicalNot (.eq (lv "t") (.literal 0))) "NotInit" [lv err]] ++ msW2
/-- `id = 7` certified by `assignBind` against `letVar idn := 7`. -/
def extraSrc (l : LP) : LP := .cons 1 (.lib (.assignBind (.lit 256))) l

/-- Control: when the model reverts with the NEW value (`idn`), the same certificate is accepted. -/
theorem sourceReassigned_control_accepted :
    (chkListZ stSrc A [] S0 0 [] md (lcertX "idn" extraSrc 1 1 4 2) (msSrc "idn") cs).isSome = true := by rfl

/-- **Mutant** (copy, then the source reassigned): SolidCore sets `id = 7` and reverts with
    `NotInit(7)`; the model still passes the copy `idc` (the old value). Rejected for every count
    placement. -/
theorem mutant_sourceReassigned_rejected :
    ((List.range 3).all fun nc => (List.range 3).all fun ne => (List.range 4).all fun k => (List.range 4).all fun r =>
      (chkListZ stSrc A [] S0 0 [] md (lcertX "idn" extraSrc ne nc (k + 3) (r + 1)) (msSrc "idc") cs).isSome == false)
      = true := by rfl

end VscExt.ExamplesCopy
