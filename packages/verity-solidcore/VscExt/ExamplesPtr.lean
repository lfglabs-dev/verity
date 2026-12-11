-- Generic library content. See README.md, section W2 (pointer preludes).
import VscExt.CertX

/-!
# A storage-pointer prelude and a checked statement, as one byte-level list (generic)

Solidity shape (generic; an ERC-7201 namespace holding a mapping of structs):

```solidity
struct Item { uint64 a; uint32 b; uint16 c; }
struct NS { mapping(uint256 => Item) items; uint256 total; }
function _ns() private pure returns (NS storage $) { assembly { $.slot := ROOT } }
function _item(uint256 id) internal view returns (Item storage r) { r = _ns().items[id]; }

function f(uint256 id, uint256 a, uint256 b, uint256 c, uint256 d) … {
    Item storage it = _item(id);           // the pointer prelude
    uint256 v = (a * b) * (c - d);         // W2: checked `*` over two effectful operands
}
```

SolidCore (the reference AST's lowering): `_ic_arg_0 = id; _ret__item_0 (uninitialised pointer);
_ret__item_0 := _item(_ic_arg_0); it = _ret__item_0; uint256 v = …`, the accessor body re-pointing
its return with `storageAliasAssignFromPath "_ret0" "_sol_hoist_0" [0, id]`. The via-IR model inlines
the accessor: `raw := ROOT; mstore(0, id); mstore(32, raw); p := keccak256(0, 64)`, then the checked
products.

The prelude is checked at the source level by the library's list checker (`LC`, certificate below:
`getter` for the ERC-7201 root, `aliasAssignPath` with `SCert.mapping 0 (member0 (root 0))`), and
lifted to the byte level by `LCX.mutList` (`stateEnvSafeXs`, `VscExt.SafeX`). The statement after it
is `StX.declMul` (W2). Both are certified as **one** list from the function's entry scope.
Decided by evaluating the checker (`rfl`).
-/

namespace VeritySolidCore.Direct.Ext.ExamplesPtr

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-- The namespace root (any constant below `2²⁵⁶`). -/
def ROOT : Nat := 123456789 * 256

def itemLay : StorageLayout :=
  .struct [.packedScalar 0 8 false .uint256, .packedScalar 8 4 false .uint256, .packedScalar 12 2 false .uint256]
def nsLay : StorageLayout := .struct [.mapping .uint256 itemLay, .packedScalar 0 32 false .uint256]

def cl (e : CExpr) : CExpr := .castOp .uintCleanup 256 e
def uninit : String := "__solidcore_uninitialized_storage_return"

/-- `_ns()`: the ERC-7201 getter. -/
def nsFn : InternalFunction :=
  { name := "_ns", params := [], returns := [⟨"$", .uint256, true⟩]
    body := .block [.skip, .block [.storageAliasAssignSlot "$" ROOT nsLay]] }

/-- `_item(id)`: `r = _ns().items[id]` (member `0` of the namespace, then the mapping entry). -/
def itemFnOf (member : Nat) : InternalFunction :=
  { name := "_item", params := [⟨"id", .uint256, false⟩]
    returns := [⟨"_ret0", .tuple [.uint256, .uint256, .uint256], true⟩]
    body := .block [.assign (.var "id") (cl (.var "id")), .skip,
      .block [.block [.storageAlias "_ret__ns_0" uninit,
        .captureReturn ["_ret__ns_0"] (.internalCall ["_ret__ns_0"] "_ns" []),
        .storageAliasFrom "_sol_hoist_0" "_ret__ns_0",
        .storageAliasAssignFromPath "_ret0" "_sol_hoist_0" [.word member, .var "id"],
        .returnValues []]]] }

def stOf (member : Nat) : DStatic :=
  { fields := [], errs := [], P := {}, table := [nsFn, itemFnOf member], checked := true }
def st : DStatic := stOf 0
def A : DAssume := { mappings := true }

/-- Entry scope of `f`: word locals `id a b c d`. -/
def S0 : DScope :=
  { locals := [⟨"id", "id", 256, false⟩, ⟨"ma", "a", 256, false⟩, ⟨"mb", "b", 256, false⟩,
               ⟨"mc", "c", 256, false⟩, ⟨"md", "d", 256, false⟩] }
def md : Mode := .callee [(.localVar "out", 256)]

/-- The model prelude (with the mapping key `key` and the namespace root `root`). -/
def preludeOf (key : MExpr) (root : Nat) : List MStmt :=
  [.letVar "raw" (.literal root), .mstore (.literal 0) key, .mstore (.literal 32) (.localVar "raw"),
   .letVar "p" (.keccak256 (.literal 0) (.literal 64))]

def lv (x : String) : MExpr := .localVar x
def cv (x : String) : CExpr := .var x

/-- The W2 statement `uint256 v = (a * b) * (c - d);` (model and SolidCore). -/
def msW2 : List MStmt :=
  mulTail "t1" (lv "ma") (lv "mb") ++ checkedSubTail "t2" (lv "mc") (lv "md") ++
    mulTail "t3" (lv "t1") (lv "t2") ++ [.letVar "mv" (lv "t3")]
def csW2 : CStmt :=
  .varDecl .uint256 "v" (some (.binary .mul (.binary .mul (cv "a") (cv "b")) (.binary .sub (cv "c") (cv "d"))))

def ms : List MStmt := preludeOf (lv "id") ROOT ++ msW2
def cs : List CStmt :=
  [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "id"))),
   .storageAlias "_ret__item_0" uninit,
   .captureReturn ["_ret__item_0"] (.internalCall ["_ret__item_0"] "_item" [.var "_ic_arg_0"]),
   .storageAliasFrom "it" "_ret__item_0",
   csW2]

/-- The prelude certificate (source level, the library's `LC`). -/
def lc : LC :=
  .cons 0 (.declAlias (.localVar "id") (.cleanup (.local 0)))
    (.cons 0 .aliasDecl
    (.cons 4 (.callPtr "p" itemLay [.loc ⟨"id", "_ic_arg_0", 256, false⟩]
      (.block (.cons 0 (.selfCleanup 0) (.cons 0 .skip (.exit (.block (.exit (.block
        (.getter "raw" (.cons 3 (.aliasAssignPath "p" (.mapping 0 (.member0 (.root 0)) (.loc 0)))
          (.exit (.retPtr 0))))))))))))
    (.cons 0 (.aliasFrom 0) .nil)))

/-- After the prelude, `_ic_arg_0` is the first scope local: `a b c d` are locals `2 … 5`. -/
def certW2 : EX := .mul 2 (.mul 0 (.lib (.local 2)) (.lib (.local 3))) (.sub 0 (.lib (.local 4)) (.lib (.local 5)))

def lcert : LCX := .mutList 4 4 lc (.item msW2.length (.declMul certW2) (.lca .nil))

/-- The prelude alone is accepted by the library's source-level checker … -/
theorem prelude_chkList : (chkList st A S0 md lc (ms.take 4) (cs.take 4)).isSome = true := by rfl

/-- … but not by the library's byte-level lift (`stateEnvSafeCStmtE` has no case for the accessor's
    `storageAliasAssignFromPath`); `stateEnvSafeXs` accepts it. -/
theorem prelude_stateEnvSafeX : stateEnvSafeXs st.table 24 (cs.take 4) = true := by rfl

/-- **Prelude + W2 statement as one byte-level list**, from `f`'s entry scope. -/
theorem ptrList_accepted : (chkListX st A [] S0 0 [] md lcert ms cs).isSome = true := by rfl

theorem ptrList_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkListX st A [] S0 0 [] md lcert ms cs = some o)
    (hmd : ModeOK md o.rv) :
    StmtListOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S0 o.S o.ft o.rv md ms cs :=
  chkListX_sound hX E lcert (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- **Mutant** (wrong mapping key): the model hashes the literal `7` instead of `id`. -/
theorem mutant_mappingKey_rejected :
    (chkListX st A [] S0 0 [] md lcert (preludeOf (.literal 7) ROOT ++ msW2) cs).isSome = false := by rfl

/-- **Mutant** (wrong member offset, model side): the model's mapping base is the namespace's
    member `1` (`ROOT + 1`), SolidCore's is member `0`. -/
theorem mutant_memberOffset_rejected :
    (chkListX st A [] S0 0 [] md lcert (preludeOf (lv "id") (ROOT + 1) ++ msW2) cs).isSome = false := by rfl

/-- **Mutant** (wrong member offset, SolidCore side): the accessor reads member `1` (a scalar). -/
theorem mutant_memberOffsetRef_rejected : (chkListX (stOf 1) A [] S0 0 [] md lcert ms cs).isSome = false := by
  rfl

end VeritySolidCore.Direct.Ext.ExamplesPtr
