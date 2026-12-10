-- Generic library content. See README.md, section W2.
import VscExt.CertX

/-!
# W2 examples and mutants (hand-written minimal statement lists, generic names)

Solidity shapes (generic, checked arithmetic):

```solidity
uint256 x = (a * b) * (c * d);        // both operands of the outer `*` can overflow: Panic(0x11)
uint256 y = a * (c / d);              // left never fails, right may fail with Panic(0x12)
uint256 v = (a * b) * (c - d);        // product and difference, both Panic(0x11)
uint256 z = (p * q) * r;              // uint64 p, q, r: narrow checked products
```

The model is via-IR, so operands are evaluated left to right. SolidCore is legacy, so they are
evaluated right to left. The model lists are the importer's lowering: `mulTail` / `mulNTail` /
`divTail` followed by the binding `letVar`. Every example is decided by evaluating the checker
(`rfl`), then turned into the byte-level judgment by `chkDeclMul_sound`.
-/

namespace VeritySolidCore.Direct.Ext.ExamplesW2

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-- A checked context (Solidity ≥ 0.8, outside `unchecked`). -/
def st : DStatic := { fields := [], errs := [], P := {}, table := [], checked := true }
def A : DAssume := {}

/-- Word locals `a b c d` and 64-bit locals `p q r`. -/
def S : DScope :=
  { locals := [⟨"ma", "a", 256, false⟩, ⟨"mb", "b", 256, false⟩, ⟨"mc", "c", 256, false⟩,
               ⟨"md", "d", 256, false⟩, ⟨"mp", "p", 64, false⟩, ⟨"mq", "q", 64, false⟩,
               ⟨"mr", "r", 64, false⟩] }

def lv (x : String) : MExpr := .localVar x
def cv (x : String) : CExpr := .var x
def L (i : Nat) : EX := .lib (.local i)

/-! ## `uint256 x = (a * b) * (c * d);`: both operands effectful, same panic -/

def msBoth : List MStmt :=
  mulTail "t1" (lv "ma") (lv "mb") ++ mulTail "t2" (lv "mc") (lv "md") ++
    mulTail "t3" (lv "t1") (lv "t2") ++ [.letVar "mx" (lv "t3")]
def csBoth : CStmt :=
  .varDecl .uint256 "x" (some (.binary .mul (.binary .mul (cv "a") (cv "b"))
    (.binary .mul (cv "c") (cv "d"))))
def certBoth : EX := .mul 2 (.mul 0 (L 0) (L 1)) (.mul 0 (L 2) (L 3))

/-- The expression has mode `1`: it fails only with `Panic(0x11)`. -/
theorem both_expr :
    chkEX st A S certBoth (msBoth.dropLast) (lv "t3")
      (.binary .mul (.binary .mul (cv "a") (cv "b")) (.binary .mul (cv "c") (cv "d"))) =
      some (256, 1) := by rfl

theorem both_accepted :
    chkDeclMul st A S [] certBoth msBoth csBoth = some ((S.dropC "x").addLocal ⟨"mx", "x", 256, false⟩) := by
  rfl

theorem both_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas cap : Nat}
    {ans : Answerer} {noAlias : List String} {md : Mode} :
    StmtOKAE X Adv0 gas ans true cap cap noAlias [] S ((S.dropC "x").addLocal ⟨"mx", "x", 256, false⟩)
      true false md msBoth csBoth :=
  chkDeclMul_sound hX both_accepted

/-- The library's checker alone rejects it: `chkExpr`'s `.tail .mul` needs a non-reverting
    operand (`nl' || nr'`), and the inner products are not (`256 + 256 > 256`). -/
theorem both_library_rejects :
    chkExpr st A S (.tail .mul 2 (.tail .mul 0 (.local 0) (.local 1)) (.tail .mul 0 (.local 2) (.local 3)))
      (msBoth.dropLast) (lv "t3")
      (.binary .mul (.binary .mul (cv "a") (cv "b")) (.binary .mul (cv "c") (cv "d"))) = none := by
  rfl

/-- **Mutant** (unchecked vs checked): the model's unchecked product against SolidCore's checked one. -/
def msUnchecked : List MStmt :=
  [.letVar "mx" (.mul (.mul (lv "ma") (lv "mb")) (.mul (lv "mc") (lv "md")))]
theorem mutant_unchecked_rejected : chkDeclMul st A S [] certBoth msUnchecked csBoth = none := by rfl

/-- **Mutant** (context): the same lists in an `unchecked` context. -/
def stU : DStatic := { st with checked := false }
theorem mutant_uncheckedCtx_rejected : chkDeclMul stU A S [] certBoth msBoth csBoth = none := by rfl

/-! ## Order side condition: `a * (c / d)` accepted, `(a * b) * (c / d)` rejected -/

def msOne : List MStmt :=
  divTail .div "t2" (lv "mc") (lv "md") ++ mulTail "t3" (lv "ma") (lv "t2") ++ [.letVar "my" (lv "t3")]
def csOne : CStmt :=
  .varDecl .uint256 "y" (some (.binary .mul (cv "a") (.binary .div (cv "c") (cv "d"))))
def certOne : EX := .mul 0 (L 0) (.lib (.tail .div 0 (.local 2) (.local 3)))

theorem one_accepted :
    chkDeclMul st A S [] certOne msOne csOne = some ((S.dropC "y").addLocal ⟨"my", "y", 256, false⟩) := by
  rfl

/-- **Mutant** (operand order): both operands are effectful with *different* panics. On
    `a * b ≥ 2²⁵⁶, d = 0` the model fails with `Panic(0x11)` (left first) and SolidCore with
    `Panic(0x12)` (right first). Rejected. -/
def msTwo : List MStmt :=
  mulTail "t1" (lv "ma") (lv "mb") ++ divTail .div "t2" (lv "mc") (lv "md") ++
    mulTail "t3" (lv "t1") (lv "t2") ++ [.letVar "mw" (lv "t3")]
def csTwo : CStmt :=
  .varDecl .uint256 "w" (some (.binary .mul (.binary .mul (cv "a") (cv "b"))
    (.binary .div (cv "c") (cv "d"))))
def certTwo : EX := .mul 2 (.mul 0 (L 0) (L 1)) (.lib (.tail .div 0 (.local 2) (.local 3)))
theorem mutant_order_rejected : chkDeclMul st A S [] certTwo msTwo csTwo = none := by rfl

/-! ## `uint256 v = (a * b) * (c - d);`: a product and a difference, both `Panic(0x11)` -/

def msSub : List MStmt :=
  mulTail "t1" (lv "ma") (lv "mb") ++ checkedSubTail "t2" (lv "mc") (lv "md") ++
    mulTail "t3" (lv "t1") (lv "t2") ++ [.letVar "mv" (lv "t3")]
def csSub : CStmt :=
  .varDecl .uint256 "v" (some (.binary .mul (.binary .mul (cv "a") (cv "b"))
    (.binary .sub (cv "c") (cv "d"))))
def certSub : EX := .mul 2 (.mul 0 (L 0) (L 1)) (.sub 0 (L 2) (L 3))

theorem sub_accepted :
    chkDeclMul st A S [] certSub msSub csSub = some ((S.dropC "v").addLocal ⟨"mv", "v", 256, false⟩) := by
  rfl

/-- **Mutant** (operands of `-` swapped on one side): `d - c` in SolidCore. -/
def csSubSwapped : CStmt :=
  .varDecl .uint256 "v" (some (.binary .mul (.binary .mul (cv "a") (cv "b"))
    (.binary .sub (cv "d") (cv "c"))))
theorem mutant_subSwapped_rejected : chkDeclMul st A S [] certSub msSub csSubSwapped = none := by rfl

/-! ## Narrow: `uint256 z = (p * q) * r;` with `uint64 p, q, r` -/

def msNarrow : List MStmt :=
  mulNTail 64 "t1" (lv "mp") (lv "mq") ++ mulNTail 64 "t2" (lv "t1") (lv "mr") ++
    [.letVar "mz" (lv "t2")]
def csNarrow : CStmt :=
  .varDecl .uint256 "z" (some (.castOp .uintCleanup 64 (.binary .mul
    (.castOp .uintCleanup 64 (.binary .mul (cv "p") (cv "q"))) (cv "r"))))
def certNarrow : EX := .mulN 64 2 false (.mulN 64 0 false (L 4) (L 5)) (L 6)

theorem narrow_accepted :
    chkDeclMul st A S [] certNarrow msNarrow csNarrow =
      some ((S.dropC "z").addLocal ⟨"mz", "z", 64, false⟩) := by rfl

/-- **Mutant** (width): the SolidCore product is narrowed to 32 bits, the model checks 64. -/
def csNarrow32 : CStmt :=
  .varDecl .uint256 "z" (some (.castOp .uintCleanup 32 (.binary .mul
    (.castOp .uintCleanup 64 (.binary .mul (cv "p") (cv "q"))) (cv "r"))))
theorem mutant_width_rejected : chkDeclMul st A S [] certNarrow msNarrow csNarrow32 = none := by rfl

/-! ## In a statement list (byte-level list checker) -/

def mList : List MStmt := msBoth ++ msNarrow
def cList : List CStmt := [csBoth, csNarrow]
/-- After `x` is declared, its link is the first scope local: the narrow operands move to 5, 6, 7. -/
def lcert : LCX :=
  .item msBoth.length (.declMul certBoth)
    (.item msNarrow.length (.declMul (.mulN 64 2 false (.mulN 64 0 false (L 5) (L 6)) (L 7))) (.lca .nil))

theorem list_accepted : (chkListX st A [] S 0 [] (.callee []) lcert mList cList).isSome = true := by
  rfl

end VeritySolidCore.Direct.Ext.ExamplesW2
