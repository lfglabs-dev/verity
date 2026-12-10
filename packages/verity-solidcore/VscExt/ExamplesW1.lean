-- Generic library content. See README.md, section W1.
import VscExt.CertX

/-!
# W1 examples and mutants (hand-written minimal statement lists, generic names)

Solidity shape (generic):

```solidity
struct Config { uint256 a; uint256 b; uint256 counter; }   // `$` = Config storage at slot 0
function next() internal returns (uint256 x) { x = ++$.counter; }   // assignment form
function take() internal returns (uint256) { uint256 y = $.counter--; ... }  // declaration form
```

The model lists are the importer's lowering (`incDecSlice` + the assignment copy); the SolidCore
statements are the reference AST. Every example is decided by evaluating the checker (`rfl`), and
then turned into the byte-level judgment by `chkIncDec_sound` / `chkListX_sound`.
-/

namespace VeritySolidCore.Direct.Ext.ExamplesW1

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-- One raw storage word field the model writes through. -/
def st : DStatic := { fields := [{ name := "_raw", ty := .uint256 }], errs := [], P := {}, table := [] }
def A : DAssume := {}

/-- `$` points at a 3-word struct at slot 0; the model constant `base = 0`; `x` is a word local. -/
def S : DScope :=
  { locals := [⟨"mx", "x", 256, false⟩]
    ptrs := [⟨"$", 0, .struct [.scalar .uint256, .scalar .uint256, .scalar .uint256], none⟩]
    consts := [("base", .lit 0)] }

/-- The model slot expression of `$.counter`. -/
def es : MExpr := .add (.localVar "base") (.literal 2)
/-- The SolidCore path of `$.counter`. -/
def cp : CExpr := .index (.var "$") (.word 2)

def sc : SCert := .member (.root 0)
def cert : StX := .incDec sc

/-! ## `x = ++$.counter;` (assignment form, prefix increment) -/

def mAssignInc : List MStmt :=
  incDecSlice .inc "_raw" "t0" "t1" "t3" "t2" es ++
    [.letVar "u" (.localVar "t2"), .assignVar "mx" (.localVar "u")]
def cAssignInc : CStmt := .assign (.var "x") (.incDec .add false (some (.uint 256)) cp)

theorem assignInc_accepted :
    chkIncDec st A S [] sc mAssignInc cAssignInc = some ((S.dropC "x").addLocal ⟨"mx", "x", 256, false⟩) := by
  rfl

theorem assignInc_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas cap : Nat}
    {ans : Answerer} {noAlias : List String} {md : Mode} :
    StmtOKAE X Adv0 gas ans true cap cap noAlias [] S ((S.dropC "x").addLocal ⟨"mx", "x", 256, false⟩)
      true false md mAssignInc cAssignInc :=
  chkIncDec_sound hX assignInc_accepted

/-- **Mutant** (inc vs dec): the model increments, SolidCore decrements — rejected. -/
def cAssignDec : CStmt := .assign (.var "x") (.incDec .sub false (some (.uint 256)) cp)
theorem mutant_incVsDec_rejected : chkIncDec st A S [] sc mAssignInc cAssignDec = none := by rfl

/-- **Mutant** (prefix vs postfix): the model copies the new value, SolidCore returns the old one. -/
def cAssignPostInc : CStmt := .assign (.var "x") (.incDec .add true (some (.uint 256)) cp)
theorem mutant_preVsPost_rejected : chkIncDec st A S [] sc mAssignInc cAssignPostInc = none := by rfl

/-- **Mutant** (unchecked step): the model's increment without the overflow guard — rejected. -/
def mAssignIncUnchecked : List MStmt :=
  [.letVar "t0" (.storageArrayElement "_raw" es), .letVar "t1" (.localVar "t0"),
   .letVar "t3" (.add (.localVar "t1") (.literal 1)),
   .letVar "t2" (.localVar "t3"), .setStorageArrayElement "_raw" es (.localVar "t2"),
   .letVar "u" (.localVar "t2"), .assignVar "mx" (.localVar "u")]
theorem mutant_unchecked_rejected :
    chkIncDec st A S [] sc mAssignIncUnchecked cAssignInc = none := by rfl

/-! ## `uint256 y = $.counter--;` (declaration form, postfix decrement) -/

def mDeclPostDec : List MStmt := incDecSlice .dec "_raw" "t0" "t1" "t3" "t2" es
def cDeclPostDec : CStmt := .varDecl .uint256 "y" (some (.incDec .sub true (some (.uint 256)) cp))

theorem declPostDec_accepted :
    chkIncDec st A S [] sc mDeclPostDec cDeclPostDec = some (S.addLocal ⟨"t1", "y", 256, false⟩) := by
  rfl

/-- **Mutant** (dec vs inc), declaration form. -/
def cDeclPostInc : CStmt := .varDecl .uint256 "y" (some (.incDec .add true (some (.uint 256)) cp))
theorem mutant_decl_decVsInc_rejected : chkIncDec st A S [] sc mDeclPostDec cDeclPostInc = none := by rfl

/-! ## In a statement list (byte-level list checker) -/

def mList : List MStmt := mAssignInc ++ mDeclPostDec
def cList : List CStmt := [cAssignInc, cDeclPostDec]
def lcert : LCX := .item 8 cert (.item 6 cert (.lca .nil))

theorem list_accepted :
    (chkListX st A [] S 0 [] (.callee []) lcert mList cList).isSome = true := by rfl

end VeritySolidCore.Direct.Ext.ExamplesW1
