-- Generic library content. See README.md, section W3.
import VscExt.CertX

/-!
# W3 examples and mutants (hand-written minimal statement lists, generic names)

Solidity shape (generic, the branchless ternary of a standard math library):

```solidity
function toUint(bool b) internal pure returns (uint256 u) { assembly { u := iszero(iszero(b)) } }
function ternary(bool c, uint256 a, uint256 b) internal pure returns (uint256) {
    unchecked { return b ^ ((a ^ b) * toUint(c)); }
}
```

The model list is the via-IR lowering `x := a ^ b; u := !!c; p := x * u; r := b ^ p`
(`ternaryModel`), returned through the callee result variable `r`. Every example is decided by
evaluating the checker (`rfl`) and turned into the byte-level judgment by `chkTernary_sound` /
`chkStX_sound`.
-/

namespace VeritySolidCore.Direct.Ext.ExamplesW3

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-- The `bool → uint256` conversion helper, in the reference AST's lowering. -/
def toUintFn : InternalFunction :=
  { name := "toUint", params := [⟨"bv", .bool, false⟩], returns := [⟨"uv", .uint256, false⟩]
    body := .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt "bv" "uv"])]] }

def st : DStatic := { fields := [], errs := [], P := {}, table := [toUintFn] }

/-- Callee scope: `c` is a 1-bit local, `a` and `b` word locals. -/
def S : DScope :=
  { locals := [⟨"mc", "c", 1, false⟩, ⟨"ma", "a", 256, false⟩, ⟨"mb", "b", 256, false⟩] }

def md : Mode := .callee [(.localVar "r", 256)]

/-- The model: `x := a ^ b; u := !!c; p := x * u; r := b ^ p`. -/
def ms : List MStmt := ternaryModel (.loc "ma") (.loc "mb") "mc" "x" "u" "p" "r"

/-- The reference body (`return b ^ ((a ^ b) * toUint(c))`). -/
def cs : CStmt := mathTernaryBody "c" "a" "b" "h" "arg" "ret" "toUint"

theorem ternary_accepted : chkTernary st S [] md ms cs = some () := by rfl

theorem ternary_sound {X : DCtx} {A : DAssume} (hX : Conforms X st A) {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias : List String} :
    StmtOKAE X Adv0 gas ans true cap cap noAlias [] S S false true md ms cs :=
  chkTernary_sound hX ternary_accepted

/-- Through the extended statement checker. -/
theorem ternary_chkStX : (chkStX st {} [] S 0 [] md .ternary ms cs).isSome = true := by rfl

/-- A literal operand (`ternary(c, a, 10)`): `b` is an environment constant. -/
def S2 : DScope :=
  { locals := [⟨"mc", "c", 1, false⟩, ⟨"ma", "a", 256, false⟩], envs := [("b", .lit 10)] }
def ms2 : List MStmt := ternaryModel (.loc "ma") (.lit 10) "mc" "x" "u" "p" "r"
theorem ternaryLit_accepted : chkTernary st S2 [] md ms2 cs = some () := by rfl

/-- **Mutant** (branches swapped in the reference): `return a ^ ((b ^ a) * toUint(c))`. -/
def csSwapped : CStmt := mathTernaryBody "c" "b" "a" "h" "arg" "ret" "toUint"
theorem mutant_swappedRef_rejected : chkTernary st S [] md ms csSwapped = none := by rfl

/-- **Mutant** (branches swapped in the model): the last step xors with `a` instead of `b`. -/
def msSwapped : List MStmt :=
  [.letVar "x" (.bitXor (.localVar "ma") (.localVar "mb")),
   .letVar "u" (.logicalNot (.logicalNot (.localVar "mc"))),
   .letVar "p" (.mul (.localVar "x") (.localVar "u")),
   .letVar "r" (.bitXor (.localVar "ma") (.localVar "p"))]
theorem mutant_swappedModel_rejected : chkTernary st S [] md msSwapped cs = none := by rfl

/-- **Mutant** (condition not a bool local): `c` declared as a word local. -/
def Sword : DScope :=
  { locals := [⟨"mc", "c", 256, false⟩, ⟨"ma", "a", 256, false⟩, ⟨"mb", "b", 256, false⟩] }
theorem mutant_wordCond_rejected : chkTernary st Sword [] md ms cs = none := by rfl

end VeritySolidCore.Direct.Ext.ExamplesW3
