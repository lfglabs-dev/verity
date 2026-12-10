-- Generic library content. See README.md, section "Downcast guard and return".
import VscExt.Downcast

/-!
# `SafeCast.toUintN` as a callee body at the byte level (generic)

Solidity shape (the standard downcast; any width `0 < N < 256`):

```solidity
error E(uint8 bits, uint256 value);
function toUintN(uint256 value) internal pure returns (uintN) {
    if (value > type(uintN).max) { revert E(N, value); }
    return uintN(value);
}
uint256 x = …;  uint256 y;
y = toUintN(x);
```

The reference AST's lowering declares `E` as `(uint256, uint256)`, the model as `(uint8, uint256)`
(see `VscExt.Downcast`). The model inlines the callee and folds the narrowed return into the else
branch of its `if`. The call block is certified by `StX.callRet1` with the callee body
`[cleanup, skip, downcastCert N 0]`; the result is decided by evaluating the checker (`rfl`).
-/

namespace VscExt.ExamplesDowncast

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext VscExt

set_option autoImplicit false

def cl (e : CExpr) : CExpr := .castOp .uintCleanup 256 e

/-- SolidCore's guard-and-return block, with the guard bound `bound`, the error arguments `args`
    and the return cast width `rw` (the real shape: `bound = maxW N`, `args = [N, value]`, `rw = N`). -/
def blockOf (bound rw : Nat) (args : List CExpr) : CStmt :=
  .block [.ifElse (.binary .gt (cl (.var "value")) (cl (.word bound))) (.block [.revert "E" args]) .skip,
    .returnValues [.castOp .uintCast rw (cl (.var "value"))]]

def blockN (N : Nat) : CStmt := blockOf (maxW N) N [.word N, .var "value"]

def fnOf (body : CStmt) : InternalFunction :=
  { name := "toUintN", params := [⟨"value", .uint256, false⟩], returns := [⟨"_ret0", .uint256, false⟩]
    body := .block [.assign (.var "value") (cl (.var "value")), .skip, body] }

/-- The model (inlined callee, argument held in `mx`), with bound / mask `mx'` and arguments `args`. -/
def msOf (mx' : Nat) (args : List VeritySolidCore.Direct.MExpr) : List VeritySolidCore.Direct.MStmt :=
  [.letVar "c" (.gt (.localVar "mx") (.literal mx')), .letVar "r" (.literal 0),
   .ite (.localVar "c") [.requireError (.literal 0) "E" args, .assignVar "r" (.literal 0)]
     [.letVar "t" (.bitAnd (.localVar "mx") (.literal mx')), .assignVar "r" (.localVar "t")]]

def msN (N : Nat) : List VeritySolidCore.Direct.MStmt := msOf (maxW N) [.literal N, .localVar "mx"]

/-- The contract's error declarations: SolidCore `(uint256, uint256)`, the model `(uint8, uint256)`. -/
def P : Contract := { errorDecls := [⟨"E", 1234, [.uint256, .uint256]⟩] }
def stOf (body : CStmt) : DStatic :=
  { fields := [], errs := [⟨"E", [.uintN 8, .uint256]⟩], P := P, table := [fnOf body] }
/-- The declared assumption for `E`: the true widths `[8, 256]` (`errorAgrees_u8_u256`). -/
def A : DAssume := { errors := [("E", [8, 256])], reverts := true }
/-- The library's generic form `[256, 256]` (false for this declaration). -/
def Awide : DAssume := { errors := [("E", [256, 256])], reverts := true }

/-- The call site: `x` a word local (model `mx`), `y` declared. -/
def S : DScope := { locals := [⟨"mx", "x", 256, false⟩], envs := [("y", .lit 0)] }
def md : Mode := .callee [(.localVar "out", 256)]

def callBlock : CStmt :=
  .block [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "x"))), .varDecl .uint256 "_ret" none,
    .captureReturn ["_ret"] (.internalCall ["_ret"] "toUintN" [.var "_ic_arg_0"]),
    .assign (.var "y") (.var "_ret")]

def srcs : List ArgSrc := [.loc ⟨"mx", "_ic_arg_0", 256, false⟩]

/-- The callee body: cleanup, skip, then the downcast rule. -/
def bodyCert (x : StX) : StX :=
  .block (.item 0 (.mutPureX (.selfCleanup 0)) (.item 0 (.base .skip) (.last x)))

def certOf (N : Nat) (x : StX) : StX :=
  .block (.item 0 (.mutPureX (.declAlias (.localVar "mx") (.cleanup (.local 0))))
    (.item 0 (.mutPureX .declNone) (.item 3 (.callRet1 "r" N srcs [] (bodyCert x))
    (.item 0 (.mutPureX .assignAlias) (.lca .nil)))))

def certN (N : Nat) : StX := certOf N (downcastCert N 0)

/-- **Accepted** for `N = 64`. -/
theorem toUint64_accepted : (chkStX (stOf (blockN 64)) A [] S 0 [] md (certN 64) (msN 64) callBlock).isSome = true := by
  rfl

/-- **Accepted for a range of widths** (the rule is generic in `N`). -/
theorem widths_accepted : [1, 8, 16, 32, 40, 64, 96, 128, 160, 192, 224, 248, 255].all (fun N =>
    (chkStX (stOf (blockN N)) A [] S 0 [] md (certN N) (msN N) callBlock).isSome) = true := by rfl

/-- The caller's scope after the call: `y` holds the model's `r` with a **64-bit range fact**. -/
theorem toUint64_range :
    ((chkStX (stOf (blockN 64)) A [] S 0 [] md (certN 64) (msN 64) callBlock).map
      (fun o => o.S.locals.filter (·.c == "y"))) = some [⟨"r", "y", 64, false⟩] := by rfl

/-- The callee body satisfies the family's side conditions (`downcastShape`), with the callee's
    entry scope (`value` ↔ `mx`): the checker `chkDowncast` accepts it. -/
theorem toUint64_shape : (chkDowncast (stOf (blockN 64)) A [] (calleeScope (fnOf (blockN 64)).params srcs none [] [])
    0 [] (.callee [(.localVar "r", 64)]) 64 0 (msN 64) (blockN 64)).isSome = true := by rfl

/-- The byte-level judgment for the call block. -/
theorem toUint64_sound {X : DCtx} (hX : Conforms X (stOf (blockN 64)) A) {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} (E : ExecEnv X Adv0 ans) {o : OutE}
    (h : chkStX (stOf (blockN 64)) A [] S 0 [] md (certN 64) (msN 64) callBlock = some o)
    (hmd : ModeOK md o.rv) :
    StmtOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S o.S o.ft o.rv md (msN 64) callBlock :=
  chkStX_sound hX E (certN 64) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- **Mutant** (wrong width): SolidCore is `toUint64`, the model narrows to 32 bits. -/
theorem mutant_width_rejected :
    (chkStX (stOf (blockN 64)) A [] S 0 [] md (certN 64) (msN 32) callBlock).isSome = false := by rfl

/-- **Mutant** (wrong width, return): SolidCore guards 64 bits but returns `uint32(value)`. -/
theorem mutant_returnWidth_rejected : (chkStX (stOf (blockOf (maxW 64) 32 [.word 64, .var "value"])) A [] S 0 []
    md (certN 64) (msN 64) callBlock).isSome = false := by rfl

/-- **Mutant** (wrong bound): SolidCore guards `value > 2⁶⁴` (off by one). -/
theorem mutant_bound_rejected : (chkStX (stOf (blockOf (2 ^ 64) 64 [.word 64, .var "value"])) A [] S 0 []
    md (certN 64) (msN 64) callBlock).isSome = false := by rfl

/-- **Mutant** (error arguments swapped, on both sides): `E(value, 64)`. -/
def swappedC : CStmt := blockOf (maxW 64) 64 [.var "value", .word 64]
def swappedM : List VeritySolidCore.Direct.MStmt := msOf (maxW 64) [.localVar "mx", .literal 64]
theorem mutant_argsSwapped_rejected :
    (chkStX (stOf swappedC) A [] S 0 [] md (certN 64) swappedM callBlock).isSome = false := by rfl

/-- … and with the certificate swapped too: the value would be the `uint8` argument, which exceeds
    the declared width `8` (the bytes would not coincide), so it is rejected. -/
def swappedCert : StX :=
  .mutPureX (.block (.iteMerge 1 1 (.letT (.gt 0 (.cleanup (.local 0)) (.cleanup (.lit 64)))) 1
    (.block (.exit (.revertCustomArgs [(0, .local 0), (0, .lit 8)])))
    (.exit (.retCallee (.asgT (.letT (.castMask (.cleanup (.local 0)))))))))
theorem mutant_argsSwapped_anyCert_rejected :
    (chkStX (stOf swappedC) A [] S 0 [] md (certOf 64 swappedCert) swappedM callBlock).isSome = false := by rfl

/-- **Mutant** (assumption): the library's generic widths `[256, 256]` for `E` produce a context
    obligation that is false for this declaration; the family checker rejects them. -/
theorem mutant_wideAssumption_rejected : (chkDowncast (stOf (blockN 64)) Awide []
    (calleeScope (fnOf (blockN 64)).params srcs none [] []) 0 [] (.callee [(.localVar "r", 64)]) 64 0
    (msN 64) (blockN 64)).isSome = false := by rfl

end VscExt.ExamplesDowncast
