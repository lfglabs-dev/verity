-- Generic library content. See README.md, section W3 (shape 3).
import VscExt.ExamplesW3

/-!
# The full `Math.min` callee chain, with its call-site wrapper (generic)

Solidity shape (generic, a standard math library; the call site clamps a 16-bit value):

```solidity
function toUint(bool b) internal pure returns (uint256 u) { assembly { u := iszero(iszero(b)) } }
function ternary(bool condition, uint256 a, uint256 b) internal pure returns (uint256) {
    unchecked { return b ^ ((a ^ b) * toUint(condition)); }
}
function min(uint256 a, uint256 b) internal pure returns (uint256) { return ternary(a < b, a, b); }

uint16 x = …;  uint256 y;
y = min(x, CAP);          // CAP a uint16 constant: SolidCore sees `1 ? uint16(CAP) : uint16(CAP)`
```

SolidCore (the reference AST's lowering) declares the call arguments `_ic_arg_0 = x` and
`_ic_arg_1 = (1 ? uint16(CAP) : uint16(CAP))`. The via-IR model folds the second one away and
inlines the whole chain: `m1 := x & 0xffff; m2 := m1 < CAP; m3 := m1 ^ CAP; m4 := !!m2;
m5 := m3 * m4; m6 := CAP ^ m5`.

Certificates: the wrapper declaration is `StX.declEnv (.lit CAP) (.ternaryConst (.castFit (.lit 16)))`
(`VscExt.DeclEnv`); `min` and `ternary` are checked as callee bodies by `StX.callRet1`, the
`ternary` body by `StX.ternary`; the other statements by library certificates. Every result is
decided by evaluating the checker (`rfl`; the statement rules used are the kernel-evaluable
`StX.mutPureX` / `mutPure2X`, see `VscExt.SafeX`), then turned into the byte-level judgment by
`chkStX_sound`.
-/

namespace VeritySolidCore.Direct.Ext.ExamplesMin

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-- The cap (any `uint16` constant). -/
def K : Nat := 500

def cl (e : CExpr) : CExpr := .castOp .uintCleanup 256 e

/-- `ternary(bool condition, uint256 a, uint256 b)`, in the reference AST's lowering. -/
def ternFn : InternalFunction :=
  { name := "ternary", params := [⟨"condition", .bool, false⟩, ⟨"a", .uint256, false⟩, ⟨"b", .uint256, false⟩]
    returns := [⟨"_ret0", .uint256, false⟩]
    body := .block [.skip, .assign (.var "a") (cl (.var "a")), .assign (.var "b") (cl (.var "b")), .skip,
      .block [mathTernaryBody "condition" "a" "b" "_sol_hoist_0" "_ic_arg_0" "_ret_toUint_0" "toUint"]] }

/-- `min(uint256 a, uint256 b) = ternary(a < b, a, b)`, in the reference AST's lowering. -/
def minFn : InternalFunction :=
  { name := "min", params := [⟨"a", .uint256, false⟩, ⟨"b", .uint256, false⟩]
    returns := [⟨"_ret0", .uint256, false⟩]
    body := .block [.assign (.var "a") (cl (.var "a")), .assign (.var "b") (cl (.var "b")), .skip,
      .block [.varDecl .uint256 "_sol_hoist_0" none,
        .block [.varDecl .bool "_ic_arg_0" (some (.binary .lt (cl (.var "a")) (cl (.var "b")))),
          .varDecl .uint256 "_ic_arg_1" (some (cl (.var "a"))),
          .varDecl .uint256 "_ic_arg_2" (some (cl (.var "b"))),
          .varDecl .uint256 "_ret_ternary_0" none,
          .captureReturn ["_ret_ternary_0"] (.internalCall ["_ret_ternary_0"] "ternary"
            [.var "_ic_arg_0", .var "_ic_arg_1", .var "_ic_arg_2"]),
          .assign (.var "_sol_hoist_0") (.var "_ret_ternary_0")],
        .returnValues [cl (.var "_sol_hoist_0")]]] }

def st : DStatic := { fields := [], errs := [], P := {}, table := [ExamplesW3.toUintFn, ternFn, minFn] }
def A : DAssume := {}

/-- The call block at the call site, with the wrapper's two branches `ka` / `kb` and condition `k`. -/
def callBlockOf (k ka kb : Nat) : CStmt :=
  .block [.varDecl .uint256 "_ic_arg_0" (some (cl (.var "x"))),
    .varDecl .uint256 "_ic_arg_1" (some (.ternary (.word k) (.castOp .uintCast 16 (.word ka))
      (.castOp .uintCast 16 (.word kb)))),
    .varDecl .uint256 "_ret_min_0" none,
    .captureReturn ["_ret_min_0"] (.internalCall ["_ret_min_0"] "min" [.var "_ic_arg_0", .var "_ic_arg_1"]),
    .assign (.var "y") (.var "_ret_min_0")]

def callBlock : CStmt := callBlockOf 1 K K

/-- The model: the inlined chain. -/
def ms : List MStmt :=
  [.letVar "m1" (.bitAnd (.localVar "mx") (.literal 65535)),
   .letVar "m2" (.lt (.localVar "m1") (.literal K))] ++
  ternaryModel (.loc "m1") (.lit K) "m2" "m3" "m4" "m5" "m6"

/-- The call site's scope: `x` a 16-bit local, `y` declared (holds `0`). -/
def S : DScope := { locals := [⟨"mx", "x", 16, false⟩], envs := [("y", .lit 0)] }
def md : Mode := .callee [(.localVar "out", 16)]

/-- `T r;` (no initialiser): the library's `declNone`, lifted. -/
def dN : StX := (.mutPureX .declNone)

/-- `ternary`'s body (callee scope: `condition` ↔ `m2`, `a` ↔ `m1`, `b` the constant). -/
def srcsT : List ArgSrc := [.loc ⟨"m2", "_ic_arg_0", 1, false⟩, .loc ⟨"m1", "_ic_arg_1", 16, false⟩, .env (.lit K)]
def certT : StX :=
  .block (.item 0 (.base .skip) (.item 0 ((.mutPureX (.selfCleanup 1)))
    (.item 0 ((.mutPureX (.selfCleanupEnv 0))) (.item 0 (.base .skip) (.last (.block (.last .ternary)))))))

/-- `min`'s body (callee scope: `a` ↔ `m1`, `b` the constant). -/
def srcsM : List ArgSrc := [.loc ⟨"m1", "_ic_arg_0", 16, false⟩, .env (.lit K)]
def certM : StX :=
  .block (.item 0 ((.mutPureX (.selfCleanup 0))) (.item 0 ((.mutPureX (.selfCleanupEnv 0)))
    (.item 0 (.base .skip) (.last (.block (.item 0 dN (.item 5 (.block
      (.item 1 ((.mutPureX (.declBind (.lt 0 (.cleanup (.local 0)) (.cleanup (.envLocal 1))))))
      (.item 0 ((.mutPureX (.declAlias (.localVar "m1") (.cleanup (.local 1)))))
      (.item 0 ((.mutPureX (.declEnv (.lit K) (.cleanup (.envLocal 1)))))
      (.item 0 dN
      (.item 4 (.callRet1 "m6" 256 srcsT [] certT)
      (.item 0 ((.mutPureX .assignAlias)) (.lca .nil))))))))
      (.last ((.mutPure2X (.retCalleeMany [.cleanup (.local 0)])))))))))))

/-- The call block: the wrapper declaration by `StX.declEnv`, then the call to `min`. -/
def wrapCert : StX := .declEnv (.lit K) (.ternaryConst (.castFit (.lit 16)))
def certG : StX :=
  .block (.item 1 ((.mutPureX (.declBind (.mask 16 (.cleanup (.local 0))))))
    (.item 0 wrapCert (.item 0 dN (.item 5 (.callRet1 "m6" 256 srcsM [] certM)
      (.item 0 ((.mutPureX .assignAlias)) (.lca .nil))))))

theorem minChain_accepted : (chkStX st A [] S 0 [] md certG ms callBlock).isSome = true := by rfl

/-- The byte-level judgment for the whole call block (wrapper declaration + `min` → `ternary` →
    `toUint`), from the soundness of the extended checker. -/
theorem minChain_sound {X : DCtx} (hX : Conforms X st A) {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    (E : ExecEnv X Adv0 ans) {o : OutE} (h : chkStX st A [] S 0 [] md certG ms callBlock = some o)
    (hmd : ModeOK md o.rv) :
    StmtOKAE X Adv0 gas ans o.keepE 0 o.cap [] [] S o.S o.ft o.rv md ms callBlock :=
  chkStX_sound hX E certG (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hmd h

/-- The wrapper declaration alone (`declEnv`), after `_ic_arg_0`. -/
theorem wrapper_accepted :
    (chkDeclEnv st A S (.lit K) (.ternaryConst (.castFit (.lit 16))) []
      (.varDecl .uint256 "_ic_arg_1" (some (.ternary (.word 1) (.castOp .uintCast 16 (.word K))
        (.castOp .uintCast 16 (.word K)))))).isSome = true := by rfl

/-- A constant-false condition takes the second branch. -/
theorem wrapperElse_accepted : (chkStX st A [] S 0 [] md certG ms (callBlockOf 0 501 K)).isSome = true := by
  rfl

/-- **Mutant** (wrong constant): SolidCore's wrapper is `uint16(K + 1)`, the model inlines `K`. -/
theorem mutant_wrapperConst_rejected : (chkStX st A [] S 0 [] md certG ms (callBlockOf 1 (K + 1) (K + 1))).isSome = false := by
  rfl

/-- **Mutant** (wrong branch): a constant-false condition selects the branch that differs. -/
theorem mutant_wrapperBranch_rejected : (chkStX st A [] S 0 [] md certG ms (callBlockOf 0 K (K + 1))).isSome = false := by
  rfl

/-- **Mutant** (callee): `min` returns `ternary(b < a, a, b)` (the maximum). -/
def maxFn : InternalFunction :=
  { minFn with body := match minFn.body with
      | .block [s0, s1, s2, .block [h, .block (.varDecl ty x (some (.binary .lt l r)) :: rest), ret]] =>
          .block [s0, s1, s2, .block [h, .block (.varDecl ty x (some (.binary .lt r l)) :: rest), ret]]
      | b => b }
def stMax : DStatic := { st with table := [ExamplesW3.toUintFn, ternFn, maxFn] }
theorem mutant_minAsMax_rejected : (chkStX stMax A [] S 0 [] md certG ms callBlock).isSome = false := by rfl

end VeritySolidCore.Direct.Ext.ExamplesMin
