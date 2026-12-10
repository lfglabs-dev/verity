-- Generic library content. See README.md, section "Downcast guard and return".
import VscExt.CertX
import VeritySolidCore.Direct.ErrorLemmas

/-!
# The downcast guard folded into the model's `if`, at the byte level (`VscExt.Downcast`)

`SafeCast.toUintN(value)` (any unsigned width `0 < N < 256`) lowers, in the reference AST, to

```
if (value > 2^N - 1) { revert E(N, value); }      // E(uint8 bits, uint256 value)
return uintN(value);
```

while the via-IR model folds the narrowed return into the else branch of one `if`:

```
let c := gt(m, 2^N - 1); let r := 0
if c { requireError(0, E, [N, m]); r := 0 } else { let t := m & (2^N - 1); r := t }
```

The statement boundaries differ, so no per-statement certificate exists. The direct layer relates
the two with the library's guard-folding list rule `LC.iteMerge` (the `if`'s then-branch against
the first `k` statements of the model's then-branch, which is dead after them; the statements after
the `if` against the model's else-branch). This module lifts that to the byte level for the downcast
family through `StX.mutPureX` (`stateEnvSafeX` on the SolidCore side, `mutSafeMStmts` on the model
side), so it is usable as the body of a callee under `StX.callRet1`.

**The error declaration.** The reference AST's lowering declares `E`'s fields as two 256-bit words
(`[uint256, uint256]`), while the source and the model declare the first one as `uint8`. Encoded
bytes therefore coincide **only** when the first argument is below `2⁸`. The rule requires exactly
that: the certificate checks the first argument against the 8-bit literal certificate (`ECert.lit 8`,
so `N < 2⁸`), and the declared assumption for `E` must be the widths `[8, 256]`
(`downcastShape`). The context obligation this produces, `ErrorAgrees X E [8, 256]`, is **true**
for the real declarations and is discharged by `errorAgrees_u8_u256`, which proves the two
encodings equal (selector from the `(uint8,uint256)` signature, then two words). The library's own
generic form, widths `[256, 256]`, would produce an obligation that is false for this declaration
(a first argument `≥ 2⁸` is masked by the model's `uint8` encoding); `downcastShape` rejects it.

Outcomes covered by the byte-level judgment:
* `value > 2^N - 1`: both sides revert, with equal bytes (`RevertAgrees`);
* otherwise: both return, the model's return variable holding `value` (`< 2^N`), so the caller
  (`StX.callRet1 r N …`) binds the result with an `N`-bit range fact.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## The error bytes: `E(uint8, uint256)` (model) against `E(uint256, uint256)` (SolidCore) -/

/-- The model's `uint8` argument encoding is the identity below `2⁸`. -/
theorem customErrorArgWord_u8 {w : Nat} (hw : w < 2 ^ 8) : customErrorArgWord (.uintN 8) w = w := by
  have hw256 : w < 2 ^ 256 := lt_trans hw (by norm_num)
  simp only [customErrorArgWord, Nat.mod_eq_of_lt hw256, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hw]

/-- The model's bytes for `E(a, b)` with `E(uint8, uint256)` and `a < 2⁸`. -/
theorem customErrorBytes_u8_u256 {X : DCtx} {name : String} {a b : Nat}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.uintN 8, .uint256]⟩])
    (ha : a < 2 ^ 8) (hb : b < 2 ^ 256) :
    customErrorBytes X.oracle X.errs name [a, b] =
      some ((wordBytes (oracleBytesHash X.oracle (name ++ "(uint8,uint256)").toUTF8.data.toList)).take 4 ++
        (wordBytes a ++ wordBytes b)) := by
  have hcb : customErrorArgWord .uint256 b = b := Nat.mod_eq_of_lt hb
  have hsig : name ++ "(" ++ String.intercalate "," ["uint8", "uint256"] ++ ")" =
      name ++ "(uint8,uint256)" := by
    rw [show String.intercalate "," ["uint8", "uint256"] = "uint8,uint256" from rfl,
      String.append_assoc, String.append_assoc]; rfl
  have hmap : [ParamType.uintN 8, .uint256].mapM customErrorScalarType = some ["uint8", "uint256"] := rfl
  simp only [customErrorBytes, hm, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, if_false, hmap, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, customErrorArgWord_u8 ha, hcb, oracleBytesHash]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, hsig]

/-- SolidCore's bytes for `E(a, b)` with `E(uint256, uint256)` (selector `sel`). -/
theorem encodeRevert_u256_u256 {X : DCtx} {name : String} {sel a b : Nat} {d : ErrorDecl}
    (hd : ABI.Contract.findErrorDecl? X.P name = some d) (hsel : d.selector = sel)
    (hf : d.fields = [Ty.uint256, Ty.uint256])
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle (name ++ "(uint8,uint256)") sel) :
    RevertAgrees X.P ((wordBytes (oracleBytesHash X.oracle
        (name ++ "(uint8,uint256)").toUTF8.data.toList)).take 4 ++ (wordBytes a ++ wordBytes b))
      (RevertData.custom name ([a, b].map Value.word)) := by
  show ABI.Contract.encodeRevertData? X.P (RevertData.custom name ([a, b].map Value.word)).untagFixedBytes = _
  rw [untag_custom, encodeRevertData_custom_uint256 X.P hd (by rw [hf]; rfl), hsel]
  unfold VeritySolidCore.Bridge.ErrorSelectorAgrees at hSel
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← hSel, List.map_append, List.map_append, ← encodeWord_wordBytes a, ← encodeWord_wordBytes b]

/-- **The error agreement at the true widths `[8, 256]`**: the model's `E(uint8, uint256)` and
    SolidCore's `E(uint256, uint256)` encode every argument pair `a < 2⁸`, `b < 2²⁵⁶` to the same
    bytes, given the Keccak fact of the `(uint8,uint256)` signature (`ErrorSelectorAgrees`, checked
    by evaluation for the real oracle). This discharges `Conforms.errors` for the entry
    `(E, [8, 256])` that `downcastShape` requires. -/
theorem errorAgrees_u8_u256 {X : DCtx} {name : String} {sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.uintN 8, .uint256]⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d) (hsel : d.selector = sel)
    (hf : d.fields = [Ty.uint256, Ty.uint256])
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle (name ++ "(uint8,uint256)") sel) :
    ErrorAgrees X name [8, 256] := by
  intro ws hfit
  match ws, hfit with
  | [a, b], ⟨ha, hb, _⟩ =>
      exact ⟨_, customErrorBytes_u8_u256 hm ha hb, encodeRevert_u256_u256 hd hsel hf hSel⟩

/-! ## The family's shape -/

/-- `2^N - 1`, the largest `uintN`. -/
def maxW (N : Nat) : Nat := 2 ^ N - 1

/-- SolidCore's guard-and-return block: `(N, E, value)`. -/
def downcastC? : CStmt → Option (Nat × String × String)
  | .block [.ifElse (.binary .gt (.castOp .uintCleanup 256 (.var v)) (.castOp .uintCleanup 256 (.word mx)))
      (.block [.revert name [.word n, .var v']]) .skip,
      .returnValues [.castOp .uintCast n' (.castOp .uintCleanup 256 (.var v''))]] =>
      if v == v' && v == v'' && n == n' && mx == maxW n then some (n, name, v) else none
  | _ => none

/-- The model's folded `if`: `(N, E, m)`. The statements after the `requireError` in the
    then-branch are dead (it always reverts) and are not inspected. -/
def downcastM? : List VeritySolidCore.Direct.MStmt → Option (Nat × String × String)
  | [.letVar c (.gt (.localVar m) (.literal mx)), .letVar r (.literal 0),
     .ite (.localVar c') (.requireError (.literal 0) name [.literal n, .localVar m'] :: _)
       [.letVar t (.bitAnd (.localVar m'') (.literal mx')), .assignVar r' (.localVar t')]] =>
      if c == c' && m == m' && m == m'' && r == r' && t == t' && mx == mx' && mx == maxW n then
        some (n, name, m)
      else none
  | _ => none

/-- **The family's side conditions**: both sides are the downcast to the same width `N` with
    `0 < N < 2⁸` (the bit count fits the declared `uint8`), the same error `E`, `value` is the scope
    local `i` linked to the model's `m`, and the declared assumption for `E` is exactly the widths
    `[8, 256]` (true for the real declarations, `errorAgrees_u8_u256`). -/
def downcastShape (A : DAssume) (S : DScope) (N i : Nat) (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Bool :=
  match downcastC? cs, downcastM? ms, S.locals[i]? with
  | some (n, name, v), some (n', name', m), some l =>
      n == N && n' == N && decide (0 < N) && decide (N < 2 ^ 8) && name == name' &&
        l.m == m && l.c == v && (A.errors.find? (·.1 == name)).map (·.2) == some [8, 256]
  | _, _, _ => false

/-! ## The certificate, the checker and its soundness -/

/-- The certificate (any `N`; `i` = the scope index of `value`): the library's `iteMerge` (condition
    `value > 2^N - 1` against the model's `let c`, one dead `let r := 0`, the `revert` against the
    first statement of the then-branch, the `return` against the else-branch), lifted by `mutPureX`. -/
def downcastCert (N i : Nat) : StX :=
  .mutPureX (.block (.iteMerge 1 1 (.letT (.gt 0 (.cleanup (.local i)) (.cleanup (.lit N)))) 1
    (.block (.exit (.revertCustomArgs [(0, .lit 8), (0, .local i)])))
    (.exit (.retCallee (.asgT (.letT (.castMask (.cleanup (.local i)))))))))

/-- The checker: the family's side conditions, then the extended checker on `downcastCert`. -/
def chkDowncast (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) (N i : Nat) (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option OutE :=
  if downcastShape A S N i ms cs then chkStX st A noAlias S cap sv md (downcastCert N i) ms cs else none

theorem downcastCert_noValueCall (N i : Nat) : (downcastCert N i).usesValueCall = false := rfl
theorem downcastCert_noSafeERC20 (N i : Nat) : (downcastCert N i).usesSafeERC20 = false := rfl

/-- **Soundness**: the byte-level statement judgment (revert with equal bytes, or return of the
    narrowed value under the callee mode). -/
theorem chkDowncast_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {N i : Nat} {ms : List VeritySolidCore.Direct.MStmt}
    {cs : CStmt} {o : OutE} (hmd : ModeOK md o.rv)
    (h : chkDowncast st A noAlias S cap sv md N i ms cs = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs := by
  unfold chkDowncast at h
  split at h
  · exact chkStX_sound hX E _ (fun h' => by rw [downcastCert_noValueCall] at h'; cases h')
      (fun h' => by rw [downcastCert_noSafeERC20] at h'; cases h') hmd h
  · cases h

end VscExt
