-- Generic library content. See README.md.
import VscExt.IncDec
import VscExt.Ternary
import VscExt.CertMul
import VscExt.DeclEnv
import VscExt.SafeX
import VeritySolidCore.Direct.CertStmtSound

/-!
# Extended byte-level certificate checker (`VscExt.CertX`)

Statement (`StX`) and list (`LCX`) certificates layered over the library's byte-level checker
(`chkStmtE` / `chkListE`, `VeritySolidCore.Direct.Bytes.CertFnE`). Library certificates are
embedded (`StX.base`, `LCX.lca`, `LCX.seg`); the rules of this library are added; and callee bodies
of internal calls are checked by this extended checker (`StX.callRet1`), so a new rule can be used
inside a callee.

`StX`:
* `base c` — one statement, by the library's `chkStmtE`;
* `incDec sc` — **W1**: `uint256 x = ±±$.p;`, `uint256 x = $.p±±;`, `x = ±±$.p;`, `x = $.p±±;` on a
  whole-word `uint256` location `$.p` reached by the slot certificate `sc`;
* `ternary` — **W3**: the `Math.ternary` unchecked body against the model's inlined branchless
  `b ^ ((a ^ b) * !!c)`, operands being model locals or literals;
* `declMul c` — **W2**: `T x = e;` with `e` checked by the expression certificate `c` (`EX`, checked
  `*` over effectful operands under the operand-order side condition);
* `block b` — a SolidCore block, its statements by `b`;
* `callRet1 mret retBits srcs noAliasC body` — an internal call returning one word (as the library's
  `StCA.callRet1`), the callee body checked by `body`;
* `declEnv w c` — `T x = e;` with no model statement, `x` bound to the environment value `w`
  (e.g. a constant-condition ternary), lifted from SolidCore's step (`VscExt.DeclEnv`);
* `mutPureX c` / `mutPure2X c` — the library's `mutPure` / `mutPure2` with `stateEnvSafeX` (adds
  storage-pointer re-assignment; structural, so certificates are decided by the kernel).

`LCX`:
* `lca c` — the rest of the list, by the library's `chkListE`;
* `seg nM nC c t` — a closed prefix (`nM` model / `nC` SolidCore statements) by `chkListE`, then `t`;
* `mutList nM nC lc t` — a closed prefix checked at the source level by the library's `chkList`
  (certificate `lc`) and lifted by `stmtListOK_to_mutOKAEX`: `mutSafeMStmts` model side,
  `stateEnvSafeXs` SolidCore side (storage-pointer preludes, `VscExt.SafeX`); then `t`;
* `item n x t` — one statement against `n` model statements by `x` (falling through), then `t`;
* `last x` — the final statement against all remaining model statements (any outcome).

`chkStX_sound` / `chkListX_sound` give the library's byte-level judgments `StmtOKAE` /
`StmtListOKAE`, so the result plugs into every consumer of those judgments.
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.D15b

open private chkStmtE_callRet1_step from VeritySolidCore.Direct.Bytes.CertFnESound

set_option autoImplicit false

/-! ## Views -/

def IncDecK.ofOp : BinaryOp → Option IncDecK
  | .add => some .inc
  | .sub => some .dec
  | _ => none

theorem IncDecK.ofOp_eq {op : BinaryOp} {k : IncDecK} (h : IncDecK.ofOp op = some k) : k.op = op := by
  unfold IncDecK.ofOp at h; split at h <;> cases h <;> rfl

/-- `uint256 x = <incDec op post (cleanup uint256) cp>;` -/
def incDecDeclView : CStmt → Option (String × BinaryOp × Bool × CExpr)
  | .varDecl .uint256 x (some (.incDec op post (some (.uint 256)) cp)) => some (x, op, post, cp)
  | _ => none

theorem incDecDeclView_eq {cs : CStmt} {x : String} {op : BinaryOp} {post : Bool} {cp : CExpr}
    (h : incDecDeclView cs = some (x, op, post, cp)) :
    cs = .varDecl .uint256 x (some (.incDec op post (some (.uint 256)) cp)) := by
  unfold incDecDeclView at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  · cases h

/-- `x = <incDec op post (cleanup uint256) cp>;` -/
def incDecAssignView : CStmt → Option (String × BinaryOp × Bool × CExpr)
  | .assign (.var x) (.incDec op post (some (.uint 256)) cp) => some (x, op, post, cp)
  | _ => none

theorem incDecAssignView_eq {cs : CStmt} {x : String} {op : BinaryOp} {post : Bool} {cp : CExpr}
    (h : incDecAssignView cs = some (x, op, post, cp)) :
    cs = .assign (.var x) (.incDec op post (some (.uint 256)) cp) := by
  unfold incDecAssignView at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  · cases h

/-- Recognise the decrement slice. -/
def unDecSlice : List MStmt → Option (String × String × String × String × String × MExpr)
  | [.letVar t0 (.storageArrayElement raw es),
     .letVar t1 (.localVar t0'),
     .letVar t3 (.literal 0),
     .ite (.lt (.localVar t1') (.literal 1))
       [.panic .arithmeticOverflow]
       [.assignVar t3' (.sub (.localVar t1'') (.literal 1))],
     .letVar t2 (.localVar t3''),
     .setStorageArrayElement raw' es' (.localVar t2')] =>
      if t0' == t0 && t1' == t1 && t1'' == t1 && t3' == t3 && t3'' == t3 && raw' == raw &&
         t2' == t2 && MV.mexprEq es es' then
        some (raw, t0, t1, t3, t2, es)
      else none
  | _ => none

theorem unDecSlice_eq {ms : List MStmt} {raw t0 t1 t3 t2 : String} {es : MExpr}
    (h : unDecSlice ms = some (raw, t0, t1, t3, t2, es)) :
    ms = incDecSlice .dec raw t0 t1 t3 t2 es := by
  unfold unDecSlice at h
  split at h
  · split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hes⟩ := heq
      rw [MV.mexprEq_sound hes]; rfl
    · cases h
  · cases h

/-- Recognise an increment or decrement slice. -/
def unIncDecSlice (ms : List MStmt) :
    Option (IncDecK × String × String × String × String × String × MExpr) :=
  match unIncDecTail ms with
  | some r => some (.inc, r)
  | none => (unDecSlice ms).map (fun r => (.dec, r))

theorem unIncDecSlice_eq {ms : List MStmt} {k : IncDecK} {raw t0 t1 t3 t2 : String} {es : MExpr}
    (h : unIncDecSlice ms = some (k, raw, t0, t1, t3, t2, es)) :
    ms = incDecSlice k raw t0 t1 t3 t2 es := by
  unfold unIncDecSlice at h
  split at h
  · rename_i r hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [unIncDecTail_eq hr]; rfl
  · cases hd : unDecSlice ms with
    | none => rw [hd] at h; cases h
    | some r =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact unDecSlice_eq hd

/-- Recognise the assignment-form copy: `u := r; m := u` (fresh `letVar` or `assignVar`). -/
def unBindTail : List MStmt → Option (String × String × String)
  | [.letVar u (.localVar r), .letVar m (.localVar u')] => if u' == u then some (u, r, m) else none
  | [.letVar u (.localVar r), .assignVar m (.localVar u')] => if u' == u then some (u, r, m) else none
  | _ => none

theorem unBindTail_eq {ms : List MStmt} {u r m : String} (h : unBindTail ms = some (u, r, m)) :
    ∃ sb, ms = [.letVar u (.localVar r), sb] ∧ MBinds sb m (.localVar u) := by
  unfold unBindTail at h
  split at h
  · split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl, Or.inl rfl⟩
    · cases h
  · split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl, Or.inr rfl⟩
    · cases h
  · cases h

/-! ## W1: the `incDec` rule checker -/

/-- Side conditions shared by both `incDec` forms. -/
def incDecSide (st : DStatic) (A : DAssume) (S : DScope) (lay : StorageLayout) (post : Bool)
    (raw t0 t1 t3 t2 : String) (es : MExpr) : Bool :=
  isScalarLay lay && rawFieldOk st.fields raw && st.checked && !A.cleanBoolSlots &&
    S.smallArr.isEmpty && !(S.mnames.contains t0) && !(S.mnames.contains t1) &&
    !(S.mnames.contains t3) && !(S.mnames.contains t2) && t1 != t3 && (!post || t1 != t2) &&
    exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es

/-- **W1 checker**: the scope after the statement (which always falls through). -/
def chkIncDec (st : DStatic) (A : DAssume) (S : DScope) (sv : List String) (sc : SCert)
    (ms : List MStmt) (cs : CStmt) : Option DScope :=
  if mutSafeMStmts st.fields ms && sv.all (fun v => !(asgL ms).contains v) then
  match incDecDeclView cs with
  | some (x, op, post, cp) => do
      if ms.length < 6 then none else
      let (k, raw, t0, t1, t3, t2, es) ← unIncDecSlice (ms.drop (ms.length - 6))
      let (_, lay) ← chkSlot st A S sc (ms.take (ms.length - 6)) es cp
      if decide (IncDecK.ofOp op = some k) && incDecSide st A S lay post raw t0 t1 t3 t2 es &&
          !(S.cnames.contains x) then
        some (S.addLocal ⟨incDecRes post t1 t2, x, 256, false⟩)
      else none
  | none => do
      let (x, op, post, cp) ← incDecAssignView cs
      if ms.length < 8 then none else
      let (u, r, m) ← unBindTail (ms.drop (ms.length - 2))
      let body := ms.take (ms.length - 2)
      let (k, raw, t0, t1, t3, t2, es) ← unIncDecSlice (body.drop (body.length - 6))
      let (_, lay) ← chkSlot st A S sc (body.take (body.length - 6)) es cp
      if decide (IncDecK.ofOp op = some k) && incDecSide st A S lay post raw t0 t1 t3 t2 es &&
          r == incDecRes post t1 t2 && S.holdsWord x && !((S.dropC x).mnames.contains m) &&
          !(S.mnames.contains u) then
        some ((S.dropC x).addLocal ⟨m, x, 256, false⟩)
      else none
  else none

/-! ## W3: the `ternary` rule checker -/

/-- Recognise `mathTernaryBody cc ca cb ch carg cret g`. -/
def unTernaryBody : CStmt → Option (String × String × String × String × String × String × String)
  | .unchecked (.block [
      .varDecl .uint256 ch none,
      .block [
        .varDecl .bool carg (some (.var cc)),
        .varDecl .uint256 cret none,
        .captureReturn [cret1] (.internalCall [cret2] g [.var carg1]),
        .assign (.var ch1) (.var cret3)],
      .returnValues [.castOp .uintCleanup 256
        (.binary .bitXor
          (.castOp .uintCleanup 256 (.var cb))
          (.castOp .uintCleanup 256
            (.castOp .uintCleanup 256
              (.binary .mul
                (.castOp .uintCleanup 256
                  (.binary .bitXor
                    (.castOp .uintCleanup 256 (.var ca))
                    (.castOp .uintCleanup 256 (.var cb1))))
                (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.var ch2)))))))]]) =>
      if cret1 == cret && cret2 == cret && carg1 == carg && ch1 == ch && cret3 == cret &&
          cb1 == cb && ch2 == ch then
        some (cc, ca, cb, ch, carg, cret, g)
      else none
  | _ => none

theorem unTernaryBody_eq {cs : CStmt} {cc ca cb ch carg cret g : String}
    (h : unTernaryBody cs = some (cc, ca, cb, ch, carg, cret, g)) :
    cs = mathTernaryBody cc ca cb ch carg cret g := by
  unfold unTernaryBody at h
  split at h
  · split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := heq
      rfl
    · cases h
  · cases h

/-- A model operand. -/
def opndOf? : MExpr → Option Opnd
  | .localVar m => some (.loc m)
  | .literal k => some (.lit k)
  | _ => none

theorem opndOf?_eq {e : MExpr} {o : Opnd} (h : opndOf? e = some o) : e = o.expr := by
  unfold opndOf? at h; split at h <;> cases h <;> rfl

/-- Recognise `ternaryModel ea eb mc mx mu mp mr`. -/
def unTernaryModel : List MStmt → Option (Opnd × Opnd × String × String × String × String × String)
  | [.letVar mx (.bitXor ea eb),
     .letVar mu (.logicalNot (.logicalNot (.localVar mc))),
     .letVar mp (.mul (.localVar mx1) (.localVar mu1)),
     .letVar mr (.bitXor eb1 (.localVar mp1))] =>
      match opndOf? ea, opndOf? eb, opndOf? eb1 with
      | some oa, some ob, some ob1 =>
          if ob1 == ob && mx1 == mx && mu1 == mu && mp1 == mp then some (oa, ob, mc, mx, mu, mp, mr)
          else none
      | _, _, _ => none
  | _ => none

theorem unTernaryModel_eq {ms : List MStmt} {ea eb : Opnd} {mc mx mu mp mr : String}
    (h : unTernaryModel ms = some (ea, eb, mc, mx, mu, mp, mr)) :
    ms = ternaryModel ea eb mc mx mu mp mr := by
  unfold unTernaryModel at h
  split at h
  · split at h
    · rename_i ha hb hb1
      split at h
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
        rw [opndOf?_eq ha, opndOf?_eq hb, opndOf?_eq hb1]; rfl
      · cases h
    · cases h
  · cases h

/-- Recognise the `SafeCast.toUint(bool)` callee (parameters, returns, body). -/
def unToUintParts : List BindingDecl → List BindingDecl → CStmt → Option (String × String)
  | [⟨pb, .bool, false⟩], [⟨pu, .uint256, false⟩],
    .block [.skip, .skip, .block [.unchecked (.block [.ifElse
      (.binary .eq (.ternary (.binary .eq (.ternary (.var pb1) (.word 1) (.word 0)) (.word 0))
        (.word 1) (.word 0)) (.word 0))
      (.assign (.var pu1) (.word 1)) (.assign (.var pu2) (.word 0))])]] =>
      if pb1 == pb && pu1 == pu && pu2 == pu && pb != pu then some (pb, pu) else none
  | _, _, _ => none

theorem unToUintParts_eq {ps rs : List BindingDecl} {body : CStmt} {pb pu : String}
    (h : unToUintParts ps rs body = some (pb, pu)) :
    ps = [⟨pb, .bool, false⟩] ∧ rs = [⟨pu, .uint256, false⟩] ∧ pb ≠ pu ∧
      body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]] := by
  unfold unToUintParts at h
  split at h
  · split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at heq
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩ := heq
      exact ⟨rfl, rfl, hne, rfl⟩
    · cases h
  · cases h

/-- The callee mode returning the model binding `mr` as a word. -/
def isTernMode (md : Mode) (mr : String) : Bool :=
  match md with
  | .callee [(.localVar r, 256)] => r == mr
  | _ => false

theorem isTernMode_eq {md : Mode} {mr : String} (h : isTernMode md mr = true) :
    md = .callee [(.localVar mr, 256)] := by
  unfold isTernMode at h; split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h

/-- **W3 checker**. -/
def chkTernary (st : DStatic) (S : DScope) (sv : List String) (md : Mode) (ms : List MStmt)
    (cs : CStmt) : Option Unit := do
  let (cc, ca, cb, ch, carg, cret, g) ← unTernaryBody cs
  let (ea, eb, mc, mx, mu, mp, mr) ← unTernaryModel ms
  let lc ← S.locals.find? (fun l => l.m == mc && l.c == cc && !l.fb32 && decide (l.bits ≤ 1))
  let G ← st.lk g
  let (pb, pu) ← unToUintParts G.params G.returns G.body
  if isTernMode md mr && opndB S ea ca 256 && opndB S eb cb 256 && carg != cret && carg != ch &&
      cret != ch && ch != ca && ch != cb && ch != cc && !ea.names.contains mx &&
      !eb.names.contains mx && mx != mc && mu != mx && !eb.names.contains mu &&
      !eb.names.contains mp && sv.all (fun v => !(asgL ms).contains v) then
    some ()
  else none

/-! ## W2: declarations with an `EX` initialiser -/

/-- **W2 statement checker**: `T x = e;` against `pre ++ [letVar m e']`, `e` by `c`. -/
def chkDeclMul (st : DStatic) (A : DAssume) (S : DScope) (sv : List String) (c : EX)
    (ms : List MStmt) (cs : CStmt) : Option DScope := do
  let (ty, x, oe) ← CV.varDecl? cs
  let ce ← oe
  let last ← ms.getLast?
  let (m, e) ← MSV.letVar? last
  let (b, _) ← chkEX st A S c ms.dropLast e ce
  if tyFits ty b && !((S.dropC x).mnames.contains m) && mutSafeMStmts st.fields ms &&
      sv.all (fun v => !(asgL ms).contains v) then
    some ((S.dropC x).addLocal ⟨m, x, b, false⟩)
  else none

/-! ## Storage-pointer preludes: the `mutList` side condition and its lift -/

/-- Side condition of `LCX.mutList` (as the library's `mutPureList`, with `stateEnvSafeXs`). -/
def mutListSide (st : DStatic) (noAlias sv : List String) (nM nC : Nat) (ms : List MStmt)
    (cs : List CStmt) : Bool :=
  sv.all (fun v => !(asgL (ms.take nM)).contains v) && noAlias.isEmpty && nM ≤ ms.length &&
    nC ≤ cs.length && mutSafeMStmts st.fields (ms.take nM) && stateEnvSafeXs st.table 24 (cs.take nC)

theorem chkListX_mutList_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap cap2 : Nat} {ans : Answerer} {keepE2 o1_ft o1_rv ft2 rv2 : Bool}
    {noAlias sv : List String} {S S1 S2 : DScope} {md : Mode} {nM nC : Nat}
    {ms : List MStmt} {cs : List CStmt} (hX : Conforms X st A) (hmd : ModeOK md rv2)
    (hc : mutListSide st noAlias sv nM nC ms cs = true) (h1 : (o1_ft && !o1_rv) = true)
    (hP : StmtListOK X S S1 o1_ft o1_rv md (ms.take nM) (cs.take nC))
    (hT : StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S1 S2 ft2 rv2 md (ms.drop nM) (cs.drop nC)) :
    StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv2 md ms cs := by
  simp only [mutListSide, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc h1
  obtain ⟨⟨⟨⟨⟨hfr, rfl⟩, _⟩, _⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM; rw [← hX.table] at hmC
  rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
  have h1s := stmtListOK_to_mutOKAEX (A := Adv0) (gas := gas) (cap := cap) (ans := ans) hP
    (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC
  rw [h1.1, h1.2] at h1s; exact stmtListOKAE_append_pub hmd h1s hT

/-- Side condition of `StX.mutPureX` (as the library's `mutPure`, with `stateEnvSafeX`). -/
def mutPureSide (st : DStatic) (noAlias sv : List String) (ms : List MStmt) (s : CStmt) : Bool :=
  sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms &&
    stateEnvSafeX st.table 24 s

theorem mutPureX_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas cap : Nat}
    {ans : Answerer} {noAlias sv : List String} {S S1 : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {s : CStmt} (hX : Conforms X st A) (hc : mutPureSide st noAlias sv ms s = true)
    (hP : StmtOK X S S1 ft rv md ms s) :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S1 ft rv md ms s := by
  simp only [mutPureSide, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hfr, rfl⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM; rw [← hX.table] at hmC
  exact stmtOK_to_mutOKAEX hP (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC

/-! ## Certificates and the extended checker -/

mutual
/-- Extended statement certificate. -/
inductive StX where
  | base (c : StCA)
  | incDec (sc : SCert)
  | ternary
  | declMul (c : EX)
  | block (b : LCX)
  | callRet1 (mret : String) (retBits : Nat) (srcs : List ArgSrc) (noAliasC : List String) (body : StX)
  | declEnv (w : EnvW) (c : ECert)
  | mutPureX (c : StC)
  | mutPure2X (c : D15b.StC2)
  deriving Repr

/-- Extended list certificate. -/
inductive LCX where
  | lca (c : LCA)
  | seg (nM nC : Nat) (c : LCA) (t : LCX)
  | mutList (nM nC : Nat) (lc : LC) (t : LCX)
  | item (n : Nat) (x : StX) (t : LCX)
  | last (x : StX)
  deriving Repr
end

mutual
def StX.usesValueCall : StX → Bool
  | .base c => c.usesValueCall
  | .block b => b.usesValueCall
  | .callRet1 _ _ _ _ body => body.usesValueCall
  | _ => false

def LCX.usesValueCall : LCX → Bool
  | .lca c => c.usesValueCall
  | .seg _ _ c t => c.usesValueCall || t.usesValueCall
  | .mutList _ _ _ t => t.usesValueCall
  | .item _ x t => x.usesValueCall || t.usesValueCall
  | .last x => x.usesValueCall
end

mutual
def StX.usesSafeERC20 : StX → Bool
  | .base c => c.usesSafeERC20
  | .block b => b.usesSafeERC20
  | .callRet1 _ _ _ _ body => body.usesSafeERC20
  | _ => false

def LCX.usesSafeERC20 : LCX → Bool
  | .lca c => c.usesSafeERC20
  | .seg _ _ c t => c.usesSafeERC20 || t.usesSafeERC20
  | .mutList _ _ _ t => t.usesSafeERC20
  | .item _ x t => x.usesSafeERC20 || t.usesSafeERC20
  | .last x => x.usesSafeERC20
end

mutual
/-- The extended statement checker. -/
def chkStX (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : StX → List MStmt → CStmt → Option OutE
  | .base c, ms, cs => chkStmtE st A noAlias S cap sv md c ms cs
  | .incDec sc, ms, cs => (chkIncDec st A S sv sc ms cs).map fun S' => ⟨S', cap, true, true, false⟩
  | .ternary, ms, cs => (chkTernary st S sv md ms cs).map fun _ => ⟨S, cap, true, false, true⟩
  | .declMul c, ms, cs => (chkDeclMul st A S sv c ms cs).map fun S' => ⟨S', cap, true, true, false⟩
  | .declEnv w c, ms, cs => (chkDeclEnv st A S w c ms cs).map fun S' => ⟨S', cap, true, true, false⟩
  | .mutPureX c, ms, s =>
      if mutPureSide st noAlias sv ms s then
        match chkStmt st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .mutPure2X c, ms, s =>
      if mutPureSide st noAlias sv ms s then
        match D15b.chkStmt2 st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .block b, ms, cs =>
      match cs with
      | .block css => (chkListX st A noAlias S cap sv md b ms css).map fun o =>
          { o with S := o.S.filterC (declsOfList css) }
      | _ => none
  | .callRet1 mret retBits srcs noAliasC body, ms, cs =>
      match CV.captureReturn? cs with
      | some ([t], inner) =>
          match CV.internalCall? inner with
          | some ([t'], g, args) =>
              match argVars args, st.lk g with
              | some as, some G =>
                  match G.returns with
                  | [b] =>
                      if t == t' && sv.isEmpty && !b.isStorageRef &&
                          isWordRetTyB b.ty retBits && S.holdsWord t &&
                          !S.mnames.contains mret &&
                          srcs.all argSrcNonPtr && callOKAnyB S G as srcs ms then
                        match chkStX { st with checked := true } A noAliasC
                            (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap []
                            (.callee [(.localVar mret, retBits)]) body ms G.body with
                        | some o =>
                            if !o.ft && o.rv then
                              some ⟨{ (S.dropC t).addLocal ⟨mret, t, retBits, false⟩ with
                                fmp := none, smallArr := o.S.smallArr }, o.cap, o.keepE, true, false⟩
                            else none
                        | none => none
                      else none
                  | _ => none
              | _, _ => none
          | _ => none
      | _ => none

/-- The extended list checker. -/
def chkListX (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : LCX → List MStmt → List CStmt → Option OutE
  | .lca c, ms, cs => chkListE st A noAlias S cap sv md c ms cs
  | .seg nM nC c t, ms, cs =>
      if nM ≤ ms.length && nC ≤ cs.length then
        match chkListE st A noAlias S cap sv md c (ms.take nM) (cs.take nC) with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListX st A noAlias o1.S o1.cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .mutList nM nC lc t, ms, cs =>
      if mutListSide st noAlias sv nM nC ms cs then
        match chkList st A S md lc (ms.take nM) (cs.take nC) with
        | some o1 =>
            if o1.ft && !o1.rv then
              chkListX st A noAlias o1.S cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .item n x t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStX st A noAlias S cap sv md x (ms.take n) c with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListX st A noAlias o1.S o1.cap sv md t (ms.drop n) cs
            else none
        | none => none
      else none
  | .item _ _ _, _, [] => none
  | .last x, ms, [c] => chkStX st A noAlias S cap sv md x ms c
  | .last _, _, _ => none
end

/-! ## Soundness -/

variable {X : DCtx} {st : DStatic} {A : DAssume}

theorem incDecSide_sound (hX : Conforms X st A) {S : DScope} {lay : StorageLayout} {post : Bool}
    {raw t0 t1 t3 t2 : String} {es : MExpr} (h : incDecSide st A S lay post raw t0 t1 t3 t2 es = true) :
    WholeWord lay ∧ RawField X.fields raw ∧ X.ctx.checked = true ∧ X.cleanBoolSlots = false ∧
      S.smallArr = [] ∧ t0 ∉ S.mnames ∧ t1 ∉ S.mnames ∧ t3 ∉ S.mnames ∧ t2 ∉ S.mnames ∧
      t1 ≠ t3 ∧ (post = true → t1 ≠ t2) ∧ exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true := by
  simp only [incDecSide, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, bne_iff_ne,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlay, hraw⟩, hchk⟩, hcb⟩, hsa⟩, h0⟩, h1⟩, h3⟩, h2⟩, h13⟩, h12⟩, hes⟩ := h
  refine ⟨isScalarLay_eq hlay, hX.fields ▸ rawFieldOk_sound hraw, hX.chkT hchk,
    hX.cleanBool.trans hcb, hsa, not_mem_of_false h0, not_mem_of_false h1, not_mem_of_false h3,
    not_mem_of_false h2, h13, fun hp => ?_, hes⟩
  rcases h12 with h | h
  · rw [hp] at h; cases h
  · exact h

theorem svFree_of_all {sv : List String} {ms : List MStmt}
    (h : (sv.all fun v => !(asgL ms).contains v) = true) : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms := by
  intro v hv hm
  have := List.all_eq_true.mp h v hv
  rw [asgL_eq, List.contains_iff_mem.mpr hm] at this; cases this

/-- **W1 soundness**: the byte-level statement judgment, falling through with the environment
    kept and the capability unchanged. -/
theorem chkIncDec_sound (hX : Conforms X st A) {Adv0 : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S S' : DScope} {md : Mode} {ms : List MStmt} {cs : CStmt}
    {sc : SCert} (h : chkIncDec st A S sv sc ms cs = some S') :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S' true false md ms cs := by
  simp only [chkIncDec] at h
  split at h; swap; · cases h
  rename_i hms
  simp only [Bool.and_eq_true] at hms
  obtain ⟨hmut, hsv⟩ := hms
  apply stmtOKStep_to_AE _ (hX.fields ▸ hmut) (svFree_of_all hsv)
  split at h
  · rename_i x op post cp hv
    split at h; · cases h
    simp only [obind_eq_some] at h
    obtain ⟨⟨k, raw, t0, t1, t3, t2, es⟩, hsl, ⟨p, lay⟩, hck, hr⟩ := h
    split at hr; swap; · cases hr
    rename_i hc; cases hr
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨hop, hside⟩, hx⟩ := hc
    have hop := IncDecK.ofOp_eq hop
    obtain ⟨hw, hraw, hchk, hcb, hsa, h0, h1, h3, h2, h13, h12, hes⟩ := incDecSide_sound hX hside
    obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hck
    rw [incDecDeclView_eq hv, ← hop, ← List.take_append_drop (ms.length - 6) ms,
      unIncDecSlice_eq hsl]
    exact stmtOKStep_declIncDecK k post hw hslot hraw hchk hcb hsa h0 h1 h3 h2 h13 h12 hes
      (not_mem_of_false hx)
  · simp only [obind_eq_some] at h
    obtain ⟨⟨x, op, post, cp⟩, hv, h⟩ := h
    split at h; · cases h
    simp only [obind_eq_some] at h
    obtain ⟨⟨u, r, m⟩, hb, ⟨k, raw, t0, t1, t3, t2, es⟩, hsl, ⟨p, lay⟩, hck, hr⟩ := h
    split at hr; swap; · cases hr
    rename_i hc; cases hr
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hop, hside⟩, hrr⟩, hxw⟩, hm⟩, hu⟩ := hc
    have hop := IncDecK.ofOp_eq hop
    obtain ⟨hw, hraw, hchk, hcb, hsa, h0, h1, h3, h2, h13, h12, hes⟩ := incDecSide_sound hX hside
    obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hck
    obtain ⟨sb, hbt, hsb⟩ := unBindTail_eq hb
    subst hrr
    rw [incDecAssignView_eq hv, ← hop, ← List.take_append_drop (ms.length - 2) ms, hbt,
      ← List.take_append_drop ((ms.take (ms.length - 2)).length - 6) (ms.take (ms.length - 2)),
      unIncDecSlice_eq hsl]
    exact stmtOKStep_assignIncDecK k post hw hslot hraw hchk hcb hsa h0 h1 h3 h2 h13 h12 hes
      hsb hxw (not_mem_of_false hm) (not_mem_of_false hu)

theorem not_mem_of_contains_false {l : List String} {a : String} (h : (!l.contains a) = true) :
    a ∉ l := not_mem_of_false (by simpa using h)

/-- **W3 soundness**: the `Math.ternary` body returns the model's inlined value. -/
theorem chkTernary_sound (hX : Conforms X st A) {Adv0 : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode} {ms : List MStmt} {cs : CStmt} {u : Unit}
    (h : chkTernary st S sv md ms cs = some u) :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S false true md ms cs := by
  simp only [chkTernary, obind_eq_some] at h
  obtain ⟨⟨cc, ca, cb, ch, carg, cret, g⟩, hb, ⟨ea, eb, mc, mx, mu, mp, mr⟩, hm, lc, hlc, G, hG,
    ⟨pb, pu⟩, hu, hr⟩ := h
  split at hr; swap; · cases hr
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmd, hoa⟩, hob⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hsv⟩ := hc
  simp only [bne_iff_ne, ne_eq] at h1 h2 h3 h4 h5 h6 h9 h10
  have hlcP := List.find?_some hlc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hlcP
  obtain ⟨⟨⟨hm', hc'⟩, hfb⟩, hbits⟩ := hlcP
  subst hm' hc'
  obtain ⟨hp, hrt, hne, hbody⟩ := unToUintParts_eq hu
  rw [unTernaryBody_eq hb, unTernaryModel_eq hm, isTernMode_eq hmd]
  exact stmtOKAE_branchlessTernaryX (opndB_sound hoa) (opndB_sound hob) (List.mem_of_find?_eq_some hlc)
    hfb hbits rfl h1 h2 h3 h4 h5 h6 (hX.lk hG) hp hrt hne hbody
    ⟨not_mem_of_contains_false h7, not_mem_of_contains_false h8, h9, h10,
      not_mem_of_contains_false h11, not_mem_of_contains_false h12⟩
    (by rw [← unTernaryModel_eq hm]; exact svFree_of_all hsv)

/-- **W2 soundness** (statement): the byte-level judgment, falling through. -/
theorem chkDeclMul_sound {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A) {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {ms : List MStmt} {cs : CStmt} {c : EX} (h : chkDeclMul st A S sv c ms cs = some S') :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S' true false md ms cs := by
  simp only [chkDeclMul, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce, hce, last, hlast, ⟨m, e⟩, hl, ⟨b, mo⟩, hc, hr⟩ := h
  split at hr; swap; · cases hr
  rename_i hcond; cases hr
  dsimp only at *
  subst hce
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨hty, hm⟩, hmut⟩, hsv⟩ := hcond
  apply stmtOKStep_to_AE _ (hX.fields ▸ hmut) (svFree_of_all hsv)
  rw [CV.varDecl?_eq hd, split_last hlast, MSV.letVar?_eq hl]
  exact stmtOKStep_declBindX (chkEX_sound hX c hc).toOK hty (not_mem_of_false hm)

mutual
/-- **Soundness of the extended statement checker.** -/
theorem chkStX_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : StX) {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {ms : List MStmt}
      {cs : CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkStX st A noAlias S cap sv md c ms cs = some o →
      StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .base c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkStmtE_sound hX E c hVF hSE hmd h
  | .incDec sc, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX, Option.map_eq_some_iff] at h
      obtain ⟨S', hS', rfl⟩ := h
      exact chkIncDec_sound hX hS'
  | .ternary, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      exact chkTernary_sound hX hu
  | .declMul c, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX, Option.map_eq_some_iff] at h
      obtain ⟨S', hS', rfl⟩ := h
      exact chkDeclMul_sound hX hS'
  | .declEnv w c, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX, Option.map_eq_some_iff] at h
      obtain ⟨S', hS', rfl⟩ := h
      exact chkDeclEnv_sound hX hS'
  | .mutPureX c, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX] at h
      split at h; swap; · cases h
      rename_i hc
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      cases h
      exact mutPureX_step hX hc (chkStmt_sound hX c ho1)
  | .mutPure2X c, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStX] at h
      split at h; swap; · cases h
      rename_i hc
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      cases h
      exact mutPureX_step hX hc (D15b.chkStmt2_sound hX ho1)
  | .block b, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      cases cs with
      | block css =>
        simp only [chkStX, Option.map_eq_some_iff] at h
        obtain ⟨o1, ho1, rfl⟩ := h
        exact stmtOKAE_block_pub hmd (chkListX_sound hX E b hVF hSE hmd ho1)
      | _ => simp [chkStX] at h
  | .callRet1 mret retBits srcs noAliasC body, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      unfold chkStX at h; split at h; swap; cases h; rename_i t inner hcr; split at h; swap; cases h
      rename_i t' g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h
      rename_i b hret; split at h; swap; cases h; rename_i hc; split at h; swap; cases h
      rename_i o1 ho1; split at h; swap; cases h; rename_i hfrv; cases h
      exact chkStmtE_callRet1_step (o1 := o1) hX hcr hic has hG hret hc hfrv
        (chkStX_sound (Adv0 := Adv0) (gas := gas) hX.chk
          ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (modeOK_callee _ _) ho1)

/-- **Soundness of the extended list checker.** -/
theorem chkListX_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCX) {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {ms : List MStmt}
      {cs : List CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkListX st A noAlias S cap sv md c ms cs = some o →
      StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .lca c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkListE_sound hX E c hVF hSE hmd h
  | .seg nM nC c t, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      simp only [chkListX] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkListE_sound (gas := gas) hX E c (fun hu => hVF (by simp [LCX.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCX.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListX_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCX.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCX.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
      exact stmtListOKAE_append_pub hmd h1 h2
  | .mutList nM nC lc t, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      simp only [chkListX] at h
      split at h; swap; · cases h
      rename_i hc
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i h1
      exact chkListX_mutList_step hX hmd hc h1 (chkList_sound hX lc ho1)
        (chkListX_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCX.usesValueCall, hu]))
          (fun hu => hSE (by simp [LCX.usesSafeERC20, hu])) hmd h)
  | .item n x t, S, cap, sv, md, ms, c :: cs, o, hVF, hSE, hmd, h => by
      simp only [chkListX] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkStX_sound (gas := gas) hX E x (fun hu => hVF (by simp [LCX.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCX.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListX_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCX.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCX.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop n ms]
      exact stmtListOKAE_cons_pub hmd h1 h2
  | .item _ _ _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListX] at h
  | .last x, S, cap, sv, md, ms, [c], o, hVF, hSE, hmd, h => by
      simp only [chkListX] at h
      exact stmtListOKAE_singleton_pub (chkStX_sound (gas := gas) hX E x
        (fun hu => hVF (by simp [LCX.usesValueCall, hu])) (fun hu => hSE (by simp [LCX.usesSafeERC20, hu]))
        hmd h)
  | .last _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListX] at h
  | .last _, _, _, _, _, _, _ :: _ :: _, _, _, _, _, h => by simp [chkListX] at h
end

end VeritySolidCore.Direct.Ext
