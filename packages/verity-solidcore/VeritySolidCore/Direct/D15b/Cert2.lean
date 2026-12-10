import VeritySolidCore.Direct.CertFn
import VeritySolidCore.Direct.Bytes.CertMod
import VeritySolidCore.Direct.D15b.CallManyRules
import VeritySolidCore.Direct.D15b.BranchRules
import VeritySolidCore.Direct.D15b.LoopRules
import VeritySolidCore.Direct.D15b.StructViewCall
import VeritySolidCore.Direct.D15b.MathRules
import VeritySolidCore.Direct.D15b.PackedCompoundRules

/-!
# D15b: Extended Direct-Agreement Certificates (`StC2`, `LC2`, `TupleLC`)

Extends `VeritySolidCore.Direct.StC` / `LC` via `.base` delegation (zero duplication of existing
rules) plus D15b's new combinators:
- `StC2.callMany`: arbitrary `k ≥ 1`-return internal calls (`stmtOK_callMany`).
- `LC2.shortAnd`: hoisted short-circuit `&&` with arbitrary `Expr` initializer (`stmtListOK_shortAnd`).
- `LC2.iteAssign`: hoisted ternary assignment (`stmtListOK_iteAssign`).
- `LC2.tailCallForward`: tail-call return forwarding (`stmtListOK_tailCallForward`).
- `LC2.iteNotCall`: hoisted negated bool-call guard (`stmtListOK_iteNotCall`).
- `TupleLC` + `StructViewCert`: static `k`-word struct-return views (`structView_agrees`).
- `DFnCert2` / `DFnCertA2`: top-level entry certificates (plain and OZ-restricted void).
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

mutual
/-- Extended statement certificate delegating existing constructs via `.base`. -/
inductive StC2 where
  | base (c : StC)
  | block (c : LC2)
  | captureRet (c : LC2)
  | captureRetPass (c : LC2)
  | captureRet1 (n1 : Nat) (mret : String) (pref : LC2) (ce : ECert)
  | unchecked (c : LC2)
  | retCalleeMany (cs : List ECert)
  | retCalleeManyAssign (cs : List ECert)
  | ifElse (ce : ECert) (ct cf : StC2)
  | ifElseNot (ce : ECert) (ct cf : StC2)
  | itePost (ce : ECert) (ct cf : StC2)
  | callVoid (g : String) (srcs : List ArgSrc) (body : StC2)
  | callOne (g : String) (srcs : List ArgSrc) (r : String) (rk : Nat) (body : StC2)
  | callNamed (g : String) (srcs : List ArgSrc) (r : String) (rk : Nat) (body : StC2)
  | callMany (g : String) (srcs : List ArgSrc) (rets : List (String × String × Nat)) (body : StC2)
  | callManyNamed (g : String) (srcs : List ArgSrc) (rets : List (String × String × Nat)) (body : StC2)
  | declCheckedSub (nl k : Nat) (cl cr : ECert)
  | boolToUint (i : Nat)
  | branchlessTernary (ia ib ic : Nat)
  | compoundLocal (isSub : Bool) (i : Nat) (cr : ECert)
  | assignLit
  | retCalleeLet (c : ECert)
  | retCalleeMulN (n nl : Nat) (doubleClean : Bool) (cl cr : ECert)
  | packedCompound (isSub : Bool) (o nVal nSlot : Nat) (cv : ECert) (cs : SCert)
  | constIfTrue (body : StC2)
  deriving Repr

/-- Extended statement-list certificate delegating existing constructs via `.base`. -/
inductive LC2 where
  | base (c : LC)
  | prefixBase (nM nC : Nat) (c : LC) (rest : LC2)
  | nil
  | cons (n : Nat) (s : StC2) (rest : LC2)
  | skip (rest : LC2)
  | shortAnd (nPre : Nat) (ce1 : ECert) (ct : StC2) (rest : LC2)
  | shortOr (nPre : Nat) (ce1 : ECert) (ct : StC2) (rest : LC2)
  | iteAssign (nPre bits : Nat) (ce : ECert) (ct cf : StC2) (rest : LC2)
  | tailCallForward (g : String) (srcs : List ArgSrc) (nSetup : Nat) (setup : LC2) (body : StC2)
  | iteNotCall (g : String) (srcs : List ArgSrc) (nSetup nGuard nDead : Nat) (mPos : String)
      (setup : LC2) (guardBody : StC2) (ct ce : StC2) (rest : LC2)
  | reqNotCall (g : String) (srcs : List ArgSrc) (nSetup nGuard : Nat) (mPos : String)
      (setup : LC2) (guardBody : StC2) (rest : LC2)
  | assignNotCall (g : String) (srcs : List ArgSrc) (nSetup nGuard : Nat) (mPos : String)
      (setup : LC2) (guardBody : StC2) (rest : LC2)
  | mAssign (i : Nat) (rest : LC2)
  | iteEarly (n nd : Nat) (c : ECert) (t : StC2) (rest : LC2)
  | forEachConst (widen : List (String × Nat)) (body : StC2) (rest : LC2)
  | forEachWhileRet (nPre : Nat) (pre : LC2) (ce : ECert)
  | retRename (inner : LC2)
  deriving Repr
end

/-- Check whether `b.ty` coerces every word `< 2 ^ bits` as identity. -/
def tyCoercesBitsB (ty : Ty) (bits : Nat) : Bool :=
  match ty with
  | .uint256 => decide (bits ≤ 256)
  | .address => decide (bits ≤ 160)
  | .bool => decide (bits ≤ 1)
  | _ => false

/-- Static checker for `callMany` return specs against a callee's `returns` and targets `ts`. -/
def callManyRetsOKB : List BindingDecl → List String → List (String × String × Nat) → Bool
  | [], [], [] => true
  | b :: bs, t :: ts, (t', _, k) :: rs =>
      t == t' && !b.isStorageRef && tyCoercesBitsB b.ty k && callManyRetsOKB bs ts rs
  | _, _, _ => false

/-- Check `NamedLink` for each `(b, r)` in `G.returns.zip rets`. -/
def callManyNamedLinksOKB (SG' : DScope) : List BindingDecl → List (String × String × Nat) → Bool
  | [], [] => true
  | b :: bs, (_, m, k) :: rs =>
      SG'.locals.any (fun l => l.c == b.name && l.m == m && !l.fb32 && decide (l.bits ≤ k)) &&
      callManyNamedLinksOKB SG' bs rs
  | _, _ => false

/-- Strip exactly `k` `uintCleanup 256` casts from a Core expression. -/
def stripCleanup256? : Nat → CExpr → Option CExpr
  | 0, ce => some ce
  | k + 1, .castOp .uintCleanup 256 ce' => stripCleanup256? k ce'
  | _, _ => none

/-- Extended syntactic equality on `MExpr` supporting `blockTimestamp` and standard atoms. -/
def mexprEq2 : MExpr → MExpr → Bool
  | .blockTimestamp, .blockTimestamp => true
  | a, b => MV.mexprEq a b

/-- Recognizer for `checkedSubTail t el er` using `mexprEq2`. -/
def unCheckedSubTail2 (t : String) : List MStmt → Option (MExpr × MExpr)
  | [.letVar t1 (.literal 0),
     .ite (.lt a2 b2) [.panic .arithmeticOverflow] [.assignVar t2 (.sub a b)]] =>
      if t1 == t && t2 == t && mexprEq2 a2 a && mexprEq2 b2 b then some (a, b) else none
  | _ => none

/-- Recognizer for `$.field += rhs` / `$.field -= rhs` with narrow `ValueCleanup.uint (8 * b)`. -/
def unPackedCompoundCore? : CStmt → Option (Bool × Nat × CExpr × CExpr × CExpr)
  | .exprStmt (.assignment (some op) (some (.uint bits)) (.index cb ci) rhs) =>
      if decide (0 < bits) && decide (bits < 256) && bits % 8 == 0 then
        match op with
        | .add => some (false, bits / 8, cb, ci, rhs)
        | .sub => some (true, bits / 8, cb, ci, rhs)
        | _ => none
      else none
  | _ => none

/-- Check whether `cs` is `boolToUintStmt cb cu`. -/
def isBoolToUintStmtB (cb cu : String) : CStmt → Bool
  | .ifElse (.binary .eq
      (.ternary (.binary .eq (.ternary (.var cb') (.word 1) (.word 0)) (.word 0)) (.word 1) (.word 0))
      (.word 0))
      (.assign (.var cu1) (.word 1)) (.assign (.var cu2) (.word 0)) =>
      cb' == cb && cu1 == cu && cu2 == cu
  | _ => false

/-- Check whether `G` is `SafeCast.toUint(bool)`. -/
def isBoolToUintFnB (G : InternalFunction) : Bool :=
  match G.params, G.returns, G.body with
  | [⟨pb, .bool, false⟩], [⟨pu, .uint256, false⟩],
    .block [.skip, .skip, .block [.unchecked (.block [s])]] =>
      pb != pu && isBoolToUintStmtB pb pu s
  | _, _, _ => false

/-- Check whether `e` is `mathTernaryRetExpr ca cb ch`. -/
def isMathTernaryRetExprB (ca cb ch : String) : CExpr → Bool
  | .castOp .uintCleanup 256
      (.binary .bitXor
        (.castOp .uintCleanup 256 (.var cb1))
        (.castOp .uintCleanup 256
          (.castOp .uintCleanup 256
            (.binary .mul
              (.castOp .uintCleanup 256
                (.binary .bitXor
                  (.castOp .uintCleanup 256 (.var ca1))
                  (.castOp .uintCleanup 256 (.var cb2))))
              (.castOp .uintCleanup 256 (.castOp .uintCast 256 (.var ch1))))))) =>
      ca1 == ca && cb1 == cb && cb2 == cb && ch1 == ch
  | _ => false

/-- Extract `(ch, carg, cret, g)` from `mathTernaryBody cc ca cb ch carg cret g`. -/
def unMathTernaryBody? (cc ca cb : String) : CStmt → Option (String × String × String × String)
  | .unchecked (.block [
      .varDecl .uint256 ch none,
      .block [
        .varDecl .bool carg (some (.var cc')),
        .varDecl .uint256 cret none,
        .captureReturn [cret1] (.internalCall [cret2] g [.var carg']),
        .assign (.var ch') (.var cret3)],
      .returnValues [retE]]) =>
      if cc' == cc && carg' == carg && cret1 == cret && cret2 == cret && cret3 == cret &&
         ch' == ch && isMathTernaryRetExprB ca cb ch retE
      then some (ch, carg, cret, g) else none
  | _ => none

/-- Check that `srcs` matches `as` and `G.params` in scope `S`, and `msG` preserves `S.mnames`. -/
def chkCallHead (st : DStatic) (S : DScope) (g : String) (as : List String)
    (srcs : List ArgSrc) (msG : List MStmt) : Option InternalFunction :=
  match st.table.lookup? g with
  | none => none
  | some G =>
      if st.checked && paramSrcsB G.params srcs && decide ((G.params.map (·.name)).Nodup) &&
         decide (G.params.length == srcs.length) && argsLinkedB S as srcs &&
         S.mnames.all (fun n => !(stmtListAssignedVars msG).contains n)
      then some G else none

/-- Extract `as` from `args = as.map Expr.var`. -/
def exprVarNames? : List CExpr → Option (List String)
  | [] => some []
  | .var a :: rest => (exprVarNames? rest).map (a :: ·)
  | _ => none

/-- Check `Ty` is word-like (`uint256`, `address`, `bool`). -/
def isWordOrBoolTy : Ty → Bool
  | .uint256 | .address | .bool => true
  | _ => false

/-- Check `Ty` is `uint256` or `address`. -/
def isUintOrAddrTy : Ty → Bool
  | .uint256 | .address => true
  | _ => false

/-- Check `Ty` is `bool`. -/
def isBoolTy : Ty → Bool
  | .bool => true
  | _ => false

/-- Check `Ty` is `uintTupleTy k`. -/
def isUintTupleTyB (k : Nat) : Ty → Bool
  | .tuple ts => ts.length == k && ts.all (fun | .uint256 => true | _ => false)
  | _ => false

/-- Check `mes = vs.map Expr.localVar`. -/
def isLocalVarList : List MExpr → List String → Bool
  | [], [] => true
  | .localVar v' :: mes, v :: vs => v == v' && isLocalVarList mes vs
  | _, _ => false

/-- Check `ces = cs.map Expr.var`. -/
def isCVarList : List CExpr → List String → Bool
  | [], [] => true
  | .var c' :: ces, c :: cs => c == c' && isCVarList ces cs
  | _, _ => false

/-- Check `DScope.Le S1 S2` as a `Bool`. -/
def scopeLeB (S1 S2 : DScope) : Bool :=
  S1.locals.all (S2.locals.contains ·) &&
  S1.ptrs.all (fun x => S2.ptrs.any (ptrEq x)) &&
  S1.consts.all (S2.consts.contains ·) &&
  S1.envs.all (S2.envs.contains ·) &&
  S1.refs.all (S2.refs.contains ·) &&
  S1.fb.all (S2.fb.contains ·) &&
  (S1.fmp.isNone || S1.fmp == S2.fmp) &&
  S1.smallArr.all (S2.smallArr.contains ·)

/-- Recognize the 3-statement checked local compound tail `[letVar t 0, ite ..., assignVar mx t]`. -/
def unCompoundLocalTail? (isSub : Bool) (mx : String) : List MStmt → Option (String × MExpr)
  | [.letVar t (.literal 0),
     .ite (.lt (.localVar mx1) er1) [.panic .arithmeticOverflow] [.assignVar t1 (.sub (.localVar mx2) er2)],
     .assignVar mx3 (.localVar t2)] =>
      if isSub && mx1 == mx && mx2 == mx && mx3 == mx && t1 == t && t2 == t && mexprEq2 er1 er2 then
        some (t, er1)
      else none
  | [.letVar t (.literal 0),
     .ite (.lt (.add (.localVar mx1) er1) (.localVar mx2)) [.panic .arithmeticOverflow] [.assignVar t1 (.add (.localVar mx3) er2)],
     .assignVar mx4 (.localVar t2)] =>
      if !isSub && mx1 == mx && mx2 == mx && mx3 == mx && mx4 == mx && t1 == t && t2 == t && mexprEq2 er1 er2 then
        some (t, er1)
      else none
  | _ => none

/-- Extract `(isSub, cx, rhs)` from `compoundWrap isSub (.var cx) rhs`. -/
def unCompoundLocalCore? : CStmt → Option (Bool × String × CExpr)
  | .exprStmt (.assignment (some .sub) (some (ValueCleanup.uint 256)) (.var cx) rhs) => some (true, cx, rhs)
  | .exprStmt (.assignment (some .add) (some (ValueCleanup.uint 256)) (.var cx) rhs) => some (false, cx, rhs)
  | _ => none

/-- Extract `(t, el, er)` from `mulNTail n t el er`. -/
def unMulNTail? (n : Nat) : List MStmt → Option (String × MExpr × MExpr)
  | [.letVar t (.literal 0),
     .ite (.eq el1 (.literal 0))
       [.ite (.lt (.literal m1) (.mul el2 er2)) [.panic .arithmeticOverflow] [.assignVar t1 (.mul el3 er3)]]
       [.ite (.eq (.div (.mul el4 er4) el5) er5)
         [.ite (.lt (.literal m2) (.mul el6 er6)) [.panic .arithmeticOverflow] [.assignVar t2 (.mul el7 er7)]]
         [.panic .arithmeticOverflow]]] =>
      let mask := 2 ^ n - 1
      if m1 == mask && m2 == mask && t1 == t && t2 == t &&
         mexprEq2 el2 el1 && mexprEq2 el3 el1 && mexprEq2 el4 el1 && mexprEq2 el5 el1 &&
         mexprEq2 el6 el1 && mexprEq2 el7 el1 && mexprEq2 er3 er2 && mexprEq2 er4 er2 &&
         mexprEq2 er5 er2 && mexprEq2 er6 er2 && mexprEq2 er7 er2
      then some (t, el1, er2) else none
  | _ => none

/-- Extract `(h, clean256)` from `.var h` or `.castOp .uintCleanup 256 (.var h)`. -/
def unRetVarOrClean256? : CExpr → Option (String × Bool)
  | .var h => some (h, false)
  | .castOp .uintCleanup 256 (.var h) => some (h, true)
  | _ => none

/-- Check `md` is not `.calleePtr`. -/
def notCalleePtr : Mode → Bool
  | .calleePtr _ _ _ => false
  | _ => true

/-- Join two branch `SOut`s, matching `VeritySolidCore.Direct.chkStmt`. -/
def joinOut (o1 o2 : SOut) : SOut :=
  let sa := if !o1.ft && !o1.rv then o2.S.smallArr
    else if !o2.ft && !o2.rv then o1.S.smallArr
    else o1.S.smallArr.filter (o2.S.smallArr.contains ·)
  let Sm := if !o1.ft then o2.S else if !o2.ft then o1.S else o1.S.meet o2.S
  ⟨o1.ft || o2.ft, o1.rv || o2.rv, { Sm with smallArr := sa }⟩

/-- Check `retCalleeMany` expression list against `Mode.callee cr` and `ces`. -/
def chkRetCalleeMany (st : DStatic) (A : DAssume) (S : DScope) :
    List ECert → List (MExpr × Nat) → List CExpr → Bool
  | [], [], [] => true
  | c :: cs, (me, k) :: cr, ce :: ces =>
      match chkExpr st A S c [] me ce with
      | some (b, true) =>
          decide (b ≤ k) &&
          (match ce with | .var x => S.holdsWord x | _ => true) &&
          chkRetCalleeMany st A S cs cr ces
      | _ => false
  | _, _, _ => false

/-- Extract `(r, k, e, ce)` pairs from `[assignVar r_i e_i]`, `cr = [(localVar r_i, k_i)]`, and `ces`. -/
def extractAssignRetPairs :
    List MStmt → List (MExpr × Nat) → List CExpr → Option (List (String × Nat × MExpr × CExpr))
  | [], [], [] => some []
  | .assignVar r e :: ms, (.localVar r', k) :: cr, ce :: ces =>
      if r == r' && decide (k ≤ 256) then
        (extractAssignRetPairs ms cr ces).map ((r, k, e, ce) :: ·)
      else none
  | _, _, _ => none

mutual
/-- Bool-returning certificate checker for `StC2`, mirroring `VeritySolidCore.Direct.chkStmt`. -/
def chkStmt2 (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) :
    StC2 → List MStmt → CStmt → Option SOut
  | .base c, ms, cs => chkStmt st A S md c ms cs
  | .block c, ms, .block cs => do
      let o ← chkList2 st A S md c ms cs
      ensure (md.retFreeB (declsOfList cs))
      some ⟨o.ft, o.rv, o.S.filterC (declsOfList cs)⟩
  | .captureRet c, ms, .captureReturn [] (.block cs) => do
      let o ← chkList2 st A S (.callee []) c ms cs
      ensure (!o.rv)
      some ⟨o.ft, false, o.S.filterC (declsOfList cs)⟩
  | .captureRetPass c, ms, .captureReturn _ (.block cs) => do
      let o ← chkList2 st A S (.callee []) c ms cs
      ensure (o.ft && !o.rv)
      some ⟨true, false, o.S.filterC (declsOfList cs)⟩
  | .captureRet1 n1 mret pref ce, ms, .captureReturn [t] (.block cs) => do
      let last ← cs.getLast?
      let ces ← CV.returnValues? last
      match ces with
      | [cexpr] => do
          let ss := cs.dropLast
          let o1 ← chkList2 st A S (.callee []) pref (ms.take n1) ss
          ensure (o1.ft && !o1.rv)
          let (b, _) ← chkExpr st A o1.S ce (ms.drop n1) (.localVar mret) cexpr
          let Sfin := o1.S.filterC (declsOfList ss)
          ensure (Sfin.holdsWord t &&
            match CV.var? cexpr with | some x => o1.S.holdsWord x | none => true)
          some ⟨true, false, (Sfin.dropC t).addLocal ⟨mret, t, b, false⟩⟩
      | _ => none
  | .unchecked c, ms, .unchecked (.block cs) => do
      let o ← chkList2 { st with checked := false } A S md c ms cs
      ensure (md.retFreeB (declsOfList cs))
      some ⟨o.ft, o.rv, o.S.filterC (declsOfList cs)⟩
  | .retCalleeMany ecs, [], .returnValues ces =>
      match md with
      | .callee cr =>
          if chkRetCalleeMany st A S ecs cr ces then some ⟨false, true, S⟩ else none
      | _ => none
  | .retCalleeManyAssign ecs, ms, .returnValues ces =>
      match md with
      | .callee cr => do
          let ps ← extractAssignRetPairs ms cr ces
          let rs := ps.map Prod.fst
          ensure (decide rs.Nodup &&
            ps.all (fun p => exprOnlyEnvAndUnwrittenLocals rs p.2.2.1) &&
            chkRetCalleeMany st A S ecs (ps.map fun p => (p.2.2.1, p.2.1)) (ps.map fun p => p.2.2.2))
          some ⟨false, true, S⟩
      | _ => none
  | .ifElse ce ct cf, ms, .ifElse ccond t f => do
      let last ← ms.getLast?
      let (ec, mt, mf) ← MSV.ite? last
      let (bc, _) ← chkExpr st A S ce ms.dropLast ec ccond
      ensure (decide (bc ≤ 256))
      let o1 ← chkStmt2 st A S md ct mt t
      let o2 ← chkStmt2 st A S md cf mf f
      some (joinOut o1 o2)
  | .ifElseNot ce ct cf, ms, .ifElse (.unary .logicalNot ccond) t f => do
      let last ← ms.getLast?
      let (ec, mt, mf) ← MSV.ite? last
      let (bc, _) ← chkExpr st A S ce ms.dropLast ec ccond
      ensure (decide (bc ≤ 256))
      let o1 ← chkStmt2 st A S md ct mf t
      let o2 ← chkStmt2 st A S md cf mt f
      some (joinOut o1 o2)
  | .itePost ce ct cf, .ite ec mt mf :: mpost, .ifElse ccond t f => do
      let (bc, _) ← chkExpr st A S ce [] ec ccond
      ensure (decide (bc ≤ 256) && exprOnlyEnvAndUnwrittenLocals [] ec)
      let o1 ← chkStmt2 st A S md ct (mt ++ mpost) t
      let o2 ← chkStmt2 st A S md cf (mf ++ mpost) f
      ensure (!o1.ft && !o2.ft && o1.rv == o2.rv)
      some ⟨false, o1.rv, { S with smallArr := o1.S.smallArr.filter (o2.S.smallArr.contains ·) }⟩
  | .callVoid g srcs body, ms, .captureReturn [] (.internalCall [] g' args) => do
      ensure (g == g')
      let as ← exprVarNames? args
      let stC := { st with checked := true }
      let G ← chkCallHead stC S g as srcs ms
      ensure G.returns.isEmpty
      let o ← chkStmt2 stC A (calleeScope G.params srcs S.fmp S.smallArr S.consts) (.callee []) body ms G.body
      ensure (o.ft || o.rv)
      some ⟨true, false, { S with fmp := if o.rv then none else o.S.fmp, smallArr := o.S.smallArr }⟩
  | .callOne g srcs r rk body, ms, .captureReturn [t] (.internalCall [t'] g' args) => do
      ensure (g == g' && t == t' && decide (rk ≤ 256))
      let as ← exprVarNames? args
      let stC := { st with checked := true }
      let G ← chkCallHead stC S g as srcs ms
      match G.returns with
      | [b] => do
          ensure (!b.isStorageRef && tyCoercesBitsB b.ty rk && S.holdsWord t)
          let o ← chkStmt2 stC A (calleeScope G.params srcs none S.smallArr S.consts)
            (.callee [(.localVar r, rk)]) body ms G.body
          ensure (!o.ft)
          some ⟨true, false, { (S.dropC t).addLocal ⟨r, t, rk, false⟩ with fmp := none, smallArr := o.S.smallArr }⟩
      | _ => none
  | .callNamed g srcs r rk body, ms, .captureReturn [t] (.internalCall [t'] g' args) => do
      ensure (g == g' && t == t' && decide (rk ≤ 256))
      let as ← exprVarNames? args
      let stC := { st with checked := true }
      let G ← chkCallHead stC S g as srcs ms
      match G.returns with
      | [b] => do
          ensure (!b.isStorageRef && isUintOrAddrTy b.ty && S.holdsWord t &&
            !(G.params.map (·.name)).contains b.name)
          let SG := { calleeScopeN G.params srcs b.name with smallArr := S.smallArr }
          let o ← chkStmt2 stC A SG (.callee [(.localVar r, rk)]) body ms G.body
          ensure (o.S.locals.any (fun l => l.m == r && l.c == b.name && decide (l.bits ≤ rk) && !l.fb32))
          some ⟨true, false, { (S.dropC t).addLocal ⟨r, t, rk, false⟩ with fmp := none, smallArr := o.S.smallArr }⟩
      | _ => none
  | .callMany g srcs rets body, ms, .captureReturn ts (.internalCall ts' g' args) => do
      ensure (g == g' && ts == ts' && !rets.isEmpty && decide ts.Nodup)
      let as ← exprVarNames? args
      let stC := { st with checked := true }
      let G ← chkCallHead stC S g as srcs ms
      ensure (callManyRetsOKB G.returns ts rets &&
        decide ((G.params.map (·.name) ++ G.returns.map (·.name)).Nodup) &&
        ts.all S.holdsWord)
      let SG := calleeScopeMany G.params srcs G.returns S.smallArr S.consts
      let cr := rets.map fun p => (Compiler.CompilationModel.Expr.localVar p.2.1, p.2.2)
      let o ← chkStmt2 stC A SG (.callee cr) body ms G.body
      ensure (!o.ft)
      some ⟨true, false, { addRetLocals S rets with fmp := none, smallArr := o.S.smallArr }⟩
  | .callManyNamed g srcs rets body, ms, .captureReturn ts (.internalCall ts' g' args) => do
      ensure (g == g' && ts == ts' && !rets.isEmpty && decide ts.Nodup)
      let as ← exprVarNames? args
      let stC := { st with checked := true }
      let G ← chkCallHead stC S g as srcs ms
      ensure (callManyRetsOKB G.returns ts rets &&
        decide ((G.params.map (·.name) ++ G.returns.map (·.name)).Nodup) &&
        ts.all S.holdsWord)
      let SG := calleeScopeMany G.params srcs G.returns S.smallArr S.consts
      let cr := rets.map fun p => (Compiler.CompilationModel.Expr.localVar p.2.1, p.2.2)
      let o ← chkStmt2 stC A SG (.callee cr) body ms G.body
      ensure (callManyNamedLinksOKB o.S G.returns rets)
      some ⟨true, false, { addRetLocals S rets with fmp := none, smallArr := o.S.smallArr }⟩
  | .declCheckedSub nl k cl cr, ms, .varDecl ty cv (some ce) => do
      let inner ← stripCleanup256? k ce
      let (op, ca, cb) ← CV.binary? inner
      ensure (isSub op && st.checked)
      match ms.reverse with
      | .letVar mv (.localVar t) :: revPre => do
          let pre := revPre.reverse
          ensure (decide (2 ≤ pre.length))
          let (el, er) ← unCheckedSubTail2 t (pre.drop (pre.length - 2))
          let body := pre.take (pre.length - 2)
          let (bl, nl') ← chkExpr st A S cl (body.take nl) el ca
          let (br, nr') ← chkExpr st A S cr (body.drop nl) er cb
          ensure ((nl' || nr') && decide (bl ≤ 256) && decide (br ≤ 256) &&
            exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars (body.drop nl)) el &&
            !(S.mnames.contains t) && !((S.dropC cv).mnames.contains mv) &&
            exprOnlyEnvAndUnwrittenLocals [t] el && exprOnlyEnvAndUnwrittenLocals [t] er &&
            tyFits ty bl)
          some ⟨true, false, (S.dropC cv).addLocal ⟨mv, cv, bl, false⟩⟩
      | _ => none
  | .boolToUint i, [.letVar mv (.logicalNot (.logicalNot (.localVar mb)))], cs => do
      let l ← S.locals[i]?
      match cs with
      | .ifElse _ (.assign (.var cu) (.word 1)) (.assign (.var cu') (.word 0)) => do
          ensure (cu == cu' && l.m == mb && !l.fb32 && decide (l.bits ≤ 1) &&
            !(S.mnames.contains mv) && S.holdsWord cu && isBoolToUintStmtB l.c cu cs)
          some ⟨true, false, (S.dropC cu).addLocal ⟨mv, cu, 1, false⟩⟩
      | _ => none
  | .branchlessTernary ia ib ic,
      [.letVar mx (.bitXor (.localVar ma) (.localVar mb)),
       .letVar mu (.logicalNot (.logicalNot (.localVar mc))),
       .letVar mp (.mul (.localVar mx') (.localVar mu')),
       .letVar mr (.bitXor (.localVar mb') (.localVar mp'))], cs => do
      let la ← S.locals[ia]?
      let lb ← S.locals[ib]?
      let lc ← S.locals[ic]?
      match md with
      | .callee [(.localVar mr', k)] => do
          let (ch, carg, cret, g) ← unMathTernaryBody? lc.c la.c lb.c cs
          let G ← st.table.lookup? g
          ensure (la.m == ma && lb.m == mb && lc.m == mc &&
            mx' == mx && mu' == mu && mb' == mb && mp' == mp && mr' == mr && k == 256 &&
            !la.fb32 && decide (la.bits ≤ 256) && !lb.fb32 && decide (lb.bits ≤ 256) &&
            !lc.fb32 && decide (lc.bits ≤ 1) &&
            carg != cret && carg != ch && cret != ch &&
            ch != la.c && ch != lb.c && ch != lc.c &&
            isBoolToUintFnB G &&
            mx != la.m && mx != lb.m && mx != lc.m &&
            mu != mx && mu != lb.m && mp != lb.m)
          some ⟨false, true, S⟩
      | _ => none
  | .compoundLocal isSub i cr, ms, cs => do
      let (isSub', cx, rhs) ← unCompoundLocalCore? cs
      let l ← S.locals[i]?
      ensure (isSub == isSub' && cx == l.c && st.checked && !l.fb32 &&
        decide (l.bits ≤ 256) && decide (3 ≤ ms.length))
      let pre := ms.take (ms.length - 3)
      let (t, er) ← unCompoundLocalTail? isSub l.m (ms.drop (ms.length - 3))
      let (br, _) ← chkExpr st A S cr pre er rhs
      ensure (decide (br ≤ 256) && !(S.mnames.contains t) && t != l.m &&
        exprOnlyEnvAndUnwrittenLocals [t] er &&
        exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pre) (.localVar l.m))
      some ⟨true, false, (dropMLocal (S.dropC l.c) l.m).addLocal ⟨l.m, l.c, 256, false⟩⟩
  | .assignLit, [], .assign (.var x) (.word k) => do
      ensure (S.holdsWord x && decide (k < 2 ^ 256))
      some ⟨true, false, (S.dropC x).addEnv (x, .lit k)⟩
  | .retCalleeLet c, ms, .returnValues [ce] =>
      match md, ms.getLast? with
      | .callee [(.localVar r, k)], some (.letVar r' e) => do
          ensure (r == r' && (CV.var? ce).isNone)
          let (b, _) ← chkExpr st A S c ms.dropLast e ce
          ensure (decide (b ≤ k))
          some ⟨false, true, S⟩
      | _, _ => none
  | .retCalleeMulN n nl doubleClean cl cr, ms, .returnValues [ce] =>
      match md, ms.getLast? with
      | .callee [(.localVar r, k)], some (.letVar r' (.localVar t)) => do
          ensure (r == r' && st.checked && decide (0 < n) && decide (n < 256) && decide (n ≤ k))
          let ce0 := match doubleClean, ce with
            | true, .castOp .uintCleanup n' (.castOp .uintCleanup n'' (.binary .mul ca cb)) =>
                if n' == n && n'' == n then some (ca, cb) else none
            | false, .castOp .uintCleanup n' (.binary .mul ca cb) =>
                if n' == n then some (ca, cb) else none
            | _, _ => none
          let (ca, cb) ← ce0
          let pre := ms.dropLast
          ensure (decide (nl + 2 ≤ pre.length))
          let tail := pre.drop (pre.length - 2)
          let (t', el, er) ← unMulNTail? n tail
          ensure (t == t' && !S.mnames.contains t &&
            exprOnlyEnvAndUnwrittenLocals [t] el && exprOnlyEnvAndUnwrittenLocals [t] er)
          let pl := pre.take nl
          let pr := (pre.take (pre.length - 2)).drop nl
          let (bl, nrl) ← chkExpr st A S cl pl el ca
          let (br, _) ← chkExpr st A S cr pr er cb
          ensure (nrl && decide (bl ≤ 256) && decide (br ≤ 256) &&
            exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el)
          some ⟨false, true, S⟩
      | _, _ => none
  | .packedCompound isSub o nVal nSlot cv csl, ms, cs => do
      let (isSub', b, cb, ci, rhs) ← unPackedCompoundCore? cs
      ensure (isSub == isSub' && st.checked && !A.cleanBoolSlots && S.smallArr.isEmpty)
      let pv := ms.take nVal
      let ps := (ms.drop nVal).take nSlot
      let tail := (ms.drop nVal).drop nSlot
      let mask := 2 ^ (8 * b) - 1
      match tail with
      | [.letVar tOld eOld,
         .letVar tL (.bitAnd (.localVar tOld') (.literal mL)),
         .letVar tR (.bitAnd ev (.literal mR)),
         .letVar tRes (.literal 0),
         .ite cond [.panic .arithmeticOverflow] [.assignVar tRes' opE],
         s1, s2] => do
          let (raw, old, es, evTail) ← unLaneTail o b s1 s2 .uint256
          let esOld ← unPackedRead raw o b eOld
          let (_, lay) ← chkSlot st A S csl ps es (.index cb ci)
          let (o', b', cty) ← packedOf lay
          let wantCond : MExpr := if isSub then .lt (.localVar tL) (.localVar tR)
            else .lt (.literal mask) (.add (.localVar tL) (.localVar tR))
          let opOk : Bool := match opE with
            | .sub (.localVar a) (.localVar b') => isSub && a == tL && b' == tR
            | .add (.localVar a) (.localVar b') => !isSub && a == tL && b' == tR
            | _ => false
          let (bv, _) ← chkExpr st A S cv pv ev rhs
          ensure (o' == o && b' == b && (match cty with | .uint256 => true | _ => false) &&
            decide (o + b ≤ 32) &&
            tOld == tOld' && mL == mask && mR == mask && tRes == tRes' &&
            MV.mexprEq esOld es && MV.lvar? evTail == some tRes &&
            MV.mexprEq cond wantCond && opOk &&
            decide (bv ≤ 8 * b) && rawFieldOk st.fields raw &&
            exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) ev &&
            !S.mnames.contains tOld && !S.mnames.contains tL &&
            !S.mnames.contains tR && !S.mnames.contains tRes && !S.mnames.contains old &&
            tL != tR && tL != tRes && tR != tRes && tRes != old &&
            exprOnlyEnvAndUnwrittenLocals [tOld, tL] ev &&
            exprOnlyEnvAndUnwrittenLocals [tOld, tL, tR, tRes, tRes] es &&
            exprOnlyEnvAndUnwrittenLocals [old] es)
          some ⟨true, false, S⟩
      | _ => none
  | .constIfTrue body, ms, .ifElse (.word 1) ct cf => do
      ensure (declsOf cf).isEmpty
      chkStmt2 st A S md body ms ct
  | _, _, _ => none

/-- Bool-returning certificate checker for `LC2`. -/
def chkList2 (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) :
    LC2 → List MStmt → List CStmt → Option SOut
  | .base c, ms, cs => chkList st A S md c ms cs
  | .prefixBase nM nC c rest, ms, cs => do
      let o1 ← chkList st A S md c (ms.take nM) (cs.take nC)
      ensure (o1.ft && !o1.rv)
      let o2 ← chkList2 st A o1.S md rest (ms.drop nM) (cs.drop nC)
      some ⟨o2.ft, o2.rv, o2.S⟩
  | .nil, [], [] => some ⟨true, false, S⟩
  | .skip rest, ms, .skip :: cs => chkList2 st A S md rest ms cs
  | .cons n s rest, ms, c :: cs => do
      let o1 ← chkStmt2 st A S md s (ms.take n) c
      if !o1.ft then
        ensure (ms.drop n).isEmpty
        some ⟨false, o1.rv, o1.S⟩
      else
        ensure (!o1.rv)
        let o2 ← chkList2 st A o1.S md rest (ms.drop n) cs
        some ⟨o2.ft, o2.rv, o2.S⟩
  | .shortAnd nPre ce1 ct rest, ms,
      .varDecl .bool h (some ce1') :: .ifElse (.var h') cthen .skip :: crest => do
      ensure (h == h' && notCalleePtr md)
      match ms.drop nPre with
      | .letVar m1 e1 :: .letVar m2 (.localVar m1') :: .ite (.localVar m1'') mt [] :: mrest => do
          ensure (m1 == m1' && m1 == m1'' && m1 != m2 && !S.mnames.contains m1 && !S.mnames.contains m2)
          let (b1, _) ← chkExpr st A S ce1 (ms.take nPre) e1 ce1'
          ensure (decide (b1 ≤ 1))
          let S1 := (S.dropC h).addLocal ⟨m2, h, 1, false⟩
          let ot ← chkStmt2 st A S1 md ct mt cthen
          ensure (ot.ft && !ot.rv && scopeLeB { S.dropC h with fmp := none } ot.S &&
            ot.S.locals.any (fun l => l.m == m2 && l.c == h && !l.fb32 && decide (l.bits ≤ 1)) &&
            ot.S.smallArr == S.smallArr)
          let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
          chkList2 st A S2 md rest mrest crest
      | _ => none
  | .shortOr nPre ce1 ct rest, ms,
      .varDecl .bool h (some ce1') :: .ifElse (.unary .logicalNot (.var h')) cthen .skip :: crest => do
      ensure (h == h' && notCalleePtr md)
      match ms.drop nPre with
      | .letVar m2 e1 :: .ite e1' [] mt :: mrest => do
          ensure (MV.mexprEq e1' e1 && !S.mnames.contains m2 &&
            exprOnlyEnvAndUnwrittenLocals [m2] e1)
          let (b1, _) ← chkExpr st A S ce1 (ms.take nPre) e1 ce1'
          ensure (decide (b1 ≤ 1))
          let S1 := (S.dropC h).addLocal ⟨m2, h, 1, false⟩
          let ot ← chkStmt2 st A S1 md ct mt cthen
          ensure (ot.ft && !ot.rv && scopeLeB { S.dropC h with fmp := none } ot.S &&
            ot.S.locals.any (fun l => l.m == m2 && l.c == h && !l.fb32 && decide (l.bits ≤ 1)) &&
            ot.S.smallArr == S.smallArr)
          let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
          chkList2 st A S2 md rest mrest crest
      | _ => none
  | .iteAssign nPre bits ce ct cf rest, ms,
      .varDecl ty h none :: .ifElse ccond cthen celse :: crest => do
      ensure (isWordOrBoolTy ty && notCalleePtr md)
      match ms.drop nPre with
      | .letVar m (.literal 0) :: .ite cond mt mf :: mrest => do
          ensure (!(S.dropC h).mnames.contains m && exprOnlyEnvAndUnwrittenLocals [m] cond)
          let (bc, _) ← chkExpr st A (S.dropC h) ce (ms.take nPre) cond ccond
          ensure (decide (bc ≤ 256))
          let S1 := (S.dropC h).addLocal ⟨m, h, bits, false⟩
          let ot ← chkStmt2 st A S1 md ct mt cthen
          let of_ ← chkStmt2 st A S1 md cf mf celse
          ensure (ot.ft && of_.ft && !ot.rv && !of_.rv &&
            scopeLeB { S.dropC h with fmp := none } ot.S &&
            scopeLeB { S.dropC h with fmp := none } of_.S &&
            ot.S.locals.any (fun l => l.m == m && l.c == h && !l.fb32 && decide (l.bits ≤ bits)) &&
            of_.S.locals.any (fun l => l.m == m && l.c == h && !l.fb32 && decide (l.bits ≤ bits)) &&
            ot.S.smallArr == S.smallArr && of_.S.smallArr == S.smallArr)
          let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
          chkList2 st A S2 md rest mrest crest
      | _ => none
  | .tailCallForward g srcs nSetup setup body, ms,
      [.varDecl ty h none, .block blk, .returnValues [retE]] => do
      let (h', clean256) ← unRetVarOrClean256? retE
      ensure (h == h' && isWordOrBoolTy ty)
      match blk.reverse with
      | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g' args) :: revSetup => do
          let setupCs := revSetup.reverse
          ensure (h == h'' && g == g' && r' == r'' && r' == r''' && r' != h)
          let as ← exprVarNames? args
          match md with
          | .callee [(me, bits)] => do
              ensure (!clean256 || decide (bits ≤ 256))
              let S0 := (S.dropC h).addEnv (h, .lit 0)
              let oS ← chkList2 st A S0 md setup (ms.take nSetup) setupCs
              ensure (oS.ft && !oS.rv && scopeLeB (S.dropC h) oS.S &&
                (S.dropC h).cnames.all (fun c => !(declsOfList setupCs).contains c) &&
                !(S.dropC h).cnames.contains r' && !(declsOfList setupCs).contains h &&
                oS.S.holdsWord r' && oS.S.holdsWord h)
              let msG := ms.drop nSetup
              let G ← chkCallHead st oS.S g as srcs msG
              match G.returns with
              | [b0] => do
                  ensure (tyCoercesBitsB b0.ty bits)
                  let oG ← chkStmt2 st A (calleeScope G.params srcs none oS.S.smallArr oS.S.consts)
                    (.callee [(me, bits)]) body msG G.body
                  ensure (!oG.ft && oG.rv)
                  some ⟨false, true, { S with smallArr := oG.S.smallArr }⟩
              | _ => none
          | _ => none
      | _ => none
  | .iteNotCall g srcs nSetup nGuard nDead mPos setup guardBody ct ce rest, ms,
      .varDecl .bool h none :: .block blk :: .ifElse (.unary .logicalNot (.var h')) cthen celse :: crest => do
      ensure (h == h' && notCalleePtr md)
      match blk.reverse with
      | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g' args) :: revSetup => do
          let setupCs := revSetup.reverse
          ensure (h == h'' && g == g' && r' == r'' && r' == r''' && r' != h)
          let as ← exprVarNames? args
          let S0 := (S.dropC h).addEnv (h, .lit 0)
          let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
          let oS ← chkList2 st A S0 guardMd setup (ms.take nSetup) setupCs
          ensure (oS.ft && !oS.rv && scopeLeB (S.dropC h) oS.S &&
            (S.dropC h).cnames.all (fun c => !(declsOfList setupCs).contains c) &&
            !(S.dropC h).cnames.contains r' && !(declsOfList setupCs).contains h &&
            oS.S.holdsWord r' && oS.S.holdsWord h)
          let afterSetup := ms.drop nSetup
          let msG := afterSetup.take nGuard
          match afterSetup.drop nGuard with
          | .letVar cVar (.logicalNot (.logicalNot (.eq (.localVar mPos') (.literal 0)))) :: tail0 => do
              let ds := tail0.take nDead
              match tail0.drop nDead with
              | .ite (.localVar cVar') mt me :: mrest => do
                  ensure (mPos == mPos' && cVar == cVar' && !(S.dropC h).mnames.contains cVar &&
                    deadLetsB ds &&
                    (S.dropC h).mnames.all (fun x => !(stmtListAssignedVars ds).contains x) &&
                    exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) (.localVar cVar))
                  let G ← chkCallHead st oS.S g as srcs msG
                  match G.returns with
                  | [b0] => do
                      ensure (isBoolTy b0.ty)
                      let oG ← chkStmt2 st A (calleeScope G.params srcs none oS.S.smallArr oS.S.consts)
                        guardMd guardBody msG G.body
                      ensure (!oG.ft && oG.rv)
                      let S1 : DScope := { S.dropC h with fmp := none, smallArr := oG.S.smallArr }
                      let ot ← chkStmt2 st A S1 md ct mt cthen
                      let oe ← chkStmt2 st A S1 md ce me celse
                      let oj := joinOut ot oe
                      if !oj.ft then
                        ensure mrest.isEmpty
                        some ⟨false, oj.rv, oj.S⟩
                      else
                        ensure (!oj.rv)
                        let o2 ← chkList2 st A oj.S md rest mrest crest
                        some ⟨o2.ft, o2.rv, o2.S⟩
                  | _ => none
              | _ => none
          | _ => none
      | _ => none
  | .reqNotCall g srcs nSetup nGuard mPos setup guardBody rest, ms,
      .varDecl .bool h none :: .block blk :: .requireCustom (.unary .logicalNot (.var h')) err [] :: crest => do
      ensure (h == h')
      match blk.reverse with
      | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g' args) :: revSetup => do
          let setupCs := revSetup.reverse
          ensure (h == h'' && g == g' && r' == r'' && r' == r''' && r' != h)
          let as ← exprVarNames? args
          let S0 := (S.dropC h).addEnv (h, .lit 0)
          let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
          let oS ← chkList2 st A S0 guardMd setup (ms.take nSetup) setupCs
          ensure (oS.ft && !oS.rv && scopeLeB (S.dropC h) oS.S &&
            (S.dropC h).cnames.all (fun c => !(declsOfList setupCs).contains c) &&
            !(S.dropC h).cnames.contains r' && !(declsOfList setupCs).contains h &&
            oS.S.holdsWord r' && oS.S.holdsWord h)
          let afterSetup := ms.drop nSetup
          let msG := afterSetup.take nGuard
          match afterSetup.drop nGuard with
          | .letVar mNeg (.logicalNot (.logicalNot (.eq (.localVar mPos') (.literal 0)))) ::
            .requireError (.localVar mNeg') err' [] :: mrest => do
              ensure (mPos == mPos' && mNeg == mNeg' && err == err' &&
                !(S.dropC h).mnames.contains mNeg && A.errors.contains (err, []))
              let G ← chkCallHead st oS.S g as srcs msG
              match G.returns with
              | [b0] => do
                  ensure (isBoolTy b0.ty)
                  let oG ← chkStmt2 st A (calleeScope G.params srcs none oS.S.smallArr oS.S.consts)
                    guardMd guardBody msG G.body
                  ensure (!oG.ft && oG.rv)
                  let S1 : DScope := { S.dropC h with fmp := none, smallArr := oG.S.smallArr }
                  chkList2 st A S1 md rest mrest crest
              | _ => none
          | _ => none
      | _ => none
  | .assignNotCall g srcs nSetup nGuard mPos setup guardBody rest, ms,
      .varDecl .bool h none :: .block blk :: .assign (.var dst) (.unary .logicalNot (.var h')) :: crest => do
      ensure (h == h')
      match blk.reverse with
      | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g' args) :: revSetup => do
          let setupCs := revSetup.reverse
          ensure (h == h'' && g == g' && r' == r'' && r' == r''' && r' != h)
          let as ← exprVarNames? args
          let S0 := (S.dropC h).addEnv (h, .lit 0)
          let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
          let oS ← chkList2 st A S0 guardMd setup (ms.take nSetup) setupCs
          ensure (oS.ft && !oS.rv && scopeLeB (S.dropC h) oS.S &&
            (S.dropC h).cnames.all (fun c => !(declsOfList setupCs).contains c) &&
            !(S.dropC h).cnames.contains r' && !(declsOfList setupCs).contains h &&
            oS.S.holdsWord r' && oS.S.holdsWord h && (S.dropC h).holdsWord dst)
          let afterSetup := ms.drop nSetup
          let msG := afterSetup.take nGuard
          match afterSetup.drop nGuard with
          | .assignVar mdst (.logicalNot (.logicalNot (.eq (.localVar mPos') (.literal 0)))) :: mrest => do
              ensure (mPos == mPos' && !((S.dropC h).dropC dst).mnames.contains mdst)
              let G ← chkCallHead st oS.S g as srcs msG
              match G.returns with
              | [b0] => do
                  ensure (isBoolTy b0.ty)
                  let oG ← chkStmt2 st A (calleeScope G.params srcs none oS.S.smallArr oS.S.consts)
                    guardMd guardBody msG G.body
                  ensure (!oG.ft && oG.rv)
                  let S1 : DScope :=
                    ({ S.dropC h with fmp := none, smallArr := oG.S.smallArr }).dropC dst |>.addLocal ⟨mdst, dst, 1, false⟩
                  chkList2 st A S1 md rest mrest crest
              | _ => none
          | _ => none
      | _ => none
  | .mAssign i rest, .assignVar dst (.localVar src) :: mrest, cs => do
      let l ← S.locals[i]?
      ensure (l.m == src && !S.mnames.contains dst)
      chkList2 st A (S.addLocal ⟨dst, l.c, l.bits, l.fb32⟩) md rest mrest cs
  | .iteEarly n nd ce ct rest, ms, .ifElse ccond cthen .skip :: crest => do
      ensure (notCalleePtr md)
      match ms.drop (n + nd) with
      | [.ite ec mt me] => do
          let ds := (ms.drop n).take nd
          let (bc, _) ← chkExpr st A S ce (ms.take n) ec ccond
          ensure (decide (bc ≤ 256) && deadLetsB ds &&
            S.mnames.all (fun x => !(stmtListAssignedVars ds).contains x) &&
            exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) ec)
          let ot ← chkStmt2 st A S md ct mt cthen
          ensure (!ot.ft)
          let oR ← chkList2 st A S md rest me crest
          ensure (ot.S.smallArr == oR.S.smallArr)
          some ⟨oR.ft, ot.rv || oR.rv, oR.S⟩
      | _ => none
  | .forEachConst widen body rest,
    .letVar mbound (.literal N) :: .forEach mi (.localVar mbound') mbody :: mrest,
    .block [.varDecl .uint256 ci (some (.word 0)),
      .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var ci1)) cbound)
        (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci2))) cbody] :: crest =>
      do
        let Sinv := widenScope widen S
        ensure (mbound == mbound' && ci == ci1 && ci == ci2 && isConstBoundExprB N cbound &&
          decide (N < 2 ^ 256) && !Sinv.mnames.contains mbound && !Sinv.mnames.contains mi &&
          !Sinv.cnames.contains ci && Sinv.cnames.all (fun c => !(declsOf cbody).contains c) &&
          exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mbody) (.localVar mi))
        let Sbody := (Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩
        let ob ← chkStmt2 st A Sbody (.callee []) body mbody cbody
        ensure (ob.ft && !ob.rv && scopeLeB Sbody ob.S)
        chkList2 st A Sinv md rest mrest crest
  | .forEachWhileRet nPre pre ce,
    [.letVar flag (.literal 0), .letVar retv (.literal 0), .letVar mbound (.literal N),
     .forEachWhile mi (.localVar mbound') (.eq (.localVar flag1) (.literal 0)) mbody,
     .ite (.eq (.localVar flag2) (.literal 0)) [.assignVar retv2 (.literal defVal)] [],
     .assignVar mOut (.localVar retv3)],
    [.block [.varDecl .uint256 ci (some (.word 0)),
       .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var ci1)) cbound)
         (.exprStmt (.incDec .add false (some (.uint 256)) (.var ci2))) (.block cbodyStmts)],
     .returnValues [.word defVal']] =>
      match md, mbody.reverse, cbodyStmts.reverse with
      | .callee [(.localVar mOut', rk)],
        .ite cond [.assignVar retv1 (.literal hitVal), .assignVar flag3 (.literal 1)] [] :: mPreRev,
        .ifElse ccond (.returnValues [.word hitVal']) .skip :: cPreRev =>
          do
            let mAll := mPreRev.reverse; let mPre := mAll.take nPre; let mCondPre := mAll.drop nPre
            let cPre := cPreRev.reverse
            let Sinv : DScope := { S with fmp := none, consts := [] }
            let Sbody := (Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩
            ensure (mbound == mbound' && flag == flag1 && flag == flag2 && flag == flag3 &&
              retv == retv1 && retv == retv2 && retv == retv3 && mOut == mOut' &&
              ci == ci1 && ci == ci2 && hitVal == hitVal' && defVal == defVal' &&
              isConstBoundExprB N cbound && decide (N < 2 ^ 256) &&
              decide (hitVal < 2 ^ rk) && decide (defVal < 2 ^ rk) && decide (rk ≤ 256) &&
              !Sinv.mnames.contains flag && !Sinv.mnames.contains retv &&
              !Sinv.mnames.contains mbound && !Sinv.mnames.contains mi && !Sinv.cnames.contains ci &&
              flag != retv && flag != mbound && flag != mi &&
              exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar flag) &&
              exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mPre) (.localVar mi) &&
              exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar flag) &&
              exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars mCondPre) (.localVar mi) &&
              Sbody.cnames.all (fun c => !(declsOfList cPre).contains c))
            let op ← chkList2 st A Sbody (.callee []) pre mPre cPre
            ensure (op.ft && !op.rv && scopeLeB Sbody op.S)
            let (bc, _) ← chkExpr st A op.S ce mCondPre cond ccond
            ensure (decide (bc ≤ 256))
            some ⟨false, true, S⟩
      | _, _, _ => none
  | .retRename inner, ms, cs =>
      match md, ms.reverse with
      | .callee [(.localVar mOut, rk)], .assignVar mOut' (.localVar mIn) :: msRev =>
          do
            ensure (mOut == mOut' && decide (rk ≤ 256))
            let o ← chkList2 st A S (.callee [(.localVar mIn, rk)]) inner msRev.reverse cs
            ensure (!o.ft && o.rv)
            some o
      | _, _ => none
  | _, _, _ => none
end

/-- Certificate for `TupleStmtListOK`. -/
inductive TupleLC where
  | prefix (nM nC : Nat) (pre : LC2) (rest : TupleLC)
  | block (body : TupleLC)
  | returnVars (vs cs : List String)
  | callTuple (nSetup : Nat) (setup : LC2) (body : TupleLC)
  deriving Repr

/-- Bool-returning checker for `TupleLC`. -/
def chkTupleLC (st : DStatic) (A : DAssume) (k : Nat) (S : DScope) :
    TupleLC → List MStmt → List CStmt → Bool
  | .prefix nM nC pre rest, ms, cs =>
      match chkList2 st A S (.callee []) pre (ms.take nM) (cs.take nC) with
      | some o => o.ft && !o.rv && chkTupleLC st A k o.S rest (ms.drop nM) (cs.drop nC)
      | none => false
  | .block body, ms, [.block cs] => chkTupleLC st A k S body ms cs
  | .returnVars vs cs, [.returnValues mes], [.returnValues [.tuple ces]] =>
      decide (vs.length == k) && isLocalVarList mes vs && isCVarList ces cs &&
      decide (vs.length == cs.length) &&
      (vs.zip cs).all fun (v, c) =>
        S.locals.any fun l => l.m == v && l.c == c && !l.fb32 && decide (l.bits ≤ 256)
  | .callTuple nSetup setup body, ms,
      [.memoryVarDecl tyH h none,
       .block [.storageAliasFromPath arg base path,
         .memoryVarDecl tyR r none,
         .captureReturn [r'] (.internalCall [r''] g [.var arg']),
         .assign (.var h') (.var r''')],
       .returnValues [.var h'']] =>
      st.checked && isUintTupleTyB k tyH && isUintTupleTyB k tyR &&
      h == h' && h == h'' && r == r' && r == r'' && r == r''' && arg == arg' &&
      arg != h && h != r && path.all isSimplePathExpr &&
      match chkList2 st A (S.dropC h) (.callee []) setup (ms.take nSetup)
          [.storageAliasFromPath arg base path] with
      | some o1 =>
          if !o1.ft || o1.rv then false else
          match st.table.lookup? g with
          | some fn =>
              match fn.params, fn.returns, fn.body with
              | [p], [retB], .block [.skip, .memoryLocalize tyL retName, .block gBody] =>
                  p.isStorageRef && !retB.isStorageRef && isUintTupleTyB k retB.ty &&
                  isUintTupleTyB k tyL && retName == retB.name && p.name != retB.name &&
                  match (o1.S.dropC r).ptrs.find? (fun pt => pt.c == arg) with
                  | some pt =>
                      chkTupleLC st A k (tupleCalleeScope (o1.S.dropC r) p.name pt) body
                        (ms.drop nSetup) gBody
                  | none => false
              | _, _, _ => false
          | none => false
      | none => false
  | _, _, _ => false

/-- Extended top-level certificate (non-restricted). -/
structure DFnCert2 where
  guards : Option (List (Nat × Nat)) := none
  fmp    : Bool := true
  void   : Bool := false
  params : List LocalLink := []
  rets   : List SolType := []
  assume : DAssume := {}
  body   : StC2
  deriving Repr

/-- Top-level checker for `DFnCert2`, mirroring `VeritySolidCore.Direct.chkFn`. -/
def chkFn2 (st : DStatic) (c : DFnCert2) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
      let ms := if c.void then rest.dropLast else rest
      (!c.void || rest.getLast?.map MSV.isStop == some true) &&
      ((chkStmt2 { st with checked := true } c.assume
        { locals := c.params, fmp := if c.guards.isSome && c.fmp then some 128 else none,
          smallArr := c.assume.smallArraySlots }
        (.entry (c.rets.map retSpec)) c.body ms
        cfn.body).map fun o => (o.ft, o.rv)) == some (c.void, false) &&
      retsOKB cfn.returns c.rets && (!c.void || cfn.returns.isEmpty) &&
      paramsOKB c.params cfn.params && decide ((cfn.params.map (·.name)).Nodup) &&
      !cfn.payable && guardsOKB c.guards c.params

/-- Extended top-level certificate for OZ-restricted functions (void and non-void). -/
structure DFnCertA2 where
  guards  : List (Nat × Nat) := []
  nMS     : String
  nMD     : String
  nCheck  : String
  slLen   : Nat
  params  : List LocalLink := []
  rets    : List SolType := []
  preRets : List String := []
  assume  : DAssume := {}
  body    : StC2
  deriving Repr

/-- Top-level checker for `DFnCertA2` (void and non-void OZ-restricted functions). -/
def chkFnA2 (st : DStatic) (c : DFnCertA2) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  let base : DFnCertA := {
    guards := c.guards, nMS := c.nMS, nMD := c.nMD, nCheck := c.nCheck,
    slLen := c.slLen, params := c.params, rets := c.rets, preRets := c.preRets,
    assume := c.assume, body := .skip
  }
  match chkPrologue (some c.guards) true body, ozModBody? cfn.body with
  | some rest, some (cls, (nMS, nMD, nCheck), post) =>
      chkFnABase base cfn cls nMS nMD nCheck &&
      if c.rets.isEmpty then
        c.preRets.isEmpty && cfn.returns.isEmpty &&
        decide ((cfn.params.map (·.name)).Nodup) &&
        decide (c.slLen < rest.length) && (rest.getLast?.map MSV.isStop == some true) &&
        ((chkStmt2 { st with checked := true } c.assume
          { locals := c.params, smallArr := c.assume.smallArraySlots } (.entry []) c.body
          ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) == some false
      else
        match chkPreRets c.preRets rest with
        | none => false
        | some rest1 =>
            match rest1.getLast? >>= MSV.returnValues? with
            | none => false
            | some es =>
                let S0 := { namedScope (preRetLinks base) cfn.returns with smallArr := c.assume.smallArraySlots }
                let specs := c.rets.map retSpec
                decide (c.slLen < rest1.length) &&
                retsOKB cfn.returns c.rets &&
                decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
                cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" &&
                  b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
                c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
                c.params.all (fun l => !c.preRets.contains l.m) &&
                match chkStmt2 { st with checked := true } c.assume S0 (.entry specs) c.body
                    ((rest1.drop c.slLen).dropLast) post with
                | none => false
                | some o => !o.rv && (declsOf post).isEmpty &&
                    (!o.ft || namedLinksB o.S cfn.returns es specs)
  | _, _ => false

/-- Check that every statement in `csPro` is either `.skip` or a word cleanup `x = y & mask` with `x ≠ r`. -/
def csProPreservesRet (r : String) : List CStmt → Bool
  | [] => true
  | .skip :: rest => csProPreservesRet r rest
  | .assign (.var x) (.binary .bitAnd (.var _) (.word _)) :: rest => x != r && csProPreservesRet r rest
  | .assign (.var x) (.castOp .uintCleanup _ (.var _)) :: rest => x != r && csProPreservesRet r rest
  | _ => false

/-- Certificate for a static `k`-word struct-returning view function. -/
structure StructViewCert where
  guards   : Option (List (Nat × Nat)) := none
  fmp      : Bool := true
  params   : List LocalLink := []
  k        : Nat
  msProLen : Nat
  csProLen : Nat
  assume   : DAssume := {}
  pro      : LC2
  body     : TupleLC
  deriving Repr

/-- Top-level checker for `StructViewCert`. -/
def chkStructView (st : DStatic) (c : StructViewCert) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body, cfn.returns, cfn.body with
  | some rest, [retB], .block csAll =>
      let csPro := csAll.take c.csProLen
      match csAll.drop c.csProLen with
      | [.memoryLocalize tyL retName, .block csBody] =>
          !retB.isStorageRef && isUintTupleTyB c.k retB.ty && isUintTupleTyB c.k tyL &&
          retName == retB.name &&
          paramsOKB c.params cfn.params &&
          decide ((cfn.params.map (·.name) ++ [retB.name]).Nodup) &&
          !cfn.payable && guardsOKB c.guards c.params &&
          csProPreservesRet retB.name csPro &&
          let S0 : DScope := {
            locals := c.params,
            fmp := if c.guards.isSome && c.fmp then some 128 else none,
            smallArr := c.assume.smallArraySlots
          }
          match chkList2 { st with checked := true } c.assume S0 (.callee []) c.pro
              (rest.take c.msProLen) csPro with
          | some o1 =>
              o1.ft && !o1.rv &&
              chkTupleLC { st with checked := true } c.assume c.k (o1.S.dropC retB.name)
                c.body (rest.drop c.msProLen) csBody
          | none => false
      | _ => false
  | _, _, _ => false

end VeritySolidCore.Direct.D15b