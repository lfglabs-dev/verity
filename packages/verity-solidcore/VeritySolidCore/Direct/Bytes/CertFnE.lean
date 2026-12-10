import VeritySolidCore.Direct.CertFn
import VeritySolidCore.Direct.D15b.Cert2
import VeritySolidCore.Direct.Bytes.DirectEJudgments
import VeritySolidCore.Direct.Bytes.ExtCodeRulesE
import VeritySolidCore.Direct.Bytes.InitCodeRuleE
import VeritySolidCore.Direct.Bytes.StaticCallRulesE
import VeritySolidCore.Direct.Bytes.StaticCallRuleE2
import VeritySolidCore.Direct.Bytes.StaticCallRuleE2b
import VeritySolidCore.Direct.Bytes.ValueCallRuleE3
import VeritySolidCore.Direct.Bytes.SafeERC20RuleE3c
import VeritySolidCore.Direct.Bytes.NoStateMutC
import VeritySolidCore.Direct.Bytes.StateEnvSafeC
import VeritySolidCore.Direct.Bytes.InitSlotPtrE

/-!
# Environment-relative direct certificates (`CertFnE`)

`StCA`, `LCA`, `DFnCertE`, and the computable Bool checkers `chkStmtE`, `chkListE`, `chkFnE`.
Supports:
- Lifting arbitrary read-only `StC` / `LC` prefixes (`readPure`, `readPureList`) via `noStateMutCStmtE`
  and `noStateMutMStmt`.
- Lifting arbitrary request-free `StC` / `LC` tails (`tailPure`, `tailPureList`).
- Rule E1 (`extCodeZeroRevert`): `if (target.code.length == 0) revert Err(target);`.
- Rule E2 (`staticUint256`): mid-body `staticcall` returning `uint256`, with arbitrary static
  arguments (`uint256` / `address` / `bool`, including `address(this)` via `mLetSelf`).
- Branching (`ifElse`) and blocks (`block`) containing any of the above.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-- An argument (or target) to `staticUint256`: either a general `ECert` expression or a model local
    bound to `contractAddress` matching SolidCore's `Expr.self`. -/
inductive StaticArgC where
  | expr (ec : ECert)
  | selfVar (m : String)
  deriving Repr

mutual
/-- Environment-relative statement certificate. -/
inductive StCA where
  | skip
  | declNone
  | readPure (c : StC)
  | readPure2 (c : StC2)
  | mutPure (c : StC)
  | mutPure2 (c : StC2)
  | tailPure (c : StC)
  | tailPure2 (c : StC2)
  | extCodeZeroRevert (r t1 t2 t3 targetM errName : String)
  | selfCodeZeroAnd (r t1 t2 vM vC : String) (cond : ECert)
  | checkInitializing (arrName slotVar rawVar t1 t2 errName fnCheck fnIsInit fnPtr fnSlot : String) (K : Nat)
  | block (body : LCA)
  | ifElse (cond : ECert) (th el : StCA)
  | ifShortAnd (t1 t2 t3 : String) (c1 c2 : ECert) (th el : StCA)
  | captureVoid (body : StCA)
  | callVoid (srcs : List ArgSrc) (noAliasC : List String) (body : StCA)
  | callRet1 (mret : String) (retBits : Nat) (srcs : List ArgSrc) (noAliasC : List String) (body : StCA)
  | safeERC20 (k : SafeERC20Kind) (n : SafeERC20Names) (tC : ECert) (argCs : List ECert)
      (fnPub fnImpl retVar : String)
  deriving Repr

/-- Environment-relative statement-list certificate. -/
inductive LCA where
  | nil
  | cons (n : Nat) (h : StCA) (t : LCA)
  | readPureList (nM nC : Nat) (lc : LC) (t : LCA)
  | readPureList2 (nM nC : Nat) (lc : LC2) (t : LCA)
  | mutPureList (nM nC : Nat) (lc : LC) (t : LCA)
  | mutPureList2 (nM nC : Nat) (lc : LC2) (t : LCA)
  | callSlotPtr (slotVar rawVar retVar aliasVar fnName slotFn : String) (K : Nat) (t : LCA)
  | tailPureList (lc : LC)
  | tailPureList2 (lc : LC2)
  | mLetAddr (r m : String) (t : LCA)
  | mLetSelf (r : String) (t : LCA)
  | mLetWord (r m : String) (t : LCA)
  | staticUint256 (r hoistVar extVar : String) (sel : Nat) (tArg : StaticArgC)
      (args : List StaticArgC) (t : LCA)
  | staticWord (k : StaticRetKind) (r hoistVar extVar : String) (sel : Nat) (tArg : StaticArgC)
      (args : List StaticArgC) (t : LCA)
  | emptyValueCall (p p' ptr r successVar tmpTuple tM vM : String) (tail : LC)
  | dropC (x : String) (t : LCA)
  deriving Repr
end

mutual
/-- True iff the statement certificate uses `LCA.emptyValueCall`. -/
def StCA.usesValueCall : StCA → Bool
  | .block b => b.usesValueCall
  | .ifElse _ th el => th.usesValueCall || el.usesValueCall
  | .ifShortAnd _ _ _ _ _ th el => th.usesValueCall || el.usesValueCall
  | .captureVoid b => b.usesValueCall
  | .callVoid _ _ b => b.usesValueCall
  | .callRet1 _ _ _ _ b => b.usesValueCall
  | _ => false

/-- True iff the list certificate uses `LCA.emptyValueCall`. -/
def LCA.usesValueCall : LCA → Bool
  | .cons _ h t => h.usesValueCall || t.usesValueCall
  | .readPureList _ _ _ t => t.usesValueCall
  | .readPureList2 _ _ _ t => t.usesValueCall
  | .mutPureList _ _ _ t => t.usesValueCall
  | .mutPureList2 _ _ _ t => t.usesValueCall
  | .callSlotPtr _ _ _ _ _ _ _ t => t.usesValueCall
  | .mLetAddr _ _ t => t.usesValueCall
  | .mLetSelf _ t => t.usesValueCall
  | .mLetWord _ _ t => t.usesValueCall
  | .staticUint256 _ _ _ _ _ _ t => t.usesValueCall
  | .staticWord _ _ _ _ _ _ _ t => t.usesValueCall
  | .emptyValueCall _ _ _ _ _ _ _ _ _ => true
  | .dropC _ t => t.usesValueCall
  | _ => false
end

mutual
/-- True iff the statement certificate uses `StCA.safeERC20`. -/
def StCA.usesSafeERC20 : StCA → Bool
  | .block b => b.usesSafeERC20
  | .ifElse _ th el => th.usesSafeERC20 || el.usesSafeERC20
  | .ifShortAnd _ _ _ _ _ th el => th.usesSafeERC20 || el.usesSafeERC20
  | .captureVoid b => b.usesSafeERC20
  | .callVoid _ _ b => b.usesSafeERC20
  | .callRet1 _ _ _ _ b => b.usesSafeERC20
  | .safeERC20 _ _ _ _ _ _ _ => true
  | _ => false

/-- True iff the list certificate uses `StCA.safeERC20`. -/
def LCA.usesSafeERC20 : LCA → Bool
  | .cons _ h t => h.usesSafeERC20 || t.usesSafeERC20
  | .readPureList _ _ _ t => t.usesSafeERC20
  | .readPureList2 _ _ _ t => t.usesSafeERC20
  | .mutPureList _ _ _ t => t.usesSafeERC20
  | .mutPureList2 _ _ _ t => t.usesSafeERC20
  | .callSlotPtr _ _ _ _ _ _ _ t => t.usesSafeERC20
  | .mLetAddr _ _ t => t.usesSafeERC20
  | .mLetSelf _ t => t.usesSafeERC20
  | .mLetWord _ _ t => t.usesSafeERC20
  | .staticUint256 _ _ _ _ _ _ t => t.usesSafeERC20
  | .staticWord _ _ _ _ _ _ _ t => t.usesSafeERC20
  | .dropC _ t => t.usesSafeERC20
  | _ => false
end

/-- Environment-relative function certificate. -/
structure DFnCertE where
  guards : Option (List (Nat × Nat)) := none
  fmp : Bool := true
  void : Bool := false
  params : List LocalLink := []
  rets : List SolType := []
  assume : DAssume := {}
  /-- Non-storage-alias locals written by `assign (.var x) (.var y)` in `readPure` prefixes. -/
  noAlias : List String := []
  body : StCA
  deriving Repr

/-- Output of `chkStmtE` / `chkListE`. -/
structure OutE where
  S : DScope
  cap : Nat
  keepE : Bool
  ft : Bool
  rv : Bool
  deriving Repr

/-! ## Helpers for `extCodeZeroRevert`, `mLet*`, and `staticUint256` -/

def isMask160 (e : MExpr) : Bool :=
  MV.lit? e == some (2 ^ 160 - 1)

def isParamOrLocal (m : String) (e : MExpr) : Bool :=
  MV.read? e == some m

def isBitAndMask160 (m : String) (e : MExpr) : Bool :=
  match MV.bitAnd? e with
  | some (a, mask) =>
      isMask160 mask &&
      (isParamOrLocal m a ||
        match MV.bitAnd? a with
        | some (a', mask') => isParamOrLocal m a' && isMask160 mask'
        | none => false)
  | none => false

def isContractAddrM : MExpr → Bool
  | .contractAddress => true
  | _ => false

def isSelfMask160 (e : MExpr) : Bool :=
  match MV.bitAnd? e with
  | some (a, mask) => isContractAddrM a && isMask160 mask
  | none => isContractAddrM e

def isSelfC : CExpr → Bool
  | .self => true
  | _ => false

def isStaticArgTy (ty : Ty) (bits : Nat) : Bool :=
  match ty with
  | .uint256 => decide (bits ≤ 256)
  | .address => decide (bits ≤ 160)
  | .bool => decide (bits ≤ 1)
  | _ => false

def chkStaticTarget (st : DStatic) (A : DAssume) (S : DScope) (sv : List String)
    (r : String) (arg : StaticArgC) (tE : MExpr) (targetC : CExpr) : Bool :=
  isAtom tE && atomAvoids r tE &&
  match arg with
  | .expr ec =>
      match chkExpr st A S ec [] tE targetC with
      | some (bits, true) => decide (bits ≤ 160)
      | _ => false
  | .selfVar m =>
      sv.contains m && MV.lvar? tE == some m && isSelfC targetC

def isAddrTy : Ty → Bool
  | .address => true
  | _ => false

def chkStaticArg (st : DStatic) (A : DAssume) (S : DScope) (sv : List String)
    (r : String) (arg : StaticArgC) (aE : MExpr) (argTy : Ty) (argC : CExpr) : Bool :=
  isAtom aE && atomAvoids r aE &&
  match arg with
  | .expr ec =>
      match chkExpr st A S ec [] aE argC with
      | some (bits, true) => isStaticArgTy argTy bits
      | _ => false
  | .selfVar m =>
      sv.contains m && MV.lvar? aE == some m && isAddrTy argTy && isSelfC argC

def chkStaticArgs (st : DStatic) (A : DAssume) (S : DScope) (sv : List String) (r : String) :
    List StaticArgC → List MExpr → List Ty → List CExpr → Bool
  | [], [], [], [] => true
  | a :: as, e :: es, ty :: tys, c :: cs =>
      chkStaticArg st A S sv r a e ty c && chkStaticArgs st A S sv r as es tys cs
  | _, _, _, _ => false

/-- Every argument source is a value (not a storage pointer), so the callee's initial frame
    contains no `Value.storageRef` entries. -/
def argSrcNonPtr : ArgSrc → Bool
  | .ptr _ => false
  | .loc _ | .env _ => true

def isErrorDeclAddr1 (P : Contract) (errName : String) : Bool :=
  match P.errorDecls.find? (fun d => d.name == errName) with
  | some d => match d.fields with | [.address] => true | _ => false
  | none => false

/-- Check the argument expressions of a `SafeERC20.safeTransfer` / `safeTransferFrom` call. -/
def chkSafeERC20Args (st : DStatic) (A : DAssume) (S : DScope) :
    SafeERC20Kind → List ECert → List MExpr → List CExpr → Bool
  | .transfer, [dCert, vCert], [dM, vM], [dC, vC] =>
      chkExpr st A S dCert [] dM dC == some (160, true) &&
      chkExpr st A S vCert [] vM vC == some (256, true)
  | .transferFrom, [fCert, dCert, vCert], [fM, dM, vM], [fC, dC, vC] =>
      chkExpr st A S fCert [] fM fC == some (160, true) &&
      chkExpr st A S dCert [] dM dC == some (160, true) &&
      chkExpr st A S vCert [] vM vC == some (256, true)
  | _, _, _, _ => false

/-- Check a single `StCA.safeERC20` step (Rule E3c). -/
def chkSafeERC20Stmt (st : DStatic) (A : DAssume) (S : DScope) (cap : Nat) (sv : List String)
    (k : SafeERC20Kind) (n : SafeERC20Names) (tCert : ECert) (argCerts : List ECert)
    (fnPub fnImpl retVar : String) (ms : List MStmt) (s : CStmt) : Option OutE :=
  match CV.captureReturn? s with
  | some ([], inner) =>
      match CV.internalCall? inner with
      | some ([], fnC, tC :: argCs) =>
          match matchSafeERC20MStmts? ms with
          | some (k', n', tM, argMs) =>
              if decide (k = k') && decide (n = n') && fnC == fnPub &&
                  n.distinct && A.reverts &&
                  A.errors.any (fun e => e.1 == n.errName && e.2 == [160]) &&
                  isErrorDeclAddr1 st.P n.errName &&
                  isSafeERC20Pair st.table k fnPub fnImpl retVar n.errName &&
                  argMs.all (isSimpleArgMExpr n.writtenVars) &&
                  (tC :: argCs).all (isPlainWordArg S) &&
                  S.fmp.isNone && S.smallArr.isEmpty &&
                  S.mnames.all (fun m => !n.writtenVars.contains m) &&
                  sv.all (fun m => !n.writtenVars.contains m) &&
                  chkExpr st A S tCert [] tM tC == some (160, true) &&
                  chkSafeERC20Args st A S k argCerts argMs argCs then
                some ⟨S, cap, true, true, false⟩
              else none
          | none => none
      | _ => none
  | _ => none

def isCheckInitMStmts (arrName slotVar rawVar t1 t2 errName : String) (K : Nat) : List MStmt → Bool
  | [.letVar sv1 (.literal k1), .letVar rv1 (.localVar sv2),
     .letVar t1a (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement an (.localVar rv2))) (.literal 255)))),
     .letVar t2a (.logicalNot (.localVar t1b)),
     .ite (.localVar t2b) [.requireError (.literal 0) en []] []] =>
      sv1 == slotVar && sv2 == slotVar && rv1 == rawVar && rv2 == rawVar &&
      an == arrName && k1 == K && t1a == t1 && t1b == t1 && t2a == t2 && t2b == t2 &&
      en == errName && slotVar != rawVar && t1 != t2
  | _ => false

def sameRead (m : String) : MExpr → MExpr → Bool
  | .param a, .param b => a == m && b == m
  | .localVar a, .localVar b => a == m && b == m
  | _, _ => false

def isExtCodeMStmts (r t1 t2 t3 targetM errName : String) (ms : List MStmt) : Bool :=
  match ms with
  | [.ecm mod [tE], .letVar t1' (.localVar r'), .letVar t2' (.eq (.localVar t1'') (.literal 0)),
     .ite (.localVar t2'') [.letVar t3' (.bitAnd a mask), .requireError (.literal 0) en [.localVar t3'']] []] =>
      (mod.byteTransport == some (.extCodeSize r)) &&
      (mod == Compiler.ECM.SolidityExtCodeSize.module r) &&
      sameRead targetM tE a && isMask160 mask &&
      t1' == t1 && r' == r && t2' == t2 && t1'' == t1 && t2'' == t2 &&
      t3' == t3 && t3'' == t3 && en == errName
  | _ => false

def isExtCodeCStmt (targetC errName : String) : CStmt → Bool
  | .ifElse (.binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var tc1)))) (.word 0))
      (.block [.revert en [.var tc2]]) .skip =>
      tc1 == targetC && tc2 == targetC && en == errName
  | _ => false

def matchSelfCodeZeroAndM? (r t1 t2 vM : String) : List MStmt → Option MExpr
  | [.letVar t1' cM, .letVar t2' (.localVar t1''),
     .ite (.localVar t1''') [.ecm mod [.contractAddress], .assignVar t2'' (.eq (.localVar r') (.literal 0))] [],
     .letVar vM' (.localVar t2''')] =>
      if t1' == t1 && t1'' == t1 && t1''' == t1 && t2' == t2 && t2'' == t2 && t2''' == t2 &&
          r' == r && vM' == vM && t1 != t2 &&
          (mod.byteTransport == some (.extCodeSize r)) &&
          (mod == Compiler.ECM.SolidityExtCodeSize.module r) then
        some cM
      else none
  | _ => none

def matchSelfCodeZeroAndC? (vC : String) : CStmt → Option CExpr
  | .varDecl .bool vC' (some (.binary .boolAnd cC
      (.binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode .self))) (.word 0)))) =>
      if vC' == vC then some cC else none
  | _ => none

def isStaticWordMGuard (k : StaticRetKind) (r : String) : MStmt → Bool
  | .ite (.gt (.localVar r') (.literal 1)) [.revertEmpty] [] =>
      r' == r && match k with | .bool => true | _ => false
  | .ite (.lt (.localVar r') (.literal bound)) [] [.revertEmpty] =>
      r' == r && match k with | .address => bound == 2 ^ 160 | .uintN n => bound == 2 ^ n | .bool => false
  | _ => false

def isStaticWordHoistBody (k : StaticRetKind) (hv ev : String) : CStmt → Bool
  | .assign (.var hv') (.var ev') =>
      hv' == hv && ev' == ev && match k with | .bool | .address => true | .uintN _ => false
  | .assign (.var hv') (.castOp .uintCleanup b (.var ev')) =>
      hv' == hv && ev' == ev && match k with | .uintN n => b == n | _ => false
  | _ => false

def isStaticWordRetTy (k : StaticRetKind) (ty : Ty) (cl : AbiCleanup) : Bool :=
  match k, ty, cl with
  | .bool, .bool, .none => true
  | .address, .address, .none => true
  | .uintN n, .uint256, .uint m => m == n && k.ok
  | _, _, _ => false

def isWordRetTyB : Ty → Nat → Bool
  | .uint256, b => decide (b ≤ 256)
  | .address, b => decide (b ≤ 160)
  | .bool, b => decide (b ≤ 1)
  | _, _ => false

def findLocalM (S : DScope) (m : String) : Option LocalLink :=
  S.locals.find? (fun l => l.m == m)

/-! ## Statement and statement-list checkers -/

mutual
/-- Environment-relative statement checker. -/
def chkStmtE (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope)
    (cap : Nat) (sv : List String) (md : Mode) : StCA → List MStmt → CStmt → Option OutE
  | .skip, [], .skip => some ⟨S, cap, true, true, false⟩
  | .declNone, [], .varDecl _ x none => some ⟨S.filterC [x], cap, true, true, false⟩
  | .readPure c, ms, s =>
      if sv.all (fun v => !(asgL ms).contains v) && ms.all noStateMutMStmt &&
          noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
            (st.P.immutableFields.map (·.name)) noAlias 24 s then
        match chkStmt st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then
            some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .readPure2 c, ms, s =>
      if sv.all (fun v => !(asgL ms).contains v) && ms.all noStateMutMStmt &&
          noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
            (st.P.immutableFields.map (·.name)) noAlias 24 s then
        match chkStmt2 st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then
            some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .mutPure c, ms, s =>
      if sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms &&
          stateEnvSafeCStmtE st.table 24 s then
        match chkStmt st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then
            some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .mutPure2 c, ms, s =>
      if sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms &&
          stateEnvSafeCStmtE st.table 24 s then
        match chkStmt2 st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then
            some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .tailPure c, ms, s =>
      match chkStmt st A S md c ms s with
      | some o => some ⟨o.S, cap, false, o.ft, o.rv⟩
      | none => none
  | .tailPure2 c, ms, s =>
      match chkStmt2 st A S md c ms s with
      | some o => some ⟨o.S, cap, false, o.ft, o.rv⟩
      | none => none
  | .extCodeZeroRevert r t1 t2 t3 targetM errName, ms, s =>
      match findLocalM S targetM with
      | some l =>
          if !l.fb32 && l.bits == 160 &&
              S.mnames.all (fun n => n != r && n != t1 && n != t2 && n != t3) &&
              sv.all (fun n => n != r && n != t1 && n != t2 && n != t3) &&
              A.reverts && A.errors.any (fun e => e.1 == errName && e.2 == [160]) &&
              isErrorDeclAddr1 st.P errName &&
              isExtCodeMStmts r t1 t2 t3 targetM errName ms &&
              isExtCodeCStmt l.c errName s then
            some ⟨S, cap, true, true, false⟩
          else none
      | none => none
  | .selfCodeZeroAnd r t1 t2 vM vC cond, ms, s =>
      match matchSelfCodeZeroAndM? r t1 t2 vM ms, matchSelfCodeZeroAndC? vC s with
      | some cM, some cC =>
          match chkExpr st A S cond [] cM cC with
          | some (1, true) =>
              if S.mnames.all (fun n => n != r && n != t1 && n != t2 && n != vM) &&
                  sv.all (fun n => n != r && n != t1 && n != t2 && n != vM) &&
                  !S.cnames.contains vC then
                some ⟨S.addLocal ⟨vM, vC, 1, false⟩, cap, true, true, false⟩
              else none
          | _ => none
      | _, _ => none
  | .checkInitializing arrName slotVar rawVar t1 t2 errName fnCheck fnIsInit fnPtr fnSlot K, ms, s =>
      match s with
      | .captureReturn [] (.internalCall [] fnC []) =>
          if fnC == fnCheck && decide (K < 2 ^ 256) && isRawWriteField st.fields arrName &&
              A.reverts && A.errors.any (fun e => e.1 == errName && e.2.isEmpty) &&
              isErrorDecl0 st.P errName &&
              S.mnames.all (fun n => n != slotVar && n != rawVar && n != t1 && n != t2) &&
              sv.all (fun n => n != slotVar && n != rawVar && n != t1 && n != t2) &&
              isCheckInitMStmts arrName slotVar rawVar t1 t2 errName K ms then
            match st.table.lookup? fnCheck, st.table.lookup? fnIsInit,
                  st.table.lookup? fnPtr, st.table.lookup? fnSlot with
            | some Gchk, some Gis, some Gptr, some Gsl =>
                match extractCheckInitFn? Gchk, extractIsInitFn? Gis, extractSlotPtrHelperFn? Gptr with
                | some (fnIs', err'), some fnPtr', some (fnSlot', .struct [.packedScalar 0 8 false .uint256, .packedScalar 8 1 false .bool]) =>
                    if fnIs' == fnIsInit && err' == errName && fnPtr' == fnPtr &&
                        fnSlot' == fnSlot && isConstBytes32Fn K Gsl then
                      some ⟨S, cap, true, true, false⟩
                    else none
                | _, _, _ => none
            | _, _, _, _ => none
          else none
      | _ => none
  | .block body, ms, .block cs =>
      match chkListE st A noAlias S cap sv md body ms cs with
      | some o => some ⟨o.S.filterC (declsOfList cs), o.cap, o.keepE, o.ft, o.rv⟩
      | none => none
  | .ifElse cond th el, [m], .ifElse cC tC eC =>
      match MSV.ite? m with
      | some (cM, tM, eM) =>
          match chkExpr st A S cond [] cM cC with
          | some (1, true) =>
              match chkStmtE st A noAlias S cap sv md th tM tC,
                    chkStmtE st A noAlias S cap sv md el eM eC with
              | some o1, some o2 =>
                  if o1.rv == o2.rv && (declsOf tC).isEmpty && (declsOf eC).isEmpty then
                    if !o1.ft && !o2.ft then
                      some ⟨{}, max o1.cap o2.cap, o1.rv && o1.keepE && o2.keepE, false, o1.rv⟩
                    else if o1.ft && !o2.ft then
                      some ⟨{ o1.S with smallArr := if o1.rv then [] else o1.S.smallArr }, max o1.cap o2.cap, o1.keepE && (!o1.rv || o2.keepE), true, o1.rv⟩
                    else if !o1.ft && o2.ft then
                      some ⟨{ o2.S with smallArr := if o1.rv then [] else o2.S.smallArr }, max o1.cap o2.cap, o2.keepE && (!o1.rv || o1.keepE), true, o1.rv⟩
                    else
                      some ⟨o1.S.meet o2.S, max o1.cap o2.cap, o1.keepE && o2.keepE, true, o1.rv⟩
                  else none
              | _, _ => none
          | _ => none
      | none => none
  | .ifShortAnd t1 t2 t3 c1 c2 th el, ms, s =>
      match ms, s with
      | [.letVar t1a c1M, .letVar t2a (.localVar t1b),
         .ite (.localVar t1c) [.assignVar t2b c2M] [],
         .letVar t3a (.localVar t2c), .ite (.localVar t3b) tM eM],
        .ifElse (.binary .boolAnd c1C c2C) tC eC =>
          if t1a == t1 && t1b == t1 && t1c == t1 && t2a == t2 && t2b == t2 && t2c == t2 &&
              t3a == t3 && t3b == t3 && t1 != t2 &&
              S.mnames.all (fun n => n != t1 && n != t2 && n != t3) &&
              sv.all (fun n => n != t1 && n != t2 && n != t3) then
            match chkExpr st A S c1 [] c1M c1C, chkExpr st A S c2 [] c2M c2C with
            | some (1, true), some (1, true) =>
                match chkStmtE st A noAlias S cap sv md th tM tC,
                      chkStmtE st A noAlias S cap sv md el eM eC with
                | some o1, some o2 =>
                    if o1.rv == o2.rv && (declsOf tC).isEmpty && (declsOf eC).isEmpty then
                      if !o1.ft && !o2.ft then some ⟨{}, max o1.cap o2.cap, o1.rv && o1.keepE && o2.keepE, false, o1.rv⟩
                      else if o1.ft && !o2.ft then some ⟨{ o1.S with smallArr := if o1.rv then [] else o1.S.smallArr }, max o1.cap o2.cap, o1.keepE && (!o1.rv || o2.keepE), true, o1.rv⟩
                      else if !o1.ft && o2.ft then some ⟨{ o2.S with smallArr := if o1.rv then [] else o2.S.smallArr }, max o1.cap o2.cap, o2.keepE && (!o1.rv || o1.keepE), true, o1.rv⟩
                      else some ⟨o1.S.meet o2.S, max o1.cap o2.cap, o1.keepE && o2.keepE, true, o1.rv⟩
                    else none
                | _, _ => none
            | _, _ => none
          else none
      | _, _ => none
  | .captureVoid body, ms, cs =>
      match CV.captureReturn? cs with
      | some (_, inner) =>
          if (declsOf inner).isEmpty then
            match chkStmtE st A noAlias S cap sv (.callee []) body ms inner with
            | some o => if !o.rv then some ⟨o.S, o.cap, o.keepE, o.ft, false⟩ else none
            | none => none
          else none
      | none => none
  | .callVoid srcs noAliasC body, ms, cs =>
      match CV.captureReturn? cs with
      | some ([], inner) =>
          match CV.internalCall? inner with
          | some ([], g, args) =>
              match argVars args, st.lk g with
              | some as, some G =>
                  if sv.isEmpty && G.returns.isEmpty && srcs.all argSrcNonPtr &&
                      callOKAnyB S G as srcs ms then
                    match chkStmtE { st with checked := true } A noAliasC
                        (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap [] (.callee [])
                        body ms G.body with
                    | some o =>
                        if !o.rv then
                          some ⟨{ S with fmp := o.S.fmp, smallArr := o.S.smallArr }, o.cap, o.keepE, true, false⟩
                        else none
                    | none => none
                  else none
              | _, _ => none
          | _ => none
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
                        match chkStmtE { st with checked := true } A noAliasC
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
  | .safeERC20 k n tCert argCerts fnPub fnImpl retVar, ms, s =>
      chkSafeERC20Stmt st A S cap sv k n tCert argCerts fnPub fnImpl retVar ms s
  | _, _, _ => none

/-- Environment-relative statement-list checker. -/
def chkListE (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope)
    (cap : Nat) (sv : List String) (md : Mode) : LCA → List MStmt → List CStmt → Option OutE
  | .nil, [], [] => some ⟨S, cap, true, true, false⟩
  | .cons n h t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStmtE st A noAlias S cap sv md h (ms.take n) c with
        | some o1 =>
            match t, cs with
            | .nil, [] => if n == ms.length then some o1 else none
            | _, _ =>
                if o1.ft && !o1.rv && o1.keepE then
                  chkListE st A noAlias o1.S o1.cap sv md t (ms.drop n) cs
                else none
        | none => none
      else none
  | .readPureList nM nC lc t, ms, cs =>
      let ms1 := ms.take nM
      let cs1 := cs.take nC
      if sv.all (fun v => !(asgL ms1).contains v) && nM ≤ ms.length && nC ≤ cs.length &&
          ms1.all noStateMutMStmt &&
          cs1.all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
            (st.P.immutableFields.map (·.name)) noAlias 24) then
        match chkList st A S md lc ms1 cs1 with
        | some o1 =>
            if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
              chkListE st A noAlias o1.S cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .readPureList2 nM nC lc t, ms, cs =>
      let ms1 := ms.take nM
      let cs1 := cs.take nC
      if sv.all (fun v => !(asgL ms1).contains v) && nM ≤ ms.length && nC ≤ cs.length &&
          ms1.all noStateMutMStmt &&
          cs1.all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
            (st.P.immutableFields.map (·.name)) noAlias 24) then
        match chkList2 st A S md lc ms1 cs1 with
        | some o1 =>
            if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
              chkListE st A noAlias o1.S cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .mutPureList nM nC lc t, ms, cs =>
      let ms1 := ms.take nM
      let cs1 := cs.take nC
      if sv.all (fun v => !(asgL ms1).contains v) && noAlias.isEmpty && nM ≤ ms.length && nC ≤ cs.length &&
          mutSafeMStmts st.fields ms1 && stateEnvSafeCStmtsE st.table 24 cs1 then
        match chkList st A S md lc ms1 cs1 with
        | some o1 =>
            if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
              chkListE st A noAlias o1.S cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .mutPureList2 nM nC lc t, ms, cs =>
      let ms1 := ms.take nM
      let cs1 := cs.take nC
      if sv.all (fun v => !(asgL ms1).contains v) && noAlias.isEmpty && nM ≤ ms.length && nC ≤ cs.length &&
          mutSafeMStmts st.fields ms1 && stateEnvSafeCStmtsE st.table 24 cs1 then
        match chkList2 st A S md lc ms1 cs1 with
        | some o1 =>
            if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
              chkListE st A noAlias o1.S cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .callSlotPtr slotVar rawVar retVar aliasVar fnName slotFn K t, ms, cs =>
      match ms, cs with
      | .letVar sv1 (.literal k1) :: .letVar rv1 (.localVar sv2) :: ms',
        .storageAlias ret1 "__solidcore_uninitialized_storage_return" ::
          .captureReturn [ret2] (.internalCall [ret3] fn' []) ::
          .storageAliasFrom al1 ret4 :: cs' =>
          if sv1 == slotVar && sv2 == slotVar && rv1 == rawVar && k1 == K &&
              ret1 == retVar && ret2 == retVar && ret3 == retVar && ret4 == retVar &&
              al1 == aliasVar && fn' == fnName &&
              decide (K < 2 ^ 256) && noAlias.isEmpty &&
              !S.mnames.contains slotVar && !S.mnames.contains rawVar &&
              !sv.contains slotVar && !sv.contains rawVar &&
              !S.cnames.contains retVar && !S.cnames.contains aliasVar &&
              retVar != aliasVar then
            match st.table.lookup? fnName, st.table.lookup? slotFn with
            | some G, some Gslot =>
                match extractSlotPtrHelperFn? G with
                | some (sf, lay) =>
                    if sf == slotFn && isConstBytes32Fn K Gslot then
                      let S' : DScope := { S with
                        consts := (rawVar, .lit K) :: (slotVar, .lit K) :: S.consts
                        ptrs := ⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs }
                      chkListE st A noAlias S' cap sv md t ms' cs'
                    else none
                | none => none
            | _, _ => none
          else none
      | _, _ => none
  | .tailPureList lc, ms, cs =>
      match chkList st A S md lc ms cs with
      | some o => some ⟨o.S, cap, false, o.ft, o.rv⟩
      | none => none
  | .tailPureList2 lc, ms, cs =>
      match chkList2 st A S md lc ms cs with
      | some o => some ⟨o.S, cap, false, o.ft, o.rv⟩
      | none => none
  | .mLetAddr r m t, ms0 :: ms, cs =>
      match MSV.letVar? ms0, findLocalM S m with
      | some (r', e), some l =>
          if r' == r && !l.fb32 && decide (l.bits ≤ 160) &&
              !S.mnames.contains r && !sv.contains r && isBitAndMask160 m e then
            chkListE st A noAlias (S.addLocal ⟨r, l.c, 160, false⟩) cap sv md t ms cs
          else none
      | _, _ => none
  | .mLetSelf r t, ms0 :: ms, cs =>
      match MSV.letVar? ms0 with
      | some (r', e) =>
          if r' == r && !S.mnames.contains r && !sv.contains r && isSelfMask160 e then
            chkListE st A noAlias S cap (r :: sv) md t ms cs
          else none
      | none => none
  | .mLetWord r m t, ms0 :: ms, cs =>
      match MSV.letVar? ms0, findLocalM S m with
      | some (r', e), some l =>
          if r' == r && !l.fb32 && !S.mnames.contains r && !sv.contains r &&
              isParamOrLocal m e then
            chkListE st A noAlias (S.addLocal ⟨r, l.c, l.bits, false⟩) cap sv md t ms cs
          else none
      | _, _ => none
  | .staticUint256 r hoistVar extVar sel tArg args t, ms, cs =>
      match ms, cs with
      | (.ecm mod (tE :: aEs)) :: ms',
        (.varDecl .uint256 hv none) ::
          (.tryExternalCall .staticcall targetC
            (.encode .withSelector (some (.word sel')) [] argTys argCs)
            (.word 0) none false false [⟨ev, .uint256, false⟩] [.uint 256]
            (.assign (.var hv') (.castOp .uintCleanup 256 (.var ev'))) []) :: cs' =>
          let cap' := cap + ((4 + aEs.length * 32 + 31) / 32) * 32
          if hv == hoistVar && hv' == hoistVar && ev == extVar && ev' == extVar &&
              sel' == sel && decide (sel < 2 ^ 32) && hoistVar != extVar &&
              (mod.byteTransport == some (.staticUint256 r sel aEs.length)) &&
              (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) &&
              S.mnames.all (· != r) && !sv.contains r && !S.cnames.contains hoistVar &&
              decide (cap' < 2 ^ 256) && S.fmp.isNone && S.smallArr.isEmpty &&
              chkStaticTarget st A S sv r tArg tE targetC &&
              chkStaticArgs st A S sv r args aEs argTys argCs then
            chkListE st A noAlias (S.addLocal ⟨r, hoistVar, 256, false⟩) cap' sv md t ms' cs'
          else none
      | _, _ => none
  | .staticWord k r hoistVar extVar sel tArg args t, ms, cs =>
      match ms, cs with
      | (.ecm mod (tE :: aEs)) :: mg :: ms',
        (.varDecl tyH hv none) ::
          (.tryExternalCall .staticcall targetC
            (.encode .withSelector (some (.word sel')) [] argTys argCs)
            (.word 0) none false false [⟨ev, tyR, false⟩] [cl] bodyH []) :: cs' =>
          let cap' := cap + ((4 + aEs.length * 32 + 31) / 32) * 32
          if k.ok && isStaticWordRetTy k tyH cl && isStaticWordRetTy k tyR cl &&
              isStaticWordHoistBody k hoistVar extVar bodyH &&
              isStaticWordMGuard k r mg &&
              hv == hoistVar && ev == extVar &&
              sel' == sel && decide (sel < 2 ^ 32) && hoistVar != extVar &&
              (mod.byteTransport == some (.staticUint256 r sel aEs.length)) &&
              (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) &&
              S.mnames.all (· != r) && !sv.contains r && !S.cnames.contains hoistVar &&
              decide (cap' < 2 ^ 256) && S.fmp.isNone && S.smallArr.isEmpty &&
              chkStaticTarget st A S sv r tArg tE targetC &&
              chkStaticArgs st A S sv r args aEs argTys argCs then
            chkListE st A noAlias (S.addLocal ⟨r, hoistVar, k.bits, false⟩) cap' sv md t ms' cs'
          else none
      | _, _ => none
  | .emptyValueCall p p' ptr r successVar tmpTuple tM vM tail, ms, cs =>
      match matchZeroAllocMStmts? ms, cs with
      | some (p0, p0', ptr0,
          (.ecm mod [tE, vE, .localVar ptr', .literal 0, .literal 0, .literal 0]) ::
          (.letVar sv' (.localVar r')) :: msTail),
        (.varDecl .bool svC none) ::
          (.varDecl (.tuple [.bool, .bytesCalldata]) tmpC
            (some (.lowLevelCall .call (.var tC) (.newBytes (.word 0)) (.var vC) none false))) ::
          (.assignTuple [some (.var svC'), none] (.var tmpC')) :: csTail =>
          match findLocalM S tM, findLocalM S vM with
          | some lt, some lv =>
              if p0 == p && p0' == p' && ptr0 == ptr &&
                  !lt.fb32 && decide (lt.bits ≤ 160) && !lv.fb32 && decide (lv.bits ≤ 256) &&
                  lt.c == tC && lv.c == vC &&
                  MV.read? tE == some tM && MV.read? vE == some vM && ptr' == ptr && sv' == successVar && r' == r &&
                  svC == successVar && svC' == successVar && tmpC == tmpTuple && tmpC' == tmpTuple &&
                  (mod.byteTransport == some (.yulMemoryValueCall r)) &&
                  (mod == Compiler.ECM.YulMemoryValueCall.module r) &&
                  p != p' && successVar != tmpTuple && successVar != tC && successVar != vC &&
                  decide (cap ≤ 18446744073709551615) && S.fmp.isNone && S.smallArr.isEmpty &&
                  S.mnames.all (fun n => n != p && n != p' && n != ptr && n != r && n != successVar) &&
                  S.cnames.all (fun n => n != successVar && n != tmpTuple) then
                match chkList st A (S.addLocal ⟨successVar, successVar, 1, false⟩) md tail msTail csTail with
                | some o => some ⟨o.S, cap, false, o.ft, o.rv⟩
                | none => none
              else none
          | _, _ => none
      | _, _ => none
  | .dropC x t, ms, cs =>
      chkListE st A noAlias (S.filterC [x]) cap sv md t ms cs
  | _, _, _ => none
end

/-! ## The environment-relative function checker -/

/-- **Environment-relative direct function checker.** -/
def chkFnE (st : DStatic) (c : DFnCertE) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
      let ms := if c.void then rest.dropLast else rest
      c.guards.isSome && c.fmp &&
      !c.assume.cleanBoolSlots &&
      (!c.void || rest.getLast?.map MSV.isStop == some true) &&
      ((chkStmtE { st with checked := true } c.assume c.noAlias
        { locals := c.params, smallArr := c.assume.smallArraySlots } 128 [] (.entry (c.rets.map retSpec)) c.body ms
        cfn.body).map fun o => (o.ft, o.rv)) == some (c.void, false) &&
      retsOKB cfn.returns c.rets && cfn.returns.all (fun b => !b.isStorageRef) &&
      (!c.void || cfn.returns.isEmpty) &&
      paramsOKB c.params cfn.params && decide ((cfn.params.map (·.name)).Nodup) &&
      !cfn.payable && guardsOKB c.guards c.params

end VeritySolidCore.Direct.Bytes
