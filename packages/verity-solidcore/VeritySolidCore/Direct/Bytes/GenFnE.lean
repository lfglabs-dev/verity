import VeritySolidCore.Direct.Bytes.CertFnE
import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.D15b.Gen2

/-!
# Untrusted generator for environment-relative direct certificates (`GenFnE`)

`genFnE` constructs a `DFnCertE` for external functions that contain mid-body `extcodesize`
guards (Rule E1) and/or `staticcall` word views (Rule E2), with arbitrary read-only `StC`/`LC`
prefixes and arbitrary request-free `StC`/`LC` tails. It is untrusted: `chkFnE` validates every
certificate it returns.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Direct VeritySolidCore.Direct.D15b

set_option autoImplicit false

/-! ## Collecting `noAlias` locals and inspecting AST shapes -/

def collectNoAliasStmt (storNames immNames : List String) (s : CStmt) : List String :=
  calleeNoAliasC storNames immNames s

def dedupStr : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then dedupStr xs else x :: dedupStr xs

private def genParamsE (gs : List (Nat × Nat)) (cfn : FunctionDef) : List LocalLink :=
  (List.range cfn.params.length).zip cfn.params |>.map fun ip =>
    let bits := match gs.find? (·.1 == ip.1) with
      | some g => g.2
      | none => if tyEqB ip.2.ty .address then 160 else 256
    ⟨ip.2.name, ip.2.name, bits, false⟩

private def retSolTyE? : Ty → Option SolType
  | .uint256 => some (.uintN 256)
  | .address => some .address
  | .bool => some .bool
  | .fixedBytes n => if 1 ≤ n ∧ n ≤ 32 then some (.bytesN n) else none
  | _ => none

private def isExtCodeEcm : MStmt → Bool
  | .ecm mod [_] => match mod.byteTransport with | some (.extCodeSize _) => true | _ => false
  | _ => false

private def isStaticUintEcm : MStmt → Bool
  | .ecm mod (_ :: _) => match mod.byteTransport with | some (.staticUint256 _ _ _) => true | _ => false
  | _ => false

private def isAnyEcmStmt : MStmt → Bool
  | .ecm _ _ => true
  | _ => false

partial def hasAnyEcm : MStmt → Bool
  | .ecm _ _ => true
  | .ite _ t e => t.any hasAnyEcm || e.any hasAnyEcm
  | .forEach _ _ b => b.any hasAnyEcm
  | _ => false

partial def hasForEachM : MStmt → Bool
  | .forEach _ _ _ => true
  | .ite _ t e => t.any hasForEachM || e.any hasForEachM
  | _ => false

private def isZeroAllocValueCallM (ms : List MStmt) : Bool :=
  match matchZeroAllocMStmts? ms with
  | some (_, _, _, .ecm mod [_, _, _, .literal 0, .literal 0, .literal 0] :: .letVar _ (.localVar _) :: _) =>
      match mod.byteTransport with | some (.yulMemoryValueCall _) => true | _ => false
  | _ => false

/-- True if `ms` starts with 1+ `letVar`s leading immediately into a `staticUint256` or `yulMemoryValueCall` `.ecm`. -/
private def startsWithLetsToStaticEcm : List MStmt → Bool
  | .letVar _ _ :: rest =>
      isZeroAllocValueCallM rest ||
      match rest with
      | m :: _ => isStaticUintEcm m || startsWithLetsToStaticEcm rest
      | [] => false
  | _ => false

private def matchSelfCodeZeroAndMSlice? : List MStmt → Option (String × String × String × String × MExpr)
  | .letVar t1 cM :: .letVar t2 (.localVar t1') ::
      .ite (.localVar t1'') [.ecm mod [.contractAddress], .assignVar t2' (.eq (.localVar r) (.literal 0))] [] ::
      .letVar vM (.localVar t2'') :: _ =>
      if t1' == t1 && t1'' == t1 && t2' == t2 && t2'' == t2 && t1 != t2 &&
          (mod.byteTransport == some (.extCodeSize r)) &&
          (mod == Compiler.ECM.SolidityExtCodeSize.module r) then
        some (r, t1, t2, vM, cM)
      else none
  | _ => none

private def matchSelfCodeZeroAndCSlice? : CStmt → Option (String × CExpr)
  | .varDecl .bool vC (some (.binary .boolAnd cC
      (.binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode .self))) (.word 0)))) =>
      some (vC, cC)
  | _ => none

private def matchStaticWordKind? : Ty → AbiCleanup → Option StaticRetKind
  | .bool, .none => some .bool
  | .address, .none => some .address
  | .uint256, .uint n => if n < 256 && (StaticRetKind.uintN n).ok then some (.uintN n) else none
  | _, _ => none

private def findNextSpecialM (i : Nat) : List MStmt → Option Nat
  | [] => none
  | m :: rest =>
      let all := m :: rest
      if isAnyEcmStmt m || (matchSelfCodeZeroAndMSlice? all).isSome ||
          isZeroAllocValueCallM all ||
          (all.length ≥ 13 && (matchSafeERC20MStmts? (all.take 13)).isSome) ||
          (all.length ≥ 15 && (matchSafeERC20MStmts? (all.take 15)).isSome) then some i
      else findNextSpecialM (i + 1) rest

private def matchExtCodeM? : List MStmt → Option (String × String × String × String × String × String)
  | [.ecm mod [tE], .letVar t1 (.localVar r'), .letVar t2 (.eq (.localVar t1') (.literal 0)),
     .ite (.localVar t2') [.letVar t3 (.bitAnd a mask), .requireError (.literal 0) errName [.localVar t3']] []] =>
      match mod.byteTransport, MV.read? tE with
      | some (.extCodeSize r), some targetM =>
          if (mod == Compiler.ECM.SolidityExtCodeSize.module r) && sameRead targetM tE a &&
              isMask160 mask && r' == r && t1' == t1 && t2' == t2 && t3' == t3 then
            some (r, t1, t2, t3, targetM, errName)
          else none
      | _, _ => none
  | _ => none

private def isExtCodeCoreStmt : CStmt → Bool
  | .ifElse (.binary .eq (.castOp .uintCleanup 256 (.length (.envBytesLookup .accountCode (.var _)))) (.word 0))
      (.block [.revert _ [.var _]]) .skip => true
  | _ => false

private def isStaticCallPair : List CStmt → Bool
  | .varDecl .uint256 _ none :: .tryExternalCall .staticcall _ (.encode .withSelector (some (.word _)) [] _ _)
      (.word 0) none false false [_] [.uint 256] (.assign (.var _) (.castOp .uintCleanup 256 (.var _))) [] :: _ => true
  | .varDecl tyH _ none :: .tryExternalCall .staticcall _ (.encode .withSelector (some (.word _)) [] _ _)
      (.word 0) none false false [⟨_, tyR, false⟩] [cl] _ [] :: _ =>
      (matchStaticWordKind? tyH cl).isSome && (matchStaticWordKind? tyR cl).isSome
  | _ => false

private def isEmptyValueCallTriple : List CStmt → Bool
  | .varDecl .bool _ none ::
    .varDecl (.tuple [.bool, .bytesCalldata]) _
      (some (.lowLevelCall .call (.var _) (.newBytes (.word 0)) (.var _) none false)) ::
    .assignTuple [some (.var _), none] (.var _) :: _ => true
  | _ => false

private def isCallSlotPtrTriple : List CStmt → Bool
  | .storageAlias _ "__solidcore_uninitialized_storage_return" ::
    .captureReturn [_] (.internalCall [_] _ []) ::
    .storageAliasFrom _ _ :: _ => true
  | _ => false

private def isVoidCallStmt : CStmt → Bool
  | .captureReturn [] (.internalCall [] _ _) => true
  | .captureReturn [] (.block _) => true
  | _ => false

private def isShadowDeclC (cnames : List String) : List CStmt → Bool
  | .varDecl _ x none :: rest =>
      cnames.contains x && !isStaticCallPair (.varDecl .uint256 x none :: rest) &&
      !isEmptyValueCallTriple (.varDecl .bool x none :: rest)
  | _ => false

private def isSafeERC20CallC (table : FunctionTable) : CStmt → Bool
  | .captureReturn [] (.internalCall [] fnPub (_ :: _)) =>
      match table.find? (·.name == fnPub) with
      | some fp => (extractSafeERC20Pub? fp.body).isSome
      | none => false
  | _ => false

private def isSafeERC20BlockC (table : FunctionTable) : CStmt → Bool
  | .block l => match l.getLast? with | some s => isSafeERC20CallC table s | none => false
  | _ => false

private def exprHasCodeLookup : CExpr → Bool
  | .envBytesLookup .accountCode _ => true
  | .unary _ a | .castOp _ _ a | .length a | .keccak256 a => exprHasCodeLookup a
  | .binary _ a b | .index a b => exprHasCodeLookup a || exprHasCodeLookup b
  | .ternary c t e => exprHasCodeLookup c || exprHasCodeLookup t || exprHasCodeLookup e
  | .lowLevelCall _ _ _ _ _ _ => true
  | _ => false

private def hasExtCallC (table : FunctionTable) : Nat → CStmt → Bool
  | 0, _ => false
  | _, .tryExternalCall _ _ _ _ _ _ _ _ _ _ _ => true
  | _, .varDecl _ _ (some e) => exprHasCodeLookup e
  | _, .assign _ e => exprHasCodeLookup e
  | f + 1, .block ss => ss.any (hasExtCallC table f)
  | f + 1, .ifElse _ t e => hasExtCallC table f t || hasExtCallC table f e
  | f + 1, .captureReturn _ b => hasExtCallC table f b
  | f + 1, .internalCall _ g _ =>
      match table.lookup? g with
      | some G => hasExtCallC table f G.body
      | none => false
  | _, _ => false

private def wordRetBits? : Ty → Option Nat
  | .uint256 => some 256
  | .address => some 160
  | .bool => some 1
  | _ => none

private def isCallRet1StmtC (table : FunctionTable) : CStmt → Bool
  | .captureReturn [t] (.internalCall [t'] g _) =>
      t == t' && match table.lookup? g with
      | some G => match G.returns with
          | [b] => !b.isStorageRef && (wordRetBits? b.ty).isSome && hasExtCallC table 4 G.body
          | _ => false
      | none => false
  | _ => false

private def isCallRet1BlockC (table : FunctionTable) : CStmt → Bool
  | .block ss => ss.any (isCallRet1StmtC table)
  | _ => false

private def isExtIfElseC (table : FunctionTable) : CStmt → Bool
  | .ifElse _ t e => hasExtCallC table 4 t || hasExtCallC table 4 e
  | _ => false

private partial def mstmtDefVar? : MStmt → Option String
  | .letVar r _ => some r
  | .assignVar r _ => some r
  | .ecm mod _ => match mod.byteTransport with | some (.staticUint256 r _ _) => some r | _ => none
  | .ite _ t _ => t.getLast?.bind mstmtDefVar?
  | _ => none

private def findNextSpecialC (table : FunctionTable) (noAlias cnames : List String) : Nat → List CStmt → Option Nat
  | _, [] => none
  | i, c :: cs =>
      if isExtCodeCoreStmt c || (matchSelfCodeZeroAndCSlice? c).isSome ||
          isStaticCallPair (c :: cs) || isEmptyValueCallTriple (c :: cs) ||
          (noAlias.isEmpty && isCallSlotPtrTriple (c :: cs)) || isShadowDeclC cnames (c :: cs) ||
          isSafeERC20CallC table c || isSafeERC20BlockC table c ||
          isCallRet1StmtC table c || isCallRet1BlockC table c || isExtIfElseC table c then some i
      else findNextSpecialC table noAlias cnames (i + 1) cs

private def unwrapBitAndMask160? (e : MExpr) : Option String :=
  match MV.bitAnd? e with
  | some (a, mask) =>
      if isMask160 mask then
        match MV.read? a with
        | some m => some m
        | none =>
            match MV.bitAnd? a with
            | some (a', mask') => if isMask160 mask' then MV.read? a' else none
            | none => none
      else none
  | none => none

private def wrapPurePrefix (st : DStatic) (noAlias : List String) (nUsed k : Nat)
    (ms1 : List MStmt) (cs1 : List CStmt) (lc1 : LC) (tl : LCA) : Option LCA :=
  if ms1.all noStateMutMStmt &&
      cs1.all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
        (st.P.immutableFields.map (·.name)) noAlias 24) then
    some (.readPureList nUsed k lc1 tl)
  else if noAlias.isEmpty && mutSafeMStmts st.fields ms1 && stateEnvSafeCStmtsE st.table 24 cs1 then
    some (.mutPureList nUsed k lc1 tl)
  else none

private def wrapPurePrefix2 (st : DStatic) (noAlias : List String) (nUsed k : Nat)
    (ms1 : List MStmt) (cs1 : List CStmt) (lc1 : LC2) (tl : LCA) : Option LCA :=
  if ms1.all noStateMutMStmt &&
      cs1.all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name))
        (st.P.immutableFields.map (·.name)) noAlias 24) then
    some (.readPureList2 nUsed k lc1 tl)
  else if noAlias.isEmpty && mutSafeMStmts st.fields ms1 && stateEnvSafeCStmtsE st.table 24 cs1 then
    some (.mutPureList2 nUsed k lc1 tl)
  else none

private def genStaticArgE (st : DStatic) (A : DAssume) (S : DScope) (sv : List String)
    (e : MExpr) (ce : CExpr) : Option StaticArgC :=
  match MV.lvar? e, ce with
  | some m, .self =>
      if sv.contains m then some (.selfVar m) else none
  | _, _ =>
      match genExpr 64 st A S [] e ce with
      | some ec => some (.expr ec)
      | none => none

private def genStaticArgsE (st : DStatic) (A : DAssume) (S : DScope) (sv : List String) :
    List MExpr → List CExpr → Option (List StaticArgC)
  | [], [] => some []
  | e :: es, c :: cs => do
      let a ← genStaticArgE st A S sv e c
      let rest ← genStaticArgsE st A S sv es cs
      some (a :: rest)
  | _, _ => none

private def findArgSrcE (S : DScope) (a : String) : Option ArgSrc :=
  match S.locals.find? (·.c == a) with
  | some l => some (.loc l)
  | none =>
      match S.envs.find? (·.1 == a) with
      | some (_, w) => some (.env w)
      | none => none

private def modeToGMode : Mode → GMode
  | .entry specs => .entry specs
  | _ => .calleeVoid

private def isCalleeMode : Mode → Bool
  | .callee _ => true
  | _ => false

private def genTailStmt (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (sv : List String) (md : Mode)
    (ms : List MStmt) (s : CStmt) : Option StCA :=
  if ms.any hasAnyEcm then none
  else
    let canRead := isCalleeMode md && sv.all (fun v => !(asgL ms).contains v) && ms.all noStateMutMStmt &&
      noStateMutCStmtE st.table (st.P.storageFields.map (·.name)) (st.P.immutableFields.map (·.name)) noAlias 24 s
    let canMut := isCalleeMode md && sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms && stateEnvSafeCStmtE st.table 24 s
    let fuel := if ms.length ≤ 10 then 24 else 10
    match genStmt fuel st A S (modeToGMode md) ms s with
    | some p =>
        if canRead then
          match chkStmt st A S md p.1 ms s with
          | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some (.readPure p.1) else some (.tailPure p.1)
          | none => some (.tailPure p.1)
        else if canMut then
          match chkStmt st A S md p.1 ms s with
          | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some (.mutPure p.1) else some (.tailPure p.1)
          | none => some (.tailPure p.1)
        else some (.tailPure p.1)
    | none =>
        if ms.length ≤ 45 then
          let f2 := if ms.length ≤ 20 then 16 else 8
          match genStmt2 f2 st A S md ms s with
          | some (c, nUsed, _) =>
              if nUsed == ms.length then
                if canRead then
                  match chkStmt2 st A S md c ms s with
                  | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some (.readPure2 c) else some (.tailPure2 c)
                  | none => some (.tailPure2 c)
                else if canMut then
                  match chkStmt2 st A S md c ms s with
                  | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some (.mutPure2 c) else some (.tailPure2 c)
                  | none => some (.tailPure2 c)
                else some (.tailPure2 c)
              else none
          | none => none
        else none

private def genTailList (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (sv : List String) (md : Mode)
    (ms : List MStmt) (cs : List CStmt) : Option LCA :=
  if ms.any hasAnyEcm then none
  else
    let trySingle : Option LCA :=
      match cs with
      | [c] => if isCalleeMode md then (genTailStmt st A noAlias S sv md ms c).map (fun h => .cons ms.length h .nil) else none
      | _ => none
    match trySingle with
    | some res => some res
    | none =>
    let canRead := isCalleeMode md && sv.all (fun v => !(asgL ms).contains v) && ms.all noStateMutMStmt &&
      cs.all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name)) (st.P.immutableFields.map (·.name)) noAlias 24)
    let canMut := isCalleeMode md && sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms && stateEnvSafeCStmtsE st.table 24 cs
    let fuel := if cs.length ≤ 4 then 24 else 12
    match genList fuel st A S (modeToGMode md) ms cs with
    | some (lc, nUsed, _) =>
        if nUsed == ms.length then
          if canRead then
            match chkList st A S md lc ms cs with
            | some o => if o.ft && !o.rv && o.S.fmp.isNone && o.S.smallArr.isEmpty then
                some (.readPureList ms.length cs.length lc .nil) else some (.tailPureList lc)
            | none => some (.tailPureList lc)
          else if canMut then
            match chkList st A S md lc ms cs with
            | some o => if o.ft && !o.rv && o.S.fmp.isNone && o.S.smallArr.isEmpty then
                some (.mutPureList ms.length cs.length lc .nil) else some (.tailPureList lc)
            | none => some (.tailPureList lc)
          else some (.tailPureList lc)
        else none
    | none =>
        if ms.length ≤ 45 then
          let f2 := if ms.length ≤ 20 then 16 else 8
          match genList2 f2 st A S md ms cs with
          | some (lc, nUsed, _) =>
              if nUsed == ms.length then
                if canRead then
                  match chkList2 st A S md lc ms cs with
                  | some o => if o.ft && !o.rv && o.S.fmp.isNone && o.S.smallArr.isEmpty then
                      some (.readPureList2 ms.length cs.length lc .nil) else some (.tailPureList2 lc)
                  | none => some (.tailPureList2 lc)
                else if canMut then
                  match chkList2 st A S md lc ms cs with
                  | some o => if o.ft && !o.rv && o.S.fmp.isNone && o.S.smallArr.isEmpty then
                      some (.mutPureList2 ms.length cs.length lc .nil) else some (.tailPureList2 lc)
                  | none => some (.tailPureList2 lc)
                else some (.tailPureList2 lc)
              else none
          | none => none
        else none

/-! ## Statement and list generators -/

mutual
def genStmtE (fuel : Nat) (st : DStatic) (A : DAssume) (noAlias : List String)
    (S : DScope) (cap : Nat) (sv : List String) (md : Mode) (ms : List MStmt) (s : CStmt) :
    Option StCA :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match ms, s with
      | [], .skip => some .skip
      | [], .varDecl _ _ none => some .declNone
      | _, .block cs =>
          match genListE f st A noAlias S cap sv md ms cs with
          | some lc => some (.block lc)
          | none => genTailStmt st A noAlias S sv md ms (.block cs)
      | _, .captureReturn ts inner =>
          let tryCheckInit : Option StCA :=
            match ts, inner, ms with
            | [], .internalCall [] fnCheck [],
              [.letVar sv1 (.literal K), .letVar rv1 (.localVar sv2),
               .letVar t1 (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rv2))) (.literal 255)))),
               .letVar t2 (.logicalNot (.localVar t1b)),
               .ite (.localVar t2b) [.requireError (.literal 0) errName []] []] =>
                if sv1 == sv2 && rv1 == rv2 && t1 == t1b && t2 == t2b then
                  match st.table.lookup? fnCheck with
                  | some Gchk =>
                      match extractCheckInitFn? Gchk with
                      | some (fnIsInit, err') =>
                          if err' == errName then
                            match st.table.lookup? fnIsInit with
                            | some Gis =>
                                match extractIsInitFn? Gis with
                                | some fnPtr =>
                                    match st.table.lookup? fnPtr with
                                    | some Gptr =>
                                        match extractSlotPtrHelperFn? Gptr with
                                        | some (fnSlot, lay) =>
                                            if lay == initStorageLayout then
                                              match st.table.lookup? fnSlot with
                                              | some Gsl =>
                                                  if isConstBytes32Fn K Gsl then
                                                    some (.checkInitializing arrName sv1 rv1 t1 t2 errName fnCheck fnIsInit fnPtr fnSlot K)
                                                  else none
                                              | none => none
                                            else none
                                        | none => none
                                    | none => none
                                | none => none
                            | none => none
                          else none
                      | none => none
                  | none => none
                else none
            | _, _, _ => none
          match tryCheckInit with
          | some r => some r
          | none =>
          let trySafeERC20 : Option StCA :=
            match ts, inner, matchSafeERC20MStmts? ms with
            | [], .internalCall [] fnPub (tC :: argCs), some (k, n, tM, argMs) =>
                match st.table.lookup? fnPub with
                | some fp =>
                    match extractSafeERC20Pub? fp.body with
                    | some (k', fnImpl, retVar, errName) =>
                        if k == k' && errName == n.errName && isSafeERC20Pair st.table k fnPub fnImpl retVar n.errName then
                          match genExpr 64 st A S [] tM tC with
                          | some tCert =>
                              match k, argMs, argCs with
                              | .transfer, [dM, vM], [dC, vC] =>
                                  match genExpr 64 st A S [] dM dC, genExpr 64 st A S [] vM vC with
                                  | some dCert, some vCert => some (.safeERC20 k n tCert [dCert, vCert] fnPub fnImpl retVar)
                                  | _, _ => none
                              | .transferFrom, [fM, dM, vM], [fC, dC, vC] =>
                                  match genExpr 64 st A S [] fM fC, genExpr 64 st A S [] dM dC, genExpr 64 st A S [] vM vC with
                                  | some fCert, some dCert, some vCert => some (.safeERC20 k n tCert [fCert, dCert, vCert] fnPub fnImpl retVar)
                                  | _, _, _ => none
                              | _, _, _ => none
                          | none => none
                        else none
                    | none => none
                | none => none
            | _, _, _ => none
          match trySafeERC20 with
          | some r => some r
          | none =>
          let tryCall : Option StCA :=
            if ts.isEmpty && sv.isEmpty then
              match CV.internalCall? inner with
              | some ([], g, args) =>
                  match argVars args, st.lk g with
                  | some as, some G =>
                      if G.returns.isEmpty then
                        match as.mapM (findArgSrcE S) with
                        | some srcs =>
                            let noAliasC := if noAlias.isEmpty then [] else
                              dedupStr (collectNoAliasStmt
                                (st.P.storageFields.map (·.name))
                                (st.P.immutableFields.map (·.name)) G.body)
                            (genStmtE f { st with checked := true } A noAliasC
                              (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap []
                              (.callee []) ms G.body).map (.callVoid srcs noAliasC)
                        | none => none
                      else none
                  | _, _ => none
              | _ => none
            else none
          match tryCall with
          | some r => some r
          | none =>
          let tryCallRet1 : Option StCA :=
            if sv.isEmpty then
              match ts, CV.internalCall? inner with
              | [t], some ([t'], g, args) =>
                  if t == t' && S.holdsWord t then
                    match argVars args, st.lk g with
                    | some as, some G =>
                        match G.returns, ms.getLast?.bind mstmtDefVar? with
                        | [b], some mret =>
                            if !b.isStorageRef && !S.mnames.contains mret then
                              match wordRetBits? b.ty, as.mapM (findArgSrcE S) with
                              | some retBits, some srcs =>
                                  let noAliasC := if noAlias.isEmpty then [] else
                                    dedupStr (collectNoAliasStmt
                                      (st.P.storageFields.map (·.name))
                                      (st.P.immutableFields.map (·.name)) G.body)
                                  (genStmtE f { st with checked := true } A noAliasC
                                    (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap []
                                    (.callee [(.localVar mret, retBits)]) ms G.body).map
                                    (.callRet1 mret retBits srcs noAliasC)
                              | _, _ => none
                            else none
                        | _, _ => none
                    | _, _ => none
                  else none
              | _, _ => none
            else none
          match tryCallRet1 with
          | some r => some r
          | none =>
              if (declsOf inner).isEmpty then
                match genStmtE f st A noAlias S cap sv (.callee []) ms inner with
                | some b => some (.captureVoid b)
                | none => genTailStmt st A noAlias S sv md ms (.captureReturn ts inner)
              else genTailStmt st A noAlias S sv md ms (.captureReturn ts inner)
      | [m], .ifElse cC tC eC =>
          match matchExtCodeM? [m] with
          | some _ => none
          | none =>
              match MSV.ite? m with
              | some (cM, tM, eM) =>
                  if (declsOf tC).isEmpty && (declsOf eC).isEmpty then
                    match genExpr 64 st A S [] cM cC,
                          genStmtE f st A noAlias S cap sv md tM tC,
                          genStmtE f st A noAlias S cap sv md eM eC with
                    | some ec, some th, some el => some (.ifElse ec th el)
                    | _, _, _ => genTailStmt st A noAlias S sv md [m] (.ifElse cC tC eC)
                  else genTailStmt st A noAlias S sv md [m] (.ifElse cC tC eC)
              | none => genTailStmt st A noAlias S sv md [m] (.ifElse cC tC eC)
      | _, _ =>
          match matchExtCodeM? ms with
          | some (r, t1, t2, t3, targetM, errName) =>
              some (.extCodeZeroRevert r t1 t2 t3 targetM errName)
          | none => genTailStmt st A noAlias S sv md ms s

private def genListE (fuel : Nat) (st : DStatic) (A : DAssume) (noAlias : List String)
    (S : DScope) (cap : Nat) (sv : List String) (md : Mode) (ms : List MStmt) (cs : List CStmt) :
    Option LCA :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match ms, cs with
      | [], [] => some .nil
      | _, .skip :: cs' =>
          (genListE f st A noAlias S cap sv md ms cs').map (.cons 0 .skip)
      | .letVar sv1 (.literal K) :: .letVar rv1 (.localVar sv2) :: ms',
        .storageAlias ret1 "__solidcore_uninitialized_storage_return" ::
          .captureReturn [ret2] (.internalCall [ret3] fnName []) ::
          .storageAliasFrom al1 ret4 :: cs' =>
          if sv1 == sv2 && ret1 == ret2 && ret2 == ret3 && ret3 == ret4 &&
              noAlias.isEmpty && decide (K < 2 ^ 256) &&
              !S.mnames.contains sv1 && !S.mnames.contains rv1 &&
              !sv.contains sv1 && !sv.contains rv1 &&
              !S.cnames.contains ret1 && !S.cnames.contains al1 && ret1 != al1 then
            match st.table.lookup? fnName with
            | some G =>
                match extractSlotPtrHelperFn? G with
                | some (slotFn, lay) =>
                    match st.table.lookup? slotFn with
                    | some Gslot =>
                        if isConstBytes32Fn K Gslot then
                          let S' : DScope := { S with
                            consts := (rv1, .lit K) :: (sv1, .lit K) :: S.consts
                            ptrs := ⟨al1, K, lay, none⟩ :: ⟨ret1, K, lay, none⟩ :: S.ptrs }
                          (genListE f st A noAlias S' cap sv md ms' cs').map
                            (.callSlotPtr sv1 rv1 ret1 al1 fnName slotFn K)
                        else none
                    | none => none
                | none => none
            | none => none
          else none
      | .letVar t1 c1M :: .letVar t2 (.localVar t1b) ::
        .ite (.localVar t1c) [.assignVar t2b c2M] [] ::
        .letVar t3 (.localVar t2c) :: .ite (.localVar t3b) tM eM :: ms',
        .ifElse (.binary .boolAnd c1C c2C) tC eC :: cs' =>
          if t1b == t1 && t1c == t1 && t2b == t2 && t2c == t2 && t3b == t3 && t1 != t2 &&
              S.mnames.all (fun n => n != t1 && n != t2 && n != t3) &&
              sv.all (fun n => n != t1 && n != t2 && n != t3) &&
              (declsOf tC).isEmpty && (declsOf eC).isEmpty then
            match genExpr 64 st A S [] c1M c1C, genExpr 64 st A S [] c2M c2C,
                  genStmtE f st A noAlias S cap sv md tM tC,
                  genStmtE f st A noAlias S cap sv md eM eC with
            | some ec1, some ec2, some th, some el =>
                match chkStmtE st A noAlias S cap sv md (.ifShortAnd t1 t2 t3 ec1 ec2 th el)
                    (ms.take 5) (.ifElse (.binary .boolAnd c1C c2C) tC eC) with
                | some o1 =>
                    if cs'.isEmpty && ms'.isEmpty then
                      some (.cons 5 (.ifShortAnd t1 t2 t3 ec1 ec2 th el) .nil)
                    else if o1.ft && !o1.rv && o1.keepE then
                      (genListE f st A noAlias o1.S o1.cap sv md ms' cs').map
                        (.cons 5 (.ifShortAnd t1 t2 t3 ec1 ec2 th el))
                    else none
                | none => none
            | _, _, _, _ => none
          else none
      | .letVar s1 (.literal _) :: .letVar _ (.localVar s2) :: _ :: _ ::
        .ite _ [.requireError (.literal 0) _ []] [] :: ms',
        .block [.captureReturn [] (.internalCall [] g [])] :: cs' =>
          if s1 == s2 && !cs'.isEmpty then
            match genStmtE f st A noAlias S cap sv md (ms.take 5)
                (.block [.captureReturn [] (.internalCall [] g [])]) with
            | some h =>
                match chkStmtE st A noAlias S cap sv md h (ms.take 5)
                    (.block [.captureReturn [] (.internalCall [] g [])]) with
                | some o1 =>
                    if o1.ft && !o1.rv && o1.keepE then
                      (genListE f st A noAlias o1.S o1.cap sv md ms' cs').map (.cons 5 h)
                    else none
                | none => none
            | none => none
          else none
      | _, [.block inner] =>
          (genListE f st A noAlias S cap sv md ms inner).map (fun lc => .cons ms.length (.block lc) .nil)
      | _, [.captureReturn ts inner] =>
          (genStmtE f st A noAlias S cap sv md ms (.captureReturn ts inner)).map
            (fun s => .cons ms.length s .nil)
      | (.ecm mod (tE :: aEs)) :: ms',
        (.varDecl .uint256 hv none) ::
          (.tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] _ argCs)
            (.word 0) none false false [⟨ev, .uint256, false⟩] [.uint 256]
            (.assign (.var hv') (.castOp .uintCleanup 256 (.var ev'))) []) :: cs' =>
          match mod.byteTransport with
          | some (.staticUint256 r _ _) =>
              if hv == hv' && ev == ev' then
                let cap' := cap + ((4 + aEs.length * 32 + 31) / 32) * 32
                match genStaticArgE st A S sv tE targetC, genStaticArgsE st A S sv aEs argCs with
                | some tArg, some args =>
                    (genListE f st A noAlias (S.addLocal ⟨r, hv, 256, false⟩) cap' sv md ms' cs').map
                      (.staticUint256 r hv ev sel tArg args)
                | _, _ => none
              else none
          | _ => none
      | (.ecm mod (tE :: aEs)) :: mg :: ms',
        (.varDecl tyH hv none) ::
          (.tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] _ argCs)
            (.word 0) none false false [⟨ev, tyR, false⟩] [cl] bodyH []) :: cs' =>
          match mod.byteTransport, matchStaticWordKind? tyH cl, matchStaticWordKind? tyR cl with
          | some (.staticUint256 r _ _), some k, some k' =>
              if k == k' && isStaticWordHoistBody k hv ev bodyH && isStaticWordMGuard k r mg then
                let cap' := cap + ((4 + aEs.length * 32 + 31) / 32) * 32
                match genStaticArgE st A S sv tE targetC, genStaticArgsE st A S sv aEs argCs with
                | some tArg, some args =>
                    (genListE f st A noAlias (S.addLocal ⟨r, hv, k.bits, false⟩) cap' sv md ms' cs').map
                      (.staticWord k r hv ev sel tArg args)
                | _, _ => none
              else none
          | _, _, _ => none
      | ms0 :: ms', _ =>
          -- Try peeling model-only `letVar`s leading into a `staticUint256` call
          let tryPeel : Option LCA :=
            if startsWithLetsToStaticEcm (ms0 :: ms') && (isStaticCallPair cs || isEmptyValueCallTriple cs) then
              match MSV.letVar? ms0 with
              | some (r, e) =>
                  if isSelfMask160 e && !S.mnames.contains r && !sv.contains r then
                    (genListE f st A noAlias S cap (r :: sv) md ms' cs).map (.mLetSelf r)
                  else match unwrapBitAndMask160? e with
                  | some m =>
                      match findLocalM S m with
                      | some l =>
                          if !l.fb32 && decide (l.bits ≤ 160) &&
                              !S.mnames.contains r && !sv.contains r then
                            (genListE f st A noAlias (S.addLocal ⟨r, l.c, 160, false⟩) cap sv md ms' cs).map (.mLetAddr r m)
                          else none
                      | none => none
                  | none =>
                      match MV.read? e with
                      | some m =>
                          match findLocalM S m with
                          | some l =>
                              if !l.fb32 && !S.mnames.contains r && !sv.contains r then
                                (genListE f st A noAlias (S.addLocal ⟨r, l.c, l.bits, false⟩) cap sv md ms' cs).map (.mLetWord r m)
                              else none
                          | none => none
                      | none => none
              | none => none
            else none
          match tryPeel with
          | some res => some res
          | none =>
              -- Check for `emptyValueCall` (`zeroAllocMStmts` + `yulMemoryValueCall` + `letVar success`)
              let tryValueCall : Option LCA :=
                match matchZeroAllocMStmts? (ms0 :: ms'), cs with
                | some (p, p', ptr,
                    (.ecm mod [tE, vE, .localVar ptr', .literal 0, .literal 0, .literal 0]) ::
                    (.letVar sv (.localVar r')) :: msTail),
                  (.varDecl .bool svC none) ::
                    (.varDecl (.tuple [.bool, .bytesCalldata]) tmpC
                      (some (.lowLevelCall .call (.var _) (.newBytes (.word 0)) (.var _) none false))) ::
                    (.assignTuple [some (.var svC'), none] (.var tmpC')) :: csTail =>
                    match mod.byteTransport, MV.read? tE, MV.read? vE with
                    | some (.yulMemoryValueCall r), some tM, some vM =>
                        if ptr' == ptr && r' == r && svC == sv && svC' == sv && tmpC' == tmpC then
                          match genList 12 st A (S.addLocal ⟨sv, sv, 1, false⟩) (modeToGMode md) msTail csTail with
                          | some (lcTail, nUsed, _) =>
                              if nUsed == msTail.length then
                                some (.emptyValueCall p p' ptr r sv tmpC tM vM lcTail)
                              else none
                          | none => none
                        else none
                    | _, _, _ => none
                | _, _ => none
              match tryValueCall with
              | some res => some res
              | none =>
              -- Check for `extCodeZeroRevert` at head of `cs`
              match cs with
              | c0 :: cs' =>
                  match matchSelfCodeZeroAndMSlice? ms, matchSelfCodeZeroAndCSlice? c0 with
                  | some (r, t1, t2, vM, cM), some (vC, cC) =>
                      match genExpr 64 st A S [] cM cC with
                      | some ec =>
                          (genListE f st A noAlias (S.addLocal ⟨vM, vC, 1, false⟩) cap sv md (ms.drop 4) cs').map
                            (.cons 4 (.selfCodeZeroAnd r t1 t2 vM vC ec))
                      | none => none
                  | _, _ =>
                  match matchExtCodeM? (ms.take 4) with
                  | some (r, t1, t2, t3, targetM, errName) =>
                      if isExtCodeCoreStmt c0 then
                        (genListE f st A noAlias S cap sv md (ms.drop 4) cs').map
                          (.cons 4 (.extCodeZeroRevert r t1 t2 t3 targetM errName))
                      else none
                  | none =>
                      let trySafeERC20Head : Option LCA :=
                        match c0 with
                        | .captureReturn [] (.internalCall [] _ (_ :: _)) | .block _ =>
                            let tryLen (nLen : Nat) : Option LCA :=
                              if nLen ≤ ms.length && (matchSafeERC20MStmts? (ms.take nLen)).isSome then
                                match genStmtE f st A noAlias S cap sv md (ms.take nLen) c0 with
                                | some stc =>
                                    (genListE f st A noAlias S cap sv md (ms.drop nLen) cs').map (.cons nLen stc)
                                | none => none
                              else none
                            (tryLen 13).orElse (fun _ => tryLen 15)
                        | _ => none
                      match trySafeERC20Head with
                      | some res => some res
                      | none =>
                      let tryCallRet1Head : Option LCA :=
                        if sv.isEmpty && (isCallRet1StmtC st.table c0 || isCallRet1BlockC st.table c0) then
                          if cs'.isEmpty then
                            (genStmtE f st A noAlias S cap sv md ms c0).map (fun h => .cons ms.length h .nil)
                          else if isCallRet1StmtC st.table c0 && cs'.length == 1 then
                            match genStmtE f st A noAlias S cap sv md ms c0 with
                            | some h =>
                                match chkStmtE st A noAlias S cap sv md h ms c0 with
                                | some o1 =>
                                    if o1.ft && !o1.rv && o1.keepE then
                                      (genListE f st A noAlias o1.S o1.cap sv md [] cs').map (.cons ms.length h)
                                    else none
                                | none => none
                            | none => none
                          else if isCallRet1BlockC st.table c0 then
                            let maxN := min ms.length 20
                            (List.range maxN).findSome? fun idx =>
                              let n := idx + 1
                              let msH := ms.take n
                              if msH.any hasAnyEcm && (msH.getLast?.bind mstmtDefVar?).isSome then
                                match genStmtE f st A noAlias S cap sv md msH c0 with
                                | some h =>
                                    match chkStmtE st A noAlias S cap sv md h msH c0 with
                                    | some o1 =>
                                        if o1.ft && !o1.rv && o1.keepE then
                                          (genListE f st A noAlias o1.S o1.cap sv md (ms.drop n) cs').map (.cons n h)
                                        else none
                                    | none => none
                                | none => none
                              else none
                          else none
                        else none
                      match tryCallRet1Head with
                      | some res => some res
                      | none =>
                      let tryExtIfElseHead : Option LCA :=
                        if isExtIfElseC st.table c0 then
                          match ms0 with
                          | .ite _ _ _ =>
                              match genStmtE f st A noAlias S cap sv md [ms0] c0 with
                              | some h =>
                                  if cs'.isEmpty && ms'.isEmpty then some (.cons 1 h .nil)
                                  else
                                    match chkStmtE st A noAlias S cap sv md h [ms0] c0 with
                                    | some o1 =>
                                        if o1.ft && !o1.rv && o1.keepE then
                                          (genListE f st A noAlias o1.S o1.cap sv md ms' cs').map (.cons 1 h)
                                        else none
                                    | none => none
                              | none => none
                          | _ => none
                        else none
                      match tryExtIfElseHead with
                      | some res => some res
                      | none =>
                      -- Check if a special statement appears later in `cs` (e.g. `readPureList` / `mutPureList` prefix)
                      let tryNextSpecial : Option LCA :=
                        match findNextSpecialC st.table noAlias S.cnames 0 cs with
                        | some k =>
                            let nM := (findNextSpecialM 0 ms).getD ms.length
                            if 0 < k && nM ≤ 60 then
                              let ms1 := ms.take nM
                              let cs1 := cs.take k
                              let fuel := if k ≤ 10 && nM ≤ 16 then 64 else 16
                              match genList fuel st A S (modeToGMode md) ms1 cs1 with
                              | some (lc1, nUsed, _) =>
                                  let ms1' := ms.take nUsed
                                  match chkList st A S md lc1 ms1' cs1 with
                                  | some o1 =>
                                      if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                        match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) (cs.drop k) with
                                        | some tl => wrapPurePrefix st noAlias nUsed k ms1' cs1 lc1 tl
                                        | none => none
                                      else none
                                  | none => none
                              | none =>
                                  let fuel2 := if ms1.length ≤ 20 then 16 else 8
                                  match genList2 fuel2 st A S md ms1 cs1 with
                                  | some (lc1, nUsed, _) =>
                                      let ms1' := ms.take nUsed
                                      match chkList2 st A S md lc1 ms1' cs1 with
                                      | some o1 =>
                                          if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                            match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) (cs.drop k) with
                                            | some tl => wrapPurePrefix2 st noAlias nUsed k ms1' cs1 lc1 tl
                                            | none => none
                                          else none
                                      | none => none
                                  | none => none
                            else none
                        | none => none
                      match tryNextSpecial with
                      | some res => some res
                      | none =>
                          -- Peel pure prefix before a trailing `block` / `captureReturn`
                          let tryDropLast : Option LCA :=
                            if cs.length ≥ 2 && cs.length ≤ 8 && ms.length ≤ 80 &&
                                (ms.any hasAnyEcm || (cs.length ≤ 4 && ms.length ≤ 40)) && sv.isEmpty then
                              match cs.getLast? with
                              | some (.block _) | some (.captureReturn _ _) =>
                                  let cs1 := cs.dropLast
                                  match genList 64 st A S (modeToGMode md) ms cs1 with
                                  | some (lc1, nUsed, _) =>
                                      let ms1 := ms.take nUsed
                                      match chkList st A S md lc1 ms1 cs1 with
                                      | some o1 =>
                                          if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                            match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) (cs.drop cs1.length) with
                                            | some tl => wrapPurePrefix st noAlias nUsed cs1.length ms1 cs1 lc1 tl
                                            | none => none
                                          else none
                                      | none => none
                                  | none =>
                                      let fuel2 := if ms.length ≤ 20 then 16 else 8
                                      match genList2 fuel2 st A S md ms cs1 with
                                      | some (lc1, nUsed, _) =>
                                          let ms1 := ms.take nUsed
                                          match chkList2 st A S md lc1 ms1 cs1 with
                                          | some o1 =>
                                              if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                                match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) (cs.drop cs1.length) with
                                                | some tl => wrapPurePrefix2 st noAlias nUsed cs1.length ms1 cs1 lc1 tl
                                                | none => none
                                              else none
                                          | none => none
                                      | none => none
                              | _ => none
                            else none
                          match tryDropLast with
                          | some res => some res
                          | none =>
                              -- Pure tail (with fallbacks: dropC for shadowed decl, mid-list voidCall, trailing mLetWord)
                              match genTailList st A noAlias S sv md ms cs with
                              | some res => some res
                              | none =>
                                  let tryShadowDecl : Option LCA :=
                                    match c0 with
                                    | .varDecl _ x none =>
                                        if isShadowDeclC S.cnames cs then
                                          (genListE f st A noAlias (S.filterC [x]) cap sv md ms cs).map (.dropC x)
                                        else if !isStaticCallPair cs && !isEmptyValueCallTriple cs then
                                          (genListE f st A noAlias (S.filterC [x]) cap sv md ms cs').map (.cons 0 .declNone)
                                        else none
                                    | _ => none
                                  match tryShadowDecl with
                                  | some res => some res
                                  | none =>
                                  let tryMidVoidCall : Option LCA :=
                                    if sv.isEmpty && noAlias.isEmpty && cs.length ≥ 2 && ms.length ≤ 120 then
                                      match cs.findIdx? isVoidCallStmt with
                                      | some idx =>
                                          if idx == 0 then
                                            -- Peel trailing 1-stmt tail after a void internalCall (e.g. Initializable epilogue)
                                            match cs' with
                                            | [cTail] =>
                                                if ms.length ≥ 2 then
                                                  let n := ms.length - 1
                                                  match genList 12 st A S (modeToGMode md) (ms.drop n) [cTail] with
                                                  | some (lcTail, nT, _) =>
                                                      if nT == 1 then
                                                        match genStmtE f st A noAlias S cap sv md (ms.take n) c0 with
                                                        | some h => some (.cons n h (.tailPureList lcTail))
                                                        | none => none
                                                      else none
                                                  | none => none
                                                else none
                                            | _ => none
                                          else if idx < cs.length then
                                            let cs1 := cs.take idx
                                            match genList 24 st A S (modeToGMode md) ms cs1 with
                                            | some (lc1, nUsed, _) =>
                                                let ms1 := ms.take nUsed
                                                match chkList st A S md lc1 ms1 cs1 with
                                                | some o1 =>
                                                    if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                                      match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) (cs.drop idx) with
                                                      | some tl => wrapPurePrefix st noAlias nUsed idx ms1 cs1 lc1 tl
                                                      | none => none
                                                    else none
                                                | none => none
                                            | none => none
                                          else none
                                      | none => none
                                    else none
                                  match tryMidVoidCall with
                                  | some res => some res
                                  | none =>
                                  let tryPeelHeadBlock : Option LCA :=
                                    match c0 with
                                    | .block _ =>
                                        if !cs'.isEmpty && sv.isEmpty && ms.length ≤ 30 then
                                          match genList 12 st A S (modeToGMode md) ms [c0] with
                                          | some (lc1, nUsed, _) =>
                                              let ms1 := ms.take nUsed
                                              match chkList st A S md lc1 ms1 [c0] with
                                              | some o1 =>
                                                  if o1.ft && !o1.rv && o1.S.fmp.isNone && o1.S.smallArr.isEmpty then
                                                    match genListE f st A noAlias o1.S cap sv md (ms.drop nUsed) cs' with
                                                    | some tl => wrapPurePrefix st noAlias nUsed 1 ms1 [c0] lc1 tl
                                                    | none => none
                                                  else none
                                              | none => none
                                          | none => none
                                        else none
                                    | _ => none
                                  match tryPeelHeadBlock with
                                  | some res => some res
                                  | none =>
                                  match MSV.letVar? ms0 with
                                  | some (r, e) =>
                                      match unwrapBitAndMask160? e with
                                      | some m =>
                                          match findLocalM S m with
                                          | some l =>
                                              if !l.fb32 && decide (l.bits ≤ 160) &&
                                                  !S.mnames.contains r && !sv.contains r then
                                                (genListE f st A noAlias (S.addLocal ⟨r, l.c, 160, false⟩) cap sv md ms' cs).map (.mLetAddr r m)
                                              else none
                                          | none => none
                                      | none =>
                                      match MV.read? e with
                                      | some m =>
                                          match findLocalM S m with
                                          | some l =>
                                              if !l.fb32 && !S.mnames.contains r && !sv.contains r then
                                                (genListE f st A noAlias (S.addLocal ⟨r, l.c, l.bits, false⟩) cap sv md ms' cs).map (.mLetWord r m)
                                              else none
                                          | none => none
                                      | none => none
                                  | none => none
              | [] => none
      | [], _ =>
          match genTailList st A noAlias S sv md [] cs with
          | some res => some res
          | none =>
              match genList 12 st A S (modeToGMode md) [] cs with
              | some (lc, 0, _) => some (.tailPureList lc)
              | _ => none
end

/-! ## Top-level function generator -/

/-- Untrusted generator for `DFnCertE`. Validates its output with `chkFnE`. -/
def genFnE (st : DStatic) (A : DAssume) (body : List MStmt) (cfn : FunctionDef) : Option DFnCertE := do
  -- Only attempt `genFnE` when the model body actually contains an `.ecm` (extcodesize / staticcall).
  if !body.any hasAnyEcm || body.any hasForEachM || body.length > 200 then none
  let (some gs, true) := readPrologue body | none
  let rest ← chkPrologue (some gs) true body
  let void := cfn.returns.isEmpty
  let ms := if void then rest.dropLast else rest
  let rets ← cfn.returns.mapM (fun b => retSolTyE? b.ty)
  let params := genParamsE gs cfn
  let extraErrs := A.errors.filterMap fun (n, bs) =>
    if isErrorDeclAddr1 st.P n && bs != [160] then some (n, [160]) else none
  let deep := deepStmts 1000 ms
  let arrK := usesArrayKeccak deep
  let saSlots := if arrK then collectSmallArraySlots deep else []
  let A' : DAssume :=
    { A with errors := A.errors ++ extraErrs, cleanBoolSlots := false,
             arrayKeccak := A.arrayKeccak || arrK, smallArraySlots := saSlots }
  let tryWith (na : List String) : Option DFnCertE := do
    let bodyCert ← genStmtE 64 { st with checked := true } A' na
      { locals := params, smallArr := saSlots } 128 []
      (.entry (rets.map retSpec)) ms cfn.body
    let cert : DFnCertE :=
      { guards := some gs, fmp := true, void := void, params := params, rets := rets,
        assume := A', noAlias := na, body := bodyCert }
    if chkFnE st cert body cfn then some cert else none
  let noAlias := dedupStr (collectNoAliasStmt (st.P.storageFields.map (·.name))
    (st.P.immutableFields.map (·.name)) cfn.body)
  match tryWith noAlias with
  | some cert => some cert
  | none => if noAlias.isEmpty then none else tryWith []

end VeritySolidCore.Direct.Bytes
