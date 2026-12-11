-- Generic library content. See README.md, section "v8 layer".
import VscExt.SignedDowncast
import VscExt.SignedExtCall
import VscExt.CertM

/-!
# The v8 checker layer (`VscExt.CertN`)

Strictly additive over v7 (`StM` / `LCM`, `VscExt.CertM`), `StN` / `LCN` unify:
* **v1–v7 embedding (`m0`, `m`, `w0`, `w`)**: embed every v1–v7 certificate unchanged, framing across
  live memory structs `M` and signed locals `I` via `frameS` + L4;
* **R2 (`callRet2`, `callRet1N`, `callVoidN`)**: 2-word, 1-word, and void scalar internal calls with
  `.loc`/`.env`/`.ptr` args, named-return fallthrough and/or explicit `returnValues`, framed across `(M, I)`;
* **Memory-struct calls with v8 bodies (`memCallCons`, `memCallProd`)**: consumer and producer calls
  whose bodies use `StN` / `LCN` (including R2 and R3 inside memory-struct helpers);
* **R3 (`intDeclEmpty`, `intDeclAlias`, `intAssignAlias`, `signedToInt`, `signedDelta`,
  `extCallVoidInt2`, `callVoidInt2`)**: signed `SafeCast.toIntN`, checked signed delta arithmetic,
  and void 2-`intN` external calls;
* **S7 (`block`, `captureVoid`, `LCN`)**: wrapped inner body framing and list combinators.

`chkStN_sound` / `chkListN_sound` give `StmtOKN` / `StmtListOKN`, and `chkStN_sound_AE` recovers
`StmtOKAE` when `M = []`, `I = []`, and `declsOfM cs = declsOf cs`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-- Output of the v8 statement/list checker. -/
structure OutN where
  S : DScope
  M : List MemLinkSpec
  I : List IntLink
  cap : Nat
  keepE : Bool
  ft : Bool
  rv : Bool
  deriving Repr

mutual
/-- v8 statement certificate (strictly additive over v7 `StM`). -/
inductive StN where
  | m0 (c : StM)
  | m (sp : List String) (fuel : Nat) (c : StM)
  | w0 (c : StW)
  | w (sp : List String) (fuel : Nat) (c : StW)
  | memCallCons (srcs : List MemArgSrc) (noAliasC : List String) (fuel : Nat) (body : StN)
  | memCallProd (srcs : List MemArgSrc) (noAliasC : List String) (fuel : Nat)
      (nPre : Nat) (pre : LCN) (rest : LCN)
  | callRet2 (m0 : String) (k0 : Nat) (m1 : String) (k1 : Nat)
      (srcs : List ArgSrc) (noAliasC : List String) (fuel : Nat) (body : StN)
  | callRet1N (m0 : String) (k0 : Nat)
      (srcs : List ArgSrc) (noAliasC : List String) (fuel : Nat) (body : StN)
  | callVoidN (srcs : List ArgSrc) (noAliasC : List String) (fuel : Nat) (body : StN)
  | intDeclEmpty
  | intDeclAlias
  | intAssignAlias
  | signedToInt (N : Nat) (errName : String)
  | signedDelta (U N : Nat) (errName : String)
  | extCallVoidInt2 (N sel : Nat)
  | callVoidInt2 (N sel : Nat)
  | block (b : LCN)
  | captureVoid (body : StN)
  deriving Repr

/-- v8 list certificate. -/
inductive LCN where
  | nil
  | item (n : Nat) (y : StN) (t : LCN)
  | last (y : StN)
  deriving Repr
end

mutual
def StN.usesValueCall : StN → Bool
  | .m0 c | .m _ _ c => c.usesValueCall
  | .w0 c | .w _ _ c => c.usesValueCall
  | .memCallCons _ _ _ body | .callRet2 _ _ _ _ _ _ _ body | .callRet1N _ _ _ _ _ body
  | .callVoidN _ _ _ body | .captureVoid body => body.usesValueCall
  | .memCallProd _ _ _ _ pre rest => pre.usesValueCall || rest.usesValueCall
  | .block b => b.usesValueCall
  | _ => false

def LCN.usesValueCall : LCN → Bool
  | .nil => false
  | .item _ y t => y.usesValueCall || t.usesValueCall
  | .last y => y.usesValueCall
end

mutual
def StN.usesSafeERC20 : StN → Bool
  | .m0 c | .m _ _ c => c.usesSafeERC20
  | .w0 c | .w _ _ c => c.usesSafeERC20
  | .memCallCons _ _ _ body | .callRet2 _ _ _ _ _ _ _ body | .callRet1N _ _ _ _ _ body
  | .callVoidN _ _ _ body | .captureVoid body => body.usesSafeERC20
  | .memCallProd _ _ _ _ pre rest => pre.usesSafeERC20 || rest.usesSafeERC20
  | .block b => b.usesSafeERC20
  | _ => false

def LCN.usesSafeERC20 : LCN → Bool
  | .nil => false
  | .item _ y t => y.usesSafeERC20 || t.usesSafeERC20
  | .last y => y.usesSafeERC20
end

mutual
/-- All signed custom error names referenced by `signedToInt` / `signedDelta` in a `StN`. -/
def StN.signedErrors : StN → List String
  | .signedToInt _ e | .signedDelta _ _ e => [e]
  | .memCallCons _ _ _ body | .callRet2 _ _ _ _ _ _ _ body | .callRet1N _ _ _ _ _ body
  | .callVoidN _ _ _ body | .captureVoid body => body.signedErrors
  | .memCallProd _ _ _ _ pre rest => pre.signedErrors ++ rest.signedErrors
  | .block b => b.signedErrors
  | _ => []

def LCN.signedErrors : LCN → List String
  | .nil => []
  | .item _ y t => y.signedErrors ++ t.signedErrors
  | .last y => y.signedErrors
end

/-! ## Helper matchers & decidable checks -/

/-- Match `captureReturn [t0, t1] (internalCall [t0, t1] g args)` or bare `internalCall [t0, t1] g args`. -/
def matchCallRet2? : CStmt → Option (Bool × String × String × String × List CExpr)
  | .captureReturn [t0, t1] (.internalCall [t0', t1'] g args) =>
      if t0 == t0' && t1 == t1' then some (true, t0, t1, g, args) else none
  | .internalCall [t0, t1] g args => some (false, t0, t1, g, args)
  | _ => none

/-- Match `captureReturn [t] (internalCall [t] g args)` or bare `internalCall [t] g args`. -/
def matchCallRet1? : CStmt → Option (Bool × String × String × List CExpr)
  | .captureReturn [t] (.internalCall [t'] g args) =>
      if t == t' then some (true, t, g, args) else none
  | .internalCall [t] g args => some (false, t, g, args)
  | _ => none

/-- Match `.var y` or `.castOp .intCleanup b (.var y)`. -/
def matchIntOptClean? : CExpr → Option (String × Option Nat)
  | .var y => some (y, none)
  | .castOp .intCleanup b (.var y) => some (y, some b)
  | _ => none

/-- Check that optional `intCleanup` width matches `bits` or `256`. -/
def intCleanOK (bits : Nat) : Option Nat → Bool
  | none => true
  | some b => b == bits || b == 256

/-- Check that signed downcast error `errName` is declared with `[uint8, int256]` (model) and
    `[uint256, int256]` (SolidCore). -/
def signedErrDeclOK (st : DStatic) (errName : String) : Bool :=
  match st.errs.filter (·.name == errName), ABI.Contract.findErrorDecl? st.P errName with
  | [⟨_, [.uintN 8, .int256]⟩], some d =>
      match d.fields with
      | [.uint256, .int256] => true
      | _ => false
  | _, _ => false

/-- Check framing of caller's signed locals `I` across `(ms, cs)`. -/
def liftIOK (st : DStatic) (S : DScope) (I : List IntLink) (sp : List String) (fuel : Nat)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Bool :=
  I.isEmpty ||
    (sp.all (fun y => (S.ptrs.map (·.c)).contains y) &&
     frameS st.table (intCnames I ++ sp) sp fuel cs &&
     (intMnames I).all (fun nm => !(asgL ms).contains nm))

/-- Check that `wr` is disjoint from `S.mnames`, `memMnames M`, `I` (excluding `skipC`), and `sv`. -/
def wrFreshB (S : DScope) (M : List MemLinkSpec) (I : List IntLink) (sv : List String)
    (skipC : Option String) (wr : List String) : Bool :=
  S.mnames.all (fun n => !wr.contains n) &&
  (memMnames M).all (fun n => !wr.contains n) &&
  I.all (fun l => (skipC == some l.c) || match l.m with | none => true | some nm => !wr.contains nm) &&
  sv.all (fun u => !wr.contains u)

/-- Look up a word-carrying local link `l ∈ S.locals` by SolidCore name `c`. -/
def localFind? (S : DScope) (c : String) : Option LocalLink :=
  S.locals.find? (·.c == c)

/-! ## The v8 checker (`chkStN` / `chkListN`) -/

mutual
/-- **The v8 statement checker.** -/
def chkStN (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope)
    (M : List MemLinkSpec) (I : List IntLink) (cap : Nat) (sv : List String) (md : Mode) :
    StN → List VeritySolidCore.Direct.MStmt → CStmt → Option OutN
  | .m0 c, ms, cs =>
      if I.isEmpty then
        (chkStM st A noAlias S M cap sv md c ms cs).map fun o =>
          ⟨o.S, o.M, [], o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .m sp fuel c, ms, cs =>
      if liftIOK st S I sp fuel ms cs then
        (chkStM st A noAlias S M cap sv md c ms cs).map fun o =>
          ⟨o.S, o.M, I, o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .w0 c, ms, cs =>
      if M.isEmpty && I.isEmpty && (declsOfM cs == declsOf cs) then
        (chkStW st A noAlias S cap sv md c ms cs).map fun o =>
          ⟨o.S, [], [], o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .w sp fuel c, ms, cs =>
      let spOK := sp.all (fun y => (S.ptrs.map (·.c)).contains y)
      let mOK := (M.isEmpty && (declsOfM cs == declsOf cs)) ||
        (frameS st.table (memCnames M ++ sp) sp fuel cs && (memMnames M).all (fun m => !(asgL ms).contains m))
      if spOK && mOK && liftIOK st S I sp fuel ms cs then
        (chkStW st A noAlias S cap sv md c ms cs).map fun o =>
          ⟨o.S, M, I, o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .memCallCons srcs noAliasC fuel body, ms, cs =>
      match matchConsCall? cs with
      | some (_, g, args) =>
          match argVars args, st.lk g with
          | some as, some G =>
              if sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
                  mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs &&
                  memParamsOK G && frameS st.table [] [] fuel G.body &&
                  S.mnames.all (fun n => !(asgL ms).contains n) &&
                  (memMnames M).all (fun n => !(asgL ms).contains n) &&
                  liftIOK st S I [] fuel ms cs then
                match chkStN { st with checked := true } A noAliasC
                    (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
                    (calleeMemLinks M G.params srcs) [] cap [] (.callee []) body ms G.body with
                | some o =>
                    if !o.rv then
                      some ⟨{ S with fmp := o.S.fmp, smallArr := o.S.smallArr }, M, I, o.cap, o.keepE, o.ft, false⟩
                    else none
                | none => none
              else none
          | _, _ => none
      | none => none
  | .memCallProd srcs noAliasC fuel nPre preCert restCert, ms, cs =>
      match matchProdCall? cs with
      | some (_, h, g, args) =>
          match argVars args, st.lk g, memFind? M h with
          | some as, some G, some _ =>
              match G.returns, G.body with
              | [b], .block ss =>
                  match splitLocalize? b.name ss with
                  | some (pre, _, rest) =>
                      if sv.isEmpty && !S.cnames.contains h && producerOK st.table fuel G &&
                          decide ((G.params.map (·.name)).Nodup) &&
                          mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs &&
                          decide (nPre ≤ ms.length) && !(declsOfListM (prodRestBody b.name rest)).contains b.name &&
                          S.mnames.all (fun n => !(asgL ms).contains n) &&
                          M.all (fun l => l.c == h || l.mnames.all (fun n => !(asgL ms).contains n)) &&
                          liftIOK st S I [] fuel ms cs then
                        match chkListN { st with checked := true } A noAliasC
                            (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
                            (calleeMemLinks M G.params srcs) [] cap [] (.callee [])
                            preCert (ms.take nPre) pre with
                        | some o1 =>
                            if o1.ft && !o1.rv && o1.keepE && o1.I.isEmpty &&
                                !o1.S.cnames.contains b.name && !(memCnames o1.M).contains b.name then
                              let initL : MemLinkSpec := ⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩
                              match chkListN { st with checked := true } A noAliasC
                                  o1.S (initL :: o1.M) [] o1.cap [] (.callee [])
                                  restCert (ms.drop nPre) (prodRestBody b.name rest) with
                              | some o2 =>
                                  match memFind? o2.M b.name with
                                  | some lb =>
                                      if !o2.rv then
                                        some ⟨{ S with fmp := o2.S.fmp, smallArr := o2.S.smallArr },
                                          memReplace M h { lb with c := h, frozen := false },
                                          I, o2.cap, o2.keepE, o2.ft, false⟩
                                      else none
                                  | none => none
                              | none => none
                            else none
                        | none => none
                      else none
                  | none => none
              | _, _ => none
          | _, _, _ => none
      | none => none
  | .callRet2 m0 k0 m1 k1 srcs noAliasC fuel body, ms, cs =>
      match matchCallRet2? cs with
      | some (_, t0, t1, g, args) =>
          match argVars args, st.lk g with
          | some as, some G =>
              match G.returns with
              | [b0, b1] =>
                  let pP := ptrParamNames G.params srcs
                  let mOK := M.isEmpty || (frameS st.table pP pP fuel G.body && (memMnames M).all (fun n => !(asgL ms).contains n))
                  if sv.isEmpty && decide ((G.params.map (·.name)).Nodup) && b0.name != b1.name &&
                      !(G.params.map (·.name)).contains b0.name && !(G.params.map (·.name)).contains b1.name &&
                      !b0.isStorageRef && !b1.isStorageRef && isWordRetTyB b0.ty k0 && isWordRetTyB b1.ty k1 &&
                      paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
                      t0 != t1 && S.holdsWord t0 && S.holdsWord t1 &&
                      !(memCnames M).contains t0 && !(memCnames M).contains t1 &&
                      S.mnames.all (fun n => !(asgL ms).contains n) && mOK && liftIOK st S I [] fuel ms cs then
                    match chkStN { st with checked := true } A noAliasC (callScopeN G srcs S) [] [] cap []
                        (.callee [(.localVar m0, k0), (.localVar m1, k1)]) body ms G.body with
                    | some o =>
                        if !o.ft || (namedLinkB o.S b0.name m0 k0 && namedLinkB o.S b1.name m1 k1) then
                          some ⟨{ (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with
                            fmp := none, smallArr := o.S.smallArr }, M, I, o.cap, o.keepE, true, false⟩
                        else none
                    | none => none
                  else none
              | _ => none
          | _, _ => none
      | none => none
  | .callRet1N m0 k0 srcs noAliasC fuel body, ms, cs =>
      match matchCallRet1? cs with
      | some (_, t0, g, args) =>
          match argVars args, st.lk g with
          | some as, some G =>
              match G.returns with
              | [b0] =>
                  let pP := ptrParamNames G.params srcs
                  let mOK := M.isEmpty || (frameS st.table pP pP fuel G.body && (memMnames M).all (fun n => !(asgL ms).contains n))
                  if sv.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
                      !(G.params.map (·.name)).contains b0.name && !b0.isStorageRef && isWordRetTyB b0.ty k0 &&
                      paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
                      S.holdsWord t0 && !(memCnames M).contains t0 &&
                      S.mnames.all (fun n => !(asgL ms).contains n) && mOK && liftIOK st S I [] fuel ms cs then
                    match chkStN { st with checked := true } A noAliasC (callScopeN G srcs S) [] [] cap []
                        (.callee [(.localVar m0, k0)]) body ms G.body with
                    | some o =>
                        if !o.ft || namedLinkB o.S b0.name m0 k0 then
                          some ⟨{ (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := o.S.smallArr },
                            M, I, o.cap, o.keepE, true, false⟩
                        else none
                    | none => none
                  else none
              | _ => none
          | _, _ => none
      | none => none
  | .callVoidN srcs noAliasC fuel body, ms, cs =>
      match matchConsCall? cs with
      | some (_, g, args) =>
          match argVars args, st.lk g with
          | some as, some G =>
              let pP := ptrParamNames G.params srcs
              let mOK := M.isEmpty || (frameS st.table pP pP fuel G.body && (memMnames M).all (fun n => !(asgL ms).contains n))
              if sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
                  paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
                  S.mnames.all (fun n => !(asgL ms).contains n) && mOK && liftIOK st S I [] fuel ms cs then
                match chkStN { st with checked := true } A noAliasC (callScopeN G srcs S) [] [] cap []
                    (.callee []) body ms G.body with
                | some o =>
                    if !o.rv then
                      some ⟨{ S with fmp := none, smallArr := o.S.smallArr }, M, I, o.cap, o.keepE, o.ft, false⟩
                    else none
                | none => none
              else none
          | _, _ => none
      | none => none
  | .intDeclEmpty, [], .varDecl .int256 x none =>
      if !S.cnames.contains x && !(memCnames M).contains x && !(intCnames I).contains x then
        some ⟨S, M, ⟨none, x, 256⟩ :: I, cap, true, true, false⟩
      else none
  | .intDeclEmpty, _, _ => none
  | .intDeclAlias, [], .varDecl .int256 x (some e) =>
      match matchIntOptClean? e with
      | some (y, cleanB) =>
          match intFind? I y with
          | some ly =>
              if intCleanOK ly.bits cleanB && !S.cnames.contains x && !(memCnames M).contains x && !(intCnames I).contains x then
                some ⟨S, M, { ly with c := x } :: I, cap, true, true, false⟩
              else none
          | none => none
      | none => none
  | .intDeclAlias, _, _ => none
  | .intAssignAlias, [], .assign (.var z) e =>
      match matchIntOptClean? e with
      | some (y, cleanB) =>
          match intFind? I z, intFind? I y with
          | some _, some ly =>
              if intCleanOK ly.bits cleanB && !S.cnames.contains z && !(memCnames M).contains z then
                some ⟨S, M, intReplace I z { ly with c := z }, cap, true, true, false⟩
              else none
          | _, _ => none
      | none => none
  | .intAssignAlias, _, _ => none
  | .signedToInt N errName, ms, cs =>
      match matchCallRet1? cs with
      | some (_, t, g, [.var v]) =>
          match st.lk g, matchSignedToIntM? N errName ms, intFind? I v, intFind? I t with
          | some G, some s, some lv, some _ =>
              if isSignedToIntFn N errName G && A.reverts && signedErrDeclOK st errName &&
                  lv.m == some s.inM && !S.cnames.contains t && !(memCnames M).contains t &&
                  wrFreshB S M I sv (some t) s.wr then
                some ⟨S, M, intReplace I t ⟨some s.outM, t, N⟩, cap, true, true, false⟩
              else none
          | _, _, _, _ => none
      | _ => none
  | .signedDelta U N errName, ms, cs =>
      match matchCallRet1? cs with
      | some (_, t, g, [.var cNew, .var cOld]) =>
          match st.lk g, matchSignedDeltaM? U N errName ms, localFind? S cNew, localFind? S cOld, intFind? I t with
          | some G, some s, some lNew, some lOld, some _ =>
              if isSignedDeltaFn st.table U N errName G && A.reverts && signedErrDeclOK st errName &&
                  lNew.m == s.mNew && !lNew.fb32 && decide (lNew.bits ≤ U) &&
                  lOld.m == s.mOld && !lOld.fb32 && decide (lOld.bits ≤ U) &&
                  !S.cnames.contains t && !(memCnames M).contains t &&
                  wrFreshB S M I sv (some t) s.wr then
                some ⟨S, M, intReplace I t ⟨some s.mOut, t, N⟩, cap, true, true, false⟩
              else none
          | _, _, _, _, _ => none
      | _ => none
  | .extCallVoidInt2 N sel, ms, cs =>
      match cs with
      | .tryExternalCall .call (.var cTarget) (.encode .withSelector (some (.word sel')) [] [.int256, .int256] [.var c0, .var c1])
          (.word 0) none false true [] [] .skip [] =>
          match matchExtCallInt2M? N sel ms, localFind? S cTarget, intFind? I c0, intFind? I c1 with
          | some s, some lT, some l0, some l1 =>
              if sel' == sel && decide (cap + 160 ≤ yulMemoryCallRangeLimit) && S.fmp.isNone && S.smallArr.isEmpty &&
                  lT.m == s.mTarget && !lT.fb32 && decide (lT.bits ≤ 160) &&
                  l0.m == some s.m0 && l0.bits == N && l1.m == some s.m1 && l1.bits == N &&
                  wrFreshB S M I sv none s.wr then
                some ⟨S, M, I, cap + 160, true, true, false⟩
              else none
          | _, _, _, _ => none
      | _ => none
  | .callVoidInt2 N sel, ms, cs =>
      match matchConsCall? cs with
      | some (_, g, [.var cTarget, .var c0, .var c1]) =>
          match st.lk g, matchExtCallInt2M? N sel ms, localFind? S cTarget, intFind? I c0, intFind? I c1 with
          | some G, some s, some lT, some l0, some l1 =>
              if isCallVoidInt2Fn N sel G && decide (cap + 160 ≤ yulMemoryCallRangeLimit) &&
                  S.fmp.isNone && S.smallArr.isEmpty &&
                  lT.m == s.mTarget && !lT.fb32 && decide (lT.bits ≤ 160) &&
                  l0.m == some s.m0 && l0.bits == N && l1.m == some s.m1 && l1.bits == N &&
                  wrFreshB S M I sv none s.wr then
                some ⟨S, M, I, cap + 160, true, true, false⟩
              else none
          | _, _, _, _, _ => none
      | _ => none
  | .block b, ms, .block css =>
      (chkListN st A noAlias S M I cap sv md b ms css).map fun o =>
        { o with S := o.S.filterC (declsOfListM css),
                 M := memFilterC o.M (declsOfListM css),
                 I := intFilterC o.I (declsOfListM css) }
  | .block _, _, _ => none
  | .captureVoid body, ms, .captureReturn _ inner =>
      if (declsOfM inner).isEmpty then
        match chkStN st A noAlias S M I cap sv (.callee []) body ms inner with
        | some o => if !o.rv then some ⟨o.S, o.M, o.I, o.cap, o.keepE, o.ft, false⟩ else none
        | none => none
      else none
  | .captureVoid _, _, _ => none

/-- **The v8 list checker.** -/
def chkListN (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope)
    (M : List MemLinkSpec) (I : List IntLink) (cap : Nat) (sv : List String) (md : Mode) :
    LCN → List VeritySolidCore.Direct.MStmt → List CStmt → Option OutN
  | .nil, [], [] => some ⟨S, M, I, cap, true, true, false⟩
  | .nil, _, _ => none
  | .item n y t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStN st A noAlias S M I cap sv md y (ms.take n) c with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListN st A noAlias o1.S o1.M o1.I o1.cap sv md t (ms.drop n) cs
            else none
        | none => none
      else none
  | .item _ _ _, _, [] => none
  | .last y, ms, [c] => chkStN st A noAlias S M I cap sv md y ms c
  | .last _, _, _ => none
end

/-! ## Soundness helper inversions -/

private theorem intFind?_c {I : List IntLink} {c : String} {l : IntLink}
    (h : intFind? I c = some l) : l.c = c :=
  beq_iff_eq.mp (List.find?_some (p := fun x : IntLink => x.c == c) h)

private theorem localFind?_c {S : DScope} {c : String} {l : LocalLink}
    (h : localFind? S c = some l) : l.c = c :=
  beq_iff_eq.mp (List.find?_some (p := fun x : LocalLink => x.c == c) h)

private theorem intCleanOK_some {bits b : Nat} (h : intCleanOK bits (some b) = true) :
    b = bits ∨ b = 256 := by
  simpa [intCleanOK, Bool.or_eq_true, beq_iff_eq] using h

private theorem matchIntOptClean?_eq {e : CExpr} {y : String} {cleanB : Option Nat}
    (h : matchIntOptClean? e = some (y, cleanB)) :
    e = match cleanB with | none => .var y | some b => .castOp .intCleanup b (.var y) := by
  unfold matchIntOptClean? at h; split at h <;> cases h <;> rfl

private theorem liftIOK_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {I : List IntLink} {sp : List String} {fuel : Nat}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    (hX : Conforms X st A) (h : liftIOK st S I sp fuel ms cs = true) :
    I = [] ∨ (frameS X.table (intCnames I ++ sp) sp fuel cs = true ∧
      (∀ y ∈ sp, y ∈ S.ptrs.map (·.c)) ∧ ∀ nm ∈ intMnames I, nm ∉ stmtListAssignedVars ms) := by
  unfold liftIOK at h; simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with rfl | ⟨⟨hsp, hfr⟩, hl4⟩
  · exact .inl rfl
  · refine .inr ⟨hX.table ▸ hfr, fun y hy => List.contains_iff_mem.mp (hsp y hy), fun nm hnm => ?_⟩
    rw [← asgL_eq]; exact not_mem_of_contains_false (hl4 nm hnm)

private theorem wrFreshB_sound {S : DScope} {M : List MemLinkSpec} {I : List IntLink}
    {sv wr : List String} {skipC : Option String} (h : wrFreshB S M I sv skipC wr = true) :
    (∀ n ∈ S.mnames, n ∉ wr) ∧ (∀ n ∈ memMnames M, n ∉ wr) ∧
    (∀ l ∈ I, (skipC = none ∨ skipC ≠ some l.c) → ∀ nm, l.m = some nm → nm ∉ wr) ∧
    (∀ u ∈ sv, u ∉ wr) := by
  unfold wrFreshB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨fun n hn => not_mem_of_contains_false (h.1.1.1 n hn),
    fun n hn => not_mem_of_contains_false (h.1.1.2 n hn),
    fun l hl hsk nm hnm => ?_,
    fun u hu => not_mem_of_contains_false (h.2 u hu)⟩
  rcases h.1.2 l hl with heq | hlt
  · exact hsk.elim (fun h0 => by rw [h0] at heq; cases heq) (fun hne => absurd heq hne)
  · rw [hnm] at hlt; simp only [Bool.not_eq_true'] at hlt; exact not_mem_of_contains_false hlt

private theorem chkStN_w_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv sp : List String} {fuel : Nat}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode} {c : StW}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (hVF : c.usesValueCall = true → ValueCallFaithful X.ctx.self ans)
    (hSE : c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) (hmd : ModeOK md o.rv)
    (h : chkStN st A noAlias S M I cap sv md (.w sp fuel c) ms cs = some o) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  simp only [chkStN] at h; split at h; swap; cases h; rename_i hc
  obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨⟨hsp, hmOK⟩, hiOK⟩ := hc
  have hW := chkStW_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1
  have hM : StmtOKM X Adv0 gas ans o1.keepE cap o1.cap noAlias sv S M o1.S M o1.ft o1.rv md ms cs := by
    rcases hmOK with ⟨rfl, hdeq⟩ | ⟨hfr, hl4⟩
    · intro d0 d rt ⟨hR, _⟩
      obtain ⟨r, hr, hoW⟩ := hW d0 d rt hR
      refine ⟨r, hr, hdeq ▸ hoW, ?_⟩
      cases execStmtList X.oracle X.fields d ms <;> cases r <;> first | exact MRel.nil _ _ | exact trivial
    · exact stmtOKM_liftW hW (hX.table ▸ hfr)
        (fun y hy => List.contains_iff_mem.mp (List.all_eq_true.mp hsp y hy)) hl4
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem chkStN_callRet2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {m0 m1 : String} {k0 k1 fuel : Nat} {srcs : List ArgSrc}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 : OutN}
    {isCap : Bool} {t0 t1 g : String} {args : List CExpr} {as : List String}
    {G : InternalFunction} {b0 b1 : BindingDecl}
    (hX : Conforms X st A) (hmc : matchCallRet2? cs = some (isCap, t0, t1, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G) (hret : G.returns = [b0, b1])
    (hcond : (sv.isEmpty && decide ((G.params.map (·.name)).Nodup) && b0.name != b1.name &&
      !(G.params.map (·.name)).contains b0.name && !(G.params.map (·.name)).contains b1.name &&
      !b0.isStorageRef && !b1.isStorageRef && isWordRetTyB b0.ty k0 && isWordRetTyB b1.ty k1 &&
      paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
      t0 != t1 && S.holdsWord t0 && S.holdsWord t1 && !(memCnames M).contains t0 && !(memCnames M).contains t1 &&
      S.mnames.all (fun n => !(asgL ms).contains n) &&
      (M.isEmpty || (frameS st.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body &&
        (memMnames M).all (fun n => !(asgL ms).contains n))) && liftIOK st S I [] fuel ms cs) = true)
    (hnl : (!o1.ft || (namedLinkB o1.S b0.name m0 k0 && namedLinkB o1.S b1.name m1 k1)) = true)
    (hb : StmtOKN X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC [] (callScopeN G srcs S) [] []
      o1.S o1.M o1.I o1.ft o1.rv (.callee [(.localVar m0, k0), (.localVar m1, k1)]) ms G.body)
    (ho : o = ⟨{ (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with
      fmp := none, smallArr := o1.S.smallArr }, M, I, o1.cap, o1.keepE, true, false⟩) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true] at hcond hnl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hndP⟩, hndR⟩, hd0⟩, hd1⟩, hns0⟩, hns1⟩, hw0⟩, hw1⟩,
    hps⟩, hal⟩, hnp⟩, hne⟩, ht0⟩, ht1⟩, ht0M⟩, ht1M⟩, hfS⟩, hMfr⟩, hiOK⟩ := hcond
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ms := fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hMf : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars ms) :=
    hMfr.imp id fun ⟨hfr, hfM⟩ => ⟨hX.table ▸ hfr, fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfM n hn)⟩
  have hnl' : o1.ft = true → NamedLink o1.S b0.name m0 k0 ∧ NamedLink o1.S b1.name m1 k1 := fun hft =>
    hnl.elim (fun h => absurd hft (by simp [h])) (fun ⟨a, b⟩ => ⟨namedLinkB_sound a, namedLinkB_sound b⟩)
  have hM : StmtOKM X Adv0 gas ans o1.keepE cap o1.cap noAlias [] S M
      { (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with
        fmp := none, smallArr := o1.S.smallArr } M true false md ms cs := by
    unfold matchCallRet2? at hmc; split at hmc
    · split at hmc; swap; cases hmc; rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq; cases hmc; rw [argVars_eq has]
      exact stmtOKM_callRet2 (hX.lk hG) hret hndP hndR ⟨not_mem_of_contains_false hd0, not_mem_of_contains_false hd1⟩
        hns0 hns1 hw0 hw1 (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp hne ht0 ht1
        (not_mem_of_contains_false ht0M) (not_mem_of_contains_false ht1M) hS' hMf hnl' hb.forgetI
    · cases hmc; rw [argVars_eq has]
      exact stmtOKM_callRet2_raw (hX.lk hG) hret hndP hndR ⟨not_mem_of_contains_false hd0, not_mem_of_contains_false hd1⟩
        hns0 hns1 hw0 hw1 (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp hne ht0 ht1
        (not_mem_of_contains_false ht0M) (not_mem_of_contains_false ht1M) hS' hMf hnl' hb.forgetI
    · cases hmc
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem chkStN_callRet1N_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {m0 : String} {k0 fuel : Nat} {srcs : List ArgSrc}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 : OutN}
    {isCap : Bool} {t0 g : String} {args : List CExpr} {as : List String}
    {G : InternalFunction} {b0 : BindingDecl}
    (hX : Conforms X st A) (hmc : matchCallRet1? cs = some (isCap, t0, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G) (hret : G.returns = [b0])
    (hcond : (sv.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
      !(G.params.map (·.name)).contains b0.name && !b0.isStorageRef && isWordRetTyB b0.ty k0 &&
      paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
      S.holdsWord t0 && !(memCnames M).contains t0 &&
      S.mnames.all (fun n => !(asgL ms).contains n) &&
      (M.isEmpty || (frameS st.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body &&
        (memMnames M).all (fun n => !(asgL ms).contains n))) &&
      liftIOK st S I [] fuel ms cs) = true)
    (hnl : (!o1.ft || namedLinkB o1.S b0.name m0 k0) = true)
    (hb : StmtOKN X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC [] (callScopeN G srcs S) [] []
      o1.S o1.M o1.I o1.ft o1.rv (.callee [(.localVar m0, k0)]) ms G.body)
    (ho : o = ⟨{ (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := o1.S.smallArr },
      M, I, o1.cap, o1.keepE, true, false⟩) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_true, List.all_eq_true] at hcond hnl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hndP⟩, hd0⟩, hns0⟩, hw0⟩, hps⟩, hal⟩, hnp⟩, ht0⟩, ht0M⟩, hfS⟩, hMfr⟩, hiOK⟩ := hcond
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ms := fun n hn => by
    rw [← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hMf : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars ms) :=
    hMfr.imp id fun ⟨hfr, hfM⟩ => ⟨hX.table ▸ hfr, fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfM n hn)⟩
  have hnl' : o1.ft = true → NamedLink o1.S b0.name m0 k0 := fun hft =>
    hnl.elim (fun h => absurd hft (by simp [h])) namedLinkB_sound
  have hM : StmtOKM X Adv0 gas ans o1.keepE cap o1.cap noAlias [] S M
      { (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := o1.S.smallArr }
      M true false md ms cs := by
    unfold matchCallRet1? at hmc; split at hmc
    · split at hmc; swap; cases hmc; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hmc
      rw [argVars_eq has]
      exact stmtOKM_callRet1N (hX.lk hG) hret hndP (not_mem_of_contains_false hd0) hns0 hw0
        (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp ht0 (not_mem_of_contains_false ht0M) hS' hMf hnl' hb.forgetI
    · cases hmc; rw [argVars_eq has]
      exact stmtOKM_callRet1N_raw (hX.lk hG) hret hndP (not_mem_of_contains_false hd0) hns0 hw0
        (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp ht0 (not_mem_of_contains_false ht0M) hS' hMf hnl' hb.forgetI
    · cases hmc
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem chkStN_callVoidN_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {fuel : Nat} {srcs : List ArgSrc}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 : OutN}
    {isCap : Bool} {g : String} {args : List CExpr} {as : List String} {G : InternalFunction}
    (hX : Conforms X st A) (hmc : matchConsCall? cs = some (isCap, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G)
    (hcond : (sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
      paramSrcsB G.params srcs && argsLinkedB S as srcs && noAliasPtrsOK G.params srcs noAliasC &&
      S.mnames.all (fun n => !(asgL ms).contains n) &&
      (M.isEmpty || (frameS st.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body &&
        (memMnames M).all (fun n => !(asgL ms).contains n))) &&
      liftIOK st S I [] fuel ms cs) = true)
    (hrv : (!o1.rv) = true)
    (hb : StmtOKN X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC [] (callScopeN G srcs S) [] []
      o1.S o1.M o1.I o1.ft o1.rv (.callee []) ms G.body)
    (ho : o = ⟨{ S with fmp := none, smallArr := o1.S.smallArr }, M, I, o1.cap, o1.keepE, o1.ft, false⟩) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_true, List.all_eq_true] at hcond hrv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hret⟩, hndP⟩, hps⟩, hal⟩, hnp⟩, hfS⟩, hMfr⟩, hiOK⟩ := hcond
  rw [hrv] at hb
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ms := fun n hn => by
    rw [← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hMf : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars ms) :=
    hMfr.imp id fun ⟨hfr, hfM⟩ => ⟨hX.table ▸ hfr, fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfM n hn)⟩
  have hM : StmtOKM X Adv0 gas ans o1.keepE cap o1.cap noAlias [] S M
      { S with fmp := none, smallArr := o1.S.smallArr } M o1.ft false md ms cs := by
    unfold matchConsCall? at hmc; split at hmc <;> cases hmc <;> rw [argVars_eq has]
    · exact stmtOKM_callVoidN (hX.lk hG) hret hndP (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp hS' hMf hb.forgetI
    · exact stmtOKM_callVoidN_raw (hX.lk hG) hret hndP (paramSrcsB_sound hps) (argsLinkedB_sound hal) hnp hS' hMf hb.forgetI
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem signedErrDeclOK_sound {X : DCtx} {st : DStatic} {A : DAssume} {errName : String}
    (hX : Conforms X st A) (hRev : A.reverts = true) (h : signedErrDeclOK st errName = true) :
    ∃ d, X.ctx.errorDecl? errName = some d ∧ d.fields = [.uint256, .int256] := by
  unfold signedErrDeclOK at h
  split at h; swap; cases h; rename_i en d _ hd
  split at h; swap; cases h; rename_i hfields
  refine ⟨d, ?_, hfields⟩
  have hErr := hX.reverts hRev
  simpa [Context.errorDecl?, ABI.Contract.findErrorDecl?, hErr] using hd

private theorem chkStN_signedToInt_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N : Nat} {errName : String} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (hX : Conforms X st A) (hEA : ErrorAgreesInt X errName)
    (h : chkStN st A noAlias S M I cap sv md (.signedToInt N errName) ms cs = some o) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  unfold chkStN at h; split at h; swap; cases h; rename_i isCap t g v hmc
  split at h; swap; cases h; rename_i G s lv lt hG hm hfv hft
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hfn, hRev⟩, hED⟩, hlvm⟩, htS⟩, htM⟩, hfr⟩ := hc
  obtain ⟨decl, hdecl, hfields⟩ := signedErrDeclOK_sound hX hRev hED
  obtain ⟨hfS, hfM, hfI, hfSv⟩ := wrFreshB_sound hfr
  have hfI' : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr := fun l hl hne =>
    hfI l hl (.inr fun e => hne (Option.some.inj e).symm)
  unfold matchCallRet1? at hmc; split at hmc
  · split at hmc; swap; cases hmc; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hmc
    exact stmtOKN_signedToInt (hX.lk hG) hfn hm hEA hdecl hfields (List.mem_of_find?_eq_some hfv) (intFind?_c hfv) hlvm
      (List.mem_of_find?_eq_some hft) (intFind?_c hft) (not_mem_of_contains_false htS) (not_mem_of_contains_false htM)
      hfS hfM hfI' hfSv
  · cases hmc
    exact stmtOKN_signedToInt_raw (hX.lk hG) hfn hm hEA hdecl hfields (List.mem_of_find?_eq_some hfv) (intFind?_c hfv) hlvm
      (List.mem_of_find?_eq_some hft) (intFind?_c hft) (not_mem_of_contains_false htS) (not_mem_of_contains_false htM)
      hfS hfM hfI' hfSv
  · cases hmc

private theorem chkStN_signedDelta_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {U N : Nat} {errName : String} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (hX : Conforms X st A) (hEA : ErrorAgreesInt X errName)
    (h : chkStN st A noAlias S M I cap sv md (.signedDelta U N errName) ms cs = some o) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  unfold chkStN at h; split at h; swap; cases h; rename_i isCap t g cNew cOld hmc
  split at h; swap; cases h; rename_i G s lNew lOld lt hG hm hfN hfO hft
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfn, hRev⟩, hED⟩, hNm⟩, hNfb⟩, hNb⟩, hOm⟩, hOfb⟩, hOb⟩, htS⟩, htM⟩, hfr⟩ := hc
  obtain ⟨decl, hdecl, hfields⟩ := signedErrDeclOK_sound hX hRev hED
  obtain ⟨hfS, hfM, hfI, hfSv⟩ := wrFreshB_sound hfr
  have hfI' : ∀ l ∈ I, l.c ≠ t → ∀ nm, l.m = some nm → nm ∉ s.wr := fun l hl hne =>
    hfI l hl (.inr fun e => hne (Option.some.inj e).symm)
  rw [← hX.table] at hfn; unfold matchCallRet1? at hmc; split at hmc
  · split at hmc; swap; cases hmc; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hmc
    exact stmtOKN_signedDelta (hX.lk hG) hfn hm hEA hdecl hfields (List.mem_of_find?_eq_some hfN) (localFind?_c hfN) hNm hNfb hNb
      (List.mem_of_find?_eq_some hfO) (localFind?_c hfO) hOm hOfb hOb (List.mem_of_find?_eq_some hft) (intFind?_c hft)
      (not_mem_of_contains_false htS) (not_mem_of_contains_false htM) hfS hfM hfI' hfSv
  · cases hmc
    exact stmtOKN_signedDelta_raw (hX.lk hG) hfn hm hEA hdecl hfields (List.mem_of_find?_eq_some hfN) (localFind?_c hfN) hNm hNfb hNb
      (List.mem_of_find?_eq_some hfO) (localFind?_c hfO) hOm hOfb hOb (List.mem_of_find?_eq_some hft) (intFind?_c hft)
      (not_mem_of_contains_false htS) (not_mem_of_contains_false htM) hfS hfM hfI' hfSv
  · cases hmc

private theorem chkStN_extCallVoidInt2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N sel : Nat} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (E : ExecEnv X Adv0 ans)
    (h : chkStN st A noAlias S M I cap sv md (.extCallVoidInt2 N sel) ms cs = some o) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  unfold chkStN at h; split at h; swap; cases h; rename_i cTarget sel' c0 c1
  split at h; swap; cases h; rename_i s lT l0 l1 hm hfT hf0 hf1
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    List.isEmpty_iff, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hcap⟩, hfmp⟩, hsa⟩, hTm⟩, hTfb⟩, hTb⟩, h0m⟩, h0b⟩, h1m⟩, h1b⟩, hfr⟩ := hc
  obtain ⟨hfS, hfM, hfI, hfSv⟩ := wrFreshB_sound hfr
  exact stmtOKN_extCallVoidInt2 E hm hcap hfmp hsa
    (List.mem_of_find?_eq_some hfT) (localFind?_c hfT) hTm hTfb hTb
    (List.mem_of_find?_eq_some hf0) (intFind?_c hf0) h0m h0b
    (List.mem_of_find?_eq_some hf1) (intFind?_c hf1) h1m h1b
    hfS hfM (fun l hl => hfI l hl (.inl rfl)) hfSv

private theorem chkStN_callVoidInt2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {N sel : Nat} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (h : chkStN st A noAlias S M I cap sv md (.callVoidInt2 N sel) ms cs = some o) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  unfold chkStN at h; split at h; swap; cases h; rename_i isCap g cTarget c0 c1 hmc
  split at h; swap; cases h; rename_i G s lT l0 l1 hG hm hfT hf0 hf1
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    List.isEmpty_iff, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfn, hcap⟩, hfmp⟩, hsa⟩, hTm⟩, hTfb⟩, hTb⟩, h0m⟩, h0b⟩, h1m⟩, h1b⟩, hfr⟩ := hc
  obtain ⟨hfS, hfM, hfI, hfSv⟩ := wrFreshB_sound hfr
  unfold matchConsCall? at hmc; split at hmc <;> cases hmc
  · exact stmtOKN_callVoidInt2 E (hX.lk hG) hfn hm hcap hfmp hsa
      (List.mem_of_find?_eq_some hfT) (localFind?_c hfT) hTm hTfb hTb
      (List.mem_of_find?_eq_some hf0) (intFind?_c hf0) h0m h0b
      (List.mem_of_find?_eq_some hf1) (intFind?_c hf1) h1m h1b
      hfS hfM (fun l hl => hfI l hl (.inl rfl)) hfSv
  · exact stmtOKN_callVoidInt2_raw E (hX.lk hG) hfn hm hcap hfmp hsa
      (List.mem_of_find?_eq_some hfT) (localFind?_c hfT) hTm hTfb hTb
      (List.mem_of_find?_eq_some hf0) (intFind?_c hf0) h0m h0b
      (List.mem_of_find?_eq_some hf1) (intFind?_c hf1) h1m h1b
      hfS hfM (fun l hl => hfI l hl (.inl rfl)) hfSv

private theorem chkStN_intOps_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN} :
    (chkStN st A noAlias S M I cap sv md .intDeclEmpty ms cs = some o →
      StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs) ∧
    (chkStN st A noAlias S M I cap sv md .intDeclAlias ms cs = some o →
      StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs) ∧
    (chkStN st A noAlias S M I cap sv md .intAssignAlias ms cs = some o →
      StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases ms <;> cases cs <;> try simp [chkStN] at h
    rename_i ty x init; cases ty <;> cases init <;> try (simp [chkStN] at h; done)
    simp only [chkStN] at h; split at h; swap; cases h; rename_i hc; cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact stmtOKN_intDeclEmpty (not_mem_of_contains_false hc.1.1) (not_mem_of_contains_false hc.1.2)
      (not_mem_of_contains_false hc.2)
  · cases ms <;> cases cs <;> try simp [chkStN] at h
    rename_i ty x init; cases ty <;> cases init <;> try (simp [chkStN] at h; done)
    rename_i e; simp only [chkStN] at h; split at h; swap; cases h; rename_i y cleanB hm
    split at h; swap; cases h; rename_i ly hfy; split at h; swap; cases h; rename_i hc; cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; rw [matchIntOptClean?_eq hm]
    cases cleanB with
    | none =>
        exact stmtOKN_intDeclAlias (cleanB := none) (List.mem_of_find?_eq_some hfy) (intFind?_c hfy) trivial
          (not_mem_of_contains_false hc.1.1.2) (not_mem_of_contains_false hc.1.2) (not_mem_of_contains_false hc.2)
    | some b =>
        exact stmtOKN_intDeclAlias (cleanB := some b) (List.mem_of_find?_eq_some hfy) (intFind?_c hfy)
          (intCleanOK_some hc.1.1.1) (not_mem_of_contains_false hc.1.1.2)
          (not_mem_of_contains_false hc.1.2) (not_mem_of_contains_false hc.2)
  · cases ms <;> cases cs <;> try simp [chkStN] at h
    rename_i lv e; cases lv <;> try (simp [chkStN] at h; done)
    rename_i z; simp only [chkStN] at h; split at h; swap; cases h; rename_i y cleanB hm
    split at h; swap; cases h; rename_i lz ly hfz hfy; split at h; swap; cases h; rename_i hc; cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; rw [matchIntOptClean?_eq hm]
    cases cleanB with
    | none =>
        exact stmtOKN_intAssignAlias (cleanB := none) (List.mem_of_find?_eq_some hfz) (intFind?_c hfz)
          (List.mem_of_find?_eq_some hfy) (intFind?_c hfy) trivial
          (not_mem_of_contains_false hc.1.2) (not_mem_of_contains_false hc.2)
    | some b =>
        exact stmtOKN_intAssignAlias (cleanB := some b) (List.mem_of_find?_eq_some hfz) (intFind?_c hfz)
          (List.mem_of_find?_eq_some hfy) (intFind?_c hfy) (intCleanOK_some hc.1.1)
          (not_mem_of_contains_false hc.1.2) (not_mem_of_contains_false hc.2)

/-! ## Main soundness (`chkStN_sound` / `chkListN_sound` / `chkStN_sound_AE`) -/

private theorem chkStN_memCallCons_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {srcs : List MemArgSrc} {fuel : Nat}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 : OutN}
    {isCap : Bool} {g : String} {args : List CExpr} {as : List String} {G : InternalFunction}
    (hX : Conforms X st A) (hmc : matchConsCall? cs = some (isCap, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G)
    (hcond : (sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
      mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs && memParamsOK G &&
      frameS st.table [] [] fuel G.body && S.mnames.all (fun n => !(asgL ms).contains n) &&
      (memMnames M).all (fun n => !(asgL ms).contains n) && liftIOK st S I [] fuel ms cs) = true)
    (hrv : (!o1.rv) = true)
    (hb : StmtOKN X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs) []
      o1.S o1.M o1.I o1.ft o1.rv (.callee []) ms G.body)
    (ho : o = ⟨{ S with fmp := o1.S.fmp, smallArr := o1.S.smallArr }, M, I, o1.cap, o1.keepE, o1.ft, false⟩) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hrv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hret⟩, hnd⟩, hp⟩, hl⟩, hmp⟩, hfrS⟩, hfS⟩, hfM⟩, hiOK⟩ := hcond
  rw [hrv] at hb; rw [← hX.table] at hfrS
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ms := fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hM' : ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars ms := fun n hn => by rw [← asgL_eq]; exact not_mem_of_contains_false (hfM n hn)
  have hM : StmtOKM X Adv0 gas ans o1.keepE cap o1.cap noAlias [] S M
      { S with fmp := o1.S.fmp, smallArr := o1.S.smallArr } M o1.ft false md ms cs := by
    unfold matchConsCall? at hmc; split at hmc <;> cases hmc <;> rw [argVars_eq has]
    · exact stmtOKM_memCallCons (hX.lk hG) hret hnd hp hl hmp hfrS hS' hM' hb.forgetI
    · exact stmtOKM_memCallCons_raw (hX.lk hG) hret hnd hp hl hmp hfrS hS' hM' hb.forgetI
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem prod_split_restN {b : BindingDecl} {ss pre rest : List CStmt} {ty' : Ty}
    (hsp : splitLocalize? b.name ss = some (pre, ty', rest)) :
    let er := isRetVarB b.name rest.getLast?
    let rb := prodRestBody b.name rest
    rest = (if er then rb ++ [.returnValues [.var b.name]] else rb) ∧
    ss = pre ++ [.memoryLocalize ty' b.name] ++ (if er then rb ++ [.returnValues [.var b.name]] else rb) := by
  have hrestEq : rest = if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest := by
    cases her : isRetVarB b.name rest.getLast?
    · simp [prodRestBody, her]
    · simp only [prodRestBody, her, ↓reduceIte]
      have hgl : rest.getLast? = some (.returnValues [.var b.name]) := by
        cases h0 : rest.getLast? with
        | none => simp [isRetVarB, h0] at her
        | some s =>
            cases s <;> try (simp [isRetVarB, h0] at her; done)
            rename_i es; cases es with | nil => simp [isRetVarB, h0] at her | cons e tl =>
              cases tl with | cons _ _ => simp [isRetVarB, h0] at her | nil =>
                cases e <;> try (simp [isRetVarB, h0] at her; done)
                simp only [isRetVarB, h0, beq_iff_eq] at her; rw [her]
      have hne : rest ≠ [] := fun h0 => by simp [h0] at hgl
      have hlast : rest.getLast hne = .returnValues [.var b.name] :=
        Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne, hgl])
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  exact ⟨hrestEq, hrestEq ▸ splitLocalize?_eq hsp⟩

private theorem chkStN_memCallProd_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String}
    {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {md : Mode}
    {srcs : List MemArgSrc} {fuel nPre : Nat} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    {o o1 o2 : OutN} {isCap : Bool} {h g : String} {args : List CExpr} {as : List String}
    {G : InternalFunction} {b : BindingDecl} {ss pre rest : List CStmt} {ty' : Ty} {lh lb : MemLinkSpec}
    (hX : Conforms X st A) (hmp : matchProdCall? cs = some (isCap, h, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G) (hfh : memFind? M h = some lh)
    (hret : G.returns = [b]) (hgb : G.body = .block ss) (hsp : splitLocalize? b.name ss = some (pre, ty', rest))
    (hcond : (sv.isEmpty && !S.cnames.contains h && producerOK st.table fuel G &&
      decide ((G.params.map (·.name)).Nodup) && mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs &&
      decide (nPre ≤ ms.length) && !(declsOfListM (prodRestBody b.name rest)).contains b.name &&
      S.mnames.all (fun n => !(asgL ms).contains n) &&
      M.all (fun l => l.c == h || l.mnames.all (fun n => !(asgL ms).contains n)) &&
      liftIOK st S I [] fuel ms cs) = true)
    (ho1c : (o1.ft && !o1.rv && o1.keepE && o1.I.isEmpty && !o1.S.cnames.contains b.name && !(memCnames o1.M).contains b.name) = true)
    (hflb : memFind? o2.M b.name = some lb) (hrv2 : (!o2.rv) = true)
    (hPre : StmtListOKN X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs) [] o1.S o1.M o1.I o1.ft o1.rv (.callee []) (ms.take nPre) pre)
    (hRest : StmtListOKN X.chk Adv0 gas ans o2.keepE o1.cap o2.cap noAliasC [] o1.S
      (⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩ :: o1.M) [] o2.S o2.M o2.I o2.ft o2.rv
      (.callee []) (ms.drop nPre) (prodRestBody b.name rest))
    (ho : o = ⟨{ S with fmp := o2.S.fmp, smallArr := o2.S.smallArr }, memReplace M h { lb with c := h, frozen := false }, I, o2.cap, o2.keepE, o2.ft, false⟩) :
    StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hcond ho1c hrv2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hhS⟩, hprod⟩, hnd⟩, hp⟩, hl⟩, _⟩, hbD⟩, hfS⟩, hfM⟩, hiOK⟩ := hcond
  obtain ⟨⟨⟨⟨⟨hft1, hrv1⟩, hke1⟩, _⟩, hbS1⟩, hbM1⟩ := ho1c
  have hPreM := hPre.forgetI; have hRestM := hRest.forgetI
  rw [hft1, hrv1, hke1] at hPreM; rw [hrv2] at hRestM; rw [← hX.table] at hprod
  obtain ⟨hrestEq, hssEq⟩ := prod_split_restN hsp
  have hmsEq : ms.take nPre ++ ms.drop nPre = ms := List.take_append_drop nPre ms
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ms.take nPre ++ ms.drop nPre) := fun n hn => by rw [hmsEq, ← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hM' : ∀ l ∈ M, l.c ≠ h → ∀ n ∈ l.mnames, n ∉ stmtListAssignedVars (ms.take nPre ++ ms.drop nPre) := fun l hlm hne n hn => by
    rw [hmsEq, ← asgL_eq]; exact (hfM l hlm).elim (fun e => absurd e hne) (fun hall => not_mem_of_contains_false (hall n hn))
  have hsp' : splitLocalize? b.name (pre ++ [.memoryLocalize ty' b.name] ++ (if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest)) =
      some (pre, ty', if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest) := by rw [← hssEq, ← hrestEq]; exact hsp
  have hM : StmtOKM X Adv0 gas ans o2.keepE cap o2.cap noAlias [] S M { S with fmp := o2.S.fmp, smallArr := o2.S.smallArr }
      (memReplace M h { lb with c := h, frozen := false }) o2.ft false md ms cs := by
    have hfhC : lh.c = h := by unfold memFind? at hfh; simpa [beq_iff_eq] using List.find?_some hfh
    have hflbC : lb.c = b.name := by unfold memFind? at hflb; simpa [beq_iff_eq] using List.find?_some hflb
    rw [← hmsEq]; unfold matchProdCall? at hmp; split at hmp
    · split at hmp; swap; cases hmp; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hmp; rw [argVars_eq has]
      exact stmtOKM_memCallProd (noAlias := noAlias) (md := md) (hX.lk hG) hret hprod (hssEq ▸ hgb) hsp' hnd hp hl (List.mem_of_find?_eq_some hfh) hfhC
        (not_mem_of_contains_false hhS) (not_mem_of_contains_false hbS1) (not_mem_of_contains_false hbM1) (List.mem_of_find?_eq_some hflb) hflbC (not_mem_of_contains_false hbD) hS' hM' hPreM hRestM
    · cases hmp; rw [argVars_eq has]
      exact stmtOKM_memCallProd_raw (noAlias := noAlias) (md := md) (hX.lk hG) hret hprod (hssEq ▸ hgb) hsp' hnd hp hl (List.mem_of_find?_eq_some hfh) hfhC
        (not_mem_of_contains_false hhS) (not_mem_of_contains_false hbS1) (not_mem_of_contains_false hbM1) (List.mem_of_find?_eq_some hflb) hflbC (not_mem_of_contains_false hbD) hS' hM' hPreM hRestM
    · cases hmp
  exact stmtOKN_liftM hM (liftIOK_sound hX hiOK)

private theorem errorAgreesInt_chk {X : DCtx} {name : String} (h : ErrorAgreesInt X name) :
    ErrorAgreesInt X.chk name := h

mutual
/-- **Soundness of the v8 statement checker.** -/
theorem chkStN_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (y : StN) {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {cap : Nat} {sv : List String}
      {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN},
      (y.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (y.usesSafeERC20 = true → SafeERC20Env X.ctx ans) →
      (∀ name ∈ y.signedErrors, ErrorAgreesInt X name) →
      ModeOK md o.rv →
      chkStN st A noAlias S M I cap sv md y ms cs = some o →
      StmtOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs
  | .m0 c, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, _, hmd, h => by
      simp only [chkStN] at h; split at h; swap; cases h; rename_i hIe
      obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.isEmpty_iff.mp hIe]
      exact stmtOKN_liftM (sp := []) (fuel := 0) (chkStM_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1) (.inl rfl)
  | .m sp fuel c, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, _, hmd, h => by
      simp only [chkStN] at h; split at h; swap; cases h; rename_i hiOK
      obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact stmtOKN_liftM (chkStM_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1) (liftIOK_sound hX hiOK)
  | .w0 c, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, _, hmd, h => by
      simp only [chkStN] at h; split at h; swap; cases h; rename_i hc
      obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hdeq⟩ := hc
      have hW := chkStW_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1
      refine stmtOKN_liftM (sp := []) (fuel := 0) (fun d0 d rt ⟨hR, _⟩ => ?_) (.inl rfl)
      obtain ⟨r, hr, hoW⟩ := hW d0 d rt hR
      exact ⟨r, hr, hdeq ▸ hoW, by cases execStmtList X.oracle X.fields d ms <;> cases r <;> first | exact MRel.nil _ _ | exact trivial⟩
  | .w sp fuel c, _, _, _, _, _, _, _, _, _, hVF, hSE, _, hmd, h =>
      chkStN_w_ok hX E hVF hSE hmd h
  | .memCallCons srcs noAliasC fuel body, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      unfold chkStN at h; split at h; swap; cases h; rename_i isCap g args hmc
      split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h; rename_i hc
      split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      have hb := chkStN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body
        hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm hnm)) (hrv' ▸ modeOK_callee []) ho1
      exact chkStN_memCallCons_step hX hmc has hG hc hrv hb rfl
  | .memCallProd srcs noAliasC fuel nPre preCert restCert, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      unfold chkStN at h; split at h; swap; cases h; rename_i isCap hName g args hmp
      split at h; swap; cases h; rename_i as G lh has hG hfh; split at h; swap; cases h; rename_i b ss hret hgb
      split at h; swap; cases h; rename_i pre ty' rest hsp; split at h; swap; cases h; rename_i hc
      split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i ho1c
      dsimp only at h; split at h; swap; cases h; rename_i o2 ho2; split at h; swap; cases h; rename_i lb hflb
      split at h; swap; cases h; rename_i hrv2; cases h
      have hrv1 : o1.rv = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho1c; exact ho1c.1.1.1.1.2
      have hrv2' : o2.rv = false := by simpa using hrv2
      have hPre := chkListN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ preCert
        (fun hu => hVF (by simp [StN.usesValueCall, hu]))
        (fun hu => let hs := hSE (by simp [StN.usesSafeERC20, hu]); ⟨hs.memLim, hs.ret256, hs.code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm (by simp [StN.signedErrors, hnm]))) (hrv1 ▸ modeOK_callee []) ho1
      have hRest := chkListN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ restCert
        (fun hu => hVF (by simp [StN.usesValueCall, hu]))
        (fun hu => let hs := hSE (by simp [StN.usesSafeERC20, hu]); ⟨hs.memLim, hs.ret256, hs.code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm (by simp [StN.signedErrors, hnm]))) (hrv2' ▸ modeOK_callee []) ho2
      exact chkStN_memCallProd_step hX hmp has hG hfh hret hgb hsp hc ho1c hflb hrv2 hPre hRest rfl
  | .callRet2 m0 k0 m1 k1 srcs noAliasC fuel body, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      unfold chkStN at h; split at h; swap; cases h; rename_i isCap t0 t1 g args hmc
      split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h; rename_i b0 b1 hret
      dsimp only at h; split at h; swap; cases h; rename_i hc
      split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hnl; cases h
      have hb := chkStN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body
        hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm hnm)) (modeOK_callee _ _) ho1
      exact chkStN_callRet2_ok hX hmc has hG hret hc hnl hb rfl
  | .callRet1N m0 k0 srcs noAliasC fuel body, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      unfold chkStN at h; split at h; swap; cases h; rename_i isCap t0 g args hmc
      split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h; rename_i b0 hret
      dsimp only at h; split at h; swap; cases h; rename_i hc
      split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hnl; cases h
      have hb := chkStN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body
        hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm hnm)) (modeOK_callee _ _) ho1
      exact chkStN_callRet1N_ok hX hmc has hG hret hc hnl hb rfl
  | .callVoidN srcs noAliasC fuel body, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      unfold chkStN at h; split at h; swap; cases h; rename_i isCap g args hmc
      split at h; swap; cases h; rename_i as G has hG; dsimp only at h
      split at h; swap; cases h; rename_i hc
      split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      have hb := chkStN_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body
        hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩)
        (fun nm hnm => errorAgreesInt_chk (hEI nm hnm)) (hrv' ▸ modeOK_callee []) ho1
      exact chkStN_callVoidN_ok hX hmc has hG hc hrv hb rfl
  | .intDeclEmpty, _, _, _, _, _, _, _, _, _, _, _, _, _, h => chkStN_intOps_ok.1 h
  | .intDeclAlias, _, _, _, _, _, _, _, _, _, _, _, _, _, h => chkStN_intOps_ok.2.1 h
  | .intAssignAlias, _, _, _, _, _, _, _, _, _, _, _, _, _, h => chkStN_intOps_ok.2.2 h
  | .signedToInt N errName, _, _, _, _, _, _, _, _, _, _, _, hEI, _, h =>
      chkStN_signedToInt_ok hX (hEI errName List.mem_cons_self) h
  | .signedDelta U N errName, _, _, _, _, _, _, _, _, _, _, _, hEI, _, h =>
      chkStN_signedDelta_ok hX (hEI errName List.mem_cons_self) h
  | .extCallVoidInt2 _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => chkStN_extCallVoidInt2_ok E h
  | .callVoidInt2 _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => chkStN_callVoidInt2_ok hX E h
  | .block b, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, hmd, h => by
      cases cs with
      | block css =>
          simp only [chkStN] at h
          obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
          exact stmtOKN_block hmd (chkListN_sound (Adv0 := Adv0) (gas := gas) hX E b hVF hSE hEI hmd ho1)
      | _ => simp [chkStN] at h
  | .captureVoid body, S, M, I, cap, sv, md, ms, cs, o, hVF, hSE, hEI, _, h => by
      cases cs with
      | captureReturn outs inner =>
          simp only [chkStN] at h; split at h; swap; cases h; rename_i hd
          split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hrv; cases h
          have hrv' : o1.rv = false := by simpa using hrv
          have hb := chkStN_sound (Adv0 := Adv0) (gas := gas) hX E body hVF hSE hEI (hrv' ▸ modeOK_callee []) ho1
          rw [hrv'] at hb; exact stmtOKN_captureVoid hb (List.isEmpty_iff.mp hd)
      | _ => simp [chkStN] at h

/-- **Soundness of the v8 list checker.** -/
theorem chkListN_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCN) {S : DScope} {M : List MemLinkSpec} {I : List IntLink} {cap : Nat} {sv : List String}
      {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : List CStmt} {o : OutN},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) →
      (∀ name ∈ c.signedErrors, ErrorAgreesInt X name) →
      ModeOK md o.rv →
      chkListN st A noAlias S M I cap sv md c ms cs = some o →
      StmtListOKN X Adv0 gas ans o.keepE cap o.cap noAlias sv S M I o.S o.M o.I o.ft o.rv md ms cs
  | .nil, _, _, _, _, _, _, [], [], _, _, _, _, _, h => by simp only [chkListN] at h; cases h; exact stmtListOKN_nil
  | .nil, _, _, _, _, _, _, _ :: _, _, _, _, _, _, _, h
  | .nil, _, _, _, _, _, _, [], _ :: _, _, _, _, _, _, h => by simp [chkListN] at h
  | .item n y t, S, M, I, cap, sv, md, ms, c :: cs, o, hVF, hSE, hEI, hmd, h => by
      simp only [chkListN] at h; split at h; swap; cases h; split at h; swap; cases h; rename_i o1 ho1
      split at h; swap; cases h; rename_i hok; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkStN_sound (Adv0 := Adv0) (gas := gas) hX E y
        (fun hu => hVF (by simp [LCN.usesValueCall, hu])) (fun hu => hSE (by simp [LCN.usesSafeERC20, hu]))
        (fun nm hnm => hEI nm (by simp [LCN.signedErrors, hnm])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListN_sound (Adv0 := Adv0) (gas := gas) hX E t
        (fun hu => hVF (by simp [LCN.usesValueCall, hu])) (fun hu => hSE (by simp [LCN.usesSafeERC20, hu]))
        (fun nm hnm => hEI nm (by simp [LCN.signedErrors, hnm])) hmd h
      rw [← List.take_append_drop n ms]; exact stmtListOKN_cons h1 h2
  | .item _ _ _, _, _, _, _, _, _, _, [], _, _, _, _, _, h => by simp [chkListN] at h
  | .last y, S, M, I, cap, sv, md, ms, [c], o, hVF, hSE, hEI, hmd, h => by
      simp only [chkListN] at h
      have h1 := chkStN_sound (Adv0 := Adv0) (gas := gas) hX E y hVF hSE hEI hmd h
      intro d0 d rt hRN; obtain ⟨r, hev, hOM, hI'⟩ := h1 d0 d rt hRN
      refine ⟨r, ?_, ?_, hI'⟩
      · cases r with
        | normal rt' => exact stmtListEvalsA_cons_normal hev (stmtListEvalsA_nil _ _ _ _)
        | reverted _ _ | returned _ _ | broke _ | continued _ | selfdestructed _ =>
            exact stmtListEvalsA_cons_abrupt hev (by intro _ h; cases h)
      · simpa only [declsOfListM, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hOM
  | .last _, _, _, _, _, _, _, _, [], _, _, _, _, _, h
  | .last _, _, _, _, _, _, _, _, _ :: _ :: _, _, _, _, _, _, h => by simp [chkListN] at h
end

/-- **Top-level bridge from `chkStN` to `StmtOKAE`** when `M = []`, `I = []`, and `declsOfM cs = declsOf cs`. -/
theorem chkStN_sound_AE {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (y : StN) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutN}
    (hVF : y.usesValueCall = true → ValueCallFaithful X.ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env X.ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt X name)
    (hmd : ModeOK md o.rv) (hD : declsOfM cs = declsOf cs)
    (h : chkStN st A noAlias S [] [] cap sv md y ms cs = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs :=
  (chkStN_sound (Adv0 := Adv0) (gas := gas) hX E y hVF hSE hEI hmd h).toStmtOKAE hD

end VscExt
