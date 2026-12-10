import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.Bytes.GenMod
import VeritySolidCore.Direct.D15b.Cert2

/-!
# D15b: Fast Certificate Generator (`Gen2`)

Deterministic, low-backtracking certificate generator targeting `DFnCert2`, `DFnCertA2`, and
`StructViewCert`. Delegates existing statement/expression patterns directly to
`VeritySolidCore.Direct.Gen`, and adds D15b rules (`callMany`, `shortAnd`, `iteAssign`,
`tailCallForward`, `iteNotCall`, `itePost`, and static struct views).
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

/-- Infer `ArgSrc` list for `args` against `params` in scope `S`. -/
private def inferArgSrcs (S : DScope) : List String → List BindingDecl → Option (List ArgSrc)
  | [], [] => some []
  | a :: as, p :: ps => do
      let src ←
        if p.isStorageRef then
          (S.ptrs.find? (·.c == a)).map ArgSrc.ptr
        else
          ((S.locals.find? (·.c == a)).map ArgSrc.loc).orElse fun _ =>
            (S.envs.find? (·.1 == a)).map fun e => ArgSrc.env e.2
      let rest ← inferArgSrcs S as ps
      some (src :: rest)
  | _, _ => none

/-- Check if `ms` starts with a `getter` / `mlet` / `dlet` step handled by `LC` (no blind backtracking). -/
private def tryBaseListStep (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (ss : List CStmt) : Option (LC × Nat × Nat × DScope) :=
  match getterScope st S ms ss with
  | some (raw, _, _, _) =>
      match chkList st A S md (.getter raw .nil) (ms.take 1) (ss.take 3) with
      | some o => if o.ft && !o.rv then some (.getter raw .nil, 1, 3, o.S) else none
      | none => none
  | none =>
      match ms.head?, ss.head? with
      | some (.letVar t e), some s0 =>
          let isDeadInit := match s0 with
            | .memoryVarDecl _ _ _ | .storageAliasAssignSlot _ _ _ | .storageAliasFromPath _ _ _ =>
                MV.lit? e == some 0
            | _ => false
          if isDeadInit then
            match chkList st A S md (.dlet .nil) (ms.take 1) [] with
            | some o => if o.ft && !o.rv then some (.dlet .nil, 1, 0, o.S) else none
            | none => none
          else
            let readBase (e : MExpr) : Option String :=
              (MV.read? e).orElse fun _ =>
                match e with
                | .bitAnd inner (.literal _) => MV.read? inner
                | _ => none
            let locCands := S.locals.filterMap fun l =>
              if readBase e == some l.m then some l.c else none
            let envCands := if MV.lit? e == some 0 then
                S.envs.filterMap fun p => if p.1 == t then some p.1 else none
              else []
            (envCands ++ locCands).findSome? fun x => do
              let c ← genExpr 16 st A S [] e (.var x)
              let o ← chkList st A S md (.mlet x c .nil) (ms.take 1) []
              if o.ft && !o.rv then some (.mlet x c .nil, 1, 0, o.S) else none
      | _, _ => none

/-- Find a narrow `castOp _ w _` width assigned to `v` in `cs`. -/
private def assignCastWidth (v : String) : CStmt → Option Nat
  | .assign (.var v') (.castOp _ w _) => if v == v' && w < 256 then some w else none
  | .block ss | .unchecked (.block ss) | .captureReturn _ (.block ss) =>
      ss.foldl (fun acc s => acc.orElse fun _ => assignCastWidth v s) none
  | .ifElse _ t f => (assignCastWidth v t).orElse fun _ => assignCastWidth v f
  | _ => none

/-- Infer return bindings `(t, m, bits)` for a `k`-return internal call from `G.returns` and `ms`. -/
private def inferCallManyRets (ts : List String) (G : InternalFunction) (ms : List MStmt) :
    Option (List (String × String × Nat)) :=
  let k := ts.length
  if k == 0 || G.returns.length != k then none else
  let retBits (idx : Nat) (b : BindingDecl) : Nat :=
    if isBoolTy b.ty then 1
    else (assignCastWidth s!"_sol_return_item_eval{idx}" G.body).getD 256
  let retNames := G.returns.map (·.name)
  let headZeroLets : List String := (ms.take k).filterMap fun
    | .letVar v (.literal 0) => some v
    | _ => none
  if headZeroLets.length == k &&
      (headZeroLets.zip retNames).all (fun (v, r) => v == r || v.startsWith (r ++ "_")) then
    some ((List.range k).zip ((ts.zip headZeroLets).zip G.returns) |>.map fun (idx, (t, m), b) =>
      (t, m, retBits idx b))
  else
  let msLetVars := ms.filterMap fun | .letVar v _ => some v | _ => none
  if retNames.all (msLetVars.contains ·) then
    some ((List.range k).zip (ts.zip G.returns) |>.map fun (idx, t, b) =>
      (t, b.name, retBits idx b))
  else
    let tailNames : List String := (ms.reverse.take k).reverse.filterMap fun
      | .letVar v _ | .assignVar v _ => some v
      | _ => none
    if tailNames.length == k then
      some ((List.range k).zip ((ts.zip tailNames).zip G.returns) |>.map fun (idx, (t, m), b) =>
        (t, m, retBits idx b))
    else none

/-- Collect narrow return cast widths `< 256` appearing in `returnValues` of `cs`. -/
private def retCastWidths : CStmt → List Nat
  | .returnValues [.castOp _ w _] => if w < 256 then [w] else []
  | .block ss | .unchecked (.block ss) | .captureReturn _ (.block ss) =>
      ss.foldl (fun acc s => acc ++ retCastWidths s) []
  | .ifElse _ t f => retCastWidths t ++ retCastWidths f
  | _ => []

/-- Candidate return bit-widths to try for a 1-return callee `bDecl` with body `body`. -/
private def inferRetBits (bDecl : BindingDecl) (body : CStmt) : List Nat :=
  if isBoolTy bDecl.ty then [1]
  else if tyEqB bDecl.ty .address then [160]
  else match (retCastWidths body).eraseDups with
    | [w] => [w]
    | _ => [256]

/-- Candidate return model variable names for a 1-return callee body `ms`. -/
private def callOneRetCands (ms : List MStmt) : List String :=
  let rec iteInits : List MStmt → List String
    | .letVar v (.literal 0) :: .ite _ _ _ :: rest => v :: iteInits rest
    | _ :: rest => iteInits rest
    | [] => []
  let fromXor := (ms.take 6).filterMap fun
    | .letVar v (.bitXor _ _) => some v
    | _ => none
  let rec afterAssign : List MStmt → List String
    | .assignVar _ _ :: .letVar v1 (.localVar _) :: .letVar v2 (.localVar _) :: rest =>
        v2 :: v1 :: afterAssign rest
    | .assignVar _ _ :: .letVar v (.localVar _) :: rest => v :: afterAssign rest
    | _ :: rest => afterAssign rest
    | [] => []
  let fromRet : List String := match ms.getLast? with
    | some (.returnValues [.localVar v]) => [v]
    | _ => []
  let fromLastAssignSrc : List String := match ms.getLast? with
    | some (.assignVar _ (.localVar v)) => [v]
    | _ => []
  let fromFirstIteCond : List String := match (ms.take 10).findSome? fun
    | .ite (.localVar v) _ _ => some v
    | _ => none with
    | some v => [v]
    | none => []
  let fromLastIte : List String := match ms.getLast? with
    | some (.ite _ mt mf) =>
        (mt.reverse.take 2 ++ mf.reverse.take 2).filterMap fun
          | .assignVar v _ | .letVar v _ => some v
          | _ => none
    | _ => []
  let rec afterIte : List MStmt → List String
    | .ite _ _ _ :: .letVar v (.bitAnd (.localVar _) (.literal _)) :: rest => v :: afterIte rest
    | _ :: rest => afterIte rest
    | [] => []
  let fromStorageRead := (ms.take 12).filterMap fun
    | .letVar v (.bitAnd (.storageArrayElement _ _) (.literal _)) => some v
    | .letVar v (.storageArrayElement _ _) => some v
    | _ => none
  let fromFwd := ms.filterMap fun | .assignVar v _ => some v | _ => none
  let fromRev := ms.reverse.filterMap fun | .letVar v _ | .assignVar v _ => some v | _ => none
  (fromRet ++ fromLastAssignSrc ++ fromFirstIteCond ++ fromLastIte.take 1 ++
    (afterIte (ms.take 16)).take 2 ++ fromXor.reverse.take 1 ++ (afterAssign (ms.take 16)).take 2 ++
    iteInits ms ++ fromFwd.take 2 ++ fromRev.take 2 ++ fromStorageRead.take 2).eraseDups.take 8

/-- Find the index of a local in `S.locals` whose model name is `src`. -/
private def findLocalIdx (S : DScope) (src : String) : Option Nat :=
  S.locals.findIdx? (·.m == src)

/-- Split `pre` into `(n, nd)` where the last `nd` statements of `pre` satisfy `deadLetsB`. -/
private def splitDeadTail (pre : List MStmt) : Nat × Nat :=
  let nd := (pre.reverse.takeWhile fun s => (deadLet? s).isSome).length
  (pre.length - nd, nd)

/-- Find the `reqNotCall` guard split `(nGuard, mPos)` in `afterSetup`. -/
private def findReqNotCallGuard (afterSetup : List MStmt) : Option (Nat × String) :=
  (List.range afterSetup.length).findSome? fun nG =>
    match afterSetup.drop nG with
    | .letVar mNeg (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) ::
      .requireError (.localVar mNeg') _ [] :: _ =>
        if mNeg == mNeg' then some (nG, mPos) else none
    | _ => none

/-- Find the `assignNotCall` guard split `(nGuard, mdst, mPos)` in `afterSetup`. -/
private def findAssignNotCallGuard (afterSetup : List MStmt) : Option (Nat × String × String) :=
  (List.range afterSetup.length).findSome? fun nG =>
    match afterSetup.drop nG with
    | .assignVar mdst (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) :: _ =>
        some (nG, mdst, mPos)
    | _ => none

/-- Find the `iteNotCall` guard split `(nGuard, nDead, mPos)` in `afterSetup`. -/
private def findIteNotCallGuard (afterSetup : List MStmt) : Option (Nat × Nat × String) :=
  let rec go (i : Nat) : List MStmt → Option (Nat × Nat × String)
    | [] => none
    | s :: rest =>
        match s with
        | .letVar cVar (.logicalNot (.logicalNot (.eq (.localVar mPos) (.literal 0)))) =>
            let nDead := (rest.takeWhile fun s => (deadLet? s).isSome).length
            match rest.drop nDead with
            | .ite (.localVar cVar') _ _ :: _ =>
                if cVar == cVar' then some (i, nDead, mPos) else go (i + 1) rest
            | _ => go (i + 1) rest
        | _ => go (i + 1) rest
  go 0 afterSetup

/-- Find `shortAnd` split index `nPre` in `ms`. -/
private def findShortAndSplit (ms : List MStmt) : Option Nat :=
  let rec go (i : Nat) : List MStmt → Option Nat
    | [] => none
    | s :: rest =>
        match s, rest with
        | .letVar m1 _, .letVar _ (.localVar m1') :: .ite (.localVar m1'') _ [] :: _ =>
            if m1 == m1' && m1 == m1'' then some i else go (i + 1) rest
        | _, _ => go (i + 1) rest
  go 0 ms

/-- Find `shortOr` split index `nPre` in `ms`. -/
private def findShortOrSplit (ms : List MStmt) : Option Nat :=
  let rec go (i : Nat) : List MStmt → Option Nat
    | [] => none
    | s :: rest =>
        match s, rest with
        | .letVar _ e1, .ite e1' [] _ :: _ =>
            if MV.mexprEq e1' e1 then some i else go (i + 1) rest
        | _, _ => go (i + 1) rest
  go 0 ms

/-- Find `iteAssign` split index `nPre` in `ms`. -/
private def findIteAssignSplit (ms : List MStmt) : Option Nat :=
  let rec go (i : Nat) : List MStmt → Option Nat
    | [] => none
    | .letVar _ (.literal 0) :: .ite _ _ _ :: _ => some i
    | _ :: rest => go (i + 1) rest
  go 0 ms

/-- Count leading `uintCleanup 256` wrappers on a Core expression. -/
private def countCleanup256 : CExpr → Nat × CExpr
  | .castOp .uintCleanup 256 ce' =>
      let (k, inner) := countCleanup256 ce'
      (k + 1, inner)
  | ce => (0, ce)

/-- Try `StC2.declCheckedSub` on `varDecl ty cv (some ce)`. -/
private def tryDeclCheckedSub (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) := do
  let .varDecl _ _ (some ce) := cs | none
  let (k, inner) := countCleanup256 ce
  let (op, ca, cb) ← CV.binary? inner
  ensure (isSub op && st.checked)
  let maxN := min ms.length 12
  (List.range maxN).findSome? fun idx => do
    let n := idx + 1
    ensure (decide (3 ≤ n))
    let msN := ms.take n
    match msN.reverse with
    | .letVar _ (.localVar t) :: revPre => do
        let pre := revPre.reverse
        let (el, er) ← unCheckedSubTail2 t (pre.drop (pre.length - 2))
        let body := pre.take (pre.length - 2)
        (List.range (body.length + 1)).findSome? fun nl => do
          let cl ← genExpr 20 st A S (body.take nl) el ca
          let cr ← genExpr 20 st A S (body.drop nl) er cb
          let c := StC2.declCheckedSub nl k cl cr
          let o ← chkStmt2 st A S md c msN cs
          some (c, n, o)
    | _ => none

/-- Try `StC2.boolToUint` on `ifElse _ (assign cu 1) (assign cu 0)`. -/
private def tryBoolToUint (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) := do
  match ms.head? with
  | some (.letVar _ (.logicalNot (.logicalNot (.localVar mb)))) => do
      let i ← findLocalIdx S mb
      let c := StC2.boolToUint i
      let o ← chkStmt2 st A S md c (ms.take 1) cs
      some (c, 1, o)
  | _ => none

/-- Try `StC2.branchlessTernary` on `Math.ternary`'s `unchecked` body. -/
private def tryBranchlessTernary (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) := do
  match ms.take 4 with
  | [.letVar _ (.bitXor (.localVar ma) (.localVar mb)),
     .letVar _ (.logicalNot (.logicalNot (.localVar mc))),
     .letVar _ (.mul (.localVar _) (.localVar _)),
     .letVar _ (.bitXor (.localVar _) (.localVar _))] => do
      let ia ← findLocalIdx S ma
      let ib ← findLocalIdx S mb
      let ic ← findLocalIdx S mc
      let c := StC2.branchlessTernary ia ib ic
      let o ← chkStmt2 st A S md c (ms.take 4) cs
      some (c, 4, o)
  | _ => none

/-- Try `StC2.compoundLocal` on checked local `cx += rhs` / `cx -= rhs`. -/
private def tryCompoundLocal (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) := do
  let (isSub, cx, rhs) ← unCompoundLocalCore? cs
  let i ← S.locals.findIdx? fun l => l.c == cx && !l.fb32
  let l ← S.locals[i]?
  let maxN := min ms.length 10
  (List.range maxN).findSome? fun k => do
    let n := k + 3
    if n > ms.length then none else
    let msN := ms.take n
    let pre := msN.take k
    let (_, er) ← unCompoundLocalTail? isSub l.m (msN.drop k)
    let cr ← genExpr 20 st A S pre er rhs
    let c := StC2.compoundLocal isSub i cr
    let o ← chkStmt2 st A S md c msN cs
    some (c, n, o)

/-- Unwrap nested `castOp` layers to recover an underlying variable name. -/
private def unwrapCastVar? : CExpr → Option String
  | .var x => some x
  | .castOp _ _ e => unwrapCastVar? e
  | _ => none

set_option maxHeartbeats 400000 in
mutual
/-- Generate an extended statement certificate `StC2`, returning `(cert, consumedModelStmts, out)`. -/
def genStmt2 (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match cs with
      | .block ss =>
          match genList2 fuel st A S md ms ss with
          | some (lc, n, _) =>
              let c := StC2.block lc
              (chkStmt2 st A S md c (ms.take n) cs).map fun o => (c, n, o)
          | none => none
      | .captureReturn [] (.block ss) =>
          match genList2 fuel st A S (.callee []) ms ss with
          | some (lc, n, _) =>
              let c := StC2.captureRet lc
              (chkStmt2 st A S md c (ms.take n) cs).map fun o => (c, n, o)
          | none => none
      | .captureReturn [_] (.block ss) =>
          let tryCR1 : Option (StC2 × Nat × SOut) := do
            let last ← ss.getLast?
            let ces ← CV.returnValues? last
            match ces with
            | [cexpr] => do
                let (pref, n1, o1) ← genList2 fuel st A S (.callee []) ms ss.dropLast
                ensure (o1.ft && !o1.rv)
                let rem := ms.drop n1
                let cands : List String :=
                  (rem.reverse.filterMap fun | .letVar v _ | .assignVar v _ => some v | _ => none) ++
                  (match unwrapCastVar? cexpr with
                   | some x => o1.S.locals.filterMap (fun l => if l.c == x then some l.m else none)
                   | none => [])
                cands.findSome? fun mret => do
                  let ce ← genExpr 24 st A o1.S rem (.localVar mret) cexpr
                  let c := StC2.captureRet1 n1 mret pref ce
                  let o ← chkStmt2 st A S md c ms cs
                  some (c, ms.length, o)
            | _ => none
          tryCR1.orElse fun _ =>
            match genList2 fuel st A S (.callee []) ms ss with
            | some (lc, n, _) =>
                let c := StC2.captureRetPass lc
                (chkStmt2 st A S md c (ms.take n) cs).map fun o => (c, n, o)
            | none => none
      | .unchecked (.block ss) =>
          (tryBranchlessTernary st A S md ms cs).orElse fun _ =>
            match genList2 fuel { st with checked := false } A S md ms ss with
            | some (lc, n, _) =>
                let c := StC2.unchecked lc
                (chkStmt2 st A S md c (ms.take n) cs).map fun o => (c, n, o)
            | none => none
      | .returnValues ces =>
          match md with
          | .callee cr =>
              if ces.length == cr.length && !cr.isEmpty then
                let tryAssign : Option (StC2 × Nat × SOut) := do
                  let msK := ms.take cr.length
                  let ps ← extractAssignRetPairs msK cr ces
                  let ecs ← ps.mapM fun p => genExpr 24 st A S [] p.2.2.1 p.2.2.2
                  let c := StC2.retCalleeManyAssign ecs
                  let o ← chkStmt2 st A S md c msK cs
                  some (c, cr.length, o)
                let tryDirect : Option (StC2 × Nat × SOut) := do
                  let ecs ← (cr.zip ces).mapM fun (p : (MExpr × Nat) × CExpr) =>
                    genExpr 24 st A S [] p.1.1 p.2
                  let c := StC2.retCalleeMany ecs
                  let o ← chkStmt2 st A S md c [] cs
                  some (c, 0, o)
                let tryLet : Option (StC2 × Nat × SOut) :=
                  match cr, ces with
                  | [(.localVar r, _)], [ce] => do
                      let idx ← ms.findIdx? fun | .letVar r' _ => r' == r | _ => false
                      match ms[idx]? with
                      | some (.letVar _ e) => do
                          let ec ← genExpr 24 st A S (ms.take idx) e ce
                          let c := StC2.retCalleeLet ec
                          let n := idx + 1
                          let o ← chkStmt2 st A S md c (ms.take n) cs
                          some (c, n, o)
                      | _ => none
                  | _, _ => none
                let tryRet1 : Option (StC2 × Nat × SOut) :=
                  match cr, ces with
                  | [(me, _)], [ce] => do
                      let ec ← genExpr 24 st A S ms me ce
                      let c := StC2.base (.retCallee ec)
                      let o ← chkStmt2 st A S md c ms cs
                      some (c, ms.length, o)
                  | _, _ => none
                let tryMulN : Option (StC2 × Nat × SOut) :=
                  match cr, ces with
                  | [(.localVar r, _)], [ce] => do
                      let (n, doubleClean, ca, cb) ← match ce with
                        | .castOp .uintCleanup n (.castOp .uintCleanup n' (.binary .mul ca cb)) =>
                            if n == n' && n < 256 then some (n, true, ca, cb) else none
                        | .castOp .uintCleanup n (.binary .mul ca cb) =>
                            if n < 256 then some (n, false, ca, cb) else none
                        | _ => none
                      let idx ← ms.findIdx? fun | .letVar r' (.localVar _) => r' == r | _ => false
                      let msN := ms.take (idx + 1)
                      let pre := msN.dropLast
                      ensure (pre.length ≥ 2)
                      let (_, el, er) ← unMulNTail? n (pre.drop (pre.length - 2))
                      let preOps := pre.take (pre.length - 2)
                      (List.range (preOps.length + 1)).findSome? fun nl => do
                        let cl ← genExpr 24 st A S (preOps.take nl) el ca
                        let cr ← genExpr 24 st A S (preOps.drop nl) er cb
                        let c := StC2.retCalleeMulN n nl doubleClean cl cr
                        let o ← chkStmt2 st A S md c msN cs
                        some (c, idx + 1, o)
                  | _, _ => none
                tryAssign.orElse fun _ => tryDirect.orElse fun _ => tryLet.orElse fun _ =>
                  tryMulN.orElse fun _ => tryRet1.orElse fun _ => tryBaseStmt 24 st A S md ms cs
              else tryBaseStmt 24 st A S md ms cs
          | _ => tryBaseStmt 24 st A S md ms cs
      | .ifElse (.word 1) t f =>
          let tryConstTrue : Option (StC2 × Nat × SOut) := do
            ensure (declsOf f).isEmpty
            let (b, n, _) ← genStmt2 fuel st A S md ms t
            let c := StC2.constIfTrue b
            let o ← chkStmt2 st A S md c (ms.take n) cs
            some (c, n, o)
          tryConstTrue.orElse fun _ => tryBaseStmt 24 st A S md ms cs
      | .ifElse (.unary .logicalNot ccond) t f =>
          let tryNot : Option (StC2 × Nat × SOut) := do
            let idx ← ms.findIdx? fun m => (MSV.ite? m).isSome
            let pre := ms.take idx
            let last ← ms[idx]?
            let (ec, mt, mf) ← MSV.ite? last
            let ce ← genExpr 24 st A S pre ec ccond
            let (ct, _, _) ← genStmt2 fuel st A S md mf t
            let (cf, _, _) ← genStmt2 fuel st A S md mt f
            let c := StC2.ifElseNot ce ct cf
            let n := idx + 1
            let o ← chkStmt2 st A S md c (ms.take n) cs
            some (c, n, o)
          tryNot.orElse fun _ => none
      | .ifElse ccond t f =>
          (tryBoolToUint st A S md ms cs).orElse fun _ =>
          let tryIte : Option (StC2 × Nat × SOut) := do
            let idx ← ms.findIdx? fun m => (MSV.ite? m).isSome
            let pre := ms.take idx
            let last ← ms[idx]?
            let (ec, mt, mf) ← MSV.ite? last
            let ce ← genExpr 24 st A S pre ec ccond
            let (ct, _, _) ← genStmt2 fuel st A S md mt t
            let (cf, _, _) ← genStmt2 fuel st A S md mf f
            let c := StC2.ifElse ce ct cf
            let n := idx + 1
            let o ← chkStmt2 st A S md c (ms.take n) cs
            some (c, n, o)
          tryIte.orElse fun _ =>
            match ms with
            | .ite ec mt mf :: mpost => do
                let ce ← genExpr 24 st A S [] ec ccond
                let (ct, _, _) ← genStmt2 fuel st A S md (mt ++ mpost) t
                let (cf, _, _) ← genStmt2 fuel st A S md (mf ++ mpost) f
                let c := StC2.itePost ce ct cf
                let o ← chkStmt2 st A S md c ms cs
                some (c, ms.length, o)
            | _ => none
      | .captureReturn ts (.internalCall ts' g args) =>
          if ts != ts' then none else
          let tryCall : Option (StC2 × Nat × SOut) := do
            let as ← exprVarNames? args
            let G ← st.table.lookup? g
            if G.returns.any (·.isStorageRef) then
              tryBaseStmt 24 st A S md ms cs
            else do
              let srcs ← inferArgSrcs S as G.params
              let baseAttempt :=
                if ts.length ≤ 2 then
                  match tryBaseStmt 16 st A S md (ms.take 12) cs with
                  | some (c, n, o) =>
                      let ateShortOr := match ms[n - 1]?, (ms.drop n).head? with
                        | some (.letVar _ (.localVar v1)), some (.ite (.localVar v2) [] _) => v1 == v2
                        | _, _ => false
                      let ateDeadLet := match ms[n - 1]? with
                        | some (.letVar v _) => n > 0 && !o.S.mnames.contains v
                        | _ => false
                      if ateShortOr then none
                      else if ateDeadLet then tryBaseStmt 16 st A S md (ms.take (n - 1)) cs
                      else some (c, n, o)
                  | none => none
                else none
              baseAttempt.orElse fun _ =>
                match ts, G.returns with
                | [], [] => do
                    let stC := { st with checked := true }
                    let SG := calleeScope G.params srcs S.fmp S.smallArr S.consts
                    let (b, n, _) ← genStmt2 fuel stC A SG (.callee []) ms G.body
                    let c := StC2.callVoid g srcs b
                    let o ← chkStmt2 st A S md c (ms.take n) cs
                    some (c, n, o)
                | [_], [bDecl] =>
                    let stC := { st with checked := true }
                    let isNamed := !bDecl.name.isEmpty && !bDecl.name.startsWith "_ret"
                    if isNamed then do
                      let SG := { calleeScopeN G.params srcs bDecl.name with smallArr := S.smallArr }
                      let (b, n, ob) ← genStmt2 fuel stC A SG (.callee []) ms G.body
                      let lk ← ob.S.locals.find? fun l => l.c == bDecl.name && !l.fb32
                      let c := StC2.callNamed g srcs lk.m lk.bits b
                      let o ← chkStmt2 st A S md c (ms.take n) cs
                      some (c, n, o)
                    else do
                      let SG := calleeScope G.params srcs none S.smallArr S.consts
                      let rks := inferRetBits bDecl G.body
                      (callOneRetCands ms).take 8 |>.findSome? fun mVar =>
                        rks.findSome? fun rk => do
                          let (b, n, _) ← genStmt2 fuel stC A SG (.callee [(.localVar mVar, rk)]) ms G.body
                          let c := StC2.callOne g srcs mVar rk b
                          let o ← chkStmt2 st A S md c (ms.take n) cs
                          some (c, n, o)
                | _, _ => do
                    let stC := { st with checked := true }
                    let rets ← inferCallManyRets ts G ms
                    let SG := calleeScopeMany G.params srcs G.returns S.smallArr S.consts
                    let cr := rets.map fun p => (Compiler.CompilationModel.Expr.localVar p.2.1, p.2.2)
                    let (b, n, ob) ← genStmt2 fuel stC A SG (.callee cr) ms G.body
                    let c := if ob.ft then StC2.callManyNamed g srcs rets b else StC2.callMany g srcs rets b
                    let o ← chkStmt2 st A S md c (ms.take n) cs
                    some (c, n, o)
          tryCall
      | .varDecl _ cv (some eInit) =>
          let trySameDecl : Option (StC2 × Nat × SOut) :=
            match ms, eInit with
            | .letVar mv me :: _, .castOp .uintCast _ (.word 0)
            | .letVar mv me :: _, .castOp .uintCast _ (.castOp .uintCast _ (.var _)) =>
                if mv == cv then do
                  let ce ← genExpr 20 st A S [] me eInit
                  let c := StC2.base (.declBind ce)
                  let o ← chkStmt2 st A S md c (ms.take 1) cs
                  some (c, 1, o)
                else none
            | _, _ => none
          let tryZero := match eInit with
            | .var _ | .castOp .uintCleanup _ (.var _) => tryBaseStmt 24 st A S md [] cs
            | _ => none
          trySameDecl.orElse fun _ => tryZero.orElse fun _ =>
            (tryBaseStmt 24 st A S md ms cs).orElse fun _ => tryDeclCheckedSub st A S md ms cs
      | .exprStmt (.assignment (some _) (some (ValueCleanup.uint 256)) (.var _) _) =>
          (tryCompoundLocal st A S md ms cs).orElse fun _ => tryBaseStmt 24 st A S md ms cs
      | .exprStmt (.assignment (some op) (some (ValueCleanup.uint bits)) (.index cb ci) rhs) =>
          let tryPC : Option (StC2 × Nat × SOut) := do
            ensure (decide (0 < bits) && decide (bits < 256) && bits % 8 == 0)
            let isSub ← match op with | .add => some false | .sub => some true | _ => none
            let b := bits / 8
            let idx ← ms.findIdx? fun
              | .ite _ [.panic .arithmeticOverflow] [.assignVar _ _] => true
              | _ => false
            ensure (decide (4 ≤ idx) && decide (idx + 2 < ms.length))
            let nTailStart := idx - 4
            let total := idx + 3
            match (ms.drop nTailStart).take 7 with
            | [_, _, .letVar _ (.bitAnd ev _), _, _, s1, s2] =>
                (List.range (33 - b)).findSome? fun off => do
                  let (_, _, es, _) ← unLaneTail off b s1 s2 .uint256
                  (List.range (nTailStart + 1)).findSome? fun nVal => do
                    let nSlot := nTailStart - nVal
                    let cv ← genExpr 24 st A S (ms.take nVal) ev rhs
                    let csl ← genSlot 24 st A S ((ms.drop nVal).take nSlot) es (.index cb ci)
                    let c := StC2.packedCompound isSub off nVal nSlot cv csl
                    let o ← chkStmt2 st A S md c (ms.take total) cs
                    some (c, total, o)
            | _ => none
          tryPC.orElse fun _ => tryBaseStmt 24 st A S md ms cs
      | .assign (.var _) (.word _) =>
          (tryBaseStmt 24 st A S md ms cs).orElse fun _ =>
            (chkStmt2 st A S md .assignLit [] cs).map fun o => (.assignLit, 0, o)
      | _ => tryBaseStmt 24 st A S md ms cs

/-- Delegate a single statement to existing `VeritySolidCore.Direct.genStmt`. -/
def tryBaseStmt (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : CStmt) : Option (StC2 × Nat × SOut) := do
  let gm : GMode := match md with
    | .entry rs => .entry rs
    | .callee [] => .calleeVoid
    | .callee [(_, k)] => .calleeOne k
    | .callee [(_, k1), (_, k2)] => .calleeTwo k1 k2
    | .callee _ => .calleeVoid
    | .calleePtr r _ _ => .calleePtr r
  let (h, n, _) ← genStmt (min fuel 40) st A S gm ms cs
  let o ← chkStmt st A S md h (ms.take n) cs
  some (.base h, n, o)

/-- Generate an extended statement-list certificate `LC2`, returning `(cert, consumedModelStmts, out)`. -/
def genList2 (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : List CStmt) : Option (LC2 × Nat × SOut) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match cs with
      | [] => some (.nil, 0, ⟨true, false, S⟩)
      | .skip :: cs' => do
          let (rest, n, o) ← genList2 fuel st A S md ms cs'
          some (.skip rest, n, o)
      | [.varDecl ty h none, .block blk, .returnValues [retE]] =>
          let tryTail : Option (LC2 × Nat × SOut) := do
            let (h', _) ← unRetVarOrClean256? retE
            ensure (h == h' && isWordOrBoolTy ty)
            match blk.reverse with
            | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g args) :: revSetup => do
                ensure (h == h'' && r' == r'' && r' == r''' && r' != h)
                let setupCs := revSetup.reverse
                let as ← exprVarNames? args
                let S0 := (S.dropC h).addEnv (h, .lit 0)
                let (setupLC, nSetup, oS) ← genList2 fuel st A S0 md ms setupCs
                ensure (oS.ft && !oS.rv)
                let G ← st.table.lookup? g
                let srcs ← inferArgSrcs oS.S as G.params
                let SG := calleeScope G.params srcs none oS.S.smallArr oS.S.consts
                let (b, nG, _) ← genStmt2 fuel st A SG md (ms.drop nSetup) G.body
                let c := LC2.tailCallForward g srcs nSetup setupLC b
                let total := nSetup + nG
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          tryTail.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl .bool h none :: .block blk :: .ifElse (.unary .logicalNot (.var h')) cthen celse :: crest =>
          let tryInc : Option (LC2 × Nat × SOut) := do
            ensure (h == h')
            match blk.reverse with
            | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g args) :: revSetup => do
                ensure (h == h'' && r' == r'' && r' == r''' && r' != h)
                let setupCs := revSetup.reverse
                let as ← exprVarNames? args
                let S0 := (S.dropC h).addEnv (h, .lit 0)
                let (setupLC, nSetup, oS) ← genList2 fuel st A S0 (.callee []) ms setupCs
                ensure (oS.ft && !oS.rv)
                let afterSetup := ms.drop nSetup
                let (nGuard, nDead, mPos) ← findIteNotCallGuard afterSetup
                let msG := afterSetup.take nGuard
                match afterSetup.drop nGuard with
                | _ :: tail0 =>
                  match tail0.drop nDead with
                  | .ite _ mt me :: mrest => do
                      let G ← st.table.lookup? g
                      let srcs ← inferArgSrcs oS.S as G.params
                      let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
                      let SG := calleeScope G.params srcs none oS.S.smallArr oS.S.consts
                      let (gb, nG, oG) ← genStmt2 fuel st A SG guardMd msG G.body
                      ensure (nG == nGuard && !oG.ft && oG.rv)
                      let S1 : DScope := { S.dropC h with fmp := none, smallArr := oG.S.smallArr }
                      let (ct, _, ot) ← genStmt2 fuel st A S1 md mt cthen
                      let (ce, _, oe) ← genStmt2 fuel st A S1 md me celse
                      let oj := joinOut ot oe
                      if !oj.ft then
                        let c := LC2.iteNotCall g srcs nSetup nGuard nDead mPos setupLC gb ct ce .nil
                        let total := nSetup + nGuard + 2 + nDead
                        let o ← chkList2 st A S md c (ms.take total) cs
                        some (c, total, o)
                      else do
                        let (rb, nR, _) ← genList2 fuel st A oj.S md mrest crest
                        let c := LC2.iteNotCall g srcs nSetup nGuard nDead mPos setupLC gb ct ce rb
                        let total := nSetup + nGuard + 2 + nDead + nR
                        let o ← chkList2 st A S md c (ms.take total) cs
                        some (c, total, o)
                  | _ => none
                | _ => none
            | _ => none
          tryInc.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl .bool h none :: .block blk :: .requireCustom (.unary .logicalNot (.var h')) _ [] :: crest =>
          let tryRnc : Option (LC2 × Nat × SOut) := do
            ensure (h == h')
            match blk.reverse with
            | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g args) :: revSetup => do
                ensure (h == h'' && r' == r'' && r' == r''' && r' != h)
                let setupCs := revSetup.reverse
                let as ← exprVarNames? args
                let S0 := (S.dropC h).addEnv (h, .lit 0)
                let (setupLC, nSetup, oS) ← genList2 fuel st A S0 (.callee []) ms setupCs
                ensure (oS.ft && !oS.rv)
                let afterSetup := ms.drop nSetup
                let (nGuard, mPos) ← findReqNotCallGuard afterSetup
                let msG := afterSetup.take nGuard
                let mrest := afterSetup.drop (nGuard + 2)
                let G ← st.table.lookup? g
                let srcs ← inferArgSrcs oS.S as G.params
                let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
                let SG := calleeScope G.params srcs none oS.S.smallArr oS.S.consts
                let (gb, nG, oG) ← genStmt2 fuel st A SG guardMd msG G.body
                ensure (nG == nGuard && !oG.ft && oG.rv)
                let S1 : DScope := { S.dropC h with fmp := none, smallArr := oG.S.smallArr }
                let (rb, nR, _) ← genList2 fuel st A S1 md mrest crest
                let c := LC2.reqNotCall g srcs nSetup nGuard mPos setupLC gb rb
                let total := nSetup + nGuard + 2 + nR
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          tryRnc.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl .bool h none :: .block blk :: .assign (.var dst) (.unary .logicalNot (.var h')) :: crest =>
          let tryAnc : Option (LC2 × Nat × SOut) := do
            ensure (h == h')
            match blk.reverse with
            | .assign (.var h'') (.var r') :: .captureReturn [r''] (.internalCall [r'''] g args) :: revSetup => do
                ensure (h == h'' && r' == r'' && r' == r''' && r' != h)
                let setupCs := revSetup.reverse
                let as ← exprVarNames? args
                let S0 := (S.dropC h).addEnv (h, .lit 0)
                let (setupLC, nSetup, oS) ← genList2 fuel st A S0 (.callee []) ms setupCs
                ensure (oS.ft && !oS.rv)
                let afterSetup := ms.drop nSetup
                let (nGuard, mdst, mPos) ← findAssignNotCallGuard afterSetup
                let msG := afterSetup.take nGuard
                let mrest := afterSetup.drop (nGuard + 1)
                let G ← st.table.lookup? g
                let srcs ← inferArgSrcs oS.S as G.params
                let guardMd := Mode.callee [(.logicalNot (.eq (.localVar mPos) (.literal 0)), 1)]
                let SG := calleeScope G.params srcs none oS.S.smallArr oS.S.consts
                let (gb, nG, oG) ← genStmt2 fuel st A SG guardMd msG G.body
                ensure (nG == nGuard && !oG.ft && oG.rv)
                let S1 : DScope :=
                  ({ S.dropC h with fmp := none, smallArr := oG.S.smallArr }).dropC dst |>.addLocal ⟨mdst, dst, 1, false⟩
                let (rb, nR, _) ← genList2 fuel st A S1 md mrest crest
                let c := LC2.assignNotCall g srcs nSetup nGuard mPos setupLC gb rb
                let total := nSetup + nGuard + 1 + nR
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          tryAnc.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl .bool h (some ce1') :: .ifElse (.var h') cthen .skip :: crest =>
          let trySA : Option (LC2 × Nat × SOut) := do
            ensure (h == h')
            let nPre ← findShortAndSplit ms
            match ms.drop nPre with
            | .letVar _ e1 :: .letVar m2 _ :: .ite _ mt [] :: mrest => do
                let ce1 ← genExpr 24 st A S (ms.take nPre) e1 ce1'
                let S1 := (S.dropC h).addLocal ⟨m2, h, 1, false⟩
                let (ct, _, ot) ← genStmt2 fuel st A S1 md mt cthen
                ensure (ot.ft && !ot.rv)
                let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
                let (rb, nR, _) ← genList2 fuel st A S2 md mrest crest
                let c := LC2.shortAnd nPre ce1 ct rb
                let total := nPre + 3 + nR
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          trySA.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl .bool h (some ce1') :: .ifElse (.unary .logicalNot (.var h')) cthen .skip :: crest =>
          let trySO : Option (LC2 × Nat × SOut) := do
            ensure (h == h')
            let nPre ← findShortOrSplit ms
            match ms.drop nPre with
            | .letVar m2 e1 :: .ite _ [] mt :: mrest => do
                let ce1 ← genExpr 24 st A S (ms.take nPre) e1 ce1'
                let S1 := (S.dropC h).addLocal ⟨m2, h, 1, false⟩
                let (ct, _, ot) ← genStmt2 fuel st A S1 md mt cthen
                ensure (ot.ft && !ot.rv)
                let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
                let (rb, nR, _) ← genList2 fuel st A S2 md mrest crest
                let c := LC2.shortOr nPre ce1 ct rb
                let total := nPre + 2 + nR
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          trySO.orElse fun _ => genList2Step fuel st A S md ms cs
      | .varDecl ty h none :: .ifElse ccond cthen celse :: crest =>
          let tryIA : Option (LC2 × Nat × SOut) := do
            ensure (isWordOrBoolTy ty)
            let nPre ← findIteAssignSplit ms
            match ms.drop nPre with
            | .letVar m (.literal 0) :: .ite cond mt mf :: mrest => do
                let maskBits : Option Nat := match mrest.head? with
                  | some (.letVar _ (.bitAnd (.localVar m') (.literal mask))) =>
                      if m' == m then
                        [8, 16, 24, 32, 48, 64, 96, 104, 128, 160].find? fun w => mask == 2 ^ w - 1
                      else none
                  | _ => none
                let bits := if isBoolTy ty then 1 else maskBits.getD 256
                let ce ← genExpr 24 st A (S.dropC h) (ms.take nPre) cond ccond
                let S1 := (S.dropC h).addLocal ⟨m, h, bits, false⟩
                let (ct, _, ot) ← genStmt2 fuel st A S1 md mt cthen
                let (cf, _, of_) ← genStmt2 fuel st A S1 md mf celse
                ensure (ot.ft && of_.ft && !ot.rv && !of_.rv)
                let S2 : DScope := { S1 with fmp := none, smallArr := S.smallArr }
                let (rb, nR, _) ← genList2 fuel st A S2 md mrest crest
                let c := LC2.iteAssign nPre bits ce ct cf rb
                let total := nPre + 2 + nR
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          tryIA.orElse fun _ => genList2Step fuel st A S md ms cs
      | .ifElse ccond cthen .skip :: crest =>
          let tryEarly : Option (LC2 × Nat × SOut) := do
            let idx ← ms.findIdx? fun | .ite _ _ _ => true | _ => false
            let pre := ms.take idx
            match ms[idx]? with
            | some (.ite ec mt me) => do
                let (n, nd) := splitDeadTail pre
                let ce ← genExpr 24 st A S (pre.take n) ec ccond
                let (ct, _, ot) ← genStmt2 fuel st A S md mt cthen
                ensure (!ot.ft)
                let (rb, _, _) ← genList2 fuel st A S md me crest
                let c := LC2.iteEarly n nd ce ct rb
                let total := idx + 1
                let o ← chkList2 st A S md c (ms.take total) cs
                some (c, total, o)
            | _ => none
          tryEarly.orElse fun _ => genList2Step fuel st A S md ms cs
      | _ => genList2Step fuel st A S md ms cs

/-- Generic single-step progress for `genList2` (handles `mAssign`, `varDecl _ _ none`, `tryBaseListStep`, and `genStmt2`). -/
def genList2Step (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List MStmt) (cs : List CStmt) : Option (LC2 × Nat × SOut) :=
  let doStmt (c : CStmt) (cs' : List CStmt) : Option (LC2 × Nat × SOut) := do
    let (s1, n1, o1) ← genStmt2 fuel st A S md ms c
    if !o1.ft then
      let cert := LC2.cons n1 s1 .nil
      let o ← chkList2 st A S md cert (ms.take n1) cs
      some (cert, n1, o)
    else
      let (rest, n2, _) ← genList2 fuel st A o1.S md (ms.drop n1) cs'
      let cert := LC2.cons n1 s1 rest
      let o ← chkList2 st A S md cert (ms.take (n1 + n2)) cs
      some (cert, n1 + n2, o)
  let doMain : Option (LC2 × Nat × SOut) :=
    match cs with
    | [] => none
    | c :: cs' =>
        match c with
        | .varDecl _ _ none | .assign (.var _) (.var _) => doStmt c cs'
        | _ =>
          let isSameZeroOrCast := match c, ms.head? with
            | .varDecl _ cv (some (.castOp .uintCast _ (.word 0))), some (.letVar mv (.literal 0)) => cv == mv
            | .varDecl _ cv (some (.castOp .uintCast _ (.castOp .uintCast _ (.var _)))), some (.letVar mv (.bitAnd _ _)) => cv == mv
            | _, _ => false
          if isSameZeroOrCast = true then doStmt c cs' else
          (match tryBaseListStep st A S md ms cs with
          | some (lc1, nM, nC, S1) =>
              let ateShortOr := match ms[nM - 1]?, (ms.drop nM).head? with
                | some (.letVar _ (.localVar v1)), some (.ite (.localVar v2) [] _) => v1 == v2
                | _, _ => false
              if ateShortOr = true then doStmt c cs' else
              let tryPre : Option (LC2 × Nat × SOut) := do
                let (rest, n2, _) ← genList2 fuel st A S1 md (ms.drop nM) (cs.drop nC)
                let cert := LC2.prefixBase nM nC lc1 rest
                let o ← chkList2 st A S md cert (ms.take (nM + n2)) cs
                some (cert, nM + n2, o)
              if nC == 0 then tryPre.orElse fun _ => doStmt c cs' else tryPre
          | none => doStmt c cs')
  let tryLoop : Option (LC2 × Nat × SOut) :=
    match ms, cs with
    | .letVar _ (.literal _) :: .forEach mi (.localVar _) mbody :: mrest,
      .block [.varDecl .uint256 ci (some (.word 0)),
        .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var _)) _)
          (.exprStmt (.incDec .add false (some (.uint 256)) (.var _))) cbody] :: crest =>
        let written := (stmtListAssignedVars mbody).filter fun v => S.locals.any fun l => l.m == v && !l.fb32
        let widenCands : List (List (String × Nat)) :=
          if written.isEmpty then [[]]
          else [[], written.map (·, 96), written.map (·, 256)]
        widenCands.findSome? fun widen => do
          let Sinv := widenScope widen S
          let Sbody := (Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩
          let (body, nB, _) ← genStmt2 fuel st A Sbody (.callee []) mbody cbody
          if nB != mbody.length then none else
          let (rest, nR, _) ← genList2 fuel st A Sinv md mrest crest
          let cert := LC2.forEachConst widen body rest
          let o ← chkList2 st A S md cert (ms.take (2 + nR)) cs
          some (cert, 2 + nR, o)
    | .letVar _ (.literal 0) :: .letVar _ (.literal 0) :: .letVar _ (.literal _) ::
      .forEachWhile mi (.localVar _) (.eq (.localVar _) (.literal 0)) mbody ::
      .ite (.eq (.localVar _) (.literal 0)) [.assignVar _ (.literal _)] [] ::
      .assignVar _ (.localVar _) :: _,
      [.block [.varDecl .uint256 ci (some (.word 0)),
         .forLoop .skip (.binary .lt (.castOp .uintCleanup 256 (.var _)) _)
           (.exprStmt (.incDec .add false (some (.uint 256)) (.var _))) (.block cbodyStmts)],
       .returnValues [.word _]] =>
        match mbody.reverse, cbodyStmts.reverse with
        | .ite cond [.assignVar _ (.literal _), .assignVar _ (.literal 1)] [] :: mPreRev,
          .ifElse ccond (.returnValues [.word _]) .skip :: cPreRev =>
            do
              let mAll := mPreRev.reverse; let cPre := cPreRev.reverse
              let Sinv : DScope := { S with fmp := none, consts := [] }
              let Sbody := (Sinv.dropC ci).addLocal ⟨mi, ci, 256, false⟩
              let (pre, nP, op) ← genList2 fuel st A Sbody (.callee []) mAll cPre
              let ce ← genExpr 20 st A op.S (mAll.drop nP) cond ccond
              let cert := LC2.forEachWhileRet nP pre ce
              let o ← chkList2 st A S md cert (ms.take 6) cs
              some (cert, 6, o)
        | _, _ => none
    | _, _ => none
  let tryRetRename : Option (LC2 × Nat × SOut) :=
    match md, ms.reverse with
    | .callee [(.localVar mOut, rk)], .assignVar mOut' (.localVar mIn) :: msRev =>
        if mOut == mOut' && mIn != mOut && decide (rk ≤ 256) then do
          let (inner, nI, _) ← genList2 fuel st A S (.callee [(.localVar mIn, rk)]) msRev.reverse cs
          if nI != msRev.length then none else
          let cert := LC2.retRename inner
          let o ← chkList2 st A S md cert ms cs
          some (cert, ms.length, o)
        else none
    | _, _ => none
  tryLoop.orElse fun _ => tryRetRename.orElse fun _ =>
  match ms with
  | .assignVar dst (.localVar src) :: mrest =>
      if !S.mnames.contains dst then
        match findLocalIdx S src with
        | some i =>
            match S.locals[i]? with
            | some l =>
                let S1 := S.addLocal ⟨dst, l.c, l.bits, l.fb32⟩
                (do
                  let (rest, n2, _) ← genList2 fuel st A S1 md mrest cs
                  let cert := LC2.mAssign i rest
                  let o ← chkList2 st A S md cert (ms.take (1 + n2)) cs
                  some (cert, 1 + n2, o)).orElse fun _ => doMain
            | none => doMain
        | none => doMain
      else doMain
  | _ => doMain
end

/-- Generate `TupleLC` for a static `k`-word tuple-returning body. -/
def genTupleLC (fuel : Nat) (st : DStatic) (A : DAssume) (k : Nat) (S : DScope)
    (ms : List MStmt) (cs : List CStmt) : Option TupleLC :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let tryMAssign : Option TupleLC :=
        match ms with
        | .assignVar dst (.localVar src) :: mrest =>
            if !S.mnames.contains dst then
              match findLocalIdx S src with
              | some i =>
                  match S.locals[i]? with
                  | some l => do
                      let S1 := S.addLocal ⟨dst, l.c, l.bits, l.fb32⟩
                      let rest ← genTupleLC fuel st A k S1 mrest cs
                      let cert := TupleLC.prefix 1 0 (.mAssign i .nil) rest
                      if chkTupleLC st A k S cert ms cs then some cert else none
                  | none => none
              | none => none
            else none
        | _ => none
      let tryDlet : Option TupleLC :=
        match ms, cs with
        | .letVar t (.literal 0) :: mrest, [.block _] =>
            if !S.mnames.contains t then do
              let rest ← genTupleLC fuel st A k S mrest cs
              let cert := TupleLC.prefix 1 0 (.base (.dlet .nil)) rest
              if chkTupleLC st A k S cert ms cs then some cert else none
            else none
        | _, _ => none
      tryMAssign.orElse fun _ => tryDlet.orElse fun _ =>
      match tryBaseListStep st A S (.callee []) ms cs with
      | some (lc1, nM, nC, S1) => do
          let rest ← genTupleLC fuel st A k S1 (ms.drop nM) (cs.drop nC)
          let cert := TupleLC.prefix nM nC (.base lc1) rest
          if chkTupleLC st A k S cert ms cs then some cert else none
      | none =>
        match cs with
        | [.block inner] => (genTupleLC fuel st A k S ms inner).map TupleLC.block
        | [.returnValues [.tuple ces]] =>
            match ms with
            | [.returnValues mes] =>
                let vs := mes.filterMap fun | .localVar v => some v | _ => none
                let cnames := ces.filterMap fun | .var c => some c | _ => none
                let cert := TupleLC.returnVars vs cnames
                if chkTupleLC st A k S cert ms cs then some cert else none
            | _ => none
        | [.memoryVarDecl _ h none,
           .block [.storageAliasFromPath arg base path,
             .memoryVarDecl _ r none,
             .captureReturn [_] (.internalCall [_] g [.var _]),
             .assign (.var _) (.var _)],
           .returnValues [.var _]] => do
            let (setupLC, nSetup, o1) ←
              genList2 fuel st A (S.dropC h) (.callee []) ms [.storageAliasFromPath arg base path]
            ensure (o1.ft && !o1.rv)
            let fn ← st.table.lookup? g
            match fn.params, fn.returns, fn.body with
            | [p], [_], .block [.skip, .memoryLocalize _ _, .block gBody] => do
                let pt ← (o1.S.dropC r).ptrs.find? fun pt => pt.c == arg
                let inner ← genTupleLC fuel st A k (tupleCalleeScope (o1.S.dropC r) p.name pt)
                  (ms.drop nSetup) gBody
                let cert := TupleLC.callTuple nSetup setupLC inner
                if chkTupleLC st A k S cert ms cs then some cert else none
            | _, _, _ => none
        | c :: cs' => do
            let (s1, n1, o1) ← genStmt2 fuel st A S (.callee []) ms c
            ensure (o1.ft && !o1.rv)
            let rest ← genTupleLC fuel st A k o1.S (ms.drop n1) cs'
            let cert := TupleLC.prefix n1 1 (.cons n1 s1 .nil) rest
            if chkTupleLC st A k S cert ms cs then some cert else none
        | [] => none

/-- Infer entry parameter links from guards and SolidCore params. -/
def genParams2 (guards : Option (List (Nat × Nat))) (cfn : FunctionDef) : List LocalLink :=
  let gs := guards.getD []
  (List.range cfn.params.length).zip cfn.params |>.map fun ip =>
    let bits := match gs.find? (·.1 == ip.1) with
      | some g => g.2
      | none => if tyEqB ip.2.ty .address then 160 else 256
    ⟨ip.2.name, ip.2.name, bits, false⟩

/-- Build `DAssume` for a model statement list `ms` and parameter links `params`. -/
def buildAssume (st : DStatic) (params : List LocalLink) (ms : List MStmt) : DAssume :=
  let deep := deepStmts 1000 ms
  let reqs := (deep.filterMap MSV.requireError?).map fun r =>
    (r.2.1, r.2.2.map fun a => ((params.find? fun l => MV.read? a == some l.m).map (·.bits)).getD 256)
  let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
  let imms := st.P.immutableFields.filterMap fun f => match f.ty with
    | .address => some (f.name, 160)
    | .uint256 => some (f.name, 256)
    | .bool => some (f.name, 1)
    | _ => none
  let events := emittedEvents st.evs deep
  let cleanBool := usesBoolLaneWrite deep && !hasNonBoolSetRaw deep
  let arrK := usesArrayKeccak deep
  let saSlots := if arrK then collectSmallArraySlots deep else []
  ⟨usesKeccak deep, reqs, reverts, events, imms, usesTime deep,
    usesWordEncodeKeccak deep, cleanBool, arrK, saSlots⟩

/-- Generate a `DFnCert2` (non-restricted). -/
def genFn2 (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option DFnCert2 := do
  let (guards, fmp) := readPrologue body
  let rest ← chkPrologue guards fmp body
  let void := cfn.returns.isEmpty && rest.getLast?.map MSV.isStop == some true
  let ms := if void then rest.dropLast else rest
  let params := genParams2 guards cfn
  let rets := cfn.returns.map fun b => wordSolType b.ty
  let A := buildAssume st params body
  let S0 : DScope := {
    locals := params, fmp := if guards.isSome && fmp then some 128 else none,
    smallArr := A.smallArraySlots
  }
  let (b, _, _) ← genStmt2 256 { st with checked := true } A S0 (.entry (rets.map retSpec)) ms cfn.body
  let cert : DFnCert2 := { guards, fmp, void, params, rets, assume := A, body := b }
  if chkFn2 st cert body cfn then some cert else none

/-- Collect leading zero-initialized named-return `letVar r 0` statements before the modifier slice. -/
private def readPreRets2 (cfn : FunctionDef) : List MStmt → List String
  | .letVar r (.literal 0) :: rest =>
      if cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty) then
        r :: readPreRets2 cfn rest
      else []
  | _ => []

/-- Generate a `DFnCertA2` (void or non-void OZ-restricted). -/
def genFnA2 (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option DFnCertA2 := do
  let (guards, _) := readPrologue body
  let gs := guards.getD []
  let params := genParamsA gs cfn
  let rest ← chkPrologue (some gs) true body
  let (_, (nMS, nMD, nCheck), post) ← ozModBody? cfn.body
  if cfn.returns.isEmpty then
    let k ← sliceEnd rest
    let ms := (rest.drop k).dropLast
    let A := { buildAssume st params ms with imms := [], cleanBoolSlots := false }
    let S0 : DScope := { locals := params, smallArr := A.smallArraySlots }
    let (b, _, _) ← genStmt2 256 { st with checked := true } A S0 (.entry []) ms post
    let cert : DFnCertA2 := { guards := gs, nMS, nMD, nCheck, slLen := k, params, assume := A, body := b }
    if chkFnA2 st cert body cfn then some cert else none
  else
    let rets := cfn.returns.map fun b => wordSolType b.ty
    let preRets := readPreRets2 cfn rest
    let rest1 ← chkPreRets preRets rest
    let k ← sliceEnd rest1
    let ms := (rest1.drop k).dropLast
    let A := { buildAssume st params ms with imms := [], cleanBoolSlots := false }
    let base : DFnCertA := { guards := gs, nMS, nMD, nCheck, slLen := k, params, rets, preRets, assume := A, body := .skip }
    let S0 : DScope := { namedScope (preRetLinks base) cfn.returns with smallArr := A.smallArraySlots }
    let (b, _, _) ← genStmt2 256 { st with checked := true } A S0 (.entry (rets.map retSpec)) ms post
    let cert : DFnCertA2 := { guards := gs, nMS, nMD, nCheck, slLen := k, params, rets, preRets, assume := A, body := b }
    if chkFnA2 st cert body cfn then some cert else none

/-- Generate a `StructViewCert` for a static `k`-word tuple-returning view. -/
def genStructView (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option StructViewCert := do
  let (guards, fmp) := readPrologue body
  let rest ← chkPrologue guards fmp body
  match cfn.returns, cfn.body with
  | [retB], .block csAll =>
      match retB.ty with
      | .tuple tys => do
          ensure (tys.all (fun | .uint256 => true | _ => false))
          let k := tys.length
          let csProLen := csAll.length - 2
          let csPro := csAll.take csProLen
          match csAll.drop csProLen with
          | [.memoryLocalize _ _, .block csBody] => do
              let params := genParams2 guards cfn
              let A := buildAssume st params body
              let S0 : DScope := {
                locals := params, fmp := if guards.isSome && fmp then some 128 else none,
                smallArr := A.smallArraySlots
              }
              let (proLC, msProLen, o1) ←
                genList2 64 { st with checked := true } A S0 (.callee []) rest csPro
              ensure (o1.ft && !o1.rv)
              let bodyT ← genTupleLC 128 { st with checked := true } A k (o1.S.dropC retB.name)
                (rest.drop msProLen) csBody
              let cert : StructViewCert := {
                guards, fmp, params, k, msProLen, csProLen, assume := A, pro := proLC, body := bodyT
              }
              if chkStructView st cert body cfn then some cert else none
          | _ => none
      | _ => none
  | _, _ => none

end VeritySolidCore.Direct.D15b
