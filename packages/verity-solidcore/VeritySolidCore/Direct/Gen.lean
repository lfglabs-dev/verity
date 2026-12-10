import VeritySolidCore.Direct.CertFn

/-!
# Certificate generator (untrusted)

`genFn st body cfn` builds a `DFnCert` from the two programs alone, by a bounded search that
follows SolidCore's statement and expression structure and consumes the model's let-normal
statements; every candidate is validated with the checker itself (`chkExpr` / `chkStmt`), so
the search backtracks over prelude split points. The generator is not trusted: its output is
checked by `chkFn`, and the theorem is `directCert_sound`. It is structurally recursive on a
fuel argument, so the kernel can run it: a function is discharged by
`chkFn st (genFn st body cfn) body cfn = true := by decide +kernel`.

It uses no SolAST and no hint from the two-link route.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open Compiler.Proofs.SolidityImport.SolAST (SolType)
open VeritySolidCore.Bridge (wordBits)

/-- First success. -/
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => match f a with | some b => some b | none => firstSome f as

/-- The width `k` with `m = 2^k - 1`, if any (up to 256). -/
def maskWidth (m : Nat) : Option Nat :=
  firstSome (fun k => if 2 ^ k - 1 == m then some k else none) (List.range 257)

/-- The width `b` with `m = 2^b`, if any (below 256). -/
def powWidth (m : Nat) : Option Nat :=
  firstSome (fun k => if 2 ^ k == m then some k else none) (List.range 256)

/-- Valid only if the checker accepts it. -/
def validE (st : DStatic) (A : DAssume) (S : DScope) (pre : List MStmt) (e : MExpr) (ce : CExpr)
    (c : ECert) : Option ECert :=
  match chkExpr st A S c pre e ce with | some _ => some c | none => none

def bindName (s : MStmt) : Option String :=
  ((MSV.letVar? s).orElse fun _ => MSV.assignVar? s).map (·.1)

/-- Candidate widths for a callee's returned word, narrowest first. -/
def narrowWidths : List Nat := [1, 8, 16, 24, 32, 40, 48, 56, 64, 96, 104, 112, 120, 128, 160, 192]

/-- The least width a literal fits. -/
def litBits (n : Nat) : Nat := if n = 0 then 1 else Nat.log2 n + 1

/-- A constant word under cleanups and enum conversions (a candidate only; checked). -/
def constWord? : CExpr → Option Nat
  | .word w => some w
  | .castOp .uintCleanup _ e => constWord? e
  | .castOp .uintCast _ e => constWord? e
  | .enumFromUInt _ e => constWord? e
  | .ternary (.word k) a b => if k = 0 then constWord? b else constWord? a
  | _ => none

/-- Index of the linked local read by `e` / `ce`. -/
def linkIdx (S : DScope) (e : MExpr) (ce : CExpr) : Option Nat :=
  firstSome (fun il => if MV.read? e == some il.2.m && CV.var? ce == some il.2.c then some il.1
    else none) (List.range S.locals.length |>.zip S.locals)

/-- A key under administrative steps: peel SolidCore cleanups, model masks and model `let`s
    (outermost first) down to one of the base keys `keys`. -/
def genKeyChain (S : DScope) (keys : List KCert) : Nat → List MStmt → MExpr → CExpr →
    List KOp → Option KCert
  | 0, _, _, _, _ => none
  | f + 1, kpre, ek, ck, acc =>
      let base := keys.find? fun k => k.preLen == kpre.length && (chkKey S k kpre ek ck).isSome
      match base with
      | some k => some (.chain k acc)
      | none =>
          match CV.cleanup? ck with
          | some (_, ck0) => genKeyChain S keys f kpre ek ck0 (acc ++ [.cleanup])
          | none => match CV.uintCast? ck with
            | some (_, ck0) => genKeyChain S keys f kpre ek ck0 (acc ++ [.castFit])
            | none => match MV.bitAnd? ek with
            | some (e0, _) => genKeyChain S keys f kpre e0 ck (acc ++ [.mask])
            | none => do
                let t ← MV.lvar? ek
                let last ← kpre.getLast?
                let (t', e0) ← MSV.letVar? last
                if t == t' then genKeyChain S keys f kpre.dropLast e0 ck (acc ++ [.letT])
                else none

mutual
/-- Slot certificates. -/
def genSlot (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (pre : List MStmt)
    (e : MExpr) (ce : CExpr) : Option SCert :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let ok (c : SCert) : Option SCert :=
        match chkSlot st A S c pre e ce with | some _ => some c | none => none
      let roots := (List.range S.ptrs.length).map SCert.root
      let letT := match MV.lvar? e, pre.getLast? >>= MSV.letVar? with
        | some t, some (t', e') =>
            if t == t' then (genSlot fuel st A S pre.dropLast e' ce).map SCert.letT |>.toList else []
        | _, _ => []
      let viaIndex : List SCert := match CV.index? ce with
        | some (b, i) =>
            let m0 := (genSlot fuel st A S pre e b).map SCert.member0 |>.toList
            let m1 := (match MV.add? e with
              | some (e', _) => (genSlot fuel st A S pre e' b).map SCert.member |>.toList
              | none => [])
            let keys : List KCert :=
              (List.range S.locals.length).flatMap (fun j => [.loc j, .letLoc j]) ++
              (List.range S.envs.length).flatMap (fun j => [.env j, .letEnv j]) ++
              [.envD .sender, .letEnvD .sender, .envD .self, .letEnvD .self] ++
              (List.range S.consts.length).map KCert.constD
            let nbs := if pre.length < 3 then [] else
              [pre.length - 3, pre.length - 4].filter (· + 3 ≤ pre.length)
            let mp := nbs.flatMap fun nb0 => keys.filterMap fun k =>
              if nb0 + k.preLen + 3 != pre.length then none else
              let nb := pre.length - 3 - k.preLen
              match unMappingTail ((MV.lvar? e).getD "") (pre.drop (nb + k.preLen)) with
              | some (ek, eb) => do
                  let _ ← chkKey S k ((pre.drop nb).take k.preLen) ek i
                  let sb ← genSlot fuel st A S (pre.take nb) eb b
                  some (SCert.mapping nb sb k)
              | none => none
            let chains := (List.range 5).filterMap fun kl =>
              if kl + 3 > pre.length then none else
              let nb := pre.length - 3 - kl
              match unMappingTail ((MV.lvar? e).getD "") (pre.drop (nb + kl)) with
              | some (ek, eb) => do
                  let k ← genKeyChain S keys 8 ((pre.drop nb).take kl) ek i []
                  let sb ← genSlot fuel st A S (pre.take nb) eb b
                  some (SCert.mapping nb sb k)
              | none => none
            let fb32s := [false, true].flatMap fun letStep =>
              let kl := if letStep then 1 else 0
              if kl + 3 > pre.length then [] else
              let nb := pre.length - 3 - kl
              match unMappingTail ((MV.lvar? e).getD "") (pre.drop (nb + kl)) with
              | some (_, eb) =>
                  (List.range S.locals.length).filterMap fun j => do
                    let l ← S.locals[j]?
                    ensure l.fb32
                    let sb ← genSlot fuel st A S (pre.take nb) eb b
                    some (SCert.mappingFB32 nb sb j letStep)
              | none => []
            let faConst := if pre.length < 3 then [] else
              let nb := pre.length - 3
              match pre.drop nb with
              | [_, _, s2] => match MSV.letVar? s2 >>= fun p => MV.add? p.2 with
                  | some (eb, _) =>
                      (genSlot fuel st A S (pre.take nb) eb b).map (SCert.fixedArrayConst nb) |>.toList
                  | none => []
              | _ => []
            m0 ++ m1 ++ mp ++ chains ++ fb32s ++ faConst
        | none => []
      firstSome ok (roots ++ letT ++ viaIndex)

/-- Expression certificates. Candidates are thunks, tried in order until the checker
    accepts one; a binary operator's prelude is split after the model's last binding of the
    left operand (the importer's let-normal form), or at every point for a compound one. -/
def genExpr (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (pre : List MStmt)
    (e : MExpr) (ce : CExpr) : Option ECert :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let v := validE st A S pre e ce
      let sub (pre' : List MStmt) (e' : MExpr) (ce' : CExpr) (k : ECert → ECert) :
          Unit → Option ECert := fun _ => (genExpr fuel st A S pre' e' ce').map k
      let leaves : List (Unit → Option ECert) :=
        (([.lit (litBits ((MV.lit? e).getD 0)), .lit 256, .storageField, .env .sender,
            .env .self, .immutable, .blockTimestamp] ++
          ((linkIdx S e ce).map ECert.local).toList ++
          (List.range S.envs.length).map ECert.immLocal ++
          (List.range S.envs.length).map ECert.envLocal) : List ECert).map fun c _ => some c
      let cleanup := match CV.cleanup? ce with
        | some (_, ce') => [sub pre e ce' ECert.cleanup]
        | none => []
      let letT := (match MV.lvar? e, pre.getLast? >>= MSV.letVar? with
        | some t, some (t', e') => if t == t' then [sub pre.dropLast e' ce ECert.letT] else []
        | _, _ => []) ++ (match MV.lvar? e, pre.getLast? >>= MSV.assignVar? with
        | some t, some (t', e') => if t == t' then [sub pre.dropLast e' ce ECert.asgT] else []
        | _, _ => [])
      let reads (bytes : Nat) (offsets : List Nat) (mk : Nat → SCert → ECert) :
          List (Unit → Option ECert) := match CV.index? ce with
        | some _ => offsets.filterMap fun o =>
            match unPackedRead "_verity_raw_storage" o bytes e with
            | some i => some fun _ => (genSlot fuel st A S pre i ce).map (mk o)
            | none => none
        | none => []
      let scal := [32, 20].flatMap fun bytes =>
        reads bytes [0] fun _ sc => ECert.scalarRead "_verity_raw_storage" bytes sc
      let packed := (List.range 33).flatMap fun bytes =>
        reads bytes (List.range 32) fun o sc => ECert.packed "_verity_raw_storage" o bytes sc
      let mask := match MV.bitAnd? e with
        | some (x, m) => match MV.lit? m >>= maskWidth with
            | some k => [sub pre x ce (ECert.mask k)]
            | none => []
        | none => []
      let splits (body : List MStmt) (el : MExpr) : List Nat :=
        match MV.lvar? el with
        | some t => match (List.range body.length).reverse.find? (fun i =>
              ((body[i]?).bind bindName) == some t) with
            | some i => [i + 1]
            | none => [0]
        | none => if (MV.lit? el).isSome || (MV.read? el).isSome || (envOf? el).isSome then [0]
            else List.range (body.length + 1)
      let pairAB (el er : MExpr) (body : List MStmt) (a b : CExpr)
          (mk : Nat → ECert → ECert → ECert) : List (Unit → Option ECert) :=
        (splits body el).map fun nl _ => do
          let cl ← genExpr fuel st A S (body.take nl) el a
          let cr ← genExpr fuel st A S (body.drop nl) er b
          some (mk nl cl cr)
      let ariths : List (Unit → Option ECert) := match CV.binary? ce with
        | some (op, a, b) => [ArK.uadd, .usub, .umul, .uexp, .shl, .shr].flatMap fun k =>
            match arM? k e with
            | some (el, er) => if k.isOp op then pairAB el er pre a b (ECert.arith k) else []
            | none => []
        | none => []
      let tails : List (Unit → Option ECert) := match MV.lvar? e with
        | some t => [TK.mul, .div, .mod, .addN, .exp].flatMap fun k =>
            match unTail k t (pre.drop (pre.length - 2)) with
            | some (el, er, p) => match k.node? p ce with
              | some (a, b) => pairAB el er (pre.take (pre.length - 2)) a b (ECert.tail k)
              | none => []
            | none => []
        | none => []
      let wrapc : List (Unit → Option ECert) := match CV.cleanup? ce, MV.bitAnd? e with
        | some (_, ce'), some (e', _) => [sub pre e' ce' ECert.cleanupWrap]
        | _, _ => []
      let bin : List (Unit → Option ECert) := match CV.binary? ce with
        | some (op, a, b) =>
            let pair (el er : MExpr) (body : List MStmt) (mk : Nat → ECert → ECert → ECert) :
                List (Unit → Option ECert) := (splits body el).map fun nl _ => do
              let cl ← genExpr fuel st A S (body.take nl) el a
              let cr ← genExpr fuel st A S (body.drop nl) er b
              some (mk nl cl cr)
            let tail2 := pre.drop (pre.length - 2)
            let body2 := pre.take (pre.length - 2)
            let cmp := match MV.lt? e, MV.gt? e with
              | some (el, er), _ => if isLt op then pair el er pre ECert.lt else []
              | _, some (el, er) => if isGt op then pair el er pre ECert.gt else []
              | _, _ => []
            let arith := match MV.lvar? e with
              | some t =>
                  (match unCheckedAddTail t tail2 with
                    | some (el, er) => if isAdd op then pair el er body2 ECert.checkedAdd else []
                    | none => []) ++
                  (match unCheckedSubTail t tail2 with
                    | some (el, er) => if isSub op then pair el er body2 ECert.checkedSub else []
                    | none => [])
              | none => []
            let cmps := [CmpK.eq, .ne, .ge, .le].flatMap fun k => match cmpM? k e with
              | some (el, er) => if k.isOp op then pair el er pre (ECert.cmp k) else []
              | none => []
            let bits := [BitK.band, .bor, .bxor].flatMap fun k => match bitM? k e with
              | some (el, er) => if k.isOp op then pair el er pre (ECert.bit k) else []
              | none => []
            let neZ : List (Unit → Option ECert) :=
              if CmpK.ne.isOp op then
                [fun _ => do
                  let cz ← genExpr fuel st A S [] (.literal 0) b
                  let c ← genExpr fuel st A S pre e a
                  some (.neZeroBool c cz)]
              else []
            cmp ++ arith ++ cmps ++ bits ++ neZ
        | none => []
      let casts : List (Unit → Option ECert) := match CV.uintCast? ce with
        | some (_, ce') => [sub pre e ce' ECert.castFit] ++
            (match MV.bitAnd? e with
              | some (e', _) => [sub pre e' ce' ECert.castMask]
              | none => [])
        | none => []
      let enum : List (Unit → Option ECert) := match CV.enumConv? ce with
        | some (_, ce') => [sub pre e ce' ECert.enumFit]
        | none => []
      let maskW : List (Unit → Option ECert) := match MV.bitAnd? e, CV.word? ce with
        | some (e', _), some _ => [sub pre e' ce ECert.maskWord]
        | _, _ => []
      let tern : List (Unit → Option ECert) :=
        (match CV.ternaryW? ce with
          | some (k, a, b) => [sub pre e (if k = 0 then b else a) ECert.ternaryConst]
          | none => []) ++
        (match MV.lvar? e, CV.ternary? ce, pre.drop (pre.length - 2) with
          | some t, some (c, a, b), [s0, s1] =>
              match MSV.letVar? s0, MSV.ite? s1 with
              | some (t0, _), some (ec, mt, me) =>
                  if t0 == t then
                    match mt.getLast? >>= MSV.assignVar?, me.getLast? >>= MSV.assignVar? with
                    | some (_, ea), some (_, eb) =>
                        [fun _ => do
                          let cc ← genExpr fuel st A S (pre.take (pre.length - 2)) ec c
                          let ca ← genExpr fuel st A S mt.dropLast ea a
                          let cb ← genExpr fuel st A S me.dropLast eb b
                          some (.ternary cc ca cb)]
                    | _, _ => []
                  else []
              | _, _ => []
          | _, _, _ => [])
      let bnot : List (Unit → Option ECert) := match MV.bitNot? e, CV.bitNot? ce with
        | some e', some ce' => [sub pre e' ce' ECert.bitNot]
        | _, _ => []
      let notnot : List (Unit → Option ECert) := match MV.notnot? e with
        | some a =>
            let pb : List (Unit → Option ECert) := match CV.index? ce with
              | some _ => (List.range 32).filterMap fun o =>
                  match unPackedRead "_verity_raw_storage" o 1 a with
                  | some i => some fun _ =>
                      (genSlot fuel st A S pre i ce).map (ECert.packedBool "_verity_raw_storage" o)
                  | none => none
              | none => []
            pb ++ [sub pre a ce ECert.notnot]
        | none => []
      let lnot : List (Unit → Option ECert) := match ce, e with
        | .unary .logicalNot ce', .logicalNot e' => [sub pre e' ce' ECert.lnot]
        | .unary .logicalNot ce', .eq e' (.literal 0) => [sub pre e' ce' ECert.lnot]
        | _, .logicalNot (.eq e' (.literal 0)) => [sub pre e' ce ECert.notEq0Bool]
        | _, .logicalNot (.logicalNot e') => [sub pre e' ce ECert.notEq0Bool]
        | _, _ => []
      let sc : List (Unit → Option ECert) :=
        match MV.lvar? e, CV.binary? ce, pre.drop (pre.length - 3) with
        | some r, some (op, a, b), [s0, s1, s2] =>
            let isOr? : Option Bool := match op with
              | .boolAnd => some false | .boolOr => some true | _ => none
            match isOr?, MSV.letVar? s0, MSV.letVar? s1, MSV.ite? s2 with
            | some isOr, some (_, ea), some (r1, _), some (_, mt, me) =>
                if r1 == r then
                  let br := if isOr then me else mt
                  match br.getLast? >>= MSV.assignVar? with
                  | some (r2, eb) =>
                      if r2 == r then
                        [fun _ => do
                          let ca ← genExpr fuel st A S (pre.take (pre.length - 3)) ea a
                          let cb ← genExpr fuel st A S br.dropLast eb b
                          some (.shortCircuit isOr ca cb)]
                      else []
                  | none => []
                else []
            | _, _, _, _ => []
        | _, _, _ => []
      let grdLt : List (Unit → Option ECert) :=
        match pre.getLast? >>= MSV.ite? with
        | some (cond, [], [.panicCode (.literal 33)]) =>
            match MV.lt? cond with
            | some (el, _) =>
                if MV.mexprEq el e then [sub pre.dropLast e ce ECert.guardLt] else []
            | none => []
        | _ => []
      let arrLen : List (Unit → Option ECert) :=
        match ce, MV.rawRead? e with
        | .length cp, some (_, es) =>
            [fun _ => (genSlot 12 st A S pre es cp).map .arrayLen]
        | _, _ => []
      let dletE : List (Unit → Option ECert) :=
        match pre.getLast? with
        | some (.letVar t (.literal 0)) =>
            if !(S.mnames.contains t) then
              [sub pre.dropLast e ce ECert.dlet]
            else []
        | _ => []
      firstSome (fun c => (c ()).bind v)
        (leaves ++ arrLen ++ grdLt ++ letT ++ cleanup ++ scal ++ packed ++ mask ++ maskW ++ notnot ++ lnot ++
          bnot ++ bin ++ sc ++ casts ++ tern ++ ariths ++ tails ++ wrapc ++ enum ++ dletE)
end

/-- The getter prelude at the head of a SolidCore list: the extended scope. -/
def getterScope (st : DStatic) (S : DScope) (ms : List MStmt) (ss : List CStmt) :
    Option (String × DScope × List MStmt × List CStmt) := do
  let m ← ms.head?
  let (raw, lit) ← MSV.letVar? m
  let C ← MV.lit? lit
  let (g, r, h, ss') ← unGetterPrelude ss
  let G ← st.lk g
  let (_, lay) ← getterShape G
  ensure (!(S.locals.any fun l => l.fb32 && (l.c == r || l.c == h)))
  some (raw, S.withRoot raw h C lay, ms.tail, ss')

/-- The source of each argument local, from the scope. -/
def argSrcs (S : DScope) : List String → Option (List ArgSrc)
  | [] => some []
  | a :: as => do
      let src ← match S.locals.find? (·.c == a) with
        | some l => some (ArgSrc.loc l)
        | none => match S.envs.find? (·.1 == a) with
          | some e => some (ArgSrc.env e.2)
          | none => (S.ptrs.find? (·.c == a)).map ArgSrc.ptr
      let rest ← argSrcs S as
      some (src :: rest)

/-- The width of a word/bool return type. -/
def tyBits (ty : Ty) : Nat :=
  if tyEqB ty .address then 160 else if tyEqB ty .bool then 1 else 256

/-- The width of a word return type. -/
def retBits (G : InternalFunction) : Nat :=
  match G.returns with
  | [b] => tyBits b.ty
  | _ => 256

/-- The model binding the inlined slice of a value-returning callee leaves its result in. -/
def lastLet (ms : List MStmt) : Option String :=
  (ms.getLast? >>= MSV.letVar?).map (·.1)

/-- How the generator is looking at a slice: as the entry function, or as a callee (void, or
    returning one word of the given width into a binding found at its `return`). -/
inductive GMode where
  | entry (rets : List (Nat × Nat))
  | calleeVoid
  | calleeOne (bits : Nat)
  /-- a callee returning two words or `bool`s of the given widths -/
  | calleeTwo (k1 k2 : Nat)
  /-- a callee returning a storage pointer through its named return `r` -/
  | calleePtr (r : String)
  /-- a callee returning an environment word (or a constant) of this width -/
  | calleeEnv (bits : Nat)

/-- What a callee slice returns, once known. -/
inductive GR where
  | bind (m : String)
  | bind2 (m1 m2 : String)
  | ptr (m : String) (lay : StorageLayout)
  | env (w : EnvW)

abbrev GRet := Option GR

/-- The checker's mode, once what a callee returns is known. -/
def GMode.md (g : GMode) (m : GRet) : Mode :=
  match g, m with
  | .entry r, _ => .entry r
  | .calleeVoid, _ => .callee []
  | .calleeOne b, some (.bind x) => .callee [(.localVar x, b)]
  | .calleeOne b, _ => .callee [(.localVar "", b)]
  | .calleeTwo k1 k2, some (.bind2 x1 x2) => .callee [(.localVar x1, k1), (.localVar x2, k2)]
  | .calleeTwo k1 k2, _ => .callee [(.localVar "", k1), (.localVar "", k2)]
  | .calleePtr r, some (.ptr x lay) => .calleePtr r x lay
  | .calleePtr r, _ => .calleePtr r "" .bytes
  | .calleeEnv b, some (.env w) => .callee [(w.mexpr, b)]
  | .calleeEnv b, _ => .callee [(.literal 0, b)]

/-- Positions of the model statements satisfying `p`, those named `x` first. -/
def anchors (ms : List MStmt) (p : MStmt → Option String) (x : String) : List Nat :=
  let all := (List.range ms.length).filter fun i => ((ms[i]?).bind p).isSome
  all.filter (fun i => ((ms[i]?).bind p) == some x) ++
    all.filter (fun i => ((ms[i]?).bind p) != some x)

def letName (s : MStmt) : Option String := (MSV.letVar? s).map (·.1)
def isAnchor (f : MStmt → Bool) (s : MStmt) : Option String := if f s then some "" else none

/-- A generated statement certificate, the model statements it consumes, and the binding
    holding a callee's returned word (if it returns). -/
abbrev GOut (α : Type) := α × Nat × GRet

/-- Event argument certificates: each argument's prelude ends after the model's last binding of
    the name it reads (the importer's let-normal form), the last one at the end. -/
def genArgs (st : DStatic) (A : DAssume) (S : DScope) :
    List MStmt → List MExpr → List CExpr → Option (List (Nat × ECert))
  | pre, [], [] => if pre.isEmpty then some [] else none
  | pre, [e], [ce] => do
      let c ← genExpr 24 st A S pre e ce
      some [(pre.length, c)]
  | pre, e :: es, ce :: ces =>
      let e0 := (MV.notnot? e).getD e
      let x := (MV.read? e0).getD ""
      let binds := (List.range pre.length).filter fun j => ((pre[j]?).bind bindName) == some x
      let cands := (binds.reverse.map (· + 1)) ++ [0]
      firstSome (fun n => do
        let c ← genExpr 24 st A S (pre.take n) e ce
        let rest ← genArgs st A S (pre.drop n) es ces
        some ((n, c) :: rest)) cands
  | _, _, _ => none

mutual
/-- Statement certificates, consuming a prefix of the model stream `ms`. -/
def genStmt (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode)
    (ms : List MStmt) (cs : CStmt) : Option (GOut StC) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let ok (c : StC) (n : Nat) (m : GRet) : Option (GOut StC) :=
        match chkStmt st A S (g.md m) c (ms.take n) cs with
        | some _ => some (c, n, m)
        | none => none
      let ge (pre : List MStmt) (e : MExpr) (ce : CExpr) := genExpr 24 st A S pre e ce
      let atI (i : Nat) := ms[i]?
      let viaAnchor (p : MStmt → Option String) (x : String) (mk : Nat → MStmt → Option StC) :=
        firstSome (fun i => do
          let s ← atI i
          let c ← mk i s
          ok c (i + 1) none) (anchors ms p x)
      match cs with
      | .skip => ok .skip 0 none
      | .block ss => do
          let (l, n, m) ← genList fuel st A S g ms ss
          ok (.block l) n m
      | .unchecked body => do
          let (c, n, m) ← genStmt fuel { st with checked := false } A S g ms body
          ok (.unchecked c) n m
      | .assign (.var x) ce =>
          let sc := (firstSome (fun i => if (S.locals[i]?.map (·.c)) == some x then
            ok (.selfCleanup i) 0 none else none) (List.range S.locals.length)).orElse fun _ =>
            firstSome (fun i => if (S.envs[i]?.map (·.1)) == some x then
              ok (.selfCleanupEnv i) 0 none else none) (List.range S.envs.length)
          let al := if (CV.var? ce).isSome then ok .assignAlias 0 none else none
          let alFB32 := match CV.var? ce with
            | some y => firstSome (fun i => if (S.locals[i]?.map fun l => l.c == y && l.fb32) == some true then
                ok (.assignAliasFB32 i) 0 none else none) (List.range S.locals.length)
            | none => none
          ((sc.orElse fun _ => al).orElse fun _ => alFB32).orElse fun _ => viaAnchor bindName x fun i s => do
            let (_, e) ← (MSV.letVar? s).orElse fun _ => MSV.assignVar? s
            (ge (ms.take i) e ce).map StC.assignBind
      | .assign (.index lb i) ce =>
          let cp := Expr.index lb.toExpr i
          let whole := firstSome (fun q => do
            let s ← atI q
            let (_, es, ev) ← MSV.setRaw? s
            let body := ms.take q
            firstSome (fun pv => do
              let c ← ge (body.take pv) ev ce
              let sc ← genSlot 12 st A S (body.drop pv) es cp
              ok (.storePath pv c sc) (q + 1) none) (List.range (q + 1)))
            (anchors ms (isAnchor fun s => (MSV.setRaw? s).isSome) "")
          let packed := fun _ => firstSome (fun q => do
            let s2 ← atI q
            let s1 ← atI (q - 1)
            let (_, rd) ← MSV.letVar? s1
            let (_, es) ← MV.rawRead? rd
            let body := ms.take (q - 1)
            firstSome (fun pv => do
              let sc ← genSlot 12 st A S (body.drop pv) es cp
              let (_, lay) ← chkSlot st A S sc (body.drop pv) es cp
              let (o, b, ty) ← packedW? lay
              let (_, _, _, ev) ← unLaneTail o b s1 s2 ty
              let c ← ge (body.take pv) ev ce
              ok (.storePacked pv c sc) (q + 1) none) (List.range q))
            ((anchors ms (isAnchor fun s => (MSV.setRaw? s).isSome) "").filter (1 ≤ ·))
          let boolClean := fun _ => if !A.cleanBoolSlots then none else firstSome (fun q => do
            let s2 ← atI q
            let s1 ← atI (q - 1)
            let (_, rd) ← MSV.letVar? s1
            let (_, es) ← MV.rawRead? rd
            let body := ms.take (q - 1)
            firstSome (fun pv => do
              let sc ← genSlot 12 st A S (body.drop pv) es cp
              let (_, lay) ← chkSlot st A S sc (body.drop pv) es cp
              match lay with
              | .scalar .bool =>
                  let (_, _, _, ev) ← unLaneTail 0 1 s1 s2 .bool
                  let c ← ge (body.take pv) ev ce
                  ok (.storeBoolClean pv c sc) (q + 1) none
              | _ => none) (List.range q))
            ((anchors ms (isAnchor fun s => (MSV.setRaw? s).isSome) "").filter (1 ≤ ·))
          let arrStore := fun _ =>
            match i, ce with
            | .var ci, .var y =>
                if ms.length < 8 then none else
                firstSome (fun q => do
                  let (_, _, _, _, _, _, es, mVal, mIdx) ← unArrayElemStoreTail ((ms.drop q).take 8)
                  let li ← (List.range S.locals.length).find? fun k =>
                    (S.locals[k]?.map fun l => l.c == ci && !l.fb32 && l.m == mIdx) == some true
                  let lv ← (List.range S.locals.length).find? fun k =>
                    (S.locals[k]?.map fun l => l.c == y && l.fb32 && l.m == mVal) == some true
                  let sc ← genSlot 12 st A S (ms.take q) es lb.toExpr
                  ok (.storeArrayElemFB32 sc li lv) (q + 8) none)
                  (List.range (ms.length - 7))
            | _, _ => none
          ((whole.orElse packed).orElse boolClean).orElse arrStore
      | .deleteValue (.index lb i) =>
          firstSome (fun q => do
            let s ← atI q
            let (_, es, ez) ← MSV.setRaw? s
            ensure (MV.lit? ez == some 0)
            let sc ← genSlot 12 st A S (ms.take q) es (.index lb.toExpr i)
            ok (.deletePath sc) (q + 1) none)
            (anchors ms (isAnchor fun s => (MSV.setRaw? s).isSome) "")
      | .storageArrayPushRefPath base [.word 0] (some arg) =>
          if ms.length < 8 then none else
          let (castFB32, y?) := match arg with
            | .castOp (.fixedBytes 32) 32 (.var y) => (true, some y)
            | .var y => (false, some y)
            | _ => (false, none)
          match y? with
          | none => none
          | some y =>
              firstSome (fun q => do
                let (_, _, _, _, _, es, m) ← unArrayPushTail ((ms.drop q).take 8)
                let li ← (List.range S.locals.length).find? fun k =>
                  (S.locals[k]?.map fun l => l.c == y && l.fb32 && l.m == m) == some true
                let sc ← genSlot 12 st A S (ms.take q) es (.index (.var base) (.word 0))
                ok (.arrayPushFB32 sc li castFB32) (q + 8) none)
                (List.range (ms.length - 7))
      | .storageArrayPopRefPath base [.word 0] =>
          if ms.length < 8 then none else
          firstSome (fun q => do
            let (_, _, _, _, _, es) ← unArrayPopTail ((ms.drop q).take 8)
            let sc ← genSlot 12 st A S (ms.take q) es (.index (.var base) (.word 0))
            ok (.arrayPopFB32 sc) (q + 8) none)
            (List.range (ms.length - 7))
      | .exprStmt (.assignment (some op) (some (ValueCleanup.uint 256)) cp ce) =>
          let isAdd := match op with | .add => true | _ => false
          let isSub := match op with | .sub => true | _ => false
          let checkedAdd : Option (GOut StC) :=
            if !st.checked || !isAdd then none else
            firstSome (fun q => do
              let (raw, o, t, es1, ev) ← unReadAddTail ((ms.drop q).take 3)
              let w ← firstSome (fun w => do
                let s ← atI w
                let (raw', _, et) ← MSV.setRaw? s
                if raw' == raw && MV.lvar? et == some t then some w else none)
                ((List.range ms.length).filter (q + 3 ≤ ·))
              let (_, es2, _) ← (atI w).bind MSV.setRaw?
              let ps2 := (ms.take w).drop (q + 3)
              firstSome (fun pv => do
                let ps1 := (ms.drop pv).take (q - pv)
                let L := ps1 ++ readAddTail raw o t es1 ev
                let ks : List (LocalLink × Nat) := (List.range L.length).filterMap fun j => do
                  let s ← L[j]?
                  let (m, e0) ← MSV.letVar? s
                  let x ← MV.read? e0
                  let l ← S.locals.find? (·.m == x)
                  let k : LocalLink := ⟨m, l.c, l.bits, l.fb32⟩
                  if aliasOKB S L k j then some (k, j) else none
                let ecs : List (String × EnvW) := ([EnvW.sender, EnvW.self].filterMap fun w =>
                  match L.head? >>= MSV.letVar? with
                  | some (k, _) => if envAliasOKB L (k, w) then some (k, w) else none
                  | none => none)
                let c ← ge (ms.take pv) ev ce
                let s1 ← genSlot 12 st A S ps1 es1 cp
                let s2 ← genSlot 12 st A ((S.addLocals (ks.map (·.1))).addConsts ecs) ps2 es2 cp
                ok (.compoundAdd pv c (q - pv) s1 s2 ks ecs) (w + 1) none) (List.range (q + 1)))
              (List.range ms.length)
          let unchkWrap : Option (GOut StC) :=
            if st.checked || !(isAdd || isSub) then none else
            firstSome (fun w => do
              let s ← atI w
              let (raw, es2, ew) ← MSV.setRaw? s
              let (eo, ev) ← if isSub then MV.sub? ew else MV.add? ew
              let o ← MV.lvar? eo
              let q ← (List.range w).find? fun q =>
                match (ms[q]?).bind MSV.letVar? with
                | some (o', er) => o' == o && (MV.rawRead? er).isSome
                | none => false
              let (_, er) ← (ms[q]?).bind MSV.letVar?
              let (raw1, es1) ← MV.rawRead? er
              ensure (raw1 == raw)
              let ps2 := (ms.take w).drop (q + 1)
              firstSome (fun pv => do
                let ps1 := (ms.drop pv).take (q - pv)
                let L : List MStmt := ps1 ++ [Compiler.CompilationModel.Stmt.letVar o (.storageArrayElement raw es1)]
                let ks : List (LocalLink × Nat) := (List.range L.length).filterMap fun j => do
                  let s ← L[j]?
                  let (m, e0) ← MSV.letVar? s
                  let x ← MV.read? e0
                  let l ← S.locals.find? (fun l : LocalLink => l.m == x)
                  let k : LocalLink := ⟨m, l.c, l.bits, l.fb32⟩
                  if aliasOKB S L k j then some (k, j) else none
                let ecs : List (String × EnvW) := ([EnvW.sender, EnvW.self].filterMap fun w =>
                  match L.head? >>= MSV.letVar? with
                  | some (k, _) => if envAliasOKB L (k, w) then some (k, w) else none
                  | none => none)
                let c ← ge (ms.take pv) ev ce
                let s1 ← genSlot 12 st A S ps1 es1 cp
                let s2 ← genSlot 12 st A ((S.addLocals (ks.map (·.1))).addConsts ecs) ps2 es2 cp
                ok (.compoundWrap isSub pv c (q - pv) s1 s2 ks ecs) (w + 1) none) (List.range (q + 1)))
              (anchors ms (isAnchor fun s => (MSV.setRaw? s).isSome) "")
          checkedAdd.orElse fun _ => unchkWrap
      | .assign (.storage _) ce =>
          viaAnchor (isAnchor fun s => (MSV.setStorage? s).isSome) "" fun i s => do
            let (_, e) ← MSV.setStorage? s
            (ge (ms.take i) e ce).map StC.setStorage
      | .requireCustom cc _ cargs =>
          let plain := viaAnchor (isAnchor fun s => (MSV.requireError? s).isSome) "" fun i s => do
            let (ec, _, _) ← MSV.requireError? s
            (ge (ms.take i) ec cc).map StC.require
          plain.orElse fun _ =>
            if cargs.isEmpty then none else
            firstSome (fun i => do
              let s ← atI i
              let (ec, _, args) ← MSV.requireError? s
              let pre := ms.take i
              firstSome (fun nc => do
                let c ← ge (pre.take nc) ec cc
                let as ← genArgs st A S (pre.drop nc) args cargs
                ok (.requireCustomArgs nc c as) (i + 1) none) (List.range (i + 1)).reverse)
              (anchors ms (isAnchor fun s => (MSV.requireError? s).isSome) "")
      | .returnValues [ce] =>
          let isV := (CV.var? ce).isSome
          match g with
          | .entry [(_, sh)] =>
              let tryEnum : Unit → Option (GOut StC) := fun _ => do
                if sh != 0 then none else
                let (b, ci) ← CV.index? ce
                if ms.length < 5 then none else
                let pre := ms.take (ms.length - 5)
                let tail := ms.drop (ms.length - 5)
                match tail with
                | [.letVar t1 e0, .letVar t2 _, .ite (.lt _ (.literal m1)) [] [.panicCode (.literal 33)],
                    .letVar t3 _, .returnValues _] =>
                    if m1 == 0 then none else
                    let (raw, o, es) ← unPackedRead1? e0
                    let sc ← genSlot 24 st A S pre es (Expr.index b ci)
                    ok (.ret1Enum raw t1 t2 t3 o (m1 - 1) sc) ms.length none
                | _ => none
              (viaAnchor (isAnchor fun s => (MSV.returnValues? s).isSome) "" fun i s => do
                let es ← MSV.returnValues? s
                match es with
                | [e] =>
                    if sh == 0 then
                      (ge (ms.take i) e ce).map (if isV then StC.ret1Var else StC.ret1)
                    else do
                      let v ← CV.word? ce
                      (ge (ms.take i) e (.word (v * 2 ^ sh))).map StC.ret1FB
                | _ => none).orElse tryEnum
          | .entry _ => none
          | .calleeOne _ =>
              let linked : Option (GOut StC) := do
                let x ← CV.var? ce
                let l ← S.locals.find? (·.c == x)
                let c ← ge [] (.localVar l.m) ce
                ok (StC.retCalleeVar c) 0 (some (.bind l.m))
              let linkedWrap : Unit → Option (GOut StC) := fun _ =>
                if isV then none else
                firstSome (fun l => do
                  let c ← ge [] (.localVar l.m) ce
                  ok (StC.retCallee c) 0 (some (.bind l.m))) S.locals
              (linked.orElse linkedWrap).orElse fun _ => firstSome (fun i => do
                let s ← atI i
                let (m, _) ← (MSV.letVar? s).orElse fun _ => MSV.assignVar? s
                let c ← ge (ms.take (i + 1)) (.localVar m) ce
                ok ((if isV then StC.retCalleeVar else StC.retCallee) c) (i + 1)
                  (some (.bind m)))
                (anchors ms bindName "")
          | .calleeEnv _ =>
              let ws : List EnvW := [.sender, .self] ++ ((constWord? ce).map EnvW.lit).toList
              firstSome (fun w => do
                let c ← ge [] w.mexpr ce
                ok (StC.retCallee c) 0 (some (.env w))) ws
          | _ => none
      | .returnValues [] => match g with
          | .calleePtr r => firstSome (fun pi => match S.ptrs[pi]? with
              | some p => match p.src with
                | some m => if p.c == r then ok (.retPtr pi) 0 (some (.ptr m p.layout)) else none
                | none => none
              | none => none) (List.range S.ptrs.length)
          | _ => ok .retVoid 0 none
      | .returnValues ces =>
          match g with
          | .entry _ =>
              viaAnchor (isAnchor fun s => (MSV.returnValues? s).isSome) "" fun i s => do
                let es ← MSV.returnValues? s
                (genArgs st A S (ms.take i) es ces).map StC.retMany
          | .calleeTwo _ _ =>
              match ces with
              | [ce1, ce2] =>
                  let find1 (ms' : List MStmt) (ce : CExpr)
                      (k : Nat → ECert → String → Option (GOut StC)) : Option (GOut StC) :=
                    let tryL : Option (GOut StC) := do
                      let x ← CV.var? ce
                      let l ← S.locals.find? (fun l : LocalLink => l.c == x)
                      let c ← ge [] (.localVar l.m) ce
                      k 0 c l.m
                    tryL.orElse fun _ => firstSome (fun i => do
                      let s ← ms'[i]?
                      let (m, _) ← (MSV.letVar? s).orElse fun _ => MSV.assignVar? s
                      let c ← ge (ms'.take (i + 1)) (.localVar m) ce
                      k (i + 1) c m) (anchors (ms'.take 6) bindName "").reverse
                  find1 ms ce1 fun n1 c1 m1 =>
                    find1 (ms.drop n1) ce2 fun n2 c2 m2 =>
                      ok (.retCalleeMany [(n1, c1), (n2, c2)]) (n1 + n2) (some (.bind2 m1 m2))
              | _ => none
          | _ => none
      | .storageAlias _ _ => ok .aliasDecl 0 none
      | .storageAliasAssignSlot _ _ _ => ok .aliasAssignSlot 1 none
      | .storageAliasFrom _ _ =>
          firstSome (fun pi => ok (.aliasFrom pi) 0 none) (List.range S.ptrs.length)
      | .storageAliasAssignFromPath _ h idxs =>
          viaAnchor letName "" fun i s => do
            let (m, _) ← MSV.letVar? s
            let sc ← genSlot 12 st A S (ms.take (i + 1)) (.localVar m) (pathOf h idxs)
            some (.aliasAssignPath m sc)
      | .storageAliasFromPath _ h idxs =>
          (viaAnchor letName "" fun i s => do
            let (m, _) ← MSV.letVar? s
            let sc ← genSlot 12 st A S (ms.take (i + 1)) (.localVar m) (pathOf h idxs)
            some (.aliasFromPath m sc)).orElse fun _ =>
            (viaAnchor letName "" fun i s => do
              let _ ← idxs.getLast? >>= CV.word?
              let (m, _) ← MSV.letVar? s
              let sc ← genSlot 12 st A S (ms.take (i + 1)) (.localVar m) (pathOf h idxs.dropLast)
              some (.aliasFromPathOff m sc)).orElse fun _ =>
              firstSome (fun pi => ok (.aliasMember pi) 0 none) (List.range S.ptrs.length)
      | .revert _ cargs =>
          (ok .revertCustom 1 none).orElse fun _ =>
            viaAnchor (isAnchor fun s => (MSV.requireError? s).isSome) "" fun i s => do
              let (_, _, args) ← MSV.requireError? s
              (genArgs st A S (ms.take i) args cargs).map StC.revertCustomArgs
      | .revertError none => ok .revertEmpty 1 none
      | .revertError (some _) => ok .revertString 1 none
      | .emitEvent _ ces =>
          viaAnchor (isAnchor fun s => (MSV.emit? s).isSome) "" fun i s => do
            let (_, es) ← MSV.emit? s
            (genArgs st A S (ms.take i) es ces).map StC.emit
      | .requireStmt cc (some _) =>
          viaAnchor (isAnchor fun s => (MSV.require? s).isSome) "" fun i s => do
            let (ec, _) ← MSV.require? s
            (ge (ms.take i) ec cc).map StC.requireString
      | .assertStmt cc =>
          viaAnchor (isAnchor fun s => (MSV.assertIte? s).isSome) "" fun i s => do
            let ec ← MSV.assertIte? s
            (ge (ms.take i) ec cc).map StC.assert
      | .ifElse cc ct ce =>
          let plain := firstSome (fun i => do
            let s ← atI i
            let (ec, mt, me) ← MSV.ite? s
            let c ← ge (ms.take i) ec cc
            let (t, nt, m1) ← genStmt fuel st A S g mt ct
            let (e, ne, m2) ← genStmt fuel st A S g me ce
            ensure (nt == mt.length && ne == me.length)
            ok (.ifElse c t e) (i + 1) (m1.orElse fun _ => m2))
            (anchors ms (isAnchor fun s => (MSV.ite? s).isSome) "")
          let flipped := match cc with
            | .unary .logicalNot cc' => firstSome (fun i => do
                let s ← atI i
                let (ec, mt, me) ← MSV.ite? s
                let c ← ge (ms.take i) ec cc'
                let (t, nt, m1) ← genStmt fuel st A S g me ct
                let (e, ne, m2) ← genStmt fuel st A S g mt ce
                ensure (nt == me.length && ne == mt.length)
                ok (.ifElseNot c t e) (i + 1) (m1.orElse fun _ => m2))
                (anchors ms (isAnchor fun s => (MSV.ite? s).isSome) "")
            | _ => none
          plain.orElse fun _ => flipped.orElse fun _ =>
            if (CV.returnValues? ct).isSome && (CV.returnValues? ce).isSome then
              firstSome (fun i => do
                let s ← atI i
                let (ec, mt, me) ← MSV.ite? s
                let post := ms.drop (i + 1)
                ensure (!post.isEmpty)
                let nd := (((ms.take i).reverse).takeWhile fun s => (deadLet? s).isSome).length
                let n := i - nd
                let c ← ge (ms.take n) ec cc
                let (t, nt, m1) ← genStmt fuel st A S g (mt ++ post) ct
                let (e, ne, m2) ← genStmt fuel st A S g (me ++ post) ce
                ensure (nt == mt.length + post.length && ne == me.length + post.length)
                ok (.itePost n nd c t e) ms.length (m1.orElse fun _ => m2))
                (anchors ms (isAnchor fun s => (MSV.ite? s).isSome) "")
            else none
      | .varDecl _ _ none => ok .declNone 0 none
      | .varDecl ty x (some ce) =>
          let incDec : Unit → Option (GOut StC) := fun _ =>
            match incDecAdd1Target? ce with
            | some cp => firstSome (fun q => do
                let (_, _, _, _, _, es) ← unIncDecTail ((ms.drop q).take 6)
                let sc ← genSlot 12 st A S (ms.take q) es cp
                ok (.declIncDecSlot sc) (q + 6) none)
                (List.range (ms.length - 5))
            | none => none
          let fb32 : Unit → Option (GOut StC) := fun _ =>
            if isFB32Ty ty then
              match CV.castFB32? ce with
              | some ce' => viaAnchor letName x fun i s => do
                  let (_, e) ← MSV.letVar? s
                  (ge (ms.take i) e ce').map StC.declBindFB32
              | none =>
                  match CV.var? ce with
                  | some y => firstSome (fun i =>
                      if (S.locals[i]?.map fun l => l.c == y && l.fb32) == some true then
                        ok (.declAliasFB32 i) 0 none else none) (List.range S.locals.length)
                  | none => none
            else none
          -- the importer's own `let` for this declaration, when it is the next model statement
          let headLet : Unit → Option (GOut StC) := fun _ => do
            let s ← ms.head?
            let (_, e) ← MSV.letVar? s
            let _ ← MV.lvar? e
            (ge [] e ce).bind fun c => ok (StC.declBind c) 1 none
          let direct := fun _ => firstSome (fun c => ok c 0 none)
            ((([EnvW.sender, EnvW.self] ++ ((constWord? ce).map EnvW.lit).toList ++
                (match ce with | .immutable n => [EnvW.imm n] | _ => [])).filterMap
                fun w => (ge [] w.mexpr ce).map (StC.declEnv w)) ++
              (S.locals.flatMap fun l => [Expr.localVar l.m, Expr.param l.m]).filterMap
                (fun me => (ge [] me ce).map (StC.declAlias me)) ++
              ((List.range S.envs.length).filterMap fun i =>
                (S.envs[i]?).bind fun ew => (ge [] ew.2.mexpr ce).map (StC.declEnv ew.2)))
          let arrRead : Unit → Option (GOut StC) := fun _ =>
            if !isFB32Ty ty || ms.length < 8 then none else
            match ce with
            | .index cp (.var ci) =>
                firstSome (fun q => do
                  let (_, _, _, _, _, _, _, es, mIdx) ← unArrayElemReadTail ((ms.drop q).take 8)
                  let li ← (List.range S.locals.length).find? fun k =>
                    (S.locals[k]?.map fun l => l.c == ci && !l.fb32 && l.m == mIdx) == some true
                  let sc ← genSlot 12 st A S (ms.take q) es cp
                  ok (.declArrayElemFB32 sc li) (q + 8) none)
                  (List.range (ms.length - 7))
            | _ => none
          (((((arrRead ()).orElse incDec).orElse fb32).orElse headLet).orElse direct).orElse fun _ => viaAnchor letName x fun i s => do
            let (_, e) ← MSV.letVar? s
            (ge (ms.take i) e ce).map StC.declBind
      | .captureReturn [_] (.block [.returnValues [.word _]]) =>
          (ok .captureLit 0 none).orElse fun _ => ok .captureLitFB 0 none
      | .captureReturn [] (.block ss) => do
          ensure (ms.length ≤ 120)
          let (b, n, _) ← genStmt fuel st A S .calleeVoid ms (.block ss)
          ok (.captureVoid b) n none
      | .captureReturn _ (.internalCall _ g' args) => do
          let G ← st.lk g'
          let as ← argVars args
          let srcs ← argSrcs S as
          let SG := calleeScope G.params srcs none S.smallArr S.consts
          if G.returns.isEmpty then do
            let SGv := calleeScope G.params srcs S.fmp S.smallArr S.consts
            let (b, n, _) ← genStmt fuel { st with checked := true } A SGv .calleeVoid ms G.body
            ok (.callVoid srcs b) n none
          else match G.returns with
          | [b1, b2] => do
              let k1 := tyBits b1.ty
              let k2 := tyBits b2.ty
              let (b, n, m) ← genStmt fuel st A SG (.calleeTwo k1 k2) ms G.body
              match m with
              | some (.bind2 m1 m2) => ok (.callTwo m1 m2 k1 k2 srcs b) n none
              | _ => none
          | _ =>
            let isPtr := (oneRet? G.returns).any (·.isStorageRef)
            let rname := ((oneRet? G.returns).map (·.name)).getD ""
            if isPtr then (do
              let SR := (calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef rname
              let (b, n, m) ← genStmt fuel st A SR (.calleePtr rname) ms G.body
              let (m, lay) ← match m with
                | some (.ptr x lay) => some (x, lay)
                | _ => do
                    let o ← chkStmt st A SR (.calleePtr rname "" .bytes) b (ms.take n) G.body
                    let p ← o.S.ptrs.find? (·.c == rname)
                    let x ← p.src
                    some (x, p.layout)
              ok (.callPtr m lay srcs b) n none)
            else
              let kek : Option (GOut StC) := do
                let _ ← keccakBodyParts? G.params G.body
                let (pv, _) ← ms[0]? >>= MSV.letVar?
                let (qv, _) ← ms[1]? >>= MSV.letVar?
                let (hv, _) ← ms[5 + srcs.length]? >>= MSV.letVar?
                ok (.callKeccakEncode pv qv hv srcs) (6 + srcs.length) none
              let bits := retBits G
              let one : Unit → Option (GOut StC) := fun _ => do
                let (b, n, m) ← genStmt fuel st A SG (.calleeOne bits) ms G.body
                match m with
                | some (.bind x) =>
                    -- the narrowest width the callee's return is checked at
                    let w := ((narrowWidths.filter (· < bits)).find? fun w =>
                      (chkStmt st A SG (.callee [(.localVar x, w)]) b (ms.take n) G.body).isSome).getD bits
                    ok (.callOne x w srcs b) n none
                | _ => none
              let named : Unit → Option (GOut StC) := fun _ => do
                let b ← oneRet? G.returns
                -- plausibility: the importer initialises the named return (`value := 0`)
                let _ ← ms.find? fun s => match MSV.letVar? s with
                  | some (x, e) => x == b.name && MV.lit? e == some 0
                  | none => false
                let SN := { calleeScopeN G.params srcs b.name with smallArr := S.smallArr }
                let (c, n, m) ← genStmt fuel st A SN (.calleeOne bits) ms G.body
                let mg := match m with | some (.bind x) => x | _ => ""
                let o ← chkStmt st A SN (.callee [(.localVar mg, bits)]) c (ms.take n) G.body
                let l ← o.S.locals.find? (·.c == b.name)
                let w := if mg == "" then l.bits else
                  ((narrowWidths.filter (· < bits)).find? fun w =>
                    (chkStmt st A SN (.callee [(.localVar mg, w)]) c (ms.take n) G.body).isSome).getD bits
                ok (.callNamed (if mg == "" then l.m else mg) w srcs c) n none
              ((kek.orElse one).orElse fun _ => do
                let (b, n, m) ← genStmt fuel st A SG (.calleeEnv bits) ms G.body
                match m with
                | some (.env w) => ok (.callEnv w bits srcs b) n none
                | _ => none).orElse named
      | _ => none

/-- List certificates, consuming a prefix of the model stream. -/
def genList (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode)
    (ms : List MStmt) (ss : List CStmt) : Option (GOut LC) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match ss with
      | [] => some (.nil, 0, none)
      | s :: ss' =>
          let viaGetter : Option (GOut LC) := do
            let (raw, S', ms', ss'') ← getterScope st S ms ss
            let (rest, n, m) ← genList fuel st A S' g ms' ss''
            some (LC.getter raw rest, n + 1, m)
          let direct : Unit → Option (GOut LC) := fun _ => do
            let (h, n, m) ← genStmt fuel st A S g ms s
            let o ← chkStmt st A S (g.md m) h (ms.take n) s
            if o.ft && !o.rv then do
              let (t, n2, m2) ← genList fuel st A o.S g (ms.drop n) ss'
              some (LC.cons n h t, n + n2, m2.orElse fun _ => m)
            else if !o.ft then some (LC.exit h, n, m)
            else none
          let viaMlet : Unit → Option (GOut LC) := fun _ => do
            let m0 ← ms.head?
            let (t, e) ← MSV.letVar? m0
            firstSome (fun x => do
              let c ← genExpr 24 st A S [] e (.var x)
              let (b, nr) ← chkExpr st A S c [] e (.var x)
              if nr then do
                let (rest, n, m) ← genList fuel st A (S.addLocal ⟨t, x, b, false⟩) g ms.tail ss
                some (LC.mlet x c rest, n + 1, m)
              else none) (S.locals.map (·.c) ++
                ((S.envs.filter fun p => p.1 == t ||
                  match MV.lit? e, p.2 with
                  | some v, .lit v' => v == v' && S.locals.all (·.c != p.1)
                  | _, _ => false).take 1).map (·.1))
          let viaDead : Unit → Option (GOut LC) := fun _ => do
            let m0 ← ms.head?
            let (t, e) ← MSV.letVar? m0
            let isSlot := match s with
              | .storageAliasAssignSlot _ _ _ => true
              | .skip => match g with
                  | .entry _ => MV.lit? e == some 0 && !(ss'.head?.any CV.isSkip) &&
                      !(asgL ms.tail).contains t
                  | _ => false
              | _ => (unGetterPrelude ss).isSome
            ensure isSlot
            if totalE e && !(S.mnames.contains t) then do
              let (rest, n, m) ← genList fuel st A S g ms.tail ss
              some (LC.dlet rest, n + 1, m)
            else none
          -- a guard `ifElse c t skip` folded into the model's `ite`
          let viaMerge : Unit → Option (GOut LC) := fun _ => do
            let (cc, ct, ce) ← CV.ifElse? s
            if !CV.isSkip ce then none else
            firstSome (fun i => do
              let m0 ← ms[i]?
              let (ec, mt, me) ← MSV.ite? m0
              let pre := ms.take i
              let nmax := (pre.reverse.takeWhile fun s => (deadLet? s).isSome).length
              firstSome (fun nd => do
                let n := i - nd
                let c ← genExpr 24 st A S (ms.take n) ec cc
                let (t, kt, _) ← genStmt fuel st A S g mt ct
                -- the model's `else` branch alone first (a callee's slice ends at the `ite`)
                let ret1 : Option (GOut LC) := match ss', me.getLast? >>= bindName with
                  | [.returnValues [ce1]], some m => do
                      let c1 ← genExpr 24 st A S me (.localVar m) ce1
                      let h := if (CV.var? ce1).isSome then StC.retCalleeVar c1 else StC.retCallee c1
                      some (LC.iteMerge n nd c kt t (LC.exit h), i + 1, some (.bind m))
                  | _, _ => none
                let alone : Unit → Option (GOut LC) := fun _ => do
                  let (rest, j, m2) ← genList fuel st A S g me ss'
                  if j == me.length then some (LC.iteMerge n nd c kt t rest, i + 1, m2) else none
                (ret1.orElse alone).orElse fun _ => do
                  let (rest, j, m2) ← genList fuel st A S g (me ++ ms.drop (i + 1)) ss'
                  if j < me.length then none else
                  some (LC.iteMerge n nd c kt t rest, i + 1 + (j - me.length), m2))
                (List.range (nmax + 1)))
              (anchors ms (isAnchor fun s => (MSV.ite? s).isSome) "")
          let viaHoist : Unit → Option (GOut LC) := fun _ =>
            match ms, ss with
            | m0 :: m1 :: post, s0 :: s1 :: ss' => do
                let (r, e0) ← MSV.letVar? m0
                let (ec, mt, me) ← MSV.ite? m1
                let (ty, h2, oe) ← CV.varDecl? s0
                let ce0 ← oe
                let (cc, ct, ce) ← CV.ifElse? s1
                let c0 ← CV.var? ce0
                let m0n ← MV.lvar? e0
                let neg ← match cc with
                  | .var v => if v == h2 then some false else none
                  | .unary .logicalNot (.var v) => if v == h2 then some true else none
                  | _ => none
                let tyOk := match ty with | .bool => true | _ => false
                ensure (tyOk && CV.isSkip ce && MV.lvar? ec == some m0n &&
                  (if neg then mt else me).isEmpty)
                let idx ← (List.range S.locals.length).find? fun i =>
                  match S.locals[i]? with
                  | some l => l.m == m0n && l.c == c0 && !l.fb32 && l.bits ≤ 1
                  | none => false
                let S1 := (S.dropC h2).addLocal ⟨r, h2, 1, false⟩
                let Sct := (S.dropC h2).addEnv (h2, .lit (if neg then 0 else 1))
                let br := if neg then me else mt
                let (b, nb, _) ← genStmt fuel st A Sct g br ct
                ensure (nb == br.length)
                let ob ← chkStmt st A Sct (g.md none) b br ct
                ensure (ob.ft && !ob.rv)
                let (rest, nr, mr) ← genList fuel st A (S1.meet ob.S) g post ss'
                some (LC.iteHoist neg idx b rest, nr + 2, mr)
            | _, _ => none
          let viaDeadGuard : Unit → Option (GOut LC) := fun _ =>
            match ms with
            | .ite (.lt (.localVar m) (.literal k)) [] [.panicCode (.literal 33)] :: ms' => do
                let idx ← (List.range S.locals.length).find? fun i =>
                  match S.locals[i]? with
                  | some l => l.m == m && decide (2 ^ l.bits ≤ k) && decide (k < 2 ^ 256)
                  | none => false
                let (rest, n, mr) ← genList fuel st A S g ms' ss
                some (LC.deadGuard idx rest, n + 1, mr)
            | _ => none
          let viaIteNotCall : Unit → Option (GOut LC) := fun _ => do
            let (_, _, pC, _, vC, _, gN, ct, ce) ← CV.iteNotCallStmts? ss
            let k ← (List.range ms.length).find? fun i =>
              match ms[i]? with | some (.ite _ _ _) => true | _ => false
            let msP := ms.take (k + 1)
            let (pre, _, me0, _, mt, me) ← CV.iteNotCallModel? msP
            let pi ← (List.range S.ptrs.length).find? fun i =>
              (S.ptrs[i]?.map (·.c == pC)).getD false
            let li ← (List.range S.locals.length).find? fun i =>
              (S.locals[i]?.map (fun l => l.c == vC && l.fb32)).getD false
            let p ← S.ptrs[pi]?
            let l ← S.locals[li]?
            let G ← st.lk gN
            let ce0 ← CV.neZeroRetBody? G.body
            let Sg := calleeScope G.params [.ptr p, .loc l] none S.smallArr S.consts
            let ec ← genExpr 32 st A Sg pre me0 ce0
            let (t, nt, mtM) ← genStmt fuel st A { S with fmp := none } g mt ct
            ensure (nt == mt.length)
            let (eB, ne, meM) ← genStmt fuel st A { S with fmp := none } g me ce
            ensure (ne == me.length)
            let rm := mtM.orElse fun _ => meM
            let c := LC.iteNotCallEq0 pi li ec t eB
            let _ ← chkList st A S (g.md rm) c msP ss
            some (c, k + 1, rm)
          ((((((viaGetter.orElse viaHoist).orElse viaDeadGuard).orElse viaIteNotCall).orElse direct).orElse viaMlet).orElse viaMerge).orElse viaDead
end

/-! ## Function level -/

/-- The guards of an entry prologue, read off the model body. -/
def readGuards : List MStmt → List (Nat × Nat)
  | m :: ms => match MSV.ite? m with
      | some (c, [], [_]) => match MV.lt? c with
          | some (cd, lim) => match MV.cdload? cd >>= MV.lit?, MV.lit? lim >>= powWidth with
              | some off, some b => ((off - 4) / 32, b) :: readGuards ms
              | _, _ => []
          | none => []
      | _ => []
  | [] => []

/-- The prologue, if the model body starts with one, and whether it stores the free-memory
    pointer first. -/
def readPrologue (body : List MStmt) : Option (List (Nat × Nat)) × Bool :=
  match body with
  | m :: ms => match MSV.mstore? m with
      | some (a, v) => if MV.lit? a == some 64 && MV.lit? v == some 128 then
          (some (readGuards ms), true) else (none, true)
      | none => match readGuards body with
          | [] => (none, true)
          | gs => (some gs, false)
  | [] => (none, true)

def wordSolType : Ty → SolType
  | .address => .address
  | .bool => .bool
  | .fixedBytes n => .bytesN n
  | _ => .uintN 256

/-- Model statements that use the scratch-memory Keccak (a mapping read). -/
def usesKeccak : List MStmt → Bool
  | [] => false
  | s :: ss => (match MSV.letVar? s with
      | some (_, e) => (MV.keccak? e).isSome
      | none => false) || usesKeccak ss

/-- Model statements that use 32-byte scratch-memory Keccak (dynamic storage array). -/
def usesArrayKeccak : List MStmt → Bool
  | [] => false
  | s :: ss => (match s with
      | .letVar _ (.keccak256 (.literal 0) (.literal 32)) => true
      | _ => false) || usesArrayKeccak ss

/-- Constant dynamic-array base slots referenced by `mstore(0, es)` in `deep`. -/
def collectSmallArraySlots (deep : List MStmt) : List Nat :=
  let rawMap : List (String × Nat) := deep.filterMap fun s => match s with
    | .letVar x (.literal n) => if x.startsWith "raw_slot" then some (x, n) else none
    | _ => none
  let rec evalC : MExpr → Option Nat
    | .literal n => some n
    | .localVar x => (rawMap.find? (·.1 == x)).map (·.2)
    | .add a (.literal k) => (evalC a).map (· + k)
    | _ => none
  let rec go : List MStmt → List Nat
    | .mstore (.literal 0) es :: .letVar _ (.keccak256 (.literal 0) (.literal 32)) :: rest =>
        (evalC es).toList ++ go rest
    | _ :: rest => go rest
    | [] => []
  (go deep).eraseDups

/-- Whether a model expression reads `block.timestamp`. -/
def exprUsesTime : MExpr → Bool
  | .blockTimestamp => true
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .eq a b | .lt a b | .gt a b
  | .ge a b | .le a b | .bitAnd a b | .bitOr a b | .bitXor a b | .shl a b | .shr a b
  | .logicalAnd a b | .logicalOr a b => exprUsesTime a || exprUsesTime b
  | .logicalNot a | .bitNot a | .storageArrayElement _ a => exprUsesTime a
  | _ => false

/-- Model statements that read `block.timestamp`. -/
def usesTime : List MStmt → Bool
  | [] => false
  | s :: ss => (match s with
      | .letVar _ e | .assignVar _ e | .return e => exprUsesTime e
      | .setStorageArrayElement _ i v => exprUsesTime i || exprUsesTime v
      | .ite c _ _ => exprUsesTime c
      | .requireError c _ args => exprUsesTime c || args.any exprUsesTime
      | .emit _ args | .returnValues args => args.any exprUsesTime
      | _ => false) || usesTime ss

/-- The model's statements, branches included (to a bounded depth). -/
def deepStmts : Nat → List MStmt → List MStmt
  | 0, _ => []
  | _, [] => []
  | f + 1, s :: ss => s :: ((match MSV.ite? s with
      | some (_, t, e) => deepStmts f t ++ deepStmts f e
      | none => []) ++ deepStmts f ss)

/-- The width of a value-typed model event parameter. -/
def evBits : ParamType → Nat
  | .address => 160
  | .bool => 1
  | .uint8 => 8
  | .uint16 => 16
  | .uintN n => n
  | _ => 256

/-- The events a body emits, with the declared widths of their parameters. -/
def emittedEvents (evs : List EventDef) (deep : List MStmt) : List (String × List Nat) :=
  (deep.filterMap MSV.emit?).filterMap fun e =>
    (evs.find? (·.name == e.1)).map fun d => (d.name, d.params.map (evBits ·.ty))

/-- Whether a model body contains a `keccak256(ptr, len)` call from `abi.encode(…)`. -/
def usesWordEncodeKeccak : List MStmt → Bool
  | [] => false
  | s :: ss => (match MSV.letVar? s with
      | some (_, .keccak256 (.localVar _) (.literal _)) => true
      | _ => false) || usesWordEncodeKeccak ss

/-- Whether a model body writes a `~0xff` bool lane via `bitOr (bitAnd _ _) _`. -/
def usesBoolLaneWrite : List MStmt → Bool
  | [] => false
  | s :: ss => (match MSV.setRaw? s with
      | some (_, _, .bitOr (.bitAnd _ (.literal mask)) _) => mask == 2 ^ 256 - 256
      | _ => false) || usesBoolLaneWrite ss

/-- Whether a model body contains any raw storage write other than a `~0xff` bool lane write. -/
def hasNonBoolSetRaw : List MStmt → Bool
  | [] => false
  | s :: ss => (match MSV.setRaw? s with
      | some (_, _, .bitOr (.bitAnd _ (.literal mask)) _) => mask != 2 ^ 256 - 256
      | some _ => true
      | none => false) || hasNonBoolSetRaw ss

/-- **The generator.** -/
def genFn (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : DFnCert :=
  let (guards, fmp) := readPrologue body
  let gs := guards.getD []
  let params : List LocalLink := (List.range cfn.params.length).zip cfn.params |>.map fun ip =>
    let bits := match gs.find? (·.1 == ip.1) with
      | some g => g.2
      | none => if tyEqB ip.2.ty .address then 160 else 256
    ⟨ip.2.name, ip.2.name, bits, false⟩
  let rets := cfn.returns.map fun b => wordSolType b.ty
  let rest := (chkPrologue guards fmp body).getD []
  -- a void function that always exits (e.g. `revert()`) has no trailing `stop`
  let void := cfn.returns.isEmpty && rest.getLast?.map MSV.isStop == some true
  let ms := if void then rest.dropLast else rest
  let S0 : DScope := { locals := params, fmp := if guards.isSome && fmp then some 128 else none }
  let deep := deepStmts 1000 body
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
  let A : DAssume := ⟨usesKeccak deep, reqs, reverts, events, imms, usesTime deep,
    usesWordEncodeKeccak deep, cleanBool, false, []⟩
  let b := ((genStmt 128 st A S0 (.entry (rets.map retSpec)) ms cfn.body).map (·.1)).getD .skip
  { guards, fmp, void, params, rets, assume := A, body := b }

end VeritySolidCore.Direct
