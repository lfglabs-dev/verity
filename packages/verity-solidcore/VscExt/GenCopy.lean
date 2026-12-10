-- Generic library content. See README.md, section "Model copy links (v6)".
import VscExt.GenPtr6
import VscExt.CopyLink

/-!
# Certificate generator for the copy-link layer (`VscExt.GenCopy`)

Untrusted, like `VscExt.GenPtr6`: it proposes `SQ` / `LQ` certificates that `chkSQ` / `chkLQ` then
decide. It has the same bounded candidates per statement as `genSP6`. After a candidate passes, the
generator wraps it with every copy link its model slice offers (`wrapCopies`). That is one pass
over the slice's top-level `letVar x := localVar/param m`, for a link of `m` in the output scope.
Each copy is re-checked by `copyOK`.
-/

namespace VscExt

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- Wrap `c` (output scope `S'`, slice `ms`) with every copy link `copyOK` accepts, in slice order. -/
def wrapCopies (c : SQ) (S' : DScope) (ms : List VeritySolidCore.Direct.MStmt) : SQ × DScope :=
  (List.range ms.length).foldl (fun (acc : SQ × DScope) np =>
    let (c, S) := acc
    match ms[np]?.bind copyOf? with
    | some (_, m) =>
        match S.locals.findIdx? (fun l => l.m == m) with
        | some li =>
            match copyOK S ms np li with
            | some k => (.copy c np li, S.addLocal k)
            | none => acc
        | none => acc
    | none => acc) (c, S')

/-- Whether a certificate carries a copy link at its head. -/
def SQ.isCopy : SQ → Bool
  | .copy _ _ _ => true
  | _ => false

mutual
/-- All candidate `SQ` certificates for `cs` against a prefix of `ms` (bounded list). -/
def genSQ (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : List (SQ × Nat) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
      let flat : List (SQ × Nat) :=
        ((match genStmt 64 st A S g ms cs with
          | some (c, n, _) => [(SP.lib c, n)]
          | none => []) ++ extraCands st A S md ms cs).map fun (c, n) => (SQ.sp c, n)
      let structural : List (SQ × Nat) :=
        if !hasPtr st 64 cs then [] else
        match cs with
        | .storageAliasAssignFrom _ y => ((ptrIdx? S y).map fun i => (SQ.sp (.assignFrom i), 0)).toList
        | .block ss => ((genLQ fuel st A S g md ms ss).map fun (l, n) => (SQ.block l, n)).toList
        | .captureReturn [_] (.internalCall [_] fn args) =>
            (do
              let G ← st.lk fn
              let as ← argVars args
              let srcs ← argSrcs S as
              let b ← match G.returns with | [b] => some b | _ => none
              let SR := (calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name
              (genSQ fuel st A SR (.calleePtr b.name) (.calleePtr b.name "" .bytes) ms G.body).findSome?
                fun (body, n) => do
                  let o ← chkSQ st A SR (.calleePtr b.name "" .bytes) body (ms.take n) G.body
                  let p ← o.S.ptrs.find? (fun (q : PtrLink) => q.c == b.name)
                  let m ← p.src
                  some (SQ.callPtr m p.layout srcs body, n)).toList
        | _ => []
      (flat ++ structural).flatMap fun (c, n) =>
        match chkSQ st A S md c (ms.take n) cs with
        | some o =>
            let (c', _) := wrapCopies c o.S (ms.take n)
            if c'.isCopy then [(c', n), (c, n)] else [(c, n)]
        | none => []

/-- The first `LQ` certificate whose every statement and remainder succeed (bounded backtracking). -/
def genLQ (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (ss : List CStmt) : Option (LQ × Nat) :=
  match fuel, ss with
  | _, [] => some (.nil, 0)
  | 0, _ :: _ => none
  | fuel + 1, s :: ss =>
      (genSQ fuel st A S g md ms s).findSome? fun (c, n) => do
        let o ← chkSQ st A S md c (ms.take n) s
        if o.ft && !o.rv then
          let (t, k) ← genLQ fuel st A o.S g md (ms.drop n) ss
          some (.cons n c t, n + k)
        else none
end

/-- Propose a byte-level `StW.ptrq`-ready certificate for one statement and its model prefix length. -/
def genPtrStmtQ (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option (SQ × Nat) :=
  if !hasPtr st 64 cs then none else
    (genSQ 48 st A S g md ms cs).findSome? fun (c, n) =>
      (chkSQ st A S md c (ms.take n) cs).map fun _ => (c, n)

end VscExt
