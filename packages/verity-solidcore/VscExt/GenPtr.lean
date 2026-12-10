-- Generic library content. See README.md, section "Pointer getters (v5)".
import VscExt.PtrGet
import VeritySolidCore.Direct.Gen

/-!
# A certificate generator for the pointer-getter layer (`VscExt.GenPtr`)

Untrusted: it proposes an `SP` / `LP` certificate, which `chkSP` / `chkLP` then decide. Per statement:
the library's generator (`genStmt`, as `SP.lib`) if it covers the whole model slice; otherwise
`storageAliasAssignFrom` (`SP.assignFrom`, the pointer index looked up), a block (`SP.block`), or a
pointer-returning call (`SP.callPtr`, the callee body generated recursively, `m` / `lay` read off the
final link of the named return). Lists: a statement with no pointer construct takes the library generator's own model length;
only a pointer statement's split is searched (every model prefix, fuel-bounded).
-/

namespace VscExt

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- The pointer index of local `y`. -/
def ptrIdx? (S : DScope) (y : String) : Option Nat := S.ptrs.findIdx? (·.c == y)

/-- Syntactic pre-filter (search pruning only; the checker decides): does `cs` contain a
    `storageAliasAssignFrom` or a call of a callee whose single return is a storage pointer? -/
def hasPtr (st : DStatic) : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .storageAliasAssignFrom _ _ => true
  | _ + 1, .captureReturn [_] (.internalCall [_] fn _) =>
      match st.lk fn with
      | some G => match G.returns with | [b] => b.isStorageRef | _ => false
      | none => false
  | k + 1, .block ss => ss.any (hasPtr st k)
  | _ + 1, _ => false

mutual
/-- Propose an `SP` certificate for `cs` against the whole model slice `ms`. -/
def genSP (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option SP :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let lib : Option SP := do
        let (c, n, _) ← genStmt 64 st A S g ms cs
        if n == ms.length then some (.lib c) else none
      match lib with
      | some c => some c
      | none =>
          if !hasPtr st 64 cs then none else
          match cs with
          | .storageAliasAssignFrom _ y => (ptrIdx? S y).map .assignFrom
          | .block ss => (genLP fuel st A S g md ms ss).map .block
          | .captureReturn [_] (.internalCall [_] fn args) => do
              let G ← st.lk fn
              let as ← argVars args
              let srcs ← argSrcs S as
              let b ← match G.returns with | [b] => some b | _ => none
              let SR := (calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name
              let body ← genSP fuel st A SR (.calleePtr b.name) (.calleePtr b.name "" .bytes) ms G.body
              let o ← chkSP st A SR (.calleePtr b.name "" .bytes) body ms G.body
              let p ← o.S.ptrs.find? (·.c == b.name)
              let m ← p.src
              some (.callPtr m p.layout srcs body)
          | _ => none

/-- Propose an `LP` certificate (every model split tried, in order). -/
def genLP (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (ss : List CStmt) : Option LP :=
  match fuel, ss with
  | _, [] => if ms.isEmpty then some .nil else none
  | 0, _ :: _ => none
  | fuel + 1, s :: ss =>
      -- a statement with no pointer construct: the library generator's own consumption, no search
      if !hasPtr st 64 s then do
        let (c, n, _) ← genStmt 64 st A S g ms s
        let o ← chkSP st A S md (.lib c) (ms.take n) s
        if o.ft && !o.rv then
          let t ← genLP fuel st A o.S g md (ms.drop n) ss
          some (.cons n (.lib c) t)
        else none
      else
      firstSome (fun n => do
        let c ← genSP fuel st A S g md (ms.take n) s
        let o ← chkSP st A S md c (ms.take n) s
        if o.ft && !o.rv then
          let t ← genLP fuel st A o.S g md (ms.drop n) ss
          some (.cons n c t)
        else none) (List.range (ms.length + 1))
end

mutual
/-- Prefix form (no split search): propose an `SP` certificate for `cs` against a PREFIX of `ms`,
    returning the number of model statements it consumes. -/
def genSPpre (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option (SP × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let lib : Option (SP × Nat) := do
        let (c, n, _) ← genStmt 64 st A S g ms cs
        let _ ← chkSP st A S md (.lib c) (ms.take n) cs
        some (.lib c, n)
      match lib with
      | some r => some r
      | none =>
          if !hasPtr st 64 cs then none else
          match cs with
          | .storageAliasAssignFrom _ y => (ptrIdx? S y).map fun i => (.assignFrom i, 0)
          | .block ss => (genLPpre fuel st A S g md ms ss).map fun (l, n) => (.block l, n)
          | .captureReturn [_] (.internalCall [_] fn args) => do
              let G ← st.lk fn
              let as ← argVars args
              let srcs ← argSrcs S as
              let b ← match G.returns with | [b] => some b | _ => none
              let SR := (calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name
              let (body, n) ← genSPpre fuel st A SR (.calleePtr b.name) (.calleePtr b.name "" .bytes) ms G.body
              let o ← chkSP st A SR (.calleePtr b.name "" .bytes) body (ms.take n) G.body
              let p ← o.S.ptrs.find? (·.c == b.name)
              let m ← p.src
              some (.callPtr m p.layout srcs body, n)
          | _ => none

/-- Prefix form of `genLP`: statements in order, each consuming its own prefix. -/
def genLPpre (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (ss : List CStmt) : Option (LP × Nat) :=
  match fuel, ss with
  | _, [] => some (.nil, 0)
  | 0, _ :: _ => none
  | fuel + 1, s :: ss => do
      let (c, n) ← genSPpre fuel st A S g md ms s
      let o ← chkSP st A S md c (ms.take n) s
      if o.ft && !o.rv then
        let (t, k) ← genLPpre fuel st A o.S g md (ms.drop n) ss
        some (.cons n c t, n + k)
      else none
end

/-- Propose a byte-level `StZ.ptr`-ready certificate for one statement and the model prefix length
    (prefix form: no split search). -/
def genPtrStmt (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option (SP × Nat) :=
  if !hasPtr st 64 cs then none else do
    let (c, n) ← genSPpre 48 st A S g md ms cs
    let _ ← chkSP st A S md c (ms.take n) cs
    some (c, n)

end VscExt
