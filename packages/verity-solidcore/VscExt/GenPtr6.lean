-- Generic library content. See README.md, section "Pointer getters (v5)" / "v6 generator".
import VscExt.GenPtr

/-!
# The v6 certificate generator for the pointer-getter layer (`VscExt.GenPtr6`)

Untrusted, additive over `VscExt.GenPtr` (whose oleans are frozen): it proposes `SP` / `LP`
certificates that `chkSP` / `chkLP` then decide. It differs from `GenPtr`'s prefix form in two ways.

* **Bounded alternatives per statement.** Each statement gets a short candidate list: the library
  generator's own reading, then two extra proposals.
  - `assignBind` for `x = e` against a model statement that binds a name (`letVar` / `assignVar`).
    This is the library's own proved rule: the SolidCore local is relinked to the model's fresh
    binding, and the cleaned value is checked by `chkExpr`.
  - A structural `require` certificate for a field check through a storage pointer. It mirrors the
    model's chain of `letVar`s and masks down to the packed / scalar member read.
  A list takes the first candidate whose remainder also succeeds. Extra candidates are offered only
  for those two statement shapes, so the search stays small.
* **No split search** (as `genSPpre`): every candidate reports its own model length.
-/

namespace VscExt

open Compiler.CompilationModel
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- The raw storage field read somewhere in a model expression (first `storageArrayElement`). -/
def rawOf : Nat → VeritySolidCore.Direct.MExpr → Option String
  | 0, _ => none
  | _ + 1, .storageArrayElement raw _ => some raw
  | k + 1, .bitAnd a b => (rawOf k a).orElse fun _ => rawOf k b
  | k + 1, .shr a b => (rawOf k a).orElse fun _ => rawOf k b
  | _ + 1, _ => none

/-- `k` with `n = 2 ^ k - 1`, if any (`k ≤ 256`). -/
def maskBits? (n : Nat) : Option Nat :=
  (List.range 257).find? fun k => n == 2 ^ k - 1

/-- A member read through a storage pointer: `y.f` against the model expression `e`
    (candidates decided by `chkExpr`). -/
def ptrMemberCands (S : DScope) (e : VeritySolidCore.Direct.MExpr) (ce : CExpr) : List ECert :=
  match ce, rawOf 16 e with
  | .index (.var y) (.word ord), some raw =>
      (List.range S.ptrs.length).flatMap fun pi =>
        match S.ptrs[pi]? with
        | some p =>
            if p.c != y then [] else
            match memberAt p.layout ord with
            | some (off, lay) =>
                let sc : SCert := if off == 0 then .member0 (.root pi) else .member (.root pi)
                match packedOf lay with
                | some (o, b, _) => [.packed raw o b sc]
                | none => [.scalarRead raw 20 sc, .scalarRead raw 32 sc]
            | none => []
        | none => []
  | _, _ => []

/-- A left operand: the library's expression generator, else the model's `letVar` / mask chain
    down to a pointer member read. Every proposal is checked by `chkExpr`. -/
def genChain (st : DStatic) (A : DAssume) (S : DScope) :
    Nat → List VeritySolidCore.Direct.MStmt → VeritySolidCore.Direct.MExpr → CExpr → Option ECert
  | 0, _, _, _ => none
  | fuel + 1, pre, e, ce =>
      let ok (c : ECert) : Option ECert := (chkExpr st A S c pre e ce).map fun _ => c
      let lib := (genExpr 64 st A S pre e ce).bind ok
      let viaLet : Option ECert := match e, pre.getLast? with
        | .localVar t, some last => do
            let (t', e') ← MSV.letVar? last
            if t != t' then none else
            let c ← genChain st A S fuel pre.dropLast e' ce
            ok (.letT c)
        | _, _ => none
      let viaMask : Option ECert := match e with
        | .bitAnd e' (.literal n) => do
            let k ← maskBits? n
            let c ← genChain st A S fuel pre e' ce
            ok (.mask k c)
        | _ => none
      let viaPtr : Option ECert := (ptrMemberCands S e ce).findSome? ok
      lib.orElse fun _ => viaLet.orElse fun _ => viaMask.orElse fun _ => viaPtr

/-- A condition: a let-bound condition, or a comparison whose left operand is a chain (`nl` tried). -/
def genCond (st : DStatic) (A : DAssume) (S : DScope) :
    Nat → List VeritySolidCore.Direct.MStmt → VeritySolidCore.Direct.MExpr → CExpr → Option ECert
  | 0, _, _, _ => none
  | fuel + 1, pre, e, ce =>
      let ok (c : ECert) : Option ECert := (chkExpr st A S c pre e ce).map fun _ => c
      let viaLet : Option ECert := match e, pre.getLast? with
        | .localVar t, some last => do
            let (t', e') ← MSV.letVar? last
            if t != t' then none else
            let c ← genCond st A S fuel pre.dropLast e' ce
            ok (.letT c)
        | _, _ => none
      let viaCmp : Option ECert := match ce with
        | .binary _ a b =>
            [CmpK.ne, .eq, .ge, .le].findSome? fun k => do
              let (el, er) ← cmpM? k e
              (List.range (pre.length + 1)).findSome? fun nl => do
                let l ← genChain st A S 12 (pre.take nl) el a
                let r ← genExpr 64 st A S (pre.drop nl) er b
                ok (.cmp k nl l r)
        | _ => none
      viaLet.orElse fun _ => viaCmp

/-- Extra statement proposals: `assignBind` against a binding model head; a structural `require`. -/
def extraCands (st : DStatic) (A : DAssume) (S : DScope) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : List (SP × Nat) :=
  let keep (c : StC) (n : Nat) : List (SP × Nat) :=
    match chkSP st A S md (.lib c) (ms.take n) cs with
    | some _ => [(.lib c, n)]
    | none => []
  match cs with
  | .assign (.var _) ce =>
      match ms.head? with
      | some h =>
          match (MSV.letVar? h).orElse fun _ => MSV.assignVar? h with
          | some (_, e) =>
              match genExpr 64 st A S [] e ce with
              | some c => keep (.assignBind c) 1
              | none => []
          | none => []
      | none => []
  | .requireCustom cc _ _ =>
      -- the model's `requireError` at index `i` (the first one), its prefix the condition's prelude
      match ms.findIdx? (fun s => (MSV.requireError? s).isSome) with
      | some i =>
          match ms[i]? with
          | some s =>
              match MSV.requireError? s with
              | some (ec, _, _) =>
                  match genCond st A S 8 (ms.take i) ec cc with
                  | some c => keep (.require c) (i + 1)
                  | none => []
              | none => []
          | none => []
      | none => []
  | _ => []

mutual
/-- All candidate `SP` certificates for `cs` against a prefix of `ms` (bounded list). -/
def genSP6 (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : List (SP × Nat) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
      let lib : List (SP × Nat) :=
        match genStmt 64 st A S g ms cs with
        | some (c, n, _) =>
            match chkSP st A S md (.lib c) (ms.take n) cs with
            | some _ => [(.lib c, n)]
            | none => []
        | none => []
      let extra := extraCands st A S md ms cs
      let structural : List (SP × Nat) :=
        if !hasPtr st 64 cs then [] else
        match cs with
        | .storageAliasAssignFrom _ y => ((ptrIdx? S y).map fun i => (SP.assignFrom i, 0)).toList
        | .block ss => ((genLP6 fuel st A S g md ms ss).map fun (l, n) => (SP.block l, n)).toList
        | .captureReturn [_] (.internalCall [_] fn args) =>
            (do
              let G ← st.lk fn
              let as ← argVars args
              let srcs ← argSrcs S as
              let b ← match G.returns with | [b] => some b | _ => none
              let SR := (calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name
              (genSP6 fuel st A SR (.calleePtr b.name) (.calleePtr b.name "" .bytes) ms G.body).findSome?
                fun (body, n) => do
                  let o ← chkSP st A SR (.calleePtr b.name "" .bytes) body (ms.take n) G.body
                  let p ← o.S.ptrs.find? (fun (q : PtrLink) => q.c == b.name)
                  let m ← p.src
                  some (SP.callPtr m p.layout srcs body, n)).toList
        | _ => []
      lib ++ extra ++ structural

/-- The first `LP` certificate whose every statement and remainder succeed (bounded backtracking). -/
def genLP6 (fuel : Nat) (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (ss : List CStmt) : Option (LP × Nat) :=
  match fuel, ss with
  | _, [] => some (.nil, 0)
  | 0, _ :: _ => none
  | fuel + 1, s :: ss =>
      (genSP6 fuel st A S g md ms s).findSome? fun (c, n) => do
        let o ← chkSP st A S md c (ms.take n) s
        if o.ft && !o.rv then
          let (t, k) ← genLP6 fuel st A o.S g md (ms.drop n) ss
          some (.cons n c t, n + k)
        else none
end

/-- Propose a byte-level `StZ.ptr`-ready certificate for one statement and its model prefix length. -/
def genPtrStmt6 (st : DStatic) (A : DAssume) (S : DScope) (g : GMode) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : CStmt) : Option (SP × Nat) :=
  if !hasPtr st 64 cs then none else
    (genSP6 48 st A S g md ms cs).findSome? fun (c, n) =>
      (chkSP st A S md c (ms.take n) cs).map fun _ => (c, n)

end VscExt
