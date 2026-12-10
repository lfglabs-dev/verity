-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemCalls

/-!
# The v7 checker layer (`VscExt.CertM`)

ext-lib v6 (`StW` / `LCW`, `VscExt.CertW`) is frozen. `StM` / `LCM` embed every v1–v6 `StW`
certificate unchanged (`StM.w0` when `M = []`; `StM.w sp fuel c` across live memory structs via
`frameS` + L4) and add flat value-field memory-struct rules:
* `memDeclEmpty`, `memDeclZeros`: fresh unfrozen flat struct declaration;
* `memAliasShare`, `memAliasCopy`, `memAssignAlias`: alias creation, freezing BOTH names;
* `memLocalizeNoop`: `memoryLocalize` on an existing `memoryRef` link;
* `memFieldRead`: read-hoisting `x[i]` (with optional `uintCleanup`) into `S.locals`;
* `memFieldWrite`: in-place field write `x[i] = e` on an UNFROZEN link;
* `memCallCons`: L5 void consumer internal call with frozen memory-struct arguments;
* `memCallProd`: L6 fresh & unique producer internal call returning an unfrozen struct;
* `block`, `captureVoid`, and list combinators (`LCM.nil`, `LCM.item`, `LCM.last`).

`chkStM_sound` / `chkListM_sound` give `StmtOKM` / `StmtListOKM`, and `chkStM_sound_AE` recovers
the library's `StmtOKAE` when `M = []` and `declsOfM cs = declsOf cs`.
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

/-- Output of the v7 memory-struct statement/list checker. -/
structure OutM where
  S : DScope
  M : List MemLinkSpec
  cap : Nat
  keepE : Bool
  ft : Bool
  rv : Bool
  deriving Repr

mutual
/-- v7 statement certificate (strictly additive over v6 `StW`). -/
inductive StM where
  | w0 (c : StW)
  | w (sp : List String) (fuel : Nat) (c : StW)
  | memDeclEmpty (bits : List Nat)
  | memDeclZeros (fields : List (String × Nat))
  | memAliasShare
  | memAliasCopy (znames : List String)
  | memAssignAlias
  | memLocalizeNoop
  | memFieldRead
  | memFieldWrite (ec : ECert)
  | memCallCons (srcs : List MemArgSrc) (noAliasC : List String) (fuel : Nat) (body : StM)
  | memCallProd (srcs : List MemArgSrc) (noAliasC : List String) (fuel : Nat)
      (nPre : Nat) (pre : LCM) (rest : LCM)
  | block (b : LCM)
  | captureVoid (body : StM)
  deriving Repr

/-- v7 list certificate. -/
inductive LCM where
  | nil
  | item (n : Nat) (y : StM) (t : LCM)
  | last (y : StM)
  deriving Repr
end

mutual
def StM.usesValueCall : StM → Bool
  | .w0 c | .w _ _ c => c.usesValueCall
  | .memCallCons _ _ _ body | .captureVoid body => body.usesValueCall
  | .memCallProd _ _ _ _ pre rest => pre.usesValueCall || rest.usesValueCall
  | .block b => b.usesValueCall
  | _ => false

def LCM.usesValueCall : LCM → Bool
  | .nil => false
  | .item _ y t => y.usesValueCall || t.usesValueCall
  | .last y => y.usesValueCall
end

mutual
def StM.usesSafeERC20 : StM → Bool
  | .w0 c | .w _ _ c => c.usesSafeERC20
  | .memCallCons _ _ _ body | .captureVoid body => body.usesSafeERC20
  | .memCallProd _ _ _ _ pre rest => pre.usesSafeERC20 || rest.usesSafeERC20
  | .block b => b.usesSafeERC20
  | _ => false

def LCM.usesSafeERC20 : LCM → Bool
  | .nil => false
  | .item _ y t => y.usesSafeERC20 || t.usesSafeERC20
  | .last y => y.usesSafeERC20
end

/-! ## Helper matchers for `chkStM` -/

/-- Match either `captureReturn [] (internalCall [] g args)` or bare `internalCall [] g args`. -/
def matchConsCall? (cs : CStmt) : Option (Bool × String × List CExpr) :=
  match cs with
  | .captureReturn [] (.internalCall [] g args) => some (true, g, args)
  | .internalCall [] g args => some (false, g, args)
  | _ => none

/-- Match either `captureReturn [h] (internalCall [h] g args)` or bare `internalCall [h] g args`. -/
def matchProdCall? (cs : CStmt) : Option (Bool × String × String × List CExpr) :=
  match cs with
  | .captureReturn [h] (.internalCall [h'] g args) => if h == h' then some (true, h, g, args) else none
  | .internalCall [h] g args => some (false, h, g, args)
  | _ => none

/-- Boolean check that an optional statement is `returnValues [.var r]`. -/
def isRetVarB (r : String) : Option CStmt → Bool
  | some (.returnValues [.var x]) => x == r
  | _ => false

/-- Optional `uintCleanup b` width check for `memFieldRead`. -/
def fieldReadCleanOK (fb : Nat) : Option Nat → Bool
  | none => true
  | some b => decide (0 < b ∧ fb ≤ b ∧ b ≤ 256)

/-- Strip a trailing `returnValues [.var r]` from a producer's post-localize body. -/
def prodRestBody (r : String) (rest : List CStmt) : List CStmt :=
  if isRetVarB r rest.getLast? then rest.dropLast else rest

/-- Match `index (var x) (word i)` or `castOp uintCleanup b (index (var x) (word i))`. -/
def matchFieldRead? : CExpr → Option (String × Nat × Option Nat)
  | .index (.var x) (.word i) => some (x, i, none)
  | .castOp .uintCleanup b (.index (.var x) (.word i)) => some (x, i, some b)
  | _ => none

/-- Match a model binding statement `letVar m em` or `assignVar m em`. -/
def matchBindMStmt? : VeritySolidCore.Direct.MStmt → Option (Bool × String × VeritySolidCore.Direct.MExpr)
  | .letVar m em => some (false, m, em)
  | .assignVar m em => some (true, m, em)
  | _ => none

/-- Check that `ms` equals `fields.map fun p => .letVar p.1 (.literal 0)`. -/
def isLetZerosB : List (String × Nat) → List VeritySolidCore.Direct.MStmt → Bool
  | [], [] => true
  | (m, _) :: ps, .letVar m' (.literal 0) :: ms => m == m' && isLetZerosB ps ms
  | _, _ => false

/-- Check that `ms` equals `(znames.zip fs).map fun p => fieldCopyStmt p.1 p.2`. -/
def isFieldCopiesB : List String → List MemField → List VeritySolidCore.Direct.MStmt → Bool
  | [], [], [] => true
  | z :: zs, f :: fs, s :: ms =>
      let ok := match f.m, s with
        | none, .letVar z' (.literal 0) => z == z'
        | some src, .letVar z' (.localVar src') => z == z' && src == src'
        | _, _ => false
      ok && isFieldCopiesB zs fs ms
  | _, _, _ => false

/-- Check L4 on all other fields during an in-place write to `(x, i)`. -/
def l4FieldWriteB (M : List MemLinkSpec) (x : String) (i : Nat) (asgs : List String) : Bool :=
  M.all fun l =>
    (l.fields.zipIdx).all fun q =>
      if l.c == x && q.2 == i then true
      else match q.1.m with | none => true | some nm => !asgs.contains nm

/-! ## The v7 checker (`chkStM` / `chkListM`) -/

mutual
/-- **The v7 memory-struct statement checker.** -/
def chkStM (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (M : List MemLinkSpec)
    (cap : Nat) (sv : List String) (md : Mode) :
    StM → List VeritySolidCore.Direct.MStmt → CStmt → Option OutM
  | .w0 c, ms, cs =>
      if M.isEmpty && (declsOfM cs == declsOf cs) then
        (chkStW st A noAlias S cap sv md c ms cs).map fun o =>
          ⟨o.S, [], o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .w sp fuel c, ms, cs =>
      let spOK := sp.all (fun y => (S.ptrs.map (·.c)).contains y)
      let pList := memCnames M ++ sp
      if spOK && frameS st.table pList sp fuel cs &&
          (memMnames M).all (fun m => !(asgL ms).contains m) then
        (chkStW st A noAlias S cap sv md c ms cs).map fun o =>
          ⟨o.S, M, o.cap, o.keepE, o.ft, o.rv⟩
      else none
  | .memDeclEmpty bits, [], .memoryVarDecl ty x none =>
      if wordFlatTy ty && bits.length == tupleArity ty &&
          bits.all (fun b => decide (b ≤ 256)) &&
          !S.cnames.contains x && !(memCnames M).contains x then
        some ⟨S, ⟨x, bits.map (⟨none, ·⟩), false⟩ :: M, cap, true, true, false⟩
      else none
  | .memDeclEmpty _, _, _ => none
  | .memDeclZeros fields, ms, .memoryVarDecl ty x none =>
      if wordFlatTy ty && fields.length == tupleArity ty &&
          fields.all (fun p => decide (p.2 ≤ 256)) &&
          isLetZerosB fields ms &&
          !S.cnames.contains x && !(memCnames M).contains x &&
          fields.all (fun p => !S.mnames.contains p.1 && !(memMnames M).contains p.1 && !sv.contains p.1) then
        some ⟨S, ⟨x, fields.map (fun p => ⟨some p.1, p.2⟩), false⟩ :: M, cap, true, true, false⟩
      else none
  | .memDeclZeros _, _, _ => none
  | .memAliasShare, [], .memoryVarDecl _ z (some (.var y)) =>
      match memFind? M y with
      | some ly =>
          if !S.cnames.contains z && !(memCnames M).contains z then
            some ⟨S, { ly with c := z, frozen := true } :: memFreeze M y, cap, true, true, false⟩
          else none
      | none => none
  | .memAliasShare, _, _ => none
  | .memAliasCopy znames, ms, .memoryVarDecl _ z (some (.var y)) =>
      match memFind? M y with
      | some ly =>
          if znames.length == ly.fields.length && isFieldCopiesB znames ly.fields ms &&
              decide znames.Nodup && !S.cnames.contains z && !(memCnames M).contains z &&
              znames.all (fun m => !S.mnames.contains m && !(memMnames M).contains m && !sv.contains m) then
            let zfs := (znames.zip ly.fields).map fun p => ⟨some p.1, p.2.bits⟩
            some ⟨S, ⟨z, zfs, true⟩ :: memFreeze M y, cap, true, true, false⟩
          else none
      | none => none
  | .memAliasCopy _, _, _ => none
  | .memAssignAlias, [], .assign (.var z) (.var y) =>
      match memFind? M y, memFind? M z with
      | some ly, some _ =>
          if z != y && !S.cnames.contains z then
            some ⟨S, memReplace (memFreeze M y) z { ly with c := z, frozen := true }, cap, true, true, false⟩
          else none
      | _, _ => none
  | .memAssignAlias, _, _ => none
  | .memLocalizeNoop, [], .memoryLocalize _ x =>
      if (memFind? M x).isSome then some ⟨S, M, cap, true, true, false⟩ else none
  | .memLocalizeNoop, _, _ => none
  | .memFieldRead, [], .varDecl ty t (some ce) =>
      match matchFieldRead? ce with
      | some (x, i, cleanB) =>
          match memFind? M x with
          | some lx =>
              match lx.fields[i]? with
              | some ⟨some fm, fb⟩ =>
                  if decide (i < 2 ^ 256) && isWordRetTyB ty fb && fieldReadCleanOK fb cleanB &&
                      !S.cnames.contains t && !(memCnames M).contains t then
                    some ⟨S.addLocal ⟨fm, t, fb, false⟩, M, cap, true, true, false⟩
                  else none
              | _ => none
          | none => none
      | none => none
  | .memFieldRead, _, _ => none
  | .memFieldWrite ec, ms, .assign (.index (.var x) (.word i)) e =>
      match ms.getLast? >>= matchBindMStmt?, memFind? M x with
      | some (_, m', em), some lx =>
          let pre := ms.dropLast
          if !ms.isEmpty && !lx.frozen && decide (i < lx.fields.length) && decide (i < 2 ^ 256) &&
              isDirectWordExpr S e && noStateMutMStmts pre && !S.mnames.contains m' &&
              sv.all (fun s => !(asgL ms).contains s) && l4FieldWriteB M x i (asgL ms) then
            match chkExpr st A S ec pre em e with
            | some (b, _) =>
                if decide (b ≤ 256) then
                  some ⟨S, memReplace M x { lx with fields := lx.fields.set i ⟨some m', b⟩ }, cap, true, true, false⟩
                else none
            | none => none
          else none
      | _, _ => none
  | .memFieldWrite _, _, _ => none
  | .memCallCons srcs noAliasC fuel body, ms, cs =>
      match matchConsCall? cs with
      | some (_, g, args) =>
          match argVars args, st.lk g with
          | some as, some G =>
              if sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
                  mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs &&
                  memParamsOK G && frameS st.table [] [] fuel G.body &&
                  S.mnames.all (fun n => !(asgL ms).contains n) &&
                  (memMnames M).all (fun n => !(asgL ms).contains n) then
                match chkStM { st with checked := true } A noAliasC
                    (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
                    (calleeMemLinks M G.params srcs) cap [] (.callee []) body ms G.body with
                | some o =>
                    if !o.rv then
                      some ⟨{ S with fmp := o.S.fmp, smallArr := o.S.smallArr }, M, o.cap, o.keepE, o.ft, false⟩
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
                          M.all (fun l => l.c == h || l.mnames.all (fun n => !(asgL ms).contains n)) then
                        match chkListM { st with checked := true } A noAliasC
                            (calleeScopeM G.params srcs S.fmp S.smallArr S.consts)
                            (calleeMemLinks M G.params srcs) cap [] (.callee [])
                            preCert (ms.take nPre) pre with
                        | some o1 =>
                            if o1.ft && !o1.rv && o1.keepE &&
                                !o1.S.cnames.contains b.name && !(memCnames o1.M).contains b.name then
                              let initL : MemLinkSpec := ⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩
                              match chkListM { st with checked := true } A noAliasC
                                  o1.S (initL :: o1.M) o1.cap [] (.callee [])
                                  restCert (ms.drop nPre) (prodRestBody b.name rest) with
                              | some o2 =>
                                  match memFind? o2.M b.name with
                                  | some lb =>
                                      if !o2.rv then
                                        some ⟨{ S with fmp := o2.S.fmp, smallArr := o2.S.smallArr },
                                          memReplace M h { lb with c := h, frozen := false },
                                          o2.cap, o2.keepE, o2.ft, false⟩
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
  | .block b, ms, .block css =>
      (chkListM st A noAlias S M cap sv md b ms css).map fun o =>
        { o with S := o.S.filterC (declsOfListM css),
                 M := o.M.filter (fun l => !(declsOfListM css).contains l.c) }
  | .block _, _, _ => none
  | .captureVoid body, ms, .captureReturn _ inner =>
      if (declsOfM inner).isEmpty then
        match chkStM st A noAlias S M cap sv (.callee []) body ms inner with
        | some o => if !o.rv then some ⟨o.S, o.M, o.cap, o.keepE, o.ft, false⟩ else none
        | none => none
      else none
  | .captureVoid _, _, _ => none

/-- **The v7 memory-struct list checker.** -/
def chkListM (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (M : List MemLinkSpec)
    (cap : Nat) (sv : List String) (md : Mode) :
    LCM → List VeritySolidCore.Direct.MStmt → List CStmt → Option OutM
  | .nil, [], [] => some ⟨S, M, cap, true, true, false⟩
  | .nil, _, _ => none
  | .item n y t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStM st A noAlias S M cap sv md y (ms.take n) c with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListM st A noAlias o1.S o1.M o1.cap sv md t (ms.drop n) cs
            else none
        | none => none
      else none
  | .item _ _ _, _, [] => none
  | .last y, ms, [c] => chkStM st A noAlias S M cap sv md y ms c
  | .last _, _, _ => none
end

/-! ## Helper inversions for soundness -/

private theorem memFind?_c {M : List MemLinkSpec} {c : String} {l : MemLinkSpec}
    (h : memFind? M c = some l) : l.c = c :=
  beq_iff_eq.mp (List.find?_some (p := fun x : MemLinkSpec => x.c == c) h)

private theorem isRetVarB_eq {r : String} {o : Option CStmt} (h : isRetVarB r o = true) :
    o = some (.returnValues [.var r]) := by
  cases o with
  | none => simp [isRetVarB] at h
  | some s =>
      cases s <;> try (simp [isRetVarB] at h; done)
      rename_i es; cases es with
      | nil => simp [isRetVarB] at h
      | cons e tl =>
          cases tl with
          | cons _ _ => simp [isRetVarB] at h
          | nil =>
              cases e <;> try (simp [isRetVarB] at h; done)
              simp only [isRetVarB, beq_iff_eq] at h; rw [h]

private theorem dropLast_append_of_getLast? {α : Type} :
    ∀ {xs : List α} {a : α}, xs.getLast? = some a → xs = xs.dropLast ++ [a]
  | [], _, h => by cases h
  | [_], _, h => by cases h; rfl
  | x :: y :: xs, a, h => by
      simp only [List.getLast?_cons_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at h ⊢
      exact congrArg (x :: ·) (dropLast_append_of_getLast? h)

private theorem isLetZerosB_eq : ∀ {ps : List (String × Nat)} {ms : List VeritySolidCore.Direct.MStmt},
    isLetZerosB ps ms = true → ms = ps.map fun p => .letVar p.1 (.literal 0)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [isLetZerosB] at h
  | (m, _) :: ps, s :: ms, h => by
      cases s <;> try simp [isLetZerosB] at h
      rename_i m' e; cases e <;> try simp [isLetZerosB] at h
      rename_i v; cases v with
      | zero =>
          simp only [isLetZerosB, Bool.and_eq_true, beq_iff_eq] at h
          rw [← h.1, isLetZerosB_eq h.2]; rfl
      | succ _ => simp [isLetZerosB] at h

private theorem isFieldCopiesB_eq : ∀ {zs : List String} {fs : List MemField}
    {ms : List VeritySolidCore.Direct.MStmt},
    isFieldCopiesB zs fs ms = true → ms = (zs.zip fs).map fun p => fieldCopyStmt p.1 p.2
  | [], [], [], _ => rfl
  | z :: zs, f :: fs, s :: ms, h => by
      simp only [isFieldCopiesB, Bool.and_eq_true] at h
      have h1 : s = fieldCopyStmt z f := by
        cases hm : f.m with
        | none =>
            cases s <;> try (simp [hm] at h; done)
            rename_i m' e; cases e <;> try (simp [hm] at h; done)
            rename_i v; cases v <;> try (simp [hm] at h; done)
            simp only [hm, beq_iff_eq] at h; simp [fieldCopyStmt, hm, h.1]
        | some src =>
            cases s <;> try (simp [hm] at h; done)
            rename_i m' e; cases e <;> try (simp [hm] at h; done)
            simp only [hm, Bool.and_eq_true, beq_iff_eq] at h
            simp [fieldCopyStmt, hm, h.1.1, h.1.2]
      rw [h1, isFieldCopiesB_eq h.2]; rfl
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      simp [isFieldCopiesB] at h

private theorem matchFieldRead?_eq {ce : CExpr} {x : String} {i : Nat} {cleanB : Option Nat}
    (h : matchFieldRead? ce = some (x, i, cleanB)) :
    ce = match cleanB with
      | none => .index (.var x) (.word i)
      | some b => .castOp .uintCleanup b (.index (.var x) (.word i)) := by
  unfold matchFieldRead? at h; split at h <;> cases h <;> rfl

private theorem matchBindMStmt?_eq {s : VeritySolidCore.Direct.MStmt} {isAsg : Bool} {m' : String}
    {em : VeritySolidCore.Direct.MExpr} (h : matchBindMStmt? s = some (isAsg, m', em)) :
    s = if isAsg then .assignVar m' em else .letVar m' em := by
  cases s <;> simp [matchBindMStmt?] at h; all_goals (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)

private theorem l4FieldWriteB_sound {M : List MemLinkSpec} {x : String} {i : Nat} {asgs : List String}
    (h : l4FieldWriteB M x i asgs = true) :
    ∀ l ∈ M, ∀ j (hj : j < l.fields.length), (l.c = x → j ≠ i) →
      ∀ nm, (l.fields[j]'hj).m = some nm → nm ∉ asgs := by
  intro l hl j hj hne nm hnm
  have hl' := List.all_eq_true.mp h l hl
  have hmem : (l.fields[j]'hj, j) ∈ l.fields.zipIdx := by
    rw [List.mem_iff_getElem]; refine ⟨j, by simp [hj], by simp⟩
  have hq := List.all_eq_true.mp hl' _ hmem
  have hnot : (l.c == x && j == i) = false := by
    cases hc : (l.c == x)
    · rfl
    · simp [beq_eq_false_iff_ne.mpr (hne (beq_iff_eq.mp hc))]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, hnm, Bool.not_eq_true'] at hq
  exact not_mem_of_contains_false hq

private theorem chkStM_memFieldWrite_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {ec : ECert} {x : String} {i : Nat} {e : CExpr}
    {ms : List VeritySolidCore.Direct.MStmt} {o : OutM}
    (hX : Conforms X st A)
    (h : chkStM st A noAlias S M cap sv md (.memFieldWrite ec) ms (.assign (.index (.var x) (.word i)) e) = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms
      (.assign (.index (.var x) (.word i)) e) := by
  unfold chkStM at h; split at h; swap; cases h
  rename_i isAsg m' em lx hlast hfind
  dsimp only at h
  split at h; swap; cases h; rename_i hcond
  split at h; swap; cases h; rename_i b nr hchkE
  split at h; swap; cases h; rename_i hb256; cases h
  obtain ⟨lastS, hgl, hmb⟩ := Option.bind_eq_some_iff.mp hlast
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hcond hb256
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hfr⟩, hi⟩, hi256⟩, hd⟩, hnsm⟩, hmS⟩, hsv⟩, hl4⟩ := hcond
  have hmsEq : ms = ms.dropLast ++ [if isAsg then .assignVar m' em else .letVar m' em] := by
    rw [← matchBindMStmt?_eq hmb]; exact dropLast_append_of_getLast? hgl
  rw [hmsEq]
  exact stmtOKM_memFieldWrite (List.mem_of_find?_eq_some hfind) (memFind?_c hfind)
    hfr hi hi256 hb256 hd (chkExpr_sound hX ec hchkE) hnsm
    (fun s hs => by rw [← hmsEq]; exact not_mem_of_contains_false (hsv s hs))
    (not_mem_of_contains_false hmS)
    (fun l hl j hj hne' nm hnm => by rw [← hmsEq]; exact l4FieldWriteB_sound hl4 l hl j hj hne' nm hnm)

private theorem chkStM_memCallCons_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String} {S : DScope}
    {M : List MemLinkSpec} {md : Mode} {srcs : List MemArgSrc} {fuel : Nat}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 : OutM}
    {isCap : Bool} {g : String} {args : List CExpr} {as : List String} {G : InternalFunction}
    (hX : Conforms X st A) (hmc : matchConsCall? cs = some (isCap, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G)
    (hcond : (sv.isEmpty && G.returns.isEmpty && decide ((G.params.map (·.name)).Nodup) &&
      mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs && memParamsOK G &&
      frameS st.table [] [] fuel G.body && S.mnames.all (fun n => !(asgL ms).contains n) &&
      (memMnames M).all (fun n => !(asgL ms).contains n)) = true)
    (hrv : (!o1.rv) = true)
    (hb : StmtOKM X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs)
      o1.S o1.M o1.ft o1.rv (.callee []) ms G.body)
    (ho : o = ⟨{ S with fmp := o1.S.fmp, smallArr := o1.S.smallArr }, M, o1.cap, o1.keepE, o1.ft, false⟩) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hrv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hret⟩, hnd⟩, hp⟩, hl⟩, hmp⟩, hfrS⟩, hfS⟩, hfM⟩ := hcond
  rw [hrv] at hb; rw [← hX.table] at hfrS
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ms := fun n hn => by
    rw [← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hM' : ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars ms := fun n hn => by
    rw [← asgL_eq]; exact not_mem_of_contains_false (hfM n hn)
  unfold matchConsCall? at hmc; split at hmc <;> cases hmc
  · rw [argVars_eq has]; exact stmtOKM_memCallCons (hX.lk hG) hret hnd hp hl hmp hfrS hS' hM' hb
  · rw [argVars_eq has]; exact stmtOKM_memCallCons_raw (hX.lk hG) hret hnd hp hl hmp hfrS hS' hM' hb

private theorem prod_split_rest {b : BindingDecl} {ss pre rest : List CStmt} {ty' : Ty}
    (hsp : splitLocalize? b.name ss = some (pre, ty', rest)) :
    let er := isRetVarB b.name rest.getLast?
    let rb := prodRestBody b.name rest
    rest = (if er then rb ++ [.returnValues [.var b.name]] else rb) ∧
    ss = pre ++ [.memoryLocalize ty' b.name] ++ (if er then rb ++ [.returnValues [.var b.name]] else rb) := by
  have hrestEq : rest = if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest := by
    cases her : isRetVarB b.name rest.getLast?
    · simp [prodRestBody, her]
    · simp only [prodRestBody, her, ↓reduceIte]
      exact dropLast_append_of_getLast? (isRetVarB_eq her)
  exact ⟨hrestEq, hrestEq ▸ splitLocalize?_eq hsp⟩

private theorem chkStM_memCallProd_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String} {S : DScope}
    {M : List MemLinkSpec} {md : Mode} {srcs : List MemArgSrc} {fuel nPre : Nat}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o o1 o2 : OutM}
    {isCap : Bool} {h g : String} {args : List CExpr} {as : List String}
    {G : InternalFunction} {b : BindingDecl} {ss pre rest : List CStmt} {ty' : Ty} {lh lb : MemLinkSpec}
    (hX : Conforms X st A) (hmp : matchProdCall? cs = some (isCap, h, g, args))
    (has : argVars args = some as) (hG : st.lk g = some G) (hfh : memFind? M h = some lh)
    (hret : G.returns = [b]) (hgb : G.body = .block ss) (hsp : splitLocalize? b.name ss = some (pre, ty', rest))
    (hcond : (sv.isEmpty && !S.cnames.contains h && producerOK st.table fuel G &&
      decide ((G.params.map (·.name)).Nodup) && mParamSrcsB G.params srcs && mArgsLinkedB S M as srcs &&
      decide (nPre ≤ ms.length) && !(declsOfListM (prodRestBody b.name rest)).contains b.name &&
      S.mnames.all (fun n => !(asgL ms).contains n) &&
      M.all (fun l => l.c == h || l.mnames.all (fun n => !(asgL ms).contains n))) = true)
    (ho1c : (o1.ft && !o1.rv && o1.keepE && !o1.S.cnames.contains b.name && !(memCnames o1.M).contains b.name) = true)
    (hflb : memFind? o2.M b.name = some lb) (hrv2 : (!o2.rv) = true)
    (hPre : StmtListOKM X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScopeM G.params srcs S.fmp S.smallArr S.consts) (calleeMemLinks M G.params srcs) o1.S o1.M o1.ft o1.rv (.callee []) (ms.take nPre) pre)
    (hRest : StmtListOKM X.chk Adv0 gas ans o2.keepE o1.cap o2.cap noAliasC [] o1.S
      (⟨b.name, List.replicate (tupleArity b.ty) ⟨none, 0⟩, false⟩ :: o1.M) o2.S o2.M o2.ft o2.rv
      (.callee []) (ms.drop nPre) (prodRestBody b.name rest))
    (ho : o = ⟨{ S with fmp := o2.S.fmp, smallArr := o2.S.smallArr }, memReplace M h { lb with c := h, frozen := false }, o2.cap, o2.keepE, o2.ft, false⟩) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  subst ho
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hcond ho1c hrv2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hhS⟩, hprod⟩, hnd⟩, hp⟩, hl⟩, _⟩, hbD⟩, hfS⟩, hfM⟩ := hcond
  obtain ⟨⟨⟨⟨hft1, hrv1⟩, hke1⟩, hbS1⟩, hbM1⟩ := ho1c
  rw [hft1, hrv1, hke1] at hPre; rw [hrv2] at hRest; rw [← hX.table] at hprod
  obtain ⟨hrestEq, hssEq⟩ := prod_split_rest hsp
  have hmsEq : ms.take nPre ++ ms.drop nPre = ms := List.take_append_drop nPre ms
  have hS' : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ms.take nPre ++ ms.drop nPre) := fun n hn => by
    rw [hmsEq, ← asgL_eq]; exact not_mem_of_contains_false (hfS n hn)
  have hM' : ∀ l ∈ M, l.c ≠ h → ∀ n ∈ l.mnames, n ∉ stmtListAssignedVars (ms.take nPre ++ ms.drop nPre) := fun l hlm hne n hn => by
    rw [hmsEq, ← asgL_eq]; exact (hfM l hlm).elim (fun e => absurd e hne) (fun hall => not_mem_of_contains_false (hall n hn))
  have hsp' : splitLocalize? b.name (pre ++ [.memoryLocalize ty' b.name] ++
      (if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest)) =
      some (pre, ty', if isRetVarB b.name rest.getLast? then prodRestBody b.name rest ++ [.returnValues [.var b.name]] else prodRestBody b.name rest) := by
    rw [← hssEq, ← hrestEq]; exact hsp
  rw [← hmsEq]; unfold matchProdCall? at hmp; split at hmp
  · split at hmp; swap; cases hmp; rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hmp
    rw [argVars_eq has]
    exact stmtOKM_memCallProd (noAlias := noAlias) (md := md) (hX.lk hG) hret hprod (hssEq ▸ hgb) hsp' hnd hp hl
      (List.mem_of_find?_eq_some hfh) (memFind?_c hfh) (not_mem_of_contains_false hhS) (not_mem_of_contains_false hbS1)
      (not_mem_of_contains_false hbM1) (List.mem_of_find?_eq_some hflb) (memFind?_c hflb) (not_mem_of_contains_false hbD) hS' hM' hPre hRest
  · cases hmp; rw [argVars_eq has]
    exact stmtOKM_memCallProd_raw (noAlias := noAlias) (md := md) (hX.lk hG) hret hprod (hssEq ▸ hgb) hsp' hnd hp hl
      (List.mem_of_find?_eq_some hfh) (memFind?_c hfh) (not_mem_of_contains_false hhS) (not_mem_of_contains_false hbS1)
      (not_mem_of_contains_false hbM1) (List.mem_of_find?_eq_some hflb) (memFind?_c hflb) (not_mem_of_contains_false hbD) hS' hM' hPre hRest
  · cases hmp

/-! ## Soundness (`chkStM_sound` / `chkListM_sound` / `chkStM_sound_AE`) -/

private theorem chkStM_w0_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {c : StW} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (hVF : c.usesValueCall = true → ValueCallFaithful X.ctx.self ans)
    (hSE : c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) (hmd : ModeOK md o.rv)
    (h : chkStM st A noAlias S M cap sv md (.w0 c) ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  simp only [chkStM] at h; split at h; swap; cases h; rename_i hc
  obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨rfl, hdeq⟩ := hc
  have hW := chkStW_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1
  intro d0 d rt ⟨hR, _⟩
  obtain ⟨r, hr, hoW⟩ := hW d0 d rt hR
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hdeq]; exact hoW
  · cases execStmtList X.oracle X.fields d ms <;> cases r <;> first | exact MRel.nil _ _ | exact trivial

private theorem chkStM_w_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {sp : List String} {fuel : Nat} {c : StW}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (hVF : c.usesValueCall = true → ValueCallFaithful X.ctx.self ans)
    (hSE : c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) (hmd : ModeOK md o.rv)
    (h : chkStM st A noAlias S M cap sv md (.w sp fuel c) ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  simp only [chkStM] at h; split at h; swap; cases h; rename_i hc
  obtain ⟨o1, ho1, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hsp, hfrS⟩, hl4⟩ := hc
  rw [← hX.table] at hfrS
  exact stmtOKM_liftW (chkStW_sound (Adv0 := Adv0) (gas := gas) hX E c hVF hSE hmd ho1)
    hfrS (fun y hy => List.contains_iff_mem.mp (List.all_eq_true.mp hsp y hy)) hl4

private theorem chkStM_memDeclEmpty_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {bits : List Nat} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md (.memDeclEmpty bits) ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases ms <;> cases cs <;> try (simp [chkStM] at h)
  rename_i ty x init; cases init; swap; simp [chkStM] at h
  simp only [chkStM] at h; split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  exact stmtOKM_memDecl_empty hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 (not_mem_of_contains_false hc.1.2) (not_mem_of_contains_false hc.2)

private theorem chkStM_memDeclZeros_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {fields : List (String × Nat)} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md (.memDeclZeros fields) ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases cs <;> try (simp [chkStM] at h)
  rename_i ty x init; cases init; swap; simp [chkStM] at h
  simp only [chkStM] at h; split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hwf, hlen⟩, hb256⟩, hlz⟩, hxS⟩, hxM⟩, hfr⟩ := hc
  rw [isLetZerosB_eq hlz]
  exact stmtOKM_memDecl_zeros hwf hlen hb256 (not_mem_of_contains_false hxS) (not_mem_of_contains_false hxM)
    (fun m hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; have := hfr p hp
      exact ⟨not_mem_of_contains_false this.1.1, not_mem_of_contains_false this.1.2, not_mem_of_contains_false this.2⟩)

private theorem chkStM_memAliasShare_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md .memAliasShare ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases ms <;> cases cs <;> try simp [chkStM] at h
  rename_i ty z init; cases init; · simp [chkStM] at h
  rename_i e; cases e <;> try (simp [chkStM] at h; done)
  rename_i y; simp only [chkStM] at h; split at h; swap; cases h; rename_i ly hfy
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact stmtOKM_memAlias_share (List.mem_of_find?_eq_some hfy) (memFind?_c hfy)
    (not_mem_of_contains_false hc.1) (not_mem_of_contains_false hc.2)

private theorem chkStM_memAliasCopy_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {znames : List String} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md (.memAliasCopy znames) ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases cs <;> try simp [chkStM] at h
  rename_i ty z init; cases init; · simp [chkStM] at h
  rename_i e; cases e <;> try (simp [chkStM] at h; done)
  rename_i y; simp only [chkStM] at h; split at h; swap; cases h; rename_i ly hfy
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hlen, hfc⟩, hnd⟩, hzS⟩, hzM⟩, hfr⟩ := hc
  rw [isFieldCopiesB_eq hfc]
  exact stmtOKM_memAlias_copy (List.mem_of_find?_eq_some hfy) (memFind?_c hfy)
    hlen hnd (not_mem_of_contains_false hzS) (not_mem_of_contains_false hzM)
    (fun m hm => let t := hfr m hm; ⟨not_mem_of_contains_false t.1.1, not_mem_of_contains_false t.1.2, not_mem_of_contains_false t.2⟩)

private theorem chkStM_memAssignAlias_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md .memAssignAlias ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases ms <;> cases cs <;> try simp [chkStM] at h
  rename_i lv e; cases lv <;> try simp [chkStM] at h
  cases e <;> try (simp [chkStM] at h; done)
  rename_i z y; simp only [chkStM] at h; split at h; swap; cases h; rename_i ly lz hfy hfz
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
  exact stmtOKM_memAssignAlias (List.mem_of_find?_eq_some hfy) (memFind?_c hfy)
    (List.mem_of_find?_eq_some hfz) (memFind?_c hfz) hc.1 (not_mem_of_contains_false hc.2)

private theorem chkStM_memFieldRead_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec}
    {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (h : chkStM st A noAlias S M cap sv md .memFieldRead ms cs = some o) :
    StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs := by
  cases ms <;> cases cs <;> try simp [chkStM] at h
  rename_i ty t init; cases init; · simp [chkStM] at h
  rename_i ce; simp only [chkStM] at h
  split at h; swap; cases h; rename_i x i cleanB hfr
  split at h; swap; cases h; rename_i lx hfx
  split at h; swap; cases h; rename_i fm fb hgi
  split at h; swap; cases h; rename_i hc; cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hi256, hfit⟩, hcl⟩, htS⟩, htM⟩ := hc
  rw [matchFieldRead?_eq hfr]
  cases cleanB with
  | none =>
      exact stmtOKM_memFieldRead (cleanB := none) (List.mem_of_find?_eq_some hfx) (memFind?_c hfx)
        hgi hi256 hfit trivial (not_mem_of_contains_false htS) (not_mem_of_contains_false htM)
  | some b =>
      exact stmtOKM_memFieldRead (cleanB := some b) (List.mem_of_find?_eq_some hfx) (memFind?_c hfx)
        hgi hi256 hfit (of_decide_eq_true hcl) (not_mem_of_contains_false htS) (not_mem_of_contains_false htM)

mutual
/-- **Soundness of the v7 memory-struct statement checker (`chkStM_sound`).** -/
theorem chkStM_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : StM) {S : DScope} {M : List MemLinkSpec} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkStM st A noAlias S M cap sv md c ms cs = some o →
      StmtOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs
  | .w0 _, _, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkStM_w0_ok hX E hVF hSE hmd h
  | .w _ _ _, _, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkStM_w_ok hX E hVF hSE hmd h
  | .memDeclEmpty _, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memDeclEmpty_ok h
  | .memDeclZeros _, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memDeclZeros_ok h
  | .memAliasShare, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memAliasShare_ok h
  | .memAliasCopy _, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memAliasCopy_ok h
  | .memAssignAlias, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memAssignAlias_ok h
  | .memLocalizeNoop, _, _, _, _, _, ms, cs, _, _, _, _, h => by
      cases ms <;> cases cs <;> try simp [chkStM] at h
      rename_i _ x; obtain ⟨hc, rfl⟩ := h
      obtain ⟨lx, hfx⟩ := Option.isSome_iff_exists.mp hc
      exact stmtOKM_memLocalizeNoop (List.mem_of_find?_eq_some hfx) (memFind?_c hfx)
  | .memFieldRead, _, _, _, _, _, _, _, _, _, _, _, h => chkStM_memFieldRead_ok h
  | .memFieldWrite _, _, _, _, _, _, _, cs, _, _, _, _, h => by
      cases cs <;> try simp [chkStM] at h
      rename_i lv _; cases lv <;> try simp [chkStM] at h
      rename_i b idx; cases b <;> cases idx <;> try (simp [chkStM] at h; done)
      exact chkStM_memFieldWrite_ok hX h
  | .memCallCons _ _ _ body, _, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStM at h; split at h; swap; cases h; rename_i isCap g args hmc
      split at h; swap; cases h; rename_i as G has hG
      split at h; swap; cases h; rename_i hcond
      split at h; swap; cases h; rename_i o1 ho1
      split at h; swap; cases h; rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      exact chkStM_memCallCons_ok hX hmc has hG hcond hrv
        (chkStM_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (hrv' ▸ modeOK_callee []) ho1) rfl
  | .memCallProd _ _ _ _ preCert restCert, _, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStM at h; split at h; swap; cases h; rename_i isCap hh g args hmp
      split at h; swap; cases h; rename_i as G lh has hG hfh
      split at h; swap; cases h; rename_i b ss hret hgb
      split at h; swap; cases h; rename_i pre ty' rest hsp
      split at h; swap; cases h; rename_i hcond
      split at h; swap; cases h; rename_i o1 ho1
      split at h; swap; cases h; rename_i ho1c
      dsimp only at h
      split at h; swap; cases h; rename_i o2 ho2
      split at h; swap; cases h; rename_i lb hflb
      split at h; swap; cases h; rename_i hrv2; cases h
      have hrv1' : o1.rv = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho1c; exact ho1c.1.1.1.2
      have hrv2' : o2.rv = false := by simpa using hrv2
      have E' : ExecEnv X.chk Adv0 ans := ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩
      have hSE' : ∀ c' : LCM, (c'.usesSafeERC20 = true → (preCert.usesSafeERC20 || restCert.usesSafeERC20) = true) →
          c'.usesSafeERC20 = true → SafeERC20Env X.chk.ctx ans := fun _ himp hu =>
        ⟨(hSE (himp hu)).memLim, (hSE (himp hu)).ret256, (hSE (himp hu)).code256⟩
      exact chkStM_memCallProd_ok hX hmp has hG hfh hret hgb hsp hcond ho1c hflb hrv2
        (chkListM_sound (Adv0 := Adv0) (gas := gas) hX.chk E' preCert
          (fun hu => hVF (by simp [StM.usesValueCall, hu])) (hSE' preCert (fun hu => by simp [hu]))
          (hrv1' ▸ modeOK_callee []) ho1)
        (chkListM_sound (Adv0 := Adv0) (gas := gas) hX.chk E' restCert
          (fun hu => hVF (by simp [StM.usesValueCall, hu])) (hSE' restCert (fun hu => by simp [hu]))
          (hrv2' ▸ modeOK_callee []) ho2) rfl
  | .block b, _, _, _, _, _, _, cs, _, hVF, hSE, hmd, h => by
      cases cs with
      | block css =>
          simp only [chkStM, Option.map_eq_some_iff] at h
          obtain ⟨o1, ho1, rfl⟩ := h
          exact stmtOKM_block hmd (chkListM_sound hX E b hVF hSE hmd ho1)
      | _ => simp [chkStM] at h
  | .captureVoid body, _, _, _, _, _, _, cs, _, hVF, hSE, _, h => by
      cases cs with
      | captureReturn _ inner =>
          simp only [chkStM] at h; split at h; swap; cases h; rename_i hd
          split at h; swap; cases h; rename_i o1 ho1
          split at h; swap; cases h; rename_i hrv; cases h
          simp only [Bool.not_eq_true', List.isEmpty_iff] at hd hrv
          have hb := chkStM_sound (Adv0 := Adv0) (gas := gas) hX E body hVF hSE (hrv ▸ modeOK_callee []) ho1
          rw [hrv] at hb; exact stmtOKM_captureVoid hb hd
      | _ => simp [chkStM] at h

/-- **Soundness of the v7 memory-struct list checker (`chkListM_sound`).** -/
theorem chkListM_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCM) {S : DScope} {M : List MemLinkSpec} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : List CStmt} {o : OutM},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkListM st A noAlias S M cap sv md c ms cs = some o →
      StmtListOKM X Adv0 gas ans o.keepE cap o.cap noAlias sv S M o.S o.M o.ft o.rv md ms cs
  | .nil, _, _, _, _, _, ms, cs, _, _, _, _, h => by
      cases ms <;> cases cs <;> try (simp [chkListM] at h; done)
      simp only [chkListM] at h; cases h; exact stmtListOKM_nil
  | .item n y t, _, _, _, _, _, ms, cs, _, hVF, hSE, hmd, h => by
      cases cs with
      | nil => simp [chkListM] at h
      | cons c cs' =>
          simp only [chkListM] at h; split at h; swap; cases h
          split at h; swap; cases h; rename_i o1 ho1
          split at h; swap; cases h; rename_i hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
          have h1 := chkStM_sound (Adv0 := Adv0) (gas := gas) hX E y
            (fun hu => hVF (by simp [LCM.usesValueCall, hu]))
            (fun hu => hSE (by simp [LCM.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
          rw [hft, hrv, hke] at h1
          have h2 := chkListM_sound (Adv0 := Adv0) (gas := gas) hX E t
            (fun hu => hVF (by simp [LCM.usesValueCall, hu]))
            (fun hu => hSE (by simp [LCM.usesSafeERC20, hu])) hmd h
          rw [← List.take_append_drop n ms]
          exact stmtListOKM_cons hmd h1 h2
  | .last y, _, _, _, _, _, ms, cs, _, hVF, hSE, hmd, h => by
      cases cs with
      | cons c cs' =>
          cases cs' with
          | nil =>
              have h1 := chkStM_sound (Adv0 := Adv0) (gas := gas) hX E y hVF hSE hmd h
              intro d0 d rt hR
              obtain ⟨r, hr, ho, hM'⟩ := h1 d0 d rt hR
              obtain ⟨n, hn⟩ := hr
              refine ⟨r, ⟨n, fun m hm => ?_⟩, ?_, hM'⟩
              · rw [Stmt.evalList, runAns_bind, hn m hm]; cases r <;> (try simp only [Stmt.evalList]) <;> rfl
              · simpa [declsOfListM] using ho
          | cons _ _ => simp [chkListM] at h
      | nil => simp [chkListM] at h
end

/-- **Bridge from v7 `chkStM` (at `M = []`) to library `StmtOKAE`**. -/
theorem chkStM_sound_AE {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (c : StM) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutM}
    (hVF : c.usesValueCall = true → ValueCallFaithful X.ctx.self ans)
    (hSE : c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) (hmd : ModeOK md o.rv)
    (hd : declsOfM cs = declsOf cs)
    (h : chkStM st A noAlias S [] cap sv md c ms cs = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs :=
  (chkStM_sound hX E c hVF hSE hmd h).toStmtOKAE hd

end VscExt
