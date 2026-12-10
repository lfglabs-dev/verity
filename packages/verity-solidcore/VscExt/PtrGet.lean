-- Generic library content. See README.md, section "Pointer getters (v5)".
import VscExt.CertX

/-!
# Storage-pointer getters with an extended body (`VscExt.PtrGet`)

The library certifies calls returning a storage pointer (`StC.callPtr`, `stmtOK_callPtr`) with a
callee body certificate in the library's closed source-level language `StC`. A getter that

* calls another pointer getter (`captureReturn [t] (internalCall [t] g args)`),
* copies the pointer (`storageAliasFrom y t`),
* **re-points its named return at a local pointer** (`storageAliasAssignFrom r y`), and
* checks a field through it (`requireCustom (r.f != 0) E(args)`)

has no `StC` certificate: the library has no statement rule for `storageAliasAssignFrom` (only the
path / slot forms). This module adds

* `stmtOK_aliasAssignFrom`: the source-level statement rule (`r` a pointer target, `y` a linked
  pointer; the model has no statement: the pointer link of `y` is copied to `r`);
* `SP` / `LP`: a source-level certificate layer embedding every library `StC` (`SP.lib`), with the
  new statement (`SP.assignFrom`), blocks / lists, and **pointer calls whose callee body is an `SP`**
  (`SP.callPtr`, the library's `stmtOK_callPtr` with the body judgment from this layer);
* `chkSP_sound` / `chkLP_sound`: soundness to the library's source-level `StmtOK` / `StmtListOK`;
* `chkPtrX` / `chkPtrX_sound`: the byte-level step (`StmtOKAE`), lifted exactly as v2's
  `StX.mutPureX` (`mutPureSide`: `stateEnvSafeX`, model statements `mutSafeMStmts`, `noAlias = []`).

A field check through the pointer reverting is covered by the embedded library rule (both
outcomes: the revert with agreeing bytes, or the fall-through with the named return linked; the
caller's pointer local is then linked to the same model slot binding).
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

/-! ## `storageAliasAssignFrom r y` -/

theorem stmtEvals_aliasAssignFrom {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {r y : String} {s : Word} {lay : StorageLayout}
    (hb : rt.lookupStorageBase? y = some (StorageBase.slot s lay))
    (ha : rt.assignStorageRefValue? r (Value.storageSlotRef s lay) = some rt') :
    StmtEvals table ctx rt (Stmt.storageAliasAssignFrom r y) (.normal rt') :=
  ⟨1, by simp [Stmt.eval, hb, StorageBase.toRefValue, ha, solidcore_simps]⟩

/-- **`r = y;`** for a pointer target `r` (e.g. a getter's named return) and a linked pointer `y`:
    `r` now points where `y` does (same model slot binding); the model has no statement. -/
theorem stmtOK_aliasAssignFrom {X : DCtx} {S : DScope} {md : Mode} {r : String} {p : PtrLink}
    (hp : p ∈ S.ptrs) (hr : r ∈ S.refs) :
    StmtOK X S ((S.dropC r).addPtr { p with c := r }) true false md [] (.storageAliasAssignFrom r p.c) := by
  intro d0 d rt hR
  obtain ⟨L', ha, hL, hl, ho⟩ := assignStorageRef_of (hR.refs r hr)
    (Value.storageSlotRef (p.slotAt d) p.layout)
  refine ⟨_, stmtEvals_aliasAssignFrom (hR.ptr_base hp) ha, ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, (hR.assignC hL ho).addPtr (by simpa [Runtime.lookupLocal?, PtrLink.slotAt] using hl)
    (hR.ptrs p hp).2, Shape.assign hL⟩

/-! ## The certificate layer -/

mutual
/-- Source-level statement certificate (pointer getters). -/
inductive SP where
  | lib (c : StC)
  | assignFrom (pi : Nat)
  | block (l : LP)
  | callPtr (m : String) (lay : StorageLayout) (srcs : List ArgSrc) (body : SP)
  deriving Repr

/-- Source-level list certificate. -/
inductive LP where
  | nil
  | cons (n : Nat) (s : SP) (t : LP)
  deriving Repr
end

/-- The view `storageAliasAssignFrom r y`. -/
def assignFrom? : CStmt → Option (String × String)
  | .storageAliasAssignFrom r y => some (r, y)
  | _ => none

theorem assignFrom?_eq {s : CStmt} {r y : String} (h : assignFrom? s = some (r, y)) :
    s = .storageAliasAssignFrom r y := by
  unfold assignFrom? at h; split at h <;> simp_all

mutual
/-- The checker. -/
def chkSP (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) : SP → List VeritySolidCore.Direct.MStmt → CStmt → Option SOut
  | .lib c, ms, cs => chkStmt st A S md c ms cs
  | .assignFrom pi, ms, cs =>
      match assignFrom? cs, S.ptrs[pi]? with
      | some (r, y), some p =>
          if ms.isEmpty && p.c == y && S.refs.contains r then
            some ⟨true, false, (S.dropC r).addPtr { p with c := r }⟩
          else none
      | _, _ => none
  | .block l, ms, cs =>
      match cs with
      | .block ss =>
          match chkLP st A S md l ms ss with
          | some o =>
              if md.retFreeB (declsOfList ss) then some ⟨o.ft, o.rv, o.S.filterC (declsOfList ss)⟩ else none
          | none => none
      | _ => none
  | .callPtr m lay srcs body, ms, cs =>
      match CV.captureReturn? cs with
      | some ([t], inner) =>
          match CV.internalCall? inner with
          | some ([t'], g, args) =>
              match argVars args, st.lk g with
              | some as, some G =>
                  match G.returns with
                  | [b] =>
                      match chkSP st A ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name)
                          (.calleePtr b.name m lay) body ms G.body with
                      | some o =>
                          if t == t' && (!o.ft || o.S.ptrs.any (fun p => p.c == b.name &&
                              p.src == some m && p.slot == 0 && layEq p.layout lay)) && b.isStorageRef &&
                              !((G.params.map (·.name)).contains b.name) && S.refs.contains t &&
                              callOKB st S G as srcs ms then
                            some ⟨true, false, { (S.dropC t).addPtr ⟨t, 0, lay, some m⟩ with
                              fmp := if o.rv then none else o.S.fmp, smallArr := o.S.smallArr,
                              consts := if o.rv then S.consts else o.S.consts }⟩
                          else none
                      | none => none
                  | _ => none
              | _, _ => none
          | _ => none
      | _ => none

/-- The list checker. -/
def chkLP (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) : LP → List VeritySolidCore.Direct.MStmt → List CStmt → Option SOut
  | .nil, ms, ss => if ms.isEmpty && ss.isEmpty then some ⟨true, false, S⟩ else none
  | .cons n h t, ms, s :: ss =>
      match chkSP st A S md h (ms.take n) s with
      | some o1 =>
          if o1.ft && !o1.rv then chkLP st A o1.S md t (ms.drop n) ss else none
      | none => none
  | .cons _ _ _, _, [] => none
end

/-! ## Soundness -/

section
variable {X : DCtx} {st : DStatic} {A : DAssume}

theorem chkSP_assignFrom_sound {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : SOut} {pi : Nat}
    (h : chkSP st A S md (.assignFrom pi) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkSP] at h
  split at h
  · rename_i r y p hv hp
    split at h; swap; · cases h
    rename_i hc; cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hy⟩, hr⟩ := hc
    rw [assignFrom?_eq hv, ← hy]
    exact stmtOK_aliasAssignFrom (List.mem_of_getElem? hp) (List.contains_iff_mem.mp hr)
  · cases h

theorem chkSP_callPtr_step {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {o : SOut}
    {m : String} {lay : StorageLayout} {srcs : List ArgSrc} {t g : String} {args : List CExpr}
    {as : List String} {G : InternalFunction} {b : BindingDecl} {oG : SOut}
    (hX : Conforms X st A) (has : argVars args = some as) (hG : st.lk g = some G) (hb1 : G.returns = [b])
    (hbody : StmtOK X ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name) oG.S oG.ft oG.rv
      (.calleePtr b.name m lay) ms G.body)
    (hc : ((!oG.ft || oG.S.ptrs.any (fun p => p.c == b.name && p.src == some m && p.slot == 0 &&
        layEq p.layout lay)) && b.isStorageRef && !((G.params.map (·.name)).contains b.name) &&
        S.refs.contains t && callOKB st S G as srcs ms) = true)
    (ho : o = ⟨true, false, { (S.dropC t).addPtr ⟨t, 0, lay, some m⟩ with
        fmp := if oG.rv then none else oG.S.fmp, smallArr := oG.S.smallArr,
        consts := if oG.rv then S.consts else oG.S.consts }⟩) :
    StmtOK X S o.S o.ft o.rv md ms (.captureReturn [t] (.internalCall [t] g args)) := by
  subst ho
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hft, hsr⟩, hbn⟩, htr⟩, hok⟩ := hc
  have h := stmtOK_callPtr (md := md) (t := t) (callOKB_sound hX hG hok) hb1 hsr (not_mem_of_false hbn)
    (List.contains_iff_mem.mp htr) hbody (fun hf => by
      simp only [hf, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hft
      obtain ⟨p, hp, ⟨⟨hc', hs⟩, hz⟩, hl⟩ := hft
      exact ⟨p, hp, hc', hs, hz, layEq_sound hl⟩)
  rw [argVars_eq has]
  exact h

mutual
theorem chkSP_sound (hX : Conforms X st A) : ∀ (c : SP) {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt}
    {cs : CStmt} {o : SOut}, chkSP st A S md c ms cs = some o → StmtOK X S o.S o.ft o.rv md ms cs
  | .lib c, _, _, _, _, _, h => chkStmt_sound hX c h
  | .assignFrom _, _, _, _, _, _, h => chkSP_assignFrom_sound h
  | .block l, _, _, _, cs, _, h => by
      simp only [chkSP] at h
      split at h; swap; · cases h
      rename_i ss
      split at h; swap; · cases h
      rename_i o' hl
      split at h; swap; · cases h
      rename_i hf; cases h
      exact stmtOK_block (S'' := o'.S) (chkLP_sound hX l hl) (DScope.filterC_le _ _)
        (DScope.filterC_fresh _ _) (Mode.retFree_of hf)
  | .callPtr m lay srcs body, S, md, ms, cs, o, h => by
      simp only [chkSP] at h
      split at h; swap; all_goals (try cases h)
      rename_i t inner hcr
      split at h; swap; all_goals (try cases h)
      rename_i t' g args hic
      split at h; swap; all_goals (try cases h)
      rename_i as G has hG
      split at h; swap; all_goals (try cases h)
      rename_i b hb1
      split at h; swap; · cases h
      rename_i oG hbody
      split at h; swap; · cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic]
      exact chkSP_callPtr_step hX has hG hb1 (chkSP_sound hX body hbody)
        (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) (Option.some.inj h).symm

theorem chkLP_sound (hX : Conforms X st A) : ∀ (c : LP) {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt}
    {ss : List CStmt} {o : SOut}, chkLP st A S md c ms ss = some o → StmtListOK X S o.S o.ft o.rv md ms ss
  | .nil, _, _, ms, ss, _, h => by
      simp only [chkLP] at h
      split at h; swap; · cases h
      rename_i hc; cases h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact stmtListOK_nil
  | .cons n hc t, _, _, ms, s :: ss, _, h => by
      simp only [chkLP] at h
      split at h; swap; · cases h
      rename_i o1 h1
      split at h; swap; · cases h
      rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
      have hB := chkSP_sound hX hc h1
      rw [he.1, he.2] at hB
      rw [← List.take_append_drop n ms]
      exact stmtListOK_cons hB (chkLP_sound hX t h)
  | .cons _ _ _, _, _, _, [], _, h => by simp [chkLP] at h
end

end

/-! ## Byte level -/

/-- **The byte-level pointer-getter step**: an `SP` certificate lifted as v2's `StX.mutPureX`. -/
def chkPtrX (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) (c : SP) (ms : List VeritySolidCore.Direct.MStmt) (s : CStmt) : Option OutE :=
  if mutPureSide st noAlias sv ms s then
    match chkSP st A S md c ms s with
    | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
    | none => none
  else none

theorem chkPtrX_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    {noAlias : List String} {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {c : SP}
    {ms : List VeritySolidCore.Direct.MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    (h : chkPtrX st A noAlias S cap sv md c ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  simp only [chkPtrX] at h
  split at h; swap; · cases h
  rename_i hc
  split at h; swap; · cases h
  rename_i o1 ho1
  split at h; swap; · cases h
  cases h
  exact mutPureX_step hX hc (chkSP_sound hX c ho1)

end VscExt
