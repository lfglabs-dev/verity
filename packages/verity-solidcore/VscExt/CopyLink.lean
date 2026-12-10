-- Generic library content. See README.md, section "Model copy links (v6)".
import VscExt.PtrGet

/-!
# Model copy links (`VscExt.CopyLink`)

A model slice often copies a linked binding: `letVar x := localVar m` (or `param m`), e.g. an
inlined callee re-binding its parameter. Once the slice is consumed, the SolidCore local linked to
`m` is not linked to the copy `x`, so a later model use of `x` (an error argument, a key) is not
recognised.

**Rule (scope extension at the END of a statement that already passed).** If `StmtOK X S S' … ms cs`,
and

* `ms = pre ++ [letVar x e] ++ post`, the copy at the TOP LEVEL of the statement's model slice;
* `e` is exactly `localVar m` or `param m` (no mask, no cast: any other expression is rejected);
* the source link `l` is in the statement's OUTPUT scope `S'`, with `l.m = m`;
* `x ∉ asgL post` and `m ∉ asgL post` (structural assigned variables of the rest of the slice);
* `x ≠ m` and `x ∉ S'.mnames`;

then `StmtOK X S (S'.addLocal ⟨x, l.c, l.bits, l.fb32⟩) … ms cs` (`stmtOK_copyExt`). The new link
copies `c`, `bits` and `fb32` from the source link. Only a fall-through adds a link: the other
outcomes do not read the scope's locals.

At byte level, `x ∉ sv` holds for every certified copy: `mutPureSide` requires that no self-variable
is assigned in the slice, and `x` is (`copy_not_sv`).

The certificate layer `SQ` / `LQ` embeds `SP` (`SQ.sp`). It has the same block and pointer-call
forms with `SQ` bodies, plus `SQ.copy c np li`: the copy at model index `np`, with source link
`li` in the output scope of `c`.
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

/-! ## The model side -/

theorem lookupValue_bindValue_ne' (bindings : Env) {written query : String} (val : Nat)
    (hNe : query ≠ written) :
    lookupValue (bindValue bindings written val) query = lookupValue bindings query := by
  have hBeq : (written == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = written) && decide (a.1 = query))) =
      (fun a => a.1 == query) := by
    funext a
    by_cases h : a.1 = query <;> simp [h, hNe]
  simp [lookupValue, bindValue, hBeq, List.find?_filter, hPred]

/-- An exact copy `letVar x := localVar m` / `letVar x := param m` (no other expression). -/
def copyOf? : VeritySolidCore.Direct.MStmt → Option (String × String)
  | .letVar x (.localVar m) => some (x, m)
  | .letVar x (.param m) => some (x, m)
  | _ => none

theorem copyOf?_eq {s : VeritySolidCore.Direct.MStmt} {x m : String} (h : copyOf? s = some (x, m)) :
    ∃ e, s = .letVar x e ∧ (e = .localVar m ∨ e = .param m) := by
  unfold copyOf? at h
  split at h <;> (try cases h) <;> exact ⟨_, rfl, by simp⟩

theorem execStmtList_copy {oracle : DenoteOracle} {fields : List Field} {d1 : DenoteState}
    {x m : String} {e : VeritySolidCore.Direct.MExpr} (he : e = .localVar m ∨ e = .param m) :
    execStmtList oracle fields d1 [.letVar x e] =
      .continue { d1 with bindings := bindValue d1.bindings x (lookupValue d1.bindings m) } := by
  rcases he with rfl | rfl <;> simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr]

/-- After `pre ++ [letVar x := m] ++ post` falls through, with neither name assigned in `post`,
    the two bindings hold the same word. -/
theorem copy_lookup {oracle : DenoteOracle} {fields : List Field} {d d' : DenoteState}
    {pre post : List VeritySolidCore.Direct.MStmt} {x m : String} {e : VeritySolidCore.Direct.MExpr} (he : e = .localVar m ∨ e = .param m)
    (hxm : x ≠ m) (hx : x ∉ asgL post) (hm : m ∉ asgL post)
    (h : execStmtList oracle fields d (pre ++ [.letVar x e] ++ post) = .continue d') :
    lookupValue d'.bindings x = lookupValue d'.bindings m := by
  rw [Proofs.ModularCalls.execStmtList_append, Proofs.ModularCalls.execStmtList_append] at h
  cases h1 : execStmtList oracle fields d pre with
  | «continue» d1 =>
      rw [h1] at h; dsimp only at h
      rw [execStmtList_copy he] at h; dsimp only at h
      rw [execStmtList_preserves_unwritten_binding (by rw [← asgL_eq]; exact hx) h,
        execStmtList_preserves_unwritten_binding (by rw [← asgL_eq]; exact hm) h]
      simp [lookupValue_bindValue_ne' _ _ (Ne.symm hxm)]
  | _ => rw [h1] at h; cases h

/-- The copy link. -/
def copyLink (l : LocalLink) (x : String) : LocalLink := ⟨x, l.c, l.bits, l.fb32⟩

/-! ## The scope-extension lemma -/

/-- **Copy-link scope extension** (at the end of a statement that already passed). -/
theorem stmtOK_copyExt {X : DCtx} {S S' : DScope} {ft rv : Bool} {md : Mode} {cs : CStmt}
    {l : LocalLink} {pre post : List VeritySolidCore.Direct.MStmt} {x : String} {e : VeritySolidCore.Direct.MExpr}
    (h : StmtOK X S S' ft rv md (pre ++ [.letVar x e] ++ post) cs) (hl : l ∈ S'.locals)
    (he : e = .localVar l.m ∨ e = .param l.m) (hx : x ∉ asgL post) (hm : l.m ∉ asgL post)
    (hxm : x ≠ l.m) :
    StmtOK X S (S'.addLocal (copyLink l x)) ft rv md (pre ++ [.letVar x e] ++ post) cs := by
  intro d0 d rt hS
  obtain ⟨r, hE, hO⟩ := h d0 d rt hS
  refine ⟨r, hE, ?_⟩
  cases ho : execStmtList X.oracle X.fields d (pre ++ [.letVar x e] ++ post) with
  | «continue» d' =>
      rw [ho] at hO
      cases r with
      | normal rt' =>
          obtain ⟨hft, hR, hSh⟩ := hO
          refine ⟨hft, { hR with locals := ?_ }, hSh⟩
          intro l' hl'
          simp only [DScope.addLocal, List.mem_cons] at hl'
          rcases hl' with rfl | hl'
          · have := hR.locals l hl
            simp only [copyLink]
            rw [copy_lookup he hxm hx hm ho]
            exact this
          · exact hR.locals l' hl'
      | _ => exact hO
  | _ => rw [ho] at hO; cases r <;> exact hO

theorem mem_asgL_of_letVar {x : String} {e : VeritySolidCore.Direct.MExpr} :
    ∀ {ms : List VeritySolidCore.Direct.MStmt}, (.letVar x e : VeritySolidCore.Direct.MStmt) ∈ ms → x ∈ asgL ms
  | [], h => by cases h
  | s :: ss, h => by
      rw [asgL]
      rcases List.mem_cons.mp h with rfl | h
      · simp [asgS]
      · exact List.mem_append_right _ (mem_asgL_of_letVar h)

/-- At byte level the copy target is not a self-variable: `mutPureSide` forbids assigning one. -/
theorem copy_not_sv {st : DStatic} {noAlias sv : List String} {ms : List VeritySolidCore.Direct.MStmt}
    {cs : CStmt} {x : String} {e : VeritySolidCore.Direct.MExpr} (hc : mutPureSide st noAlias sv ms cs = true)
    (hmem : (.letVar x e : VeritySolidCore.Direct.MStmt) ∈ ms) : x ∉ sv := by
  intro hx
  simp only [mutPureSide, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  have h1 := hc.1.1.1 x hx
  rw [List.contains_iff_mem.mpr (mem_asgL_of_letVar hmem)] at h1; cases h1

/-! ## The certificate layer -/

mutual
/-- Source-level statement certificate (pointer getters with copy links). -/
inductive SQ where
  | sp (c : SP)
  | copy (c : SQ) (np li : Nat)
  | block (l : LQ)
  | callPtr (m : String) (lay : StorageLayout) (srcs : List ArgSrc) (body : SQ)
  deriving Repr

/-- Source-level list certificate. -/
inductive LQ where
  | nil
  | cons (n : Nat) (s : SQ) (t : LQ)
  deriving Repr
end

/-- The copy-link side conditions, on the output scope `S'` of the statement's slice `ms`. -/
def copyOK (S' : DScope) (ms : List VeritySolidCore.Direct.MStmt) (np li : Nat) : Option LocalLink :=
  match ms[np]?, S'.locals[li]? with
  | some s, some l =>
      match copyOf? s with
      | some (x, m) =>
          if m == l.m && x != m && !(S'.mnames.contains x) && !((asgL (ms.drop (np + 1))).contains x) &&
              !((asgL (ms.drop (np + 1))).contains m) then some (copyLink l x) else none
      | none => none
  | _, _ => none

mutual
/-- The checker. -/
def chkSQ (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) : SQ → List VeritySolidCore.Direct.MStmt → CStmt → Option SOut
  | .sp c, ms, cs => chkSP st A S md c ms cs
  | .copy c np li, ms, cs =>
      match chkSQ st A S md c ms cs with
      | some o =>
          match copyOK o.S ms np li with
          | some k => some ⟨o.ft, o.rv, o.S.addLocal k⟩
          | none => none
      | none => none
  | .block l, ms, cs =>
      match cs with
      | .block ss =>
          match chkLQ st A S md l ms ss with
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
                      match chkSQ st A ((calleeScope G.params srcs S.fmp S.smallArr S.consts).addRef b.name)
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
def chkLQ (st : DStatic) (A : DAssume) (S : DScope) (md : Mode) : LQ → List VeritySolidCore.Direct.MStmt → List CStmt → Option SOut
  | .nil, ms, ss => if ms.isEmpty && ss.isEmpty then some ⟨true, false, S⟩ else none
  | .cons n h t, ms, s :: ss =>
      match chkSQ st A S md h (ms.take n) s with
      | some o1 =>
          if o1.ft && !o1.rv then chkLQ st A o1.S md t (ms.drop n) ss else none
      | none => none
  | .cons _ _ _, _, [] => none
end

/-! ## Soundness -/

section
variable {X : DCtx} {st : DStatic} {A : DAssume}

theorem copyOK_sound {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    {np li : Nat} {k : LocalLink} (h : StmtOK X S S' ft rv md ms cs) (hk : copyOK S' ms np li = some k) :
    StmtOK X S (S'.addLocal k) ft rv md ms cs := by
  unfold copyOK at hk
  split at hk; swap; · cases hk
  rename_i s l hs hl
  split at hk; swap; · cases hk
  rename_i x m hcp
  split at hk; swap; · cases hk
  rename_i hc; cases hk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨rfl, hxm⟩, -⟩, hx⟩, hm⟩ := hc
  obtain ⟨e, rfl, he⟩ := copyOf?_eq hcp
  obtain ⟨hn, hget⟩ := List.getElem?_eq_some_iff.mp hs
  have hms : ms = ms.take np ++ [.letVar x e] ++ ms.drop (np + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hget, ← List.drop_eq_getElem_cons hn,
      List.take_append_drop]
  rw [hms] at h ⊢
  exact stmtOK_copyExt h (List.mem_of_getElem? hl) he
    (fun h' => by rw [List.contains_iff_mem.mpr h'] at hx; cases hx)
    (fun h' => by rw [List.contains_iff_mem.mpr h'] at hm; cases hm) hxm

mutual
theorem chkSQ_sound (hX : Conforms X st A) : ∀ (c : SQ) {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt}
    {cs : CStmt} {o : SOut}, chkSQ st A S md c ms cs = some o → StmtOK X S o.S o.ft o.rv md ms cs
  | .sp c, _, _, _, _, _, h => chkSP_sound hX c h
  | .copy c np li, _, _, _, _, _, h => by
      simp only [chkSQ] at h
      split at h; swap; · cases h
      rename_i o1 h1
      split at h; swap; · cases h
      rename_i k hk; cases h
      exact copyOK_sound (chkSQ_sound hX c h1) hk
  | .block l, _, _, _, cs, _, h => by
      simp only [chkSQ] at h
      split at h; swap; · cases h
      rename_i ss
      split at h; swap; · cases h
      rename_i o' hl
      split at h; swap; · cases h
      rename_i hf; cases h
      exact stmtOK_block (S'' := o'.S) (chkLQ_sound hX l hl) (DScope.filterC_le _ _)
        (DScope.filterC_fresh _ _) (Mode.retFree_of hf)
  | .callPtr m lay srcs body, S, md, ms, cs, o, h => by
      simp only [chkSQ] at h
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
      exact chkSP_callPtr_step hX has hG hb1 (chkSQ_sound hX body hbody)
        (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) (Option.some.inj h).symm

theorem chkLQ_sound (hX : Conforms X st A) : ∀ (c : LQ) {S : DScope} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt}
    {ss : List CStmt} {o : SOut}, chkLQ st A S md c ms ss = some o → StmtListOK X S o.S o.ft o.rv md ms ss
  | .nil, _, _, ms, ss, _, h => by
      simp only [chkLQ] at h
      split at h; swap; · cases h
      rename_i hc; cases h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact stmtListOK_nil
  | .cons n hc t, _, _, ms, s :: ss, _, h => by
      simp only [chkLQ] at h
      split at h; swap; · cases h
      rename_i o1 h1
      split at h; swap; · cases h
      rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
      have hB := chkSQ_sound hX hc h1
      rw [he.1, he.2] at hB
      rw [← List.take_append_drop n ms]
      exact stmtListOK_cons hB (chkLQ_sound hX t h)
  | .cons _ _ _, _, _, _, [], _, h => by simp [chkLQ] at h
end

end

/-! ## Byte level -/

/-- **The byte-level step with copy links**: an `SQ` certificate lifted as `chkPtrX`. -/
def chkPtrXQ (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) (c : SQ) (ms : List VeritySolidCore.Direct.MStmt) (s : CStmt) : Option OutE :=
  if mutPureSide st noAlias sv ms s then
    match chkSQ st A S md c ms s with
    | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
    | none => none
  else none

theorem chkPtrXQ_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat} {ans : Answerer}
    {noAlias : List String} {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {c : SQ}
    {ms : List VeritySolidCore.Direct.MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    (h : chkPtrXQ st A noAlias S cap sv md c ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  simp only [chkPtrXQ] at h
  split at h; swap; · cases h
  rename_i hc
  split at h; swap; · cases h
  rename_i o1 ho1
  split at h; swap; · cases h
  cases h
  exact mutPureX_step hX hc (chkSQ_sound hX c ho1)

end VscExt
