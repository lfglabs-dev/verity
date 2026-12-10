import VeritySolidCore.Direct.CertStmt

/-!
# Soundness of the statement checker

`chkStmt_sound` / `chkList_sound`, by mutual recursion on the certificate.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {st : DStatic} {A : DAssume}

/-! ## Inversions -/

theorem unGetterPrelude_eq {ss rest : List CStmt} {g r h : String}
    (hu : unGetterPrelude ss = some (g, r, h, rest)) : ss = getterPrelude g r h ++ rest := by
  unfold unGetterPrelude at hu
  split at hu
  · simp only [obind_eq_some] at hu
    obtain ⟨⟨r1, tgt⟩, h1, ⟨ts, inner⟩, h2, ⟨ts', g', as⟩, h3, ⟨h', r'⟩, h4, u, he, hr⟩ := hu
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he'
    rw [CV.storageAlias?_eq h1, CV.captureReturn?_eq h2, CV.internalCall?_eq h3,
      CV.storageAliasFrom?_eq h4]
    rfl
  · cases hu

theorem getterShape_sound {G : InternalFunction} {C : Nat} {lay : StorageLayout}
    (h : getterShape G = some (C, lay)) : IsSlotGetter G C lay := by
  unfold getterShape at h
  split at h
  · rename_i b hb
    simp only [obind_eq_some] at h
    obtain ⟨ss, hss, h⟩ := h
    split at h
    · rename_i s1 s2
      simp only [obind_eq_some] at h
      obtain ⟨inner, hin, h⟩ := h
      split at h
      · rename_i s3
        simp only [obind_eq_some] at h
        obtain ⟨⟨n, w, l⟩, h3, u, he, hr⟩ := h
        cases hr
        have he' := ensure_eq he
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
        obtain ⟨⟨⟨hp, hs⟩, hk⟩, rfl⟩ := he'
        refine ⟨hp, b.name, b.ty, ?_, ?_⟩
        · obtain ⟨bn, bt, bs⟩ := b; simp only at hs; rw [hb, hs]
        · rw [CV.block?_eq hss, CV.block?_eq hin, CV.isSkip_eq hk, CV.storageAliasAssignSlot?_eq h3]
      · cases h
    · cases h
  · cases h

theorem argLinks_sound {S : DScope} :
    ∀ {es : List MExpr} {ces : List CExpr} {bs : List Nat}, argLinks S es ces = some bs →
      ArgsOK X S es ces bs
  | [], [], bs, h => by simp only [argLinks, Option.some.injEq] at h; subst h; trivial
  | e :: es, ce :: ces, bs, h => by
      simp only [argLinks, obind_eq_some] at h
      obtain ⟨bs', hbs, h⟩ := h
      split at h
      · rename_i k k' hk hk'
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨rfl, hlt⟩ := hc
          rw [MV.lit?_eq hk, CV.word?_eq hk']
          exact ⟨exprOK_lit hlt hlt, argLinks_sound hbs⟩
        · cases h
      · simp only [obind_eq_some] at h
        obtain ⟨l, hl, hr⟩ := h
        cases hr
        have hm := List.mem_of_find?_eq_some hl
        have hp := List.find?_some hl
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
        exact ⟨exprOK_read hm hp.1.1 hp.1.2 hp.2, argLinks_sound hbs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [argLinks] at h

theorem lvVar_eq {lv : LValue} {c : String}
    (h : (match lv with | .var y => y == c | _ => false) = true) : lv = .var c := by
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

theorem lvStorage_eq {lv : LValue} {f : String}
    (h : (match lv with | .storage n => n == f | _ => false) = true) : lv = .storage f := by
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

theorem writeSlots_eq {fields : List Field} {f : String} {slot : Nat}
    (h : (match findFieldWriteSlots fields f with | some [s] => s == slot | _ => false) = true) :
    findFieldWriteSlots fields f = some [slot] := by
  split at h
  · rename_i s hs; simp only [beq_iff_eq] at h; rw [hs, h]
  · cases h

theorem not_mem_of_false {l : List String} {a : String} (h : l.contains a = false) : a ∉ l :=
  fun hm => by rw [List.contains_iff_mem.mpr hm] at h; cases h

theorem orElse_eq_some {α : Type} {a b : Option α} {r : α}
    (h : (a.orElse fun _ => b) = some r) : a = some r ∨ b = some r := by
  cases a <;> simp_all [Option.orElse]

theorem lvVarSome_eq {lv : LValue} {x : String}
    (h : (match lv with | .var y => some y | _ => none) = some x) : lv = .var x := by
  split at h
  · cases h; rfl
  · cases h

/-! ## The recursion -/

/-- The soundness statement of the statement checker, for one certificate. -/
def StmtSoundFor (X : DCtx) (st : DStatic) (A : DAssume) (c : StC) : Prop :=
  ∀ {S : DScope} {md : Mode} {ms : List MStmt} {cs : CStmt} {o : SOut},
    chkStmt st A S md c ms cs = some o → StmtOK X S o.S o.ft o.rv md ms cs

/-- The soundness statement of the list checker, for one certificate. -/
def ListSoundFor (X : DCtx) (st : DStatic) (A : DAssume) (c : LC) : Prop :=
  ∀ {S : DScope} {md : Mode} {ms : List MStmt} {ss : List CStmt} {o : SOut},
    chkList st A S md c ms ss = some o → StmtListOK X S o.S o.ft o.rv md ms ss

section
variable {S : DScope} {md : Mode} {ms : List MStmt} {cs : CStmt} {o : SOut}

theorem chkStmt_skip_sound (h : chkStmt st A S md (.skip) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff] at he'
  obtain ⟨rfl, hs⟩ := he'
  rw [CV.isSkip_eq hs]; exact stmtOK_skip

theorem chkStmt_block_sound {l : LC} (ih_l : ListSoundFor X st A l)
    (h : chkStmt st A S md (.block l) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ss, hss, o', hl, u, hf, hr⟩ := h
  cases hr
  rw [CV.block?_eq hss]
  exact stmtOK_block (S'' := o'.S) (ih_l hl) (DScope.filterC_le _ _) (DScope.filterC_fresh _ _)
    (Mode.retFree_of (ensure_eq hf))

theorem chkStmt_unchecked_sound {b : StC}
    (ih : StmtSoundFor X.unchk { st with checked := false } A b)
    (h : chkStmt st A S md (.unchecked b) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨body, hb, o', hl, u, hf, hr⟩ := h
  cases hr
  rw [CV.unchecked?_eq hb]
  exact stmtOK_unchecked (ih hl) (List.isEmpty_iff.mp (ensure_eq hf))

theorem chkStmt_selfCleanup_sound {i : Nat} (h : chkStmt st A S md (.selfCleanup i) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨l, hl, ⟨lv, e⟩, ha, ⟨n, x⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨⟨⟨rfl, hfb⟩, hlv⟩, hx⟩, h0⟩, hn⟩, hb⟩ := he'
  rw [CV.assign?_eq ha, lvVar_eq hlv, CV.cleanup?_eq hc, CV.var?_eq hx]
  exact stmtOK_selfCleanup (List.mem_of_getElem? hl) hfb h0 hn hb

theorem chkStmt_require_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.require c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, name, args⟩, hre, ⟨cc, name', cargs⟩, hrc, bits, hbits,
    ⟨bc, nc⟩, hce, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨rfl, hmem⟩, hbc⟩ := he'
  rw [split_last hlast, MSV.requireError?_eq hre, CV.requireCustom?_eq hrc]
  exact stmtOK_requireCustom (chkExpr_sound hX c hce) hbc (argLinks_sound hbits)
    (hX.errors _ (List.contains_iff_mem.mp hmem))

/-- The scope after an `if`, for the first branch. -/
theorem branch1 {S1 S2 : DScope} {ft1 ft2 rv1 rv2 : Bool} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S1 ft1 rv1 md ms cs) :
    let sa := if !ft1 && !rv1 then S2.smallArr
      else if !ft2 && !rv2 then S1.smallArr
      else S1.smallArr.filter (S2.smallArr.contains ·)
    let Sm := if !ft1 then S2 else if !ft2 then S1 else S1.meet S2
    StmtOK X S { Sm with smallArr := sa } ft1 rv1 md ms cs := by
  cases ft1 <;> cases ft2 <;> cases rv1 <;> cases rv2
  all_goals dsimp only; simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | exact h
    | exact h.rescope (fun h => absurd h Bool.false_ne_true)
    | exact h.rescope (fun _ _ hs => hs)
    | exact h.rescope (fun _ _ hs => (List.mem_filter.mp hs).1)
    | exact h.weaken ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ h => h, fun _ h => h, fun _ hs => (List.mem_filter.mp hs).1⟩
    | exact h.weaken (DScope.meet_le_left _ _)

theorem branch2 {S1 S2 : DScope} {ft1 ft2 rv1 rv2 : Bool} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S2 ft2 rv2 md ms cs) :
    let sa := if !ft1 && !rv1 then S2.smallArr
      else if !ft2 && !rv2 then S1.smallArr
      else S1.smallArr.filter (S2.smallArr.contains ·)
    let Sm := if !ft1 then S2 else if !ft2 then S1 else S1.meet S2
    StmtOK X S { Sm with smallArr := sa } ft2 rv2 md ms cs := by
  cases ft1 <;> cases ft2 <;> cases rv1 <;> cases rv2
  all_goals dsimp only; simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | exact h
    | exact h.rescope (fun h => absurd h Bool.false_ne_true)
    | exact h.rescope (fun _ _ hs => hs)
    | exact h.rescope (fun _ _ hs => List.contains_iff_mem.mp (List.mem_filter.mp hs).2)
    | exact h.weaken ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ h => h, fun _ h => h, fun _ hs => List.contains_iff_mem.mp (List.mem_filter.mp hs).2⟩
    | exact h.weaken (DScope.meet_le_right _ _)

theorem chkStmt_ifElse_sound (hX : Conforms X st A) {c : ECert} {t : StC} {e : StC}
    (ih_t : StmtSoundFor X st A t) (ih_e : StmtSoundFor X st A e)
    (h : chkStmt st A S md (.ifElse c t e) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, mt, me⟩, hite, ⟨cc, ct, ce⟩, hif, ⟨bc, nc⟩, hce, o1, h1, o2,
    h2, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have hbc := ensure_eq he
  simp only [decide_eq_true_eq] at hbc
  rw [split_last hlast, MSV.ite?_eq hite, CV.ifElse?_eq hif]
  exact stmtOK_ifElse (chkExpr_sound hX c hce) hbc (branch1 (ih_t h1)) (branch2 (ih_e h2))

theorem chkStmt_ifElseNot_sound (hX : Conforms X st A) {c : ECert} {t : StC} {e : StC}
    (ih_t : StmtSoundFor X st A t) (ih_e : StmtSoundFor X st A e)
    (h : chkStmt st A S md (.ifElseNot c t e) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, mt, me⟩, hite, ⟨cc0, ct, ce⟩, hif, h⟩ := h
  cases cc0 with
  | unary op cc =>
    cases op with
    | logicalNot =>
      simp only [obind_eq_some] at h
      obtain ⟨_, h0, ⟨bc, nc⟩, hce, o1, h1, o2, h2, u, he, hr⟩ := h
      cases h0; cases hr
      have hbc := ensure_eq he; simp only [decide_eq_true_eq] at hbc
      rw [split_last hlast, MSV.ite?_eq hite, CV.ifElse?_eq hif]
      exact stmtOK_ifElseNot (chkExpr_sound hX c hce) hbc (branch1 (ih_t h1)) (branch2 (ih_e h2))
    | _ => simp at h
  | _ => simp at h

theorem chkStmt_ret1_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.ret1 c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, es, hes, ces, hces, h⟩ := h
  split at h
  · rename_i e ce r
    simp only [obind_eq_some] at h
    obtain ⟨⟨b, nr⟩, hce, u, he, hr⟩ := h
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at he'
    obtain ⟨⟨hv, hbr⟩, hr⟩ := he'
    rw [split_last hlast, MSV.returnValues?_eq hes, CV.returnValues?_eq hces]
    exact stmtOK_return1 ((chkExpr_sound hX c hce).widen hbr) hr (CV.var?_none hv)
  · cases h

theorem chkStmt_setStorage_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.setStorage c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨f, e⟩, hss, ⟨lv, ce⟩, ha, slot, hsl, ⟨b, nr⟩, hce, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨hlv, hv⟩, hsr⟩, hb⟩, hcb⟩, hsa⟩, hws⟩ := he'
  obtain ⟨fld, cf, hs, hfind, hp, ht, hcf, hsc⟩ := scalarFieldOK_sound hsl
  rw [split_last hlast, MSV.setStorage?_eq hss, CV.assign?_eq ha, lvStorage_eq hlv]
  exact stmtOK_setStorage ((chkExpr_sound hX c hce).widen hb) (fun x hx => CV.var?_none hv x hx)
    (CV.isStorageRead_false hsr) (hX.fields ▸ hfind) hp ht (hX.fields ▸ writeSlots_eq hws) hs
    (VeritySolidCore.Bridge.storageField?_of_fieldFor hX.layout hcf) hsc
    (hX.cleanBool.trans hcb) hsa

theorem chkStmt_declNone_sound (h : chkStmt st A S md (.declNone) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, e⟩, hd, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at he'
  obtain ⟨⟨rfl, rfl⟩, hty⟩ := he'
  rw [CV.varDecl?_eq hd]
  by_cases hf : isFB32Ty ty = true
  · simp only [hf, ↓reduceIte]; rw [isFB32Ty_eq hf]; exact stmtOK_varDeclNoneFB32
  · simp only [hf, ↓reduceIte]
    exact stmtOK_varDeclNone (hty.resolve_right hf)

theorem chkStmt_declBind_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.declBind c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce, hce, last, hlast, ⟨m, e⟩, hl, ⟨b, nr⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  subst hce
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he'
  obtain ⟨hty, hm⟩ := he'
  rw [CV.varDecl?_eq hd, split_last hlast, MSV.letVar?_eq hl]
  exact stmtOK_declBind (chkExpr_sound hX c hc) hty (not_mem_of_false hm)

theorem chkStmt_declAlias_sound (hX : Conforms X st A) {me : MExpr} {c : ECert}
    (h : chkStmt st A S md (.declAlias me c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce, hce, m, hm, ⟨b, nr⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  subst hce
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff] at he'
  obtain ⟨⟨rfl, rfl⟩, hty⟩ := he'
  rw [CV.varDecl?_eq hd]
  exact stmtOK_declAlias (chkExpr_sound hX c hc) (MV.read?_eq hm) hty

theorem chkStmt_declEnv_sound (hX : Conforms X st A) {w : EnvW} {c : ECert}
    (h : chkStmt st A S md (.declEnv w c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce, hce, ⟨b, nr⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  subst hce
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff] at he'
  obtain ⟨⟨⟨rfl, rfl⟩, hw⟩, hty⟩ := he'
  rw [CV.varDecl?_eq hd]
  exact stmtOK_declEnv (chkExpr_sound hX c hc) hw hty

theorem chkStmt_assignBind_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.assignBind c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lv, ce⟩, ha, x, hx, last, hlast, ⟨m, e⟩, hl, ⟨b, nr⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨hv, hsr⟩, hxw⟩, hm⟩ := he'
  have hs : MBinds last m e := by
    rcases orElse_eq_some hl with h1 | h1
    · exact Or.inl (MSV.letVar?_eq h1)
    · exact Or.inr (MSV.assignVar?_eq h1)
  rw [CV.assign?_eq ha, lvVarSome_eq hx, split_last hlast]
  exact stmtOK_assignBind (chkExpr_sound hX c hc) hs (fun y hy => CV.var?_none hv y hy)
    (CV.isStorageRead_false hsr) hxw (not_mem_of_false hm)

theorem chkStmt_assignAlias_sound (h : chkStmt st A S md (.assignAlias) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lv, ce⟩, ha, x, hx, y, hy, S', hS', u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq] at he'
  obtain ⟨⟨rfl, hxy⟩, hxw⟩ := he'
  rw [CV.assign?_eq ha, lvVarSome_eq hx, CV.var?_eq hy]
  unfold aliasOf at hS'
  split at hS'
  · rename_i l hl
    cases hS'
    have hc := List.find?_some hl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨rfl, hfb⟩ := hc
    exact stmtOK_assignAliasLocal (List.mem_of_find?_eq_some hl) hfb hxy hxw
  · split at hS'
    · rename_i _ e hf
      cases hS'
      have hc := List.find?_some hf
      simp only [beq_iff_eq] at hc
      obtain ⟨y', w⟩ := e
      simp only at hc
      subst hc
      exact stmtOK_assignAliasEnv (List.mem_of_find?_eq_some hf) hxy hxw
    · cases hS'

theorem callOKB_sound (hX : Conforms X st A) {g : String} {G : InternalFunction}
    {as : List String} {srcs : List ArgSrc} (hg : st.lk g = some G)
    (h : callOKB st S G as srcs ms = true) : CallOK X S g as G srcs ms := by
  simp only [callOKB, callOKAnyB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', ] at h
  obtain ⟨⟨⟨⟨⟨hw, hnd⟩, hlen⟩, hl⟩, hf⟩, hck⟩ := h
  exact ⟨hX.lk hg, paramSrcsB_sound hw, hnd, hlen, argsLinkedB_sound hl, hX.chkT hck,
    fun n hn => not_mem_of_false (asgL_eq _ ▸ (hf n hn))⟩

theorem chkStmt_callVoid_sound (hX : Conforms X st A) {srcs : List ArgSrc} {body : StC}
    (ih : StmtSoundFor X.chk { st with checked := true } A body)
    (h : chkStmt st A S md (.callVoid srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, oG, hb, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, callOKAnyB, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨rfl, rfl⟩, hret⟩, ⟨⟨⟨⟨hw, hnd⟩, hlen⟩, hl⟩, hf⟩⟩ := he'
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  exact stmtOK_callVoidAny (hX.lk hG) (paramSrcsB_sound hw) hnd hlen (argsLinkedB_sound hl)
    (fun n hn => not_mem_of_false (asgL_eq _ ▸ (hf n hn))) hret (ih hb)

theorem oneWordRet_sound {G : InternalFunction} (h : oneWordRet G = true) :
    ∃ b, G.returns = [b] ∧ (b.ty = Ty.uint256 ∨ b.ty = Ty.address) := by
  unfold oneWordRet at h
  split at h
  · rename_i b hb; exact ⟨b, hb, isWordTyC_cases h⟩
  · cases h

theorem coeTyB_sound {ty : Ty} {bits : Nat} (h : coeTyB ty bits = true) :
    ∀ w, w < 2 ^ bits → ty.coerceValue? (Value.word w) = some (Value.word w) := fun w hw => by
  simp only [coeTyB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact coerce_word_of (isWordTyC_cases h) w
  · cases ty <;> simp_all
    exact coerce_bool_word (pow_mono_lt hw h)

theorem oneCoeRet_sound {G : InternalFunction} {bits : Nat} (h : oneCoeRet G bits = true) :
    ∃ b, G.returns = [b] ∧
      ∀ w, w < 2 ^ bits → b.ty.coerceValue? (Value.word w) = some (Value.word w) := by
  unfold oneCoeRet at h
  split at h
  · rename_i b hb; exact ⟨b, hb, coeTyB_sound h⟩
  · cases h

theorem twoCoeRet_sound {G : InternalFunction} {k1 k2 : Nat} (h : twoCoeRet G k1 k2 = true) :
    ∃ b1 b2, G.returns = [b1, b2] ∧
      (∀ w, w < 2 ^ k1 → b1.ty.coerceValue? (Value.word w) = some (Value.word w)) ∧
      (∀ w, w < 2 ^ k2 → b2.ty.coerceValue? (Value.word w) = some (Value.word w)) := by
  unfold twoCoeRet at h
  split at h
  · rename_i b1 b2 hb
    simp only [Bool.and_eq_true] at h
    exact ⟨b1, b2, hb, coeTyB_sound h.1, coeTyB_sound h.2⟩
  · cases h

theorem chkStmt_callOne_sound (hX : Conforms X st A) {m : String} {bits : Nat}
    {srcs : List ArgSrc} {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.callOne m bits srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, oG, hb, t, ht, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hft⟩, hone⟩, hxw⟩, hok⟩ := he'
  obtain ⟨b, hret, hbty⟩ := oneCoeRet_sound hone
  have hB := ih hb
  rw [hft] at hB
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  exact stmtOK_callOneC (callOKB_sound hX hG hok) hret hbty hxw hB

theorem chkStmt_callNamed_sound (hX : Conforms X st A) {m : String} {bits : Nat}
    {srcs : List ArgSrc} {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.callNamed m bits srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, b, hb1, oG, hb, t, ht, l, hl,
    u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hw⟩, hsr⟩, hbn⟩, hlm⟩, hlb⟩, hxw⟩, hok⟩ := he'
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  have hl' := List.find?_some hl
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl'
  exact stmtOK_callNamed (callOKB_sound hX hG hok) (oneRet?_eq hb1) (isWordTyC_cases hw) hsr
    (by simpa using hbn) hxw (ih hb) ⟨l, List.mem_of_find?_eq_some hl, hl'.1, hlm, hl'.2, hlb⟩

theorem chkStmt_aliasDecl_sound (h : chkStmt st A S md .aliasDecl ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨x, t⟩, hc, u, he, hr⟩ := h
  cases hr
  obtain rfl : ms = [] := List.isEmpty_iff.mp (ensure_eq he)
  rw [CV.storageAlias?_eq hc]
  exact stmtOK_aliasDecl

theorem chkStmt_aliasFrom_sound {pi : Nat} (h : chkStmt st A S md (.aliasFrom pi) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨x, y⟩, hc, p, hp, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  rw [CV.storageAliasFrom?_eq hc]
  exact stmtOK_aliasFrom (List.mem_of_getElem? hp)

theorem idxAtoms_of {S : DScope} {idxs : List CExpr} (h : idxs.all (idxAtomB S) = true) :
    ∀ i ∈ idxs, idxAtomB S i = true := List.all_eq_true.mp h

theorem chkStmt_aliasAssignPath_sound (hX : Conforms X st A) {m : String} {sc : SCert}
    (h : chkStmt st A S md (.aliasAssignPath m sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨r, hn, idxs⟩, hc, ⟨p, lay⟩, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨⟨hph, hi⟩, hrf⟩ := he'
  obtain ⟨hp, hsl⟩ := chkSlot_sound hX sc hs
  rw [CV.aliasAssignPath?_eq hc]
  exact stmtOK_aliasAssignPath hsl hp hph (idxAtoms_of hi) (List.contains_iff_mem.mp hrf)

theorem chkStmt_aliasFromPath_sound (hX : Conforms X st A) {m : String} {sc : SCert}
    (h : chkStmt st A S md (.aliasFromPath m sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨x, hn, idxs⟩, hc, ⟨p, lay⟩, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨hph, hi⟩ := he'
  obtain ⟨hp, hsl⟩ := chkSlot_sound hX sc hs
  rw [CV.aliasFromPath?_eq hc]
  exact stmtOK_aliasFromPath hsl hp hph (idxAtoms_of hi)

theorem chkStmt_aliasMember_sound {pi : Nat}
    (h : chkStmt st A S md (.aliasMember pi) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨x, hn, idxs⟩, hc, p, hp, i, hi, ord, ho, ⟨off, lay⟩, hm, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨rfl, rfl⟩, hord⟩, hoff⟩ := he'
  obtain ⟨ls, hl, hf⟩ := memberAt_eq hm
  rw [CV.aliasFromPath?_eq hc, single1?_eq hi, CV.word?_eq ho]
  exact stmtOK_aliasMember (List.mem_of_getElem? hp) hl hord hf hoff

theorem chkStmt_retPtr_sound {pi : Nat} (h : chkStmt st A S md (.retPtr pi) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, h⟩ := h
  split at h
  · rename_i r m lay
    simp only [obind_eq_some] at h
    obtain ⟨p, hp, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at he'
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hc⟩, hsrc⟩, hz⟩, hl⟩ := he'
    rw [CV.returnValues?_eq hces]
    exact stmtOK_retPtr (List.mem_of_getElem? hp) hc hsrc hz (layEq_sound hl)
  all_goals cases h

theorem chkStmt_callPtr_sound (hX : Conforms X st A) {m : String} {lay : StorageLayout}
    {srcs : List ArgSrc} {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.callPtr m lay srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, b, hb1, oG, hb, t, ht, u, he,
    hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hft⟩, hsr⟩, hbn⟩, htr⟩, hok⟩ := he'
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  refine stmtOK_callPtr (callOKB_sound hX hG hok) (oneRet?_eq hb1) hsr (not_mem_of_false hbn)
    (List.contains_iff_mem.mp htr) (ih hb) fun hf => ?_
  simp only [hf, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hft
  obtain ⟨p, hp, ⟨⟨hc, hs⟩, hz⟩, hl⟩ := hft
  exact ⟨p, hp, hc, hs, hz, layEq_sound hl⟩

theorem chkStmt_aliasAssignSlot_sound (h : chkStmt st A S md .aliasAssignSlot ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨s, hs, ⟨m, e⟩, hl, C, hC, ⟨r, w, lay⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨rfl, hC256⟩, hrf⟩, hm⟩ := he'
  rw [single?_eq hs, MSV.letVar?_eq hl, MV.lit?_eq hC, CV.storageAliasAssignSlot?_eq hc]
  exact stmtOK_aliasAssignSlot (List.contains_iff_mem.mp hrf) (not_mem_of_false hm) hC256

theorem chkStmt_callEnv_sound (hX : Conforms X st A) {w : EnvW} {bits : Nat}
    {srcs : List ArgSrc} {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.callEnv w bits srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, oG, hb, t, ht, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hft⟩, hone⟩, hxw⟩, hw⟩, hok⟩ := he'
  obtain ⟨b, hret, hbty⟩ := oneWordRet_sound hone
  have hB := ih hb
  rw [hft] at hB
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  exact stmtOK_callEnv (callOKB_sound hX hG hok) hret hbty hxw hw hB

theorem chkStmt_retCallee_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.retCallee c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, h⟩ := h
  split at h
  · rename_i ce e bR
    simp only [obind_eq_some] at h
    obtain ⟨⟨b, nr⟩, hc, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at he'
    rw [CV.returnValues?_eq hces]
    exact stmtOK_retCallee (chkExpr_sound hX c hc) he'.2 (CV.var?_none he'.1)
  · cases h

theorem chkStmt_retVoid_sound (h : chkStmt st A S md (.retVoid) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, h⟩ := h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, List.isEmpty_iff] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rw [CV.returnValues?_eq hces]
    exact stmtOK_retVoid
  · cases h

theorem chkStmt_revertCustom_sound (hX : Conforms X st A)
    (h : chkStmt st A S md (.revertCustom) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨s, hs, ⟨ec, name, args⟩, hre, ⟨name', cargs⟩, hrv, bits, hbits, decl, hd, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨⟨⟨⟨⟨hz, rfl⟩, hmem⟩, hrev⟩, hw⟩, hlen⟩ := he'
  have hdecl : X.ctx.errorDecl? name = some decl := by
    rw [Context.errorDecl?, hX.reverts hrev]; exact hd
  rw [single?_eq hs, MSV.requireError?_eq hre, MV.lit?_eq hz, CV.revert?_eq hrv]
  exact stmtOK_revertCustom (argLinks_sound hbits) (hX.errors _ (List.contains_iff_mem.mp hmem))
    hdecl (wordTysB_sound hw) hlen

theorem chkArgs_sound (hX : Conforms X st A) : ∀ {as : List (Nat × ECert)} {ms : List MStmt}
    {es : List MExpr} {ces : List CExpr} {bits : List Nat},
    chkArgs st A S as ms es ces = some bits → ExprsOK X S ms es ces bits
  | [], ms, [], [], bits, h => by
      simp only [chkArgs, obind_eq_some] at h
      obtain ⟨u, he, hr⟩ := h
      cases hr
      rw [List.isEmpty_iff.mp (ensure_eq he)]
      exact exprsOK_nil
  | (n, c) :: as, ms, e :: es, ce :: ces, bits, h => by
      simp only [chkArgs, obind_eq_some] at h
      obtain ⟨⟨b, nr⟩, hc, bs, hbs, u, he, hr⟩ := h
      cases hr
      have he' := ensure_eq he
      simp only [Bool.and_eq_true] at he'
      obtain ⟨rfl, hst⟩ := he'
      rw [← List.take_append_drop n ms]
      exact exprsOK_cons (chkExpr_sound hX c hc) (chkArgs_sound hX hbs) (by rw [← asgL_eq]; exact hst)
  | [], _, [], _ :: _, _, h | [], _, _ :: _, _, _, h | _ :: _, _, [], _, _, h
  | _ :: _, _, _ :: _, [], _, h => by simp [chkArgs] at h

theorem chkStmt_emit_sound (hX : Conforms X st A) {as : List (Nat × ECert)}
    (h : chkStmt st A S md (.emit as) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨name, es⟩, hem, ⟨name', ces⟩, hce, bits, hbits, bs, hbs, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨rfl, hle⟩ := he'
  obtain ⟨⟨n, bs'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hbs
  have hn : n = name := by simpa using List.find?_some hf
  subst hn
  rw [split_last hlast, MSV.emit?_eq hem, CV.emitEvent?_eq hce]
  exact stmtOK_emit ((chkArgs_sound hX hbits).widen hle) (hX.events _ (List.mem_of_find?_eq_some hf))

theorem chkStmt_revertEmpty_sound
    (h : chkStmt st A S md .revertEmpty ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨r, hr', s, hs, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at he'
  obtain ⟨hre, rfl⟩ := he'
  rw [single?_eq hs, MSV.isRevertEmpty_eq hre, CV.revertError?_eq hr']
  exact stmtOK_revertEmpty

theorem chkStmt_revertString_sound
    (h : chkStmt st A S md .revertString ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨s, hs, ⟨c, m⟩, hq, r, hr', u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨hz, rfl⟩ := he'
  rw [single?_eq hs, MSV.require?_eq hq, MV.lit?_eq hz, CV.revertError?_eq hr']
  exact stmtOK_revertString

theorem chkStmt_requireString_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.requireString c) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, m⟩, hq, ⟨cc, r⟩, hrq, ⟨bc, nc⟩, hce, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨rfl, hbc⟩ := he'
  rw [split_last hlast, MSV.require?_eq hq, CV.requireStmt?_eq hrq]
  exact stmtOK_requireString (chkExpr_sound hX c hce) hbc

theorem chkStmt_assert_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.assert c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ec, hq, cc, hrq, ⟨bc, nc⟩, hce, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have hbc := ensure_eq he
  simp only [decide_eq_true_eq] at hbc
  rw [split_last hlast, MSV.assertIte?_eq hq, CV.assertStmt?_eq hrq]
  exact stmtOK_assert (chkExpr_sound hX c hce) hbc

theorem split_at {α : Type} {L : List α} {j : Nat} {a : α} (h : L[j]? = some a) :
    L = L.take j ++ [a] ++ L.drop (j + 1) := by
  obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.append_assoc, List.singleton_append, ← hj', ← List.drop_eq_getElem_cons hj,
    List.take_append_drop]

theorem aliasOKB_sound {L : List MStmt} {k : LocalLink} {j : Nat} (h : aliasOKB S L k j = true) :
    ∃ l ∈ S.locals, l.c = k.c ∧ k.bits = l.bits ∧ k.fb32 = l.fb32 ∧ ∃ A B e0,
      L = A ++ [.letVar k.m e0] ++ B ∧ MReads e0 l.m ∧ l.m ∉ stmtListAssignedVars L ∧
      k.m ∉ stmtListAssignedVars B := by
  unfold aliasOKB at h
  cases hs : L[j]? with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    dsimp only at h
    cases hl : MSV.letVar? s with
    | none => rw [hl] at h; cases h
    | some me =>
      obtain ⟨m, e0⟩ := me
      rw [hl] at h
      dsimp only at h
      cases hf : S.locals.find? (·.c == k.c) with
      | none => rw [hf] at h; cases h
      | some l =>
        rw [hf] at h
        dsimp only at h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨rfl, he⟩, hb⟩, hfb⟩, hlm⟩, hkm⟩ := h
        have hc := List.find?_some hf
        simp only [beq_iff_eq] at hc
        refine ⟨l, List.mem_of_find?_eq_some hf, hc, hb, hfb, L.take j, L.drop (j + 1), e0, ?_,
          MV.read?_eq he, not_mem_of_false (asgL_eq _ ▸ hlm), not_mem_of_false (asgL_eq _ ▸ hkm)⟩
        rw [← MSV.letVar?_eq hl]; exact split_at hs

theorem aliasesAfter_of {L : List MStmt} {ks : List (LocalLink × Nat)}
    (h : ks.all (fun kj => aliasOKB S L kj.1 kj.2) = true) : AliasesAfter S (ks.map (·.1)) L := by
  intro k hk
  obtain ⟨kj, hkj, rfl⟩ := List.mem_map.mp hk
  exact aliasOKB_sound (List.all_eq_true.mp h kj hkj)

theorem envAliasOKB_sound {L : List MStmt} {cs : List (String × EnvW)}
    (h : cs.all (envAliasOKB L) = true) : EnvAliases cs L := by
  intro c hc
  have h1 := List.all_eq_true.mp h c hc
  unfold envAliasOKB at h1
  split at h1
  · rename_i k e he
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
    obtain ⟨⟨⟨rfl, hm⟩, hw⟩, hnb⟩ := h1
    refine ⟨hw, ?_, not_mem_of_false (asgL_eq _ ▸ hnb)⟩
    cases hL : L with
    | nil => rw [hL] at he; cases he
    | cons s L' =>
        rw [hL] at he
        simp only [List.head?_cons, Option.bind_some] at he
        rw [MSV.letVar?_eq he, ← envMatch_eq hm]; rfl
  · cases h1

theorem ptrMem_of {p : PtrLink} (h : S.ptrs.any (ptrEq p) = true) : p ∈ S.ptrs := by
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp h
  rw [ptrEq_sound he]; exact hq

theorem chkStmt_storePath_sound (hX : Conforms X st A) {pv : Nat} {c : ECert} {sc : SCert}
    (h : chkStmt st A S md (.storePath pv c sc) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lb, i, ce⟩, ha, last, hlast, ⟨raw, es, ev⟩, hsr, ⟨bv, nv⟩, hce, ⟨p, lay⟩, hsl, u, he,
    hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨hlay, hraw⟩, hbv⟩, hst⟩, hp⟩, hcb⟩, hsa⟩ := he'
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl
  rw [CV.assignIndex?_eq ha, split_last hlast, MSV.setRaw?_eq hsr,
    ← List.take_append_drop pv ms.dropLast]
  exact stmtOK_storePath (isScalarLay_eq hlay) (chkExpr_sound hX c hce) hslot (ptrMem_of hp)
    (hX.fields ▸ rawFieldOk_sound hraw) hbv (asgL_eq _ ▸ hst) (hX.cleanBool.trans hcb)
    (fun d0 d rt d' s _ hR hx hes _ s' hs' => by
      rcases hsa with hempty | hmap
      · rw [hempty] at hs'; cases hs'
      · exact chkSlot_isMap_ne hX sc hmap hsl d0 d rt d' s hR hx hes s' hs')

theorem chkStmt_storePacked_sound (hX : Conforms X st A) {pv : Nat} {c : ECert} {sc : SCert}
    (h : chkStmt st A S md (.storePacked pv c sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lb, i, ce⟩, ha, ⟨body, s1, s2⟩, hsp, ⟨x, rd⟩, h1, ⟨y, es⟩, h2, ⟨p, lay⟩, hsl,
    ⟨o', b, ty⟩, hpk, ⟨raw, old, es0, ev⟩, hlt, ⟨bv, nv⟩, hce, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hes, hraw⟩, hbv⟩, hb0⟩, hob⟩, hst⟩, hold⟩, heso⟩, hevo⟩, hp⟩, hcb⟩, hsa⟩ := he'
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl
  obtain ⟨hlay, hty⟩ := packedW?_eq hpk
  rw [hlay] at hslot
  rw [MV.mexprEq_sound hes] at hlt
  rw [CV.assignIndex?_eq ha, splitLast2_eq hsp, unLaneTail_eq hlt, ← List.take_append_drop pv body]
  exact stmtOK_storePacked hty (chkExpr_sound hX c hce) hbv hb0 hob hslot (ptrMem_of hp)
    (hX.fields ▸ rawFieldOk_sound hraw) (asgL_eq _ ▸ hst) (not_mem_of_false hold) heso hevo
    (hX.cleanBool.trans hcb) hsa

theorem compound_split {ms : List MStmt} {pv n1 : Nat} {last : MStmt} {raw o t : String}
    {es1 ev es2 : MExpr} (hlast : ms.getLast? = some last)
    (hl : last = .setStorageArrayElement raw es2 (.localVar t))
    (hu : (ms.dropLast.drop (pv + n1)).take 3 = readAddTail raw o t es1 ev) :
    ms = compoundSlice (ms.dropLast.take pv) ((ms.dropLast.drop pv).take n1)
      ((ms.dropLast.drop (pv + n1)).drop 3) raw o t es1 ev es2 := by
  have h3 : ms.dropLast.drop (pv + n1) = readAddTail raw o t es1 ev ++
      (ms.dropLast.drop (pv + n1)).drop 3 := by rw [← hu, List.take_append_drop]
  have h2 : ms.dropLast.drop pv = (ms.dropLast.drop pv).take n1 ++ ms.dropLast.drop (pv + n1) := by
    rw [← List.drop_drop, List.take_append_drop]
  have h1 := split_last hlast
  rw [compoundSlice, ← hl, ← List.append_assoc (readAddTail _ _ _ _ _), ← h3,
    ← List.append_assoc ((ms.dropLast.drop pv).take n1), ← h2, ← List.append_assoc,
    List.take_append_drop]
  exact h1

theorem chkStmt_compoundAdd_sound (hX : Conforms X st A) {pv n1 : Nat} {c : ECert}
    {s1 s2 : SCert} {ks : List (LocalLink × Nat)} {ecs : List (String × EnvW)}
    (h : chkStmt st A S md (.compoundAdd pv c n1 s1 s2 ks ecs) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨cp, ce⟩, hca, last, hlast, ⟨raw', es2, et⟩, hsr, ⟨raw, o', t, es1, ev⟩, hu,
    ⟨bv, nv⟩, hce, ⟨p, lay⟩, hs1, ⟨p2, lay2⟩, hs2, u1, he1, u2, he2, u3, he3, hr⟩ := h
  cases hr
  dsimp only at *
  have he1' := ensure_eq he1
  have he2' := ensure_eq he2
  have he3' := ensure_eq he3
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_iff] at he1' he2' he3'
  obtain ⟨⟨⟨⟨⟨⟨hlay, hlay2⟩, hpp⟩, rfl⟩, het⟩, hraw⟩, hbv⟩ := he1'
  obtain ⟨⟨⟨⟨⟨⟨ho, ht⟩, hev1⟩, hevo⟩, hot⟩, hevt⟩, ht2⟩ := he2'
  obtain ⟨⟨⟨⟨⟨hks, hp⟩, hecs⟩, hck⟩, hcb⟩, hsa⟩ := he3'
  obtain ⟨-, hslot1⟩ := chkSlot_sound hX s1 hs1
  obtain ⟨-, hslot2⟩ := chkSlot_sound hX s2 hs2
  rw [← layEq_sound hlay2, ← ptrEq_sound hpp] at hslot2
  rw [CV.compoundAdd?_eq hca, compound_split hlast
    (by rw [MSV.setRaw?_eq hsr, MV.lvar?_eq het]) (unReadAddTail_eq hu)]
  exact stmtOK_compoundAdd (isScalarLay_eq hlay) (chkExpr_sound hX c hce) hbv hslot1 hslot2
    ⟨hX.fields ▸ rawFieldOk_sound hraw, not_mem_of_false ho, not_mem_of_false ht,
      (asgL_eq _ ▸ hev1), hevo, hot, hevt, (asgL_eq _ ▸ ht2), aliasesAfter_of hks,
      envAliasOKB_sound hecs, hX.chkT hck⟩ (ptrMem_of hp) (hX.cleanBool.trans hcb) hsa

theorem chkStmt_ret1Var_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.ret1Var c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, es, hes, ces, hces, h⟩ := h
  split at h
  · rename_i e ce r
    simp only [obind_eq_some] at h
    obtain ⟨x, hx, ⟨b, nr⟩, hce, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
    obtain ⟨⟨⟨rfl, hxw⟩, hbr⟩, hr⟩ := he'
    rw [split_last hlast, MSV.returnValues?_eq hes, CV.returnValues?_eq hces, CV.var?_eq hx]
    rw [CV.var?_eq hx] at hce
    exact stmtOK_return1Var ((chkExpr_sound hX c hce).widen hbr) hr hxw
  · cases h

theorem chkStmt_retCalleeVar_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.retCalleeVar c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, h⟩ := h
  split at h
  · rename_i ce e bR
    simp only [obind_eq_some] at h
    obtain ⟨x, hx, ⟨b, nr⟩, hc, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
    obtain ⟨⟨rfl, hxw⟩, hb⟩ := he'
    rw [CV.returnValues?_eq hces, CV.var?_eq hx]
    rw [CV.var?_eq hx] at hc
    exact stmtOK_retCalleeVar (chkExpr_sound hX c hc) hb hxw
  · cases h

variable {ss : List CStmt}

theorem chkList_nil_sound (h : chkList st A S md (.nil) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList, obind_eq_some] at h
  obtain ⟨u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact stmtListOK_nil

theorem chkList_cons_sound {n : Nat} {hc : StC} {t : LC} (ih_hc : StmtSoundFor X st A hc)
    (ih_t : ListSoundFor X st A t) (h : chkList st A S md (.cons n hc t) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i s ss'
    simp only [obind_eq_some] at h
    obtain ⟨o1, h1, o', h2, u, he, hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he'
    have hB := ih_hc h1
    rw [he'.1, he'.2] at hB
    rw [← List.take_append_drop n ms]
    exact stmtListOK_cons hB (ih_t h2)
  · cases h

theorem chkList_exit_sound {hc : StC} (ih_hc : StmtSoundFor X st A hc)
    (h : chkList st A S md (.exit hc) ms ss = some o) : StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i s ss'
    simp only [obind_eq_some] at h
    obtain ⟨o1, h1, u, he, hr⟩ := h
    cases hr
    have hft1 := ensure_eq he
    simp only [Bool.not_eq_true'] at hft1
    have hB := ih_hc h1
    rw [hft1] at hB
    rw [← List.append_nil ms]
    exact stmtListOK_exit hB (fun _ => rfl)
  · cases h

theorem chkList_getter_sound (hX : Conforms X st A) {raw : String} {rest : LC}
    (ih_rest : ListSoundFor X st A rest) (h : chkList st A S md (.getter raw rest) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i m ms'
    simp only [obind_eq_some] at h
    obtain ⟨⟨raw', lit⟩, hm, C, hC, ⟨g, r, hh, ss'⟩, hu, G, hG, ⟨C', lay⟩, hgs, o', hrest,
      u, he, hr⟩ := h
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at he'
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hC256⟩, hraw⟩, hr⟩, hhn⟩ := he'
    rw [MSV.letVar?_eq hm, MV.lit?_eq hC, unGetterPrelude_eq hu]
    exact stmtListOK_getter hC256 (hX.lk hG) (getterShape_sound hgs)
      (not_mem_of_false hraw) (not_mem_of_false hr) (not_mem_of_false hhn) (ih_rest hrest)
  · cases h

theorem chkList_mlet_sound (hX : Conforms X st A) {x : String} {c : ECert} {rest : LC}
    (ih_rest : ListSoundFor X st A rest) (h : chkList st A S md (.mlet x c rest) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i m ms'
    simp only [obind_eq_some] at h
    obtain ⟨⟨t, e⟩, hm, ⟨b, nr⟩, hc, o', hrest, u, he, hr⟩ := h
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he'
    obtain ⟨⟨rfl, ht⟩, hh⟩ := he'
    rw [MSV.letVar?_eq hm]
    exact stmtListOK_mlet (chkExpr_sound hX c hc) hh (not_mem_of_false ht) (ih_rest hrest)
  · cases h

theorem chkList_dlet_sound {rest : LC}
    (ih_rest : ListSoundFor X st A rest) (h : chkList st A S md (.dlet rest) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i m ms'
    simp only [obind_eq_some] at h
    obtain ⟨⟨t, e⟩, hm, o', hrest, u, he, hr⟩ := h
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he'
    rw [MSV.letVar?_eq hm]
    exact stmtListOK_deadLet he'.1 (not_mem_of_false he'.2) (ih_rest hrest)
  · cases h

theorem chkStmt_captureLit_sound (h : chkStmt st A S md .captureLit ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, h1, ss, h2, s1, h3, ces, h4, ce, h5, k, h6, r, h7, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at he'
  obtain ⟨⟨rfl, hk⟩, hr⟩ := he'
  have e1 := CV.captureReturn?_eq h1; have e2 := CV.block?_eq h2; have e3 := single1?_eq h3
  have e4 := CV.returnValues?_eq h4; have e5 := single1?_eq h5; have e6 := CV.word?_eq h6
  have e7 := single1?_eq h7
  subst e1 e2 e3 e4 e5 e6 e7
  exact stmtOK_captureLit hk hr

theorem chkStmt_captureLitFB_sound
    (h : chkStmt st A S md .captureLitFB ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, h1, ss, h2, s1, h3, ces, h4, ce, h5, k, h6, r, h7, x, hx, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at he'
  obtain ⟨rfl, hk⟩ := he'
  have e1 := CV.captureReturn?_eq h1; have e2 := CV.block?_eq h2; have e3 := single1?_eq h3
  have e4 := CV.returnValues?_eq h4; have e5 := single1?_eq h5; have e6 := CV.word?_eq h6
  have e7 := single1?_eq h7
  subst e1 e2 e3 e4 e5 e6 e7
  have hxm := List.mem_of_find?_eq_some hx
  have hxr : x.1 = r := by simpa using List.find?_some hx
  rcases x with ⟨xn, nb, w0⟩
  simp only at hxr; subst hxr
  exact stmtOK_captureLitFB hk hxm

theorem chkStmt_ret1FB_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.ret1FB c) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, es, hes, ces, hces, h⟩ := h
  split at h
  · rename_i e ce rb sh
    simp only [obind_eq_some] at h
    obtain ⟨v, hv, ⟨b, nr⟩, hc, u, he, hr⟩ := h
    cases hr
    dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
    obtain ⟨⟨⟨rfl, hb256⟩, hvb⟩, hbs⟩ := he'
    have hce := chkExpr_sound hX c hc
    rw [split_last hlast, MSV.returnValues?_eq hes, CV.returnValues?_eq hces, CV.word?_eq hv]
    exact stmtOK_return1FB (hce.widen hb256) hvb hbs
  · cases h

theorem split3 {α : Type} (l : List α) (n nd : Nat) {a : α}
    (h : (l.drop (n + nd)).head? = some a) :
    l = l.take n ++ ((l.drop n).take nd ++ a :: (l.drop (n + nd)).tail) := by
  have h' : l.drop (n + nd) = a :: (l.drop (n + nd)).tail := by
    cases hl : l.drop (n + nd) <;> simp_all
  have h2 : (l.drop n).drop nd = l.drop (n + nd) := by rw [List.drop_drop]
  calc l = l.take n ++ ((l.drop n).take nd ++ (l.drop n).drop nd) := by
        simp only [List.take_append_drop]
    _ = _ := by rw [h2, ← h']

theorem chkStmt_itePost_sound (hX : Conforms X st A) {n nd : Nat} {c : ECert} {t e : StC}
    (ih_t : StmtSoundFor X st A t) (ih_e : StmtSoundFor X st A e)
    (h : chkStmt st A S md (.itePost n nd c t e) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨cc, ct, ce⟩, h1, h⟩ := h
  cases hd : (ms.drop n).drop nd with
  | nil => simp [hd] at h
  | cons m post =>
      simp only [hd, obind_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨⟨ec, mt, me, post'⟩, ⟨⟨ec', mt', me'⟩, hm, heq⟩, ⟨bc, nc⟩, hc, o1, ho1, o2, ho2,
        u, he, hr⟩ := h
      cases heq; cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at he'
      obtain ⟨⟨⟨⟨⟨⟨hbc, hds⟩, hfr⟩, hst⟩, hft1⟩, hft2⟩, hrv⟩ := he'
      have hms : ms = ms.take n ++ ((ms.drop n).take nd ++ .ite ec' mt' me' :: post) := by
        have hsp := split3 ms n nd (by rw [← List.drop_drop, hd]; rfl)
        rw [← List.drop_drop, hd] at hsp
        simpa [MSV.ite?_eq hm] using hsp
      have h1' := ih_t ho1; have h2' := ih_e ho2
      rw [hft1] at h1'; rw [hft2, ← hrv] at h2'
      rw [CV.ifElse?_eq h1, hms]
      exact stmtOK_itePost (chkExpr_sound hX c hc) hbc hds
        (fun x hx => not_mem_of_false (asgL_eq _ ▸ hfr x hx)) (asgL_eq _ ▸ hst) h1' h2'

theorem chkList_iteMerge_sound (hX : Conforms X st A) {n nd k : Nat} {c : ECert} {t : StC}
    {rest : LC} (ih_t : StmtSoundFor X st A t) (ih_rest : ListSoundFor X st A rest)
    (h : chkList st A S md (.iteMerge n nd c k t rest) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨⟨cc, ct, ce⟩, h1, m0, h2, ⟨ec, mt, me⟩, h3, ⟨bc, nc⟩, hc, ot, hot, o', hrest, u, he,
      hr⟩ := h
    cases hr
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at he'
    obtain ⟨⟨⟨⟨⟨⟨hsk, hft⟩, hrv⟩, hbc⟩, hds⟩, hfr⟩, hst⟩ := he'
    have hot' := ih_t hot
    rw [hft, hrv] at hot'
    rw [CV.ifElse?_eq h1, CV.isSkip_eq hsk, split3 ms n nd h2, MSV.ite?_eq h3]
    exact stmtListOK_iteMerge (chkExpr_sound hX c hc) hbc hds
      (fun x hx => not_mem_of_false (asgL_eq _ ▸ hfr x hx)) (asgL_eq _ ▸ hst) hot' (ih_rest hrest)
  · cases h

theorem chkStmt_selfCleanupEnv_sound {i : Nat}
    (h : chkStmt st A S md (.selfCleanupEnv i) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨c, w⟩, hl, ⟨lv, e⟩, ha, ⟨n, x⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨rfl, hw⟩, hlv⟩, hx⟩, h0⟩, hn⟩, hb⟩ := he'
  rw [CV.assign?_eq ha, lvVar_eq hlv, CV.cleanup?_eq hc, CV.var?_eq hx]
  exact stmtOK_selfCleanupEnv (List.mem_of_getElem? hl) hw h0 hn hb

theorem map_fst_zero_eq {rs : List (Nat × Nat)} (h : rs.all (·.2 == 0) = true) :
    (rs.map (·.1)).map (·, 0) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      cases r
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hr⟩ := h
      simp [ih hr]

theorem chkStmt_retMany_sound (hX : Conforms X st A) {as : List (Nat × ECert)}
    (h : chkStmt st A S md (.retMany as) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, last, hlast, es, hes, bs, hargs, h⟩ := h
  cases md with
  | entry rs =>
      simp only [obind_eq_some] at h
      obtain ⟨u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true] at he'
      obtain ⟨⟨⟨hz, hle⟩, h256⟩, hvars⟩ := he'
      have hb256 : ∀ b ∈ rs.map (·.1), b ≤ 256 := fun b hb => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
        simpa using List.all_eq_true.mp h256 r hr
      have hvar : ∀ ce ∈ ces, ∀ x, ce = .var x → S.holdsWord x = true := fun ce hce x hx => by
        have hv := List.all_eq_true.mp hvars ce hce
        simpa [hx, CV.var?] using hv
      rw [CV.returnValues?_eq hces, split_last hlast, MSV.returnValues?_eq hes,
        ← map_fst_zero_eq hz]
      exact stmtOK_returnMany ((chkArgs_sound hX hargs).widen hle) hb256 hvar
  | _ => cases h

theorem chkStmt_declBindFB32_sound (hX : Conforms X st A) {c : ECert}
    (h : chkStmt st A S md (.declBindFB32 c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce0, hoe, ce, hcast, last, hlast, ⟨m, e⟩, hl, ⟨b, nr⟩, hc, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he'
  obtain ⟨⟨⟨⟨hty, rfl⟩, hb⟩, hm⟩, hx⟩ := he'
  rw [CV.varDecl?_eq hd, hoe, CV.castFB32?_eq hcast, isFB32Ty_eq hty, split_last hlast,
    MSV.letVar?_eq hl]
  exact stmtOK_declBindFB32 (chkExpr_sound hX c hc) hb (not_mem_of_false hx) (not_mem_of_false hm)

theorem chkStmt_revertCustomArgs_sound (hX : Conforms X st A) {as : List (Nat × ECert)}
    (h : chkStmt st A S md (.revertCustomArgs as) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, name, args⟩, hre, ⟨name', cargs⟩, hrv, bits, hbits, bs', hbs, decl, hd,
    u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq] at he'
  obtain ⟨⟨⟨⟨⟨hz, rfl⟩, hle⟩, hrev⟩, hw⟩, hlen⟩ := he'
  obtain ⟨⟨n, bs0⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hbs
  have hn : n = name := by simpa using List.find?_some hf
  cases hn
  have hdecl : X.ctx.errorDecl? name = some decl := by
    rw [Context.errorDecl?, hX.reverts hrev]; exact hd
  rw [split_last hlast, MSV.requireError?_eq hre, MV.lit?_eq hz, CV.revert?_eq hrv]
  exact stmtOK_revertCustomArgs ((chkArgs_sound hX hbits).widen hle)
    (hX.errors _ (List.mem_of_find?_eq_some hf)) hdecl (wordTysB_sound hw) hlen

theorem chkStmt_requireCustomArgs_sound (hX : Conforms X st A) {nc : Nat} {c : ECert}
    {as : List (Nat × ECert)} (h : chkStmt st A S md (.requireCustomArgs nc c as) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨last, hlast, ⟨ec, name, args⟩, hre, ⟨cc, name', cargs⟩, hrc, ⟨bc, _⟩, hc, bits, hbits,
    bs', hbs, u, he, hr⟩ := h
  cases hr
  dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨rfl, hbc⟩, hle⟩, hst⟩ := he'
  obtain ⟨⟨n, bs0⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hbs
  have hn : n = name := by simpa using List.find?_some hf
  subst hn
  rw [split_last hlast, ← List.take_append_drop nc ms.dropLast, MSV.requireError?_eq hre,
    CV.requireCustom?_eq hrc]
  exact stmtOK_requireCustomArgs (chkExpr_sound hX c hc) hbc ((chkArgs_sound hX hbits).widen hle)
    (by rw [← asgL_eq]; exact hst) (hX.errors _ (List.mem_of_find?_eq_some hf))

theorem chkStmt_retCalleeMany_sound (hX : Conforms X st A) {as : List (Nat × ECert)}
    (h : chkStmt st A S md (.retCalleeMany as) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hces, h⟩ := h
  cases md with
  | callee rs =>
      simp only [obind_eq_some] at h
      obtain ⟨bits, hbits, u, he, hr⟩ := h
      cases hr
      dsimp only at *
      have he' := ensure_eq he
      simp only [Bool.and_eq_true] at he'
      have hvar : ∀ ce ∈ ces, ∀ x, ce = .var x → S.holdsWord x = true := fun ce hce x hx => by
        have hv := List.all_eq_true.mp he'.2 ce hce
        simpa [hx, CV.var?] using hv
      rw [CV.returnValues?_eq hces]
      have hzip : ∀ (l : List (MExpr × Nat)), (l.map Prod.fst).zip (l.map Prod.snd) = l := fun l => by
        induction l with | nil => rfl | cons r l ih => cases r; simp [ih]
      have hok := stmtOK_retCalleeMany ((chkArgs_sound hX hbits).widen he'.1) (by simp) hvar
      rwa [hzip rs] at hok
  | _ => cases h

theorem chkStmt_callTwo_sound (hX : Conforms X st A) {m1 m2 : String} {k1 k2 : Nat}
    {srcs : List ArgSrc} {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.callTwo m1 m2 k1 k2 srcs body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, oG, hb, h⟩ := h
  cases ts with
  | nil => cases h
  | cons t1 ts1 => cases ts1 with
    | nil => cases h
    | cons t2 ts2 => cases ts2 with
      | nil =>
          simp only [obind_eq_some] at h
          obtain ⟨u, he, hr⟩ := h
          cases hr
          dsimp only at *
          have he' := ensure_eq he
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at he'
          obtain ⟨⟨⟨⟨⟨⟨rfl, hne⟩, hft⟩, htwo⟩, ht1⟩, ht2⟩, hok⟩ := he'
          obtain ⟨b1, b2, hret, hb1, hb2⟩ := twoCoeRet_sound htwo
          have hB := ih hb
          rw [hft] at hB
          rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
          exact stmtOK_callTwo (callOKB_sound hX hG hok) hret hne hb1 hb2 ht1 ht2 hB
      | cons _ _ => cases h

theorem chkStmt_captureVoid_sound {body : StC} (ih : StmtSoundFor X st A body)
    (h : chkStmt st A S md (.captureVoid body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, b⟩, hcr, ob, hb, u, he, hr⟩ := h
  cases hr
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at he'
  obtain ⟨hrv, hd⟩ := he'
  have hB := ih hb
  rw [hrv] at hB
  rw [CV.captureReturn?_eq hcr]
  exact stmtOK_captureVoid hB hd

theorem chkStmt_aliasFromPathOff_sound (hX : Conforms X st A) {m : String} {sc : SCert}
    (h : chkStmt st A S md (.aliasFromPathOff m sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨x, h', idxs⟩, ha, last, hlast, ord, hord, ⟨p, lay0⟩, hsl, ⟨off, lay⟩, hm, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨hph, hi⟩, hordLt⟩ := he'
  obtain ⟨hp, hslot⟩ := chkSlot_sound hX sc hsl
  obtain ⟨ls, rfl, hf⟩ := memberAt_eq hm
  rw [CV.aliasFromPath?_eq ha, split_last hlast, CV.word?_eq hord]
  exact stmtOK_aliasFromPathOff hslot hp hph hi hordLt hf

private theorem list_split_wrap {α : Type} {ms : List α} {pv n1 : Nat} {a : α}
    (hh : ((ms.drop (pv + n1)).head?) = some a) :
    ms = ms.take pv ++ (((ms.drop pv).take n1 ++ [a]) ++ (ms.drop (pv + n1)).drop 1) := by
  have h1 : ms = ms.take pv ++ ms.drop pv := (List.take_append_drop pv ms).symm
  have h2 : ms.drop pv = (ms.drop pv).take n1 ++ ms.drop (pv + n1) := by
    rw [← List.drop_drop, List.take_append_drop]
  have h3 : ms.drop (pv + n1) = a :: (ms.drop (pv + n1)).drop 1 := by
    cases h : ms.drop (pv + n1) with
    | nil => simp [h] at hh
    | cons x xs => simp [h] at hh; subst hh; rfl
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

private theorem compoundWrap_finish (hX : Conforms X st A) {isSub : Bool} {pv n1 : Nat}
    {c : ECert} {s1 s2 : SCert} {ks : List (LocalLink × Nat)} {ecs : List (String × EnvW)}
    {cp ce : CExpr} {last readS : MStmt} {raw raw' o' : String} {es1 es2 ew eo ev er : MExpr}
    {bv : Nat} {nr : Bool} {p p2 : PtrLink} {lay lay2 : StorageLayout}
    (hcw : CV.compoundWrap? cs = some (isSub, cp, ce)) (hlast : ms.getLast? = some last)
    (hsr : MSV.setRaw? last = some (raw', es2, ew))
    (hop : (if isSub then MV.sub? ew else MV.add? ew) = some (eo, ev))
    (hhead : (ms.dropLast.drop (pv + n1)).head? = some readS)
    (hlet : MSV.letVar? readS = some (o', er)) (hrr : MV.rawRead? er = some (raw, es1))
    (hc : chkExpr st A S c (ms.dropLast.take pv) ev ce = some (bv, nr))
    (hs1 : chkSlot st A S s1 ((ms.dropLast.drop pv).take n1) es1 cp = some (p, lay))
    (hs2 : chkSlot st A ((S.addLocals (ks.map (·.1))).addConsts ecs) s2
      ((ms.dropLast.drop (pv + n1)).drop 1) es2 cp = some (p2, lay2))
    (he1 : ensure (true && !st.checked && isScalarLay lay && layEq lay lay2 && ptrEq p p2 &&
      raw' == raw && MV.lvar? eo == some o' && rawFieldOk st.fields raw && decide (bv ≤ 256)) = some ())
    (he2 : ensure (!(S.mnames.contains o') &&
      exprOnlyEnvAndUnwrittenLocals (asgL ((ms.dropLast.drop pv).take n1)) ev &&
      exprOnlyEnvAndUnwrittenLocals [o'] ev &&
      exprOnlyEnvAndUnwrittenLocals (asgL ((ms.dropLast.drop (pv + n1)).drop 1)) ev &&
      exprOnlyEnvAndUnwrittenLocals (asgL ((ms.dropLast.drop (pv + n1)).drop 1)) (.localVar o')) = some ())
    (he3 : ensure (ks.all (fun kj => aliasOKB S (((ms.dropLast.drop pv).take n1) ++ [.letVar o' (.storageArrayElement raw es1)]) kj.1 kj.2) &&
      S.ptrs.any (ptrEq p) &&
      ecs.all (envAliasOKB (((ms.dropLast.drop pv).take n1) ++ [.letVar o' (.storageArrayElement raw es1)])) &&
      !A.cleanBoolSlots && S.smallArr.isEmpty) = some ()) :
    StmtOK X S S true false md ms cs := by
  have h1 := ensure_eq he1; have h2 := ensure_eq he2; have h3 := ensure_eq he3
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_iff] at h1 h2 h3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hunchk⟩, hsc⟩, hlay⟩, hp2⟩, rfl⟩, heo⟩, hrf⟩, hbv⟩ := h1
  obtain ⟨⟨⟨⟨hoF, hev1⟩, hevO⟩, hev2⟩, ho2⟩ := h2
  obtain ⟨⟨⟨⟨hks, hp⟩, hecs⟩, hcb⟩, hsa⟩ := h3
  obtain ⟨-, hslot1⟩ := chkSlot_sound hX s1 hs1
  obtain ⟨-, hslot2⟩ := chkSlot_sound hX s2 hs2
  rw [← layEq_sound hlay, ← ptrEq_sound hp2] at hslot2
  have hew : ew = wrapMExpr isSub (.localVar o') ev := by
    cases isSub <;> simp [wrapMExpr] at hop ⊢
    · rw [MV.add?_eq hop, MV.lvar?_eq heo]
    · rw [MV.sub?_eq hop, MV.lvar?_eq heo]
  have hms : ms = compoundWrapSlice isSub (ms.dropLast.take pv) ((ms.dropLast.drop pv).take n1)
      ((ms.dropLast.drop (pv + n1)).drop 1) raw' o' es1 ev es2 := by
    conv_lhs => rw [split_last hlast, list_split_wrap hhead, MSV.letVar?_eq hlet, MV.rawRead?_eq hrr,
      MSV.setRaw?_eq hsr, hew]
    simp [compoundWrapSlice, List.append_assoc]
  rw [hms, CV.compoundWrap?_eq hcw]
  exact stmtOK_compoundWrap (isScalarLay_eq hsc) (chkExpr_sound hX c hc) hbv hslot1 hslot2
    ⟨hX.checked.trans hunchk, hX.fields ▸ rawFieldOk_sound hrf, not_mem_of_false hoF,
      asgL_eq _ ▸ hev1, hevO, asgL_eq _ ▸ hev2, asgL_eq _ ▸ ho2,
      aliasesAfter_of hks, envAliasOKB_sound hecs⟩ (ptrMem_of hp) (hX.cleanBool.trans hcb) hsa

theorem chkStmt_compoundWrap_sound (hX : Conforms X st A) {isSub : Bool} {pv n1 : Nat}
    {c : ECert} {s1 s2 : SCert} {ks : List (LocalLink × Nat)} {ecs : List (String × EnvW)}
    (h : chkStmt st A S md (.compoundWrap isSub pv c n1 s1 s2 ks ecs) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  cases isSub <;> simp only [chkStmt, obind_eq_some, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨⟨isSub', cp, ce⟩, hcw, last, hlast, ⟨raw', es2, ew⟩, hsr, ⟨eo, ev⟩, hop,
      readS, hhead, ⟨o', er⟩, hlet, ⟨raw, es1⟩, hrr, ⟨bv, nr⟩, hc, ⟨p, lay⟩, hs1, ⟨p2, lay2⟩, hs2,
      _, he1, _, he2, _, he3, hr⟩ := h
    cases hr; dsimp only at *
    have his : isSub' = false := by
      have := ensure_eq he1; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.1.1
    subst his
    exact compoundWrap_finish hX hcw hlast hsr (by simpa using hop) hhead hlet hrr hc hs1 hs2
      (by simpa using he1) he2 he3
  · obtain ⟨⟨isSub', cp, ce⟩, hcw, last, hlast, ⟨raw', es2, ew⟩, hsr, ⟨eo, ev⟩, hop,
      readS, hhead, ⟨o', er⟩, hlet, ⟨raw, es1⟩, hrr, ⟨bv, nr⟩, hc, ⟨p, lay⟩, hs1, ⟨p2, lay2⟩, hs2,
      _, he1, _, he2, _, he3, hr⟩ := h
    cases hr; dsimp only at *
    have his : isSub' = true := by
      have := ensure_eq he1; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.1.1
    subst his
    exact compoundWrap_finish hX hcw hlast hsr (by simpa using hop) hhead hlet hrr hc hs1 hs2
      (by simpa using he1) he2 he3

theorem chkStmt_assignAliasFB32_sound {i : Nat} :
    StmtSoundFor X st A (.assignAliasFB32 i) := by
  intro S md ms cs o h
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lv, ce⟩, hx, x, hlv, y, hy, l, hl, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have hlv' : lv = .var x := by cases lv <;> simp_all
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hfb⟩, hbits⟩, hxf⟩ := he'
  rw [CV.assign?_eq hx, hlv', CV.var?_eq hy]
  exact stmtOK_assignAliasFB32 (List.mem_of_getElem? hl) hfb hbits hxf

theorem chkStmt_declAliasFB32_sound {i : Nat} :
    StmtSoundFor X st A (.declAliasFB32 i) := by
  intro S md ms cs o h
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, init⟩, hx, ce, hinit, y, hy, l, hl, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨rfl, hty⟩, rfl⟩, hfb⟩, hbits⟩ := he'
  rw [CV.varDecl?_eq hx, isFB32Ty_eq hty, hinit, CV.var?_eq hy]
  exact stmtOK_declAliasFB32 (List.mem_of_getElem? hl) hfb hbits

theorem chkStmt_callKeccakEncode_sound (hX : Conforms X st A) {pv qv hv : String}
    {srcs : List ArgSrc} : StmtSoundFor X st A (.callKeccakEncode pv qv hv srcs) := by
  intro S md ms cs o h
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ts, inner⟩, hcr, ⟨ts', g, args⟩, hic, as, has, G, hG, b, hb, ⟨preSS, tys⟩, hbp,
    es, hes, t, ht, fp, hfp, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hty⟩, hpre⟩, htf⟩, hlo⟩, hhi⟩, hpq⟩, hwk⟩, hlen⟩, hfitB⟩,
    helen⟩, hmatch⟩, hns⟩, hms⟩, hok⟩ := he'
  have hms' := mstmtListEq_eq hms; subst hms'
  have hc := callOKB_sound hX hG hok
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  exact stmtOK_callKeccakEncode hc (oneRet?_eq hb) (isFB32Ty_eq hty) (keccakBodyParts?_eq hbp) hpre
    (argSrcs_word_of_match helen hmatch) htf hfp hlo hhi hpq
    (argSrcs_eval_of_match hc.links helen hmatch hns) (abiWordFitsList_of_B hc.links hlen hfitB)
    (hX.wordEncodeKeccak hwk)

theorem chkStmt_ret1Enum_sound (hX : Conforms X st A) {raw t1 t2 t3 : String}
    {o maxVal : Nat} {sc : SCert} :
    StmtSoundFor X st A (.ret1Enum raw t1 t2 t3 o maxVal sc) := by
  intro S md ms cs out h
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨ces, hrv, hces⟩ := h
  cases ces with
  | nil => cases hces
  | cons ce ces' =>
    cases ces' with
    | cons _ _ => cases hces
    | nil =>
      simp only [obind_eq_some] at hces
      obtain ⟨⟨b, ci⟩, hix, hmd⟩ := hces
      split at hmd
      · rename_i r
        simp only [obind_eq_some] at hmd
        obtain ⟨r', hr', m0, hm0, ⟨_, e0⟩, hlv, ⟨_, _, es⟩, hup, ⟨p, lay⟩, hsc, u, he, hr⟩ := hmd
        cases hr'; cases hr; dsimp only at *
        have he' := ensure_eq he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
        obtain ⟨⟨⟨⟨⟨⟨hlay, _⟩, hraw⟩, hfit⟩, hmax⟩, hr8⟩, htail⟩ := he'
        have hlay' : lay = .packedScalar o 1 false (.enumStorage maxVal) := by
          cases lay with
          | packedScalar o' bs sg ty =>
            cases bs with
            | zero => simp at hlay
            | succ bs' =>
              cases bs' with
              | succ _ => simp at hlay
              | zero =>
                cases sg with
                | true => simp at hlay
                | false => cases ty <;> simp_all
          | _ => simp at hlay
        subst hlay'
        obtain ⟨hp, hslot⟩ := chkSlot_sound hX sc hsc
        rw [CV.returnValues?_eq hrv, CV.index?_eq hix, ← List.take_append_drop (ms.length - 5) ms,
          mstmtListEq_eq htail]
        exact stmtOK_ret1Enum hslot hp (hX.fields ▸ rawFieldOk_sound hraw) hfit hmax hr8
      · simp at hmd

theorem chkStmt_storeBoolClean_sound (hX : Conforms X st A) {pv : Nat} {c : ECert} {sc : SCert}
    (h : chkStmt st A S md (.storeBoolClean pv c sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lb, i, ce⟩, ha, ⟨body, s1, s2⟩, hsp, ⟨x, rd⟩, h1, ⟨y, es⟩, h2, ⟨p, lay⟩, hsl,
    ⟨raw, old, es0, ev⟩, hlt, ⟨bv, nv⟩, hce, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hlay⟩, hes⟩, hraw⟩, hbv⟩, hst⟩, hold⟩, heso⟩, hevo⟩, hp⟩, hsa⟩ := he'
  have hlay' : lay = .scalar .bool := by
    cases lay with | scalar t => cases t <;> simp_all | _ => simp_all
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl
  rw [hlay'] at hslot
  rw [MV.mexprEq_sound hes] at hlt
  rw [CV.assignIndex?_eq ha, splitLast2_eq hsp, unLaneTail_eq hlt, ← List.take_append_drop pv body]
  exact stmtOK_storeBoolClean (hX.cleanBool.trans hcb) (chkExpr_sound hX c hce) hbv hslot
    (ptrMem_of hp) (hX.fields ▸ rawFieldOk_sound hraw) (asgL_eq _ ▸ hst) (not_mem_of_false hold)
    heso hevo hsa

theorem chkStmt_declIncDecSlot_sound (hX : Conforms X st A) {sc : SCert}
    (h : chkStmt st A S md (.declIncDecSlot sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, init⟩, hvd, ce, hinit, cp, hcp, hlen⟩ := h
  split at hlen; · cases hlen
  simp only [obind_eq_some] at hlen
  obtain ⟨⟨raw, t0, t1, t3, t2, es⟩, ht, ⟨p, lay⟩, hsl, u, he, hr⟩ := hlen
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff,
    bne_iff_ne] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hlay⟩, hraw⟩, hchk⟩, hcb⟩, hsa⟩, hx⟩, ht0⟩, ht1⟩, ht3⟩, ht2⟩, hne⟩, hesF⟩ := he'
  have hty' : ty = .uint256 := by cases ty <;> simp_all
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl
  rw [CV.varDecl?_eq hvd, hty', hinit, incDecAdd1Target?_eq hcp,
    ← List.take_append_drop (ms.length - 6) ms, unIncDecTail_eq ht]
  exact stmtOK_declIncDecSlot (isScalarLay_eq hlay) hslot (hX.fields ▸ rawFieldOk_sound hraw)
    (hX.chkT hchk) (hX.cleanBool.trans hcb) hsa (not_mem_of_false hx) (not_mem_of_false ht0)
    (not_mem_of_false ht1) (not_mem_of_false ht3) (not_mem_of_false ht2) hne hesF

theorem chkStmt_deletePath_sound (hX : Conforms X st A) {sc : SCert}
    (h : chkStmt st A S md (.deletePath sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lb, i⟩, hcs, last, hlast, ⟨raw, es, ez⟩, hsr, ⟨p, lay⟩, hsl, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨hlay, hraw⟩, hz⟩, hcb⟩, hsa⟩ := he'
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl
  rw [CV.deleteIndex?_eq hcs, split_last hlast, MSV.setRaw?_eq hsr, MV.lit?_eq hz]
  exact stmtOK_deletePath (isScalarLay_eq hlay) hslot (hX.fields ▸ rawFieldOk_sound hraw)
    (hX.cleanBool.trans hcb) (fun d0 d rt hR d' s _ hx hes _ s' hs' => by
      rcases hsa with hempty | hmap
      · rw [hempty] at hs'; cases hs'
      · exact chkSlot_isMap_ne hX sc hmap hsl d0 d rt d' s hR hx hes s' hs')

private theorem dynFB32_eq {lay : StorageLayout}
    (h : (match lay with | .dynamicArray (.scalar (.fixedBytes 32)) => true | _ => false) = true) :
    lay = .dynamicArray (.scalar (.fixedBytes 32)) := by
  split at h <;> cases h; rfl

private theorem structDynFB32_eq {lay : StorageLayout}
    (h : (match lay with | .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: _) => true | _ => false) = true) :
    ∃ rest, lay = .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: rest) := by
  split at h <;> cases h; exact ⟨_, rfl⟩

private theorem pushArg_eq {castFB32 : Bool} {arg : CExpr} {c : String}
    (h : (if castFB32 then match arg with | .castOp (.fixedBytes 32) 32 (.var y) => y == c | _ => false
          else CV.var? arg == some c) = true) :
    arg = if castFB32 then .castOp (.fixedBytes 32) 32 (.var c) else .var c := by
  cases castFB32
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢; exact CV.var?_eq h
  · simp only [↓reduceIte] at h ⊢; split at h <;> simp_all

theorem chkStmt_arrayPushFB32_sound (hX : Conforms X st A) {sc : SCert} {li : Nat} {castFB32 : Bool}
    (h : chkStmt st A S md (.arrayPushFB32 sc li castFB32) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨base, arg⟩, hcs, l, hl, hlen⟩ := h
  split at hlen; · cases hlen
  simp only [obind_eq_some] at hlen
  obtain ⟨⟨raw, tLen, tNew, tBase, tSlot, es, m⟩, ht, ⟨p, lay⟩, hsl, s0, hs0, u, he, hr⟩ := hlen
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
    List.all_eq_true] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAK, hraw⟩, hcb⟩, hp⟩, hpb⟩, hdyn⟩, hplay⟩, hsin⟩, harg⟩, hfb⟩, hbits⟩,
    rfl⟩, heso⟩, hfr⟩, hne1⟩, hne2⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := he'
  obtain ⟨rest, hplay'⟩ := structDynFB32_eq hplay
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl; rw [dynFB32_eq hdyn] at hslot
  have hms : ms = ms.take (ms.length - 8) ++ arrayPushTail raw tLen tNew tBase tSlot es (.localVar l.m) := by
    rw [← unArrayPushTail_eq ht, List.take_append_drop]
  rw [CV.arrayPushRef0?_eq hcs, pushArg_eq harg, hms]
  exact stmtOK_arrayPushFB32 (hX.arrayKeccak hAK) (hX.fields ▸ rawFieldOk_sound hraw)
    (hX.cleanBool.trans hcb) (ptrMem_of hp) hpb (List.mem_of_getElem? hl) rfl hfb hbits hplay'
    hslot hs0 (List.contains_iff_mem.mp hsin) heso
    (fun n hn => by rw [← hms, ← asgL_eq]; exact not_mem_of_false (hfr n hn))
    hne1 hne2 hm1 hm2 hm3 hm4

theorem chkStmt_arrayPopFB32_sound (hX : Conforms X st A) {sc : SCert}
    (h : chkStmt st A S md (.arrayPopFB32 sc) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨base, hcs, hlen⟩ := h
  split at hlen; · cases hlen
  simp only [obind_eq_some] at hlen
  obtain ⟨⟨raw, tLen, tNew, tBase, tSlot, es⟩, ht, ⟨p, lay⟩, hsl, u, he, hr⟩ := hlen
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne,
    List.all_eq_true, List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAK, hraw⟩, hcb⟩, hp⟩, hpb⟩, hdyn⟩, hplay⟩, hlim⟩, hest1⟩, hest2⟩,
    hfr⟩, hne1⟩, hne2⟩ := he'
  obtain ⟨rest, hplay'⟩ := structDynFB32_eq hplay
  have hlim' : S.smallArr = [] ∨ ∃ s, ptrConstSlot? S p = some s ∧ s ∈ S.smallArr := by
    rcases hlim with hempty | hmatch
    · exact Or.inl hempty
    · right
      cases hcs0 : ptrConstSlot? S p with | none => simp [hcs0] at hmatch | some s0 =>
        simp [hcs0] at hmatch; exact ⟨s0, rfl, hmatch⟩
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl; rw [dynFB32_eq hdyn] at hslot
  have hms : ms = ms.take (ms.length - 8) ++ arrayPopTail raw tLen tNew tBase tSlot es := by
    rw [← unArrayPopTail_eq ht, List.take_append_drop]
  rw [CV.arrayPopRef0?_eq hcs, hms]
  exact stmtOK_arrayPopFB32 (hX.arrayKeccak hAK) (hX.fields ▸ rawFieldOk_sound hraw)
    (hX.cleanBool.trans hcb) (ptrMem_of hp) hpb hplay' hslot hlim' hest1 hest2
    (fun n hn => by rw [← hms, ← asgL_eq]; exact not_mem_of_false (hfr n hn)) hne1 hne2

theorem chkStmt_declArrayElemFB32_sound (hX : Conforms X st A) {sc : SCert} {li : Nat}
    (h : chkStmt st A S md (.declArrayElemFB32 sc li) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨ty, x, init⟩, hvd, ⟨cp, ci⟩, hinit, l, hl, hlen⟩ := h
  split at hlen; · cases hlen
  simp only [obind_eq_some] at hlen
  obtain ⟨⟨raw, tIdx, tLen, tBase, tSlot, tVal, m, es, mIdx⟩, ht, ⟨p, lay⟩, hsl, u, he, hr⟩ := hlen
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
    List.all_eq_true] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAK, hraw⟩, hty⟩, hdyn⟩, hp⟩, hlic⟩, hfb⟩, hbits⟩, rfl⟩, hx⟩, hest1⟩, hest2⟩,
    hfr⟩, hne1⟩, hne2⟩ := he'
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl; rw [dynFB32_eq hdyn] at hslot
  have hms : ms = ms.take (ms.length - 8) ++ arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es (.localVar l.m) := by
    rw [← unArrayElemReadTail_eq ht, List.take_append_drop]
  rw [CV.varDecl?_eq hvd, isFB32Ty_eq hty, CV.indexVar?_eq hinit, hms]
  exact stmtOK_declArrayElemFB32 (hX.arrayKeccak hAK) (hX.fields ▸ rawFieldOk_sound hraw)
    (ptrMem_of hp) (List.mem_of_getElem? hl) hlic hfb hbits (not_mem_of_false hx) hslot hest1 hest2
    (fun n hn => by rw [← hms, ← asgL_eq]; exact not_mem_of_false (hfr n hn)) hne1 hne2

theorem chkStmt_storeArrayElemFB32_sound (hX : Conforms X st A) {sc : SCert} {li lv : Nat}
    (h : chkStmt st A S md (.storeArrayElemFB32 sc li lv) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt, obind_eq_some] at h
  obtain ⟨⟨lb, ci, y⟩, hcs, lI, hlI, lV, hlV, hlen⟩ := h
  split at hlen; · cases hlen
  simp only [obind_eq_some] at hlen
  obtain ⟨⟨raw, tVal, tIdx, tLen, tBase, tSlot, es, mVal, mIdx⟩, ht, ⟨p, lay⟩, hsl, u, he, hr⟩ := hlen
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, List.all_eq_true, List.isEmpty_iff] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAK, hraw⟩, hcb⟩, hp⟩, hdyn⟩, hplay⟩, hlim⟩, hlic⟩, hlifb⟩, hlib⟩,
    rfl⟩, hlvc⟩, hlvfb⟩, hlvb⟩, rfl⟩, heIdx1⟩, hes2⟩, hes3⟩, hfr⟩, hne1⟩, hne2⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩ := he'
  obtain ⟨rest, hplay'⟩ := structDynFB32_eq hplay
  have hlim' : S.smallArr = [] ∨ ∃ s, ptrConstSlot? S p = some s ∧ s ∈ S.smallArr ∧
      lb.toExpr = .index (.var p.c) (.word 0) := by
    rcases hlim with hempty | hmatch
    · exact Or.inl hempty
    · right
      split at hmatch
      · rename_i s0 pC hcs0 hlb
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        exact ⟨s0, hcs0, List.contains_iff_mem.mp hmatch.2, hmatch.1 ▸ hlb⟩
      · cases hmatch
  obtain ⟨-, hslot⟩ := chkSlot_sound hX sc hsl; rw [dynFB32_eq hdyn] at hslot
  have hms : ms = ms.take (ms.length - 8) ++ arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es (.localVar lV.m) (.localVar lI.m) := by
    rw [← unArrayElemStoreTail_eq ht, List.take_append_drop]
  rw [CV.assignIndexVar?_eq hcs, hms]
  exact stmtOK_storeArrayElemFB32 (hX.arrayKeccak hAK) (hX.fields ▸ rawFieldOk_sound hraw)
    (hX.cleanBool.trans hcb) (ptrMem_of hp) (List.mem_of_getElem? hlI) hlic hlifb hlib
    (List.mem_of_getElem? hlV) hlvc hlvfb hlvb hplay' hslot hlim' heIdx1 hes2 hes3
    (fun n hn => by rw [← hms, ← asgL_eq]; exact not_mem_of_false (hfr n hn)) hne1 hne2 hv1 hv2 hv3 hv4

private def StC.isLeafTail : StC → Bool
  | .aliasDecl | .aliasFrom _ | .aliasAssignPath _ _ | .aliasFromPath _ _
  | .aliasMember _ | .retPtr _ | .aliasAssignSlot | .storePacked _ _ _
  | .emit _ | .revertEmpty | .revertString | .requireString _ | .assert _
  | .captureLit | .captureLitFB | .ret1FB _ | .retMany _
  | .revertCustomArgs _ | .requireCustomArgs _ _ _ | .retCalleeMany _
  | .aliasFromPathOff _ _ | .compoundWrap _ _ _ _ _ _ _ _
  | .assignAliasFB32 _ | .declAliasFB32 _ | .callKeccakEncode _ _ _ _
  | .ret1Enum _ _ _ _ _ _ _ | .storeBoolClean _ _ _ | .declIncDecSlot _
  | .deletePath _ | .arrayPushFB32 _ _ _ | .arrayPopFB32 _
  | .declArrayElemFB32 _ _ | .storeArrayElemFB32 _ _ _ => true
  | _ => false

private theorem chkStmt_leafTail_sound {X : DCtx} {st : DStatic} {A : DAssume}
    (hX : Conforms X st A) : ∀ {c : StC}, c.isLeafTail = true → StmtSoundFor X st A c
  | .aliasDecl, _ => chkStmt_aliasDecl_sound
  | .aliasFrom _, _ => chkStmt_aliasFrom_sound
  | .aliasAssignPath _ _, _ => chkStmt_aliasAssignPath_sound hX
  | .aliasFromPath _ _, _ => chkStmt_aliasFromPath_sound hX
  | .aliasMember _, _ => chkStmt_aliasMember_sound
  | .retPtr _, _ => chkStmt_retPtr_sound
  | .aliasAssignSlot, _ => chkStmt_aliasAssignSlot_sound
  | .storePacked _ _ _, _ => chkStmt_storePacked_sound hX
  | .emit _, _ => chkStmt_emit_sound hX
  | .revertEmpty, _ => chkStmt_revertEmpty_sound
  | .revertString, _ => chkStmt_revertString_sound
  | .requireString _, _ => chkStmt_requireString_sound hX
  | .assert _, _ => chkStmt_assert_sound hX
  | .captureLit, _ => chkStmt_captureLit_sound
  | .captureLitFB, _ => chkStmt_captureLitFB_sound
  | .ret1FB _, _ => chkStmt_ret1FB_sound hX
  | .retMany _, _ => chkStmt_retMany_sound hX
  | .revertCustomArgs _, _ => chkStmt_revertCustomArgs_sound hX
  | .requireCustomArgs _ _ _, _ => chkStmt_requireCustomArgs_sound hX
  | .retCalleeMany _, _ => chkStmt_retCalleeMany_sound hX
  | .aliasFromPathOff _ _, _ => chkStmt_aliasFromPathOff_sound hX
  | .compoundWrap _ _ _ _ _ _ _ _, _ => chkStmt_compoundWrap_sound hX
  | .assignAliasFB32 _, _ => chkStmt_assignAliasFB32_sound
  | .declAliasFB32 _, _ => chkStmt_declAliasFB32_sound
  | .callKeccakEncode _ _ _ _, _ => chkStmt_callKeccakEncode_sound hX
  | .ret1Enum _ _ _ _ _ _ _, _ => chkStmt_ret1Enum_sound hX
  | .storeBoolClean _ _ _, _ => chkStmt_storeBoolClean_sound hX
  | .declIncDecSlot _, _ => chkStmt_declIncDecSlot_sound hX
  | .deletePath _, _ => chkStmt_deletePath_sound hX
  | .arrayPushFB32 _ _ _, _ => chkStmt_arrayPushFB32_sound hX
  | .arrayPopFB32 _, _ => chkStmt_arrayPopFB32_sound hX
  | .declArrayElemFB32 _ _, _ => chkStmt_declArrayElemFB32_sound hX
  | .storeArrayElemFB32 _ _ _, _ => chkStmt_storeArrayElemFB32_sound hX

theorem chkList_deadGuard_sound {i : Nat} {rest : LC} (ih_r : ListSoundFor X st A rest) :
    ListSoundFor X st A (.deadGuard i rest) := by
  intro S md ms ss o h
  simp only [chkList] at h
  split at h
  · simp only [obind_eq_some] at h
    obtain ⟨l, hl, o', hr, u, he, hres⟩ := h
    cases hres
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
    obtain ⟨⟨rfl, h2b⟩, hk⟩ := he'
    exact stmtListOK_deadGuard (List.mem_of_getElem? hl) h2b hk (ih_r hr)
  · cases h

theorem chkList_iteNotCallEq0_sound (hX : Conforms X st A) {pi li : Nat} {ec : ECert} {t e : StC}
    (ht : StmtSoundFor X st A t) (heB : StmtSoundFor X st A e)
    (h : chkList st A S md (.iteNotCallEq0 pi li ec t e) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList, obind_eq_some] at h
  obtain ⟨⟨h, a0, pC, a1, vC, r, g, ct, ce⟩, hss, ⟨pre, c, me0, dead, mt, me⟩, hms,
    p, hp, l, hl, G, hG, ⟨p0, p1⟩, hGp, b0, hGret, ce0, hGbody,
    ⟨be, nr⟩, hec, ot, hot, oe, hoe, u, he, hr⟩ := h
  cases hr; dsimp only at *
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne,
    List.all_eq_true] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hmd⟩, hpC⟩, hlC⟩, hlfb⟩, hlb⟩, hp0⟩, hp1⟩, hb0⟩, hndG⟩,
    hh⟩, ha0l⟩, ha1⟩, hr0⟩, hr1⟩, hrh⟩, ha0h⟩, ha1h⟩, hc⟩, hdead⟩, hbe⟩, hnr⟩, hfr⟩,
    hotf⟩, hoef⟩, hrv⟩ := he'
  cases md with
  | callee cr =>
    subst hpC; subst hlC; subst hbe; subst hnr
    rw [CV.iteNotCallStmts?_eq hss, CV.iteNotCallModel?_eq hms]
    refine stmtListOK_iteNotCallEq0 (List.mem_of_getElem? hp) (List.mem_of_getElem? hl) hlfb hlb
      (hX.lk hG) (CV.pair?_eq hGp) hp0 (CV.isFB32Ty_eq hp1) (CV.single?_eq hGret) (CV.isBoolTy_eq hb0) (CV.neZeroRetBody?_eq hGbody)
      hndG (not_mem_of_false hh) ha0l ha1 hr0 hr1 hrh ha0h ha1h (not_mem_of_false hc)
      (fun z hz => by subst hz; simp only [CV.deadOkB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hdead
                      exact ⟨not_mem_of_false hdead.1, hdead.2⟩)
      (hX.chkT hchk) (chkExpr_sound hX ec hec)
      (fun n hn => by rw [← asgL_eq]; exact not_mem_of_false (hfr n hn))
      (ht hot) (heB hoe) ⟨hotf, hoef⟩ hrv
  | _ => cases hmd

end

mutual

private theorem chkList_iteHoist_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {neg : Bool} {i : Nat} {body : StC} {rest : LC} {ms : List MStmt}
    {ss : List CStmt} {o : SOut}
    (ih_b : StmtSoundFor X st A body) (ih_r : ListSoundFor X st A rest)
    (h : chkList st A S md (.iteHoist neg i body rest) ms ss = some o) :
    StmtListOK X S o.S o.ft o.rv md ms ss := by
  simp only [chkList] at h
  split at h
  · rename_i m0 m1 post s0 s1 ss'
    simp only [obind_eq_some] at h
    obtain ⟨l, hl, ⟨r, e0⟩, hm0, ⟨ec, mt, me⟩, hm1, ⟨ty, h2, oe⟩, hs0, ce0, hoe,
      ⟨cc, ct, ce⟩, hs1, ob, hb, o', hr, u, he, hres⟩ := h
    cases hres; dsimp only at *
    have he' := ensure_eq he
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_iff] at he'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hcc⟩, hce⟩, hfb⟩, hbits⟩, hrf⟩, he0⟩, hec⟩, hce0⟩, hskip⟩, hft⟩, hrv⟩ := he'
    have hty' : ty = .bool := by cases ty <;> simp_all
    have hcc' : cc = hoistCond neg h2 := by
      cases neg <;> cases cc <;> simp_all [hoistCond]
      case true.unary uop x => cases uop <;> cases x <;> simp_all
    have hb' := ih_b hb
    rw [hft, hrv] at hb'
    rw [MSV.letVar?_eq hm0, MV.lvar?_eq he0, MSV.ite?_eq hm1, MV.lvar?_eq hec,
      CV.varDecl?_eq hs0, hty', hoe, CV.var?_eq hce0, CV.ifElse?_eq hs1, hcc', CV.isSkip_eq hce]
    exact stmtListOK_iteHoist (List.mem_of_getElem? hl) hfb hbits (not_mem_of_false hrf) hskip
      hb' (DScope.meet_le_left _ _) (DScope.meet_le_right _ _) (ih_r hr)
  · cases h

/-- **Soundness of the statement checker.** -/
theorem chkStmt_sound {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    ∀ (c : StC), StmtSoundFor X st A c
  | .skip => chkStmt_skip_sound
  | .block l => chkStmt_block_sound (chkList_sound hX l)
  | .selfCleanup _ => chkStmt_selfCleanup_sound
  | .selfCleanupEnv _ => chkStmt_selfCleanupEnv_sound
  | .require _ => chkStmt_require_sound hX
  | .ifElse _ t e => chkStmt_ifElse_sound hX (chkStmt_sound hX t) (chkStmt_sound hX e)
  | .ifElseNot _ t e => chkStmt_ifElseNot_sound hX (chkStmt_sound hX t) (chkStmt_sound hX e)
  | .ret1 _ => chkStmt_ret1_sound hX
  | .setStorage _ => chkStmt_setStorage_sound hX
  | .declNone => chkStmt_declNone_sound
  | .declBind _ => chkStmt_declBind_sound hX
  | .declBindFB32 _ => chkStmt_declBindFB32_sound hX
  | .declAlias _ _ => chkStmt_declAlias_sound hX
  | .declEnv _ _ => chkStmt_declEnv_sound hX
  | .assignBind _ => chkStmt_assignBind_sound hX
  | .assignAlias => chkStmt_assignAlias_sound
  | .callVoid _ body => chkStmt_callVoid_sound hX (chkStmt_sound hX.chk body)
  | .callOne _ _ _ body => chkStmt_callOne_sound hX (chkStmt_sound hX body)
  | .retCallee _ => chkStmt_retCallee_sound hX
  | .retVoid => chkStmt_retVoid_sound
  | .revertCustom => chkStmt_revertCustom_sound hX
  | .ret1Var _ => chkStmt_ret1Var_sound hX
  | .retCalleeVar _ => chkStmt_retCalleeVar_sound hX
  | .storePath _ _ _ => chkStmt_storePath_sound hX
  | .compoundAdd _ _ _ _ _ _ _ => chkStmt_compoundAdd_sound hX
  | .callPtr _ _ _ body => chkStmt_callPtr_sound hX (chkStmt_sound hX body)
  | .callEnv _ _ _ body => chkStmt_callEnv_sound hX (chkStmt_sound hX body)
  | .unchecked b => chkStmt_unchecked_sound (chkStmt_sound hX.unchk b)
  | .callNamed _ _ _ body => chkStmt_callNamed_sound hX (chkStmt_sound hX body)
  | .itePost _ _ _ t e => chkStmt_itePost_sound hX (chkStmt_sound hX t) (chkStmt_sound hX e)
  | .callTwo _ _ _ _ _ body => chkStmt_callTwo_sound hX (chkStmt_sound hX body)
  | .captureVoid body => chkStmt_captureVoid_sound (chkStmt_sound hX body)
  | .aliasDecl | .aliasFrom _ | .aliasAssignPath _ _ | .aliasFromPath _ _
  | .aliasMember _ | .retPtr _ | .aliasAssignSlot | .storePacked _ _ _
  | .emit _ | .revertEmpty | .revertString | .requireString _ | .assert _
  | .captureLit | .captureLitFB | .ret1FB _ | .retMany _
  | .revertCustomArgs _ | .requireCustomArgs _ _ _ | .retCalleeMany _
  | .aliasFromPathOff _ _ | .compoundWrap _ _ _ _ _ _ _ _
  | .assignAliasFB32 _ | .declAliasFB32 _ | .callKeccakEncode _ _ _ _
  | .ret1Enum _ _ _ _ _ _ _ | .storeBoolClean _ _ _ | .declIncDecSlot _
  | .deletePath _ | .arrayPushFB32 _ _ _ | .arrayPopFB32 _
  | .declArrayElemFB32 _ _ | .storeArrayElemFB32 _ _ _ =>
    chkStmt_leafTail_sound hX rfl

/-- **Soundness of the list checker.** -/
theorem chkList_sound {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    ∀ (c : LC), ListSoundFor X st A c
  | .nil => chkList_nil_sound
  | .cons _ hc t => chkList_cons_sound (chkStmt_sound hX hc) (chkList_sound hX t)
  | .exit hc => chkList_exit_sound (chkStmt_sound hX hc)
  | .getter _ rest => chkList_getter_sound hX (chkList_sound hX rest)
  | .mlet _ _ rest => chkList_mlet_sound hX (chkList_sound hX rest)
  | .dlet rest => chkList_dlet_sound (chkList_sound hX rest)
  | .iteMerge _ _ _ _ t rest => chkList_iteMerge_sound hX (chkStmt_sound hX t) (chkList_sound hX rest)
  | .iteHoist _ _ body rest =>
      chkList_iteHoist_sound (chkStmt_sound hX body) (chkList_sound hX rest)
  | .deadGuard _ rest => chkList_deadGuard_sound (chkList_sound hX rest)
  | .iteNotCallEq0 _ _ _ t e =>
      chkList_iteNotCallEq0_sound hX (chkStmt_sound hX t) (chkStmt_sound hX e)

end

end VeritySolidCore.Direct
