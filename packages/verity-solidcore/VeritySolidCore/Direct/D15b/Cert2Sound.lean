import VeritySolidCore.Direct.D15b.Cert2

/-!
# D15b: Soundness of `chkStmt2`, `chkList2`, and `chkTupleLC`

Proves:
- `chkStmt2_sound`: `chkStmt2 st A S md c ms cs = some o → StmtOK X S o.S o.ft o.rv md ms cs`
- `chkList2_sound`: `chkList2 st A S md c ms cs = some o → StmtListOK X S o.S o.ft o.rv md ms cs`
- `chkTupleLC_sound`: `chkTupleLC st A k S c ms cs = true → TupleStmtListOK X k S ms cs`

Every theorem and helper lemma is kept ≤ 45 lines.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

private theorem scopeLeB_sound {S1 S2 : DScope} (h : scopeLeB S1 S2 = true) : S1.Le S2 := by
  simp only [scopeLeB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, fun x hx => ?_, h3, h4, h5, h6, fun f hf => ?_, h8⟩
  · obtain ⟨y, hy, heq⟩ := h2 x hx; rw [ptrEq_sound heq]; exact hy
  · rcases h7 with hnone | heq
    · rw [hnone] at hf; cases hf
    · rw [← heq]; exact hf

private theorem isWordOrBoolTy_sound {ty : Ty} (h : isWordOrBoolTy ty = true) :
    ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool := by
  cases ty <;> simp [isWordOrBoolTy] at h ⊢

private theorem isUintOrAddrTy_sound {ty : Ty} (h : isUintOrAddrTy ty = true) :
    ty = Ty.uint256 ∨ ty = Ty.address := by
  cases ty <;> simp [isUintOrAddrTy] at h ⊢

private theorem isBoolTy_sound {ty : Ty} (h : isBoolTy ty = true) : ty = Ty.bool := by
  cases ty <;> simp [isBoolTy] at h ⊢

private theorem all_uint256_eq_replicate :
    ∀ {ts : List Ty}, ts.all (fun | .uint256 => true | _ => false) = true →
      ts = List.replicate ts.length Ty.uint256
  | [], _ => rfl
  | t :: ts, h => by
      cases t <;> simp only [List.all_cons, Bool.true_and, Bool.false_and, Bool.false_eq_true] at h
      exact congrArg (Ty.uint256 :: ·) (all_uint256_eq_replicate h)

theorem isUintTupleTyB_sound {k : Nat} {ty : Ty} (h : isUintTupleTyB k ty = true) :
    ty = uintTupleTy k := by
  cases ty with
  | tuple ts =>
    simp only [isUintTupleTyB, Bool.and_eq_true, beq_iff_eq] at h
    rw [uintTupleTy, ← h.1, ← all_uint256_eq_replicate h.2]
  | _ => simp [isUintTupleTyB] at h

private theorem tyCoercesBitsB_sound {ty : Ty} {bits : Nat} (h : tyCoercesBitsB ty bits = true) :
    ∀ w, w < 2 ^ bits → ty.coerceValue? (Value.word w) = some (Value.word w) := by
  intro w hw
  cases ty with
  | uint256 =>
    simp [Ty.coerceValue?]
  | address =>
    simp [Ty.coerceValue?]
  | bool =>
    simp only [tyCoercesBitsB, decide_eq_true_eq] at h
    have hpow : 2 ^ bits ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h
    have hlt : w < 2 := Nat.lt_of_lt_of_le hw hpow
    match w, hlt with
    | 0, _ => simp [Ty.coerceValue?, wordEq]
    | 1, _ => simp [Ty.coerceValue?, wordEq]
  | _ => simp [tyCoercesBitsB] at h

private theorem tyCoercesBitsB_ty {ty : Ty} {bits : Nat} (h : tyCoercesBitsB ty bits = true) :
    ty = Ty.uint256 ∨ ty = Ty.address ∨ ty = Ty.bool := by
  cases ty <;> simp [tyCoercesBitsB] at h ⊢

private theorem exprVarNames_sound {args : List CExpr} {as : List String}
    (h : exprVarNames? args = some as) : args = as.map Expr.var := by
  induction args generalizing as with
  | nil => simp [exprVarNames?] at h; subst h; rfl
  | cons e rest ih =>
    cases e with
    | var x =>
      simp only [exprVarNames?, Option.map_eq_some_iff] at h
      obtain ⟨tl, htl, rfl⟩ := h; rw [ih htl]; rfl
    | _ => simp [exprVarNames?] at h

private theorem isLocalVarList_sound {mes : List MExpr} {vs : List String}
    (h : isLocalVarList mes vs = true) : mes = vs.map .localVar := by
  induction mes generalizing vs with
  | nil => cases vs <;> simp [isLocalVarList] at h ⊢
  | cons e mes ih =>
    cases e with
    | localVar x =>
      cases vs with | nil => simp [isLocalVarList] at h | cons v vs =>
      simp only [isLocalVarList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]; rfl
    | _ => simp [isLocalVarList] at h

private theorem isCVarList_sound {ces : List CExpr} {cs : List String}
    (h : isCVarList ces cs = true) : ces = cs.map .var := by
  induction ces generalizing cs with
  | nil => cases cs <;> simp [isCVarList] at h ⊢
  | cons e ces ih =>
    cases e with
    | var x =>
      cases cs with | nil => simp [isCVarList] at h | cons c cs =>
      simp only [isCVarList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]; rfl
    | _ => simp [isCVarList] at h

private theorem notCalleePtr_sound {md : Mode} (h : notCalleePtr md = true) :
    ∀ a b c, md ≠ .calleePtr a b c := by
  intro a b c heq; subst heq; simp [notCalleePtr] at h

private theorem chkCallHead_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {g : String} {as : List String} {srcs : List ArgSrc} {msG : List MStmt} {G : InternalFunction}
    (hX : Conforms X st A) (h : chkCallHead st S g as srcs msG = some G) :
    CallOK X S g as G srcs msG := by
  unfold chkCallHead at h
  cases hlu : st.table.lookup? g with
  | none => simp [hlu] at h
  | some G' =>
    simp only [hlu] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨⟨hchk, hps⟩, hnd⟩, hlen⟩, hlnk⟩, hfr⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hX.table ▸ hlu, paramSrcsB_sound hps, hnd, hlen, argsLinkedB_sound hlnk,
        hX.checked ▸ hchk, fun n hn hmem => by have := hfr n hn; simp [hmem] at this⟩
    · cases h

private theorem callManyRetsOKB_sound {bs : List BindingDecl} {ts : List String}
    {rets : List (String × String × Nat)} (h : callManyRetsOKB bs ts rets = true) :
    ts = rets.map Prod.fst ∧
    (∀ b ∈ bs, b.isStorageRef = false) ∧
    (∀ b ∈ bs, b.ty = Ty.uint256 ∨ b.ty = Ty.address ∨ b.ty = Ty.bool) ∧
    List.Forall₂ (fun b r => ∀ w, w < 2 ^ r.2.2 →
      b.ty.coerceValue? (Value.word w) = some (Value.word w)) bs rets := by
  induction bs generalizing ts rets with
  | nil => cases ts <;> cases rets <;> simp [callManyRetsOKB] at h ⊢
  | cons b bs ih =>
    cases ts with | nil => cases h | cons t ts =>
    cases rets with | nil => cases h | cons r rs =>
    obtain ⟨t', m, k⟩ := r
    simp only [callManyRetsOKB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, hsr⟩, hcoe⟩, hrest⟩ := h
    obtain ⟨hts, hsr', hty', hfa⟩ := ih hrest
    refine ⟨by simp [hts],
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [hsr, hsr' x hx],
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [tyCoercesBitsB_ty hcoe, hty' x hx],
      .cons (tyCoercesBitsB_sound hcoe) hfa⟩

private theorem chkRetCalleeMany_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    (hX : Conforms X st A) {ecs : List ECert} {cr : List (MExpr × Nat)} {ces : List CExpr}
    (h : chkRetCalleeMany st A S ecs cr ces = true) :
    List.Forall₂ (fun p ce =>
      ∃ b, b ≤ p.2 ∧ ExprOK X S [] p.1 ce b true ∧
        (∀ x, ce = .var x → S.holdsWord x = true)) cr ces := by
  induction ecs generalizing cr ces with
  | nil => cases cr <;> cases ces <;> simp [chkRetCalleeMany] at h ⊢
  | cons c ecs ih =>
    cases cr with | nil => cases h | cons p cr =>
    cases ces with | nil => cases h | cons ce ces =>
    obtain ⟨me, k⟩ := p
    simp only [chkRetCalleeMany] at h
    cases hE : chkExpr st A S c [] me ce with
    | none => simp [hE] at h
    | some pe =>
      obtain ⟨b, nr⟩ := pe
      cases nr with
      | false => simp [hE] at h
      | true =>
        simp only [hE, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hbk, hvar⟩, hrest⟩ := h
        refine .cons ⟨b, hbk, chkExpr_sound hX c hE, fun x hx => ?_⟩ (ih hrest)
        subst hx; exact hvar

private theorem declsOfList_append (cs1 cs2 : List CStmt) :
    declsOfList (cs1 ++ cs2) = declsOfList cs1 ++ declsOfList cs2 := by
  induction cs1 with
  | nil => rfl
  | cons c cs _ => simp [declsOfList, List.append_assoc]

private theorem stmtListOK_append {X : DCtx} {S S1 S2 : DScope} {ft2 rv2 : Bool} {md : Mode}
    {ms1 ms2 : List MStmt} {cs1 cs2 : List CStmt}
    (h1 : StmtListOK X S S1 true false md ms1 cs1)
    (h2 : StmtListOK X S1 S2 ft2 rv2 md ms2 cs2) :
    StmtListOK X S S2 ft2 rv2 md (ms1 ++ ms2) (cs1 ++ cs2) := by
  intro d0 d rt hR
  obtain ⟨r1, he1, ho1⟩ := h1 d0 d rt hR
  rw [declsOfList_append]
  by_cases hc : ∃ d1 rt1, execStmtList X.oracle X.fields d ms1 = .continue d1 ∧ r1 = .normal rt1
  · obtain ⟨d1, rt1, hx, rfl⟩ := hc
    rw [hx] at ho1; obtain ⟨-, hR1, hs1⟩ := ho1
    obtain ⟨r2, he2, ho2⟩ := h2 d0 d1 rt1 hR1
    exact ⟨r2, sle_append_normal he1 he2, by
      rw [execStmtList_append_continue _ hx]; exact OutRel.seq (d1 := d1) hs1 ho2⟩
  · have hnn : ∀ rt1, r1 ≠ .normal rt1 := fun rt1 hr => by
      subst hr; revert ho1 hc; cases execStmtList X.oracle X.fields d ms1 <;> simp [OutRel]
    have hnc : ∀ d1, execStmtList X.oracle X.fields d ms1 ≠ .continue d1 := fun d1 hx => by
      rw [hx] at ho1
      cases r1 with
      | normal rt1 => exact hnn rt1 rfl
      | returned _ _ => exact OutRel.no_return ho1
      | _ => simp [OutRel] at ho1
    refine ⟨r1, sle_append_abrupt hnn he1, ?_⟩
    rw [execStmtList_append_abrupt hnc]
    exact (ho1.transfer (fun _ _ _ hr => hnn _ hr) (fun _ hc => List.mem_append_left _ hc)
      (fun h => absurd h Bool.false_ne_true)).mono_rv (rv' := rv2)
      fun h => absurd h Bool.false_ne_true

private theorem stmtListOK_append_exit {X : DCtx} {S S1 : DScope} {rv1 : Bool} {md : Mode}
    {ms1 : List MStmt} {cs1 cs2 : List CStmt}
    (h1 : StmtListOK X S S1 false rv1 md ms1 cs1) :
    StmtListOK X S S1 false rv1 md ms1 (cs1 ++ cs2) := by
  intro d0 d rt hR
  obtain ⟨r1, he1, ho1⟩ := h1 d0 d rt hR
  refine ⟨r1, sle_append_abrupt ho1.not_normal he1, ?_⟩
  exact ho1.transfer (fun _ _ _ hr => ho1.not_normal _ hr)
    (fun _ hc => by rw [declsOfList_append]; exact List.mem_append_left _ hc) (fun _ _ h => h)

private theorem stmtListOK_cons_exit {X : DCtx} {S S1 : DScope} {rv1 : Bool} {md : Mode}
    {ms : List MStmt} {c : CStmt} {cs : List CStmt}
    (h1 : StmtOK X S S1 false rv1 md ms c) :
    StmtListOK X S S1 false rv1 md ms (c :: cs) := by
  simpa using stmtListOK_exit h1 (ms' := []) (fun _ => rfl)

private theorem stmtListOK_skip_cons {X : DCtx} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' ft rv md ms cs) :
    StmtListOK X S S' ft rv md ms (.skip :: cs) := by
  simpa using stmtListOK_cons (stmtOK_skip (X := X) (S := S) (md := md)) h

private theorem stmtOK_ifElse_join {X : DCtx} {S : DScope} {md : Mode} {o1 o2 : SOut}
    {pc mt mf : List MStmt} {ec : MExpr} {cc : CExpr} {t f : CStmt} {bc : Nat} {nc : Bool}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (ht : StmtOK X S o1.S o1.ft o1.rv md mt t) (hf : StmtOK X S o2.S o2.ft o2.rv md mf f) :
    StmtOK X S (joinOut o1 o2).S (joinOut o1 o2).ft (joinOut o1 o2).rv md
      (pc ++ [.ite ec mt mf]) (.ifElse cc t f) :=
  stmtOK_ifElse hc hbc (branch1 ht) (branch2 hf)

private theorem stmtOK_ifElseNot_join {X : DCtx} {S : DScope} {md : Mode} {o1 o2 : SOut}
    {pc mt mf : List MStmt} {ec : MExpr} {cc : CExpr} {t f : CStmt} {bc : Nat} {nc : Bool}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256)
    (ht : StmtOK X S o1.S o1.ft o1.rv md mf t) (hf : StmtOK X S o2.S o2.ft o2.rv md mt f) :
    StmtOK X S (joinOut o1 o2).S (joinOut o1 o2).ft (joinOut o1 o2).rv md
      (pc ++ [.ite ec mt mf]) (.ifElse (.unary .logicalNot cc) t f) :=
  stmtOK_ifElseNot hc hbc (branch1 ht) (branch2 hf)

private theorem split_last_ite {ms : List MStmt} {last : MStmt} {ec : MExpr} {mt mf : List MStmt}
    (hlast : ms.getLast? = some last) (hite : MSV.ite? last = some (ec, mt, mf)) :
    ms = ms.dropLast ++ [.ite ec mt mf] := by
  have h1 : last = .ite ec mt mf := by cases last <;> simp [MSV.ite?] at hite; obtain ⟨rfl, rfl, rfl⟩ := hite; rfl
  subst h1; exact split_last hlast

private theorem nodup_append_parts {α : Type} {xs ys : List α} (h : (xs ++ ys).Nodup) :
    ys.Nodup ∧ ∀ y ∈ ys, y ∉ xs := by
  rw [List.nodup_append] at h
  exact ⟨h.2.1, fun y hy hx => h.2.2 _ hx _ hy rfl⟩

private theorem list_reverse_cons2 {α : Type} {xs rev : List α} {a b : α}
    (h : xs.reverse = a :: b :: rev) : xs = rev.reverse ++ [b, a] := by
  have := congrArg List.reverse h
  simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
  exact this

private theorem conforms_unchecked {X : DCtx} {st : DStatic} {A : DAssume}
    (hX : Conforms X st A) : Conforms { X with ctx := { X.ctx with checked := false } } { st with checked := false } A :=
  { hX with checked := rfl }

private theorem stmtOK_block_filter {X : DCtx} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' ft rv md ms cs) (hrf : md.retFree (declsOfList cs)) :
    StmtOK X S (S'.filterC (declsOfList cs)) ft rv md ms (.block cs) :=
  stmtOK_block h (DScope.filterC_le _ _) (DScope.filterC_fresh _ _) hrf

private theorem stmtOK_unchecked_ctx {X : DCtx} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK { X with ctx := { X.ctx with checked := false } } S S' ft rv md ms cs)
    (hrf : md.retFree (declsOfList cs)) :
    StmtOK X S (S'.filterC (declsOfList cs)) ft rv md ms (.unchecked (.block cs)) :=
  stmtOK_unchecked (stmtOK_block_filter h hrf) rfl


/-! ### Per-constructor soundness helpers for `chkStmt2` -/

private theorem chkStmt2_block_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {c : LC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (ih : ∀ {ss o1}, chkList2 st A S md c ms ss = some o1 → StmtListOK X S o1.S o1.ft o1.rv md ms ss)
    (h : chkStmt2 st A S md (.block c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨o1, h1, _, he, rfl⟩ := h
  exact stmtOK_block_filter (ih h1) (Mode.retFree_of (ensure_eq he))

private theorem chkStmt2_captureRet_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {c : LC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (ih : ∀ {ss o1}, chkList2 st A S (.callee []) c ms ss = some o1 →
      StmtListOK X S o1.S o1.ft o1.rv (.callee []) ms ss)
    (h : chkStmt2 st A S md (.captureRet c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨o1, h1, _, he, rfl⟩ := h
  have hrv : o1.rv = false := by simpa using ensure_eq he
  have hblk := stmtOK_block_filter (ih h1) (Mode.retFree_of (by simp [Mode.retFreeB]))
  rw [hrv] at hblk; exact stmtOK_captureVoid hblk rfl

private theorem chkStmt2_captureRetPass_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {c : LC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (ih : ∀ {ss o1}, chkList2 st A S (.callee []) c ms ss = some o1 →
      StmtListOK X S o1.S o1.ft o1.rv (.callee []) ms ss)
    (h : chkStmt2 st A S md (.captureRetPass c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨o1, h1, _, he, rfl⟩ := h
  have he' := ensure_eq he; simp only [Bool.and_eq_true, Bool.not_eq_true'] at he'
  have h1' := ih h1; rw [he'.1, he'.2] at h1'
  exact stmtOK_captureRetPass (md := md) h1'

private theorem chkStmt2_captureRet1_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {n1 : Nat} {mret : String} {pref : LC2} {ce : ECert} {ms : List MStmt}
    {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (ih : ∀ {ss o1}, chkList2 st A S (.callee []) pref (ms.take n1) ss = some o1 →
      StmtListOK X S o1.S o1.ft o1.rv (.callee []) (ms.take n1) ss)
    (h : chkStmt2 st A S md (.captureRet1 n1 mret pref ce) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some] at h
  obtain ⟨last, hlast, ces, hrv, hmatch⟩ := h
  split at hmatch <;> try cases hmatch
  rename_i cexpr
  simp only [obind_eq_some, Option.some.injEq] at hmatch
  obtain ⟨o1, h1, _, hok1, ⟨b, nr⟩, hce, _, hok2, rfl⟩ := hmatch
  have h1' := ensure_eq hok1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1'
  have h2' := ensure_eq hok2; simp only [Bool.and_eq_true] at h2'
  have hl := ih h1; rw [h1'.1, h1'.2] at hl
  have hvar : ∀ x, cexpr = .var x → o1.S.holdsWord x = true := by
    intro x hx; have := h2'.2; rw [hx, CV.var?] at this; exact this
  have hcs : _ := split_last hlast; rw [CV.returnValues?_eq hrv] at hcs
  have h1s := stmtOK_captureRet1 (md := md) hl (chkExpr_sound hX ce hce) h2'.1 hvar
  simpa only [List.take_append_drop, ← hcs] using h1s

private theorem chkStmt2_unchecked_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {c : LC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (ih : ∀ {ss o1}, chkList2 { st with checked := false } A S md c ms ss = some o1 →
      StmtListOK { X with ctx := { X.ctx with checked := false } } S o1.S o1.ft o1.rv md ms ss)
    (h : chkStmt2 st A S md (.unchecked c) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨o1, h1, _, he, rfl⟩ := h
  exact stmtOK_unchecked_ctx (ih h1) (Mode.retFree_of (ensure_eq he))

private theorem chkStmt2_retCalleeMany_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {ecs : List ECert} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A) (h : chkStmt2 st A S md (.retCalleeMany ecs) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq
  split at h
  · split at h
    · rename_i hck; simp only [Option.some.injEq] at h; subst h
      exact stmtOK_retCalleeMany (chkRetCalleeMany_sound hX hck)
    · cases h
  · cases h

private theorem chkStmt2_ifElse_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {ce : ECert} {ct cf : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {mt t o1}, chkStmt2 st A S md ct mt t = some o1 → StmtOK X S o1.S o1.ft o1.rv md mt t)
    (ihf : ∀ {mf f o2}, chkStmt2 st A S md cf mf f = some o2 → StmtOK X S o2.S o2.ft o2.rv md mf f)
    (h : chkStmt2 st A S md (.ifElse ce ct cf) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihf; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihf
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨last, hl, ⟨ec, mt, mf⟩, hi, ⟨bc, nc⟩, he, _, hbc, o1, ht, o2, hf, rfl⟩ := h
  rw [split_last_ite hl hi]
  exact stmtOK_ifElse_join (chkExpr_sound hX ce he) (by simpa using ensure_eq hbc) (iht ht) (ihf hf)

private theorem chkStmt2_ifElseNot_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {ce : ECert} {ct cf : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {mf t o1}, chkStmt2 st A S md ct mf t = some o1 → StmtOK X S o1.S o1.ft o1.rv md mf t)
    (ihf : ∀ {mt f o2}, chkStmt2 st A S md cf mt f = some o2 → StmtOK X S o2.S o2.ft o2.rv md mt f)
    (h : chkStmt2 st A S md (.ifElseNot ce ct cf) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihf; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihf
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨last, hl, ⟨ec, mt, mf⟩, hi, ⟨bc, nc⟩, he, _, hbc, o1, ht, o2, hf, rfl⟩ := h
  rw [split_last_ite hl hi]
  exact stmtOK_ifElseNot_join (chkExpr_sound hX ce he) (by simpa using ensure_eq hbc) (iht ht) (ihf hf)

private theorem chkStmt2_itePost_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {ce : ECert} {ct cf : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {mt t o1}, chkStmt2 st A S md ct mt t = some o1 → StmtOK X S o1.S o1.ft o1.rv md mt t)
    (ihf : ∀ {mf f o2}, chkStmt2 st A S md cf mf f = some o2 → StmtOK X S o2.S o2.ft o2.rv md mf f)
    (h : chkStmt2 st A S md (.itePost ce ct cf) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihf; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihf
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨⟨bc, nc⟩, he, _, hbc, o1, ht, o2, hf, _, hfl, rfl⟩ := h
  have hbc' := ensure_eq hbc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc'
  have hfl' := ensure_eq hfl; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfl'
  obtain ⟨⟨hf1, hf2⟩, hrvEq⟩ := hfl'
  have h1 := iht ht; rw [hf1] at h1
  have h2 := ihf hf; rw [hf2, ← hrvEq] at h2
  simpa using stmtOK_itePost (ds := []) (chkExpr_sound hX ce he) hbc'.1 rfl
    (by simp) (by simpa [stmtListAssignedVars] using hbc'.2) h1 h2

private theorem conforms_checked {X : DCtx} {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    Conforms { X with ctx := { X.ctx with checked := true } } { st with checked := true } A :=
  { hX with checked := rfl }

private theorem chkStmt2_callVoid_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {g : String} {srcs : List ArgSrc} {body : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ih : ∀ {SG gBody o1}, chkStmt2 { st with checked := true } A SG (.callee []) body ms gBody = some o1 →
      StmtOK { X with ctx := { X.ctx with checked := true } } SG o1.S o1.ft o1.rv (.callee []) ms gBody)
    (h : chkStmt2 st A S md (.callVoid g srcs body) ms cs = some o) : StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨_, hg, as, ha, G, hG, _, hret, o1, hb, _, hor, rfl⟩ := h
  have hgg := ensure_eq hg; simp only [beq_iff_eq] at hgg; subst hgg
  have hret' : G.returns = [] := by simpa using ensure_eq hret
  rw [exprVarNames_sound ha]
  exact stmtOK_call_anyChecked (stmtOK_callVoid (chkCallHead_sound (conforms_checked hX) hG) hret' (ih hb))

private theorem chkStmt2_callOne_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {g : String} {srcs : List ArgSrc} {r : String} {rk : Nat} {body : StC2}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (ih : ∀ {SG gBody o1}, chkStmt2 { st with checked := true } A SG (.callee [(.localVar r, rk)]) body ms gBody = some o1 →
      StmtOK { X with ctx := { X.ctx with checked := true } } SG o1.S o1.ft o1.rv (.callee [(.localVar r, rk)]) ms gBody)
    (h : chkStmt2 st A S md (.callOne g srcs r rk body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, as, ha, G, hG, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1'
  obtain ⟨⟨rfl, rfl⟩, _⟩ := h1'
  split at hrest
  · rename_i b hR
    simp only [obind_eq_some, Option.some.injEq] at hrest
    obtain ⟨_, h2, o1, hb, _, hft, rfl⟩ := hrest
    have h2' := ensure_eq h2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
    obtain ⟨⟨_, hcoe⟩, hhold⟩ := h2'
    have hb' := ih hb; rw [show o1.ft = false by simpa using ensure_eq hft] at hb'
    rw [exprVarNames_sound ha]
    exact stmtOK_call_anyChecked (stmtOK_callOneC (chkCallHead_sound (conforms_checked hX) hG) hR (tyCoercesBitsB_sound hcoe) hhold hb')
  · cases hrest

private theorem chkStmt2_callNamed_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {g : String} {srcs : List ArgSrc} {r : String} {rk : Nat} {body : StC2}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (ih : ∀ {SG gBody o1}, chkStmt2 { st with checked := true } A SG (.callee [(.localVar r, rk)]) body ms gBody = some o1 →
      StmtOK { X with ctx := { X.ctx with checked := true } } SG o1.S o1.ft o1.rv (.callee [(.localVar r, rk)]) ms gBody)
    (h : chkStmt2 st A S md (.callNamed g srcs r rk body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, as, ha, G, hG, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1'
  obtain ⟨⟨rfl, rfl⟩, _⟩ := h1'
  split at hrest
  · rename_i b hR
    simp only [obind_eq_some, Option.some.injEq] at hrest
    obtain ⟨_, h2, o1, hb, _, hlk, rfl⟩ := hrest
    have h2' := ensure_eq h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
    obtain ⟨⟨⟨hsr, hty⟩, hhold⟩, hbn⟩ := h2'
    have hlk' := ensure_eq hlk
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hlk'
    obtain ⟨l, hlmem, ⟨⟨⟨hm, hc⟩, hbits⟩, hfb⟩⟩ := hlk'
    rw [exprVarNames_sound ha]
    exact stmtOK_call_anyChecked (stmtOK_callNamed (chkCallHead_sound (conforms_checked hX) hG) hR
      (isUintOrAddrTy_sound hty) hsr (not_mem_of_false hbn) hhold (ih hb) ⟨l, hlmem, hc, hm, hfb, hbits⟩)
  · cases hrest

private theorem chkStmt2_callMany_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {g : String} {srcs : List ArgSrc} {rets : List (String × String × Nat)} {body : StC2}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (ih : ∀ {SG gBody o1},
      chkStmt2 { st with checked := true } A SG (.callee (rets.map fun p => (Compiler.CompilationModel.Expr.localVar p.2.1, p.2.2)))
        body ms gBody = some o1 →
      StmtOK { X with ctx := { X.ctx with checked := true } } SG o1.S o1.ft o1.rv
        (.callee (rets.map fun p => (Compiler.CompilationModel.Expr.localVar p.2.1, p.2.2))) ms gBody)
    (h : chkStmt2 st A S md (.callMany g srcs rets body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨_, h1, as, ha, G, hG, _, h2, o1, hb, _, hft, rfl⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at h1'
  obtain ⟨⟨⟨rfl, rfl⟩, hne⟩, hndT⟩ := h1'
  have h2' := ensure_eq h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2'
  obtain ⟨⟨hrets, hndAll⟩, hholds⟩ := h2'
  obtain ⟨htsEq, hsr, hty, hcoe⟩ := callManyRetsOKB_sound hrets
  obtain ⟨hndR, hdisj⟩ := nodup_append_parts hndAll
  have hb' := ih hb; rw [show o1.ft = false by simpa using ensure_eq hft] at hb'
  rw [exprVarNames_sound ha, htsEq]
  exact stmtOK_call_anyChecked (stmtOK_callMany hne (chkCallHead_sound (conforms_checked hX) hG) hndR
    (fun b hb => hdisj b.name (List.mem_map_of_mem hb)) hsr hty hcoe
    (htsEq ▸ hndT) (fun r hr => hholds r.1 (htsEq ▸ List.mem_map_of_mem hr)) hb')

/-! ### Per-constructor soundness helpers for `chkList2` -/

private theorem chkList2_prefixBase_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {nM nC : Nat} {c : LC} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ih : ∀ {S1 o2}, chkList2 st A S1 md rest (ms.drop nM) (cs.drop nC) = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md (ms.drop nM) (cs.drop nC))
    (h : chkList2 st A S md (.prefixBase nM nC c rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  unfold chkList2 at h; simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨o1, h1, _, hf, o2, h2, rfl⟩ := h
  have hf' := ensure_eq hf; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf'
  have h1' := chkList_sound hX c h1; rw [hf'.1, hf'.2] at h1'
  rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
  exact stmtListOK_append h1' (ih h2)

private theorem chkList2_cons_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {n : Nat} {s : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (ihs : ∀ {c0 o1}, chkStmt2 st A S md s (ms.take n) c0 = some o1 →
      StmtOK X S o1.S o1.ft o1.rv md (ms.take n) c0)
    (ihr : ∀ {S1 cs' o2}, chkList2 st A S1 md rest (ms.drop n) cs' = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md (ms.drop n) cs')
    (h : chkList2 st A S md (.cons n s rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihs ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihs ihr
  simp only [obind_eq_some] at h
  obtain ⟨o1, h1, hrest⟩ := h
  cases hft : o1.ft with
  | false =>
    simp only [hft, Bool.not_false, ↓reduceIte, obind_eq_some, Option.some.injEq] at hrest
    obtain ⟨_, hdrop, rfl⟩ := hrest
    have hdrop' := ensure_eq hdrop; simp only [List.isEmpty_iff] at hdrop'
    have h1' := ihs h1; rw [hft] at h1'
    rw [← List.append_nil (List.take n _), ← hdrop', List.take_append_drop] at h1'
    exact stmtListOK_cons_exit h1'
  | true =>
    simp only [hft, Bool.not_true, Bool.false_eq_true, ↓reduceIte, obind_eq_some, Option.some.injEq] at hrest
    obtain ⟨_, hrv, o2, h2, rfl⟩ := hrest
    have h1' := ihs h1; rw [hft, show o1.rv = false by simpa using ensure_eq hrv] at h1'
    simpa only [List.take_append_drop] using stmtListOK_cons h1' (ihr h2)

private theorem chkList2_shortAnd_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {nPre : Nat} {ce1 : ECert} {ct : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {S1 mt cthen ot}, chkStmt2 st A S1 md ct mt cthen = some ot →
      StmtOK X S1 ot.S ot.ft ot.rv md mt cthen)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.shortAnd nPre ce1 ct rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihr
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1'
  obtain ⟨rfl, hnp⟩ := h1'
  split at hrest
  · rename_i m1 e1 m2 m1' m1'' mt mrest hdrop
    simp only [obind_eq_some] at hrest
    obtain ⟨_, h2, ⟨b1, nr1⟩, he, _, hb1, ot, ht, _, hot, htail⟩ := hrest
    have h2' := ensure_eq h2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h2'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hm1⟩, hm2⟩ := h2'
    have hot' := ensure_eq hot
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hot'
    obtain ⟨⟨⟨⟨hft, hrv⟩, hle⟩, ⟨l, hl, ⟨⟨⟨hlm, hlc⟩, hlfb⟩, hlb⟩⟩⟩, hsa⟩ := hot'
    have ht' := iht ht; rw [hft, hrv] at ht'
    have hsa1 := stmtListOK_shortAnd (chkExpr_sound hX ce1 he) (by simpa using ensure_eq hb1)
      (not_mem_of_false hm1) (not_mem_of_false hm2) hne ht' (scopeLeB_sound hle)
      ⟨l, hl, hlm, hlc, hlfb, hlb⟩ hsa (notCalleePtr_sound hnp)
    simpa only [List.append_assoc, ← hdrop, List.take_append_drop, List.cons_append, List.nil_append] using
      stmtListOK_append hsa1 (ihr htail)
  · cases hrest

private theorem chkList2_shortOr_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {nPre : Nat} {ce1 : ECert} {ct : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {S1 mt cthen ot}, chkStmt2 st A S1 md ct mt cthen = some ot →
      StmtOK X S1 ot.S ot.ft ot.rv md mt cthen)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.shortOr nPre ce1 ct rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihr
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1'
  obtain ⟨rfl, hnp⟩ := h1'
  split at hrest
  · rename_i m2 e1 e1' mt mrest hdrop
    simp only [obind_eq_some] at hrest
    obtain ⟨_, h2, ⟨b1, nr1⟩, he, _, hb1, ot, ht, _, hot, htail⟩ := hrest
    have h2' := ensure_eq h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
    obtain ⟨⟨heq1, hm2⟩, he1m2⟩ := h2'
    have he1' : e1' = e1 := MV.mexprEq_sound heq1; subst he1'
    have hot' := ensure_eq hot
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hot'
    obtain ⟨⟨⟨⟨hft, hrv⟩, hle⟩, ⟨l, hl, ⟨⟨⟨hlm, hlc⟩, hlfb⟩, hlb⟩⟩⟩, hsa⟩ := hot'
    have ht' := iht ht; rw [hft, hrv] at ht'
    have hso1 := stmtListOK_shortOr (chkExpr_sound hX ce1 he) (by simpa using ensure_eq hb1)
      (not_mem_of_false hm2) he1m2 ht' (scopeLeB_sound hle)
      ⟨l, hl, hlm, hlc, hlfb, hlb⟩ hsa (notCalleePtr_sound hnp)
    simpa only [List.append_assoc, ← hdrop, List.take_append_drop, List.cons_append, List.nil_append] using
      stmtListOK_append hso1 (ihr htail)
  · cases hrest

private theorem chkList2_iteAssign_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {nPre bits : Nat} {ce : ECert} {ct cf : StC2} {rest : LC2}
    {ms : List MStmt} {cs : List CStmt} {o : SOut} (hX : Conforms X st A)
    (iht : ∀ {S1 mt cthen ot}, chkStmt2 st A S1 md ct mt cthen = some ot →
      StmtOK X S1 ot.S ot.ft ot.rv md mt cthen)
    (ihf : ∀ {S1 mf celse of_}, chkStmt2 st A S1 md cf mf celse = some of_ →
      StmtOK X S1 of_.S of_.ft of_.rv md mf celse)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.iteAssign nPre bits ce ct cf rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihf ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihf ihr
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true] at h1'; obtain ⟨hty, hnp⟩ := h1'
  split at hrest
  · rename_i m cond mt mf mrest hdrop
    simp only [obind_eq_some] at hrest
    obtain ⟨_, h2, ⟨bc, nrc⟩, he, _, hbc, ot, ht, of_, hf, _, hok, htail⟩ := hrest
    have h2' := ensure_eq h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
    have hok' := ensure_eq hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hft1, hft2⟩, hrv1⟩, hrv2⟩, hle1⟩, hle2⟩, ⟨l1, hl1, ⟨⟨⟨h1m, h1c⟩, h1f⟩, h1b⟩⟩⟩,
      ⟨l2, hl2, ⟨⟨⟨h2m, h2c⟩, h2f⟩, h2b⟩⟩⟩, hsa1⟩, hsa2⟩ := hok'
    have ht' := iht ht; rw [hft1, hrv1] at ht'
    have hf' := ihf hf; rw [hft2, hrv2] at hf'
    have hia := stmtListOK_iteAssign (isWordOrBoolTy_sound hty) (chkExpr_sound hX ce he)
      (by simpa using ensure_eq hbc) (not_mem_of_false h2'.1) h2'.2 ht' hf'
      (scopeLeB_sound hle1) (scopeLeB_sound hle2) ⟨l1, hl1, h1m, h1c, h1f, h1b⟩
      ⟨l2, hl2, h2m, h2c, h2f, h2b⟩ hsa1 hsa2 (notCalleePtr_sound hnp)
    simpa only [List.append_assoc, ← hdrop, List.take_append_drop, List.cons_append, List.nil_append] using
      stmtListOK_append hia (ihr htail)
  · cases hrest

private theorem unRetVarOrClean256_sound {e : CExpr} {h : String} {c256 : Bool}
    (he : unRetVarOrClean256? e = some (h, c256)) :
    e = if c256 then .castOp .uintCleanup 256 (.var h) else .var h := by
  unfold unRetVarOrClean256? at he; split at he <;> cases he <;> rfl

private theorem chkList2_tailCallForward_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {g : String} {srcs : List ArgSrc} {nSetup : Nat} {setup : LC2} {body : StC2}
    {ms : List MStmt} {cs : List CStmt} {o : SOut} (hX : Conforms X st A)
    (ihS : ∀ {S0 md' setupCs oS}, chkList2 st A S0 md' setup (ms.take nSetup) setupCs = some oS →
      StmtListOK X S0 oS.S oS.ft oS.rv md' (ms.take nSetup) setupCs)
    (ihB : ∀ {SG md' gBody oG}, chkStmt2 st A SG md' body (ms.drop nSetup) gBody = some oG →
      StmtOK X SG oG.S oG.ft oG.rv md' (ms.drop nSetup) gBody)
    (h : chkList2 st A S md (.tailCallForward g srcs nSetup setup body) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihS ihB; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihS ihB
  simp only [obind_eq_some] at h
  obtain ⟨⟨h', clean256⟩, hretE, _, h1, hrest⟩ := h
  have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1'; obtain ⟨rfl, hty⟩ := h1'
  split at hrest
  · rename_i hVar'' rVar r1 r2 g' args revSetup hrev
    simp only [obind_eq_some] at hrest
    obtain ⟨_, h2, as, ha, hmd⟩ := hrest
    have h2' := ensure_eq h2; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrh⟩ := h2'
    split at hmd
    · rename_i me bits
      simp only [obind_eq_some] at hmd
      obtain ⟨_, hb256, oS, hS, _, h3, G, hG, hret⟩ := hmd
      have hb256' : clean256 = true → bits ≤ 256 := by
        intro hc; have := ensure_eq hb256; simp [hc] at this; exact this
      have h3' := ensure_eq h3
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h3'
      obtain ⟨⟨⟨⟨⟨⟨⟨hftS, hrvS⟩, hleS⟩, hfrS⟩, hrS⟩, hhs⟩, hrhold⟩, hhhold⟩ := h3'
      split at hret
      · rename_i b0 hR
        simp only [obind_eq_some, Option.some.injEq] at hret
        obtain ⟨_, hcoe, oG, hB, _, h4, rfl⟩ := hret
        have h4' := ensure_eq h4; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4'
        have hS' := ihS hS; rw [hftS, hrvS] at hS'
        have hB' := ihB hB; rw [h4'.1] at hB'
        rw [list_reverse_cons2 hrev, exprVarNames_sound ha, unRetVarOrClean256_sound hretE]
        simpa only [List.take_append_drop, callStmt] using stmtListOK_tailCallForward (isWordOrBoolTy_sound hty) hS'
          (scopeLeB_sound hleS) (fun c hc => not_mem_of_false (hfrS c hc)) (not_mem_of_false hrS)
          (not_mem_of_false hhs) hrh (chkCallHead_sound hX hG) hR (tyCoercesBitsB_sound (ensure_eq hcoe))
          hrhold hhhold hB' hb256'
      · cases hret
    · cases hmd
  · cases hrest

private theorem chkList2_iteNotCall_tail {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {ot oe : SOut} {rest : LC2} {msPre mrest : List MStmt} {csPre crest : List CStmt}
    {o : SOut}
    (hInc : StmtListOK X S (joinOut ot oe).S (joinOut ot oe).ft (joinOut ot oe).rv md msPre csPre)
    (ihr : ∀ {o2}, chkList2 st A (joinOut ot oe).S md rest mrest crest = some o2 →
      StmtListOK X (joinOut ot oe).S o2.S o2.ft o2.rv md mrest crest)
    (h : (if !(joinOut ot oe).ft then
            (ensure mrest.isEmpty).bind (fun _ => some ⟨false, (joinOut ot oe).rv, (joinOut ot oe).S⟩)
          else
            (ensure (!(joinOut ot oe).rv)).bind (fun _ =>
              (chkList2 st A (joinOut ot oe).S md rest mrest crest).bind (fun o2 =>
                some ⟨o2.ft, o2.rv, o2.S⟩))) = some o) :
    StmtListOK X S o.S o.ft o.rv md (msPre ++ mrest) (csPre ++ crest) := by
  cases hftJ : (joinOut ot oe).ft with
  | false =>
    simp only [hftJ, Bool.not_false, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, hmrest, rfl⟩ := h
    rw [show mrest = [] by simpa using ensure_eq hmrest, List.append_nil]
    rw [hftJ] at hInc; exact stmtListOK_append_exit hInc
  | true =>
    simp only [hftJ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, hrvJ, o2, hrest, rfl⟩ := h
    rw [hftJ, show (joinOut ot oe).rv = false by simpa using ensure_eq hrvJ] at hInc
    exact stmtListOK_append hInc (ihr hrest)

private theorem chkList2_iteNotCall_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {g : String} {srcs : List ArgSrc} {nSetup nGuard nDead : Nat} {mPos : String}
    {setup : LC2} {guardBody ct ce : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ihS : ∀ {S0 md' setupCs oS}, chkList2 st A S0 md' setup (ms.take nSetup) setupCs = some oS →
      StmtListOK X S0 oS.S oS.ft oS.rv md' (ms.take nSetup) setupCs)
    (ihB : ∀ {SG md' gBody oG}, chkStmt2 st A SG md' guardBody ((ms.drop nSetup).take nGuard) gBody = some oG →
      StmtOK X SG oG.S oG.ft oG.rv md' ((ms.drop nSetup).take nGuard) gBody)
    (iht : ∀ {S1 mt cthen ot}, chkStmt2 st A S1 md ct mt cthen = some ot → StmtOK X S1 ot.S ot.ft ot.rv md mt cthen)
    (ihe : ∀ {S1 me celse oe}, chkStmt2 st A S1 md ce me celse = some oe → StmtOK X S1 oe.S oe.ft oe.rv md me celse)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 → StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.iteNotCall g srcs nSetup nGuard nDead mPos setup guardBody ct ce rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihS ihB iht ihe ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihS ihB iht ihe ihr
  simp only [obind_eq_some] at h; obtain ⟨_, h1, hrest⟩ := h
  have hh := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq] at hh; obtain ⟨rfl, hnp⟩ := hh
  split at hrest
  · rename_i hVar'' rVar r1 r2 g' args revSetup hrev
    simp only [obind_eq_some] at hrest; obtain ⟨_, h2, as, ha, oS, hS, _, h3, hdropRest⟩ := hrest
    have h2' := ensure_eq h2; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrh⟩ := h2'
    have h3' := ensure_eq h3; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h3'
    obtain ⟨⟨⟨⟨⟨⟨⟨hftS, hrvS⟩, hleS⟩, hfrS⟩, hrS⟩, hhs⟩, hrhold⟩, hhhold⟩ := h3'
    split at hdropRest <;> try cases hdropRest
    rename_i cVar mPos' tail0 hdrop0
    split at hdropRest <;> try cases hdropRest
    rename_i cVar' mt me mrest hdrop1
    simp only [obind_eq_some] at hdropRest; obtain ⟨_, h4, G, hG, hret⟩ := hdropRest
    have h4' := ensure_eq h4; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h4'
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hcVar⟩, hds⟩, hdsF⟩, hdsC⟩ := h4'
    split at hret <;> try cases hret
    rename_i b0 hR
    simp only [obind_eq_some] at hret; obtain ⟨_, hb0, oG, hB, _, h5, ot, ht, oe, he, htail⟩ := hret
    have h5' := ensure_eq h5; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5'
    have hS' := ihS hS; rw [hftS, hrvS] at hS'; have hB' := ihB hB; rw [h5'.1] at hB'
    have hInc := stmtListOK_iteNotCall hS' (scopeLeB_sound hleS) (fun c hc => not_mem_of_false (hfrS c hc))
      (not_mem_of_false hrS) (not_mem_of_false hhs) hrh (chkCallHead_sound hX hG) hR
      (isBoolTy_sound (ensure_eq hb0)) hrhold hhhold hB' (not_mem_of_false hcVar) hds
      (fun x hx => not_mem_of_false (hdsF x hx)) hdsC (branch1 (iht ht)) (branch2 (ihe he)) (notCalleePtr_sound hnp)
    rw [list_reverse_cons2 hrev, exprVarNames_sound ha]
    simpa only [List.append_assoc, List.cons_append, List.nil_append, ← hdrop1, List.take_append_drop,
      ← hdrop0, List.take_append_drop, callStmt] using chkList2_iteNotCall_tail hInc ihr htail
  · cases hrest

private theorem extractAssignRetPairs_sound :
    ∀ {ms : List MStmt} {cr : List (MExpr × Nat)} {ces : List CExpr}
      {ps : List (String × Nat × MExpr × CExpr)},
      extractAssignRetPairs ms cr ces = some ps →
      ms = ps.map (fun p => Compiler.CompilationModel.Stmt.assignVar p.1 p.2.2.1) ∧
      cr = ps.map (fun p => (Compiler.CompilationModel.Expr.localVar p.1, p.2.1)) ∧
      ces = ps.map (fun p => p.2.2.2) ∧
      (∀ p ∈ ps, p.2.1 ≤ 256) := by
  intro ms; induction ms with
  | nil =>
    intro cr ces ps h
    cases cr <;> cases ces <;> simp [extractAssignRetPairs] at h
    subst h; exact ⟨rfl, rfl, rfl, by simp⟩
  | cons m ms ih =>
    intro cr ces ps h
    unfold extractAssignRetPairs at h; split at h <;> try contradiction
    rename_i heq; cases heq
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨rfl, hk⟩ := hc
      cases htl : extractAssignRetPairs ms _ _ with
      | none => rw [htl] at h; cases h
      | some ps' =>
        rw [htl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨h1, h2, h3, h4⟩ := ih htl
        exact ⟨by simp [h1], by simp [h2], by simp [h3], fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp; exacts [hk, h4 p hp]⟩
    · cases h

private theorem chkStmt2_retCalleeManyAssign_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {ecs : List ECert} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.retCalleeManyAssign ecs) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq
  split at h
  · rename_i cr
    simp only [obind_eq_some, Option.some.injEq] at h
    obtain ⟨ps, hps, _, hchk, rfl⟩ := h
    have hc := ensure_eq hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hnd, hfr⟩, hret⟩ := hc
    obtain ⟨rfl, rfl, rfl, h256⟩ := extractAssignRetPairs_sound hps
    exact stmtOK_retCalleeManyAssign hnd
      (fun p hp k hk d1 v =>
        (Compiler.Proofs.SolidityImport.SolAST.CertSound.evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals
          (d1 := { d1 with bindings := bindValue d1.bindings k v }) (d2 := d1)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          (fun n hn => (lookupValue_bindValue_ne d1.bindings v (h := fun heq => by
            subst heq; rw [List.contains_iff_mem.mpr hk] at hn; cases hn)).symm)
          p.2.2.1 (hfr p hp)).symm)
      h256 (chkRetCalleeMany_sound hX hret)
  · cases h

private theorem chkList2_reqNotCall_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {g : String} {srcs : List ArgSrc} {nSetup nGuard : Nat} {mPos : String}
    {setup : LC2} {guardBody : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ihS : ∀ {S0 md' setupCs oS}, chkList2 st A S0 md' setup (ms.take nSetup) setupCs = some oS →
      StmtListOK X S0 oS.S oS.ft oS.rv md' (ms.take nSetup) setupCs)
    (ihB : ∀ {SG md' gBody oG}, chkStmt2 st A SG md' guardBody ((ms.drop nSetup).take nGuard) gBody = some oG →
      StmtOK X SG oG.S oG.ft oG.rv md' ((ms.drop nSetup).take nGuard) gBody)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 → StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.reqNotCall g srcs nSetup nGuard mPos setup guardBody rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihS ihB ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihS ihB ihr
  simp only [obind_eq_some] at h; obtain ⟨_, h1, hrest⟩ := h
  have hh : _ := beq_iff_eq.mp (ensure_eq h1); subst hh
  split at hrest
  · rename_i hVar'' rVar r1 r2 g' args revSetup hrev
    simp only [obind_eq_some] at hrest; obtain ⟨_, h2, as, ha, oS, hS, _, h3, hdropRest⟩ := hrest
    have h2' := ensure_eq h2; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrh⟩ := h2'
    have h3' := ensure_eq h3; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h3'
    obtain ⟨⟨⟨⟨⟨⟨⟨hftS, hrvS⟩, hleS⟩, hfrS⟩, hrS⟩, hhs⟩, hrhold⟩, hhhold⟩ := h3'
    split at hdropRest <;> try cases hdropRest
    rename_i mNeg mPos' mNeg' err' mrest hdrop0
    simp only [obind_eq_some] at hdropRest; obtain ⟨_, h4, G, hG, hret⟩ := hdropRest
    have h4' := ensure_eq h4; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h4'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hmNeg⟩, herr⟩ := h4'
    split at hret <;> try cases hret
    rename_i b0 hR
    simp only [obind_eq_some] at hret; obtain ⟨_, hb0, oG, hB, _, h5, htail⟩ := hret
    have h5' := ensure_eq h5; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5'
    have hS' := ihS hS; rw [hftS, hrvS] at hS'; have hB' := ihB hB; rw [h5'.1] at hB'
    have hReq := stmtListOK_reqNotCall (md := md) hS' (scopeLeB_sound hleS)
      (fun c hc => not_mem_of_false (hfrS c hc)) (not_mem_of_false hrS) (not_mem_of_false hhs) hrh
      (chkCallHead_sound hX hG) hR (tyCoercesBitsB_sound (by rw [isBoolTy_sound (ensure_eq hb0)]; rfl))
      hrhold hhhold hB' (not_mem_of_false hmNeg) (hX.errors (_, []) (by simpa using herr))
    rw [list_reverse_cons2 hrev, exprVarNames_sound ha]
    simpa only [List.append_assoc, List.cons_append, List.nil_append, ← hdrop0,
      List.take_append_drop, callStmt] using stmtListOK_append hReq (ihr htail)
  · cases hrest

private theorem chkList2_assignNotCall_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {md : Mode} {g : String} {srcs : List ArgSrc} {nSetup nGuard : Nat} {mPos : String}
    {setup : LC2} {guardBody : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ihS : ∀ {S0 md' setupCs oS}, chkList2 st A S0 md' setup (ms.take nSetup) setupCs = some oS →
      StmtListOK X S0 oS.S oS.ft oS.rv md' (ms.take nSetup) setupCs)
    (ihB : ∀ {SG md' gBody oG}, chkStmt2 st A SG md' guardBody ((ms.drop nSetup).take nGuard) gBody = some oG →
      StmtOK X SG oG.S oG.ft oG.rv md' ((ms.drop nSetup).take nGuard) gBody)
    (ihr : ∀ {S1 mrest crest o2}, chkList2 st A S1 md rest mrest crest = some o2 → StmtListOK X S1 o2.S o2.ft o2.rv md mrest crest)
    (h : chkList2 st A S md (.assignNotCall g srcs nSetup nGuard mPos setup guardBody rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihS ihB ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihS ihB ihr
  simp only [obind_eq_some] at h; obtain ⟨_, h1, hrest⟩ := h
  have hh : _ := beq_iff_eq.mp (ensure_eq h1); subst hh
  split at hrest
  · rename_i hVar'' rVar r1 r2 g' args revSetup hrev
    simp only [obind_eq_some] at hrest; obtain ⟨_, h2, as, ha, oS, hS, _, h3, hdropRest⟩ := hrest
    have h2' := ensure_eq h2; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hrh⟩ := h2'
    have h3' := ensure_eq h3; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h3'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hftS, hrvS⟩, hleS⟩, hfrS⟩, hrS⟩, hhs⟩, hrhold⟩, hhhold⟩, hdst⟩ := h3'
    split at hdropRest <;> try cases hdropRest
    rename_i mdst mPos' mrest hdrop0
    simp only [obind_eq_some] at hdropRest; obtain ⟨_, h4, G, hG, hret⟩ := hdropRest
    have h4' := ensure_eq h4; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h4'
    obtain ⟨rfl, hfrM⟩ := h4'
    split at hret <;> try cases hret
    rename_i b0 hR
    simp only [obind_eq_some] at hret; obtain ⟨_, hb0, oG, hB, _, h5, htail⟩ := hret
    have h5' := ensure_eq h5; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5'
    have hS' := ihS hS; rw [hftS, hrvS] at hS'; have hB' := ihB hB; rw [h5'.1] at hB'
    have hAnc := stmtListOK_assignNotCall (md := md) hS' (scopeLeB_sound hleS)
      (fun c hc => not_mem_of_false (hfrS c hc)) (not_mem_of_false hrS) (not_mem_of_false hhs) hrh
      (chkCallHead_sound hX hG) hR (tyCoercesBitsB_sound (by rw [isBoolTy_sound (ensure_eq hb0)]; rfl))
      hrhold hhhold hB' hdst (not_mem_of_false hfrM)
    rw [list_reverse_cons2 hrev, exprVarNames_sound ha]
    simpa only [List.append_assoc, List.cons_append, List.nil_append, ← hdrop0,
      List.take_append_drop, callStmt] using stmtListOK_append hAnc (ihr htail)
  · cases hrest

private theorem chkList2_mAssign_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {i : Nat} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (ihr : ∀ {S1 mrest o2}, chkList2 st A S1 md rest mrest cs = some o2 →
      StmtListOK X S1 o2.S o2.ft o2.rv md mrest cs)
    (h : chkList2 st A S md (.mAssign i rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihr
  simp only [obind_eq_some] at h
  obtain ⟨l, hl, _, hchk, hrest⟩ := h
  have hc := ensure_eq hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨rfl, hdst⟩ := hc
  have h1 := stmtListOK_mAssign (X := X) (md := md) (List.mem_of_getElem? hl) (not_mem_of_false hdst)
  simpa only [List.cons_append, List.nil_append] using stmtListOK_append h1 (ihr hrest)

private theorem chkList2_iteEarly_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {n nd : Nat} {ce : ECert} {ct : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (hX : Conforms X st A)
    (iht : ∀ {mt cthen ot}, chkStmt2 st A S md ct mt cthen = some ot →
      StmtOK X S ot.S ot.ft ot.rv md mt cthen)
    (ihr : ∀ {me crest oR}, chkList2 st A S md rest me crest = some oR →
      StmtListOK X S oR.S oR.ft oR.rv md me crest)
    (h : chkList2 st A S md (.iteEarly n nd ce ct rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert iht ihr; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro iht ihr
  simp only [obind_eq_some] at h
  obtain ⟨_, hnp, hrest⟩ := h
  split at hrest
  · rename_i ec mt me hdrop
    simp only [obind_eq_some, Option.some.injEq] at hrest
    obtain ⟨⟨bc, nc⟩, hc, _, hchk, ot, hot, _, hft, oR, hoR, _, hsa, rfl⟩ := hrest
    have hchk' := ensure_eq hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hchk'
    obtain ⟨⟨⟨hbc, hds⟩, hfr⟩, hst⟩ := hchk'
    have hot' := iht hot; rw [show ot.ft = false by simpa using ensure_eq hft] at hot'
    have h1 := stmtListOK_iteEarly (chkExpr_sound hX ce hc) hbc hds
      (fun x hx => not_mem_of_false (hfr x hx)) hst hot' (ihr hoR)
      (by simpa using ensure_eq hsa) (notCalleePtr_sound (ensure_eq hnp))
    rwa [List.append_assoc, ← hdrop, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop] at h1
  · cases hrest

/-! ### D15c statement soundness helpers -/

private theorem callManyNamedLinksOKB_sound {SG' : DScope} :
    ∀ {bs : List BindingDecl} {rets : List (String × String × Nat)},
      callManyNamedLinksOKB SG' bs rets = true →
      List.Forall₂ (fun b r => NamedLink SG' b.name r.2.1 r.2.2) bs rets
  | [], [], _ => .nil
  | b :: bs, (t, m, k) :: rs, h => by
      simp only [callManyNamedLinksOKB, Bool.and_eq_true, List.any_eq_true,
        beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨l, hl, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩, hrest⟩ := h
      exact .cons ⟨l, hl, h1, h2, h3, h4⟩ (callManyNamedLinksOKB_sound hrest)
  | [], _ :: _, h | _ :: _, [], h => by simp [callManyNamedLinksOKB] at h

private theorem stripCleanup256_sound {k : Nat} {ce inner : CExpr}
    (h : stripCleanup256? k ce = some inner) : ce = wrapCleanup256 k inner := by
  induction k generalizing ce with
  | zero => simp [stripCleanup256?] at h; subst h; rfl
  | succ k ih =>
      cases ce with
      | castOp kind w ce' =>
        cases kind with
        | uintCleanup =>
          by_cases hw : w = 256
          · subst hw; simp only [stripCleanup256?] at h; rw [ih h]; rfl
          · simp [stripCleanup256?, hw] at h
        | _ => simp [stripCleanup256?] at h
      | _ => simp [stripCleanup256?] at h

private theorem mexprEq2_sound {a b : MExpr} (h : mexprEq2 a b = true) : a = b := by
  unfold mexprEq2 at h
  split at h
  · rfl
  · exact MV.mexprEq_sound h

private theorem unCheckedSubTail2_sound {t : String} {ms : List MStmt} {el er : MExpr}
    (h : unCheckedSubTail2 t ms = some (el, er)) : ms = checkedSubTail t el er := by
  unfold unCheckedSubTail2 at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := hc
  rw [mexprEq2_sound ha, mexprEq2_sound hb]; rfl

private theorem isBoolToUintStmtB_sound {cb cu : String} {cs : CStmt}
    (h : isBoolToUintStmtB cb cu cs = true) : cs = boolToUintStmt cb cu := by
  unfold isBoolToUintStmtB at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

private theorem isBoolToUintFnB_sound {G : InternalFunction} (h : isBoolToUintFnB G = true) :
    ∃ pb pu, G.params = [⟨pb, .bool, false⟩] ∧ G.returns = [⟨pu, .uint256, false⟩] ∧
      pb ≠ pu ∧ G.body = .block [.skip, .skip, .block [.unchecked (.block [boolToUintStmt pb pu])]] := by
  unfold isBoolToUintFnB at h
  split at h <;> try contradiction
  rename_i pb pu s hp hr hb
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨pb, pu, hp, hr, h.1, by rw [hb, isBoolToUintStmtB_sound h.2]⟩

private theorem isMathTernaryRetExprB_sound {ca cb ch : String} {e : CExpr}
    (h : isMathTernaryRetExprB ca cb ch e = true) : e = mathTernaryRetExpr ca cb ch := by
  unfold isMathTernaryRetExprB at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl

private theorem unMathTernaryBody_sound {cc ca cb ch carg cret g : String} {cs : CStmt}
    (h : unMathTernaryBody? cc ca cb cs = some (ch, carg, cret, g)) :
    cs = mathTernaryBody cc ca cb ch carg cret g := by
  unfold unMathTernaryBody? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hret⟩ := hc
  rw [isMathTernaryRetExprB_sound hret]; rfl

private theorem chkStmt2_callManyNamed_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {g : String} {srcs : List ArgSrc}
    {rets : List (String × String × Nat)} {body : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (ih : ∀ {SG cr oG gBody}, chkStmt2 { st with checked := true } A SG (.callee cr) body ms gBody = some oG →
      StmtOK { X with ctx := { X.ctx with checked := true } } SG oG.S oG.ft oG.rv (.callee cr) ms gBody)
    (h : chkStmt2 st A S md (.callManyNamed g srcs rets body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i ts ts' g' args heq; cases heq
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨_, h1, as, ha, G, hG, _, h2, oG, hB, _, hln, rfl⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at h1'
  obtain ⟨⟨⟨rfl, rfl⟩, hne⟩, hndT⟩ := h1'
  have h2' := ensure_eq h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2'
  obtain ⟨⟨hrm, hndPR⟩, hhold⟩ := h2'
  obtain ⟨hts, hsr, hty, hcoe⟩ := callManyRetsOKB_sound hrm
  rw [List.nodup_append] at hndPR
  have hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name) := fun b hb hm =>
    hndPR.2.2 b.name hm b.name (List.mem_map_of_mem hb) rfl
  rw [exprVarNames_sound ha, hts]
  exact stmtOK_call_anyChecked (stmtOK_callManyNamed hne (chkCallHead_sound (conforms_checked hX) hG)
    hndPR.2.1 hdisj hsr hty hcoe (hts ▸ hndT) (fun r hr => hhold r.1 (hts ▸ List.mem_map_of_mem hr))
    (ih hB) (callManyNamedLinksOKB_sound (ensure_eq hln)))

private theorem chkStmt2_declCheckedSub_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {nl k : Nat} {cl cr : ECert} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.declCheckedSub nl k cl cr) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  cases cs with
  | varDecl ty cv opt =>
    cases opt with
    | none => simp [chkStmt2] at h
    | some ce =>
      simp only [chkStmt2, obind_eq_some] at h
      obtain ⟨inner, hin, ⟨op, ca, cb⟩, hbin, _, hsub, hrev⟩ := h
      have hsub' := ensure_eq hsub
      simp only [Bool.and_eq_true] at hsub'
      have hop : op = .sub := by cases op <;> simp [isSub] at hsub' ⊢
      subst hop; rw [stripCleanup256_sound hin, CV.binary?_eq hbin]
      split at hrev <;> try cases hrev
      rename_i mv t revPre hmsRev
      simp only [obind_eq_some, Option.some.injEq] at hrev
      obtain ⟨_, _, ⟨el, er⟩, htail, ⟨bl, nl'⟩, hcl, ⟨br, nr'⟩, hcr, _, hchk, rfl⟩ := hrev
      have hchk' := ensure_eq hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hord, hbl⟩, hbr⟩, hst⟩, ht⟩, hmv⟩, hsl⟩, hsr⟩, hty⟩ := hchk'
      have hms : ms = ((revPre.reverse.take (revPre.reverse.length - 2)).take nl ++
          (revPre.reverse.take (revPre.reverse.length - 2)).drop nl) ++
          checkedSubTail t el er ++ [.letVar mv (.localVar t)] := by
        have h1 := congrArg List.reverse hmsRev
        simp only [List.reverse_reverse, List.reverse_cons] at h1
        rw [h1, ← unCheckedSubTail2_sound htail, List.take_append_drop, List.take_append_drop]
      rw [hms]
      exact stmtOK_declCheckedSub (chkExpr_sound hX cl hcl) (chkExpr_sound hX cr hcr) hord hst
        hbl hbr (not_mem_of_false ht) (not_mem_of_false hmv) hsl hsr (hX.checked.trans hsub'.2) hty
  | _ => simp [chkStmt2] at h

private theorem chkStmt2_boolToUint_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {i : Nat} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (h : chkStmt2 st A S md (.boolToUint i) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i mv mb heq; cases heq
  simp only [obind_eq_some] at h
  obtain ⟨l, hl, hcs⟩ := h
  split at hcs <;> try cases hcs
  rename_i cu cu'
  simp only [obind_eq_some, Option.some.injEq] at hcs
  obtain ⟨_, hchk, rfl⟩ := hcs
  have hchk' := ensure_eq hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hfb⟩, hb⟩, hmv⟩, hcu⟩, hst⟩ := hchk'
  rw [isBoolToUintStmtB_sound hst]
  exact stmtOK_boolToUint (List.mem_of_getElem? hl) hfb hb (not_mem_of_false hmv) hcu

private theorem chkStmt2_branchlessTernary_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {ia ib ic : Nat} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.branchlessTernary ia ib ic) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i mx ma mb mu mc mp mx' mu' mr mb' mp' heq; cases heq
  simp only [obind_eq_some] at h
  obtain ⟨la, hla, lb, hlb, lc, hlc, hmd⟩ := h
  split at hmd <;> try cases hmd
  rename_i mr' k
  simp only [obind_eq_some, Option.some.injEq] at hmd
  obtain ⟨⟨ch, carg, cret, g⟩, hbody, G, hG, _, hchk, rfl⟩ := hmd
  have hchk' := ensure_eq hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk⟩,
    hfba⟩, hba⟩, hfbb⟩, hbb⟩, hfbc⟩, hbc⟩, hcarg⟩, hcarg_ch⟩, hcret_ch⟩,
    hch_a⟩, hch_b⟩, hch_c⟩, hGfn⟩, hmxa⟩, hmxb⟩, hmxc⟩, hmux⟩, hmub⟩, hmpb⟩ := hchk'
  obtain ⟨pb, pu, hGp, hGr, hGne, hGb⟩ := isBoolToUintFnB_sound hGfn
  rw [unMathTernaryBody_sound hbody]
  exact stmtOK_branchlessTernary (List.mem_of_getElem? hla) hfba hba
    (List.mem_of_getElem? hlb) hfbb hbb (List.mem_of_getElem? hlc) hfbc hbc hk
    hcarg hcarg_ch hcret_ch hch_a hch_b hch_c (hX.table.symm ▸ hG) hGp hGr hGne hGb
    ⟨hmxa, hmxb, hmxc⟩ ⟨hmux, hmub⟩ hmpb

private theorem unCompoundLocalTail_sound {isSub : Bool} {mx t : String} {er : MExpr}
    {ms : List MStmt} (h : unCompoundLocalTail? isSub mx ms = some (t, er)) :
    ms = [.letVar t (.literal 0), compoundLocalIte isSub mx er t, .assignVar mx (.localVar t)] := by
  unfold unCompoundLocalTail? at h
  split at h
  · split at h
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, he⟩ := hc
      rw [mexprEq2_sound he]; rfl
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, he⟩ := hc
      rw [mexprEq2_sound he]; rfl
    · cases h
  · cases h

private theorem unCompoundLocalCore_sound {isSub : Bool} {cx : String} {rhs : CExpr} {cs : CStmt}
    (h : unCompoundLocalCore? cs = some (isSub, cx, rhs)) :
    cs = compoundWrap isSub (.var cx) rhs := by
  unfold unCompoundLocalCore? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · cases h

private theorem chkStmt2_compoundLocal_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {isSub : Bool} {i : Nat} {cr : ECert} {ms : List MStmt}
    {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.compoundLocal isSub i cr) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt2, obind_eq_some, Option.some.injEq] at h
  obtain ⟨⟨isSub', cx, rhs⟩, hcore, l, hl, _, h1, ⟨t, er⟩, htail, ⟨br, nr⟩, hcr, _, h2, rfl⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h1'
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hchk⟩, hfb⟩, hlb⟩, _⟩ := h1'
  have h2' := ensure_eq h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at h2'
  obtain ⟨⟨⟨⟨hbr, htf⟩, htl⟩, hter⟩, hmxp⟩ := h2'
  rw [← List.take_append_drop (ms.length - 3) ms, unCompoundLocalTail_sound htail,
    unCompoundLocalCore_sound hcore]
  exact stmtOK_compoundLocal (hX.checked.symm ▸ hchk) (List.mem_of_getElem? hl) hfb hlb hbr
    (chkExpr_sound hX cr hcr) (not_mem_of_false htf) hter htl hmxp

private theorem chkStmt2_assignLit_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (h : chkStmt2 st A S md .assignLit ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  unfold chkStmt2 at h; split at h <;> try contradiction
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨_, he, rfl⟩ := h
  have he' := ensure_eq he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
  exact stmtOK_assignLit he'.1 he'.2

private theorem chkStmt2_retCalleeLet_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {c : ECert} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (hX : Conforms X st A) (h : chkStmt2 st A S md (.retCalleeLet c) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  cases cs with
  | returnValues ces =>
    cases ces with
    | cons ce tl =>
      cases tl with
      | nil =>
        simp only [chkStmt2] at h
        split at h <;> try contradiction
        rename_i r k r' e hlast
        simp only [obind_eq_some, Option.some.injEq] at h
        obtain ⟨_, h1, ⟨b, nr⟩, hc, _, hb, rfl⟩ := h
        have h1' := ensure_eq h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1'
        obtain ⟨rfl, hnv⟩ := h1'
        have hvar : ∀ x, ce = .var x → False := fun x hx => by subst hx; simp [CV.var?] at hnv
        have hms : ms = ms.dropLast ++ [Compiler.CompilationModel.Stmt.letVar r e] := by
          have hne : ms ≠ [] := by intro h0; subst h0; simp at hlast
          have hg : ms.getLast hne = .letVar r e := by
            rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
          rw [← hg, List.dropLast_append_getLast hne]
        rw [hms]
        exact stmtOK_retCalleeLet (chkExpr_sound hX c hc) (by simpa using ensure_eq hb) hvar
      | cons _ _ => simp [chkStmt2] at h
    | nil => simp [chkStmt2] at h
  | _ => simp [chkStmt2] at h

private theorem unPackedCompoundCore_sound {cs : CStmt} {isSub : Bool} {b : Nat} {cb ci rhs : CExpr}
    (h : unPackedCompoundCore? cs = some (isSub, b, cb, ci, rhs)) :
    cs = compoundPacked isSub b (.index cb ci) rhs ∧ 0 < b ∧ b < 32 := by
  unfold unPackedCompoundCore? at h
  split at h <;> try contradiction
  rename_i op bits cb' ci' rhs'
  split at h <;> try contradiction
  rename_i hbits
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbits
  cases op <;> simp at h
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp [compoundPacked, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbits.2)],
      by omega, by omega⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp [compoundPacked, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbits.2)],
      by omega, by omega⟩

private theorem packedOpOk_sound {isSub : Bool} {tL tR : String} {opE : MExpr}
    (h : (match opE with
          | .sub (.localVar a) (.localVar b') => isSub && a == tL && b' == tR
          | .add (.localVar a) (.localVar b') => !isSub && a == tL && b' == tR
          | _ => false) = true) :
    opE = (if isSub then .sub (.localVar tL) (.localVar tR) else .add (.localVar tL) (.localVar tR)) := by
  split at h <;> simp at h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

private theorem unMulNTail_sound {n : Nat} {ms : List MStmt} {t : String} {el er : MExpr}
    (h : unMulNTail? n ms = some (t, el, er)) : ms = mulNTail n t el er := by
  unfold unMulNTail? at h; split at h <;> try cases h
  dsimp only at h; split at h <;> try cases h
  rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hc
  rw [mexprEq2_sound h1, mexprEq2_sound h2, mexprEq2_sound h3, mexprEq2_sound h4,
      mexprEq2_sound h5, mexprEq2_sound h6, mexprEq2_sound h7, mexprEq2_sound h8,
      mexprEq2_sound h9, mexprEq2_sound h10, mexprEq2_sound h11]; rfl

private theorem chkStmt2_retCalleeMulN_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {n nl : Nat} {doubleClean : Bool} {cl cr : ECert}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.retCalleeMulN n nl doubleClean cl cr) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  cases cs with
  | returnValues ces =>
    cases ces with
    | cons ce ces' =>
      cases ces' with
      | nil =>
        unfold chkStmt2 at h; split at h <;> try contradiction
        rename_i r k r' t hlast
        simp only [obind_eq_some, Option.some.injEq] at h
        obtain ⟨_, h1, ⟨ca, cb⟩, hce0, _, hlen, ⟨t', el, er⟩, htail, _, h2, ⟨bl, nrl⟩, hcl, ⟨br, nrr⟩, hcr, _, h3, rfl⟩ := h
        have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1'
        obtain ⟨⟨⟨⟨rfl, hchk⟩, hn0⟩, hn256⟩, hnk⟩ := h1'
        have h2' := ensure_eq h2; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2'
        obtain ⟨⟨⟨rfl, ht⟩, hsl⟩, hsr⟩ := h2'
        have h3' := ensure_eq h3; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3'
        obtain ⟨⟨⟨rfl, hbl⟩, hbr⟩, hpr⟩ := h3'
        have hceEq : ce = (let e0 := SolidCore.Solidity.Source.Expr.castOp .uintCleanup n (.binary .mul ca cb); if doubleClean then SolidCore.Solidity.Source.Expr.castOp .uintCleanup n e0 else e0) := by
          split at hce0 <;> try cases hce0
          · split at hce0 <;> try cases hce0
            rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc; rfl
          · split at hce0 <;> try cases hce0
            rename_i hc; simp only [beq_iff_eq] at hc; subst hc; rfl
        have hlen' : nl + 2 ≤ ms.dropLast.length := by simpa using ensure_eq hlen
        have hpre : ms.dropLast = ms.dropLast.take nl ++ (ms.dropLast.take (ms.dropLast.length - 2)).drop nl ++ mulNTail n t el er := by
          rw [← unMulNTail_sound htail]
          have h1s := (List.take_append_drop (ms.dropLast.length - 2) ms.dropLast).symm
          have h2s := (List.take_append_drop nl (ms.dropLast.take (ms.dropLast.length - 2))).symm
          rw [List.take_take, Nat.min_eq_left (by omega)] at h2s
          conv_lhs => rw [h1s, h2s]
        have hms : ms = (ms.dropLast.take nl ++ (ms.dropLast.take (ms.dropLast.length - 2)).drop nl ++ mulNTail n t el er) ++ [.letVar r (.localVar t)] := by
          rw [← hpre]; exact split_last hlast
        have he := exprOK_narrowMul (doubleClean := doubleClean) (hX.checked.symm ▸ hchk) hn0 hn256
          (chkExpr_sound hX cl hcl) (chkExpr_sound hX cr hcr) hbl hbr hpr (not_mem_of_false ht) hsl hsr
        rw [hms, hceEq]
        exact stmtOK_retCalleeLet he hnk (fun _ hx => by cases doubleClean <;> cases hx)
      | cons _ _ => unfold chkStmt2 at h; contradiction
    | nil => unfold chkStmt2 at h; contradiction
  | _ => unfold chkStmt2 at h; contradiction

private theorem chkStmt2_packedCompound_ok {X : DCtx} {st : DStatic} {A : DAssume}
    {S : DScope} {md : Mode} {isSub : Bool} {off nVal nSlot : Nat} {cv : ECert} {csl : SCert}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A)
    (h : chkStmt2 st A S md (.packedCompound isSub off nVal nSlot cv csl) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  simp only [chkStmt2, obind_eq_some] at h
  obtain ⟨⟨isSub', b, cb, ci, rhs⟩, hcore, _, h1, htail⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at h1'
  obtain ⟨⟨⟨rfl, hchk⟩, hcb⟩, hsa⟩ := h1'
  obtain ⟨rfl, hb0, hb32⟩ := unPackedCompoundCore_sound hcore
  split at htail <;> try contradiction
  rename_i tOld eOld tL tOld' mL tR ev mR tRes cond tRes' opE s1 s2 hdrop
  simp only [obind_eq_some, Option.some.injEq] at htail
  obtain ⟨⟨raw, old, es, evTail⟩, hlt, esOld, hpr, ⟨p, lay⟩, hsl, ⟨o', b', cty⟩, hpk, ⟨bv, nr⟩, hcv, _, h2, rfl⟩ := htail
  have h2' := ensure_eq h2
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at h2'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoEq, hbEq⟩, hctyB⟩, hfit⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hesO⟩, hevT⟩, hcondE⟩, hopE⟩, hbv⟩, hraw⟩, hevps⟩, hfo⟩, hfL⟩, hfR⟩, hfRes⟩, hfs⟩, hneLR⟩, hneLRes⟩, hneRRes⟩, hneRO⟩, hevt⟩, hest⟩, heso⟩ := h2'
  have hcty : cty = .uint256 := by cases cty <;> first | rfl | cases hctyB
  subst hcty; subst hoEq; subst hbEq
  have hlt' : [s1, s2] = laneTail raw old es (.localVar tRes) o' b' .uint256 := by
    rw [← MV.lvar?_eq hevT]; exact unLaneTail_eq hlt
  have hms_eq : ms = ms.take nVal ++ (ms.drop nVal).take nSlot ++
      packedCompoundTail isSub raw tOld tL tR tRes old es ev o' b' := by
    calc ms = ms.take nVal ++ ms.drop nVal := (List.take_append_drop nVal ms).symm
      _ = ms.take nVal ++ ((ms.drop nVal).take nSlot ++ (ms.drop nVal).drop nSlot) := by rw [List.take_append_drop nSlot (ms.drop nVal)]
      _ = ms.take nVal ++ (ms.drop nVal).take nSlot ++ (ms.drop nVal).drop nSlot := by rw [List.append_assoc]
      _ = ms.take nVal ++ (ms.drop nVal).take nSlot ++ packedCompoundTail isSub raw tOld tL tR tRes old es ev o' b' := by
          congr 1; rw [hdrop, unPackedRead_eq hpr, MV.mexprEq_sound hesO, MV.mexprEq_sound hcondE, packedOpOk_sound hopE]
          simp only [packedCompoundTail, packedCompoundLet4, packedCompoundIte, List.cons_append, List.nil_append, ← hlt']
  obtain ⟨_, hslot⟩ := chkSlot_sound hX csl hsl
  dsimp only at hpk hslot; rw [packedOf_eq hpk] at hslot; rw [hms_eq]
  exact stmtOK_packedCompound (chkExpr_sound hX cv hcv) hbv hslot
    ⟨hX.checked.symm ▸ hchk, hX.fields ▸ rawFieldOk_sound hraw, hb0, hb32, hfit,
     hX.cleanBool.symm ▸ hcb, hsa, hevps, not_mem_of_false hfo, not_mem_of_false hfL,
     not_mem_of_false hfR, not_mem_of_false hfRes, not_mem_of_false hfs,
     hneLR, hneLRes, hneRRes, hneRO, hevt, hest, heso⟩

private theorem scope_le_dropFmpConsts (S : DScope) : DScope.Le { S with fmp := none, consts := [] } S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ h <;> first | exact h | cases h

private theorem chkStmt2_constIfTrue_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {body : StC2} {ms : List MStmt} {cs : CStmt} {o : SOut}
    (ih : ∀ {ct}, chkStmt2 st A S md body ms ct = some o → StmtOK X S o.S o.ft o.rv md ms ct)
    (h : chkStmt2 st A S md (.constIfTrue body) ms cs = some o) :
    StmtOK X S o.S o.ft o.rv md ms cs := by
  revert ih; unfold chkStmt2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, h2⟩ := h
  exact stmtOK_constIfTrue (List.isEmpty_iff.mp (ensure_eq h1)) (ih h2)

private theorem chkList2_retRename_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {inner : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (ih : ∀ {mIn rk ms1}, chkList2 st A S (.callee [(.localVar mIn, rk)]) inner ms1 cs = some o →
      StmtListOK X S o.S o.ft o.rv (.callee [(.localVar mIn, rk)]) ms1 cs)
    (h : chkList2 st A S md (.retRename inner) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  unfold chkList2 at h
  cases hmr : ms.reverse with
  | nil => simp [hmr] at h
  | cons sLast msRev =>
    rw [hmr] at h
    cases md with
    | callee rs =>
      cases rs with
      | cons p ps =>
        cases ps with
        | nil =>
          rcases p with ⟨me, rk⟩; cases me <;> try (simp at h; done)
          cases sLast <;> try (simp at h; done)
          rename_i mOut mOut' eIn; cases eIn <;> try (simp at h; done)
          simp only [obind_eq_some, Option.some.injEq] at h
          obtain ⟨_, h1, o1, hI, _, h2, rfl⟩ := h
          have h1' := ensure_eq h1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1'
          obtain ⟨rfl, hrk⟩ := h1'
          have h2' := ensure_eq h2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
          have hmEq := congrArg List.reverse hmr; simp only [List.reverse_reverse, List.reverse_cons] at hmEq
          have hI' := ih hI; rw [h2'.1, h2'.2] at hI' ⊢
          rw [hmEq]; exact stmtListOK_retRename hrk hI'
        | cons _ _ => simp at h
      | nil => simp at h
    | entry _ | calleePtr _ _ _ => simp at h

private theorem chkList2_forEachConst_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {widen : List (String × Nat)} {body : StC2} {rest : LC2} {ms : List MStmt} {cs : List CStmt} {o : SOut}
    (ihB : ∀ {Sbody mbody cbody ob}, chkStmt2 st A Sbody (.callee []) body mbody cbody = some ob →
      StmtOK X Sbody ob.S ob.ft ob.rv (.callee []) mbody cbody)
    (ihR : ∀ {Sinv mrest crest}, chkList2 st A Sinv md rest mrest crest = some o →
      StmtListOK X Sinv o.S o.ft o.rv md mrest crest)
    (h : chkList2 st A S md (.forEachConst widen body rest) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihB ihR; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihB ihR
  simp only [obind_eq_some] at h
  obtain ⟨_, h1, ob, hB, _, h2, hR⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcb⟩, hN⟩, hmb⟩, hmi⟩, hci⟩, hnd⟩, hmiW⟩ := h1'
  have h2' := ensure_eq h2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
  obtain ⟨⟨hft, hrv⟩, hle⟩ := h2'
  have hB' := ihB hB; rw [hft, hrv] at hB'
  have hL := stmtListOK_forEachConst (md := md) (isConstBoundExprB_sound hcb) hN
    (fun _ _ _ hR0 => srel_widenScope hR0) (not_mem_of_false hmb) (not_mem_of_false hmi) (not_mem_of_false hci)
    (fun c hc => not_mem_of_false (hnd c hc)) hmiW (scopeLeB_sound hle) hB'
  exact stmtListOK_append hL (ihR hR)

private theorem chkList2_forEachWhileRet_ok {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {nPre : Nat} {pre : LC2} {ce : ECert} {ms : List MStmt} {cs : List CStmt} {o : SOut} (hX : Conforms X st A)
    (ihP : ∀ {Sbody mPre cPre op}, chkList2 st A Sbody (.callee []) pre mPre cPre = some op →
      StmtListOK X Sbody op.S op.ft op.rv (.callee []) mPre cPre)
    (h : chkList2 st A S md (.forEachWhileRet nPre pre ce) ms cs = some o) :
    StmtListOK X S o.S o.ft o.rv md ms cs := by
  revert ihP; unfold chkList2 at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ihP
  split at h <;> try contradiction
  rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ hmr hcr
  simp only [obind_eq_some, Option.some.injEq] at h
  obtain ⟨_, h1, op, hP, _, h2, ⟨bc, nrc⟩, hE, _, h3, rfl⟩ := h
  have h1' := ensure_eq h1
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcb⟩, hN⟩, hhit⟩, hdef⟩, hrk⟩, hflM⟩, hrvM⟩, hmbM⟩, hmiM⟩, hciC⟩, hfr⟩, hfb⟩, hfmi⟩, hflW⟩, hmiW⟩, hflWC⟩, hmiWC⟩, hnd⟩ := h1'
  have h2' := ensure_eq h2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2'
  obtain ⟨⟨hft, hrv⟩, hle⟩ := h2'
  have hbc : bc ≤ 256 := by simpa using ensure_eq h3
  have hmEq := congrArg List.reverse hmr; simp only [List.reverse_reverse, List.reverse_cons] at hmEq
  have hcEq := congrArg List.reverse hcr; simp only [List.reverse_reverse, List.reverse_cons] at hcEq
  have hP' := ihP hP; rw [hft, hrv] at hP'
  rw [hmEq, hcEq]
  simpa only [List.take_append_drop] using
    stmtListOK_forEachWhileRet (isConstBoundExprB_sound hcb) hN (scope_le_dropFmpConsts S) rfl
      (not_mem_of_false hflM) (not_mem_of_false hrvM) (not_mem_of_false hmbM) (not_mem_of_false hmiM)
      (not_mem_of_false hciC) hfr hfb hfmi hflW hmiW hflWC hmiWC (fun c hc => not_mem_of_false (hnd c hc))
      (scopeLeB_sound hle) hP' (chkExpr_sound hX ce hE) hbc hhit hdef hrk

/-! ### Mutual soundness of `chkStmt2` and `chkList2` -/

mutual
/-- Soundness of `chkStmt2`. -/
theorem chkStmt2_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {ms : List MStmt} {cs : CStmt} {o : SOut} (hX : Conforms X st A) :
    ∀ {c : StC2}, chkStmt2 st A S md c ms cs = some o → StmtOK X S o.S o.ft o.rv md ms cs
  | .base c, h => chkStmt_sound hX c h
  | .block c1, h => chkStmt2_block_ok (fun h1 => chkList2_sound hX (c := c1) h1) h
  | .captureRet c1, h => chkStmt2_captureRet_ok (fun h1 => chkList2_sound hX (c := c1) h1) h
  | .captureRetPass c1, h => chkStmt2_captureRetPass_ok (fun h1 => chkList2_sound hX (c := c1) h1) h
  | .captureRet1 _ _ pref _, h => chkStmt2_captureRet1_ok hX (fun h1 => chkList2_sound hX (c := pref) h1) h
  | .unchecked c1, h => chkStmt2_unchecked_ok (fun h1 => chkList2_sound (conforms_unchecked hX) (c := c1) h1) h
  | .retCalleeMany _, h => chkStmt2_retCalleeMany_ok hX h
  | .retCalleeManyAssign _, h => chkStmt2_retCalleeManyAssign_ok hX h
  | .ifElse _ ct cf, h =>
      chkStmt2_ifElse_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkStmt2_sound hX (c := cf) h2) h
  | .ifElseNot _ ct cf, h =>
      chkStmt2_ifElseNot_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkStmt2_sound hX (c := cf) h2) h
  | .itePost _ ct cf, h =>
      chkStmt2_itePost_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkStmt2_sound hX (c := cf) h2) h
  | .callVoid _ _ body, h => chkStmt2_callVoid_ok hX (fun h1 => chkStmt2_sound (conforms_checked hX) (c := body) h1) h
  | .callOne _ _ _ _ body, h => chkStmt2_callOne_ok hX (fun h1 => chkStmt2_sound (conforms_checked hX) (c := body) h1) h
  | .callNamed _ _ _ _ body, h => chkStmt2_callNamed_ok hX (fun h1 => chkStmt2_sound (conforms_checked hX) (c := body) h1) h
  | .callMany _ _ _ body, h => chkStmt2_callMany_ok hX (fun h1 => chkStmt2_sound (conforms_checked hX) (c := body) h1) h
  | .callManyNamed _ _ _ body, h => chkStmt2_callManyNamed_ok hX (fun h1 => chkStmt2_sound (conforms_checked hX) (c := body) h1) h
  | .declCheckedSub _ _ _ _, h => chkStmt2_declCheckedSub_ok hX h
  | .boolToUint _, h => chkStmt2_boolToUint_ok h
  | .branchlessTernary _ _ _, h => chkStmt2_branchlessTernary_ok hX h
  | .compoundLocal _ _ _, h => chkStmt2_compoundLocal_ok hX h
  | .assignLit, h => chkStmt2_assignLit_ok h
  | .retCalleeLet _, h => chkStmt2_retCalleeLet_ok hX h
  | .retCalleeMulN _ _ _ _ _, h => chkStmt2_retCalleeMulN_ok hX h
  | .packedCompound _ _ _ _ _ _, h => chkStmt2_packedCompound_ok hX h
  | .constIfTrue body, h => chkStmt2_constIfTrue_ok (fun h1 => chkStmt2_sound hX (c := body) h1) h

/-- Soundness of `chkList2`. -/
theorem chkList2_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope} {md : Mode}
    {ms : List MStmt} {cs : List CStmt} {o : SOut} (hX : Conforms X st A) :
    ∀ {c : LC2}, chkList2 st A S md c ms cs = some o → StmtListOK X S o.S o.ft o.rv md ms cs
  | .base c, h => chkList_sound hX c h
  | .prefixBase _ _ _ rest, h =>
      chkList2_prefixBase_ok hX (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .nil, h => by
      unfold chkList2 at h; split at h <;> try contradiction
      simp only [Option.some.injEq] at h; subst h; exact stmtListOK_nil
  | .skip rest, h => by
      unfold chkList2 at h; split at h <;> try contradiction
      rename_i heq; cases heq
      exact stmtListOK_skip_cons (chkList2_sound hX (c := rest) h)
  | .cons _ s rest, h =>
      chkList2_cons_ok (fun h1 => chkStmt2_sound hX (c := s) h1)
        (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .shortAnd _ _ ct rest, h =>
      chkList2_shortAnd_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .shortOr _ _ ct rest, h =>
      chkList2_shortOr_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .iteAssign _ _ _ ct cf rest, h =>
      chkList2_iteAssign_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkStmt2_sound hX (c := cf) h2) (fun h3 => chkList2_sound hX (c := rest) h3) h
  | .tailCallForward _ _ _ setup body, h =>
      chkList2_tailCallForward_ok hX (fun h1 => chkList2_sound hX (c := setup) h1)
        (fun h2 => chkStmt2_sound hX (c := body) h2) h
  | .iteNotCall _ _ _ _ _ _ setup gb ct ce rest, h =>
      chkList2_iteNotCall_ok hX (fun h1 => chkList2_sound hX (c := setup) h1)
        (fun h2 => chkStmt2_sound hX (c := gb) h2) (fun h3 => chkStmt2_sound hX (c := ct) h3)
        (fun h4 => chkStmt2_sound hX (c := ce) h4) (fun h5 => chkList2_sound hX (c := rest) h5) h
  | .reqNotCall _ _ _ _ _ setup gb rest, h =>
      chkList2_reqNotCall_ok hX (fun h1 => chkList2_sound hX (c := setup) h1)
        (fun h2 => chkStmt2_sound hX (c := gb) h2) (fun h3 => chkList2_sound hX (c := rest) h3) h
  | .assignNotCall _ _ _ _ _ setup gb rest, h =>
      chkList2_assignNotCall_ok hX (fun h1 => chkList2_sound hX (c := setup) h1)
        (fun h2 => chkStmt2_sound hX (c := gb) h2) (fun h3 => chkList2_sound hX (c := rest) h3) h
  | .mAssign _ rest, h => chkList2_mAssign_ok (fun h1 => chkList2_sound hX (c := rest) h1) h
  | .iteEarly _ _ _ ct rest, h =>
      chkList2_iteEarly_ok hX (fun h1 => chkStmt2_sound hX (c := ct) h1)
        (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .forEachConst _ body rest, h =>
      chkList2_forEachConst_ok (fun h1 => chkStmt2_sound hX (c := body) h1)
        (fun h2 => chkList2_sound hX (c := rest) h2) h
  | .forEachWhileRet _ pre _, h =>
      chkList2_forEachWhileRet_ok hX (fun h1 => chkList2_sound hX (c := pre) h1) h
  | .retRename inner, h =>
      chkList2_retRename_ok (fun h1 => chkList2_sound hX (c := inner) h1) h
end

/-! ### Soundness of `chkTupleLC` -/

private theorem returnVars_forall2 {S : DScope} :
    ∀ {vs cs' : List String}, vs.length = cs'.length →
      (∀ p ∈ vs.zip cs', ∃ l ∈ S.locals, l.m = p.1 ∧ l.c = p.2 ∧ l.fb32 = false ∧ l.bits ≤ 256) →
      List.Forall₂ (fun v c => ∃ l ∈ S.locals, l.m = v ∧ l.c = c ∧ l.fb32 = false ∧ l.bits ≤ 256) vs cs'
  | [], [], _, _ => .nil
  | v :: vs, c :: cs', hlen, hall =>
      .cons (hall (v, c) (List.mem_cons_self ..))
        (returnVars_forall2 (by simpa using hlen) (fun p hp => hall p (List.mem_cons_of_mem _ hp)))

private theorem chkTupleLC_returnVars_ok {X : DCtx} {st : DStatic} {A : DAssume} {k : Nat}
    {S : DScope} {vs cs' : List String} {ms : List MStmt} {cs : List CStmt}
    (h : chkTupleLC st A k S (.returnVars vs cs') ms cs = true) :
    TupleStmtListOK X k S ms cs := by
  unfold chkTupleLC at h; split at h <;> try contradiction
  rename_i heq; cases heq
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hlenK, hmes⟩, hces⟩, hlenEq⟩, hall⟩ := h
  rw [isLocalVarList_sound hmes, isCVarList_sound hces]
  refine tupleStmtListOK_returnVars hlenK (returnVars_forall2 hlenEq fun p hp => ?_)
  obtain ⟨l, hlmem, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := hall p hp
  exact ⟨l, hlmem, h1, h2, h3, h4⟩

private theorem chkTupleLC_callTuple_ok {X : DCtx} {st : DStatic} {A : DAssume} {k : Nat}
    {S : DScope} {nSetup : Nat} {setup : LC2} {body : TupleLC}
    {ms : List MStmt} {cs : List CStmt} (hX : Conforms X st A)
    (ih : ∀ {SG gBody}, chkTupleLC st A k SG body (ms.drop nSetup) gBody = true →
      TupleStmtListOK X k SG (ms.drop nSetup) gBody)
    (h : chkTupleLC st A k S (.callTuple nSetup setup body) ms cs = true) :
    TupleStmtListOK X k S ms cs := by
  revert ih; unfold chkTupleLC at h; split at h <;> try contradiction
  rename_i heq; cases heq; intro ih
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, htyH⟩, htyR⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hneAH⟩, hneHR⟩, hsimp⟩, hrest⟩ := h
  rw [isUintTupleTyB_sound htyH, isUintTupleTyB_sound htyR]
  split at hrest
  · rename_i o1 hS
    split at hrest
    · cases hrest
    · rename_i hok1; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok1
      have hft1 : o1.ft = true := by cases h1 : o1.ft <;> simp_all
      have hrv1 : o1.rv = false := by cases h1 : o1.rv <;> simp_all
      split at hrest
      · rename_i fn hfn
        split at hrest
        · rename_i p retB tyL retName gBody hp hr hb
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hrest
          obtain ⟨⟨⟨⟨⟨⟨hpsr, hrsr⟩, hty⟩, htyL⟩, rfl⟩, hnePR⟩, hptMatch⟩ := hrest
          rw [isUintTupleTyB_sound htyL] at hb
          split at hptMatch
          · rename_i pt hpt
            have hS' := chkList2_sound hX hS; rw [hft1, hrv1] at hS'
            simpa only [List.take_append_drop] using tupleStmtListOK_callTuple (hX.checked ▸ hchk) hneAH hneHR hsimp hS'
              (hX.table ▸ hfn) hp hpsr hr (isUintTupleTyB_sound hty) hrsr hnePR hb
              (List.mem_of_find?_eq_some hpt) (by simpa using List.find?_some hpt) (ih hptMatch)
          · cases hptMatch
        · cases hrest
      · cases hrest
  · cases hrest

/-- Soundness of `chkTupleLC`. -/
theorem chkTupleLC_sound {X : DCtx} {st : DStatic} {A : DAssume} {k : Nat}
    (hX : Conforms X st A) :
    ∀ {S : DScope} {c : TupleLC} {ms : List MStmt} {cs : List CStmt},
      chkTupleLC st A k S c ms cs = true → TupleStmtListOK X k S ms cs
  | S, .prefix nM nC pre rest, ms, cs, h => by
      simp only [chkTupleLC] at h
      cases h1 : chkList2 st A S (.callee []) pre (ms.take nM) (cs.take nC) with
      | none => simp [h1] at h
      | some o1 =>
        simp only [h1, Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨hft, hrv⟩, h2⟩ := h
        have h1' := chkList2_sound hX h1; rw [hft, hrv] at h1'
        rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
        exact tupleStmtListOK_prefix h1' (chkTupleLC_sound hX h2)
  | S, .block body, ms, cs, h => by
      unfold chkTupleLC at h; split at h <;> try contradiction
      rename_i heq; cases heq
      exact tupleStmtListOK_block (chkTupleLC_sound hX (c := body) h)
  | _, .returnVars _ _, _, _, h => chkTupleLC_returnVars_ok h
  | _, .callTuple _ _ body, _, _, h =>
      chkTupleLC_callTuple_ok hX (fun h1 => chkTupleLC_sound hX (c := body) h1) h

end VeritySolidCore.Direct.D15b
