-- Generic library content. See README.md, section W1.
import VeritySolidCore.Direct.Round9Rules
import VeritySolidCore.Direct.ArithRules2
import VscExt.Public

/-!
# W1 — `++` / `--` of a whole-word storage `uint256`, every statement form (`VscExt.IncDec`)

The importer lowers `++$.p` / `--$.p` / `$.p++` / `$.p--` on a whole-word `uint256` storage
location (a top-level slot, or a full-slot member reached through a storage pointer) to the model
slice `incDecSlice k raw t0 t1 t3 t2 es`:

  `t0 := raw[es]; t1 := t0; <checked t3 := t1 ± 1, Panic(0x11)>; t2 := t3; raw[es] := t2`

and the expression's value is `t2` (prefix) or `t1` (postfix). SolidCore keeps one expression
`Expr.incDec op post (some (uint 256)) cp`, which reverts with `Panic(0x11)` on overflow
(increment) or underflow (decrement).

* `incDecK_core`: the joint step shared by every form;
* `stmtOK_declIncDecK`: `uint256 x = ±±$.p;` (declaration form);
* `stmtOK_assignIncDecK`: `x = ±±$.p;` for an existing word local `x`, the model copying the result
  through a temporary and binding (`letVar`/`assignVar`) the linked model name;
* `stmtOKStep_*` + `stmtOKStep_to_AE`: the byte-level (environment-relative) lift. `incDec` is not
  in `stateEnvSafeCStmtE`, so the generic `mutPure` lift of the byte-level checker cannot carry these
  statements; the lift here uses the step SolidCore actually takes (one `storeSlot`).
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## The operation -/

/-- Increment (`++`) or decrement (`--`). -/
inductive IncDecK where
  | inc
  | dec
  deriving Repr, DecidableEq

/-- SolidCore's operator. -/
def IncDecK.op : IncDecK → BinaryOp
  | .inc => .add
  | .dec => .sub

/-- The new value. -/
def IncDecK.next : IncDecK → Nat → Nat
  | .inc, o => o + 1
  | .dec, o => o - 1

/-- The checked step succeeds on a `uint256` value. -/
def IncDecK.ok : IncDecK → Nat → Bool
  | .inc, o => decide (o + 1 < 2 ^ 256)
  | .dec, o => decide (1 ≤ o)

/-- The model's checked step (`checkedAdd 256` / `checkedSub` of the importer). -/
def IncDecK.mTail : IncDecK → String → String → List MStmt
  | .inc, t3, t1 => checkedAddTail t3 (.localVar t1) (.literal 1)
  | .dec, t3, t1 => checkedSubTail t3 (.localVar t1) (.literal 1)

/-- The model slice of a whole-word storage `++`/`--`. -/
def incDecSlice (k : IncDecK) (raw t0 t1 t3 t2 : String) (es : MExpr) : List MStmt :=
  [.letVar t0 (.storageArrayElement raw es), .letVar t1 (.localVar t0)] ++ k.mTail t3 t1 ++
    [.letVar t2 (.localVar t3), .setStorageArrayElement raw es (.localVar t2)]

/-- The prefix increment is the library's `incDecTail` (`Round9Rules`). -/
theorem incDecSlice_inc (raw t0 t1 t3 t2 : String) (es : MExpr) :
    incDecSlice .inc raw t0 t1 t3 t2 es = incDecTail raw t0 t1 t3 t2 es := rfl

/-- The model binding holding the expression's value: the new value (prefix) or the old (postfix). -/
def incDecRes (post : Bool) (t1 t2 : String) : String := if post then t1 else t2

/-- SolidCore's expression. -/
def incDecC (k : IncDecK) (post : Bool) (cp : CExpr) : CExpr :=
  .incDec k.op post (some (.uint 256)) cp

theorem IncDecK.next_lt {k : IncDecK} {o : Nat} (ho : o < 2 ^ 256) (hok : k.ok o = true) :
    k.next o < 2 ^ 256 := by
  cases k <;> simp only [IncDecK.ok, IncDecK.next, decide_eq_true_eq] at hok ⊢ <;> omega

theorem IncDecK.apply_ok {checked : Bool} {k : IncDecK} {o : Nat} (ho : o < 2 ^ 256)
    (hok : k.ok o = true) :
    BinaryOp.apply checked k.op (Value.word o) (Value.word 1) = .ok (Value.word (k.next o)) := by
  cases k
  · simp only [IncDecK.ok, decide_eq_true_eq] at hok; exact binaryApply_add_word hok
  · simp only [IncDecK.ok, decide_eq_true_eq] at hok; exact binaryApply_sub_word ho hok

theorem IncDecK.apply_fail {k : IncDecK} {o : Nat} (ho : o < 2 ^ 256) (hf : k.ok o = false) :
    BinaryOp.apply true k.op (Value.word o) (Value.word 1) = .error RevertData.overflow := by
  cases k
  · simp only [IncDecK.ok, decide_eq_false_iff_not, Nat.not_lt] at hf
    exact binaryApply_add_word_overflow ho (by decide) hf
  · simp only [IncDecK.ok, decide_eq_false_iff_not, Nat.not_le] at hf
    exact binaryApply_sub_word_underflow ho (by decide) hf

/-! ## SolidCore side -/

/-- `±±$.p` / `$.p±±` on a whole-word slot, success. -/
theorem exprEvals_incDecK {ctx : Context} {rt : Runtime} {cp : CExpr} {r s : Word}
    {layBase lay : StorageLayout} {idxs : List Value} (k : IncDecK) (post : Bool)
    (hpr : PathResolves ctx rt cp r layBase idxs) (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state r layBase idxs = .ok (s, lay))
    (hcur : rt.state.loadSlot s < 2 ^ 256) (hok : k.ok (rt.state.loadSlot s) = true) :
    ExprEvals ctx rt (incDecC k post cp)
      (Value.word (if post then rt.state.loadSlot s else k.next (rt.state.loadSlot s)))
      { rt with state := rt.state.storeSlot s (k.next (rt.state.loadSlot s)) } := by
  have hn := IncDecK.next_lt hcur hok
  intro f hf
  simp only [incDecC] at hf ⊢
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf; omega⟩
  simp only [Expr.orderFuel] at hf
  rw [Expr.evalFuel]
  cases post <;>
  simp [hpr g (by omega), ResolvedLValue.applyIncDecCleanup, read_path_scalar hw hres hcur,
    Value.oneLike?, IncDecK.apply_ok hcur hok, uintCleanup_256 hn, write_path_scalar hw hres hn hcur,
    solidcore_simps]

/-- `±±$.p` / `$.p±±` on a whole-word slot, overflow / underflow (`Panic(0x11)`). -/
theorem exprReverts_incDecK {ctx : Context} {rt : Runtime} {cp : CExpr} {r s : Word}
    {layBase lay : StorageLayout} {idxs : List Value} (k : IncDecK) (post : Bool)
    (hpr : PathResolves ctx rt cp r layBase idxs) (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state r layBase idxs = .ok (s, lay))
    (hcur : rt.state.loadSlot s < 2 ^ 256) (hchk : ctx.checked = true)
    (hf : k.ok (rt.state.loadSlot s) = false) :
    ExprReverts ctx rt (incDecC k post cp) RevertData.overflow := by
  intro f hf'
  simp only [incDecC] at hf' ⊢
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf'; omega⟩
  simp only [Expr.orderFuel] at hf'
  rw [Expr.evalFuel]
  simp [hpr g (by omega), ResolvedLValue.applyIncDecCleanup, read_path_scalar hw hres hcur,
    Value.oneLike?, hchk, IncDecK.apply_fail hcur hf, solidcore_simps]

/-! ## Model side -/

/-- The model's checked step. -/
theorem IncDecK.mTail_exec {d0 d : DenoteState} {rt : Runtime} {t1 t3 : String} {o : Nat}
    (k : IncDecK) (hR : SRel X S d0 d rt) (hne : t1 ≠ t3)
    (hv : evalExpr X.oracle X.fields d (.localVar t1) = some o) (ho : o < 2 ^ 256) :
    execStmtList X.oracle X.fields d (k.mTail t3 t1) =
      if k.ok o = true then
        .continue { d with bindings := bindValue (bindValue d.bindings t3 0) t3 (k.next o) }
      else .revertWithData (panicBytes 0x11) := by
  have ht1f : exprOnlyEnvAndUnwrittenLocals [t3] (.localVar t1) = true := by
    simp [exprOnlyEnvAndUnwrittenLocals, hne]
  have h1f : exprOnlyEnvAndUnwrittenLocals [t3] (.literal 1) = true := rfl
  have h1e : evalExpr X.oracle X.fields d (.literal 1) = some 1 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  cases k
  · rw [IncDecK.mTail, checkedAddTail_exec hR ht1f h1f hv h1e ho (by decide),
      show IncDecK.inc.ok o = decide (o + 1 < 2 ^ 256) from rfl, show IncDecK.inc.next o = o + 1 from rfl]
    by_cases h : o + 1 < 2 ^ 256
    · rw [if_neg (Nat.not_le.mpr h), if_pos (decide_eq_true h)]
    · rw [if_pos (Nat.le_of_not_lt h), if_neg (fun hh => h (of_decide_eq_true hh))]
  · rw [IncDecK.mTail, checkedSubTail_exec hR ht1f h1f hv h1e ho,
      show IncDecK.dec.ok o = decide (1 ≤ o) from rfl, show IncDecK.dec.next o = o - 1 from rfl]
    by_cases h : 1 ≤ o
    · rw [if_neg (Nat.not_lt.mpr h), if_pos (decide_eq_true h)]
    · rw [if_pos (Nat.lt_of_not_le h), if_neg (fun hh => h (of_decide_eq_true hh))]

/-- After the checked step: copy into `t2` and write the slot. -/
theorem incDecK_okTail {es : MExpr} {raw t0 t1 t3 t2 : String} {s n o : Nat}
    {d0 d1 : DenoteState} {rt : Runtime} (hraw : RawField X.fields raw)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    (hR1 : SRel X S d0 d1 rt) (hes : evalExpr X.oracle X.fields d1 es = some s)
    (hs256 : s < 2 ^ 256) (hn : n < 2 ^ 256) :
    let d4 : DenoteState := { d1 with bindings := bindValue (bindValue (bindValue (bindValue d1.bindings t0 o) t1 o) t3 0) t3 n }
    let d5 : DenoteState := { d4 with bindings := bindValue d4.bindings t2 n }
    execStmtList X.oracle X.fields d4
        [.letVar t2 (.localVar t3), .setStorageArrayElement raw es (.localVar t2)] =
      .continue { d5 with world := d5.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat n) } ∧
    SRel X S d0 { d5 with world := d5.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat n) }
      { rt with state := rt.state.storeSlot s n } := by
  intro d4 d5
  have hR5 : SRel X S d0 d5 rt :=
    ((((hR1.bind o ht0).bind o ht1).bind 0 ht3).bind n ht3).bind n ht2
  have hes5 : evalExpr X.oracle X.fields d5 es = some s := by
    have h5 := eval_stable_of_bindings (X := X) hR1.env hR5.env hesF (fun m hm => by
      have ⟨h0, h1, h3, h2⟩ : m ≠ t0 ∧ m ≠ t1 ∧ m ≠ t3 ∧ m ≠ t2 := by simpa using hm
      dsimp only [d5, d4]
      rw [lookupValue_bindValue_ne _ _ h2, lookupValue_bindValue_ne _ _ h3,
        lookupValue_bindValue_ne _ _ h3, lookupValue_bindValue_ne _ _ h1,
        lookupValue_bindValue_ne _ _ h0])
    exact h5.trans hes
  refine ⟨?_, hR5.storeSlot hs256 hn hcb (fun s' hs' => by rw [hsa] at hs'; cases hs')⟩
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])]
  dsimp only
  rw [execStmtList_singleton, exec_setRaw hraw hes5 (by rw [eval_localVar, lookupValue_bindValue_eq]),
    wordNormalize_eq_of_lt hs256]

/-! ## The joint step -/

/-- **Joint step of every form.** Either both sides revert with `Panic(0x11)`, or the model
    continues related to SolidCore's state after the same whole-word write, and the result
    binding (`incDecRes`) holds SolidCore's value. -/
theorem incDecK_core {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 : String} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    (∃ d' s, execStmtList X.oracle X.fields d (ps ++ incDecSlice k raw t0 t1 t3 t2 es) = .continue d' ∧
      SRel X S d0 d' { rt with state := rt.state.storeSlot s (k.next (rt.state.loadSlot s)) } ∧
      ExprEvals X.ctx rt (incDecC k post cp)
        (Value.word (lookupValue d'.bindings (incDecRes post t1 t2)))
        { rt with state := rt.state.storeSlot s (k.next (rt.state.loadSlot s)) } ∧
      lookupValue d'.bindings (incDecRes post t1 t2) < 2 ^ 256) ∨
    (execStmtList X.oracle X.fields d (ps ++ incDecSlice k raw t0 t1 t3 t2 es) =
        .revertWithData (panicBytes 0x11) ∧
      ExprReverts X.ctx rt (incDecC k post cp) RevertData.overflow) := by
  obtain ⟨d1, s, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hcur : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR1.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have hread := eval_raw hraw hR1 hes hs256
  have hR3 := (hR1.bind (rt.state.loadSlot s) ht0).bind (rt.state.loadSlot s) ht1
  have hmt := IncDecK.mTail_exec k hR3 hne13 (by rw [eval_localVar, lookupValue_bindValue_eq]) hcur
  rw [execStmtList_append_continue _ hx1]
  simp only [incDecSlice, List.append_assoc, List.cons_append, List.nil_append]
  rw [execStmtList_cons, exec_letVar hread]; dsimp only
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])]; dsimp only
  rw [Proofs.ControlFlow.execStmtList_append, hmt]
  by_cases hok : k.ok (rt.state.loadSlot s) = true
  · rw [if_pos hok]; dsimp only
    have hn := IncDecK.next_lt hcur hok
    obtain ⟨hx, hR'⟩ := incDecK_okTail (o := rt.state.loadSlot s) hraw hcb hsa ht0 ht1 ht3 ht2 hesF
      hR1 hes hs256 hn
    have hce := exprEvals_incDecK (ctx := X.ctx) k post hpr hw hres hcur hok
    refine Or.inl ⟨_, s, hx, hR', ?_⟩
    cases post
    · simp only [incDecRes, Bool.false_eq_true, ↓reduceIte] at hce ⊢
      rw [lookupValue_bindValue_eq]; exact ⟨hce, hn⟩
    · simp only [incDecRes, ↓reduceIte] at hce ⊢
      have h12 := hne12 rfl
      rw [lookupValue_bindValue_ne _ _ h12, lookupValue_bindValue_ne _ _ hne13,
        lookupValue_bindValue_ne _ _ hne13, lookupValue_bindValue_eq]
      exact ⟨hce, hcur⟩
  · rw [if_neg hok]
    exact Or.inr ⟨rfl, exprReverts_incDecK k post hpr hw hres hcur hchk (by simpa using hok)⟩

/-! ## Statement forms (direct judgment, with SolidCore's step) -/

/-- What a statement's SolidCore run does to the state and to non-alias locals, on normal exit
    (and that it never returns). -/
def RunStep (rt : Runtime) (r : Result) : Prop :=
  (∀ rt', r = .normal rt' → (StorageMap.WF rt.state.storage → StateEnvStep rt.state rt'.state) ∧
    ∀ noAlias : List String, NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals →
      NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals) ∧
  (∀ rt' vs, r ≠ .returned rt' vs)

/-- **`uint256 x = ±±$.p;` / `uint256 x = $.p±±;`** (declaration form): `x` is linked to the
    result binding. -/
theorem runOK_declIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 x : String} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true) (hx : x ∉ S.cnames)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∃ r, StmtEvals X.table X.ctx rt (.varDecl .uint256 x (some (incDecC k post cp))) r ∧
      OutRel X (S.addLocal ⟨incDecRes post t1 t2, x, 256, false⟩) d0 [x] true false md rt
        (execStmtList X.oracle X.fields d (ps ++ incDecSlice k raw t0 t1 t3 t2 es)) r ∧
      RunStep rt r := by
  rcases incDecK_core k post hw hs hraw hchk hcb hsa ht0 ht1 ht3 ht2 hne13 hne12 hesF hR with
    ⟨d', s, hx', hR', hce, hlt⟩ | ⟨hx', hrev⟩
  · refine ⟨_, stmtEvals_varDecl_some_rt hce (by rfl), ?_, ?_⟩
    · rw [hx']
      exact ⟨rfl, (hR'.declare _ hx).addLocal (by rw [lookup_declareLocal]; simp [LocalLink.val]) hlt,
        shape_declareLocal (rt := { rt with state := rt.state.storeSlot s (k.next (rt.state.loadSlot s)) })
          _ hR.frames⟩
    · unfold RunStep
      refine ⟨fun rt' h => ?_, fun _ _ h => by cases h⟩
      cases h
      exact ⟨fun hWF => stateEnvStep_storeSlot hWF _ _, fun _ hna => noAlias_declareWord_pub hna⟩
  · refine ⟨_, stmtEvals_varDecl_reverts hrev, ?_, ?_⟩
    · rw [hx']; exact revertAgrees_panic X.P (by decide)
    · unfold RunStep; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- **`x = ±±$.p;` / `x = $.p±±;`** (assignment form) for a word local `x`: the model copies the
    result into `u` and binds the linked model name `m` (`letVar` or `assignVar`). -/
theorem runOK_assignIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 x m u : String} {sb : MStmt} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    (hsb : MBinds sb m (.localVar u)) (hxw : S.holdsWord x = true)
    (hm : m ∉ (S.dropC x).mnames) (hu : u ∉ S.mnames)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∃ r, StmtEvals X.table X.ctx rt (.assign (.var x) (incDecC k post cp)) r ∧
      OutRel X ((S.dropC x).addLocal ⟨m, x, 256, false⟩) d0 [] true false md rt
        (execStmtList X.oracle X.fields d
          (ps ++ incDecSlice k raw t0 t1 t3 t2 es ++ [.letVar u (.localVar (incDecRes post t1 t2)), sb])) r ∧
      RunStep rt r := by
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hxw
  have hce_var : ∀ y, incDecC k post cp ≠ Expr.var y := by intro y h; cases h
  have hce_stor : ∀ a n i, incDecC k post cp ≠ Expr.storageRead a n i := by intro a n i h; cases h
  rcases incDecK_core k post hw hs hraw hchk hcb hsa ht0 ht1 ht3 ht2 hne13 hne12 hesF hR with
    ⟨d', s, hx', hR', hce, hlt⟩ | ⟨hx', hrev⟩
  · obtain ⟨w1, hw1⟩ := hR'.word_of_holds hxw
    obtain ⟨L', hL, hxL, hlk⟩ :=
      localEnv_assign (v := Value.word (lookupValue d'.bindings (incDecRes post t1 t2))) hw1
    have hw0' : rt.lookupLocal? x = some (Value.word w0) := hw0
    refine ⟨_, stmtEvals_assign hce_var hce_stor
      (by simp [LValue.wantsMemoryRefRhs, lookupMemoryRef_word hw0']) hce
      (resolve_var (lookupStorageBase_word hw1) hw1) (write_local_word hw1 hL), ?_, ?_⟩
    · rw [execStmtList_append_continue _ hx', execStmtList_cons, exec_letVar (eval_localVar _)]
      dsimp only
      rw [execStmtList_singleton, hsb.exec (by rw [eval_localVar, lookupValue_bindValue_eq])]
      exact ⟨rfl, assignBind_cont (hR'.bind _ hu) hm hL hxL hlk hlt, Shape.assign hL⟩
    · unfold RunStep
      refine ⟨fun rt' h => ?_, fun _ _ h => by cases h⟩
      cases h
      exact ⟨fun hWF => stateEnvStep_storeSlot hWF _ _, fun _ hna => noAlias_assignWord_pub hna hL⟩
  · refine ⟨_, stmtEvals_assign_local_reverts hce_var hce_stor hw0 hrev, ?_, ?_⟩
    · rw [execStmtList_append_revertWithData _ hx']; exact revertAgrees_panic X.P (by decide)
    · unfold RunStep; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-! ## Direct judgments (`StmtOK`) -/

theorem stmtOK_declIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 x : String} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true) (hx : x ∉ S.cnames) :
    StmtOK X S (S.addLocal ⟨incDecRes post t1 t2, x, 256, false⟩) true false md
      (ps ++ incDecSlice k raw t0 t1 t3 t2 es) (.varDecl .uint256 x (some (incDecC k post cp))) := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, _⟩ := runOK_declIncDecK (md := md) k post hw hs hraw hchk hcb hsa ht0 ht1 ht3 ht2
    hne13 hne12 hesF hx hR
  exact ⟨r, hev, ho⟩

theorem stmtOK_assignIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 x m u : String} {sb : MStmt} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    (hsb : MBinds sb m (.localVar u)) (hxw : S.holdsWord x = true)
    (hm : m ∉ (S.dropC x).mnames) (hu : u ∉ S.mnames) :
    StmtOK X S ((S.dropC x).addLocal ⟨m, x, 256, false⟩) true false md
      (ps ++ incDecSlice k raw t0 t1 t3 t2 es ++ [.letVar u (.localVar (incDecRes post t1 t2)), sb])
      (.assign (.var x) (incDecC k post cp)) := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, _⟩ := runOK_assignIncDecK (md := md) k post hw hs hraw hchk hcb hsa ht0 ht1 ht3
    ht2 hne13 hne12 hesF hsb hxw hm hu hR
  exact ⟨r, hev, ho⟩

/-! ## Byte-level lift -/

/-- A direct joint step together with SolidCore's state step: the premise of the byte-level lift. -/
def StmtOKStep (X : DCtx) (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt)
    (cs : CStmt) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt → ∃ r, StmtEvals X.table X.ctx rt cs r ∧
    OutRel X S' d0 (declsOf cs) ft rv md rt (execStmtList X.oracle X.fields d ms) r ∧ RunStep rt r

/-- **Byte-level lift** of a `StmtOKStep` whose model side is `mutSafeMStmts` and leaves the
    self-address variables `sv` unwritten, for any tracked non-alias set. -/
theorem stmtOKStep_to_AE {A : Adv} {gas cap : Nat} {ans : Answerer} {noAlias sv : List String}
    {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOKStep X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hfrSV : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms) :
    StmtOKAE X A gas ans true cap cap noAlias sv S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, hN, hRet⟩ := h d0 d rt hR.base.srel
  refine ⟨r, stmtEvals_to_A ans hev, ⟨ho, fun _ => ?_⟩, fun _ => ?_⟩ <;>
  cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;> rw [hxm] at ho <;>
    try exact trivial
  all_goals first
    | (rename_i _ _ vs; exact absurd rfl (hRet _ vs))
    | skip
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    have hst := (hN rt' rfl).1 hR.base.wf
    exact ⟨ho.2.1, hst.1, worldRel_of_stateEnvStep hR.base.wr hR.base.srel.storage ho.2.1.storage hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.base.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.base.adv, hg.trans hR.base.gasEq, hcoh, hfmp ▸ hR.base.fmp⟩
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hm hR.base.coh hxm
    exact ⟨fun v hv => by
        rw [execStmtList_preserves_unwritten_binding (hfrSV v hv) hxm,
          ho.2.1.env.this.trans hR.base.srel.env.this.symm]
        exact hR.svOK v hv,
      (hN rt' rfl).2 noAlias hR.naOK, fun a => by rw [hc]; exact hR.code256 a⟩

theorem stmtOKStep_declIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t0 t1 t3 t2 x : String} {lay : StorageLayout} (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true) (hx : x ∉ S.cnames) :
    StmtOKStep X S (S.addLocal ⟨incDecRes post t1 t2, x, 256, false⟩) true false md
      (ps ++ incDecSlice k raw t0 t1 t3 t2 es) (.varDecl .uint256 x (some (incDecC k post cp))) :=
  fun _ _ _ hR => runOK_declIncDecK k post hw hs hraw hchk hcb hsa ht0 ht1 ht3 ht2 hne13 hne12 hesF hx hR

theorem stmtOKStep_assignIncDecK {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr}
    {p : PtrLink} {raw t0 t1 t3 t2 x m u : String} {sb : MStmt} {lay : StorageLayout}
    (k : IncDecK) (post : Bool)
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hne12 : post = true → t1 ≠ t2)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    (hsb : MBinds sb m (.localVar u)) (hxw : S.holdsWord x = true)
    (hm : m ∉ (S.dropC x).mnames) (hu : u ∉ S.mnames) :
    StmtOKStep X S ((S.dropC x).addLocal ⟨m, x, 256, false⟩) true false md
      (ps ++ incDecSlice k raw t0 t1 t3 t2 es ++ [.letVar u (.localVar (incDecRes post t1 t2)), sb])
      (.assign (.var x) (incDecC k post cp)) :=
  fun _ _ _ hR => runOK_assignIncDecK k post hw hs hraw hchk hcb hsa ht0 ht1 ht3 ht2 hne13 hne12 hesF
    hsb hxw hm hu hR

end VeritySolidCore.Direct.Ext
