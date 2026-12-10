import VeritySolidCore.Direct.PackedStore
import VeritySolidCore.Direct.CompoundRules

/-!
# Round 9 direct rules: clean-bool scalar writes and `++$.slot` pre-increment

1. `stmtOK_storeBoolClean`: `$.path = v` for a scalar `bool` slot (`StorageLayout.scalar .bool`)
   under the explicit `CleanBoolSlots` precondition (`X.cleanBoolSlots = true`). The via-IR model
   writes `(old & ~0xff) | !!v`, which equals `!!v` whenever `old < 256`.
2. `stmtOK_declIncDecSlot`: `uint256 x = ++$.path;` for a whole-word `uint256` slot: reads `old`,
   checks `old + 1 < 2^256` (reverts with `Panic(0x11)` on overflow), writes `old + 1`, and binds
   `x` to `old + 1`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Clean-bool scalar storage write -/

theorem wordReplace_bool_clean {r v : Nat} (hr : r < 256) (hv : v < 2) :
    wordReplaceBitRange 0 8 r v = v := by
  have hr256 : r < 2 ^ 256 := lt_trans hr (by decide)
  have hv8 : v < 2 ^ 8 := by omega
  rw [wordReplace_lane (by decide) (by decide) hr256 hv8]
  have hd : r / 256 = 0 := Nat.div_eq_of_lt hr
  simp [hd, Nat.mod_one]

theorem write_path_scalar_bool {ctx : Context} {rt : Runtime} {r : Word} {rl : StorageLayout}
    {idxs : List Value} {s : Word} {v : Nat}
    (hres : State.resolveStoragePathSlot rt.state r rl idxs = .ok (s, .scalar .bool))
    (hv : v < 2) :
    (ResolvedLValue.storageSlotPath r rl idxs).write ctx rt (Value.word v) =
      .ok { rt with state := rt.state.storeSlot s v } := by
  have hv256 : v < 2 ^ 256 := lt_trans hv (by decide)
  have hco : Ty.bool.coerceValue? (Value.word v) = some (Value.word v) := by
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  simp [ResolvedLValue.write, Runtime.storeStorageBasePathWithDeepClear,
    storageMaterializedValue_word, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Value.forceAbiLazy, hco, Value.asStorageWord?,
    norm_of_lt hv256, solidcore_simps]

theorem write_path_scalar_bool_nosign {ctx : Context} {rt : Runtime} {r : Word} {rl : StorageLayout}
    {idxs : List Value} {s : Word} {v : Nat}
    (hres : State.resolveStoragePathSlot rt.state r rl idxs = .ok (s, .scalar .bool))
    (hv : v < 2) :
    rt.storeStorageBasePathWithDeepClear ctx (.slot r rl) idxs (Value.word v) false =
      .ok { rt with state := rt.state.storeSlot s v } := by
  have hv256 : v < 2 ^ 256 := lt_trans hv (by decide)
  have hco : Ty.bool.coerceValue? (Value.word v) = some (Value.word v) := by
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  simp [Runtime.storeStorageBasePathWithDeepClear,
    storageMaterializedValue_word, Runtime.derefMemoryValueDeep,
    Runtime.derefMemoryValueWithFuel, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
    hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
    State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
    coerceStorageWordAs, Value.forceAbiLazy, hco, Value.asStorageWord?,
    norm_of_lt hv256, solidcore_simps]

/-- **`$.path = v`** for a scalar `bool` slot under `CleanBoolSlots` (`X.cleanBoolSlots = true`). -/
theorem stmtOK_storeBoolClean {md : Mode} {pv ps : List MStmt} {ev es : MExpr} {cv i : CExpr}
    {lb : LValue} {p : PtrLink} {raw old : String} {bv : Nat} {nr : Bool}
    (hcb : X.cleanBoolSlots = true)
    (hv : ExprOK X S pv ev cv bv nr) (hbv : bv ≤ 1)
    (hs : SlotOK X S ps es (Expr.index lb.toExpr i) p (.scalar .bool))
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) ev = true)
    (hold : old ∉ S.mnames) (heso : exprOnlyEnvAndUnwrittenLocals [old] es = true)
    (hevo : exprOnlyEnvAndUnwrittenLocals [old] ev = true)
    (hsa : S.smallArr = []) :
    StmtOK X S S true false md (pv ++ ps ++ laneTail raw old es ev 0 1 .bool)
      (.assign (.index lb i) cv) := by
  have hpb : PtrPath p.c lb.toExpr := by cases hs.1 with | index hb => exact hb
  intro d0 d rt hR
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hst).trans hev
    have hv1 : v < 2 := pow_mono_lt hvb hbv
    obtain ⟨d3, hx3, hR3⟩ := laneTail_exec (o := 0) (b := 1) (ty := .bool)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hR2 hraw (by decide) (by decide)
      hes hs256 hev2 hv1 hold heso hevo
    have hcur256 : rt.state.loadSlot s < 256 := by
      rw [hR2.storage s hs256]; exact hR2.cleanBool hcb s hs256
    have hrep : wordReplaceBitRange (0 * 8) (1 * 8) (rt.state.loadSlot s) v = v :=
      wordReplace_bool_clean hcur256 hv1
    rw [hrep] at hx3
    refine ⟨_, stmtEvals_assign_slotPath (wantsMemoryRef_index hpb (hR.ptr_base hp)) hce
      (resolveWithRuntime_path rfl hpr) (write_path_scalar_bool hres hv1)
      (write_path_scalar_bool_nosign hres hv1), ?_⟩
    rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]), hx3]
    exact ⟨rfl, hR3.storeSlot_lt256 hs256 (by omega) (fun s' hs' => by rw [hsa] at hs'; cases hs'),
      Shape.refl _ _⟩
  · refine ⟨_, stmtEvals_assign_slotPath_rhs_reverts
      (wantsMemoryRef_index hpb (hR.ptr_base hp)) hrev, ?_⟩
    rw [List.append_assoc, execStmtList_append_revertWithData _ hx1]
    exact hrel

/-! ## `uint256 x = ++$.path;` pre-increment on a whole-word `uint256` slot -/

/-- SolidCore `Expr.incDec .add false (some (.uint 256)) cp` on a whole-word `uint256` slot,
    non-overflowing case. -/
theorem exprEvals_incDec_slot {ctx : Context} {rt : Runtime} {cp : CExpr} {r s : Word}
    {layBase lay : StorageLayout} {idxs : List Value}
    (hpr : PathResolves ctx rt cp r layBase idxs) (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state r layBase idxs = .ok (s, lay))
    (hcur : rt.state.loadSlot s < 2 ^ 256) (hchk : ctx.checked = true)
    (hsum : rt.state.loadSlot s + 1 < 2 ^ 256) :
    ExprEvals ctx rt (Expr.incDec .add false (some (.uint 256)) cp)
      (Value.word (rt.state.loadSlot s + 1))
      { rt with state := rt.state.storeSlot s (rt.state.loadSlot s + 1) } := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  rw [Expr.evalFuel]
  simp [hpr g (by omega), ResolvedLValue.applyIncDecCleanup, read_path_scalar hw hres hcur,
    Value.oneLike?, hchk, binaryApply_add_word hsum, uintCleanup_256 hsum,
    write_path_scalar hw hres hsum hcur, solidcore_simps]

/-- SolidCore `Expr.incDec .add false (some (.uint 256)) cp` on a whole-word `uint256` slot,
    overflowing case (`Panic(0x11)`). -/
theorem exprReverts_incDec_slot_overflow {ctx : Context} {rt : Runtime} {cp : CExpr} {r s : Word}
    {layBase lay : StorageLayout} {idxs : List Value}
    (hpr : PathResolves ctx rt cp r layBase idxs) (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state r layBase idxs = .ok (s, lay))
    (hcur : rt.state.loadSlot s < 2 ^ 256) (hchk : ctx.checked = true)
    (hov : 2 ^ 256 ≤ rt.state.loadSlot s + 1) :
    ExprReverts ctx rt (Expr.incDec .add false (some (.uint 256)) cp) RevertData.overflow := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  rw [Expr.evalFuel]
  simp [hpr g (by omega), ResolvedLValue.applyIncDecCleanup, read_path_scalar hw hres hcur,
    Value.oneLike?, hchk, binaryApply_add_word_overflow hcur (by decide) hov, solidcore_simps]

/-- `Stmt.varDecl` with an effectful initializer (`rt` → `rt'`). -/
theorem stmtEvals_varDecl_some_rt {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {ty : Ty} {x : String} {e : CExpr} {v c : Value}
    (he : ExprEvals ctx rt e v rt') (hc : ty.coerceValue? v = some c) :
    StmtEvals table ctx rt (.varDecl ty x (some e)) (.normal (rt'.declareLocal x c)) :=
  ⟨1, by rw [Stmt.eval]; simp [he.eval, hc, solidcore_simps]⟩

/-- The model tail of `++$.path` into `t2`. -/
def incDecTail (raw t0 t1 t3 t2 : String) (es : MExpr) : List MStmt :=
  [.letVar t0 (.storageArrayElement raw es),
   .letVar t1 (.localVar t0),
   .letVar t3 (.literal 0),
   .ite (.lt (.add (.localVar t1) (.literal 1)) (.localVar t1))
     [.panic .arithmeticOverflow]
     [.assignVar t3 (.add (.localVar t1) (.literal 1))],
   .letVar t2 (.localVar t3),
   .setStorageArrayElement raw es (.localVar t2)]

private theorem declIncDecSlot_cont {md : Mode} {es : MExpr} {cp : CExpr} {r s : Word}
    {layBase lay : StorageLayout} {idxs : List Value} {raw t0 t1 t3 t2 x : String}
    {d0 d1 : DenoteState} {rt : Runtime}
    (hw : WholeWord lay) (hraw : RawField X.fields raw) (hchk : X.ctx.checked = true)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) (hx : x ∉ S.cnames)
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true)
    (hR1 : SRel X S d0 d1 rt) (hes : evalExpr X.oracle X.fields d1 es = some s) (hs256 : s < 2 ^ 256)
    (hpr : PathResolves X.ctx rt cp r layBase idxs)
    (hres : State.resolveStoragePathSlot rt.state r layBase idxs = .ok (s, lay))
    (hcur : rt.state.loadSlot s < 2 ^ 256) (hsum : rt.state.loadSlot s + 1 < 2 ^ 256) :
    let d3 := { d1 with bindings := bindValue (bindValue d1.bindings t0 (rt.state.loadSlot s)) t1 (rt.state.loadSlot s) }
    let d4 := { d3 with bindings := bindValue (bindValue d3.bindings t3 0) t3 (rt.state.loadSlot s + 1) }
    ∃ res, StmtEvals X.table X.ctx rt
        (.varDecl .uint256 x (some (.incDec .add false (some (.uint 256)) cp))) res ∧
      OutRel X (S.addLocal ⟨t2, x, 256, false⟩) d0 [x] true false md rt
        (execStmtList X.oracle X.fields d4
          [.letVar t2 (.localVar t3), .setStorageArrayElement raw es (.localVar t2)]) res := by
  intro d3 d4
  let d5 := { d4 with bindings := bindValue d4.bindings t2 (rt.state.loadSlot s + 1) }
  have hR5 : SRel X S d0 d5 rt := ((((hR1.bind _ ht0).bind _ ht1).bind 0 ht3).bind _ ht3).bind _ ht2
  have hes5 : evalExpr X.oracle X.fields d5 es = some s := by
    have h5 := eval_stable_of_bindings (X := X) hR1.env hR5.env hesF (fun n hn => by
      have ⟨h0, h1, h3, h2⟩ : n ≠ t0 ∧ n ≠ t1 ∧ n ≠ t3 ∧ n ≠ t2 := by simpa using hn
      dsimp only [d5, d4, d3]
      rw [lookupValue_bindValue_ne _ _ h2,
        lookupValue_bindValue_ne _ _ h3,
        lookupValue_bindValue_ne _ _ h3,
        lookupValue_bindValue_ne _ _ h1,
        lookupValue_bindValue_ne _ _ h0])
    exact h5.trans hes
  refine ⟨_, stmtEvals_varDecl_some_rt (exprEvals_incDec_slot hpr hw hres hcur hchk hsum) (by rfl), ?_⟩
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])]
  dsimp only
  rw [execStmtList_singleton, exec_setRaw hraw hes5 (by rw [eval_localVar, lookupValue_bindValue_eq]),
    wordNormalize_eq_of_lt hs256]
  have hR6 := hR5.storeSlot hs256 hsum hcb (fun s' hs' => by rw [hsa] at hs'; cases hs')
  have hlk2 : lookupValue d5.bindings t2 = rt.state.loadSlot s + 1 := lookupValue_bindValue_eq _ _ _
  have hdecl := hR6.declare (Value.word (rt.state.loadSlot s + 1)) hx
  exact ⟨rfl, hdecl.addLocal
    (by rw [lookup_declareLocal, LocalLink.val]; simp [hlk2])
    (by rw [hlk2]; exact hsum), shape_declareLocal _ hR1.frames⟩

/-- `uint256 x = ++$.path;` on a whole-word `uint256` slot. -/
theorem stmtOK_declIncDecSlot {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr}
    {p : PtrLink} {raw t0 t1 t3 t2 x : String} {lay : StorageLayout}
    (hw : WholeWord lay) (hs : SlotOK X S ps es cp p lay) (hraw : RawField X.fields raw)
    (hchk : X.ctx.checked = true) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hx : x ∉ S.cnames)
    (ht0 : t0 ∉ S.mnames) (ht1 : t1 ∉ S.mnames) (ht3 : t3 ∉ S.mnames) (ht2 : t2 ∉ S.mnames)
    (hne13 : t1 ≠ t3) (hesF : exprOnlyEnvAndUnwrittenLocals [t0, t1, t3, t2] es = true) :
    StmtOK X S (S.addLocal ⟨t2, x, 256, false⟩) true false md
      (ps ++ incDecTail raw t0 t1 t3 t2 es)
      (.varDecl .uint256 x (some (.incDec .add false (some (.uint 256)) cp))) := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hcur : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR1.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have hread := eval_raw hraw hR1 hes hs256
  let d3 := { d1 with bindings := bindValue (bindValue d1.bindings t0 (rt.state.loadSlot s)) t1 (rt.state.loadSlot s) }
  have hR3 : SRel X S d0 d3 rt := (hR1.bind _ ht0).bind _ ht1
  have ht1f : exprOnlyEnvAndUnwrittenLocals [t3] (.localVar t1) = true := by
    simp [exprOnlyEnvAndUnwrittenLocals, hne13]
  have h1f : exprOnlyEnvAndUnwrittenLocals [t3] (.literal 1) = true := rfl
  have ht1e : evalExpr X.oracle X.fields d3 (.localVar t1) = some (rt.state.loadSlot s) := by
    rw [eval_localVar, lookupValue_bindValue_eq]
  have h1e : evalExpr X.oracle X.fields d3 (.literal 1) = some 1 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have htail := checkedAddTail_exec (t := t3) hR3 ht1f h1f ht1e h1e hcur (by decide)
  rw [declsOf, execStmtList_append_continue _ hx1, incDecTail, execStmtList_cons,
    exec_letVar hread]
  dsimp only
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])]
  dsimp only
  change ∃ r, _ ∧ OutRel X _ d0 [x] true false md rt
    (execStmtList X.oracle X.fields d3 (checkedAddTail t3 (.localVar t1) (.literal 1) ++
      [.letVar t2 (.localVar t3), .setStorageArrayElement raw es (.localVar t2)])) r
  rw [Proofs.ControlFlow.execStmtList_append, htail]
  by_cases hov : 2 ^ 256 ≤ rt.state.loadSlot s + 1
  · rw [if_pos hov]
    exact ⟨_, stmtEvals_varDecl_reverts (exprReverts_incDec_slot_overflow hpr hw hres hcur hchk hov),
      revertAgrees_panic X.P (by decide)⟩
  · rw [if_neg hov]
    exact declIncDecSlot_cont hw hraw hchk hcb hsa hx ht0 ht1 ht3 ht2 hesF hR1 hes hs256 hpr hres
      hcur (Nat.lt_of_not_le hov)

/-- Recognise the 6-statement `incDecTail` model slice. -/
def unIncDecTail : List MStmt → Option (String × String × String × String × String × MExpr)
  | [.letVar t0 (.storageArrayElement raw es),
     .letVar t1 (.localVar t0'),
     .letVar t3 (.literal 0),
     .ite (.lt (.add (.localVar t1') (.literal 1)) (.localVar t1''))
       [.panic .arithmeticOverflow]
       [.assignVar t3' (.add (.localVar t1''') (.literal 1))],
     .letVar t2 (.localVar t3''),
     .setStorageArrayElement raw' es' (.localVar t2')] =>
      if t0' == t0 && t1' == t1 && t1'' == t1 && t1''' == t1 &&
         t3' == t3 && t3'' == t3 && raw' == raw && t2' == t2 && MV.mexprEq es es' then
        some (raw, t0, t1, t3, t2, es)
      else none
  | _ => none

theorem unIncDecTail_eq {ms : List MStmt} {raw t0 t1 t3 t2 : String} {es : MExpr}
    (h : unIncDecTail ms = some (raw, t0, t1, t3, t2, es)) :
    ms = incDecTail raw t0 t1 t3 t2 es := by
  unfold unIncDecTail at h
  split at h
  · split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hes⟩ := heq
      rw [MV.mexprEq_sound hes]; rfl
    · cases h
  · cases h

/-- Recognise SolidCore `Expr.incDec .add false (some (.uint 256)) cp`. -/
def incDecAdd1Target? : CExpr → Option CExpr
  | .incDec .add false (some (.uint 256)) cp => some cp
  | _ => none

theorem incDecAdd1Target?_eq {ce cp : CExpr} (h : incDecAdd1Target? ce = some cp) :
    ce = .incDec .add false (some (.uint 256)) cp := by
  unfold incDecAdd1Target? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

end VeritySolidCore.Direct
