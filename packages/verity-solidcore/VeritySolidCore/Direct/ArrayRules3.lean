import VeritySolidCore.Direct.ArrayRules2
import VeritySolidCore.Direct.Round9Rules

/-!
# Dynamic storage array element read/write & tail recognizers (`ArrayRules3`)

* `stmtOK_declArrayElemFB32`: `bytes32 x = arr[i];` with `Panic(0x32)` bounds check.
* `stmtOK_storeArrayElemFB32`: `arr[i] = v;` (`bytes32`) with `Panic(0x32)` bounds check.
* Decidable tail recognizers (`unArrayPushTail`, `unArrayPopTail`, `unArrayElemReadTail`,
  `unArrayElemStoreTail`) and their `_eq` lemmas.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Shared SolidCore dynamic-array indexing helpers -/

theorem resolvePathSlot_append {st : State} :
    ∀ {idxs more : List Value} {s0 s1 : Word} {l0 l1 : StorageLayout},
      State.resolveStoragePathSlot st s0 l0 idxs = Except.ok (s1, l1) →
      State.resolveStoragePathSlot st s0 l0 (idxs ++ more) =
        State.resolveStoragePathSlot st s1 l1 more
  | [], _, _, _, _, _, h => by cases h; rfl
  | k :: rest, more, s0, s1, l0, l1, h => by
      cases l0 with
      | mapping kt vl =>
          simp only [List.cons_append, State.resolveStoragePathSlot] at h ⊢
          cases h1 : mappingStorageSlotForKey s0 kt k <;> simp_all [bind, Except.bind]
          exact resolvePathSlot_append h
      | dynamicArray el =>
          simp only [List.cons_append, State.resolveStoragePathSlot] at h ⊢
          cases h1 : k.expectWord <;> simp_all [bind, Except.bind]
          split at h <;> try cases h
          rename_i hne; simp only [hne, ↓reduceIte]
          cases h2 : dynamicArrayLayoutStorageSlotAndLayout? s0 _ el <;> simp_all [bind, Except.bind]
          exact resolvePathSlot_append h
      | fixedArray sz el =>
          simp only [List.cons_append, State.resolveStoragePathSlot] at h ⊢
          cases h1 : k.expectWord <;> simp_all [bind, Except.bind]
          split at h <;> try cases h
          rename_i hne; simp only [hne, ↓reduceIte]
          cases h2 : fixedArrayLayoutStorageSlotAndLayout? s0 _ el <;> simp_all [bind, Except.bind]
          exact resolvePathSlot_append h
      | struct ls =>
          simp only [List.cons_append, State.resolveStoragePathSlot] at h ⊢
          cases h1 : k.expectWord <;> simp_all [bind, Except.bind]
          cases h2 : structFieldStorageSlot? s0 ls (SolidCore.Solidity.Shared.norm _) <;> simp_all [bind, Except.bind]
          exact resolvePathSlot_append h
      | bytes | string =>
          simp only [List.cons_append, State.resolveStoragePathSlot] at h ⊢
          cases h1 : k.expectWord <;> simp_all [bind, Except.bind]
          cases h2 : State.storageBytesElementSlotAndOffset st s0 _ <;> simp_all [bind, Except.bind]
          exact resolvePathSlot_append h
      | scalar _ | packedScalar _ _ _ _ => simp [State.resolveStoragePathSlot] at h

theorem resolve_dynArray_fb32_ok {st : State} {baseSlot s idx : Nat}
    {baseLay : StorageLayout} {idxs : List Value}
    (hres : State.resolveStoragePathSlot st baseSlot baseLay idxs =
      Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hlen : st.loadSlot s < 2 ^ 256) (hidx : idx < 2 ^ 256) (hlt : idx < st.loadSlot s) :
    State.resolveStoragePathSlot st baseSlot baseLay (idxs ++ [Value.word idx]) =
      Except.ok (dynamicArrayStorageSlot s idx, .scalar (.fixedBytes 32)) := by
  have hge : ¬ (st.loadSlot s ≤ idx) := Nat.not_le.mpr hlt
  rw [resolvePathSlot_append hres]
  simp [State.resolveStoragePathSlot, Value.expectWord, norm_of_lt hlen, norm_of_lt hidx,
    hge, dynArray_layout_fb32, bind, Except.bind]

theorem resolve_dynArray_fb32_oob {st : State} {baseSlot s idx : Nat}
    {baseLay : StorageLayout} {idxs : List Value}
    (hres : State.resolveStoragePathSlot st baseSlot baseLay idxs =
      Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hlen : st.loadSlot s < 2 ^ 256) (hidx : idx < 2 ^ 256) (hge : st.loadSlot s ≤ idx) :
    State.resolveStoragePathSlot st baseSlot baseLay (idxs ++ [Value.word idx]) =
      Except.error RevertData.indexOutOfBounds := by
  rw [resolvePathSlot_append hres]
  simp [State.resolveStoragePathSlot, Value.expectWord, norm_of_lt hlen, norm_of_lt hidx,
    hge, bind, Except.bind]

theorem load_fb32_at {st : State} {s : Nat} (hlt : st.loadSlot s < 2 ^ 256) :
    State.loadStorageLayoutAt st s (.scalar (.fixedBytes 32)) =
      Except.ok (Value.fixedBytes 32 (st.loadSlot s)) := by
  simp [State.loadStorageLayoutAt, State.loadStorageLayoutAtFuel, StorageLayout.clearDepth,
    loadStorageWordAs, Ty.storageValueFromWord?, Ty.coerceValue?, fixedBytesCast32_word hlt,
    Value.forceAbiLazy, norm_of_lt hlt, solidcore_simps]
  exact hlt

/-! ## 1. `bytes32 x = arr[idx];` (`stmtOK_declArrayElemFB32`) -/

/-- The model tail of `bytes32 x = arr[idx];` (`8` statements). -/
def arrayElemReadTail (raw tIdx tLen tBase tSlot tVal m : String) (es eIdx : MExpr) : List MStmt :=
  [.letVar tIdx eIdx,
   .letVar tLen (.storageArrayElement raw es),
   .ite (.lt (.localVar tIdx) (.localVar tLen)) [] [.panicCode (.literal 50)],
   .mstore (.literal 0) es,
   .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
   .letVar tSlot (.add (.localVar tBase) (.localVar tIdx)),
   .letVar tVal (.storageArrayElement raw (.localVar tSlot)),
   .letVar m (.localVar tVal)]

theorem exec_arrayElemRead_oob {d : DenoteState} {raw tIdx tLen tBase tSlot tVal m : String}
    {es eIdx : MExpr} {s idx : Nat} (hraw : RawField X.fields raw)
    (heIdx : Denote.evalExpr X.oracle X.fields d eIdx = some idx)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s)
    (hs : s < 2 ^ 256)
    (hest : exprOnlyEnvAndUnwrittenLocals [tIdx] es = true)
    (htne : tIdx ≠ tLen) (hge : (d.world.storageWords (.slot s)).val ≤ idx) :
    execStmtList X.oracle X.fields d (arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es eIdx) =
      .revertWithData (panicBytes 50) := by
  set d1 := { d with bindings := bindValue d.bindings tIdx idx }
  have hes1 : Denote.evalExpr X.oracle X.fields d1 es = some s := by
    exact (evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (d1 := d) (d2 := d1) (writtenVars := [tIdx])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
      (fun v hv => by
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          List.contains_nil, and_true] at hv
        exact lookupValue_bindValue_ne _ _ hv) es hest).trans hes
  set d2 := { d1 with bindings := bindValue d1.bindings tLen (d.world.storageWords (.slot s)).val }
  have hcond : Denote.evalExpr X.oracle X.fields d2 (.lt (.localVar tIdx) (.localVar tLen)) = some 0 := by
    rw [eval_lt (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq,
      lookupValue_bindValue_ne _ _ htne, lookupValue_bindValue_eq]
    simp [Denote.boolWord, show ¬ idx < (d.world.storageWords (.slot s)).val by omega]
  rw [arrayElemReadTail, execStmtList_cons, exec_letVar heIdx]; dsimp only
  rw [execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes1 hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp [execStmtList_singleton, execStmt, eval_literal,
    wordNormalize_eq_of_lt (show 50 < 2 ^ 256 by decide)]

private theorem evalExpr_bind1 {d : DenoteState} {x : String} {v : Nat} {e : MExpr}
    (he : exprOnlyEnvAndUnwrittenLocals [x] e = true) :
    Denote.evalExpr X.oracle X.fields { d with bindings := bindValue d.bindings x v } e =
      Denote.evalExpr X.oracle X.fields d e :=
  evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (d1 := d) (d2 := { d with bindings := bindValue d.bindings x v })
    (writtenVars := [x]) rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    (fun y hy => by simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_nil, and_true] at hy; exact lookupValue_bindValue_ne _ _ hy) e he

theorem exec_arrayElemRead_ok {d : DenoteState} {raw tIdx tLen tBase tSlot tVal m : String}
    {es eIdx : MExpr} {s idx : Nat} (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw)
    (heIdx : Denote.evalExpr X.oracle X.fields d eIdx = some idx) (hes : Denote.evalExpr X.oracle X.fields d es = some s)
    (hs : s < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (hest1 : exprOnlyEnvAndUnwrittenLocals [tIdx] es = true) (hest2 : exprOnlyEnvAndUnwrittenLocals [tIdx, tLen] es = true)
    (hne1 : tIdx ≠ tLen) (hne2 : tBase ≠ tIdx) (hlt : idx < (d.world.storageWords (.slot s)).val) :
    let w1 := d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)
    ∃ bs', execStmtList X.oracle X.fields d (arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es eIdx) =
      .continue { d with bindings := bs', world := w1 } ∧
      lookupValue bs' m = (d.world.storageWords (.slot (dynamicArrayStorageSlot s idx))).val := by
  intro w1
  set d1 := { d with bindings := bindValue d.bindings tIdx idx }
  have hes1 : Denote.evalExpr X.oracle X.fields d1 es = some s := (evalExpr_bind1 hest1).trans hes
  set d2 := { d1 with bindings := bindValue d1.bindings tLen (d.world.storageWords (.slot s)).val }
  have hes2 : Denote.evalExpr X.oracle X.fields d2 es = some s := (evalExpr_bind2 hest2 (EnvFixed.refl d)).trans hes
  have hcond : Denote.evalExpr X.oracle X.fields d2 (.lt (.localVar tIdx) (.localVar tLen)) = some 1 := by
    rw [eval_lt (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, lookupValue_bindValue_ne _ _ hne1, lookupValue_bindValue_eq]; simp [Denote.boolWord, hlt]
  obtain ⟨hmst, hkek⟩ := exec_keccak32_step (d := d2) (tBase := tBase) hAK hes2 hs
  set d3 := { d2 with world := w1 }
  set d4 := { d3 with bindings := bindValue d3.bindings tBase (dynamicArrayDataSlot s) }
  have hslotE : Denote.evalExpr X.oracle X.fields d4 (.add (.localVar tBase) (.localVar tIdx)) = some (dynamicArrayStorageSlot s idx) := by
    have hti : lookupValue d4.bindings tIdx = idx := by
      simp only [d4, d3, d2, d1]; rw [lookupValue_bindValue_ne _ _ (Ne.symm hne2), lookupValue_bindValue_ne _ _ hne1, lookupValue_bindValue_eq]
    rw [eval_add (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, hti, uint256_add_val (dynData_lt s) hidx, dynArrayStorageSlot_eq_add hidx]
  set d5 := { d4 with bindings := bindValue d4.bindings tSlot (dynamicArrayStorageSlot s idx) }
  have hval := eval_rawRead_word (d := d5) hraw (by rw [eval_localVar, lookupValue_bindValue_eq]) (dynSlot_lt s idx)
  set d6 := { d5 with bindings := bindValue d5.bindings tVal (w1.storageWords (.slot (dynamicArrayStorageSlot s idx))).val }
  refine ⟨bindValue d6.bindings m (d.world.storageWords (.slot (dynamicArrayStorageSlot s idx))).val, ?_, lookupValue_bindValue_eq _ _ _⟩
  rw [arrayElemReadTail, execStmtList_cons, exec_letVar heIdx]; dsimp only
  rw [execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes1 hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, hmst]; dsimp only; rw [execStmtList_cons, hkek]; dsimp only
  rw [execStmtList_cons, exec_letVar hslotE]; dsimp only; rw [execStmtList_cons, exec_letVar hval]; dsimp only
  rw [execStmtList_singleton, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_eq])]; rfl

private theorem core_declArrayElem_fb32 {ctx : Context} {rt : Runtime} {cp : CExpr} {pC x ci : String}
    {baseSlot s idx : Nat} {baseLay : StorageLayout} {idxs : List Value}
    (hp : PtrPath pC cp) (hslot : rt.lookupStorageBase? pC = some (.slot baseSlot baseLay))
    (hpr : PathResolves ctx rt cp baseSlot baseLay idxs)
    (hres : State.resolveStoragePathSlot rt.state baseSlot baseLay idxs = Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hi : rt.lookupLocal? ci = some (Value.word idx))
    (hlen : rt.state.loadSlot s < 2 ^ 256) (hidx : idx < 2 ^ 256) (helem : rt.state.loadSlot (dynamicArrayStorageSlot s idx) < 2 ^ 256) :
    if idx < rt.state.loadSlot s then
      StmtEvals X.table ctx rt (.varDecl (.fixedBytes 32) x (some (.index cp (.var ci))))
        (.normal (rt.declareLocal x (Value.fixedBytes 32 (rt.state.loadSlot (dynamicArrayStorageSlot s idx)))))
    else StmtEvals X.table ctx rt (.varDecl (.fixedBytes 32) x (some (.index cp (.var ci)))) (.reverted rt RevertData.indexOutOfBounds) := by
  have hnb : rt.lookupStorageBase? ci = none := by simp [Runtime.lookupStorageBase?, hi]
  have hroot : cp.hasStorageRefRoot rt = true := ptrPath_hasStorageRefRoot hp ⟨_, hslot⟩
  have hprI := pathResolves_index hpr (exprEvals_var hnb hi rfl)
  split_ifs with hlt
  · have hres' := resolve_dynArray_fb32_ok hres hlen hidx hlt
    have hev : ExprEvals ctx rt (.index cp (.var ci)) (Value.fixedBytes 32 (rt.state.loadSlot (dynamicArrayStorageSlot s idx))) rt := by
      intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel.eq_def]
      have hrfI := hprI g (by simp only [Expr.orderFuel] at hf ⊢; omega)
      have hrf := hpr g (by simp only [Expr.orderFuel] at hf; omega)
      have hvi := exprEvals_var (ctx := ctx) hnb hi rfl g (by simp only [Expr.orderFuel] at hf ⊢; omega)
      by_cases hsr : cp.hasStorageRoot <;> simp [hsr, hroot, hrfI, hrf, hvi, ResolvedLValue.read, ResolvedLValue.readRaw,
        ResolvedLValue.asStoragePath?, Runtime.derefMemoryValue, Runtime.derefMemoryValueWithFuel, Value.abiLazyCount,
        Runtime.loadStorageBasePath, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres', load_fb32_at helem, solidcore_simps]
    exact stmtEvals_varDecl_some hev (by simp [Ty.coerceValue?, Value.forceAbiLazy, Value.expectWord, norm_of_lt helem, normWord_of_lt helem, fixedBytesCast32_word helem, solidcore_simps])
  · have hres' := resolve_dynArray_fb32_oob hres hlen hidx (Nat.le_of_not_lt hlt)
    have hrev : ExprReverts ctx rt (.index cp (.var ci)) RevertData.indexOutOfBounds := by
      intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [Expr.orderFuel] at hf; omega⟩
      rw [Expr.evalFuel.eq_def]
      have hrfI := hprI g (by simp only [Expr.orderFuel] at hf ⊢; omega)
      have hrf := hpr g (by simp only [Expr.orderFuel] at hf; omega)
      have hvi := exprEvals_var (ctx := ctx) hnb hi rfl g (by simp only [Expr.orderFuel] at hf ⊢; omega)
      by_cases hsr : cp.hasStorageRoot <;> simp [hsr, hroot, hrfI, hrf, hvi, ResolvedLValue.read, ResolvedLValue.readRaw,
        ResolvedLValue.asStoragePath?, Runtime.derefMemoryValue, Runtime.derefMemoryValueWithFuel, Value.abiLazyCount,
        Runtime.loadStorageBasePath, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres', solidcore_simps]
    exact ⟨1, by rw [Stmt.eval]; simp [hrev.eval, solidcore_simps]⟩

/-- **`bytes32 x = arr[i];`** on a `bytes32[]` dynamic storage array with `Panic(0x32)` check. -/
theorem stmtOK_declArrayElemFB32 {md : Mode} {ps : List MStmt} {es : MExpr} {cp : CExpr}
    {p : PtrLink} {li : LocalLink} {raw tIdx tLen tBase tSlot tVal m x ci : String}
    (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw)
    (hp : p ∈ S.ptrs) (hli : li ∈ S.locals) (hlic : li.c = ci) (hlifb : li.fb32 = false)
    (hlib : li.bits ≤ 256) (hx : x ∉ S.cnames)
    (hs : SlotOK X S ps es cp p (.dynamicArray (.scalar (.fixedBytes 32))))
    (hest1 : exprOnlyEnvAndUnwrittenLocals [tIdx] es = true)
    (hest2 : exprOnlyEnvAndUnwrittenLocals [tIdx, tLen] es = true)
    (hfr : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ps ++ arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es (.localVar li.m)))
    (hne1 : tIdx ≠ tLen) (hne2 : tBase ≠ tIdx) :
    StmtOK X S { S.addLocal ⟨m, x, 256, true⟩ with fmp := none } true false md
      (ps ++ arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es (.localVar li.m))
      (.varDecl (.fixedBytes 32) x (some (.index cp (.var ci)))) := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hslot : rt.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout) := by
    simp [Runtime.lookupStorageBase?, (hR.ptrs p hp).1]
  obtain ⟨hliV, hliLt⟩ := hR1.locals li hli
  simp only [LocalLink.val, hlifb, Bool.false_eq_true, ↓reduceIte, hlic] at hliV
  have hidx256 : lookupValue d1.bindings li.m < 2 ^ 256 := pow_mono_lt hliLt hlib
  have hlenLt : rt.state.loadSlot s < 2 ^ 256 := by rw [hR1.storage s hs256]; exact (d1.world.storageWords _).isLt
  have helemLt : rt.state.loadSlot (dynamicArrayStorageSlot s (lookupValue d1.bindings li.m)) < 2 ^ 256 := by
    rw [hR1.storage _ (dynSlot_lt _ _)]; exact (d1.world.storageWords _).isLt
  have hcore := core_declArrayElem_fb32 (X := X) (x := x) hs.1 hslot hpr hres hliV hlenLt hidx256 helemLt
  rw [hR1.storage s hs256] at hcore
  by_cases hlt : lookupValue d1.bindings li.m < (d1.world.storageWords (.slot s)).val
  · simp only [hlt, ↓reduceIte] at hcore
    obtain ⟨bs', hxe, hmv⟩ := exec_arrayElemRead_ok hAK hraw (eval_localVar li.m) hes hs256 hidx256 hest1 hest2 hne1 hne2 hlt
    let w1 := d1.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)
    have hxAll : execStmtList X.oracle X.fields d
        (ps ++ arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es (.localVar li.m)) =
        .continue { d1 with bindings := bs', world := w1 } := by
      rw [execStmtList_append_continue _ hx1]; exact hxe
    have hsto : StorageAgrees w1 rt.state := hR1.storage
    have henv : EnvFixed d0 { d1 with bindings := bs', world := w1 } := by
      obtain ⟨a, b, c, e, f, g, i, j, k, q⟩ := hR1.env; exact ⟨a, b, c, e, f, g, i, j, k, q⟩
    have hR2 := ((hR.restore hxAll hfr hsto henv hR1.errors hR1.imm.1 hR1.logs hR1.cleanBool
      none (fun _ h => by cases h) S.smallArr hR1.smallArr).declare
        (Value.fixedBytes 32 (rt.state.loadSlot (dynamicArrayStorageSlot s (lookupValue d1.bindings li.m)))) hx).addLocal
        (l := ⟨m, x, 256, true⟩)
      (by rw [Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_eq]
          simp only [LocalLink.val, ↓reduceIte, hmv, hR1.storage _ (dynSlot_lt _ _)])
      (by rw [hmv]; exact (d1.world.storageWords _).isLt)
    exact ⟨_, hcore, by rw [hxAll]; exact ⟨rfl, hR2, shape_declareLocal _ hR.frames⟩⟩
  · simp only [hlt, ↓reduceIte] at hcore
    refine ⟨_, hcore, ?_⟩
    rw [execStmtList_append_continue _ hx1,
      exec_arrayElemRead_oob hraw (eval_localVar li.m) hes hs256 hest1 hne1 (by omega)]
    exact revertAgrees_panic (P := X.P) (c := 50) (by decide)

/-! ## 2. `arr[idx] = val;` (`stmtOK_storeArrayElemFB32`) -/

/-- The model tail of `arr[idx] = val;` (`8` statements). -/
def arrayElemStoreTail (raw tVal tIdx tLen tBase tSlot : String) (es eVal eIdx : MExpr) : List MStmt :=
  [.letVar tVal eVal,
   .letVar tIdx eIdx,
   .letVar tLen (.storageArrayElement raw es),
   .ite (.lt (.localVar tIdx) (.localVar tLen)) [] [.panicCode (.literal 50)],
   .mstore (.literal 0) es,
   .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
   .letVar tSlot (.add (.localVar tBase) (.localVar tIdx)),
   .setStorageArrayElement raw (.localVar tSlot) (.localVar tVal)]

theorem exec_arrayElemStore_oob {d : DenoteState} {raw tVal tIdx tLen tBase tSlot : String}
    {es eVal eIdx : MExpr} {s val idx : Nat} (hraw : RawField X.fields raw)
    (heVal : Denote.evalExpr X.oracle X.fields d eVal = some val)
    (heIdx : Denote.evalExpr X.oracle X.fields d eIdx = some idx)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (heIdx1 : exprOnlyEnvAndUnwrittenLocals [tVal] eIdx = true)
    (hes2 : exprOnlyEnvAndUnwrittenLocals [tVal, tIdx] es = true)
    (hne : tIdx ≠ tLen) (hge : (d.world.storageWords (.slot s)).val ≤ idx) :
    execStmtList X.oracle X.fields d (arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es eVal eIdx) =
      .revertWithData (panicBytes 50) := by
  set d1 := { d with bindings := bindValue d.bindings tVal val }
  have heIdx' : Denote.evalExpr X.oracle X.fields d1 eIdx = some idx :=
    (evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (d1 := d) (d2 := d1) (writtenVars := [tVal])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
      (fun v hv => by
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          List.contains_nil, and_true] at hv
        exact lookupValue_bindValue_ne _ _ hv) eIdx heIdx1).trans heIdx
  set d2 := { d1 with bindings := bindValue d1.bindings tIdx idx }
  have hes' : Denote.evalExpr X.oracle X.fields d2 es = some s :=
    (evalExpr_bind2 hes2 (EnvFixed.refl d)).trans hes
  set d3 := { d2 with bindings := bindValue d2.bindings tLen (d.world.storageWords (.slot s)).val }
  have hcond : Denote.evalExpr X.oracle X.fields d3 (.lt (.localVar tIdx) (.localVar tLen)) = some 0 := by
    rw [eval_lt (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq,
      lookupValue_bindValue_ne _ _ hne, lookupValue_bindValue_eq]
    simp [Denote.boolWord, show ¬ idx < (d.world.storageWords (.slot s)).val by omega]
  rw [arrayElemStoreTail, execStmtList_cons, exec_letVar heVal]; dsimp only
  rw [execStmtList_cons, exec_letVar heIdx']; dsimp only
  rw [execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes' hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp [execStmtList_singleton, execStmt, eval_literal,
    wordNormalize_eq_of_lt (show 50 < 2 ^ 256 by decide)]

private theorem evalExpr_bind3_4 {d : DenoteState} {x1 x2 x3 x4 : String} {v1 v2 v3 : Nat} {e : MExpr}
    (he : exprOnlyEnvAndUnwrittenLocals [x1, x2, x3, x4] e = true) :
    Denote.evalExpr X.oracle X.fields { d with bindings := bindValue (bindValue (bindValue d.bindings x1 v1) x2 v2) x3 v3 } e =
      Denote.evalExpr X.oracle X.fields d e :=
  evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (d1 := d)
    (d2 := { d with bindings := bindValue (bindValue (bindValue d.bindings x1 v1) x2 v2) x3 v3 })
    (writtenVars := [x1, x2, x3, x4]) rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    (fun v hv => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_nil, and_true] at hv
      rw [lookupValue_bindValue_ne _ _ hv.2.2.1, lookupValue_bindValue_ne _ _ hv.2.1, lookupValue_bindValue_ne _ _ hv.1]) e he

theorem exec_arrayElemStore_ok {d : DenoteState} {raw tVal tIdx tLen tBase tSlot : String}
    {es eVal eIdx : MExpr} {s val idx : Nat}
    (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw)
    (heVal : Denote.evalExpr X.oracle X.fields d eVal = some val) (heIdx : Denote.evalExpr X.oracle X.fields d eIdx = some idx)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (heIdx1 : exprOnlyEnvAndUnwrittenLocals [tVal] eIdx = true) (hes2 : exprOnlyEnvAndUnwrittenLocals [tVal, tIdx] es = true)
    (hes3 : exprOnlyEnvAndUnwrittenLocals [tVal, tIdx, tLen, tBase] es = true)
    (hne1 : tIdx ≠ tLen) (hne2 : tBase ≠ tIdx) (hv1 : tVal ≠ tIdx) (hv2 : tVal ≠ tLen) (hv3 : tVal ≠ tBase) (hv4 : tVal ≠ tSlot)
    (hlt : idx < (d.world.storageWords (.slot s)).val) :
    let w2 := (d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots [dynamicArrayStorageSlot s idx] (Verity.Core.Uint256.ofNat val)
    ∃ bs', execStmtList X.oracle X.fields d (arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es eVal eIdx) = .continue { d with bindings := bs', world := w2 } := by
  intro w2
  set d1 := { d with bindings := bindValue d.bindings tVal val }
  have heIdx' : Denote.evalExpr X.oracle X.fields d1 eIdx = some idx := (evalExpr_bind1 heIdx1).trans heIdx
  set d2 := { d1 with bindings := bindValue d1.bindings tIdx idx }
  have hes' : Denote.evalExpr X.oracle X.fields d2 es = some s := (evalExpr_bind2 hes2 (EnvFixed.refl d)).trans hes
  set d3 := { d2 with bindings := bindValue d2.bindings tLen (d.world.storageWords (.slot s)).val }
  have hes3' : Denote.evalExpr X.oracle X.fields d3 es = some s := (evalExpr_bind3_4 hes3).trans hes
  have hcond : Denote.evalExpr X.oracle X.fields d3 (.lt (.localVar tIdx) (.localVar tLen)) = some 1 := by
    rw [eval_lt (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, lookupValue_bindValue_ne _ _ hne1, lookupValue_bindValue_eq]; simp [Denote.boolWord, hlt]
  obtain ⟨hmst, hkek⟩ := exec_keccak32_step (d := d3) (tBase := tBase) hAK hes3' hs
  set d4 := { d3 with world := d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s) }
  set d5 := { d4 with bindings := bindValue d4.bindings tBase (dynamicArrayDataSlot s) }
  have hslotE : Denote.evalExpr X.oracle X.fields d5 (.add (.localVar tBase) (.localVar tIdx)) = some (dynamicArrayStorageSlot s idx) := by
    have hti : lookupValue d5.bindings tIdx = idx := by
      simp only [d5, d4, d3, d2, d1]; rw [lookupValue_bindValue_ne _ _ (Ne.symm hne2), lookupValue_bindValue_ne _ _ hne1, lookupValue_bindValue_eq]
    rw [eval_add (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, hti, uint256_add_val (dynData_lt s) hidx, dynArrayStorageSlot_eq_add hidx]
  set d6 := { d5 with bindings := bindValue d5.bindings tSlot (dynamicArrayStorageSlot s idx) }
  have hval6 : Denote.evalExpr X.oracle X.fields d6 (.localVar tVal) = some val := by
    rw [eval_localVar]; simp only [d6, d5, d4, d3, d2, d1]
    rw [lookupValue_bindValue_ne _ _ hv4, lookupValue_bindValue_ne _ _ hv3, lookupValue_bindValue_ne _ _ hv2, lookupValue_bindValue_ne _ _ hv1, lookupValue_bindValue_eq]
  have hsr := exec_setRaw (d := d6) hraw (by rw [eval_localVar, lookupValue_bindValue_eq]) hval6; rw [wordNormalize_eq_of_lt (dynSlot_lt s idx)] at hsr
  refine ⟨d6.bindings, ?_⟩
  rw [arrayElemStoreTail, execStmtList_cons, exec_letVar heVal]; dsimp only
  rw [execStmtList_cons, exec_letVar heIdx']; dsimp only; rw [execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes' hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, hmst]; dsimp only; rw [execStmtList_cons, hkek]; dsimp only
  rw [execStmtList_cons, exec_letVar hslotE]; dsimp only; rw [execStmtList_singleton, hsr]

private theorem core_storeArrayElem_fb32 {ctx : Context} {rt : Runtime} {lb : LValue}
    {pC ci y : String} {baseSlot s idx val : Nat} {baseLay : StorageLayout} {idxs : List Value}
    (hpb : PtrPath pC lb.toExpr) (hslot : rt.lookupStorageBase? pC = some (.slot baseSlot baseLay))
    (hpr : PathResolves ctx rt lb.toExpr baseSlot baseLay idxs)
    (hres : State.resolveStoragePathSlot rt.state baseSlot baseLay idxs =
      Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hi : rt.lookupLocal? ci = some (Value.word idx))
    (hlen : rt.state.loadSlot s < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (hv : rt.lookupLocal? y = some (Value.fixedBytes 32 val)) (hval : val < 2 ^ 256) :
    if idx < rt.state.loadSlot s then
      StmtEvals X.table ctx rt (.assign (.index lb (.var ci)) (.var y))
        (.normal { rt with state := rt.state.storeSlot (dynamicArrayStorageSlot s idx) val })
    else
      StmtEvals X.table ctx rt (.assign (.index lb (.var ci)) (.var y))
        (.reverted rt RevertData.indexOutOfBounds) := by
  have hnbi : rt.lookupStorageBase? ci = none := by simp [Runtime.lookupStorageBase?, hi]
  have hnbv : rt.lookupStorageBase? y = none := by simp [Runtime.lookupStorageBase?, hv]
  have hwm : (LValue.index lb (.var ci)).wantsMemoryRefRhs rt = false :=
    wantsMemoryRef_index hpb hslot
  have hprI : PathResolves ctx rt (.index lb.toExpr (.var ci)) baseSlot baseLay (idxs ++ [Value.word idx]) :=
    pathResolves_index hpr (exprEvals_var hnbi hi rfl)
  have hresL : (LValue.index lb (.var ci)).resolveWithRuntime ctx rt =
      pure (.storageSlotPath baseSlot baseLay (idxs ++ [Value.word idx]), rt) := by
    simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr]
    exact hprI ((Expr.index lb.toExpr (.var ci)).orderFuel + 1) (Nat.le_succ _)
  split_ifs with hlt
  · have hres' := resolve_dynArray_fb32_ok hres hlen hidx hlt
    exact ⟨1, by rw [Stmt.eval]; simp [hwm, hnbv, hresL, (exprEvals_var hnbv hv rfl).eval,
      ResolvedLValue.write, ResolvedLValue.asStoragePath?, Runtime.storeStorageBasePathWithDeepClear,
      Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres',
      Runtime.storageMaterializedValue, Runtime.derefMemoryValueWithFuel, Value.abiLazyCount,
      store_fb32_at hval, solidcore_simps]⟩
  · have hres' := resolve_dynArray_fb32_oob hres hlen hidx (Nat.le_of_not_lt hlt)
    exact ⟨1, by rw [Stmt.eval]; simp [hwm, hnbv, hresL, (exprEvals_var hnbv hv rfl).eval,
      ResolvedLValue.write, ResolvedLValue.asStoragePath?, Runtime.storeStorageBasePathWithDeepClear,
      Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
      Runtime.storageMaterializedValue, Runtime.derefMemoryValueWithFuel, Value.abiLazyCount,
      hres', solidcore_simps]⟩

private theorem storeArrayElem_smallArr_preserve {d0 d d1 : DenoteState} {rt : Runtime}
    {lb : LValue} {p : PtrLink} {s idx val : Nat} {idxs : List Value} {rest : List StorageLayout}
    (hR : SRel X S d0 d rt) (hR1 : SRel X S d0 d1 rt) (hp : p ∈ S.ptrs)
    (hplay : p.layout = .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: rest))
    (hslot : rt.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout))
    (hpr : PathResolves X.ctx rt lb.toExpr (p.slotAt d) p.layout idxs)
    (hres : State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout idxs = Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hlim : S.smallArr = [] ∨ ∃ s0, ptrConstSlot? S p = some s0 ∧ s0 ∈ S.smallArr ∧ lb.toExpr = .index (.var p.c) (.word 0))
    (hs256 : s < 2 ^ 256) (hlt : idx < (d1.world.storageWords (.slot s)).val) :
    let w2 := (d1.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots [dynamicArrayStorageSlot s idx] (Verity.Core.Uint256.ofNat val)
    ∀ s' ∈ S.smallArr, SmallArraySlot w2 s' := fun s' hs' => by
  rcases hlim with he | ⟨s0, hcs, hsin, hlb⟩
  · rw [he] at hs'; cases hs'
  · rw [hlb] at hpr; have hid := pathResolves_var_word0 hslot hpr; subst hid
    have hres' := hres; rw [hplay] at hres'
    have hsEq : s = s0 := (struct0_slot_eq (hR.ptrs p hp).2 hres').trans (ptrConstSlot?_eq hR hcs)
    have hidx64 : idx < 2 ^ 64 := by have := (hR1.smallArr s0 hsin).1; rw [← hsEq] at this; omega
    obtain ⟨h1, h2, h3⟩ := hR1.smallArr s' hs'
    refine ⟨?_, h2, h3⟩
    simpa [Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
      Verity.ContractState.storageWords, Ne.symm (h3 s _ hs256 hidx64)] using h1

/-- **`arr[i] = v;`** on a `bytes32[]` dynamic storage array with `Panic(0x32)` check. -/
theorem stmtOK_storeArrayElemFB32 {md : Mode} {ps : List MStmt} {es : MExpr} {lb : LValue}
    {p : PtrLink} {li lv : LocalLink} {raw tVal tIdx tLen tBase tSlot ci y : String} {rest : List StorageLayout}
    (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw) (hcb : X.cleanBoolSlots = false) (hp : p ∈ S.ptrs)
    (hli : li ∈ S.locals) (hlic : li.c = ci) (hlifb : li.fb32 = false) (hlib : li.bits ≤ 256)
    (hlv : lv ∈ S.locals) (hlvc : lv.c = y) (hlvfb : lv.fb32 = true) (hlvb : lv.bits ≤ 256)
    (hplay : p.layout = .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: rest))
    (hs : SlotOK X S ps es lb.toExpr p (.dynamicArray (.scalar (.fixedBytes 32))))
    (hlim : S.smallArr = [] ∨ ∃ s, ptrConstSlot? S p = some s ∧ s ∈ S.smallArr ∧ lb.toExpr = .index (.var p.c) (.word 0))
    (heIdx1 : exprOnlyEnvAndUnwrittenLocals [tVal] (.localVar li.m) = true)
    (hes2 : exprOnlyEnvAndUnwrittenLocals [tVal, tIdx] es = true) (hes3 : exprOnlyEnvAndUnwrittenLocals [tVal, tIdx, tLen, tBase] es = true)
    (hfr : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ps ++ arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es (.localVar lv.m) (.localVar li.m)))
    (hne1 : tIdx ≠ tLen) (hne2 : tBase ≠ tIdx) (hv1 : tVal ≠ tIdx) (hv2 : tVal ≠ tLen) (hv3 : tVal ≠ tBase) (hv4 : tVal ≠ tSlot) :
    StmtOK X S { S with fmp := none } true false md
      (ps ++ arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es (.localVar lv.m) (.localVar li.m)) (.assign (.index lb (.var ci)) (.var y)) := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hslot : rt.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout) := by simp [Runtime.lookupStorageBase?, (hR.ptrs p hp).1]
  obtain ⟨hliV, hliLt⟩ := hR1.locals li hli; simp only [LocalLink.val, hlifb, Bool.false_eq_true, ↓reduceIte, hlic] at hliV
  obtain ⟨hlvV, hlvLt⟩ := hR1.locals lv hlv; simp only [LocalLink.val, hlvfb, ↓reduceIte, hlvc] at hlvV
  have hidx256 : lookupValue d1.bindings li.m < 2 ^ 256 := pow_mono_lt hliLt hlib
  have hval256 : lookupValue d1.bindings lv.m < 2 ^ 256 := pow_mono_lt hlvLt hlvb
  have hlenLt : rt.state.loadSlot s < 2 ^ 256 := by rw [hR1.storage s hs256]; exact (d1.world.storageWords _).isLt
  have hcore := core_storeArrayElem_fb32 (X := X) hs.1 hslot hpr hres hliV hlenLt hidx256 hlvV hval256; rw [hR1.storage s hs256] at hcore
  by_cases hlt : lookupValue d1.bindings li.m < (d1.world.storageWords (.slot s)).val
  · simp only [hlt, ↓reduceIte] at hcore
    obtain ⟨bs', hxe⟩ := exec_arrayElemStore_ok hAK hraw (eval_localVar lv.m) (eval_localVar li.m) hes hs256 hidx256 heIdx1 hes2 hes3 hne1 hne2 hv1 hv2 hv3 hv4 hlt
    let w2 := (d1.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots
      [dynamicArrayStorageSlot s (lookupValue d1.bindings li.m)] (Verity.Core.Uint256.ofNat (lookupValue d1.bindings lv.m))
    have hxAll : execStmtList X.oracle X.fields d (ps ++ arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es (.localVar lv.m) (.localVar li.m)) =
        .continue { d1 with bindings := bs', world := w2 } := by rw [execStmtList_append_continue _ hx1]; exact hxe
    have hsto : StorageAgrees w2 (rt.state.storeSlot (dynamicArrayStorageSlot s (lookupValue d1.bindings li.m)) (lookupValue d1.bindings lv.m)) := by
      have h0 := storageAgrees_write hR1.storage (dynSlot_lt s (lookupValue d1.bindings li.m)) hval256
      intro k hk; simpa [w2, Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
        Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, Verity.ContractState.storageWords] using h0 k hk
    have henv : EnvFixed d0 { d1 with bindings := bs', world := w2 } := by obtain ⟨a, b, c, e, f, g, i, j, k, q⟩ := hR1.env; exact ⟨a, b, c, e, f, g, i, j, k, q⟩
    have hsa' := storeArrayElem_smallArr_preserve hR hR1 hp hplay hslot hpr hres hlim hs256 hlt (val := lookupValue d1.bindings lv.m)
    exact ⟨_, hcore, by rw [hxAll]; exact ⟨rfl, hR.restore (rt' := { rt with state := rt.state.storeSlot (dynamicArrayStorageSlot s (lookupValue d1.bindings li.m)) (lookupValue d1.bindings lv.m) })
      hxAll hfr hsto henv hR1.errors hR1.imm.1 hR1.logs (fun hc => by rw [hcb] at hc; cases hc) none (fun _ h => by cases h) S.smallArr hsa', Shape.refl _ _⟩⟩
  · simp only [hlt, ↓reduceIte] at hcore; refine ⟨_, hcore, ?_⟩
    rw [execStmtList_append_continue _ hx1, exec_arrayElemStore_oob hraw (eval_localVar lv.m) (eval_localVar li.m) hes hs256 heIdx1 hes2 hne1 (by omega)]
    exact revertAgrees_panic (P := X.P) (c := 50) (by decide)

/-! ## 3. Decidable tail recognizers -/

def unArrayPushTail : List MStmt → Option (String × String × String × String × String × MExpr × String)
  | [.letVar tLen (.storageArrayElement raw es),
     .ite (.lt (.localVar tLen1) (.literal k64)) [] [.panicCode (.literal 65)],
     .letVar tNew (.add (.localVar tLen2) (.literal 1)),
     .setStorageArrayElement raw1 es1 (.localVar tNew1),
     .mstore (.literal 0) es2,
     .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
     .letVar tSlot (.add (.localVar tBase1) (.localVar tLen3)),
     .setStorageArrayElement raw2 (.localVar tSlot1) (.localVar m)] =>
      if raw1 == raw && raw2 == raw && MV.mexprEq es es1 && MV.mexprEq es es2 && k64 == 2 ^ 64 &&
         tLen1 == tLen && tLen2 == tLen && tLen3 == tLen &&
         tNew1 == tNew && tBase1 == tBase && tSlot1 == tSlot
      then some (raw, tLen, tNew, tBase, tSlot, es, m) else none
  | _ => none

theorem unArrayPushTail_eq {ms : List MStmt} {raw tLen tNew tBase tSlot m : String} {es : MExpr}
    (h : unArrayPushTail ms = some (raw, tLen, tNew, tBase, tSlot, es, m)) :
    ms = arrayPushTail raw tLen tNew tBase tSlot es (.localVar m) := by
  unfold unArrayPushTail at h; split at h
  · split at h
    · rename_i hcond; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, he1⟩, he2⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
      rw [← MV.mexprEq_sound he1, ← MV.mexprEq_sound he2]; rfl
    · cases h
  · cases h

def unArrayPopTail : List MStmt → Option (String × String × String × String × String × MExpr)
  | [.letVar tLen (.storageArrayElement raw es),
     .ite (.gt (.localVar tLen1) (.literal 0)) [] [.panicCode (.literal 49)],
     .letVar tNew (.sub (.localVar tLen2) (.literal 1)),
     .mstore (.literal 0) es1,
     .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
     .letVar tSlot (.add (.localVar tBase1) (.localVar tNew1)),
     .setStorageArrayElement raw1 (.localVar tSlot1) (.literal 0),
     .setStorageArrayElement raw2 es2 (.localVar tNew2)] =>
      if raw1 == raw && raw2 == raw && MV.mexprEq es es1 && MV.mexprEq es es2 &&
         tLen1 == tLen && tLen2 == tLen && tNew1 == tNew && tNew2 == tNew &&
         tBase1 == tBase && tSlot1 == tSlot
      then some (raw, tLen, tNew, tBase, tSlot, es) else none
  | _ => none

theorem unArrayPopTail_eq {ms : List MStmt} {raw tLen tNew tBase tSlot : String} {es : MExpr}
    (h : unArrayPopTail ms = some (raw, tLen, tNew, tBase, tSlot, es)) :
    ms = arrayPopTail raw tLen tNew tBase tSlot es := by
  unfold unArrayPopTail at h; split at h
  · split at h
    · rename_i hcond; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, he1⟩, he2⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
      rw [← MV.mexprEq_sound he1, ← MV.mexprEq_sound he2]; rfl
    · cases h
  · cases h

def unArrayElemReadTail : List MStmt →
    Option (String × String × String × String × String × String × String × MExpr × String)
  | [.letVar tIdx (.localVar mIdx),
     .letVar tLen (.storageArrayElement raw es),
     .ite (.lt (.localVar tIdx1) (.localVar tLen1)) [] [.panicCode (.literal 50)],
     .mstore (.literal 0) es1,
     .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
     .letVar tSlot (.add (.localVar tBase1) (.localVar tIdx2)),
     .letVar tVal (.storageArrayElement raw1 (.localVar tSlot1)),
     .letVar m (.localVar tVal1)] =>
      if raw1 == raw && MV.mexprEq es es1 && tIdx1 == tIdx && tIdx2 == tIdx &&
         tLen1 == tLen && tBase1 == tBase && tSlot1 == tSlot && tVal1 == tVal
      then some (raw, tIdx, tLen, tBase, tSlot, tVal, m, es, mIdx) else none
  | _ => none

theorem unArrayElemReadTail_eq {ms : List MStmt} {raw tIdx tLen tBase tSlot tVal m mIdx : String}
    {es : MExpr} (h : unArrayElemReadTail ms = some (raw, tIdx, tLen, tBase, tSlot, tVal, m, es, mIdx)) :
    ms = arrayElemReadTail raw tIdx tLen tBase tSlot tVal m es (.localVar mIdx) := by
  unfold unArrayElemReadTail at h; split at h
  · split at h
    · rename_i hcond; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, he1⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
      rw [← MV.mexprEq_sound he1]; rfl
    · cases h
  · cases h

def unArrayElemStoreTail : List MStmt →
    Option (String × String × String × String × String × String × MExpr × String × String)
  | [.letVar tVal (.localVar mVal),
     .letVar tIdx (.localVar mIdx),
     .letVar tLen (.storageArrayElement raw es),
     .ite (.lt (.localVar tIdx1) (.localVar tLen1)) [] [.panicCode (.literal 50)],
     .mstore (.literal 0) es1,
     .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
     .letVar tSlot (.add (.localVar tBase1) (.localVar tIdx2)),
     .setStorageArrayElement raw1 (.localVar tSlot1) (.localVar tVal1)] =>
      if raw1 == raw && MV.mexprEq es es1 && tIdx1 == tIdx && tIdx2 == tIdx &&
         tLen1 == tLen && tBase1 == tBase && tSlot1 == tSlot && tVal1 == tVal
      then some (raw, tVal, tIdx, tLen, tBase, tSlot, es, mVal, mIdx) else none
  | _ => none

theorem unArrayElemStoreTail_eq {ms : List MStmt} {raw tVal tIdx tLen tBase tSlot mVal mIdx : String}
    {es : MExpr} (h : unArrayElemStoreTail ms = some (raw, tVal, tIdx, tLen, tBase, tSlot, es, mVal, mIdx)) :
    ms = arrayElemStoreTail raw tVal tIdx tLen tBase tSlot es (.localVar mVal) (.localVar mIdx) := by
  unfold unArrayElemStoreTail at h; split at h
  · split at h
    · rename_i hcond; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, he1⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
      rw [← MV.mexprEq_sound he1]; rfl
    · cases h
  · cases h

end VeritySolidCore.Direct
