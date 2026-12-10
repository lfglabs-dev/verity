import VeritySolidCore.Direct.ArrayRules

/-!
# Dynamic storage array statement rules (`ArrayRules2`)

Statement rules for `EnumerableSet.add` and `EnumerableSet.remove` on `bytes32[]` dynamic
storage arrays (building on `ArrayRules`):

* `stmtOK_arrayPushFB32`: `arr.push(v);` under `s ∈ S.smallArr` (drops `s` from `S.smallArr`).
* `stmtOK_arrayPopFB32`: `arr.pop();` with `Panic(0x31)` empty check (preserves `S.smallArr`).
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

/-! ## Shared helpers -/

theorem evalList_word0 (ctx : Context) (rt : Runtime) :
    Expr.evalList ctx rt [.word 0] = pure ([Value.word 0], rt) := by
  simp [Expr.evalList, Expr.listEvalFuel, Expr.evalListFuel, Expr.evalFuel, Expr.orderFuel,
    normWord, solidcore_simps]

theorem pathResolves_var_word0 {ctx : Context} {rt : Runtime} {base : String} {slot : Nat}
    {lay : StorageLayout} {idxs : List Value}
    (hslot : rt.lookupStorageBase? base = some (.slot slot lay))
    (hpr : PathResolves ctx rt (.index (.var base) (.word 0)) slot lay idxs) :
    idxs = [Value.word 0] := by
  have h := hpr 3 (by simp [Expr.orderFuel])
  simp [Expr.resolveLValueFuel, hslot, Expr.evalFuel, normWord, solidcore_simps] at h
  cases h; rfl

/-! ## 1. `stmtOK_arrayPushFB32` -/

theorem push_smallArr_preserve {w : Verity.ContractState} {s len v : Nat}
    (hlen64 : len < 2 ^ 64) (hs : s < 2 ^ 256)
    (hS : ∀ s' ∈ S.smallArr, SmallArraySlot w s') :
    let w1 := w.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat (len + 1))
    let w2 := (w1.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots
      [dynamicArrayStorageSlot s len] (Verity.Core.Uint256.ofNat v)
    ∀ s' ∈ S.smallArr.filter (· != s), SmallArraySlot w2 s' := by
  intro w1 w2 s' hs'
  obtain ⟨hm, hne'⟩ := List.mem_filter.mp hs'
  have hne_s : s' ≠ s := by simpa [bne_iff_ne] using hne'
  obtain ⟨h1, h2, h3⟩ := hS s' hm
  have hne_d : s' ≠ dynamicArrayStorageSlot s len := Ne.symm (h3 s len hs hlen64)
  refine ⟨?_, h2, h3⟩
  simpa [w2, w1, Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
    Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
    Verity.ContractState.storageWords, hne_s, hne_d] using h1

private theorem core_push_fb32 {ctx : Context} {rt : Runtime} {base y : String}
    {baseSlot s len v : Nat} {lay : StorageLayout} {castFB32 : Bool}
    (hslot : rt.lookupStorageBase? base = some (.slot baseSlot lay))
    (hres : State.resolveStoragePathSlot rt.state baseSlot lay [Value.word 0] =
      Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hlv : rt.lookupLocal? y = some (Value.fixedBytes 32 v))
    (hv256 : v < 2 ^ 256) (hlenEq : rt.state.loadSlot s = len) (hlen64 : len < 2 ^ 64) :
    StmtEvals X.table ctx rt
      (.storageArrayPushRefPath base [.word 0]
        (some (if castFB32 then .castOp (.fixedBytes 32) 32 (.var y) else .var y)))
      (.normal { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s len) v).storeSlot s (len + 1) }) := by
  have hlt256 : len < 2 ^ 256 := lt_trans hlen64 (by decide)
  have hnew256 : len + 1 < 2 ^ 256 := by omega
  have hpush : rt.storageArrayPushBasePath ctx (.slot baseSlot lay) [Value.word 0]
      (some (Value.fixedBytes 32 v)) =
      Except.ok { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s len) v).storeSlot s (len + 1) } := by
    simp [Runtime.storageArrayPushBasePath, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
      hres, Runtime.storageArrayPushAt, hlenEq, norm_of_lt hlt256,
      show ¬ wordModulus ≤ len + 1 from Nat.not_le.mpr hnew256,
      dynArray_layout_fb32, Runtime.storageMaterializedValue, Runtime.derefMemoryValueWithFuel,
      Value.abiLazyCount, store_fb32_at hv256, normWord, norm_of_lt hnew256, solidcore_simps]
  exact ⟨1, by rw [Stmt.eval]; simp [hslot, evalList_word0,
    (eval_castFB32_or_var castFB32 hlv hv256).eval, hpush, solidcore_simps]⟩

/-- **`arr.push(v)`** for a `bytes32` dynamic storage array at struct field 0 whose slot `s ∈ S.smallArr`. -/
theorem stmtOK_arrayPushFB32 {md : Mode} {ps : List MStmt} {es : MExpr} {base y : String}
    {p : PtrLink} {l : LocalLink} {raw tLen tNew tBase tSlot : String} {s : Nat}
    {rest : List StorageLayout} {castFB32 : Bool}
    (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw) (hcb : X.cleanBoolSlots = false)
    (hp : p ∈ S.ptrs) (hpb : p.c = base) (hl : l ∈ S.locals) (hlc : l.c = y) (hlfb : l.fb32 = true) (hlb : l.bits ≤ 256)
    (hplay : p.layout = .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: rest))
    (hs : SlotOK X S ps es (.index (.var base) (.word 0)) p (.dynamicArray (.scalar (.fixedBytes 32))))
    (hcs : ptrConstSlot? S p = some s) (hsa : s ∈ S.smallArr)
    (heso : exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es = true)
    (hfr : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ps ++ arrayPushTail raw tLen tNew tBase tSlot es (.localVar l.m)))
    (hne1 : tBase ≠ tLen) (hne2 : tNew ≠ tLen) (hm1 : l.m ≠ tLen) (hm2 : l.m ≠ tNew) (hm3 : l.m ≠ tBase) (hm4 : l.m ≠ tSlot) :
    StmtOK X S { S with smallArr := S.smallArr.filter (· != s), fmp := none } true false md
      (ps ++ arrayPushTail raw tLen tNew tBase tSlot es (.localVar l.m))
      (.storageArrayPushRefPath base [.word 0] (some (if castFB32 then .castOp (.fixedBytes 32) 32 (.var y) else .var y))) := by
  intro d0 d rt hR
  obtain ⟨d1, s0, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hslot : rt.lookupStorageBase? base = some (.slot (p.slotAt d) p.layout) := by simp [Runtime.lookupStorageBase?, ← hpb, (hR.ptrs p hp).1]
  have hidxs := pathResolves_var_word0 hslot hpr; subst hidxs
  have hs0eq : s0 = s := by have hres' := hres; rw [hplay] at hres'; exact (struct0_slot_eq (hR.ptrs p hp).2 hres').trans (ptrConstSlot?_eq hR hcs)
  subst hs0eq
  have hsm := hR1.smallArr s0 hsa
  obtain ⟨hlv, hlt⟩ := hR1.locals l hl; simp only [LocalLink.val, hlfb, ↓reduceIte, hlc] at hlv
  have hv256 : lookupValue d1.bindings l.m < 2 ^ 256 := pow_mono_lt hlt hlb
  obtain ⟨bs', hxp⟩ := exec_arrayPush_ok hAK hraw hes hs256 hsm.1 rfl heso hne1 hne2 hm1 hm2 hm3 hm4
  set len := (d1.world.storageWords (.slot s0)).val
  let w2 := ((d1.world.writePhysicalSlots [s0] (Verity.Core.Uint256.ofNat (len + 1))).writePhysicalMemoryValue 0
    (Verity.Core.Uint256.ofNat s0)).writePhysicalSlots [dynamicArrayStorageSlot s0 len] (Verity.Core.Uint256.ofNat (lookupValue d1.bindings l.m))
  have hxAll : execStmtList X.oracle X.fields d (ps ++ arrayPushTail raw tLen tNew tBase tSlot es (.localVar l.m)) =
      .continue { d1 with bindings := bs', world := w2 } := by rw [execStmtList_append_continue _ hx1]; exact hxp
  have hst := core_push_fb32 (X := X) (ctx := X.ctx) (castFB32 := castFB32) hslot hres hlv hv256 (hR1.storage s0 hs256) hsm.1
  have hne_se : s0 ≠ dynamicArrayStorageSlot s0 len := Ne.symm (hsm.2.2 s0 len hs256 hsm.1)
  have hlen64 : len < 2 ^ 64 := hsm.1
  have hsto : StorageAgrees w2 ((rt.state.storeSlot (dynamicArrayStorageSlot s0 len) (lookupValue d1.bindings l.m)).storeSlot s0 (len + 1)) := by
    have h0 := storageAgrees_comm_write (v1 := len + 1) (v2 := lookupValue d1.bindings l.m) hR1.storage hs256 (dynSlot_lt s0 len) (by omega) hv256 hne_se
    intro k hk; simpa [w2, Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, Verity.ContractState.storageWords] using h0 k hk
  have henv2 : EnvFixed d0 { d1 with bindings := bs', world := w2 } := by obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR1.env; exact ⟨a, b, c, e, f, g, i, j, k, m⟩
  exact ⟨_, hst, by rw [hxAll]; exact ⟨rfl, hR.restore (rt' := { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s0 len) (lookupValue d1.bindings l.m)).storeSlot s0 (len + 1) })
    hxAll hfr hsto henv2 hR1.errors hR1.imm.1 hR1.logs (fun hc => by rw [hcb] at hc; cases hc)
    none (fun _ h => by cases h) (S.smallArr.filter (· != s0)) (push_smallArr_preserve hsm.1 hs256 hR1.smallArr), Shape.refl _ _⟩⟩

/-! ## 2. `arr.pop()` (`bytes32` dynamic array pop with `Panic(0x31)`) -/

/-- The model tail of `arr.pop()` (`8` statements). -/
def arrayPopTail (raw tLen tNew tBase tSlot : String) (es : MExpr) : List MStmt :=
  [.letVar tLen (.storageArrayElement raw es),
   .ite (.gt (.localVar tLen) (.literal 0)) [] [.panicCode (.literal 49)],
   .letVar tNew (.sub (.localVar tLen) (.literal 1)),
   .mstore (.literal 0) es,
   .letVar tBase (.keccak256 (.literal 0) (.literal 32)),
   .letVar tSlot (.add (.localVar tBase) (.localVar tNew)),
   .setStorageArrayElement raw (.localVar tSlot) (.literal 0),
   .setStorageArrayElement raw es (.localVar tNew)]

theorem exec_arrayPop_empty {d : DenoteState} {raw tLen tNew tBase tSlot : String}
    {es : MExpr} {s : Nat} (hraw : RawField X.fields raw)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (h0 : (d.world.storageWords (.slot s)).val = 0) :
    execStmtList X.oracle X.fields d (arrayPopTail raw tLen tNew tBase tSlot es) =
      .revertWithData (panicBytes 49) := by
  have hcond : Denote.evalExpr X.oracle X.fields { d with bindings := bindValue d.bindings tLen 0 }
      (.gt (.localVar tLen) (.literal 0)) = some 0 := by
    rw [eval_gt (eval_localVar _) (eval_literal _), lookupValue_bindValue_eq,
      wordNormalize_eq_of_lt (by decide)]; rfl
  rw [arrayPopTail, execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes hs), h0]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp [execStmtList_singleton, execStmt, eval_literal,
    wordNormalize_eq_of_lt (show 49 < 2 ^ 256 by decide)]

theorem evalExpr_bind4 {d : DenoteState} {w' : Verity.ContractState} {x1 x2 x3 x4 : String}
    {v1 v2 v3 v4 : Nat} {e : MExpr}
    (he : exprOnlyEnvAndUnwrittenLocals [x1, x2, x3, x4] e = true)
    (hE : EnvFixed d { d with world := w' }) :
    let bs' := bindValue (bindValue (bindValue (bindValue d.bindings x1 v1) x2 v2) x3 v3) x4 v4
    Denote.evalExpr X.oracle X.fields { d with world := w', bindings := bs' } e =
    Denote.evalExpr X.oracle X.fields d e := by
  intro bs'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hE
  exact evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (d1 := d)
    (d2 := { d with world := w', bindings := bs' })
    (writtenVars := [x1, x2, x3, x4]) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    (fun v hv => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.contains_nil, and_true] at hv
      rw [lookupValue_bindValue_ne _ _ hv.2.2.2, lookupValue_bindValue_ne _ _ hv.2.2.1,
        lookupValue_bindValue_ne _ _ hv.2.1, lookupValue_bindValue_ne _ _ hv.1])
    e he

theorem exec_arrayPop_ok {d : DenoteState} {raw tLen tNew tBase tSlot : String}
    {es : MExpr} {s : Nat} (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw)
    (hes : Denote.evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (hpos : 0 < (d.world.storageWords (.slot s)).val)
    (heso2 : exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es = true)
    (heso4 : exprOnlyEnvAndUnwrittenLocals [tLen, tNew, tBase, tSlot] es = true)
    (hne1 : tBase ≠ tNew) (hne2 : tSlot ≠ tNew) :
    let newLen := (d.world.storageWords (.slot s)).val - 1
    let w1 := (d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots [dynamicArrayStorageSlot s newLen] (Verity.Core.Uint256.ofNat 0)
    let w2 := w1.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat newLen)
    ∃ bs', execStmtList X.oracle X.fields d (arrayPopTail raw tLen tNew tBase tSlot es) = .continue { d with bindings := bs', world := w2 } := by
  intro newLen w1 w2
  set len := (d.world.storageWords (.slot s)).val
  have hlen256 : len < 2 ^ 256 := (d.world.storageWords (.slot s)).isLt
  have hnew256 : newLen < 2 ^ 256 := by omega
  set d1 := { d with bindings := bindValue d.bindings tLen len }
  have hcond : Denote.evalExpr X.oracle X.fields d1 (.gt (.localVar tLen) (.literal 0)) = some 1 := by
    rw [eval_gt (eval_localVar _) (eval_literal _), lookupValue_bindValue_eq, wordNormalize_eq_of_lt (by decide)]; simp [Denote.boolWord, hpos]
  have hsub : Denote.evalExpr X.oracle X.fields d1 (.sub (.localVar tLen) (.literal 1)) = some newLen := by
    rw [eval_sub (eval_localVar _) (eval_literal _), lookupValue_bindValue_eq, wordNormalize_eq_of_lt (by decide), uint256_sub_val hlen256 (by omega)]
  set d2 := { d1 with bindings := bindValue d1.bindings tNew newLen }
  have hes2 : Denote.evalExpr X.oracle X.fields d2 es = some s := (evalExpr_bind2 heso2 (EnvFixed.refl d)).trans hes
  obtain ⟨hmst, hkek⟩ := exec_keccak32_step (d := d2) (tBase := tBase) hAK hes2 hs
  set d3 := { d2 with world := d.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s) }
  set d4 := { d3 with bindings := bindValue d3.bindings tBase (dynamicArrayDataSlot s) }
  have hslotE : Denote.evalExpr X.oracle X.fields d4 (.add (.localVar tBase) (.localVar tNew)) = some (dynamicArrayStorageSlot s newLen) := by
    have htn : lookupValue d4.bindings tNew = newLen := by simp only [d4, d3, d2, d1]; rw [lookupValue_bindValue_ne _ _ (Ne.symm hne1), lookupValue_bindValue_eq]
    rw [eval_add (eval_localVar _) (eval_localVar _), lookupValue_bindValue_eq, htn, uint256_add_val (dynData_lt s) hnew256, dynArrayStorageSlot_eq_add hnew256]
  set d5 := { d4 with bindings := bindValue d4.bindings tSlot (dynamicArrayStorageSlot s newLen) }
  have hsr1 := exec_setRaw (d := d5) hraw (by rw [eval_localVar, lookupValue_bindValue_eq]) (eval_literal 0)
  rw [wordNormalize_eq_of_lt (dynSlot_lt s newLen), wordNormalize_eq_of_lt (by decide)] at hsr1
  set d6 := { d5 with world := w1 }
  have hes6 : Denote.evalExpr X.oracle X.fields d6 es = some s :=
    (evalExpr_bind4 (w' := w1) heso4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩).trans hes
  have htn6 : Denote.evalExpr X.oracle X.fields d6 (.localVar tNew) = some newLen := by
    rw [eval_localVar]; simp only [d6, d5, d4, d3, d2, d1]
    rw [lookupValue_bindValue_ne _ _ (Ne.symm hne2), lookupValue_bindValue_ne _ _ (Ne.symm hne1), lookupValue_bindValue_eq]
  have hsr2 := exec_setRaw (d := d6) hraw hes6 htn6; rw [wordNormalize_eq_of_lt hs] at hsr2
  refine ⟨d6.bindings, ?_⟩
  rw [arrayPopTail, execStmtList_cons, exec_letVar (eval_rawRead_word hraw hes hs)]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, exec_letVar hsub]; dsimp only; rw [execStmtList_cons, hmst]; dsimp only
  rw [execStmtList_cons, hkek]; dsimp only; rw [execStmtList_cons, exec_letVar hslotE]; dsimp only
  rw [execStmtList_cons, hsr1]; dsimp only; rw [execStmtList_singleton, hsr2]

theorem pop_smallArr_preserve {w : Verity.ContractState} {s : Nat}
    (hs : s < 2 ^ 256) (hlim : S.smallArr = [] ∨ s ∈ S.smallArr)
    (hS : ∀ s' ∈ S.smallArr, SmallArraySlot w s') :
    let newLen := (w.storageWords (.slot s)).val - 1
    let w1 := (w.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots
      [dynamicArrayStorageSlot s newLen] (Verity.Core.Uint256.ofNat 0)
    let w2 := w1.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat newLen)
    ∀ s' ∈ S.smallArr, SmallArraySlot w2 s' := by
  intro newLen w1 w2 s' hs'
  rcases hlim with he | hsin
  · rw [he] at hs'; cases hs'
  · have h64 : newLen < 2 ^ 64 := by have := (hS s hsin).1; omega
    obtain ⟨h1, h2, h3⟩ := hS s' hs'
    have hne_d : s' ≠ dynamicArrayStorageSlot s newLen := Ne.symm (h3 s newLen hs h64)
    refine ⟨?_, h2, h3⟩
    by_cases heq : s' = s
    · subst heq
      have h256 : newLen < Verity.Core.Uint256.modulus := lt_trans h64 (by decide)
      simpa [w2, Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords,
        Verity.Core.Uint256.ofNat, Nat.mod_eq_of_lt h256] using h64
    · simpa [w2, w1, Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
        Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
        Verity.ContractState.storageWords, heq, hne_d] using h1

private theorem core_pop_fb32_ok {ctx : Context} {rt : Runtime} {base : String}
    {baseSlot s len : Nat} {lay : StorageLayout}
    (hslot : rt.lookupStorageBase? base = some (.slot baseSlot lay))
    (hres : State.resolveStoragePathSlot rt.state baseSlot lay [Value.word 0] =
      Except.ok (s, .dynamicArray (.scalar (.fixedBytes 32))))
    (hlenEq : rt.state.loadSlot s = len) (hlen256 : len < 2 ^ 256) (h0 : len ≠ 0) :
    StmtEvals X.table ctx rt (.storageArrayPopRefPath base [.word 0])
      (.normal { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s (len - 1)) 0).storeSlot s (len - 1) }) := by
  have hne0 : wordEq len 0 = false := by
    simp [wordEq, norm_of_lt hlen256, norm_of_lt (show 0 < 2 ^ 256 by decide), h0]
  have hsubw : SolidCore.Solidity.Shared.subWord len 1 = len - 1 := by
    have h1 : 1 ≤ len := Nat.pos_of_ne_zero h0
    have hle : BitVec.ofNat 256 1 ≤ BitVec.ofNat 256 len := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlen256, Nat.mod_eq_of_lt (show 1 < 2 ^ 256 by decide)]; exact h1
    simp only [SolidCore.Solidity.Shared.subWord, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
      EvmYul.UInt256.sub, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat,
      norm_of_lt hlen256, norm_of_lt (show 1 < 2 ^ 256 by decide)]
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen256, Nat.mod_eq_of_lt (show 1 < 2 ^ 256 by decide),
      norm_of_lt (show len - 1 < 2 ^ 256 by omega)]
  have hpop : rt.storageArrayPopBasePath ctx (.slot baseSlot lay) [Value.word 0] =
      Except.ok { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s (len - 1)) 0).storeSlot s (len - 1) } := by
    simp [Runtime.storageArrayPopBasePath, Runtime.resolveStorageBasePath,
      Runtime.storageBaseAnchor, hres, Runtime.storageArrayPopAt, hlenEq, hne0, hsubw,
      dynArray_layout_fb32, clear_fb32_at, solidcore_simps]
  exact ⟨1, by rw [Stmt.eval]; simp [hslot, evalList_word0, hpop, solidcore_simps]⟩

/-- **`arr.pop()`** for a `bytes32` dynamic storage array at struct field 0. -/
theorem stmtOK_arrayPopFB32 {md : Mode} {ps : List MStmt} {es : MExpr} {base : String}
    {p : PtrLink} {raw tLen tNew tBase tSlot : String} {rest : List StorageLayout}
    (hAK : ArrayKeccakAgrees X.oracle) (hraw : RawField X.fields raw) (hcb : X.cleanBoolSlots = false)
    (hp : p ∈ S.ptrs) (hpb : p.c = base) (hplay : p.layout = .struct (.dynamicArray (.scalar (.fixedBytes 32)) :: rest))
    (hs : SlotOK X S ps es (.index (.var base) (.word 0)) p (.dynamicArray (.scalar (.fixedBytes 32))))
    (hlim : S.smallArr = [] ∨ ∃ s, ptrConstSlot? S p = some s ∧ s ∈ S.smallArr)
    (heso2 : exprOnlyEnvAndUnwrittenLocals [tLen, tNew] es = true)
    (heso4 : exprOnlyEnvAndUnwrittenLocals [tLen, tNew, tBase, tSlot] es = true)
    (hfr : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars (ps ++ arrayPopTail raw tLen tNew tBase tSlot es))
    (hne1 : tBase ≠ tNew) (hne2 : tSlot ≠ tNew) :
    StmtOK X S { S with fmp := none } true false md
      (ps ++ arrayPopTail raw tLen tNew tBase tSlot es) (.storageArrayPopRefPath base [.word 0]) := by
  intro d0 d rt hR
  obtain ⟨d1, s, idxs, hx1, hR1, hes, hs256, hpr, hres⟩ := hs.2 d0 d rt hR
  have hslot : rt.lookupStorageBase? base = some (.slot (p.slotAt d) p.layout) := by simp [Runtime.lookupStorageBase?, ← hpb, (hR.ptrs p hp).1]
  have hidxs := pathResolves_var_word0 hslot hpr; subst hidxs
  by_cases h0 : (d1.world.storageWords (.slot s)).val = 0
  · have hpop : rt.storageArrayPopBasePath X.ctx (.slot (p.slotAt d) p.layout) [Value.word 0] = Except.error RevertData.popEmptyArray := by
      simp [Runtime.storageArrayPopBasePath, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor, hres, Runtime.storageArrayPopAt, hR1.storage s hs256, h0, wordEq, solidcore_simps]
    refine ⟨.reverted rt RevertData.popEmptyArray, ⟨1, by rw [Stmt.eval]; simp [hslot, evalList_word0, hpop, solidcore_simps]⟩, ?_⟩
    rw [execStmtList_append_continue _ hx1, exec_arrayPop_empty hraw hes hs256 h0]; exact revertAgrees_panic (P := X.P) (c := 49) (by decide)
  · have hpos : 0 < (d1.world.storageWords (.slot s)).val := Nat.pos_of_ne_zero h0
    set len := (d1.world.storageWords (.slot s)).val
    obtain ⟨bs', hxp⟩ := exec_arrayPop_ok hAK hraw hes hs256 hpos heso2 heso4 hne1 hne2
    let w2 := ((d1.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat s)).writePhysicalSlots
      [dynamicArrayStorageSlot s (len - 1)] (Verity.Core.Uint256.ofNat 0)).writePhysicalSlots [s] (Verity.Core.Uint256.ofNat (len - 1))
    have hxAll : execStmtList X.oracle X.fields d (ps ++ arrayPopTail raw tLen tNew tBase tSlot es) = .continue { d1 with bindings := bs', world := w2 } := by
      rw [execStmtList_append_continue _ hx1]; exact hxp
    have hst := core_pop_fb32_ok (X := X) (ctx := X.ctx) hslot hres (hR1.storage s hs256) (d1.world.storageWords (.slot s)).isLt h0
    have hlim' : S.smallArr = [] ∨ s ∈ S.smallArr := hlim.imp id fun ⟨s0, hcs, hsin⟩ => by
      have hres' := hres; rw [hplay] at hres'; rw [(struct0_slot_eq (hR.ptrs p hp).2 hres').trans (ptrConstSlot?_eq hR hcs)]; exact hsin
    have hsto2 : StorageAgrees w2 ((rt.state.storeSlot (dynamicArrayStorageSlot s (len - 1)) 0).storeSlot s (len - 1)) := by
      have h2 := storageAgrees_write (v := len - 1) (storageAgrees_write (v := 0) hR1.storage (dynSlot_lt s (len - 1)) (by decide)) hs256 (by have hlt : len < 2 ^ 256 := (d1.world.storageWords (.slot s)).isLt; omega)
      intro k hk; simpa [w2, Verity.ContractState.writePhysicalSlots, Verity.ContractState.writePhysicalMemoryValue,
        Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, Verity.ContractState.storageWords] using h2 k hk
    have henv2 : EnvFixed d0 { d1 with bindings := bs', world := w2 } := by obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR1.env; exact ⟨a, b, c, e, f, g, i, j, k, m⟩
    exact ⟨_, hst, by rw [hxAll]; exact ⟨rfl, hR.restore (rt' := { rt with state := (rt.state.storeSlot (dynamicArrayStorageSlot s (len - 1)) 0).storeSlot s (len - 1) })
      hxAll hfr hsto2 henv2 hR1.errors hR1.imm.1 hR1.logs (fun hc => by rw [hcb] at hc; cases hc) none (fun _ h => by cases h)
      S.smallArr (pop_smallArr_preserve hs256 hlim' hR1.smallArr), Shape.refl _ _⟩⟩

end VeritySolidCore.Direct
