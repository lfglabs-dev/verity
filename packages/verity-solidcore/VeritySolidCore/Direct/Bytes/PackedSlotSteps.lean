import VeritySolidCore.Direct.Bytes.ExecuteBodyEntry
import VeritySolidCore.Direct.PackedStore

/-!
# Reusable ERC-7201 masked packed-lane reads and RMWs (`PackedSlotSteps`)

Provides clean, `SRel`-free rules for ERC-7201 masked packed-lane reads and read-modify-writes on
both sides, covering `address` (byte 0, 20 bytes), `bool` (e.g. byte 20 / bit 160, 1 byte), and
`uint16` (e.g. byte 30 / bit 240, 2 bytes):

- Model side: reading `storageArrayElement raw slotExpr` masked/shifted (`eval_rawSlotRead`,
  `eval_packedLaneRead`), and read-modify-write via `setStorageArrayElement`
  (`exec_rawSlotWrite`, `exec_packedLaneRMW`, plus preservation of memory/calldata/env/code).
- SolidCore side: `stmtEvalsA_storageAliasAssignSlot`, `stmtEvalsA_storageAlias`,
  `stmtEvalsA_storageAliasFrom`, `exprEvals_structPackedRead`, and `stmtEvalsA_structPackedWrite`
  (supporting `Ty.uint256`, `Ty.address`, and `Ty.bool` packed scalars).
- Cross-semantics: preservation of `StorageAgrees`, `StorageMap.WF`, and `WorldRel` on
  `snapshotWorld` across matched packed writes.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_same)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

private theorem wn_of_lt {n : Nat} (h : n < 2 ^ 256) : wordNormalize n = n :=
  Nat.mod_eq_of_lt h

/-! ## Model side: raw-storage reads and packed-lane RMWs -/

/-- Reading a persistent raw-storage carrier at slot `s < 2 ^ 256` yields `(world.storageWords (.slot s)).val`. -/
theorem eval_rawSlotRead {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {raw : String} {slotExpr : Compiler.CompilationModel.Expr} {s : Nat}
    (hraw : RawField fields raw) (hs_eval : evalExpr oracle fields st slotExpr = some s)
    (hs : s < 2 ^ 256) :
    evalExpr oracle fields st (.storageArrayElement raw slotExpr) =
      some (st.world.storageWords (.slot s)).val := by
  obtain ⟨f, _, hf, hty, htr⟩ := hraw
  rw [eval_rawRead hs_eval hf hty, readFieldWord_persistent htr hs]

/-- Reading a packed lane (`(sload >> 8*o) & (2^(8*b)-1)`) from raw storage yields `laneOf`. -/
theorem eval_packedLaneRead {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {raw : String} {slotExpr : Compiler.CompilationModel.Expr} {o b s : Nat}
    (hraw : RawField fields raw) (hs_eval : evalExpr oracle fields st slotExpr = some s)
    (hs : s < 2 ^ 256) (hb0 : 0 < b) (hfit : o + b ≤ 32) :
    evalExpr oracle fields st (packedRead raw o b slotExpr) =
      some (laneOf (st.world.storageWords (.slot s)).val o b) := by
  have hr := eval_rawSlotRead hraw hs_eval hs
  have hr256 : (st.world.storageWords (.slot s)).val < 2 ^ 256 :=
    (st.world.storageWords (.slot s)).isLt
  have hy : evalExpr oracle fields st
      (if o = 0 then Compiler.CompilationModel.Expr.storageArrayElement raw slotExpr
       else .shr (.literal (8 * o)) (.storageArrayElement raw slotExpr)) =
      some ((st.world.storageWords (.slot s)).val / 2 ^ (8 * o)) := by
    by_cases ho : o = 0
    · simp [ho, hr]
    · have h8 : 8 * o < 2 ^ 256 := by omega
      rw [if_neg ho, eval_shr (eval_literal _) hr, wn_of_lt h8]
      simp only [Verity.Core.Uint256.shr, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
      have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
      have hq' : (st.world.storageWords (.slot s)).val / 2 ^ (8 * o) < 2 ^ 256 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr256
      rw [hM, Nat.mod_eq_of_lt hr256, Nat.mod_eq_of_lt h8, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt hq']
  by_cases hb : b = 32
  · subst hb; have ho : o = 0 := by omega
    simp only [packedRead, if_true, ho, hr, laneOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact congrArg some (Nat.mod_eq_of_lt hr256).symm
  · have hm : 2 ^ (8 * b) - 1 < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hq : (st.world.storageWords (.slot s)).val / 2 ^ (8 * o) < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr256
    simp only [packedRead, if_neg hb]
    rw [eval_bitAnd hy (eval_literal _), wn_of_lt hm, uint256_and_val hq hm,
      Nat.and_two_pow_sub_one_eq_mod, laneOf]

/-- Writing a persistent raw-storage carrier at slot `s < 2 ^ 256` updates `.slot s`. -/
theorem exec_rawSlotWrite {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {raw : String} {slotExpr valExpr : Compiler.CompilationModel.Expr} {s v : Nat}
    (hraw : RawField fields raw) (hs_eval : evalExpr oracle fields st slotExpr = some s)
    (hv_eval : evalExpr oracle fields st valExpr = some v) (hs : s < 2 ^ 256) :
    execStmt oracle fields st (.setStorageArrayElement raw slotExpr valExpr) =
      .continue { st with
        world := st.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat v) } := by
  obtain ⟨⟨n, ty, tr, sl, pb, al⟩, slot, hf, hty, htr⟩ := hraw
  simp only at hty htr; subst hty; subst htr
  have htr' : fieldIsTransient fields raw = false := by simp [fieldIsTransient, hf]
  unfold execStmt
  rw [hf, hs_eval, hv_eval]
  simp [writeMappingTargets, htr', wn_of_lt hs]

/-- Shifting a bounded lane value `v < 2 ^ w` left by `s` bits (`s + w ≤ 256`) evaluates to `v * 2 ^ s`. -/
theorem eval_shl_lane {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {ev : Compiler.CompilationModel.Expr} {s w v : Nat}
    (hsw : s + w ≤ 256) (hv : evalExpr oracle fields st ev = some v) (hvw : v < 2 ^ w) :
    evalExpr oracle fields st (.shl (.literal s) ev) = some (v * 2 ^ s) := by
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hvw (Nat.pow_le_pow_right (by decide) (by omega))
  have hs256 : s < 2 ^ 256 := by omega
  have hvs : v * 2 ^ s < 2 ^ 256 :=
    calc v * 2 ^ s < 2 ^ w * 2 ^ s := Nat.mul_lt_mul_of_pos_right hvw (Nat.two_pow_pos s)
      _ = 2 ^ (w + s) := (Nat.pow_add 2 w s).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold evalExpr; rw [eval_literal, hv]
  simp only [bind, Option.bind, pure, Verity.Core.Uint256.shl,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, wn_of_lt hs256]
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  simp only [hM, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hv256, Nat.mod_eq_of_lt hs256, Nat.mod_eq_of_lt hvs]

/-- Model-side packed-lane read-modify-write for any bit offset `8 * o`, width `8 * b`,
    and value expression `valExpr` evaluating to `v < 2 ^ (8 * b)`.
    Covers both `bool` (`shl 160 (!!v)`) and `uint16` (`shl 240 (v & 0xffff)`). -/
private theorem eval_packedLaneRMW_rhs {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {old : String} {valExpr : Compiler.CompilationModel.Expr} {o b s v : Nat}
    (hb0 : 0 < b) (hfit : o + b ≤ 32) (hvb : v < 2 ^ (8 * b))
    (hv : evalExpr oracle fields
      { st with bindings := bindValue st.bindings old (st.world.storageWords (.slot s)).val }
      valExpr = some v) :
    evalExpr oracle fields
      { st with bindings := bindValue st.bindings old (st.world.storageWords (.slot s)).val }
      (.bitOr (.bitAnd (.localVar old) (.literal (laneClear (8 * o) (8 * b))))
        (.shl (.literal (8 * o)) valExpr)) =
      some (wordReplaceBitRange (o * 8) (b * 8) (st.world.storageWords (.slot s)).val v) := by
  set oldW := (st.world.storageWords (.slot s)).val
  have hsw : 8 * o + 8 * b ≤ 256 := by omega
  have hK : 8 * o + 8 * b + (256 - 8 * o - 8 * b) = 256 := by omega
  have holdLt : oldW < 2 ^ 256 := (st.world.storageWords (.slot s)).isLt
  have hcLt : laneClear (8 * o) (8 * b) < 2 ^ 256 := laneClear_lt (8 * o) (8 * b) hsw
  have hvs : v * 2 ^ (8 * o) < 2 ^ 256 :=
    calc v * 2 ^ (8 * o) < 2 ^ (8 * b) * 2 ^ (8 * o) := Nat.mul_lt_mul_of_pos_right hvb (Nat.two_pow_pos _)
      _ = 2 ^ (8 * b + 8 * o) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have hand : evalExpr oracle fields { st with bindings := bindValue st.bindings old oldW }
      (.bitAnd (.localVar old) (.literal (laneClear (8 * o) (8 * b)))) =
      some (oldW &&& laneClear (8 * o) (8 * b)) := by
    rw [eval_bitAnd (eval_localVar _) (eval_literal _), lookupValue_bindValue_same,
      wn_of_lt hcLt, uint256_and_val holdLt hcLt]
  unfold evalExpr; rw [hand, eval_shl_lane hsw hv hvb]
  simp only [bind, Option.bind, pure]
  have hmul : o * 8 = 8 * o ∧ b * 8 = 8 * b := ⟨Nat.mul_comm _ _, Nat.mul_comm _ _⟩
  rw [uint256_or_val (Nat.lt_of_le_of_lt Nat.and_le_left holdLt) hvs, hmul.1, hmul.2,
    wordReplace_lane hsw (by omega) holdLt hvb, laneClear,
    replace_bits oldW v (8 * o) (8 * b) (256 - 8 * o - 8 * b) (by rw [hK]; exact holdLt) hvb]

/-- Full packed-lane read-modify-write: reads raw slot into `old`, clears lane `(o, b)`, ORs
    `v << (8 * o)`, and writes back. -/
theorem exec_packedLaneRMW {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {raw old : String} {slotExpr valExpr : Compiler.CompilationModel.Expr}
    {o b s v : Nat} (hraw : RawField fields raw) (hb0 : 0 < b) (hfit : o + b ≤ 32)
    (hs1 : evalExpr oracle fields st slotExpr = some s)
    (hs2 : evalExpr oracle fields
      { st with bindings := bindValue st.bindings old (st.world.storageWords (.slot s)).val }
      slotExpr = some s)
    (hv : evalExpr oracle fields
      { st with bindings := bindValue st.bindings old (st.world.storageWords (.slot s)).val }
      valExpr = some v)
    (hs : s < 2 ^ 256) (hvb : v < 2 ^ (8 * b)) :
    execStmtList oracle fields st
      [.letVar old (.storageArrayElement raw slotExpr),
       .setStorageArrayElement raw slotExpr
         (.bitOr (.bitAnd (.localVar old) (.literal (laneClear (8 * o) (8 * b))))
           (.shl (.literal (8 * o)) valExpr))] =
      .continue { st with
        bindings := bindValue st.bindings old (st.world.storageWords (.slot s)).val
        world := st.world.writePhysicalSlots [s]
          (Verity.Core.Uint256.ofNat (wordReplaceBitRange (o * 8) (b * 8)
            (st.world.storageWords (.slot s)).val v)) } := by
  rw [execStmtList_cons, exec_letVar (eval_rawSlotRead hraw hs1 hs)]; dsimp only
  rw [execStmtList_cons, exec_rawSlotWrite hraw hs2 (eval_packedLaneRMW_rhs hb0 hfit hvb hv) hs]; rfl

private theorem foldl_writeStorage_code (acct : Verity.Core.AccountState) (ss : List Nat)
    (v : Verity.Core.Uint256) :
    (ss.foldl (fun cur slot => cur.writeStorage slot v) acct).code = acct.code := by
  induction ss generalizing acct with
  | nil => rfl
  | cons s ss ih => exact ih _

/-- `writePhysicalSlots` preserves every account's code bytes. -/
theorem writePhysicalSlots_code (w : Verity.ContractState) (ss : List Nat)
    (v : Verity.Core.Uint256) (a : Verity.Core.Address) :
    ((w.writePhysicalSlots ss v).accountWorld a).code = (w.accountWorld a).code := by
  unfold Verity.ContractState.writePhysicalSlots Verity.Core.AccountWorld.write
  by_cases h : a = w.thisAddress
  · subst h; simp only [↓reduceIte, Verity.Core.AccountState.writeStorageValues]
    exact foldl_writeStorage_code _ ss v
  · simp [h]

/-- `writePhysicalSlots` preserves physical memory, calldata, and call-context fields. -/
theorem writePhysicalSlots_frame (w : Verity.ContractState) (ss : List Nat)
    (v : Verity.Core.Uint256) :
    (w.writePhysicalSlots ss v).byteMemory = w.byteMemory ∧
    (w.writePhysicalSlots ss v).memory = w.memory ∧
    (w.writePhysicalSlots ss v).thisAddress = w.thisAddress ∧
    (w.writePhysicalSlots ss v).sender = w.sender ∧
    (w.writePhysicalSlots ss v).msgValue = w.msgValue ∧
    (w.writePhysicalSlots ss v).calldata = w.calldata ∧
    (w.writePhysicalSlots ss v).calldataSize = w.calldataSize ∧
    (w.writePhysicalSlots ss v).selector = w.selector :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## SolidCore side: storage alias statements & packed struct reads/writes -/

/-- `Stmt.storageAliasAssignSlot name slot layout` under any answerer. -/
theorem stmtEvalsA_storageAliasAssignSlot {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {name : String} {slot : Word} {layout : StorageLayout}
    (ha : rt.assignStorageRefValue? name (Value.storageSlotRef slot layout) = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.storageAliasAssignSlot name slot layout) (.normal rt') := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; simp only [ha]; rfl

/-- `Stmt.storageAlias name field` under any answerer. -/
theorem stmtEvalsA_storageAlias {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {name field : String} :
    StmtEvalsA ans table ctx rt (Stmt.storageAlias name field)
      (.normal (rt.declareLocal name (Value.storageRef field))) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; rfl

/-- `Stmt.storageAliasFrom name src` under any answerer when `src` resolves to a storage ref. -/
theorem stmtEvalsA_storageAliasFrom {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {name src : String} {base : StorageBase}
    (hsrc : rt.lookupStorageBase? src = some base) :
    StmtEvalsA ans table ctx rt (Stmt.storageAliasFrom name src)
      (.normal (rt.declareLocal name base.toRefValue)) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; simp only [hsrc]; rfl

/-- Reading a packed scalar field `ord` of a struct storage pointer `p` at `root` yields
    `laneOf (rt.state.loadSlot s) o b` (when `cty.storageValueFromWord?` is identity on `< 2^(8*b)`). -/
theorem exprEvals_structPackedRead {ctx : Context} {rt : Runtime} {p : String}
    {root ord off o b : Nat} {ls : List StorageLayout} {cty : Ty}
    (hp : rt.lookupStorageBase? p = some (StorageBase.slot root (.struct ls)))
    (hroot : root < 2 ^ 256) (hord : ord < 2 ^ 256)
    (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, .packedScalar o b false cty))
    (hb0 : 0 < b) (hfit : o + b ≤ 32)
    (hraw : rt.state.loadSlot ((root + off) % 2 ^ 256) < 2 ^ 256)
    (hty : ∀ w, w < 2 ^ (8 * b) → cty.storageValueFromWord? w = some (Value.word w)) :
    ExprEvals ctx rt (Expr.index (Expr.var p) (Expr.word ord))
      (Value.word (laneOf (rt.state.loadSlot ((root + off) % 2 ^ 256)) o b)) rt := by
  have hpr : PathResolves ctx rt (Expr.index (Expr.var p) (Expr.word ord))
      root (.struct ls) [Value.word ord] := by
    have hw := exprEvals_word ctx rt ord
    rw [normWord_of_lt hord] at hw
    exact pathResolves_index (pathResolves_var hp) hw
  have hres : State.resolveStoragePathSlot rt.state root (.struct ls) [Value.word ord] =
      .ok ((root + off) % 2 ^ 256, .packedScalar o b false cty) := by
    have h1 := resolveStoragePathSlot_struct (st := rt.state) (slot := root) hord hf
    simpa [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hroot] using h1
  refine exprEvals_ptrPathRead (PtrPath.index PtrPath.var) hp hpr ?_
    (by simp [Runtime.derefMemoryValue])
  rw [loadStorageBasePath_slot hres, loadStorageLayoutAt_packed hb0 (by omega) hraw,
    hty _ (laneOf_lt _ _ _)]

/-- Writing `Value.word v` to a packed scalar `bool` or `uint256` field via `storageSlotPath`. -/
theorem write_path_packed_scalar {ctx : Context} {rt : Runtime} {root : Word} {rl : StorageLayout}
    {idxs : List Value} {s v o b : Nat} {cty : Ty}
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false cty))
    (hv : v < 2 ^ 256)
    (hcty : cty = .uint256 ∨ (cty = .bool ∧ v < 2)) :
    (ResolvedLValue.storageSlotPath root rl idxs).write ctx rt (Value.word v) =
      .ok { rt with
        state := rt.state.storeSlot s
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) v) } := by
  rcases hcty with rfl | ⟨rfl, hv2⟩
  · exact write_path_packed hres hv
  · have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl <;>
      simp [ResolvedLValue.write, Runtime.storeStorageBasePathWithDeepClear,
        storageMaterializedValue_word, Runtime.derefMemoryValueDeep,
        Runtime.derefMemoryValueWithFuel, Runtime.resolveStorageBasePath, Runtime.storageBaseAnchor,
        hres, State.storeStorageLayoutAtWithDeepClear, StorageLayout.clearDepth,
        State.storeStorageLayoutAtWithDeepClearFuelMode, State.storeStorageLayoutAt,
        coerceStorageWordAs, Value.forceAbiLazy, Ty.coerceValue?, Value.asStorageWord?,
        wordEq, SolidCore.Solidity.Shared.norm, wordModulus_eq, solidcore_simps]

/-- `Stmt.assign (LValue.index (LValue.var p) (Expr.word ord)) rhs` for a packed scalar struct
    field (`Ty.uint256` or `Ty.bool`), under any answerer. -/
theorem stmtEvalsA_structPackedWrite {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {p : String} {rhs : SolidCore.Solidity.Source.Expr} {root ord off o b v : Nat}
    {ls : List StorageLayout} {cty : Ty}
    (hp : rt.lookupStorageBase? p = some (StorageBase.slot root (.struct ls)))
    (hroot : root < 2 ^ 256) (hord : ord < 2 ^ 256)
    (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, .packedScalar o b false cty))
    (hrhs : ExprEvals ctx rt rhs (Value.word v) rt)
    (hVar : ∀ x, rhs ≠ Expr.var x) (hStor : ∀ m n j, rhs ≠ Expr.storageRead m n j)
    (hv : v < 2 ^ 256) (hcty : cty = .uint256 ∨ (cty = .bool ∧ v < 2)) :
    StmtEvalsA ans table ctx rt (Stmt.assign (LValue.index (LValue.var p) (Expr.word ord)) rhs)
      (.normal { rt with
        state := rt.state.storeSlot ((root + off) % 2 ^ 256)
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot ((root + off) % 2 ^ 256)) v) }) := by
  have hpr : PathResolves ctx rt (Expr.index (Expr.var p) (Expr.word ord))
      root (.struct ls) [Value.word ord] := by
    have hw := exprEvals_word ctx rt ord
    rw [normWord_of_lt hord] at hw
    exact pathResolves_index (pathResolves_var hp) hw
  have hres : State.resolveStoragePathSlot rt.state root (.struct ls) [Value.word ord] =
      .ok ((root + off) % 2 ^ 256, .packedScalar o b false cty) := by
    have h1 := resolveStoragePathSlot_struct (st := rt.state) (slot := root) hord hf
    simpa [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hroot] using h1
  have hw := write_path_packed_scalar (ctx := ctx) hres hv hcty
  have hstmt := stmtEvals_assign (table := table) hVar hStor
    (wantsMemoryRef_index (lb := LValue.var p) (i := Expr.word ord) PtrPath.var hp)
    hrhs (resolveWithRuntime_path rfl hpr) hw
  exact stmtEvals_to_A ans hstmt

/-! ## Cross-semantics preservation across matched slot writes -/

/-- Matched packed-slot write preserves `StorageAgrees` and `StorageMap.WF`. -/
theorem storageAgrees_and_wf_storeSlot {w : Verity.ContractState} {cs : State} {s v : Nat}
    (hS : StorageAgrees w cs) (hWF : StorageMap.WF cs.storage)
    (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    StorageAgrees (w.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat v)) (cs.storeSlot s v) ∧
    StorageMap.WF (cs.storeSlot s v).storage :=
  ⟨storageAgrees_write hS hs hv, storageMapWF_storeSlot hWF s v⟩

/-- Helper: `snapshotWorld` preserves every account's code bytes across `State.storeSlot`. -/
theorem snapshotWorld_code_storeSlot (ctx : Context) (cs : State) (s v a : Nat) :
    (((snapshotWorld ctx (cs.storeSlot s v)).accounts.get? (wordToAddress a)).getD default).codeBytes =
      (((snapshotWorld ctx cs).accounts.get? (wordToAddress a)).getD default).codeBytes := by
  cases h : cs.envWorld? with
  | none =>
      simp only [snapshotWorld, snapshotWorldSeed, State.storeSlot, h]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self, Std.TreeMap.getElem?_insert_self]
        simp [snapshotSelfAccount, h]
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]
        simp [hne]
  | some ow =>
      simp only [snapshotWorld, State.storeSlot, h, ↓reduceIte]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
        by_cases hm : cs.worldMutatedSinceAdoption = true
        · rw [if_pos hm, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
          simp [snapshotSelfAccount, h]
        · rw [if_neg hm, Option.getD_some]
          simp only [snapshotSelfAccount]
          cases ow.accounts.get? (wordToAddress ctx.self) <;> rfl
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        by_cases hm : cs.worldMutatedSinceAdoption = true
        · rw [if_pos hm, Std.TreeMap.getElem?_insert]; simp [hne]
        · rw [if_neg hm]; simp [hne]

/-- Matched slot write preserves `WorldRel` on `snapshotWorld`. -/
theorem worldRel_storeSlot_snapshot {w : Verity.ContractState} {ctx : Context} {cs : State}
    {s v : Nat} (hrel : WorldRel ctx.self w (snapshotWorld ctx cs))
    (hS : StorageAgrees w cs) (hWF : StorageMap.WF cs.storage)
    (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    WorldRel ctx.self (w.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat v))
      (snapshotWorld ctx (cs.storeSlot s v)) := by
  obtain ⟨_, hcode⟩ := hrel
  have ⟨hS', hWF'⟩ := storageAgrees_and_wf_storeSlot hS hWF hs hv
  refine ⟨worldRel_snapshotWorld_self hS' (Or.inr rfl) hWF', fun a ha => ?_⟩
  rw [snapshotWorld_code_storeSlot, writePhysicalSlots_code]
  exact hcode a ha

end VeritySolidCore.Direct.Bytes
