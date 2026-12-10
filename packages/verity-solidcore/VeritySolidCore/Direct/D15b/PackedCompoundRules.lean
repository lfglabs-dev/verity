import VeritySolidCore.Direct.PackedStore
import VeritySolidCore.Direct.D15b.MathRules

/-!
# D15c: Checked compound assignment (`+=` / `-=`) on packed storage lanes

Handles `$.field += rhs` and `$.field -= rhs` where `field` is a packed unsigned integer
lane (`StorageLayout.packedScalar o b false .uint256`, `0 < b`, `b < 32`, `o + b ≤ 32`)
under checked arithmetic (`X.ctx.checked = true`), matching the model's packed lane read,
checked narrow-width add/sub with `PanicCode.arithmeticOverflow`, and masked lane store.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- Checked `+=` / `-=` SolidCore statement with narrow `ValueCleanup.uint (8 * b)`. -/
def compoundPacked (isSub : Bool) (b : Nat) (target rhs : CExpr) : CStmt :=
  Stmt.exprStmt (Expr.assignment (some (if isSub then BinaryOp.sub else BinaryOp.add))
    (some (ValueCleanup.uint (8 * b))) target rhs)

/-- Prefix of 4 `letVar` bindings for packed compound assignment. -/
def packedCompoundLet4 (raw tOld tL tR tRes : String) (es ev : MExpr) (o b : Nat) : List MStmt :=
  let mask := 2 ^ (8 * b) - 1
  [.letVar tOld (packedRead raw o b es),
   .letVar tL (.bitAnd (.localVar tOld) (.literal mask)),
   .letVar tR (.bitAnd ev (.literal mask)),
   .letVar tRes (.literal 0)]

/-- Overflow-checking `ite` for packed compound assignment. -/
def packedCompoundIte (isSub : Bool) (tL tR tRes : String) (b : Nat) : MStmt :=
  let mask := 2 ^ (8 * b) - 1
  .ite (if isSub then .lt (.localVar tL) (.localVar tR)
        else .lt (.literal mask) (.add (.localVar tL) (.localVar tR)))
    [.panic .arithmeticOverflow]
    [.assignVar tRes (if isSub then .sub (.localVar tL) (.localVar tR)
                      else .add (.localVar tL) (.localVar tR))]

/-- Model slice for checked `+=` / `-=` on a packed `uint(8*b)` lane at byte offset `o`. -/
def packedCompoundTail (isSub : Bool) (raw tOld tL tR tRes old : String)
    (es ev : MExpr) (o b : Nat) : List MStmt :=
  packedCompoundLet4 raw tOld tL tR tRes es ev o b ++
  [packedCompoundIte isSub tL tR tRes b] ++
  laneTail raw old es (.localVar tRes) o b .uint256

private theorem eval_assignment_packed_eq (ctx : Context) (rt : Runtime) (op : BinaryOp)
    (bits : Nat) (target rhs : CExpr) :
    Expr.eval ctx rt (.assignment (some op) (some (ValueCleanup.uint bits)) target rhs) =
      Expr.evalFuel (Expr.orderFuel target + Expr.orderFuel rhs + 1 + 1) ctx rt
        (.assignment (some op) (some (ValueCleanup.uint bits)) target rhs) := by
  simp [Expr.eval, Expr.orderFuel]

private theorem uintCleanup_narrow_ok {bits v : Nat} (hb : 0 < bits) (hb256 : bits < 256)
    (hv : v < 2 ^ bits) :
    ValueCleanup.apply true (.uint bits) (Value.word v) = .ok (Value.word v) := by
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hb256' : bits ≤ 256 := by omega
  have hnot : ¬ 2 ^ bits ≤ v := by omega
  simp [ValueCleanup.apply, uintCleanup?, uintCast?, Value.forceAbiLazy, Value.asStorageWord?,
    hb, hb256', norm_of_lt hv256, hnot, Nat.mod_eq_of_lt hv, solidcore_simps]

private theorem uintCleanup_narrow_ovf {bits v : Nat} (hb : 0 < bits) (hb256 : bits < 256)
    (hv256 : v < 2 ^ 256) (hovf : 2 ^ bits ≤ v) :
    ValueCleanup.apply true (.uint bits) (Value.word v) = .error (RevertData.panic 0x11) := by
  have hb256' : bits ≤ 256 := by omega
  simp [ValueCleanup.apply, uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?,
    RevertData.overflow, hb, hb256', norm_of_lt hv256, hovf, solidcore_simps]

private theorem read_path_packed_u256 {ctx : Context} {rt : Runtime} {root : Word}
    {rl : StorageLayout} {idxs : List Value} {s o b : Nat}
    (h0 : 0 < b) (hfit : o + b ≤ 32)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false .uint256))
    (hraw : rt.state.loadSlot s < 2 ^ 256) :
    (ResolvedLValue.storageSlotPath root rl idxs).read ctx rt =
      .ok (Value.word (laneOf (rt.state.loadSlot s) o b)) := by
  have hlt := laneOf_lt (rt.state.loadSlot s) o b
  have h256 : laneOf (rt.state.loadSlot s) o b < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [ResolvedLValue.read, ResolvedLValue.readRaw, loadStorageBasePath_slot hres,
    loadStorageLayoutAt_packed h0 (by omega) hraw, Ty.storageValueFromWord?,
    Runtime.derefMemoryValue, solidcore_simps]

private theorem stmtEvals_compoundPacked_ok {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {target rhs : CExpr} {root : Word} {rl : StorageLayout} {idxs : List Value}
    {s o b v : Nat} (hchk : ctx.checked = true) (h0 : 0 < b) (hb32 : b < 32) (hfit : o + b ≤ 32)
    (hr : ExprEvals ctx rt rhs (Value.word v) rt) (hp : PathResolves ctx rt target root rl idxs)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false .uint256))
    (hraw : rt.state.loadSlot s < 2 ^ 256) (hv : v < 2 ^ (8 * b))
    (hok : if isSub then v ≤ laneOf (rt.state.loadSlot s) o b
           else laneOf (rt.state.loadSlot s) o b + v < 2 ^ (8 * b)) :
    let cur := laneOf (rt.state.loadSlot s) o b
    let nw := if isSub then cur - v else cur + v
    StmtEvals table ctx rt (compoundPacked isSub b target rhs)
      (.normal { rt with state :=
        rt.state.storeSlot s (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) nw) }) := by
  intro cur nw
  have hcur : cur < 2 ^ (8 * b) := laneOf_lt _ o b
  have hcur256 : cur < 2 ^ 256 := Nat.lt_of_lt_of_le hcur (Nat.pow_le_pow_right (by decide) (by omega))
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hnw : nw < 2 ^ (8 * b) := by
    cases isSub <;> simp only [nw, cur, Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
  have hbin : BinaryOp.apply true (if isSub then .sub else .add)
      (Value.word (laneOf (rt.state.loadSlot s) o b)) (Value.word v) =
      .ok (Value.word nw) := by
    cases isSub
    · exact binaryApply_add_word
        (Nat.lt_of_lt_of_le hnw (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact binaryApply_sub_word hcur256 hok
  refine ⟨1, ?_⟩
  simp only [compoundPacked, Stmt.eval]
  rw [eval_assignment_packed_eq, Expr.evalFuel]
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbin
    simp [hchk, hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      read_path_packed_u256 h0 hfit hres hraw, hbin,
      uintCleanup_narrow_ok (by omega) (by omega) hnw,
      write_path_packedTy (Or.inl rfl) (by omega) hres (by simpa [packedMaxBits] using hnw),
      solidcore_simps]
  · simp only [↓reduceIte] at hbin
    simp [hchk, hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      read_path_packed_u256 h0 hfit hres hraw, hbin,
      uintCleanup_narrow_ok (by omega) (by omega) hnw,
      write_path_packedTy (Or.inl rfl) (by omega) hres (by simpa [packedMaxBits] using hnw),
      solidcore_simps]

private theorem stmtEvals_compoundPacked_ovf {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {target rhs : CExpr} {root : Word} {rl : StorageLayout} {idxs : List Value}
    {s o b v : Nat} (hchk : ctx.checked = true) (h0 : 0 < b) (hb32 : b < 32) (hfit : o + b ≤ 32)
    (hr : ExprEvals ctx rt rhs (Value.word v) rt) (hp : PathResolves ctx rt target root rl idxs)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs =
      .ok (s, .packedScalar o b false .uint256))
    (hraw : rt.state.loadSlot s < 2 ^ 256) (hv : v < 2 ^ (8 * b))
    (hovf : if isSub then laneOf (rt.state.loadSlot s) o b < v
            else 2 ^ (8 * b) ≤ laneOf (rt.state.loadSlot s) o b + v) :
    StmtEvals table ctx rt (compoundPacked isSub b target rhs)
      (.reverted rt (RevertData.panic 0x11)) := by
  have hcur : laneOf (rt.state.loadSlot s) o b < 2 ^ (8 * b) := laneOf_lt _ o b
  have hcur256 : laneOf (rt.state.loadSlot s) o b < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hcur (Nat.pow_le_pow_right (by decide) (by omega))
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨1, ?_⟩
  simp only [compoundPacked, Stmt.eval]
  rw [eval_assignment_packed_eq, Expr.evalFuel]
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hovf ⊢
    have hsum : laneOf (rt.state.loadSlot s) o b + v < 2 ^ 256 := by
      have h1 : 2 ^ (8 * b) + 2 ^ (8 * b) ≤ 2 ^ 256 := by
        calc 2 ^ (8 * b) + 2 ^ (8 * b) = 2 ^ (8 * b + 1) := by ring
          _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [hchk, hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      read_path_packed_u256 h0 hfit hres hraw, binaryApply_add_word hsum,
      uintCleanup_narrow_ovf (by omega) (by omega) hsum hovf, solidcore_simps]
  · simp only [↓reduceIte] at hovf ⊢
    simp [hchk, hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
      read_path_packed_u256 h0 hfit hres hraw, binaryApply_sub_word_underflow hcur256 hv256 hovf,
      RevertData.overflow, solidcore_simps]

private theorem stmtEvals_compoundPacked_rhs_reverts {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {isSub : Bool} {b : Nat} {target rhs : CExpr} {rd : RevertData}
    (hr : ExprReverts ctx rt rhs rd) :
    StmtEvals table ctx rt (compoundPacked isSub b target rhs) (.reverted rt rd) := by
  refine ⟨1, ?_⟩
  simp only [compoundPacked, Stmt.eval]
  rw [eval_assignment_packed_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), solidcore_simps]

/-- Static side conditions for `stmtOK_packedCompound`. -/
structure PackedCompoundOK (X : DCtx) (S : DScope) (ps : List MStmt) (es ev : MExpr)
    (raw tOld tL tR tRes old : String) (o b : Nat) : Prop where
  chk : X.ctx.checked = true
  rawOK : RawField X.fields raw
  hb0 : 0 < b
  hb32 : b < 32
  hfit : o + b ≤ 32
  hcb : X.cleanBoolSlots = false
  hsa : S.smallArr = []
  ev_ps : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) ev = true
  fresh_old : tOld ∉ S.mnames
  fresh_L : tL ∉ S.mnames
  fresh_R : tR ∉ S.mnames
  fresh_Res : tRes ∉ S.mnames
  fresh_slot : old ∉ S.mnames
  ne_LR : tL ≠ tR
  ne_LRes : tL ≠ tRes
  ne_RRes : tR ≠ tRes
  ne_ResOld : tRes ≠ old
  ev_tOld : exprOnlyEnvAndUnwrittenLocals [tOld, tL] ev = true
  es_t : exprOnlyEnvAndUnwrittenLocals [tOld, tL, tR, tRes, tRes] es = true
  es_old : exprOnlyEnvAndUnwrittenLocals [old] es = true

private theorem exec_packedCompound_let4 {d0 d2 : DenoteState} {rt : Runtime}
    {raw tOld tL tR tRes : String} {es ev : MExpr} {o b s v : Nat}
    (hR2 : SRel X S d0 d2 rt) (hraw : RawField X.fields raw) (h0 : 0 < b) (hfit : o + b ≤ 32)
    (hes : evalExpr X.oracle X.fields d2 es = some s) (hs256 : s < 2 ^ 256)
    (hev : evalExpr X.oracle X.fields d2 ev = some v) (hv : v < 2 ^ (8 * b))
    (hf1 : tOld ∉ S.mnames) (hf2 : tL ∉ S.mnames) (hf3 : tR ∉ S.mnames) (hf4 : tRes ∉ S.mnames)
    (hev_t : exprOnlyEnvAndUnwrittenLocals [tOld, tL] ev = true) :
    let cur := laneOf (rt.state.loadSlot s) o b
    let d6 := { d2 with bindings := bindValue (bindValue (bindValue (bindValue d2.bindings
      tOld cur) tL cur) tR v) tRes 0 }
    execStmtList X.oracle X.fields d2 (packedCompoundLet4 raw tOld tL tR tRes es ev o b) = .continue d6 ∧
    SRel X S d0 d6 rt := by
  intro cur d6
  have hr := eval_raw hraw hR2 hes hs256
  have hr256 : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR2.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
  have hcur : cur < 2 ^ (8 * b) := laneOf_lt _ o b
  have hcur256 : cur < 2 ^ 256 := Nat.lt_of_lt_of_le hcur (Nat.pow_le_pow_right (by decide) (by omega))
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hm256 : 2 ^ (8 * b) - 1 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hpr := eval_packedRead hr hr256 h0 hfit
  set d3 := { d2 with bindings := bindValue d2.bindings tOld cur }
  set d4 := { d3 with bindings := bindValue d3.bindings tL cur }
  have hl1 : evalExpr X.oracle X.fields d3 (.bitAnd (.localVar tOld) (.literal (2 ^ (8 * b) - 1))) = some cur := by
    rw [eval_bitAnd (va := cur) (by simp [d3, eval_localVar]) (eval_literal _),
      wordNormalize_eq_of_lt hm256, uint256_and_val hcur256 hm256,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hcur]
  have hx12 : execStmtList X.oracle X.fields d2
      [.letVar tOld (packedRead raw o b es),
       .letVar tL (.bitAnd (.localVar tOld) (.literal (2 ^ (8 * b) - 1)))] = .continue d4 := by
    rw [execStmtList_cons, exec_letVar hpr]; dsimp only
    rw [execStmtList_singleton, exec_letVar hl1]
  have hR4 : SRel X S d0 d4 rt := (hR2.bind cur hf1).bind cur hf2
  have hev4 : evalExpr X.oracle X.fields d4 ev = some v :=
    (eval_stable hR2 hR4 hx12 (by simpa [stmtListAssignedVars] using hev_t)).trans hev
  have hl2 : evalExpr X.oracle X.fields d4 (.bitAnd ev (.literal (2 ^ (8 * b) - 1))) = some v := by
    rw [eval_bitAnd hev4 (eval_literal _), wordNormalize_eq_of_lt hm256, uint256_and_val hv256 hm256,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  refine ⟨?_, (hR4.bind v hf3).bind 0 hf4⟩
  rw [packedCompoundLet4, execStmtList_cons, exec_letVar hpr]; dsimp only
  rw [execStmtList_cons, exec_letVar hl1]; dsimp only
  rw [execStmtList_cons, exec_letVar hl2]; dsimp only
  rw [execStmtList_singleton, exec_letVar (eval_literal _)]; rfl

private theorem eval_packedCompound_cond_op {d6 : DenoteState} {isSub : Bool}
    {tL tR : String} {b cur v : Nat} (hb32 : b < 32)
    (hcur : cur < 2 ^ (8 * b)) (hv : v < 2 ^ (8 * b))
    (htL : evalExpr X.oracle X.fields d6 (.localVar tL) = some cur)
    (htR : evalExpr X.oracle X.fields d6 (.localVar tR) = some v) :
    evalExpr X.oracle X.fields d6 (if isSub then .lt (.localVar tL) (.localVar tR)
      else .lt (.literal (2 ^ (8 * b) - 1)) (.add (.localVar tL) (.localVar tR))) =
      some (if (if isSub then cur < v else 2 ^ (8 * b) ≤ cur + v) then 1 else 0) ∧
    ((if isSub then v ≤ cur else cur + v < 2 ^ (8 * b)) →
      evalExpr X.oracle X.fields d6
        (if isSub then .sub (.localVar tL) (.localVar tR) else .add (.localVar tL) (.localVar tR)) =
        some (if isSub then cur - v else cur + v)) := by
  have hcur256 : cur < 2 ^ 256 := Nat.lt_of_lt_of_le hcur (Nat.pow_le_pow_right (by decide) (by omega))
  have hv256 : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  have hm256 : 2 ^ (8 * b) - 1 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hL' : lookupValue d6.bindings tL = cur := by simpa [Denote.evalExpr] using htL
  have hR' : lookupValue d6.bindings tR = v := by simpa [Denote.evalExpr] using htR
  constructor
  · cases isSub
    · have hsum : cur + v < 2 ^ 256 := by
        have h1 : 2 ^ (8 * b) + 2 ^ (8 * b) ≤ 2 ^ 256 := by
          calc 2 ^ (8 * b) + 2 ^ (8 * b) = 2 ^ (8 * b + 1) := by ring
            _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff : (2 ^ (8 * b) - 1 < cur + v) ↔ (2 ^ (8 * b) ≤ cur + v) := by omega
      have hmod : (cur + v) % (2 ^ 256) = cur + v := Nat.mod_eq_of_lt hsum
      simp [Denote.evalExpr, hL', hR', wordNormalize_eq_of_lt hm256, u256_add_val hcur256 hv256,
        Denote.boolWord]
      change (if 2 ^ (8 * b) - 1 < (cur + v) % 2 ^ 256 then 1 else 0) = _
      rw [hmod]; simp [hiff]
    · simp only [↓reduceIte]
      simp [Denote.evalExpr, hL', hR', Denote.boolWord]
  · intro hok
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hsum : cur + v < 2 ^ 256 := Nat.lt_of_lt_of_le hok (Nat.pow_le_pow_right (by decide) (by omega))
      rw [eval_add htL htR, u256_add_val hcur256 hv256, Nat.mod_eq_of_lt hsum]
    · simp only [↓reduceIte] at hok ⊢
      rw [eval_sub htL htR, u256_sub_val hcur256 hv256]
      congr 1; omega

private theorem exec_packedCompound_ok_tail {d0 d2 : DenoteState} {rt : Runtime}
    {isSub : Bool} {ps : List MStmt} {raw tOld tL tR tRes old : String} {es ev : MExpr}
    {o b s v : Nat} (hR2 : SRel X S d0 d2 rt)
    (hC : PackedCompoundOK X S ps es ev raw tOld tL tR tRes old o b)
    (hes : evalExpr X.oracle X.fields d2 es = some s) (hs256 : s < 2 ^ 256)
    (hev : evalExpr X.oracle X.fields d2 ev = some v) (hv : v < 2 ^ (8 * b))
    (hok : if isSub then v ≤ laneOf (rt.state.loadSlot s) o b
           else laneOf (rt.state.loadSlot s) o b + v < 2 ^ (8 * b)) :
    let cur := laneOf (rt.state.loadSlot s) o b
    let nw := if isSub then cur - v else cur + v
    ∃ d8, execStmtList X.oracle X.fields d2
        (packedCompoundTail isSub raw tOld tL tR tRes old es ev o b) =
        .continue { d8 with world := d8.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat
          (wordReplaceBitRange (o * 8) (b * 8) (rt.state.loadSlot s) nw)) } ∧
      SRel X S d0 d8 rt := by
  intro cur nw
  obtain ⟨hxP, hR6⟩ := exec_packedCompound_let4 hR2 hC.rawOK hC.hb0 hC.hfit hes hs256 hev hv
    hC.fresh_old hC.fresh_L hC.fresh_R hC.fresh_Res hC.ev_tOld
  set d6 := { d2 with bindings := bindValue (bindValue (bindValue (bindValue d2.bindings tOld cur) tL cur) tR v) tRes 0 }
  have htL : evalExpr X.oracle X.fields d6 (.localVar tL) = some cur := by
    simp [d6, eval_localVar, lookupValue_bindValue_ne _ _ hC.ne_LRes, lookupValue_bindValue_ne _ _ hC.ne_LR]
  have htR : evalExpr X.oracle X.fields d6 (.localVar tR) = some v := by
    simp [d6, eval_localVar, lookupValue_bindValue_ne _ _ hC.ne_RRes]
  obtain ⟨hcond, hop⟩ := eval_packedCompound_cond_op (isSub := isSub) hC.hb32 (laneOf_lt _ o b) hv htL htR
  have hnotovf : ¬ (if isSub then cur < v else 2 ^ (8 * b) ≤ cur + v) := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
  have hcurLt : cur < 2 ^ (8 * b) := laneOf_lt _ o b
  have hnw : nw < 2 ^ (8 * b) := by cases isSub <;> simp only [nw, cur, Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
  set d7 := { d6 with bindings := bindValue d6.bindings tRes nw }
  have hx27 : execStmtList X.oracle X.fields d2
      (packedCompoundLet4 raw tOld tL tR tRes es ev o b ++ [packedCompoundIte isSub tL tR tRes b]) = .continue d7 := by
    rw [execStmtList_append_continue _ hxP, execStmtList_singleton, packedCompoundIte,
      exec_ite hcond, if_neg (by simpa [cur] using hnotovf), execStmtList_singleton, exec_assignVar (hop hok)]
  have hR7 : SRel X S d0 d7 rt := hR6.bind nw hC.fresh_Res
  have hes7 : evalExpr X.oracle X.fields d7 es = some s := by
    refine (eval_stable hR2 hR7 hx27 ?_).trans hes
    have hvars : stmtListAssignedVars
        (packedCompoundLet4 raw tOld tL tR tRes es ev o b ++ [packedCompoundIte isSub tL tR tRes b]) =
        [tOld, tL, tR, tRes, tRes] := by simp [packedCompoundLet4, packedCompoundIte, stmtAssignedVars]
    rw [hvars]; simpa [exprOnlyEnvAndUnwrittenLocals] using hC.es_t
  obtain ⟨d8, hx8, hR8⟩ := laneTail_exec (ev := .localVar tRes) (v := nw) (Or.inl rfl) hR7 hC.rawOK hC.hb0 hC.hfit hes7 hs256
    (by simp [d7, eval_localVar]) (by simpa [packedMaxBits] using hnw) hC.fresh_slot hC.es_old
    (by simp [exprOnlyEnvAndUnwrittenLocals, hC.ne_ResOld])
  exact ⟨d8, by rw [packedCompoundTail, execStmtList_append_continue _ hx27, hx8], hR8⟩

/-- **`$.field += rhs` / `$.field -= rhs`** on a packed `uint(8*b)` lane (`b < 32`, checked). -/
theorem stmtOK_packedCompound {md : Mode} {isSub : Bool} {pv ps : List MStmt}
    {es ev : MExpr} {cb ci cv : CExpr} {p : PtrLink}
    {raw tOld tL tR tRes old : String} {o b bv : Nat} {nr : Bool}
    (hv : ExprOK X S pv ev cv bv nr) (hbv : bv ≤ 8 * b)
    (hs : SlotOK X S ps es (.index cb ci) p (.packedScalar o b false .uint256))
    (hC : PackedCompoundOK X S ps es ev raw tOld tL tR tRes old o b) :
    StmtOK X S S true false md (pv ++ ps ++ packedCompoundTail isSub raw tOld tL tR tRes old es ev o b)
      (compoundPacked isSub b (.index cb ci) cv) := by
  intro d0 d rt hR
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hC.ev_ps).trans hev
    have hvlt : v < 2 ^ (8 * b) := pow_mono_lt hvb hbv
    have hcur256 : rt.state.loadSlot s < 2 ^ 256 := by
      rw [hR2.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
    set cur := laneOf (rt.state.loadSlot s) o b
    by_cases hovf : (if isSub then cur < v else 2 ^ (8 * b) ≤ cur + v)
    · obtain ⟨hxP, _⟩ := exec_packedCompound_let4 hR2 hC.rawOK hC.hb0 hC.hfit hes hs256 hev2 hvlt
        hC.fresh_old hC.fresh_L hC.fresh_R hC.fresh_Res hC.ev_tOld
      set d6 := { d2 with bindings := bindValue (bindValue (bindValue (bindValue d2.bindings
        tOld cur) tL cur) tR v) tRes 0 }
      have htL : evalExpr X.oracle X.fields d6 (.localVar tL) = some cur := by
        simp [d6, eval_localVar, lookupValue_bindValue_ne _ _ hC.ne_LRes,
          lookupValue_bindValue_ne _ _ hC.ne_LR]
      have htR : evalExpr X.oracle X.fields d6 (.localVar tR) = some v := by
        simp [d6, eval_localVar, lookupValue_bindValue_ne _ _ hC.ne_RRes]
      obtain ⟨hcond, _⟩ := eval_packedCompound_cond_op (isSub := isSub) hC.hb32 (laneOf_lt _ o b) hvlt htL htR
      refine ⟨_, stmtEvals_compoundPacked_ovf hC.chk hC.hb0 hC.hb32 hC.hfit hce hpr hres hcur256 hvlt hovf, ?_⟩
      rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]),
        packedCompoundTail, List.append_assoc, execStmtList_append_continue _ hxP,
        List.singleton_append, execStmtList_cons, packedCompoundIte, exec_ite hcond,
        if_pos (by simpa [cur] using hovf), execStmtList_singleton, exec_panic]
      exact revertAgrees_panic X.P (by decide)
    · have hok : if isSub then v ≤ cur else cur + v < 2 ^ (8 * b) := by
        cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hovf ⊢ <;> omega
      have hcurLt : cur < 2 ^ (8 * b) := laneOf_lt _ o b
      have hnw : (if isSub then cur - v else cur + v) < 2 ^ (8 * b) := by
        cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> omega
      obtain ⟨d8, hx8, hR8⟩ := exec_packedCompound_ok_tail hR2 hC hes hs256 hev2 hvlt hok
      refine ⟨_, stmtEvals_compoundPacked_ok hC.chk hC.hb0 hC.hb32 hC.hfit hce hpr hres hcur256 hvlt hok, ?_⟩
      rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]), hx8]
      refine ⟨rfl, hR8.storeSlot hs256 ?_ hC.hcb (fun s' hs' => by rw [hC.hsa] at hs'; cases hs'),
        Shape.refl _ _⟩
      have hfit8 : 8 * o + 8 * b ≤ 256 := by have := hC.hfit; omega
      have hb8 : 0 < 8 * b := by have := hC.hb0; omega
      rw [Nat.mul_comm o 8, Nat.mul_comm b 8, wordReplace_lane hfit8 hb8 hcur256 hnw]
      exact lane_result_lt hfit8 hcur256 hnw
  · refine ⟨_, stmtEvals_compoundPacked_rhs_reverts hrev, ?_⟩
    rw [List.append_assoc, execStmtList_append_revertWithData _ hx1]
    exact hrel

end VeritySolidCore.Direct.D15b
