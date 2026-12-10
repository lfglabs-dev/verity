import VeritySolidCore.Direct.Round5Rules
import VeritySolidCore.Direct.CompoundRules
import VeritySolidCore.Direct.ArithRules4

/-!
# Direct rules for Round 6 (`aliasFromPathOff`, unchecked compound `+=`/`-=`)

* `stmtOK_aliasFromPathOff`: `storageAliasFromPath x h (idxs ++ [.word ord])` when the model
  binds the base struct's slot `m` and keeps the trailing member word offset `off` inline
  (`add (localVar m) (literal off)`), creating `PtrLink ⟨x, off, lay, some m⟩` (allowing shadowing).
* `stmtOK_compoundWrap`: unchecked `$.path += v` and `$.path -= v` (`!ctx.checked`) on a
  whole-word `uint256` storage member.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Trailing struct-member offset on `storageAliasFromPath` -/

/-- **`T storage x = h[i₁]…[iₖ][ord];`**: base path resolves to `m` (struct `ls`), trailing
    struct member `ord` adds word offset `off` and yields `PtrLink ⟨x, off, lay, some m⟩`. -/
theorem stmtOK_aliasFromPathOff {md : Mode} {x h m : String} {idxs : List CExpr}
    {pre : List MStmt} {p : PtrLink} {ls : List StorageLayout} {ord off : Nat}
    {lay : StorageLayout}
    (hs : SlotOK X S pre (.localVar m) (pathOf h idxs) p (.struct ls)) (hp : p ∈ S.ptrs)
    (hph : p.c = h) (hi : ∀ i ∈ idxs, idxAtomB S i = true)
    (hord : ord < 2 ^ 256) (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, lay)) :
    StmtOK X S ((S.dropC x).addPtr ⟨x, off, lay, some m⟩) true false md pre
      (.storageAliasFromPath x h (idxs ++ [.word ord])) := by
  intro d0 d rt hR
  obtain ⟨d', hexec, hR', hlt, hb, _, hres⟩ := slotOK_atoms hs hp hph hi hR
  have hav : ∀ i ∈ idxs ++ [.word ord], ExprEvals X.ctx rt i (atomVal rt i) rt := by
    intro i hi'
    rcases List.mem_append.mp hi' with hi' | hi'
    · exact atom_evals hR (hi i hi')
    · rw [List.mem_singleton.mp hi']
      exact atom_evals hR (by simpa [idxAtomB] using hord)
  have hle := exprListEvals_atoms (atomVal rt) (idxs ++ [.word ord]) hav
  have hres' : State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout
      ((idxs ++ [Expr.word ord]).map (atomVal rt)) =
      .ok ((lookupValue d'.bindings m + off) % 2 ^ 256, lay) := by
    rw [List.map_append, List.map_singleton, resolveStoragePathSlot_snoc _ _ hres]
    have hst := resolveStoragePathSlot_struct rt.state hord hf (slot := lookupValue d'.bindings m)
    rw [norm_of_lt hlt] at hst
    simpa [atomVal, normWord, norm_of_lt hord, SolidCore.Solidity.Shared.norm, wordModulus_eq] using hst
  have hsl : (PtrLink.mk x off lay (some m)).slotAt d' = (lookupValue d'.bindings m + off) % 2 ^ 256 := by
    simp only [PtrLink.slotAt]
    split
    · subst_vars; rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
    · rfl
  refine ⟨_, stmtEvals_aliasFromPath hb hle hres', ?_⟩
  rw [hexec, declsOf_storageAliasFromPath]
  exact ⟨rfl, ((hR'.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addPtr
    (by rw [hsl]; exact lookup_declareLocal _ _ _) (by rw [hsl]; exact Nat.mod_lt _ (by decide)),
    shape_declareLocal _ hR.frames⟩

/-! ## Unchecked compound assignment (`+=` / `-=`) to whole-word storage -/

/-- Wrapping `+=` / `-=` SolidCore statement (`Expr.assignment`). -/
def compoundWrap (isSub : Bool) (target rhs : CExpr) : CStmt :=
  Stmt.exprStmt (Expr.assignment (some (if isSub then BinaryOp.sub else BinaryOp.add))
    (some (ValueCleanup.uint 256)) target rhs)

/-- Wrapping `a + b` or `a - b` in 256-bit arithmetic. -/
def wrapOp (isSub : Bool) (a b : Nat) : Nat :=
  if isSub then (2 ^ 256 - b + a) % 2 ^ 256 else (a + b) % 2 ^ 256

/-- Model expression for wrapping `a + b` or `a - b`. -/
def wrapMExpr (isSub : Bool) (a b : MExpr) : MExpr :=
  if isSub then .sub a b else .add a b

theorem wrapOp_lt (isSub : Bool) (a b : Nat) : wrapOp isSub a b < 2 ^ 256 := by
  unfold wrapOp; split <;> exact Nat.mod_lt _ (by decide)

theorem binaryApply_wrapOp {isSub : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply false (if isSub then BinaryOp.sub else BinaryOp.add)
      (Value.word a) (Value.word b) = .ok (Value.word (wrapOp isSub a b)) := by
  cases isSub
  · simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, SolidCore.Solidity.Source.checkedAdd,
      SolidCore.Solidity.Shared.addWord, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
      SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.add,
      EvmYul.UInt256.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, wrapOp, solidcore_simps]
  · simpa only [↓reduceIte, wrapOp] using binaryApply_sub_wrap ha hb

theorem eval_wrapMExpr {isSub : Bool} {d : DenoteState} {a b : MExpr} {va vb : Nat}
    (ha : evalExpr X.oracle X.fields d a = some va) (hb : evalExpr X.oracle X.fields d b = some vb)
    (hva : va < 2 ^ 256) (hvb : vb < 2 ^ 256) :
    evalExpr X.oracle X.fields d (wrapMExpr isSub a b) = some (wrapOp isSub va vb) := by
  cases isSub
  · simp only [wrapMExpr, wrapOp, Bool.false_eq_true, ↓reduceIte]
    rw [eval_add ha hb, u256_add_val hva hvb]
  · simp only [wrapMExpr, wrapOp, ↓reduceIte]
    rw [eval_sub ha hb, u256_sub_val hva hvb]

private theorem eval_assignment_wrap_eq (ctx : Context) (rt : Runtime) (op : BinaryOp)
    (target rhs : CExpr) :
    Expr.eval ctx rt (.assignment (some op) (some (ValueCleanup.uint 256)) target rhs) =
      Expr.evalFuel (Expr.orderFuel target + Expr.orderFuel rhs + 1 + 1) ctx rt
        (.assignment (some op) (some (ValueCleanup.uint 256)) target rhs) := by
  simp [Expr.eval, Expr.orderFuel]

theorem stmtEvals_compoundWrap {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {target rhs : CExpr} {root : Word} {rl : StorageLayout} {idxs : List Value}
    {s v : Word} (hunchk : ctx.checked = false)
    (hr : ExprEvals ctx rt rhs (Value.word v) rt) (hp : PathResolves ctx rt target root rl idxs)
    {lay : StorageLayout} (hw : WholeWord lay)
    (hres : State.resolveStoragePathSlot rt.state root rl idxs = .ok (s, lay))
    (hraw : rt.state.loadSlot s < 2 ^ 256) (hv : v < 2 ^ 256) :
    StmtEvals table ctx rt (compoundWrap isSub target rhs)
      (.normal { rt with state := rt.state.storeSlot s (wrapOp isSub (rt.state.loadSlot s) v) }) := by
  refine ⟨1, ?_⟩
  simp only [compoundWrap, Stmt.eval]
  rw [eval_assignment_wrap_eq, Expr.evalFuel]
  have hwlt := wrapOp_lt isSub (rt.state.loadSlot s) v
  simp [hunchk, hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega),
    hp (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), read_path_scalar hw hres hraw,
    binaryApply_wrapOp hraw hv, uintCleanup_256 hwlt, write_path_scalar hw hres hwlt hraw,
    solidcore_simps]

theorem stmtEvals_compoundWrap_rhs_reverts {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {isSub : Bool} {target rhs : CExpr} {rd : RevertData} (hr : ExprReverts ctx rt rhs rd) :
    StmtEvals table ctx rt (compoundWrap isSub target rhs) (.reverted rt rd) := by
  refine ⟨1, ?_⟩
  simp only [compoundWrap, Stmt.eval]
  rw [eval_assignment_wrap_eq, Expr.evalFuel]
  simp [hr (Expr.orderFuel target + Expr.orderFuel rhs + 1) (by omega), solidcore_simps]

/-- Static side-conditions for unchecked `$.path += v` / `$.path -= v`. -/
structure CompoundWrapOK (X : DCtx) (S : DScope) (ps1 ps2 : List MStmt) (ev : MExpr)
    (raw o : String) (es1 : MExpr) (ks : List LocalLink) (cs : List (String × EnvW)) : Prop where
  unchecked : X.ctx.checked = false
  rawOK : RawField X.fields raw
  o_fresh : o ∉ S.mnames
  ev_ps1 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps1) ev = true
  ev_o : exprOnlyEnvAndUnwrittenLocals [o] ev = true
  ev_ps2 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps2) ev = true
  o_ps2 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps2) (.localVar o) = true
  aliases : AliasesAfter S ks (ps1 ++ [.letVar o (.storageArrayElement raw es1)])
  envAliases : EnvAliases cs (ps1 ++ [.letVar o (.storageArrayElement raw es1)])

/-- The model slice of unchecked `$.path += v` / `$.path -= v`. -/
def compoundWrapSlice (isSub : Bool) (pv ps1 ps2 : List MStmt) (raw o : String)
    (es1 ev es2 : MExpr) : List MStmt :=
  pv ++ (ps1 ++ [.letVar o (.storageArrayElement raw es1)] ++
    (ps2 ++ [.setStorageArrayElement raw es2 (wrapMExpr isSub (.localVar o) ev)]))

theorem declsOf_compoundWrap (isSub : Bool) (cp cv : CExpr) :
    declsOf (compoundWrap isSub cp cv) = [] := rfl

private theorem compoundWrap_after_slot {md : Mode} {isSub : Bool} {ps1 ps2 : List MStmt}
    {ev es1 es2 : MExpr} {cv cp : CExpr} {p : PtrLink} {raw o : String} {ks : List LocalLink}
    {cs : List (String × EnvW)} {d0 d1 d2 : DenoteState} {rt : Runtime} {v s : Nat}
    {idxs : List Value} {lay : StorageLayout} (hw : WholeWord lay) (hR1 : SRel X S d0 d1 rt)
    (hc : CompoundWrapOK X S ps1 ps2 ev raw o es1 ks cs)
    (hs2 : SlotOK X ((S.addLocals ks).addConsts cs) ps2 es2 cp p lay)
    (hce : ExprEvals X.ctx rt cv (Value.word v) rt) (hv : v < 2 ^ 256)
    (hx2 : execStmtList X.oracle X.fields d1 ps1 = .continue d2) (hR2 : SRel X S d0 d2 rt)
    (hes : evalExpr X.oracle X.fields d2 es1 = some s) (hs : s < 2 ^ 256)
    (hev2 : evalExpr X.oracle X.fields d2 ev = some v) (hp : p ∈ S.ptrs)
    (hpr : PathResolves X.ctx rt cp (p.slotAt d1) p.layout idxs)
    (hres : State.resolveStoragePathSlot rt.state (p.slotAt d1) p.layout idxs = .ok (s, lay))
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    ∃ r, StmtEvals X.table X.ctx rt (compoundWrap isSub cp cv) r ∧
      OutRel X S d0 [] true false md rt (execStmtList X.oracle X.fields d1
        (ps1 ++ [.letVar o (.storageArrayElement raw es1)] ++
          (ps2 ++ [.setStorageArrayElement raw es2 (wrapMExpr isSub (.localVar o) ev)]))) r := by
  have hraw' : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR2.storage s hs]; exact (Verity.ContractState.storageWords _ _).isLt
  obtain ⟨f, sl, hrf, hty⟩ := hc.rawOK
  have hlet : execStmtList X.oracle X.fields d2 [.letVar o (.storageArrayElement raw es1)] =
      .continue { d2 with bindings := bindValue d2.bindings o (rt.state.loadSlot s) } := by
    rw [execStmtList_singleton, exec_letVar (eval_rawRead hes hrf hty.1)]
    simp [readFieldWord, hty.2, hR2.storage s hs, Verity.ContractState.readSlot,
      Verity.ContractState.storage, wordNormalize_eq_of_lt hs]
  have hx3 : execStmtList X.oracle X.fields d1 (ps1 ++ [.letVar o (.storageArrayElement raw es1)]) =
      .continue { d2 with bindings := bindValue d2.bindings o (rt.state.loadSlot s) } := by
    rw [execStmtList_append_continue _ hx2, hlet]
  have hR3 := ((hR2.bind (rt.state.loadSlot s) hc.o_fresh).aliases hc.aliases hx3).envAliases
    hR1 hc.envAliases hx3
  obtain ⟨d4, s', idxs', hx4, hR4, hes2, hs', hpr', hres'⟩ := hs2.2 d0 _ rt hR3
  have hR4' := hR4.mono ((S.le_addLocals ks).trans (DScope.le_addConsts _ cs))
  rw [hR3.slotAt_eq hR1 hp hp] at hpr' hres'
  rw [pathResolves_unique hpr' hpr, hres] at hres'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hres'; obtain ⟨rfl, -⟩ := hres'
  have ho3 : evalExpr X.oracle X.fields { d2 with bindings := bindValue d2.bindings o (rt.state.loadSlot s) }
      (.localVar o) = some (rt.state.loadSlot s) := by rw [eval_localVar, lookupValue_bindValue_eq]
  have hev3 := (eval_stable hR2 (hR2.bind (rt.state.loadSlot s) hc.o_fresh) hlet
    (by simpa [stmtListAssignedVars, stmtAssignedVars] using hc.ev_o)).trans hev2
  have ho4 := (eval_stable hR3 hR4 hx4 hc.o_ps2).trans ho3
  have hev4 := (eval_stable hR3 hR4 hx4 hc.ev_ps2).trans hev3
  refine ⟨_, stmtEvals_compoundWrap hc.unchecked hce hpr hw hres hraw' hv, ?_⟩
  rw [execStmtList_append_continue _ hx3, execStmtList_append_continue _ hx4,
    execStmtList_singleton, exec_setRaw hc.rawOK hes2 (eval_wrapMExpr ho4 hev4 hraw' hv),
    wordNormalize_eq_of_lt hs']
  exact ⟨rfl, hR4'.storeSlot hs' (wrapOp_lt isSub (rt.state.loadSlot s) v) hcb
    (fun s' hs' => by rw [hsa] at hs'; cases hs'), Shape.refl _ _⟩

/-- **Unchecked `$.path += v` / `$.path -= v`** for a whole-word `uint256` member. -/
theorem stmtOK_compoundWrap {md : Mode} {isSub : Bool} {pv ps1 ps2 : List MStmt}
    {ev es1 es2 : MExpr} {cv cp : CExpr} {p : PtrLink} {raw o : String} {ks : List LocalLink}
    {cs : List (String × EnvW)} {bv : Nat} {nr : Bool} {lay : StorageLayout}
    (hw : WholeWord lay) (hv : ExprOK X S pv ev cv bv nr) (hbv : bv ≤ 256)
    (hs1 : SlotOK X S ps1 es1 cp p lay)
    (hs2 : SlotOK X ((S.addLocals ks).addConsts cs) ps2 es2 cp p lay)
    (hc : CompoundWrapOK X S ps1 ps2 ev raw o es1 ks cs) (hp : p ∈ S.ptrs)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    StmtOK X S S true false md (compoundWrapSlice isSub pv ps1 ps2 raw o es1 ev es2)
      (compoundWrap isSub cp cv) := by
  intro d0 d rt hR
  rw [declsOf_compoundWrap, compoundWrapSlice]
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs1.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hc.ev_ps1).trans hev
    rw [execStmtList_append_continue _ hx1]
    exact compoundWrap_after_slot hw hR1 hc hs2 hce (pow_mono_lt hvb hbv) hx2 hR2 hes hs256 hev2
      hp hpr hres hcb hsa
  · exact ⟨_, stmtEvals_compoundWrap_rhs_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx1]; exact hrel⟩

end VeritySolidCore.Direct
