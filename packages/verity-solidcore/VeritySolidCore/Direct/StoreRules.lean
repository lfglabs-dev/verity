import VeritySolidCore.Direct.CoreStore
import VeritySolidCore.Direct.ControlRules

/-!
# Direct rules for storage writes through ERC-7201 pointers

`$.m[k] = v` (whole word): the model computes the value, then the slot (scratch-memory
Keccak, member offsets), then writes the raw-storage carrier at the slot
(`setStorageArrayElement raw slot value`). SolidCore evaluates the right-hand side, then
resolves the l-value through the pointer (`PathResolves`, the read's relation), then stores.
Both orders are solc's: value first, then keys, then the write.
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

variable {X : DCtx} {S : DScope}

/-- The model's write of the raw-storage carrier at a slot. -/
theorem exec_setRaw {d : DenoteState} {raw : String} {ei ev : MExpr} {i v : Nat}
    (hraw : RawField X.fields raw) (hi : evalExpr X.oracle X.fields d ei = some i)
    (hv : evalExpr X.oracle X.fields d ev = some v) :
    execStmt X.oracle X.fields d (.setStorageArrayElement raw ei ev) =
      .continue { d with
        world := (d.world.writePhysicalSlots [wordNormalize i] (Verity.Core.Uint256.ofNat v)) } := by
  obtain ⟨⟨n, ty, tr, sl, pb, al⟩, slot, hf, hty, ht⟩ := hraw
  simp only at hty ht
  subst hty; subst ht
  have htr : fieldIsTransient X.fields raw = false := by simp [fieldIsTransient, hf]
  unfold execStmt
  rw [hf, hi, hv]
  simp [writeMappingTargets, htr]

/-- The relation after a slot write on both sides, when the slot is not in `S.smallArr`. -/
theorem SRel.storeSlot {d0 d : DenoteState} {rt : Runtime} {s v : Nat} (h : SRel X S d0 d rt)
    (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) (hcb : X.cleanBoolSlots = false)
    (hsa : ∀ s' ∈ S.smallArr, s' ≠ s) :
    SRel X S d0 { d with world := d.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat v) }
      { rt with state := rt.state.storeSlot s v } := by
  obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := h.env
  refine ⟨storageAgrees_write h.storage hs hv, h.locals, h.ptrs, h.consts, h.envs,
    ⟨a, b, c, e, f, g, i, j, k, m⟩, h.ctxEnv, h.errors, h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp,
    (fun hc => by rw [hcb] at hc; cases hc), fun s' hs' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.smallArr s' hs'
  have hne := hsa s' hs'
  refine ⟨?_, h2, h3⟩
  simpa [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, hne] using h1

/-- The relation after a slot write of a `< 256` word (preserving `CleanBoolSlots`). -/
theorem SRel.storeSlot_lt256 {d0 d : DenoteState} {rt : Runtime} {s v : Nat} (h : SRel X S d0 d rt)
    (hs : s < 2 ^ 256) (hv : v < 256) (hsa : ∀ s' ∈ S.smallArr, s' ≠ s) :
    SRel X S d0 { d with world := d.world.writePhysicalSlots [s] (Verity.Core.Uint256.ofNat v) }
      { rt with state := rt.state.storeSlot s v } := by
  have hv256 : v < 2 ^ 256 := lt_trans hv (by decide)
  obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := h.env
  refine ⟨storageAgrees_write h.storage hs hv256, h.locals, h.ptrs, h.consts, h.envs,
    ⟨a, b, c, e, f, g, i, j, k, m⟩, h.ctxEnv, h.errors, h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp,
    fun hc s' hs' => ?_, fun s' hs' => ?_⟩
  · by_cases heq : s' = s
    · subst heq
      have hm : v % Verity.Core.Uint256.modulus = v := Nat.mod_eq_of_lt hv256
      simpa [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords,
        Verity.Core.Uint256.ofNat, hm] using hv
    · simpa [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, heq]
        using h.cleanBool hc s' hs'
  · obtain ⟨h1, h2, h3⟩ := h.smallArr s' hs'
    have hne := hsa s' hs'
    refine ⟨?_, h2, h3⟩
    simpa [Verity.ContractState.writePhysicalSlots, Verity.ContractState.storageWords, hne] using h1

theorem declsOf_assign_index (lb : LValue) (i e : CExpr) : declsOf (.assign (.index lb i) e) = [] := rfl

/-- **`$.path = v`** for a whole-word member. -/
theorem stmtOK_storePath {md : Mode} {pv ps : List MStmt} {ev es : MExpr} {cv i : CExpr}
    {lb : LValue} {p : PtrLink} {raw : String} {bv : Nat} {nr : Bool} {lay : StorageLayout}
    (hw : WholeWord lay) (hv : ExprOK X S pv ev cv bv nr)
    (hs : SlotOK X S ps es (Expr.index lb.toExpr i) p lay)
    (hp : p ∈ S.ptrs) (hraw : RawField X.fields raw) (hbv : bv ≤ 256)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) ev = true)
    (hcb : X.cleanBoolSlots = false)
    (hsa : ∀ d0 d rt d' s idxs, SRel X S d0 d rt →
      execStmtList X.oracle X.fields d ps = .continue d' →
      evalExpr X.oracle X.fields d' es = some s →
      State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout idxs = .ok (s, lay) →
      ∀ s' ∈ S.smallArr, s' ≠ s) :
    StmtOK X S S true false md (pv ++ ps ++ [.setStorageArrayElement raw es ev])
      (.assign (.index lb i) cv) := by
  have hpb : PtrPath p.c lb.toExpr := by cases hs.1 with | index hb => exact hb
  intro d0 d rt hR
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hst).trans hev
    have hv256 := pow_mono_lt hvb hbv
    have hcur : rt.state.loadSlot s < 2 ^ 256 := by
      rw [hR2.storage s hs256]; exact (Verity.ContractState.storageWords _ _).isLt
    refine ⟨_, stmtEvals_assign_slotPath (wantsMemoryRef_index hpb (hR.ptr_base hp)) hce
      (resolveWithRuntime_path rfl hpr) (write_path_scalar hw hres hv256 hcur)
      (write_path_scalar_nosign hw hres hv256 hcur), ?_⟩
    rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ hx1, hx2]),
      execStmtList_singleton, exec_setRaw hraw hes hev2, wordNormalize_eq_of_lt hs256]
    exact ⟨rfl, hR2.storeSlot hs256 hv256 hcb (hsa d0 d1 rt d2 s idxs hR1 hx2 hes hres), Shape.refl _ _⟩
  · refine ⟨_, stmtEvals_assign_slotPath_rhs_reverts
      (wantsMemoryRef_index hpb (hR.ptr_base hp)) hrev, ?_⟩
    rw [List.append_assoc, execStmtList_append_revertWithData _ hx1]
    exact hrel

end VeritySolidCore.Direct
