import Verity.Core.Model.Denote
import Verity.Core.Model.PhysicalMemory

set_option autoImplicit false

/-!
# Frames of call-free model segments

Between two external calls, a certified body runs model statements of a small fragment
(`plainSafe`): lets, storage writes, checks, reverts, returns, scratch writes below the
free-memory pointer slot, and conditionals over these. Such statements leave the byte-call
configuration alone and, on a coherent memory, keep the free-memory pointer word.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CallFrames

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote (DenoteOracle DenoteState)
open Compiler.CompilationModel.PhysicalMemory (Coherent)

/-- What a call-free segment preserves. -/
def PlainFrame (d d' : DenoteState) : Prop :=
  d'.byteCallAdversary = d.byteCallAdversary ∧ d'.byteCallGas = d.byteCallGas ∧
    (Coherent d.world → Coherent d'.world ∧ d'.world.memory 64 = d.world.memory 64)

theorem PlainFrame.refl (d : DenoteState) : PlainFrame d d := ⟨rfl, rfl, fun h => ⟨h, rfl⟩⟩

theorem PlainFrame.trans {d₁ d₂ d₃ : DenoteState} (h₁ : PlainFrame d₁ d₂)
    (h₂ : PlainFrame d₂ d₃) : PlainFrame d₁ d₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun hC =>
    let ⟨hC₂, hM₂⟩ := h₁.2.2 hC
    let ⟨hC₃, hM₃⟩ := h₂.2.2 hC₂
    ⟨hC₃, hM₃.trans hM₂⟩⟩

mutual
/-- The model statements allowed between external calls. -/
def plainSafe : Stmt → Bool
  | .letVar _ _ | .assignVar _ _ | .setStorage _ _ | .require _ _ | .requireError _ _ _
  | .revertError _ _ | .panicCode _ | .panic _ | .revertEmpty | .returnValues _ | .stop => true
  | .mstore (.literal o) _ => decide (o + 32 ≤ 64)
  | .ite _ t e => plainSafeList t && plainSafeList e
  | _ => false

def plainSafeList : List Stmt → Bool
  | [] => true
  | s :: ss => plainSafe s && plainSafeList ss
end

theorem writeUintFieldSlots_memory (fields : List Field) (fieldName : String)
    (w : Verity.ContractState) (slots : List Nat) (v : Nat) :
    (Denote.writeUintFieldSlots fields fieldName w slots v).memory = w.memory ∧
      (Denote.writeUintFieldSlots fields fieldName w slots v).byteMemory = w.byteMemory := by
  unfold Denote.writeUintFieldSlots
  split
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem coherent_writeUintFieldSlots (fields : List Field) (fieldName : String)
    (w : Verity.ContractState) (slots : List Nat) (v : Nat) (h : Coherent w) :
    Coherent (Denote.writeUintFieldSlots fields fieldName w slots v) ∧
      (Denote.writeUintFieldSlots fields fieldName w slots v).memory 64 = w.memory 64 := by
  obtain ⟨hM, hB⟩ := writeUintFieldSlots_memory fields fieldName w slots v
  refine ⟨fun o => ?_, by rw [hM]⟩
  rw [hM, hB]
  exact h o

theorem coherent_mstore_low (w : Verity.ContractState) (o v : Nat) (ho : o + 32 ≤ 64)
    (h : Coherent w) :
    Coherent (w.writePhysicalMemoryValue o v) ∧
      (w.writePhysicalMemoryValue o v).memory 64 = w.memory 64 :=
  ⟨PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _,
    PhysicalMemory.writePhysicalMemoryWord_outside _ _ _ _ h (Or.inr ho)⟩

private theorem continue_inj {d d' : DenoteState}
    (h : Denote.StmtOutcome.continue d = .continue d') : d = d' := by
  injection h

/-- A low scratch store of the fragment. -/
theorem execStmt_plainFrame_mstore (oracle : DenoteOracle) (fields : List Field)
    (d : DenoteState) (off v : Expr) (d' : DenoteState) (hS : plainSafe (.mstore off v) = true)
    (h : Denote.execStmt oracle fields d (.mstore off v) = .continue d') : PlainFrame d d' := by
  cases off <;> simp only [plainSafe, reduceCtorEq] at hS
  rename_i o
  have ho : o + 32 ≤ 64 := of_decide_eq_true hS
  rw [Denote.execStmt] at h
  simp only [Denote.evalExpr] at h
  split at h
  · rename_i off' x hOff hV
    cases continue_inj h
    have hNorm : off' = o := by
      injection hOff with hOff
      rw [← hOff]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : o ≤ 32)
        (by decide : 32 < Verity.Core.Uint256.modulus))
    refine ⟨rfl, rfl, fun hC => ?_⟩
    dsimp only
    rw [hNorm]
    exact coherent_mstore_low _ _ _ ho hC
  · cases h

/-- Every statement of the fragment, given the conditional's case. -/
theorem execStmt_plainFrame_of (oracle : DenoteOracle) (fields : List Field)
    (d : DenoteState) (s : Stmt) (d' : DenoteState) (hS : plainSafe s = true)
    (h : Denote.execStmt oracle fields d s = .continue d')
    (hIte : ∀ c t e, s = .ite c t e → PlainFrame d d') : PlainFrame d d' := by
  cases s with
  | ite c t e => exact hIte c t e rfl
  | mstore off v => exact execStmt_plainFrame_mstore oracle fields d off v d' hS h
  | letVar _ v | assignVar _ v =>
      rw [Denote.execStmt] at h; split at h
      · cases continue_inj h; exact ⟨rfl, rfl, fun hC => ⟨hC, rfl⟩⟩
      · cases h
  | setStorage fname v =>
      rw [Denote.execStmt] at h; split at h
      · cases continue_inj h; exact ⟨rfl, rfl, coherent_writeUintFieldSlots _ _ _ _ _⟩
      · cases h
  | require c _ =>
      rw [Denote.execStmt] at h; split at h
      · split at h
        · cases continue_inj h; exact PlainFrame.refl d
        · cases h
      · cases h
  | requireError c _ _ =>
      rw [Denote.execStmt] at h; split at h
      · split at h
        · cases continue_inj h; exact PlainFrame.refl d
        · split at h <;> (try cases h) <;> split at h <;> cases h
      · cases h
  | revertError _ args =>
      rw [Denote.execStmt] at h; split at h <;> (try cases h) <;> split at h <;> cases h
  | panicCode c => rw [Denote.execStmt] at h; split at h <;> cases h
  | revertEmpty | panic _ | stop => rw [Denote.execStmt] at h; cases h
  | returnValues _ => rw [Denote.execStmt] at h; split at h <;> cases h
  | _ => simp [plainSafe] at hS

mutual
theorem execStmt_plainFrame (oracle : DenoteOracle) (fields : List Field) :
    ∀ (d : DenoteState) (s : Stmt) (d' : DenoteState), plainSafe s = true →
      Denote.execStmt oracle fields d s = .continue d' → PlainFrame d d'
  | d, .ite c t e, d', hS, h => by
      simp only [plainSafe, Bool.and_eq_true] at hS
      rw [Denote.execStmt] at h
      split at h
      · split at h
        · exact execStmtList_plainFrame oracle fields d t d' hS.1 h
        · exact execStmtList_plainFrame oracle fields d e d' hS.2 h
      · cases h
  | d, (.letVar _ _), d', hS, h | d, (.assignVar _ _), d', hS, h
  | d, (.setStorage _ _), d', hS, h | d, (.setStorageAddr _ _), d', hS, h
  | d, (.setImmutable _ _), d', hS, h | d, (.setStorageWord _ _ _), d', hS, h
  | d, (.storageArrayPush _ _), d', hS, h | d, (.storageArrayPop _), d', hS, h
  | d, (.setStorageArrayElement _ _ _), d', hS, h | d, (.setMapping _ _ _), d', hS, h
  | d, (.setMappingWord _ _ _ _), d', hS, h | d, (.setMappingPackedWord _ _ _ _ _), d', hS, h
  | d, (.setMapping2 _ _ _ _), d', hS, h | d, (.setMapping2Word _ _ _ _ _), d', hS, h
  | d, (.setMappingUint _ _ _), d', hS, h | d, (.setMappingChain _ _ _), d', hS, h
  | d, (.setStructMember _ _ _ _), d', hS, h | d, (.setStructMember2 _ _ _ _ _), d', hS, h
  | d, (.require _ _), d', hS, h | d, (.requireError _ _ _), d', hS, h
  | d, (.revertError _ _), d', hS, h | d, (.panicCode _), d', hS, h
  | d, (.panic _), d', hS, h | d, (.«return» _), d', hS, h | d, (.returnValues _), d', hS, h
  | d, (.returnArray _), d', hS, h | d, (.returnBytes _), d', hS, h
  | d, (.returnStorageWords _), d', hS, h | d, (.returnCodeData _), d', hS, h
  | d, (.mstore _ _), d', hS, h | d, (.tstore _ _), d', hS, h
  | d, (.calldatacopy _ _ _), d', hS, h | d, (.returndataCopy _ _ _), d', hS, h
  | d, .revertEmpty, d', hS, h | d, .revertReturndata, d', hS, h
  | d, (.revertMemory _ _), d', hS, h | d, .stop, d', hS, h | d, (.forEach _ _ _), d', hS, h
  | d, (.forEachSetBit _ _ _), d', hS, h | d, (.forEachWhile _ _ _ _), d', hS, h
  | d, (.emit _ _), d', hS, h | d, (.internalCall _ _), d', hS, h
  | d, (.internalCallAssign _ _ _), d', hS, h | d, (.rawLog _ _ _), d', hS, h
  | d, (.externalCallBind _ _ _), d', hS, h | d, (.tryExternalCallBind _ _ _ _), d', hS, h
  | d, (.ecm _ _), d', hS, h | d, (.unsafeBlock _ _), d', hS, h
  | d, (.unsafeYul _), d', hS, h | d, (.matchAdt _ _ _), d', hS, h =>
      execStmt_plainFrame_of oracle fields d _ d' hS h fun _ _ _ hs => by cases hs
termination_by _ s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

theorem execStmtList_plainFrame (oracle : DenoteOracle) (fields : List Field) :
    ∀ (d : DenoteState) (ss : List Stmt) (d' : DenoteState), plainSafeList ss = true →
      Denote.execStmtList oracle fields d ss = .continue d' → PlainFrame d d'
  | d, [], d', _, h => by
      rw [Denote.execStmtList] at h
      cases continue_inj h; exact PlainFrame.refl d
  | d, s :: ss, d', hS, h => by
      simp only [plainSafeList, Bool.and_eq_true] at hS
      rw [Denote.execStmtList] at h
      cases hStep : Denote.execStmt oracle fields d s with
      | «continue» d₁ =>
          rw [hStep] at h
          exact (execStmt_plainFrame oracle fields d s d₁ hS.1 hStep).trans
            (execStmtList_plainFrame oracle fields d₁ ss d' hS.2 h)
      | stop _ | «return» _ _ | revert | revertWithData _ => rw [hStep] at h; cases h
termination_by _ ss => sizeOf ss
decreasing_by all_goals simp_wf; all_goals omega
end

end Compiler.Proofs.SolidityImport.SolAST.CallFrames
