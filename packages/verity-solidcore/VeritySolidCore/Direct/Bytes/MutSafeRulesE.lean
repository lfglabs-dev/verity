import VeritySolidCore.Direct.Bytes.ExtCodeRulesE
import VeritySolidCore.Direct.Bytes.PackedSlotSteps

/-!
# Storage-mutating request-free lift (`MutSafeRulesE`)

Relaxes `readPure` / `readPureList` to `mutPure` / `mutPureList`: lifts ANY request-free
`StmtOK` / `StmtListOK` whose model side satisfies `mutSafeMStmts` (allowing raw storage writes,
packed RMWs, and events — without touching code, FMP, or byte-call env) and whose SolidCore side
preserves `StateEnvStep` (`StorageMap.WF`, `envWorld?`, and `worldMutatedSinceAdoption` monotonicity).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

set_option autoImplicit false

/-! ## Model side: `mutSafeMStmt` preserves code, byte-call env, coherence, and `mem[64]` -/

def isRawWriteField (fields : List Field) (name : String) : Bool :=
  match findFieldWithResolvedSlot fields name with
  | some (f, _) => match f.ty with | .uint256 => !f.isTransient | _ => false
  | none => false

mutual
/-- Model statements that never alter account code, byte-call env, memory coherence, or FMP (`mem[64]`). -/
def mutSafeMStmt (fields : List Field) : MStmt → Bool
  | .letVar _ _ | .assignVar _ _ | .revertEmpty | .revertError _ _
  | .requireError _ _ _ | .stop | .returnValues _ | .emit _ _
  | .panic _ | .panicCode _ => true
  | .setStorageArrayElement name _ _ => isRawWriteField fields name
  | .mstore (.literal o) _ => decide (o + 32 ≤ 64)
  | .ite _ t e => mutSafeMStmts fields t && mutSafeMStmts fields e
  | _ => false

def mutSafeMStmts (fields : List Field) : List MStmt → Bool
  | [] => true
  | s :: ss => mutSafeMStmt fields s && mutSafeMStmts fields ss
end

private theorem writeField_preserves (w : Verity.ContractState) (ss : List Nat)
    (v : Verity.Core.Uint256) (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w) :
    (∀ a, ((w.writePhysicalSlots ss v).accountWorld a).code = (w.accountWorld a).code) ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent (w.writePhysicalSlots ss v) ∧
    (w.writePhysicalSlots ss v).memory 64 = w.memory 64 :=
  ⟨writePhysicalSlots_code w ss v,
   fun o => by
     have hf := writePhysicalSlots_frame w ss v
     change (w.writePhysicalSlots ss v).memory o =
       DenoteMemory.wordValue ((w.writePhysicalSlots ss v).byteMemory.readWord o)
     rw [hf.1, hf.2.1]; exact hcoh o,
   congrFun (writePhysicalSlots_frame w ss v).2.1 64⟩

private theorem writeMappingTargets_preserves (fields : List Field) (name : String)
    (w : Verity.ContractState) (ss : List Nat) (v : Verity.Core.Uint256)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w) :
    (∀ a, ((writeMappingTargets fields name w ss v).accountWorld a).code = (w.accountWorld a).code) ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent (writeMappingTargets fields name w ss v) ∧
    (writeMappingTargets fields name w ss v).memory 64 = w.memory 64 := by
  unfold writeMappingTargets
  cases fieldIsTransient fields name
  · simpa using writeField_preserves w (ss.map wordNormalize) v hcoh
  · exact ⟨fun _ => rfl, hcoh, rfl⟩

private theorem execStmt_setArr_preserves {oracle : DenoteOracle} {fields : List Field}
    {d d' : DenoteState} {name : String} {idx v : MExpr}
    (hf : isRawWriteField fields name = true)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world)
    (he : execStmt oracle fields d (.setStorageArrayElement name idx v) = .continue d') :
    (∀ a, (d'.world.accountWorld a).code = (d.world.accountWorld a).code) ∧
    d'.byteCallAdversary = d.byteCallAdversary ∧ d'.byteCallGas = d.byteCallGas ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧ d'.world.memory 64 = d.world.memory 64 := by
  unfold isRawWriteField at hf
  cases hfind : findFieldWithResolvedSlot fields name with
  | none => rw [hfind] at hf; cases hf
  | some fs =>
      obtain ⟨⟨fn, fty, ftr, fsl, fpb, fal⟩, slot⟩ := fs
      rw [hfind] at hf; dsimp only at hf
      cases fty with
      | uint256 =>
          cases ftr <;> (try cases hf)
          have hfind' : findFieldWithResolvedSlot fields name =
              some ({ name := fn, ty := .uint256, isTransient := false,
                      slot := fsl, packedBits := fpb, aliasSlots := fal }, slot) := hfind
          have htr' : fieldIsTransient fields name = false := by simp [fieldIsTransient, hfind']
          cases hi : evalExpr oracle fields d idx with
          | none => simp [execStmt, hfind', hi] at he
          | some idxV =>
              cases hv : evalExpr oracle fields d v with
              | none => simp [execStmt, hfind', hi, hv] at he
              | some valV =>
                  simp [execStmt, hfind', hi, hv, writeMappingTargets, htr'] at he
                  subst he
                  have hp := writeField_preserves d.world [wordNormalize idxV] (Verity.Core.Uint256.ofNat valV) hcoh
                  exact ⟨hp.1, rfl, rfl, hp.2.1, hp.2.2⟩
      | _ => cases hf

mutual
theorem execStmt_mutSafe {oracle : DenoteOracle} {fields : List Field}
    (s : MStmt) {d d' : DenoteState} (h : mutSafeMStmt fields s = true)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world)
    (he : execStmt oracle fields d s = .continue d') :
    (∀ a, (d'.world.accountWorld a).code = (d.world.accountWorld a).code) ∧
    d'.byteCallAdversary = d.byteCallAdversary ∧
    d'.byteCallGas = d.byteCallGas ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧
    d'.world.memory 64 = d.world.memory 64 := by
  cases s with
  | letVar _ _ | assignVar _ _ =>
    unfold execStmt at he; split at he <;> cases he; exact ⟨fun _ => rfl, rfl, rfl, hcoh, rfl⟩
  | emit _ _ =>
    unfold execStmt at he; split at he <;> cases he; exact ⟨fun _ => rfl, rfl, rfl, hcoh, rfl⟩
  | panic _ | revertEmpty | stop => unfold execStmt at he; cases he
  | panicCode _ => unfold execStmt at he; split at he <;> cases he
  | returnValues _ => unfold execStmt at he; split at he <;> cases he
  | revertError _ _ => unfold execStmt at he; split at he <;> (try cases he); split at he <;> cases he
  | requireError _ _ _ =>
    unfold execStmt at he; split at he <;> (try cases he)
    split at he
    · cases he; exact ⟨fun _ => rfl, rfl, rfl, hcoh, rfl⟩
    · split at he <;> (try cases he); split at he <;> cases he
  | mstore off v =>
    cases off <;> simp only [mutSafeMStmt, Bool.false_eq_true] at h
    rename_i o
    obtain ⟨_, hc, ha, hg, hcoh', hm⟩ := execStmt_noStateMut (.mstore (.literal o) v) h hcoh he
    exact ⟨fun a => by rw [hc], ha, hg, hcoh', hm⟩
  | setStorageArrayElement _ _ _ => exact execStmt_setArr_preserves h hcoh he
  | ite _ t e =>
    simp only [mutSafeMStmt, Bool.and_eq_true] at h
    unfold execStmt at he; split at he
    · split at he
      · exact execStmtList_mutSafe t h.1 hcoh he
      · exact execStmtList_mutSafe e h.2 hcoh he
    · cases he
  | _ => simp [mutSafeMStmt] at h

theorem execStmtList_mutSafe {oracle : DenoteOracle} {fields : List Field}
    (ms : List MStmt) {d d' : DenoteState} (h : mutSafeMStmts fields ms = true)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world)
    (he : execStmtList oracle fields d ms = .continue d') :
    (∀ a, (d'.world.accountWorld a).code = (d.world.accountWorld a).code) ∧
    d'.byteCallAdversary = d.byteCallAdversary ∧
    d'.byteCallGas = d.byteCallGas ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧
    d'.world.memory 64 = d.world.memory 64 := by
  cases ms with
  | nil => simp [execStmtList] at he; cases he; exact ⟨fun _ => rfl, rfl, rfl, hcoh, rfl⟩
  | cons s ss =>
    simp only [mutSafeMStmts, Bool.and_eq_true] at h; rw [execStmtList_cons] at he
    cases h1 : execStmt oracle fields d s with
    | «continue» d1 =>
      rw [h1] at he
      obtain ⟨a1, a2, a3, a4, a5⟩ := execStmt_mutSafe s h.1 hcoh h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := execStmtList_mutSafe ss h.2 a4 he
      exact ⟨fun a => (b1 a).trans (a1 a), b2.trans a2, b3.trans a3, b4, b5.trans a5⟩
    | _ => rw [h1] at he; cases he
end

/-! ## SolidCore `StateEnvStep` and `WorldRel` preservation -/

/-- SolidCore state transition preserving `StorageMap.WF`, `envWorld?`, and adoption-mutation monotonicity. -/
def StateEnvStep (s1 s2 : State) : Prop :=
  StorageMap.WF s2.storage ∧
  s2.envWorld? = s1.envWorld? ∧
  (s2.worldMutatedSinceAdoption = true ∨
    (s2.storage = s1.storage ∧ s2.worldMutatedSinceAdoption = s1.worldMutatedSinceAdoption))

theorem StateEnvStep.refl {s : State} (hWF : StorageMap.WF s.storage) : StateEnvStep s s :=
  ⟨hWF, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem StateEnvStep.trans {s1 s2 s3 : State}
    (h12 : StateEnvStep s1 s2) (h23 : StateEnvStep s2 s3) : StateEnvStep s1 s3 := by
  refine ⟨h23.1, h23.2.1.trans h12.2.1, ?_⟩
  rcases h23.2.2 with hm3 | ⟨hs23, hm23⟩
  · exact Or.inl hm3
  · rcases h12.2.2 with hm2 | ⟨hs12, hm12⟩
    · exact Or.inl (hm23.trans hm2)
    · exact Or.inr ⟨hs23.trans hs12, hm23.trans hm12⟩

theorem stateEnvStep_storeSlot {s : State} (hWF : StorageMap.WF s.storage) (slot val : Word) :
    StateEnvStep s (s.storeSlot slot val) :=
  ⟨storageMapWF_storeSlot hWF slot val, rfl, Or.inl rfl⟩

private theorem snapshotSelf_code_of_some {ctx : Context} {s : State} {ow : OpenWorld}
    (h : s.envWorld? = some ow) :
    (snapshotSelfAccount ctx s).codeBytes =
      ((ow.accounts.get? (wordToAddress ctx.self)).getD default).codeBytes := by
  simp only [snapshotSelfAccount, State.envAccount?, h, Option.bind_some]
  cases ow.accounts.get? (wordToAddress ctx.self) <;> rfl

private theorem snapshotWorld_code_of_envEq {ctx : Context} {s1 s2 : State}
    (henv : s2.envWorld? = s1.envWorld?) (a : Nat) :
    (((snapshotWorld ctx s2).accounts.get? (wordToAddress a)).getD default).codeBytes =
      (((snapshotWorld ctx s1).accounts.get? (wordToAddress a)).getD default).codeBytes := by
  cases h1 : s1.envWorld? with
  | none =>
      have h2 : s2.envWorld? = none := henv.trans h1
      simp only [snapshotWorld, snapshotWorldSeed, h1, h2]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self, Std.TreeMap.getElem?_insert_self]
        simp [snapshotSelfAccount, h1, h2]
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]; simp [hne]
  | some ow =>
      have h2 : s2.envWorld? = some ow := henv.trans h1
      simp only [snapshotWorld, h1, h2]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq]
        cases hm1 : s1.worldMutatedSinceAdoption <;> cases hm2 : s2.worldMutatedSinceAdoption
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
          simp only [Option.getD_some, ← Std.TreeMap.get?_eq_getElem?]
          exact snapshotSelf_code_of_some h2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
          simp only [Option.getD_some, ← Std.TreeMap.get?_eq_getElem?]
          exact (snapshotSelf_code_of_some h1).symm
        · simp only [↓reduceIte]
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert_self, Std.TreeMap.getElem?_insert_self]
          simp only [Option.getD_some]
          rw [snapshotSelf_code_of_some h2, snapshotSelf_code_of_some h1]
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        cases hm1 : s1.worldMutatedSinceAdoption <;> cases hm2 : s2.worldMutatedSinceAdoption <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert, hne]

/-- Re-establish `WorldRel` on `snapshotWorld` across any `StateEnvStep` + `StorageAgrees` + code preservation. -/
theorem worldRel_of_stateEnvStep {w w' : Verity.ContractState} {ctx : Context} {s1 s2 : State}
    (hwr : WorldRel ctx.self w (snapshotWorld ctx s1))
    (hS1 : StorageAgrees w s1) (hS2 : StorageAgrees w' s2)
    (hstep : StateEnvStep s1 s2)
    (hcode : ∀ a, (w'.accountWorld a).code = (w.accountWorld a).code) :
    WorldRel ctx.self w' (snapshotWorld ctx s2) := by
  obtain ⟨hwrSelf, hwrCode⟩ := hwr
  refine ⟨?_, fun a ha => ?_⟩
  · rcases hstep.2.2 with hmut | ⟨hstor, hmut⟩
    · exact worldRel_snapshotWorld_self hS2 (Or.inr hmut) hstep.1
    · cases h1 : s1.envWorld? with
      | none => exact worldRel_snapshotWorld_self hS2 (Or.inl (hstep.2.1.trans h1)) hstep.1
      | some ow =>
          have h2 : s2.envWorld? = some ow := hstep.2.1.trans h1
          cases hm1 : s1.worldMutatedSinceAdoption
          · have hm2 : s2.worldMutatedSinceAdoption = false := hmut.trans hm1
            intro s hs
            have hsw : (w'.storageWords (.slot s)).val = (w.storageWords (.slot s)).val := by
              rw [← hS2 s hs, ← hS1 s hs]; simp [State.loadSlot, hstor]
            have := hwrSelf s hs
            simpa [snapshotWorld, h1, h2, hm1, hm2, hsw] using this
          · exact worldRel_snapshotWorld_self hS2 (Or.inr (hmut.trans hm1)) hstep.1
  · have hce := snapshotWorld_code_of_envEq (ctx := ctx) hstep.2.1 a
    have hw2 := hwrCode a ha
    rw [hcode, ← hw2, hce]

private theorem outRel_returned_storage {X : DCtx} {S' : DScope} {d0 d' : DenoteState}
    {D : List String} {ft rv : Bool} {md : Mode} {rt rt' : Runtime} {vs : List Value}
    (ho : OutRel X S' d0 D ft rv md rt (.continue d') (.returned rt' vs)) :
    StorageAgrees d'.world rt'.state := by
  cases md with
  | entry _ => exact False.elim ho
  | callee _ => exact ho.2.2.1
  | calleePtr _ _ _ => exact ho.2.2.1.2.1

/-- Lift any request-free `StmtOK` whose model side is `mutSafeMStmts` and whose SolidCore side
    satisfies `StateEnvStep` on normal/return exit into `StmtOKA (keepE := true)`. -/
theorem stmtOK_to_mutOKA {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hcs : ∀ rt rt', StorageMap.WF rt.state.storage →
      StmtEvals X.table X.ctx rt cs (.normal rt') → StateEnvStep rt.state rt'.state)
    (hcsRet : ∀ rt rt' vs, StorageMap.WF rt.state.storage →
      StmtEvals X.table X.ctx rt cs (.returned rt' vs) → StateEnvStep rt.state rt'.state) :
    StmtOKA X A gas ans true cap cap S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR.srel
  refine ⟨r, stmtEvals_to_A ans hev, ho, fun _ => ?_⟩
  cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
    rw [hxm] at ho <;> try exact trivial
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.coh hxm
    have hst := hcs rt rt' hR.wf hev
    exact ⟨ho.2.1, hst.1, worldRel_of_stateEnvStep hR.wr hR.srel.storage ho.2.1.storage hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩
  · rename_i d' rt' vs
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.coh hxm
    have hst := hcsRet rt rt' vs hR.wf hev
    exact ⟨hst.1, worldRel_of_stateEnvStep hR.wr hR.srel.storage (outRel_returned_storage ho) hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩

/-- List version of `stmtOK_to_mutOKA`. -/
theorem stmtListOK_to_mutOKA {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hcs : ∀ rt rt', StorageMap.WF rt.state.storage →
      StmtListEvals X.table X.ctx rt cs (.normal rt') → StateEnvStep rt.state rt'.state)
    (hcsRet : ∀ rt rt' vs, StorageMap.WF rt.state.storage →
      StmtListEvals X.table X.ctx rt cs (.returned rt' vs) → StateEnvStep rt.state rt'.state) :
    StmtListOKA X A gas ans true cap cap S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR.srel
  refine ⟨r, stmtListEvals_to_A ans hev, ho, fun _ => ?_⟩
  cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
    rw [hxm] at ho <;> try exact trivial
  · rename_i d' rt'
    simp only [OutRel] at ho
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.coh hxm
    have hst := hcs rt rt' hR.wf hev
    exact ⟨ho.2.1, hst.1, worldRel_of_stateEnvStep hR.wr hR.srel.storage ho.2.1.storage hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩
  · rename_i d' rt' vs
    obtain ⟨hc, ha, hg, hcoh, hfmp⟩ := execStmtList_mutSafe ms hm hR.coh hxm
    have hst := hcsRet rt rt' vs hR.wf hev
    exact ⟨hst.1, worldRel_of_stateEnvStep hR.wr hR.srel.storage (outRel_returned_storage ho) hst hc,
      fun henv a ha160 => by rw [hc]; exact hR.seedCode (hst.2.1.symm.trans henv) a ha160,
      ha.trans hR.adv, hg.trans hR.gasEq, hcoh, hfmp ▸ hR.fmp⟩

end VeritySolidCore.Direct.Bytes
