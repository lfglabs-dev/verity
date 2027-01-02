import Compiler.Proofs.SolidityImport.ProgramLogic

/-! Regression checks for `Compiler.Proofs.SolidityImport.ProgramLogic`:
200-statement opaque segment composition, all terminal outcomes, and negative controls. -/
namespace Compiler.Proofs.SolidityImport.ProgramLogic.Test
open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.SolidityImport Verity.Core

private def fields : List Field := [{ name := "s", ty := .uint256 }]
private def incX : Stmt := .assignVar "x" (.add (.localVar "x") (.literal 1))
private def incS : Stmt := .setStorage "s" (.add (.storage "s") (.literal 1))
private def pre200 (x0 s0 : Nat) (st : DenoteState) : Prop :=
  lookupValue st.bindings "x" = x0 ∧ (st.world.storage 0).val = s0
private def mid200 (x0 s0 : Nat) (st : DenoteState) : Prop :=
  lookupValue st.bindings "x" = x0 + 100 ∧ (st.world.storage 0).val = s0
private def post200 (x0 s0 : Nat) (st : DenoteState) : Prop :=
  lookupValue st.bindings "x" = x0 + 100 ∧ (st.world.storage 0).val = s0 + 100

private theorem find_s_write : findFieldWriteSlots fields "s" = some [0] := rfl
private theorem find_s_resolved :
    findFieldWithResolvedSlot fields "s" = some ({ name := "s", ty := .uint256 }, 0) := rfl

private theorem add_one_word {n : Nat} (hn : n + 1 < Uint256.modulus) :
    (Uint256.ofNat n + Uint256.ofNat (wordNormalize 1)).val = n + 1 := by
  have h1 : wordNormalize 1 = 1 := by decide
  have hn' : n < Uint256.modulus := Nat.lt_of_succ_lt hn
  rw [h1]
  change (n % Uint256.modulus + 1 % Uint256.modulus) % Uint256.modulus = n + 1
  rw [Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt (by omega : 1 < Uint256.modulus), Nat.mod_eq_of_lt hn]

private theorem incX_spec (o : DenoteOracle) (x s : Nat) (hx : x + 1 < Uint256.modulus) :
    Triple o fields (pre200 x s) [incX] (pre200 (x + 1) s) (fun _ => False) :=
  Triple.of_step_continue fun st ⟨hvx, hvs⟩ => by
    refine ⟨{ st with bindings := bindValue st.bindings "x" (x + 1) }, ?_, ?_, hvs⟩
    · simp only [incX, execStmt, evalExpr, hvx]
      let nextVal := (Uint256.ofNat x + Uint256.ofNat (wordNormalize 1)).val
      show StmtOutcome.continue { st with bindings := bindValue st.bindings "x" nextVal } = _
      have hw : nextVal = x + 1 := add_one_word hx
      rw [hw]
    · exact lookup_bind_same st.bindings "x" (x + 1)

private theorem incS_spec (o : DenoteOracle) (x s : Nat) (hs : s + 1 < Uint256.modulus) :
    Triple o fields (pre200 x s) [incS] (pre200 x (s + 1)) (fun _ => False) :=
  Triple.of_step_continue fun st ⟨hvx, hvs⟩ => by
    have hread : readFieldWord st.world { name := "s", ty := .uint256 } 0 = st.world.storage 0 := rfl
    refine ⟨{ st with world := writeUintFieldSlots fields "s" st.world [0] (s + 1) }, ?_, hvx, ?_⟩
    · simp only [incS, execStmt, find_s_write, evalExpr, find_s_resolved, hread, hvs]
      let nextVal := (Uint256.ofNat s + Uint256.ofNat (wordNormalize 1)).val
      show StmtOutcome.continue { st with world := writeUintFieldSlots fields "s" st.world [0] nextVal } = _
      have hw : nextVal = s + 1 := add_one_word hs
      rw [hw]
    · simp only [writeUintFieldSlots, find_s_resolved, writeUintSlots,
        Verity.ContractState.writePhysicalSlots, Verity.ContractState.storage]
      change (Uint256.ofNat (s + 1)).val = s + 1
      exact Nat.mod_eq_of_lt hs

private theorem replicate_incX_spec (o : DenoteOracle) (n x s : Nat)
    (hx : x + n < Uint256.modulus) :
    Triple o fields (pre200 x s) (List.replicate n incX) (pre200 (x + n) s) (fun _ => False) := by
  induction n generalizing x with
  | zero => exact Triple.nil fun _ h => by simpa using h
  | succ k ih =>
      exact Triple.cons (incX_spec o x s (by omega))
        (Triple.conseq (fun _ h => h)
          (fun _ h => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
          (fun _ h => h) (ih (x + 1) (by omega)))

private theorem replicate_incS_spec (o : DenoteOracle) (n x s : Nat)
    (hs : s + n < Uint256.modulus) :
    Triple o fields (pre200 x s) (List.replicate n incS) (pre200 x (s + n)) (fun _ => False) := by
  induction n generalizing s with
  | zero => exact Triple.nil fun _ h => by simpa using h
  | succ k ih =>
      exact Triple.cons (incS_spec o x s (by omega))
        (Triple.conseq (fun _ h => h)
          (fun _ h => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
          (fun _ h => h) (ih (s + 1) (by omega)))

@[irreducible] def segmentX100 : List Stmt := List.replicate 100 incX
@[irreducible] def segmentS100 : List Stmt := List.replicate 100 incS
def rootBody200 : List Stmt := segmentX100 ++ segmentS100

theorem rootBody200_length : rootBody200.length = 200 := by
  rw [rootBody200, List.length_append]
  unfold segmentX100 segmentS100
  simp only [List.length_replicate]

theorem segmentX100_spec (o : DenoteOracle) (x0 s0 : Nat) (hx : x0 + 100 < Uint256.modulus) :
    Triple o fields (pre200 x0 s0) segmentX100 (mid200 x0 s0) (fun _ => False) := by
  unfold segmentX100; exact replicate_incX_spec o 100 x0 s0 hx

theorem segmentS100_spec (o : DenoteOracle) (x0 s0 : Nat) (hs : s0 + 100 < Uint256.modulus) :
    Triple o fields (mid200 x0 s0) segmentS100 (post200 x0 s0) (fun _ => False) := by
  unfold segmentS100; exact replicate_incS_spec o 100 (x0 + 100) s0 hs

/-- Composing the two opaque 100-statement specs takes one rule application with zero unfolding. -/
theorem rootBody200_spec (o : DenoteOracle) (x0 s0 : Nat)
    (hx : x0 + 100 < Uint256.modulus) (hs : s0 + 100 < Uint256.modulus) :
    Triple o fields (pre200 x0 s0) rootBody200 (post200 x0 s0) (fun _ => False) :=
  Triple.seq (segmentX100_spec o x0 s0 hx) (segmentS100_spec o x0 s0 hs)

theorem rootBody200_seq_eq (o : DenoteOracle) (body : List Stmt) (x0 s0 : Nat)
    (hsplit : body = segmentX100 ++ segmentS100)
    (hx : x0 + 100 < Uint256.modulus) (hs : s0 + 100 < Uint256.modulus) :
    Triple o fields (pre200 x0 s0) body (post200 x0 s0) (fun _ => False) :=
  Triple.seq_eq hsplit (segmentX100_spec o x0 s0 hx) (segmentS100_spec o x0 s0 hs)

theorem pre200_inhabited :
    ∃ st : DenoteState, pre200 7 42 st ∧ 7 + 100 < Uint256.modulus ∧ 42 + 100 < Uint256.modulus :=
  ⟨{ world := Verity.defaultState.writePhysicalSlot 0 (Uint256.ofNat 42), bindings := [("x", 7)] },
    ⟨rfl, by decide⟩, by decide, by decide⟩

/-! ## Functional regressions and negative controls -/

theorem nil_preserves_state (o : DenoteOracle) (fs : List Field) (P : DenoteState → Prop) :
    Triple o fs P [] P (fun _ => False) := Triple.nil fun _ h => h

theorem continue_let_binding (o : DenoteOracle) (fs : List Field) (v : Nat)
    {exit : StmtOutcome → Prop} :
    Triple o fs (fun _ => True) [.letVar "k" (.literal v)]
      (fun st => lookupValue st.bindings "k" = wordNormalize v) exit :=
  Triple.of_step_continue fun st _ =>
    ⟨{ st with bindings := bindValue st.bindings "k" (wordNormalize v) }, rfl,
      lookup_bind_same st.bindings "k" (wordNormalize v)⟩

theorem stop_propagates_state (o : DenoteOracle) (fs : List Field) (v : Nat) (suffix : List Stmt) :
    Triple o fs (fun _ => True) ([.letVar "k" (.literal v), .stop] ++ suffix) (fun _ => False)
      (fun out => ∃ fin, out = .stop fin ∧ fin.observedStop = true ∧
        lookupValue fin.bindings "k" = wordNormalize v) :=
  Triple.terminal_append
    (Triple.cons (continue_let_binding o fs v)
      (Triple.of_step_terminal fun st hk =>
        ⟨.stop { st with observedStop := true }, rfl, (fun _ h => by cases h),
          ⟨{ st with observedStop := true }, rfl, rfl, hk⟩⟩))
    suffix

theorem return_propagates_value_and_state (o : DenoteOracle) (fs : List Field) (v : Nat)
    (suffix : List Stmt) :
    Triple o fs (fun _ => True) ([.letVar "k" (.literal v), .return (.localVar "k")] ++ suffix)
      (fun _ => False)
      (fun out => ∃ fin, out = .return (wordNormalize v) fin ∧
        lookupValue fin.bindings "k" = wordNormalize v) :=
  Triple.terminal_append
    (Triple.cons (continue_let_binding o fs v)
      (Triple.of_step_terminal fun st hk =>
        ⟨.return (wordNormalize v) { st with world := st.world.writePhysicalMemoryValue 0 (wordNormalize v) },
          by simp only [execStmt, evalExpr, hk], (fun _ h => by cases h),
          ⟨{ st with world := st.world.writePhysicalMemoryValue 0 (wordNormalize v) }, rfl, hk⟩⟩))
    suffix

theorem revert_propagates (o : DenoteOracle) (suffix : List Stmt) :
    Triple o [] (fun _ => True) ([.setStorage "missing" (.literal 0)] ++ suffix)
      (fun _ => False) (· = .revert) := by
  refine Triple.terminal_append ?_ suffix
  exact Triple.of_terminal fun _ _ => ⟨.revert, rfl, (fun _ h => by cases h), rfl⟩

theorem revertWithData_propagates_bytes (o : DenoteOracle) (fs : List Field) (suffix : List Stmt) :
    Triple o fs (fun _ => True) ([.panicCode (.literal 17)] ++ suffix)
      (fun _ => False) (· = .revertWithData (panicBytes 17)) := by
  refine Triple.terminal_append ?_ suffix
  exact Triple.of_step_terminal fun _ _ =>
    ⟨.revertWithData (panicBytes (wordNormalize 17)), rfl, (fun _ h => by cases h),
      congrArg StmtOutcome.revertWithData (by decide)⟩

theorem conseq_strengthen_weaken (o : DenoteOracle) (fs : List Field) :
    Triple o fs (fun st => lookupValue st.bindings "y" = 1) [.letVar "k" (.literal 5)]
      (fun st => lookupValue st.bindings "k" ≤ 10)
      (fun out => out = .revert ∨ out = .revertWithData []) :=
  Triple.conseq (fun _ _ => trivial) (fun _ hk => by rw [hk]; decide)
    (fun _ h => False.elim h) (continue_let_binding o fs 5 (exit := fun _ => False))

theorem ite_and_forEach_check (o : DenoteOracle) :
    Triple o fields (fun st => (st.world.storage 0).val = 0)
      [.ite (.literal 1) [.forEach "i" (.literal 2) [incS]] []]
      (fun st => (st.world.storage 0).val = 2) (fun _ => False) := by
  refine Triple.ite (fun _ _ h => by cases h) ?_ (Triple.of_continue fun _ ⟨_, h⟩ => by cases h)
  refine Triple.forEach (fun _ => 2) (fun _ k st => (st.world.storage 0).val = k)
    (fun _ _ => by simp only [evalExpr, wordNormalize]; rfl) (fun _ ⟨h0, _⟩ => h0) ?_ (fun _ _ _ h => h)
  intro _ idx hlt
  exact Triple.of_stmt fun s ⟨_, before, hinv, hs⟩ => by
    have hmod : 2 < Uint256.modulus := by decide
    have hstep := incS_spec o (lookupValue s.bindings "x") idx (by omega)
    have hrun := hstep.run s ⟨rfl, by simpa [hs] using hinv⟩
    rw [SolidityImport.exec_singleton] at hrun
    cases hres : execStmt o fields s incS with
    | «continue» after =>
        have hcont : pre200 (lookupValue s.bindings "x") (idx + 1) after := by
          simpa [hres, LoopOutcomePost] using hrun
        exact hcont.2
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid => simp [hres, LoopOutcomePost] at hrun

/-- Negative control (semantic): a composition rule dropping terminal exits of the prefix is unsound. -/
theorem not_triple_seq_ignoring_terminal_exit (o : DenoteOracle) (fs : List Field) :
    ¬ Triple o fs (fun _ => True) ([.panicCode (.literal 1)] ++ [.letVar "x" (.literal 1)])
      (fun _ => True) (fun _ => False) := fun h =>
  h.run { world := Verity.defaultState, bindings := [] } trivial

/-- Negative control (type-level): `Triple.seq` rejects mismatched intermediate or exit predicates. -/
theorem rejects_mismatched_mid_or_exit (o : DenoteOracle) (fs : List Field)
    (P M1 M2 Q : DenoteState → Prop) (E1 E2 : StmtOutcome → Prop) (s1 s2 : List Stmt)
    (h1 : Triple o fs P s1 M1 E1) (h2 : Triple o fs M2 s2 Q E2) : True := by
  fail_if_success exact Triple.seq h1 h2
  have _ := h1; have _ := h2; trivial

end Compiler.Proofs.SolidityImport.ProgramLogic.Test
