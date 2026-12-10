import VeritySolidCore.Direct.D15b.Cert2Sound
import VeritySolidCore.Direct.Bytes.CertModSound

/-!
# D15b: Top-Level Entry Soundness Theorems

Proves the three top-level soundness theorems for D15b certificates:
- `directCert2_sound` (and `directCert2_soundT`): `chkFn2 st c body cfn = true → DirectAgrees ...`
- `directCertA2_sound`: `chkFnA2 st c body cfn = true → DirectAgreesE ...` (OZ-restricted void functions)
- `structView_sound`: `chkStructView st c body cfn = true → DirectAgrees ...` (`k`-word struct views)

Every theorem and helper lemma is kept ≤ 48 lines.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

private theorem frame_assign_lookup_ne {x r : String} {v : Value} (hne : x ≠ r) :
    ∀ {f f' : Frame}, Frame.assign? f x v = some f' → Frame.lookup? f' r = Frame.lookup? f r
  | [], _, h => by simp [Frame.assign?] at h
  | p :: ps, f', h => by
      simp only [Frame.assign?] at h
      split at h
      · cases h; rename_i hpx
        rw [Frame.lookup?, Frame.lookup?, if_neg (hpx ▸ hne), if_neg (hpx ▸ hne)]
      · cases hps : Frame.assign? ps x v with
        | none => simp [hps] at h
        | some ps' =>
          rw [hps] at h; cases h; simp only [Frame.lookup?]
          split <;> [rfl; exact frame_assign_lookup_ne hne hps]

private theorem localEnv_assign_lookup_ne {x r : String} {v : Value} (hne : x ≠ r) :
    ∀ {L L' : LocalEnv}, LocalEnv.assign? L x v = some L' →
      LocalEnv.lookup? L' r = LocalEnv.lookup? L r
  | [], _, h => by simp [LocalEnv.assign?] at h
  | f :: fs, L', h => by
      simp only [LocalEnv.assign?] at h
      cases hf : Frame.assign? f x v with
      | some f' =>
        rw [hf] at h; cases h
        simp [LocalEnv.lookup?, frame_assign_lookup_ne hne hf]
      | none =>
        rw [hf] at h
        cases hfs : LocalEnv.assign? fs x v with
        | none => simp [hfs] at h
        | some fs' =>
          rw [hfs] at h; cases h
          simp [LocalEnv.lookup?, localEnv_assign_lookup_ne hne hfs]

private theorem assignLocal_nonMem_lookup_ne {rt rt' : Runtime} {x r : String} {val : Value}
    (hne : x ≠ r) (hnm : val.isMemoryObject = false) (hnr : ∀ id, val ≠ Value.memoryRef id)
    (hns1 : ∀ a, val ≠ Value.storageRef a) (hns2 : ∀ a b, val ≠ Value.storageSlotRef a b)
    (ha : rt.assignLocalRefAware? x val = some rt') :
    rt'.lookupLocal? r = rt.lookupLocal? r := by
  have ha' : rt.assignLocal? x val = some rt' := by
    unfold Runtime.assignLocalRefAware? at ha
    cases val with
    | storageRef a => exact absurd rfl (hns1 a)
    | storageSlotRef a b => exact absurd rfl (hns2 a b)
    | _ => exact ha
  unfold Runtime.assignLocal? at ha'
  split at ha'
  · cases val with
    | memoryRef id => exact absurd rfl (hnr id)
    | _ => simp [hnm] at ha'
  · split at ha'
    · split at ha'
      · rename_i hL; cases ha'; exact localEnv_assign_lookup_ne hne hL
      · cases ha'
    · cases ha'
  · cases ha'

private theorem binaryOp_bitAnd_nonMem {chk : Bool} {v0 v1 res : Value}
    (h : BinaryOp.apply chk .bitAnd v0 v1 = Except.ok res) :
    res.isMemoryObject = false ∧ (∀ id, res ≠ Value.memoryRef id) ∧
    (∀ a, res ≠ Value.storageRef a) ∧ (∀ a b, res ≠ Value.storageSlotRef a b) := by
  unfold BinaryOp.apply at h
  cases h1 : v0.forceAbiLazy with | error _ => simp [h1, Bind.bind, Except.bind] at h | ok a =>
  cases h2 : v1.forceAbiLazy with | error _ => simp [h1, h2, Bind.bind, Except.bind] at h | ok b =>
  simp only [h1, h2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  split at h; · cases h
  rename_i r0 hres
  have hr0 : (∃ w, r0 = Value.word w) ∨ (∃ w, r0 = Value.int w) := by
    split at hres
    · split at hres; · cases hres
      rename_i w _; cases hres; exact Or.inl ⟨w, rfl⟩
    · simp [BinaryOp.applySignedWord] at hres; exact Or.inr ⟨_, hres.symm⟩
    · simp [BinaryOp.applySignedWord] at hres; exact Or.inr ⟨_, hres.symm⟩
    · simp [BinaryOp.applySignedWord] at hres; exact Or.inr ⟨_, hres.symm⟩
    · cases hres
  cases h
  rcases hr0 with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> split <;> simp [Value.isMemoryObject]

private theorem eval_bitAnd_var_word_locals {ctx : Context} {rt rt1 : Runtime}
    {y : String} {m : Nat} {val : Value} {f : Nat}
    (hf : Expr.evalFuel f ctx rt (.binary .bitAnd (.var y) (.word m)) = pure (val, rt1)) :
    (val.isMemoryObject = false ∧ (∀ id, val ≠ Value.memoryRef id) ∧
      (∀ a, val ≠ Value.storageRef a) ∧ (∀ a b, val ≠ Value.storageSlotRef a b)) ∧
    rt1.locals = rt.locals := by
  cases f with | zero => simp [Expr.evalFuel, solidcore_simps] at hf; cases hf | succ f =>
  cases f with | zero => simp [Expr.evalFuel, solidcore_simps] at hf; cases hf | succ f =>
  simp only [Expr.evalFuel, solidcore_simps] at hf
  cases hsb : rt.lookupStorageBase? y with
  | some base =>
    rw [hsb] at hf
    cases hld : Runtime.loadStorageBasePath ctx rt base [] with
    | error _ => simp [hld, solidcore_simps] at hf; cases hf
    | ok v0 =>
      simp only [hld, solidcore_simps] at hf
      cases hba : BinaryOp.apply ctx.checked .bitAnd v0 (Value.word (normWord m)) with
      | error _ => simp [hba, solidcore_simps] at hf; cases hf
      | ok res => simp only [hba, solidcore_simps] at hf; cases hf; exact ⟨binaryOp_bitAnd_nonMem hba, rfl⟩
  | none =>
    rw [hsb] at hf
    cases hlk : rt.lookupLocal? y with
    | none => simp [hlk, solidcore_simps] at hf; cases hf
    | some v0 =>
      rw [hlk] at hf
      cases hdr : rt.derefMemoryValue v0 with
      | error _ => simp [hdr, solidcore_simps] at hf; cases hf
      | ok v1 =>
        simp only [hdr, solidcore_simps] at hf
        cases hba : BinaryOp.apply ctx.checked .bitAnd v1 (Value.word (normWord m)) with
        | error _ => simp [hba, solidcore_simps] at hf; cases hf
        | ok res => simp only [hba, solidcore_simps] at hf; cases hf; exact ⟨binaryOp_bitAnd_nonMem hba, rfl⟩

private theorem castUintCleanup_nonMem {checked : Bool} {w : Nat} {v res : Value}
    (h : uintCleanup? checked w v = Except.ok res) :
    res.isMemoryObject = false ∧ (∀ id, res ≠ Value.memoryRef id) ∧
    (∀ a, res ≠ Value.storageRef a) ∧ (∀ a b, res ≠ Value.storageSlotRef a b) := by
  simp only [uintCleanup?, uintCast?, Bind.bind, Except.bind] at h
  cases hf1 : v.forceAbiLazy with
  | error _ => simp [hf1] at h
  | ok v1 =>
    simp only [hf1] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    cases hf2 : v1.forceAbiLazy with
    | error _ => simp [hf2] at h
    | ok v2 =>
      simp only [hf2] at h
      split at h <;> try cases h
      exact ⟨rfl, nofun, nofun, nofun⟩

private theorem eval_uintCleanup_var_locals {ctx : Context} {rt rt1 : Runtime}
    {y : String} {w f : Nat} {val : Value}
    (hf : Expr.evalFuel f ctx rt (.castOp .uintCleanup w (.var y)) = pure (val, rt1)) :
    (val.isMemoryObject = false ∧ (∀ id, val ≠ Value.memoryRef id) ∧
     (∀ a, val ≠ Value.storageRef a) ∧ (∀ a b, val ≠ Value.storageSlotRef a b)) ∧
    rt1.locals = rt.locals := by
  cases f with | zero => simp [Expr.evalFuel, solidcore_simps] at hf; cases hf | succ f =>
  cases f with | zero => simp [Expr.evalFuel, solidcore_simps] at hf; cases hf | succ f =>
  simp only [Expr.evalFuel, solidcore_simps] at hf
  cases hsb : rt.lookupStorageBase? y with
  | some base =>
    rw [hsb] at hf
    cases hld : Runtime.loadStorageBasePath ctx rt base [] with
    | error _ => simp [hld, solidcore_simps] at hf; cases hf
    | ok v0 =>
      simp only [hld, solidcore_simps] at hf
      cases hca : uintCleanup? ctx.checked w v0 with
      | error _ => simp [hca, solidcore_simps] at hf; cases hf
      | ok res => simp only [hca, solidcore_simps] at hf; cases hf; exact ⟨castUintCleanup_nonMem hca, rfl⟩
  | none =>
    rw [hsb] at hf
    cases hlk : rt.lookupLocal? y with
    | none => simp [hlk, solidcore_simps] at hf; cases hf
    | some v0 =>
      rw [hlk] at hf
      cases hdr : rt.derefMemoryValue v0 with
      | error _ => simp [hdr, solidcore_simps] at hf; cases hf
      | ok v1 =>
        simp only [hdr, solidcore_simps] at hf
        cases hca : uintCleanup? ctx.checked w v1 with
        | error _ => simp [hca, solidcore_simps] at hf; cases hf
        | ok res => simp only [hca, solidcore_simps] at hf; cases hf; exact ⟨castUintCleanup_nonMem hca, rfl⟩

private theorem storeStorageField_locals {ctx : Context} {rt rt' : Runtime} {name : String} {val : Value}
    (h : Runtime.storeStorageField ctx rt name val = Except.ok rt') : rt'.locals = rt.locals := by
  unfold Runtime.storeStorageField at h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  all_goals (split at h <;> cases h; rfl)

private theorem storeStorageFieldWithDeepClear_locals {ctx : Context} {rt rt' : Runtime}
    {name : String} {val : Value}
    (h : Runtime.storeStorageFieldWithDeepClear ctx rt name val = Except.ok rt') :
    rt'.locals = rt.locals := by
  unfold Runtime.storeStorageFieldWithDeepClear at h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · exact storeStorageField_locals h

private theorem storeStorageBasePathWithDeepClear_locals {ctx : Context} {rt rt' : Runtime}
    {base : StorageBase} {idxs : List Value} {val : Value}
    (h : Runtime.storeStorageBasePathWithDeepClear ctx rt base idxs val = Except.ok rt') :
    rt'.locals = rt.locals := by
  unfold Runtime.storeStorageBasePathWithDeepClear at h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h; rfl

private theorem resolveWrite_var_nonMem_lookup_ne {ctx : Context} {rt rt1 rt' : Runtime}
    {x r : String} {val : Value} (hne : x ≠ r)
    (hnm : val.isMemoryObject = false ∧ (∀ id, val ≠ Value.memoryRef id) ∧
      (∀ a, val ≠ Value.storageRef a) ∧ (∀ a b, val ≠ Value.storageSlotRef a b))
    (hw : (do
        let __do_lift ← ((LValue.var x).resolveWithRuntime ctx rt1).caught
        match __do_lift with
        | Except.ok (resolved, runtime'') =>
          match ResolvedLValue.write ctx runtime'' resolved val with
          | Except.ok updated => pure (Result.normal updated)
          | Except.error err => pure (Result.reverted rt err)
        | Except.error err => pure (Result.reverted rt err)) = pure (Result.normal rt')) :
    rt'.lookupLocal? r = rt1.lookupLocal? r := by
  simp only [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
    SolI.caught, solidcore_simps] at hw
  cases hsb : rt1.lookupStorageBase? x with
  | some base =>
    rw [hsb] at hw; cases base <;> simp only [ResolvedLValue.write, solidcore_simps] at hw
    · cases hst : Runtime.storeStorageFieldWithDeepClear ctx rt1 _ val with
      | error _ => rw [hst] at hw; simp only [solidcore_simps] at hw; cases hw
      | ok rt2 => rw [hst] at hw; simp only [solidcore_simps] at hw; cases hw; simp [Runtime.lookupLocal?, storeStorageFieldWithDeepClear_locals hst]
    · cases hst : Runtime.storeStorageBasePathWithDeepClear ctx rt1 (StorageBase.slot _ _) [] val with
      | error _ => rw [hst] at hw; simp only [solidcore_simps] at hw; cases hw
      | ok rt2 => rw [hst] at hw; simp only [solidcore_simps] at hw; cases hw; simp [Runtime.lookupLocal?, storeStorageBasePathWithDeepClear_locals hst]
  | none =>
    rw [hsb] at hw
    cases hlk : rt1.lookupLocal? x with
    | none => rw [hlk] at hw; simp only [solidcore_simps] at hw; cases hw
    | some _ =>
      rw [hlk] at hw; simp only [ResolvedLValue.write, solidcore_simps] at hw
      cases ha : rt1.assignLocal? x val with
      | none => rw [ha] at hw; simp only [solidcore_simps] at hw; cases hw
      | some rt2 =>
        rw [ha] at hw; simp only [solidcore_simps] at hw; cases hw
        have ha' : rt1.assignLocalRefAware? x val = some rt' := by
          unfold Runtime.assignLocalRefAware?
          cases val with
          | storageRef a => exact absurd rfl (hnm.2.2.1 a)
          | storageSlotRef a b => exact absurd rfl (hnm.2.2.2 a b)
          | _ => exact ha
        exact assignLocal_nonMem_lookup_ne hne hnm.1 hnm.2.1 hnm.2.2.1 hnm.2.2.2 ha'

private theorem assign_cleanup_step {ctx : Context} {rt rt' : Runtime}
    {x r : String} {rhs : CExpr} {f : Nat} {v : Value} (hne : x ≠ r) (hlk : rt.lookupLocal? r = some v)
    (heval : ∀ val rt1, Expr.evalFuel f ctx rt rhs = pure (val, rt1) →
      (val.isMemoryObject = false ∧ (∀ id, val ≠ Value.memoryRef id) ∧
       (∀ a, val ≠ Value.storageRef a) ∧ (∀ a b, val ≠ Value.storageSlotRef a b)) ∧
      rt1.locals = rt.locals)
    (hbranch : (do
      let __do_lift ← (Expr.evalFuel f ctx rt rhs).caught
      match __do_lift with
      | Except.ok (value, runtime') => do
        let __do_lift ← ((LValue.var x).resolveWithRuntime ctx runtime').caught
        match __do_lift with
        | Except.ok (resolved, runtime'') =>
          match ResolvedLValue.write ctx runtime'' resolved value with
          | Except.ok updated => pure (Result.normal updated)
          | Except.error err => pure (Result.reverted rt err)
        | Except.error err => pure (Result.reverted rt err)
      | Except.error err => pure (Result.reverted rt err)) = pure (Result.normal rt')) :
    rt'.lookupLocal? r = some v := by
  cases he : Expr.evalFuel f ctx rt rhs with
  | request _ _ => simp [he, SolI.caught, solidcore_simps] at hbranch; cases hbranch
  | done er =>
    cases er with
    | error e => cases e <;> simp [he, SolI.caught, solidcore_simps] at hbranch <;> cases hbranch
    | ok p =>
      obtain ⟨val, rt1⟩ := p; simp only [he, SolI.caught, solidcore_simps] at hbranch
      obtain ⟨hnm, hloc1⟩ := heval val rt1 he
      have h2 := resolveWrite_var_nonMem_lookup_ne hne hnm hbranch
      rw [h2]; simpa [Runtime.lookupLocal?, hloc1] using hlk

private theorem assign_cleanup_other_lookup {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {x y r : String} {m : Nat} {v : Value} {f : Nat}
    (hne : x ≠ r) (hlk : rt.lookupLocal? r = some v)
    (hf : Stmt.eval f table ctx rt (.assign (.var x) (.binary .bitAnd (.var y) (.word m))) = pure (.normal rt')) :
    rt'.lookupLocal? r = some v := by
  cases f with | zero => simp [Stmt.eval, solidcore_simps] at hf; cases hf | succ f =>
  simp only [Stmt.eval, Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel,
    Expr.eval, Bool.false_eq_true, ↓reduceIte, solidcore_simps] at hf
  split at hf
  · cases he : Expr.evalFuel ((Expr.binary .bitAnd (.var y) (.word m)).orderFuel + 1) ctx rt
        (.binary .bitAnd (.var y) (.word m)) with
    | request _ _ => simp [he, SolI.caught, solidcore_simps] at hf; cases hf
    | done er =>
      cases er with
      | error e => cases e <;> simp [he, SolI.caught, solidcore_simps] at hf <;> cases hf
      | ok p =>
        obtain ⟨val, rt1⟩ := p; simp only [he, SolI.caught, solidcore_simps] at hf
        obtain ⟨hnm, hloc1⟩ := eval_bitAnd_var_word_locals he
        have h2 := resolveWrite_var_nonMem_lookup_ne hne hnm hf
        rw [h2]; simpa [Runtime.lookupLocal?, hloc1] using hlk
  · exact assign_cleanup_step hne hlk (fun _ _ => eval_bitAnd_var_word_locals) hf

private theorem assign_uintCleanup_other_lookup {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {x y r : String} {w : Nat} {v : Value} {f : Nat}
    (hne : x ≠ r) (hlk : rt.lookupLocal? r = some v)
    (hf : Stmt.eval f table ctx rt (.assign (.var x) (.castOp .uintCleanup w (.var y))) = pure (.normal rt')) :
    rt'.lookupLocal? r = some v := by
  cases f with | zero => simp [Stmt.eval, solidcore_simps] at hf; cases hf | succ f =>
  simp only [Stmt.eval, Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel,
    Expr.eval, Bool.false_eq_true, ↓reduceIte, solidcore_simps] at hf
  split at hf
  · cases he : Expr.evalFuel ((Expr.castOp .uintCleanup w (.var y)).orderFuel + 1) ctx rt
        (.castOp .uintCleanup w (.var y)) with
    | request _ _ => simp [he, SolI.caught, solidcore_simps] at hf; cases hf
    | done er =>
      cases er with
      | error e => cases e <;> simp [he, SolI.caught, solidcore_simps] at hf <;> cases hf
      | ok p =>
        obtain ⟨val, rt1⟩ := p; simp only [he, SolI.caught, solidcore_simps] at hf
        obtain ⟨hnm, hloc1⟩ := eval_uintCleanup_var_locals he
        have h2 := resolveWrite_var_nonMem_lookup_ne hne hnm hf
        rw [h2]; simpa [Runtime.lookupLocal?, hloc1] using hlk
  · exact assign_cleanup_step hne hlk (fun _ _ => eval_uintCleanup_var_locals) hf

private theorem csProPreservesRet_eval {table : FunctionTable} {ctx : Context} {r : String}
    {v : Value} :
    ∀ {csPro : List CStmt} {f : Nat} {rt rt1 : Runtime},
      csProPreservesRet r csPro = true →
      rt.lookupLocal? r = some v →
      Stmt.evalList f table ctx rt csPro = pure (.normal rt1) →
      rt1.lookupLocal? r = some v
  | [], _, _, _, _, hlk, hf => by
      simp only [Stmt.evalList, solidcore_simps] at hf; cases hf; exact hlk
  | s :: rest, f, rt, rt1, hok, hlk, hf => by
      unfold csProPreservesRet at hok
      split at hok <;> try contradiction
      · rename_i rest' heq; cases heq
        cases f with | zero => simp [Stmt.evalList, Stmt.eval, solidcore_simps] at hf; cases hf | succ f =>
        simp only [Stmt.evalList, Stmt.eval, solidcore_simps] at hf
        exact csProPreservesRet_eval (csPro := rest) hok hlk hf
      · rename_i x y m rest' heq; cases heq
        simp only [Bool.and_eq_true, bne_iff_ne] at hok
        simp only [Stmt.evalList, solidcore_simps] at hf
        cases h1 : Stmt.eval f table ctx rt (.assign (.var x) (.binary .bitAnd (.var y) (.word m))) with
        | request _ _ => simp [h1, solidcore_simps] at hf; cases hf
        | done er =>
          cases er with
          | error _ => simp [h1, solidcore_simps] at hf; cases hf
          | ok r1 =>
            rw [h1] at hf
            cases r1 <;> simp [solidcore_simps] at hf <;> try cases hf
            rename_i rt'
            exact csProPreservesRet_eval (csPro := rest) hok.2 (assign_cleanup_other_lookup hok.1 hlk h1) hf
      · rename_i x w y rest' heq; cases heq
        simp only [Bool.and_eq_true, bne_iff_ne] at hok
        simp only [Stmt.evalList, solidcore_simps] at hf
        cases h1 : Stmt.eval f table ctx rt (.assign (.var x) (.castOp .uintCleanup w (.var y))) with
        | request _ _ => simp [h1, solidcore_simps] at hf; cases hf
        | done er =>
          cases er with
          | error _ => simp [h1, solidcore_simps] at hf; cases hf
          | ok r1 =>
            rw [h1] at hf
            cases r1 <;> simp [solidcore_simps] at hf <;> try cases hf
            rename_i rt'
            exact csProPreservesRet_eval (csPro := rest) hok.2 (assign_uintCleanup_other_lookup hok.1 hlk h1) hf

private theorem csProPreservesRet_sound {table : FunctionTable} {ctx : Context} {r : String}
    {v : Value} {csPro : List CStmt} {rt rt1 : Runtime}
    (hok : csProPreservesRet r csPro = true) (hlk : rt.lookupLocal? r = some v)
    (hev : StmtListEvals table ctx rt csPro (.normal rt1)) :
    rt1.lookupLocal? r = some v := by
  obtain ⟨n, hn⟩ := hev
  exact csProPreservesRet_eval hok hlk hn

private theorem body_split2 {g : Option (List (Nat × Nat))} {fmp void : Bool} {body rest : List MStmt}
    (hp : chkPrologue g fmp body = some rest)
    (hv : (!void || (rest.getLast?.map MSV.isStop == some true)) = true) :
    body = prologueOf g fmp ++ ((if void then rest.dropLast else rest) ++ (if void then [.stop] else [])) := by
  have h1 := chkPrologue_eq hp
  cases void with
  | false => simpa using h1
  | true =>
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq, Option.map_eq_some_iff] at hv
    obtain ⟨last, hlast, his⟩ := hv
    have hst : last = .stop := by cases last <;> simp [MSV.isStop] at his; rfl
    subst hst; simpa [← split_last hlast] using h1

private theorem entry_init_srel {X : DCtx} {cfn : FunctionDef} {ls : List LocalLink}
    {guards : Option (List (Nat × Nat))} {fmp : Bool} {sa : List Nat}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world X.ctx)
    (hArgs : ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hpar : paramsOKB ls cfn.params = true) (hnd : (cfn.params.map (·.name)).Nodup)
    (hgd : guardsOKB guards ls = true)
    (hImm : ∀ ib ∈ X.imms, ImmAgrees X.ctx cs imm ib.1 ib.2) (hev0 : X.ev0 = cs.events)
    (himmM : X.imm0 = cs.immutables) (hT : X.usesTime = true → TimeAgrees world X.ctx)
    (hCB : X.cleanBoolSlots = true → CleanBoolSlots world) (hSA : ∀ s ∈ sa, SmallArraySlot world s) :
    ∃ d1, execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) (prologueOf guards fmp) = .continue d1 ∧
      cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) ∧
      SRel X { locals := ls, fmp := if guards.isSome && fmp then some 128 else none, smallArr := sa }
        d1 d1 (Core.entryRuntime X.ctx cs (bindFrame cfn.params ws ++ cfn.returnDefaultBindings)) := by
  obtain ⟨d1, hpro, hw, hb, herr, hsnd, hthis, himm, hev, hts, hfmp⟩ :=
    prologue_exec (oracle := X.oracle) (fields := X.fields) (errs := X.errs) (bindings := bindings)
      (bc := bc) (imm := imm) (g := guards) (fmp := fmp) (fun gs h => guardsPass_of (by simpa [guardsOKB, h] using hgd) hArgs hCd)
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by
    simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs]
  have hR := initial_sRel (X := X) (ls := ls) (fmp := if guards.isSome && fmp then some 128 else none) (sa := sa)
    hw hS herr (fun l hl => by rw [hb]; exact lookup_bindFrame (rest := cfn.returnDefaultBindings) hpar hArgs hnd l hl)
    ⟨by rw [hsnd]; exact hEnv.sender, by rw [hthis]; exact hEnv.self, fun ht => by rw [hts]; exact hT ht⟩
    ⟨himmM.symm, fun ib hib => by unfold ImmOK; rw [himm, himmM]; exact hImm ib hib⟩ hev hev0
    (fun fp hfp => by split at hfp <;> simp_all) hCB hSA
  exact ⟨d1, hpro, hFrame, hR⟩

/-- Tree-level soundness of `chkFn2`. -/
theorem directCert2_soundT {st : DStatic} {c : DFnCert2} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFn2 st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgreesT oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx cs (ws.map Value.word) := by
  let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, c.assume.cleanBoolSlots⟩
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, rfl, hAK⟩
  unfold chkFn2 at hc; split at hc; · cases hc
  rename_i rest hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hchk⟩, hret⟩, hvoid⟩, hpar⟩, hnd⟩, hpay⟩, hgd⟩ := hc
  obtain ⟨d1, hpro, hFrame, hR⟩ := entry_init_srel (X := X) hS hEnv hArgs hCd hpar hnd hgd hImm rfl rfl hT hCB hSA
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hend : EndOK c.void cfn (if c.void then [.stop] else []) c.rets (c.rets.map retSpec) :=
    ⟨retsOKB_sound hret, fun h => ⟨by simp [h], by simpa [h] using hvoid⟩, fun h => by simp [h]⟩
  rw [body_split2 hp hv]; obtain ⟨o, ho, hoo⟩ := Option.map_eq_some_iff.mp hchk
  simp only [Prod.mk.injEq] at hoo; have hB := chkStmt2_sound hX ho; rw [hoo.1, hoo.2] at hB
  exact directAgreesT_of_entry hpro (by simpa only [Bool.and_eq_true] using hR) hAcc hFrame hB hend hS rfl

/-- **Soundness of `chkFn2`.** -/
theorem directCert2_sound {st : DStatic} {c : DFnCert2} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFn2 st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors,
      ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events,
      EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm
      ctx cs (ws.map Value.word) :=
  (directCert2_soundT hc hS hEnv hV0 hL hArgs hCd hK hE hErr hImm hEv hSub hT hWK hCB hAK hSA).direct

private theorem postPrologue_modAgrees2_gen {st : DStatic} {c : DFnCertA2} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {ls : List LocalLink}
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings bs1 : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (hLks : ∀ l ∈ ls, Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
      some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false)
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    let d1 := { initState st.errs world bindings ⟨some A, some gas⟩ imm with
      world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
    let fr0 := bindFrame cfn.params ws ++ cfn.returnDefaultBindings
    ModAgrees oracle st.fields st.errs st.P ans st.table ctx T.modT.fnCheck.body
      (ozModSlice amSlot rawField) ls d1 (Bytes.entryRuntime ctx cs fr0) fr0 := by
  intro d1 fr0
  have hS1 : StorageAgrees d1.world (Bytes.entryRuntime ctx cs fr0).state := fun s hs => by
    simpa [d1, initState, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
      Bytes.entryRuntime, State.loadSlot] using storageAgrees_begin hS s hs
  have hwr1 : WorldRel ctx.self d1.world (snapshotWorld ctx (Bytes.entryRuntime ctx cs fr0).state) :=
    worldRel_writePhysicalMemoryValue (worldRel_beginTransaction (worldRel_entryRuntime hS hWF hwr))
  have hCd1 : CalldataAgrees d1.world ctx := by
    have h := calldataAgrees_beginTransaction hCdA; exact ⟨h.size, h.bytes, h.zeroPast, h.small⟩
  have hE1 : EnvAgrees d1.world ctx := by
    have h := envAgrees_beginTransaction hEnv; exact ⟨h.sender, h.value, h.self, h.checked⟩
  exact ozModSlice_modAgrees T hraw (coherent_install _ _) (memAllocInv_init _) rfl rfl hCorr hEvA
    hS1 hwr1 hCd1 rfl hE1 rfl rfl hLks hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns rfl hRange

private theorem preRetLinks2_ok {c : DFnCertA} {cfn : FunctionDef} {ws : List Nat}
    {bindings bs1 : Env} (hpar : paramsOKA c.params cfn.params = true)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧
      b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpre : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false)
    (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets)
    (hnmP : ∀ l ∈ c.params, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1" ∧ isOzModTemp l.m = false)
    (hin : ∀ r ∈ c.preRets, lookupValue bs1 r = 0)
    (hout : ∀ x, x ∉ c.preRets → lookupValue bs1 x = lookupValue bindings x) :
    (∀ l ∈ preRetLinks c,
      Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
        some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false) ∧
    (∀ l ∈ preRetLinks c, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") := by
  have hndP := (List.nodup_append.mp hnd).1
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true :=
    List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar hArgs hndP l hl
      rw [hout l.m (hdisjP l hl)]; exact ⟨h1, h2, (hnmP l hl).2.2⟩
    · simp only [List.mem_map] at hl; obtain ⟨r, hr, rfl⟩ := hl
      obtain ⟨b, hb, rfl, hnf⟩ := hpre r hr
      have hdef := lookup_default (ws := ws) hRets hnd hsr hb
      rw [hin b.name hr]
      exact ⟨by simpa [LocalLink.val, namedVal_word hnf] using hdef, by simp, (hretAll b hb).2.2.2⟩
  · rcases List.mem_append.mp hl with hl | hl
    · exact ⟨(hnmP l hl).1, (hnmP l hl).2.1⟩
    · simp only [List.mem_map] at hl; obtain ⟨r, hr, rfl⟩ := hl
      obtain ⟨b, hb, rfl, _⟩ := hpre r hr
      exact ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩

private structure DirectA2Env (st : DStatic) (c : DFnCertA2) (body : List MStmt) (cfn : FunctionDef)
    (amSlot gas : Nat) (rawField nAM nAuth nCC : String) (oracle : DenoteOracle) (ctx : Context)
    (world : Verity.ContractState) (bindings : Env) (imm : String → Verity.Core.Uint256)
    (cs : State) (ws : List Nat) (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey)
    (ans : Answerer) (decl : ErrorDecl) : Type where
  T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC
  hSlice : ((body.drop (prologueOf (some c.guards) true).length).drop c.preRets.length).take c.slLen = ozModSlice amSlot rawField
  hraw : RawField st.fields rawField
  hS : StorageAgrees world cs
  hWF : StorageMap.WF cs.storage
  hEnv : EnvAgrees world ctx
  hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws
  hCdA : CalldataAgrees world ctx
  hwr : WorldRel ctx.self world (snapshotWorld ctx cs)
  hCorr : EnvCorr ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl
  hefields : decl.fields = [Ty.address]
  hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] }
  hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩]
  hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816
  hmemLim : ctx.memoryAllocationLimit? = none
  hns : ctx.selfDispatch? = none
  hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit

private theorem directCertA2_void_sound {st : DStatic} {c : DFnCertA2} {body rest : List MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {cls : List CStmt}
    {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (E : DirectA2Env st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest) (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) = .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hpreE : c.preRets = []) (hret : cfn.returns = []) (hnd : (cfn.params.map (·.name)).Nodup)
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true)
    (hchk : ((chkStmt2 { st with checked := true } c.assume { locals := c.params, smallArr := c.assume.smallArraySlots }
      (.entry []) c.body ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (((body.drop (prologueOf (some c.guards) true).length).drop c.preRets.length).take c.slLen) = .continue dM → SmallArraySlot dM.world s) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  let base : DFnCertA := { guards := c.guards, nMS := c.nMS, nMD := c.nMD, nCheck := c.nCheck, slLen := c.slLen, params := c.params, rets := c.rets, preRets := c.preRets, assume := c.assume, body := .skip }
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hok : ∀ sM : State, StmtOK (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime)
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (base.post body) post := fun sM => by
    have hB := chkStmt2_sound (hConf sM) ho; rw [hrv] at hB
    simpa only [DFnCertA.post, DFnCertA.rest, chkPrologue_eq hp, List.drop_left, base, hpreE, List.length_nil, List.drop_zero] using hB
  have hSl : base.slice body = ozModSlice amSlot rawField := E.hSlice
  rw [body_splitA (c := base) hp hpreE hk hl]
  exact restricted_agrees E.T.modT hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd) hAcc hFrame hret
    (hSl ▸ postPrologue_modAgrees2_gen (c := c) (cfn := cfn) (gas := gas) (imm := imm) (bindings := bindings) (ls := c.params) (bs1 := bindings) E.T E.hraw
        (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
        E.hS E.hWF E.hEnv E.hCdA E.hwr E.hCorr E.hEvA E.hedecl E.hefields E.hUnauthCore E.hUnauthModel E.hErrSel E.hmemLim E.hns E.hRange)
    hok (fun l hl => (hnm l hl).1) E.hS hT (fun dM hsl s hs => hSA s hs bindings dM hsl)

private theorem directCertA2_ret_sound {st : DStatic} {c : DFnCertA2} {body rest rest1 : List MStmt}
    {es : List MExpr} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl} {o : SOut}
    (E : DirectA2Env st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest) (hpr : chkPreRets c.preRets rest = some rest1)
    (hl : (rest1.getLast? >>= MSV.returnValues?) = some es) (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) = .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hk : c.slLen < rest1.length) (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpreAll : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false) (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets)
    (ho : chkStmt2 { st with checked := true } c.assume { namedScope (c.params ++ c.preRets.map fun r => ⟨r, r, 1, false⟩) cfn.returns with smallArr := c.assume.smallArraySlots }
      (.entry (c.rets.map retSpec)) c.body ((rest1.drop c.slLen).dropLast) post = some o)
    (hrv : o.rv = false) (hd : declsOf post = []) (hft : o.ft = true → namedLinksB o.S cfn.returns es (c.rets.map retSpec) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (((body.drop (prologueOf (some c.guards) true).length).drop c.preRets.length).take c.slLen) = .continue dM → SmallArraySlot dM.world s) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  let base : DFnCertA := { guards := c.guards, nMS := c.nMS, nMD := c.nMD, nCheck := c.nCheck, slLen := c.slLen, params := c.params, rets := c.rets, preRets := c.preRets, assume := c.assume, body := .skip }
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinks2_ok (c := base) hpar E.hArgs hRets hnd hretAll hpreAll hdisjP (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hmod := E.hSlice ▸ postPrologue_modAgrees2_gen (c := c) (cfn := cfn) (gas := gas) (imm := imm) (bindings := bindings) (ls := preRetLinks base) (bs1 := bs1) E.T E.hraw hLks E.hS E.hWF E.hEnv E.hCdA E.hwr E.hCorr E.hEvA E.hedecl E.hefields E.hUnauthCore E.hUnauthModel E.hErrSel E.hmemLim E.hns E.hRange
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true := List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (base.rest body).drop base.preRets.length = rest1 := by rw [DFnCertA.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts, base]
  rw [body_splitRet (c := base) hp hpr hk hl]
  exact restricted_agrees_post E.T.modT hpro' hbody (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1) hAcc hFrame hmod
    (fun dM rM id1 hsl hM hts hloc => by
      have hSRel := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs) (ut := c.assume.usesTime) hM hloc hnmL
        (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => hSA s hs bs1 dM hsl)
      have hok := chkStmt2_sound (hConf rM.state) ho; rw [hrv] at hok
      simpa only [DFnCertA.post, hr, base, preRetLinks, midCtx] using postBody_agrees_named hok hd hSRel hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS) E.hS

/-- **Soundness of `chkFnA2`** for void and non-void OZ-restricted functions. -/
theorem directCertA2_sound {st : DStatic} {c : DFnCertA2} {body : List MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnA2 st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : ((body.drop (prologueOf (some c.guards) true).length).drop c.preRets.length).take c.slLen = ozModSlice amSlot rawField)
    (hraw : RawField st.fields rawField) {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK) (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816) (hmemLim : ctx.memoryAllocationLimit? = none)
    (hns : ctx.selfDispatch? = none) (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h) (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (((body.drop (prologueOf (some c.guards) true).length).drop c.preRets.length).take c.slLen) = .continue dM → SmallArraySlot dM.world s := by intro _ h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have E : DirectA2Env st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hArgs, hCdA, hwr, hCorr, hEvA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, hRange⟩
  unfold chkFnA2 at hc; split at hc; swap; exact absurd hc Bool.false_ne_true
  rename_i rest cls nMS nMD nCheck post hp hb
  simp only [Bool.and_eq_true, chkFnABase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun sM =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun _ h => by rw [List.isEmpty_iff.mp himm] at h; cases h), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨hpreE, hret⟩, hnd⟩, hk⟩, hl⟩, hchk⟩ := hbranch
            exact directCertA2_void_sound E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hchk hT hSA
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch; split at hbranch; · exact absurd hbranch Bool.false_ne_true
             rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
             rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
             obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
             simp only [preRetLinks] at hpostC
             cases ho : chkStmt2 { st with checked := true } c.assume { namedScope (c.params ++ c.preRets.map fun r => ⟨r, r, 1, false⟩) cfn.returns with smallArr := c.assume.smallArraySlots }
                 (.entry (c.rets.map retSpec)) c.body ((rest1.drop c.slLen).dropLast) post with
             | none => rw [ho] at hpostC; cases hpostC
             | some o => rw [ho] at hpostC; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpostC
                         exact directCertA2_ret_sound E hp hpr hl (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩) (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2 (fun hf => by rcases hpostC.2 with h' | h' <;> [exact absurd hf (by simp [h']); exact h']) hT hSA

private theorem lookup_bindFrame_not_mem {ps : List BindingDecl} {ws : List Nat} {r : String}
    (hnot : r ∉ ps.map (·.name)) :
    Frame.lookup? (bindFrame ps ws) r = none := by
  induction ps generalizing ws with
  | nil => rfl
  | cons p ps ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have hne : p.name ≠ r := fun h => hnot (h.symm ▸ List.mem_cons_self ..)
      have hnot' : r ∉ ps.map (·.name) := fun h => hnot (List.mem_cons_of_mem _ h)
      simpa [bindFrame, Frame.lookup?, hne] using ih hnot'

private theorem frame_lookup_append {f1 f2 : Frame} {r : String}
    (h1 : Frame.lookup? f1 r = none) :
    Frame.lookup? (f1 ++ f2) r = Frame.lookup? f2 r := by
  induction f1 with
  | nil => rfl
  | cons p ps ih =>
    simp only [Frame.lookup?] at h1
    split at h1
    · cases h1
    · rename_i hne; simp [Frame.lookup?, hne, ih h1]

private theorem lookup_retDefault_entry {cfn : FunctionDef} {retB : BindingDecl} {k : Nat}
    {ws : List Nat} (hret : cfn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (hsr : retB.isStorageRef = false) (hnot : retB.name ∉ cfn.params.map (·.name)) :
    Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) retB.name =
      some (uintTupleTy k).defaultValue := by
  rw [frame_lookup_append (lookup_bindFrame_not_mem hnot)]
  simp [FunctionDef.returnDefaultBindings, BindingDecl.defaultBinding, hret, hsr, hty, Frame.lookup?]

/-- **Soundness of `chkStructView`** for static `k`-word struct-returning views. -/
theorem structView_sound {st : DStatic} {c : StructViewCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkStructView st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro _ h; cases h) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx cs (ws.map Value.word) := by
  let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, c.assume.cleanBoolSlots⟩
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, rfl, hAK⟩
  unfold chkStructView at hc; split at hc <;> try contradiction
  rename_i rest retB csAll hp hret hbody
  split at hc <;> try contradiction
  rename_i tyL retName csBody hdrop
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsr, hty⟩, htyL⟩, hnm⟩, hpar⟩, hndAll⟩, hpay⟩, hgd⟩, hpres⟩, hchk⟩ := hc
  have hty' := isUintTupleTyB_sound hty; have htyL' := isUintTupleTyB_sound htyL
  split at hchk <;> try contradiction
  rename_i o1 hpro1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk; obtain ⟨⟨hft1, hrv1⟩, htup⟩ := hchk
  have hndP : (cfn.params.map (·.name)).Nodup := (List.nodup_append.mp hndAll).1
  have hretNotP : retB.name ∉ cfn.params.map (·.name) := fun hm => (List.nodup_append.mp hndAll).2.2 retB.name hm retB.name (List.mem_cons_self ..) rfl
  obtain ⟨d1, hpro, hFrame, hR⟩ := entry_init_srel (X := X) hS hEnv hArgs hCd hpar hndP hgd hImm rfl rfl hT hCB hSA
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hlkRet0 : (Core.entryRuntime X.ctx cs (bindFrame cfn.params ws ++ cfn.returnDefaultBindings)).pushScope.lookupLocal? retB.name =
      some (uintTupleTy c.k).defaultValue := by
    simp [Core.entryRuntime, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
      lookup_retDefault_entry (cfn := cfn) (ws := ws) hret hty' hsr hretNotP]
  have hcsPro := chkList2_sound hX hpro1; rw [hft1, hrv1] at hcsPro
  have hBodyEq : cfn.body = .block (csAll.take c.csProLen ++ [.memoryLocalize (uintTupleTy c.k) retB.name, .block csBody]) := by
    rw [hbody, ← htyL', ← hnm, ← hdrop, List.take_append_drop]
  rw [show body = prologueOf c.guards c.fmp ++ (rest.take c.msProLen ++ rest.drop c.msProLen) by rw [List.take_append_drop]; exact chkPrologue_eq hp]
  exact structView_agrees hpro (by simpa only [Bool.and_eq_true] using hR) hAcc hFrame hret hty' hBodyEq
    hcsPro (fun rt1 hev1 => csProPreservesRet_sound hpres hlkRet0 hev1) (chkTupleLC_sound hX htup) hS rfl

end VeritySolidCore.Direct.D15b
