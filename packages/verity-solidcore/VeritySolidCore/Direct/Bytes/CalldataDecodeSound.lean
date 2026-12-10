import VeritySolidCore.Direct.CertFn
import VeritySolidCore.Direct.Bytes.CalldataDecodeEntry

/-!
# Soundness of `chkCdDecode` (`CalldataDecodeSound`)

Proves `cdDecode_sound`: any `(uint256, uint256, address, address, bytes calldata)` void entry
point certified by `chkCdDecode` satisfies `DirectAgrees` on arbitrary storage, environment,
and `CdDecodeCalldata`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

private theorem nodupB_sound : ∀ {xs : List String}, nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact List.nodup_cons.mpr ⟨not_mem_of_false h.1, nodupB_sound h.2⟩

mutual
private theorem execStmt_cdPreserving {oracle : DenoteOracle} {fields : List Field}
    (s : MStmt) {d d' : DenoteState} (hp : cdPreservingMStmt s = true)
    (he : execStmt oracle fields d s = .continue d') :
    d'.world.calldata = d.world.calldata ∧ d'.world.calldataSize = d.world.calldataSize := by
  cases s with
  | letVar _ _ => unfold execStmt at he; split at he <;> cases he; exact ⟨rfl, rfl⟩
  | assignVar _ _ => unfold execStmt at he; split at he <;> cases he; exact ⟨rfl, rfl⟩
  | mstore _ _ =>
    unfold execStmt at he; split at he
    · cases he; exact ⟨rfl, rfl⟩
    · cases he
  | revertEmpty => unfold execStmt at he; cases he
  | revertError _ _ =>
    unfold execStmt at he; split at he
    · cases he
    · split at he <;> cases he
  | requireError _ _ _ =>
    unfold execStmt at he; split at he
    · split at he
      · cases he; exact ⟨rfl, rfl⟩
      · split at he
        · cases he
        · split at he <;> cases he
    · cases he
  | stop => unfold execStmt at he; cases he
  | ite _ t e =>
    simp only [cdPreservingMStmt, Bool.and_eq_true] at hp
    unfold execStmt at he; split at he
    · split at he
      · exact execStmtList_cdPreserving t hp.1 he
      · exact execStmtList_cdPreserving e hp.2 he
    · cases he
  | _ => simp [cdPreservingMStmt] at hp

private theorem execStmtList_cdPreserving {oracle : DenoteOracle} {fields : List Field}
    (ms : List MStmt) {d d' : DenoteState} (hp : cdPreservingMStmts ms = true)
    (he : execStmtList oracle fields d ms = .continue d') :
    d'.world.calldata = d.world.calldata ∧ d'.world.calldataSize = d.world.calldataSize := by
  cases ms with
  | nil => simp [execStmtList] at he; cases he; exact ⟨rfl, rfl⟩
  | cons s ss =>
    simp only [cdPreservingMStmts, Bool.and_eq_true] at hp
    rw [execStmtList_cons] at he
    cases h1 : execStmt oracle fields d s with
    | «continue» d1 =>
      rw [h1] at he
      have ha := execStmt_cdPreserving s hp.1 h1
      have hb := execStmtList_cdPreserving ss hp.2 he
      exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
    | _ => rw [h1] at he; cases he
end

private theorem eval_varFuel_locals {n : Nat} {ctx : Context} {rt rt' : Runtime} {z : String}
    {v : Value} (h : Expr.evalFuel (n + 1) ctx rt (.var z) = pure (v, rt')) :
    rt'.locals = rt.locals := by
  rw [Expr.evalFuel.eq_def] at h
  cases hlk : rt.lookupLocal? z with
  | none =>
    simp only [hlk] at h
    cases hsb : rt.lookupStorageBase? z with
    | none => simp [hsb, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
    | some base =>
      simp only [hsb] at h
      cases hld : Runtime.loadStorageBasePath ctx rt base [] <;>
        simp [hld, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
      exact h.2.symm ▸ rfl
  | some lv =>
    simp only [hlk] at h
    cases hsb : rt.lookupStorageBase? z with
    | none =>
      simp only [hsb] at h
      cases hd : rt.derefMemoryValue lv <;>
        simp [hd, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
      exact h.2.symm ▸ rfl
    | some base =>
      simp only [hsb] at h
      cases hld : Runtime.loadStorageBasePath ctx rt base [] <;>
        simp [hld, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
      exact h.2.symm ▸ rfl

private theorem eval_simpleExpr_locals {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hs : (∃ z, e = .var z) ∨ (∃ z, e = .castOp .uintCleanup 256 (.var z)))
    (h : Expr.eval ctx rt e = pure (v, rt')) : rt'.locals = rt.locals := by
  rcases hs with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact eval_varFuel_locals (n := 1) (by simpa [Expr.eval, Expr.orderFuel] using h)
  · simp only [Expr.eval, Expr.orderFuel] at h
    rw [Expr.evalFuel.eq_def] at h
    cases he : Expr.evalFuel 2 ctx rt (.var z) with
    | done res =>
      cases res with
      | error _ => simp [he, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
      | ok p =>
        simp only [he, solidcore_simps] at h
        have hloc : p.2.locals = rt.locals := eval_varFuel_locals (n := 1) he
        cases hu : uintCleanup? ctx.checked 256 p.1 <;>
          simp [hu, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
        exact h.2.symm ▸ hloc
    | request _ _ =>
      simp [he, Bind.bind, EvmCompiler.Simulation.Interaction.bind,
        Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h

private theorem eval_simpleVarDecl_preserves {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {ty : Ty} {y x : String} {e : CExpr} (hne : y ≠ x)
    (hs : (∃ z, e = .var z) ∨ (∃ z, e = .castOp .uintCleanup 256 (.var z)))
    (hev : StmtEvals table ctx rt (.varDecl ty y (some e)) (.normal rt')) :
    rt'.lookupLocal? x = rt.lookupLocal? x := by
  obtain ⟨n, hn⟩ := hev
  cases n with
  | zero => simp [Stmt.eval, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
  | succ m =>
    simp only [Stmt.eval] at hn
    cases he : Expr.eval ctx rt e with
    | done res =>
      cases res with
      | error err =>
        cases err <;> simp [he, SolI.caught, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
      | ok p =>
        have hloc := eval_simpleExpr_locals hs he
        simp only [he, SolI.caught, MonadExceptOf.tryCatch, tryCatch, tryCatchThe,
          EvmCompiler.Simulation.Interaction.tryCatch, Functor.map,
          EvmCompiler.Simulation.Interaction.map, Bind.bind,
          EvmCompiler.Simulation.Interaction.bind, Pure.pure,
          EvmCompiler.Simulation.Interaction.pure] at hn
        cases hc : ty.coerceValue? p.1 with
        | none => rw [hc] at hn; cases hn
        | some v =>
          rw [hc] at hn; cases hn
          simp only [Runtime.lookupLocal?, Runtime.declareLocal, hloc]
          exact lookup_declare_ne hne.symm
    | request _ _ =>
      simp only [he, SolI.caught, EvmCompiler.Simulation.Interaction.tryCatch,
        Functor.map, EvmCompiler.Simulation.Interaction.map, Bind.bind,
        EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
      cases hn

private theorem stmtListEvals_cons_normal_inv {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {s : CStmt} {ds : List CStmt}
    (hev : StmtListEvals table ctx rt (s :: ds) (.normal rt')) :
    ∃ rt1, StmtEvals table ctx rt s (.normal rt1) ∧ StmtListEvals table ctx rt1 ds (.normal rt') := by
  obtain ⟨n, hn⟩ := hev
  simp only [Stmt.evalList] at hn
  cases hd : Stmt.eval n table ctx rt s with
  | done res =>
    cases res with
    | error _ =>
      simp only [hd, Bind.bind, EvmCompiler.Simulation.Interaction.bind,
        Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
      cases hn
    | ok r =>
      cases r with
      | normal rt1 =>
        exact ⟨rt1, ⟨n, hd⟩, ⟨n, by simpa [hd, Bind.bind, EvmCompiler.Simulation.Interaction.bind] using hn⟩⟩
      | returned _ _ | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
        simp only [hd, Bind.bind, EvmCompiler.Simulation.Interaction.bind,
          Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
        cases hn
  | request _ _ =>
    simp only [hd, Bind.bind, EvmCompiler.Simulation.Interaction.bind,
      Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
    cases hn

private theorem stmtListEvals_cons_reverted {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {s : CStmt} {ds : List CStmt} {rd : RevertData}
    (h : StmtEvals table ctx rt s (.reverted rt' rd)) :
    StmtListEvals table ctx rt (s :: ds) (.reverted rt' rd) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simp [Stmt.evalList, hn, solidcore_simps]⟩

private theorem stmtEvals_captureReturn_nil {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {s : CStmt}
    (h : StmtEvals table ctx rt s (.returned rt' [])) :
    StmtEvals table ctx rt (.captureReturn [] s) (.normal rt') := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by simp [Stmt.eval, hn, solidcore_simps]⟩

private theorem stmtListEvals_append_normal {table : FunctionTable} {ctx : Context}
    {rt rt1 : Runtime} {r : Result} :
    ∀ {s1 s2 : List CStmt}, StmtListEvals table ctx rt s1 (.normal rt1) →
      StmtListEvals table ctx rt1 s2 r → StmtListEvals table ctx rt (s1 ++ s2) r
  | [], _, h1, h2 => by
      obtain ⟨n, hn⟩ := h1
      simp only [Stmt.evalList, Pure.pure, EvmCompiler.Simulation.Interaction.pure,
        EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at hn
      subst hn; exact h2
  | s :: s1, s2, h1, h2 => by
      obtain ⟨rt', hs, hs1⟩ := stmtListEvals_cons_normal_inv h1
      exact stmtListEvals_cons_normal hs (stmtListEvals_append_normal hs1 h2)

private theorem declsPreserve_lookup {table : FunctionTable} {ctx : Context} {x : String} :
    ∀ {ds : List CStmt} {rt rt' : Runtime}, declsPreserve x ds = true →
      StmtListEvals table ctx rt ds (.normal rt') → rt'.lookupLocal? x = rt.lookupLocal? x
  | [], rt, rt', _, hev => by
      obtain ⟨n, hn⟩ := hev
      simp only [Stmt.evalList, Pure.pure, EvmCompiler.Simulation.Interaction.pure,
        EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at hn
      subst hn; rfl
  | d :: ds, rt, rt', hpr, hev => by
      cases d with
      | varDecl ty y init =>
        cases init with
        | none => simp [declsPreserve] at hpr
        | some e =>
          cases e with
          | var z =>
            simp only [declsPreserve, Bool.and_eq_true, bne_iff_ne] at hpr
            obtain ⟨rt1, h1s, h2s⟩ := stmtListEvals_cons_normal_inv hev
            exact (declsPreserve_lookup hpr.2 h2s).trans
              (eval_simpleVarDecl_preserves hpr.1 (Or.inl ⟨z, rfl⟩) h1s)
          | castOp k bits inner =>
            cases k <;> try (simp [declsPreserve] at hpr)
            cases inner <;> try (simp [declsPreserve] at hpr)
            rename_i z
            by_cases hb : bits = 256
            · subst hb
              simp only [declsPreserve, Bool.and_eq_true, bne_iff_ne] at hpr
              obtain ⟨rt1, h1s, h2s⟩ := stmtListEvals_cons_normal_inv hev
              exact (declsPreserve_lookup hpr.2 h2s).trans
                (eval_simpleVarDecl_preserves hpr.1 (Or.inr ⟨z, rfl⟩) h1s)
            · simp [declsPreserve, hb] at hpr
          | _ => simp [declsPreserve] at hpr
      | _ => simp [declsPreserve] at hpr

private theorem internalCallFinish_nil_locals {G : InternalFunction} {L : LocalEnv}
    {r : Result} {rt' : Runtime}
    (h : ((internalCallFinish G [] L r).bind fun __do_lift =>
      match __do_lift with
      | Result.returned runtime' values =>
        if (values.isEmpty || ([] : List String).isEmpty) = true then pure (Result.normal runtime')
        else match runtime'.assignNamedValues? [] values with
          | some updated => pure (Result.normal updated)
          | none => pure (Result.reverted runtime' RevertData.typeMismatch)
      | result => pure result) = pure (.normal rt')) :
    rt'.locals = L := by
  cases r with
  | normal rti =>
    simp only [internalCallFinish, internalCallAssign, Runtime.assignNamedValuesRef?, Bind.bind,
      EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
    cases hcr : collectReturnBindingsRef G.returns rti with
    | error _ => rw [hcr] at h; cases h
    | ok vs => rw [hcr] at h; simp only [List.isEmpty_nil, ↓reduceIte, EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Result.normal.injEq] at h; subst h; rfl
  | returned rti vs =>
    simp only [internalCallFinish, internalCallAssign, Runtime.assignNamedValuesRef?, Bind.bind,
      EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h
    split at h
    · cases h; rfl
    · cases h
  | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
    simp only [internalCallFinish, Bind.bind, EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at h; cases h

private theorem lookupLocal_of_zeroArgVoidCall {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {s : CStmt}
    (hs : isZeroArgVoidCall s = true) (hev : StmtEvals table ctx rt s (.normal rt')) :
    rt'.locals = rt.locals := by
  cases s with
  | captureReturn outs body =>
    cases outs <;> try (simp [isZeroArgVoidCall] at hs)
    cases body with
    | internalCall rs g args =>
      cases rs <;> try (simp [isZeroArgVoidCall] at hs)
      cases args <;> try (simp [isZeroArgVoidCall] at hs)
      obtain ⟨n, hn⟩ := hev
      cases n with
      | zero => simp [Stmt.eval, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
      | succ m => cases m with
        | zero => simp [Stmt.eval, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
        | succ k =>
          simp only [Stmt.eval, Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.listEvalFuel, SolI.caught, internalCallEnter?, solidcore_simps] at hn
          cases hlk : table.lookup? g with
          | none => simp [hlk, Bind.bind, EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
          | some G =>
            simp only [hlk] at hn
            cases hfr : G.initialFrame? [] with
            | none => simp [hfr, Bind.bind, EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
            | some fr =>
              simp only [hfr] at hn
              cases hb : Stmt.eval k table { ctx with checked := true } { rt with locals := [fr] } G.body with
              | done res => cases res with
                | error _ => simp [hb, Bind.bind, EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
                | ok r => simp only [hb, Bind.bind, EvmCompiler.Simulation.Interaction.bind] at hn; exact internalCallFinish_nil_locals hn
              | request _ _ => simp [hb, Bind.bind, EvmCompiler.Simulation.Interaction.bind, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
    | _ => simp [isZeroArgVoidCall] at hs
  | _ => simp [isZeroArgVoidCall] at hs

private theorem not_returned_of_zeroArgVoidCall {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {s : CStmt} {vs : List Value}
    (hs : isZeroArgVoidCall s = true) (hev : StmtEvals table ctx rt s (.returned rt' vs)) : False := by
  cases s with
  | captureReturn outs body =>
    cases outs <;> try (simp [isZeroArgVoidCall] at hs)
    obtain ⟨n, hn⟩ := hev
    cases n with
    | zero => simp [Stmt.eval, solidcore_simps, Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
    | succ m =>
      simp only [Stmt.eval] at hn
      cases hb : Stmt.eval m table ctx rt body with
      | done res =>
        cases res with
        | error _ => rw [hb] at hn; cases hn
        | ok r =>
          rw [hb] at hn
          cases r with
          | returned rt1 vs1 =>
            simp only [Bind.bind, EvmCompiler.Simulation.Interaction.bind,
              Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
            split at hn
            · cases hn
            · cases ha : rt1.assignNamedValues? [] vs1 <;> (rw [ha] at hn; cases hn)
          | normal _ | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
            simp only [Bind.bind, EvmCompiler.Simulation.Interaction.bind,
              Pure.pure, EvmCompiler.Simulation.Interaction.pure] at hn
            cases hn
      | request _ _ => rw [hb] at hn; cases hn
  | _ => simp [isZeroArgVoidCall] at hs

private theorem cdDecode_params_inv {params : List BindingDecl} {p0 p1 p2 p3 p4 : String}
    (hp : isCdDecodeParams params = some (p0, p1, p2, p3, p4)) :
    params = [⟨p0, .uint256, false⟩, ⟨p1, .uint256, false⟩, ⟨p2, .address, false⟩,
      ⟨p3, .address, false⟩, ⟨p4, .bytesCalldata, false⟩] ∧ [p0, p1, p2, p3, p4].Nodup := by
  match params with
  | [b0, b1, b2, b3, b4] =>
    rcases b0 with ⟨n0, t0, s0⟩; rcases b1 with ⟨n1, t1, s1⟩; rcases b2 with ⟨n2, t2, s2⟩
    rcases b3 with ⟨n3, t3, s3⟩; rcases b4 with ⟨n4, t4, s4⟩
    dsimp only [isCdDecodeParams] at hp
    split at hp
    · split at hp
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hc
        obtain ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hnd⟩ := hc
        subst hs0; subst hs1; subst hs2; subst hs3; subst hs4
        exact ⟨rfl, nodupB_sound hnd⟩
      · cases hp
    · simp at hp
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    cases hp

private theorem cdDecode_initialFrame {cfn : FunctionDef} {p0 p1 p2 p3 p4 : String}
    {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hp : isCdDecodeParams cfn.params = some (p0, p1, p2, p3, p4))
    (hret : cfn.returns = [])
    (hw0 : w0 < 2 ^ 256) (hw1 : w1 < 2 ^ 256) (hw2 : w2 < 2 ^ 160) (hw3 : w3 < 2 ^ 160) :
    cfn.initialFrame? [Value.word w0, Value.word w1, Value.word w2, Value.word w3, Value.bytes bs] =
      some [(p0, Value.word w0), (p1, Value.word w1), (p2, Value.word w2),
            (p3, Value.word w3), (p4, Value.bytes bs)] := by
  have hps := (cdDecode_params_inv hp).1
  have hc2 := tyFits_coerce (ty := .address) (bits := 160) (by decide) hw2
  have hc3 := tyFits_coerce (ty := .address) (bits := 160) (by decide) hw3
  simp [FunctionDef.initialFrame?, FunctionDef.returnDefaultBindings, hret, hps,
    BindingDecl.bindArgs?, BindingDecl.bindArg?, Ty.coerceValue?,
    normWord_of_lt hw0, normWord_of_lt hw1, hc2, hc3]

private theorem stmtEvals_varDecl_cdDecode_ok {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {isBool : Bool} {decTy : Ty} {decC p4 : String} {bs : List Nat}
    (hty : decTy = if isBool then .bool else .uint256)
    (hlk : rt.lookupLocal? p4 = some (Value.bytes bs))
    (hbs : ∀ b ∈ bs, b < 256) (hlen : 32 ≤ bs.length)
    (hbool : isBool = true → bytesToWordBE (bs.take 32) < 2) :
    StmtEvals table ctx rt (.varDecl decTy decC (some (cdDecodeCExpr isBool p4)))
      (.normal (rt.declareLocal decC (Value.word (bytesToWordBE (bs.take 32))))) := by
  have hev := eval_cdDecodeCExpr_ok (ctx := ctx) hlk hbs hlen hbool
  have hlt : bytesToWordBE (bs.take 32) < 2 ^ 256 := norm_bytesToWordBE_lt bs
  have hcoe : decTy.coerceValue? (Value.word (bytesToWordBE (bs.take 32))) =
      some (Value.word (bytesToWordBE (bs.take 32))) := by
    subst hty; cases isBool with
    | false => simp [Ty.coerceValue?, normWord_of_lt hlt]
    | true =>
      have hb' : bytesToWordBE (bs.take 32) < 2 := hbool rfl
      cases hv : bytesToWordBE (bs.take 32) with
      | zero => simp [Ty.coerceValue?, wordEq, normWord]
      | succ k => cases k with
        | zero => simp [Ty.coerceValue?, wordEq, normWord]
        | succ m => rw [hv] at hb'; exact absurd hb' (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
  exact stmtEvals_varDecl_some hev hcoe

private theorem stmtEvals_varDecl_cdDecode_rev {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {isBool : Bool} {decTy : Ty} {decC p4 : String} {bs : List Nat}
    (_hty : decTy = if isBool then .bool else .uint256)
    (hlk : rt.lookupLocal? p4 = some (Value.bytes bs))
    (hbs : ∀ b ∈ bs, b < 256)
    (hbad : bs.length < 32 ∨ (isBool = true ∧ 2 ≤ bytesToWordBE (bs.take 32))) :
    StmtEvals table ctx rt (.varDecl decTy decC (some (cdDecodeCExpr isBool p4)))
      (.reverted rt .empty) :=
  stmtEvals_varDecl_reverts (eval_cdDecodeCExpr_rev (ctx := ctx) hlk hbs hbad)

private theorem assign_eq_self_of_lookup {rt : Runtime} {p : String} {v : Value}
    (hlk : rt.lookupLocal? p = some v) :
    LocalEnv.assign? rt.locals p v = some rt.locals := by
  have haux : ∀ (ls : LocalEnv), LocalEnv.lookup? ls p = some v → LocalEnv.assign? ls p v = some ls := by
    intro ls; induction ls with
    | nil => intro h; simp [LocalEnv.lookup?] at h
    | cons fr rest ih =>
      intro h; simp only [LocalEnv.lookup?] at h
      cases hfr : Frame.lookup? fr p with
      | some v0 =>
        simp only [hfr] at h; cases h
        have hfa : Frame.assign? fr p v = some fr := by
          clear ih
          induction fr with
          | nil => simp [Frame.lookup?] at hfr
          | cons kv fr' ihf =>
            rcases kv with ⟨k, val⟩
            simp only [Frame.lookup?] at hfr
            by_cases hkv : k = p
            · simp only [hkv, ↓reduceIte, Option.some.injEq] at hfr
              subst hkv; subst hfr; simp [Frame.assign?]
            · simp only [hkv, ↓reduceIte] at hfr
              simp [Frame.assign?, hkv, ihf hfr]
        simp [LocalEnv.assign?, hfa]
      | none =>
        simp only [hfr] at h
        have hfn : Frame.assign? fr p v = none := by
          clear ih h
          induction fr with
          | nil => rfl
          | cons kv fr' ihf =>
            simp only [Frame.lookup?] at hfr
            by_cases hkv : kv.1 = p
            · simp [hkv] at hfr
            · simp only [hkv, ↓reduceIte] at hfr
              simp [Frame.assign?, hkv, ihf hfr]
        simp [LocalEnv.assign?, hfn, ih h]
  exact haux rt.locals hlk

private theorem stmtEvals_cdDecode_prefix {X : DCtx} {rt0 : Runtime} {p0 p1 : String} {w0 w1 : Nat}
    (hl0 : rt0.lookupLocal? p0 = some (Value.word w0)) (hw0 : w0 < 2 ^ 256)
    (hl1 : rt0.lookupLocal? p1 = some (Value.word w1)) (hw1 : w1 < 2 ^ 256) :
    StmtListEvals X.table X.ctx rt0
      [ .assign (.var p0) (.castOp .uintCleanup 256 (.var p0)),
        .assign (.var p1) (.castOp .uintCleanup 256 (.var p1)),
        .skip, .skip, .skip ] (.normal rt0) := by
  have hcl : ∀ (p : String) (w : Nat), rt0.lookupLocal? p = some (Value.word w) → w < 2 ^ 256 →
      StmtEvals X.table X.ctx rt0 (.assign (.var p) (.castOp .uintCleanup 256 (.var p))) (.normal rt0) := by
    intro p w hlp hw
    have hnb : rt0.lookupStorageBase? p = none := by simp [Runtime.lookupStorageBase?, hlp]
    have hev := exprEvals_uintCleanup (exprEvals_var (ctx := X.ctx) hnb hlp rfl)
      (uintCleanup_word_of_lt (by decide) (by decide) hw)
    have hasg : rt0.assignLocal? p (Value.word w) = some rt0 := by
      simp [Runtime.assignLocal?, hlp, Value.coerceLike?, Ty.coerceValue?, normWord_of_lt hw,
        Runtime.assignLocalRaw?, assign_eq_self_of_lookup hlp]
    exact ⟨1, by rw [Stmt.eval]; simp [Runtime.lookupMemoryRef?, hlp, LValue.wantsMemoryRefRhs,
      LValue.resolveWithRuntime, LValue.toExpr, Expr.orderFuel, Expr.resolveLValue,
      Expr.resolveLValueFuel, hnb, hev.eval, ResolvedLValue.write, Runtime.storageMaterializedValue,
      Runtime.derefMemoryValueWithFuel, Value.abiLazyCount, hasg, solidcore_simps]⟩
  have hsk : StmtEvals X.table X.ctx rt0 .skip (.normal rt0) := ⟨1, by rw [Stmt.eval]⟩
  exact stmtListEvals_cons_normal (hcl p0 w0 hl0 hw0)
    (stmtListEvals_cons_normal (hcl p1 w1 hl1 hw1)
      (stmtListEvals_cons_normal hsk (stmtListEvals_cons_normal hsk (stmtListEvals_singleton hsk))))

private theorem exec_cdDecode_body_split {body : List MStmt} {c : CdDecodeCert}
    (hlen : ¬ body.length < 16 + c.preLen + (if c.isBool then 12 else 11) + 1)
    (hstop : body.getLast?.map MSV.isStop = some true) :
    body = body.take 16 ++ (((body.drop 16).take c.preLen ++
      (body.drop (16 + c.preLen)).take (if c.isBool then 12 else 11) ++
      (body.drop (16 + c.preLen + (if c.isBool then 12 else 11))).dropLast) ++ [.stop]) := by
  have hlast : body.getLast? = some .stop := by
    cases hgl : body.getLast? with
    | none => simp [hgl] at hstop
    | some s =>
      simp only [hgl, Option.map_some, Option.some.injEq] at hstop
      cases s <;> simp [MSV.isStop] at hstop; rfl
  have hcallLast : (body.drop (16 + c.preLen + (if c.isBool then 12 else 11))).getLast? = some .stop := by
    rw [List.getLast?_drop, if_neg (by omega)]; exact hlast
  have hspCall := split_last hcallLast
  calc body
      = body.take 16 ++ body.drop 16 := (List.take_append_drop 16 body).symm
    _ = body.take 16 ++ ((body.drop 16).take c.preLen ++ (body.drop 16).drop c.preLen) := by
          congr 1; exact (List.take_append_drop c.preLen (body.drop 16)).symm
    _ = body.take 16 ++ ((body.drop 16).take c.preLen ++ body.drop (16 + c.preLen)) := by
          rw [List.drop_drop, Nat.add_comm]
    _ = body.take 16 ++ ((body.drop 16).take c.preLen ++
          ((body.drop (16 + c.preLen)).take (if c.isBool then 12 else 11) ++
           (body.drop (16 + c.preLen)).drop (if c.isBool then 12 else 11))) := by
          congr 2; exact (List.take_append_drop (if c.isBool then 12 else 11) (body.drop (16 + c.preLen))).symm
    _ = body.take 16 ++ ((body.drop 16).take c.preLen ++
          ((body.drop (16 + c.preLen)).take (if c.isBool then 12 else 11) ++
           body.drop (16 + c.preLen + (if c.isBool then 12 else 11)))) := by
          rw [List.drop_drop, Nat.add_comm]
    _ = body.take 16 ++ (((body.drop 16).take c.preLen ++
          (body.drop (16 + c.preLen)).take (if c.isBool then 12 else 11) ++
          (body.drop (16 + c.preLen + (if c.isBool then 12 else 11))).dropLast) ++ [.stop]) := by
          conv => lhs; rw [hspCall]
          simp only [List.append_assoc]

private theorem srel_after_decode {X : DCtx} {S2 : DScope} {d0 d2 : DenoteState} {rt2 : Runtime}
    {isBool : Bool} {dp dl p q dv dec decC : String} {v : Nat} {bsLen : Nat}
    (hR : SRel X S2 d0 d2 rt2) (hv256 : v < 2 ^ 256) (hvb : isBool = true → v < 2)
    (hdecC : decC ∉ S2.cnames)
    (hdp : dp ∉ S2.mnames) (hdl : dl ∉ S2.mnames) (hp : p ∉ S2.mnames)
    (hq : q ∉ S2.mnames) (hdv : dv ∉ S2.mnames) (hdec : dec ∉ S2.mnames) :
    let w' := (d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)).writePhysicalMemoryValue 128 (Verity.Core.Uint256.ofNat v)
    let b' := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue d2.bindings dp 196) dl bsLen) p 128) q 160) dv v) dec v
    let S3 : DScope := { S2.addLocal ⟨dec, decC, if isBool then 1 else 256, false⟩ with fmp := some 160 }
    SRel X S3 d0 { d2 with world := w', bindings := b' } (rt2.declareLocal decC (Value.word v)) := by
  intro w' b' S3
  have hcoh1 : Coherent (d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)) :=
    writePhysicalMemoryWord_coherent _ _ _
  have hmem : SRel X { S2 with fmp := some 160 } d0 { d2 with world := w' } rt2 := by
    refine ⟨hR.storage, hR.locals, hR.ptrs, hR.consts, hR.envs,
      ⟨hR.env.sender, hR.env.this, hR.env.origin, hR.env.chain, hR.env.value, hR.env.ts,
       hR.env.bn, hR.env.base, hR.env.gas, hR.env.imm⟩,
      hR.ctxEnv, hR.errors, hR.frames, hR.refs, hR.fb, hR.imm, hR.logs, ?_, hR.cleanBool, hR.smallArr⟩
    intro fp hfp; cases hfp
    refine ⟨?_, writePhysicalMemoryWord_coherent _ _ _⟩
    have hout := writePhysicalMemoryWord_outside
      (d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)) 128
      (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v)) 64 hcoh1 (by omega)
    have h64 : ((d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)).memory 64).val = 160 := by
      rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by decide)
    change (((d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)).writePhysicalMemoryWord 128
      (DenoteMemory.valueWord (Verity.Core.Uint256.ofNat v))).memory 64).val = 160
    rw [hout]; exact h64
  have hb : SRel X { S2 with fmp := some 160 } d0 { d2 with world := w', bindings := b' } rt2 :=
    SRel.bind v (SRel.bind v (SRel.bind 160 (SRel.bind 128 (SRel.bind bsLen (SRel.bind 196 hmem hdp) hdl) hp) hq) hdv) hdec
  have hdecl : SRel X { S2 with fmp := some 160 } d0 { d2 with world := w', bindings := b' }
      (rt2.declareLocal decC (Value.word v)) := SRel.declare (Value.word v) hb hdecC
  have hlk : (rt2.declareLocal decC (Value.word v)).lookupLocal? decC =
      some (LocalLink.val ⟨dec, decC, if isBool then 1 else 256, false⟩ (lookupValue b' dec)) := by
    rw [Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_eq, LocalLink.val, lookupValue_bindValue_eq]
    rfl
  have hlt : lookupValue b' dec < 2 ^ (if isBool then 1 else 256) := by
    rw [lookupValue_bindValue_eq]; cases isBool <;> simp_all
  exact hdecl.addLocal hlk hlt

/-- Void outcome agreement for `cdDecode` (avoids threading `Shape` through the 4-deep wrapper). -/
private def VoidOutAgrees (X : DCtx) : StmtOutcome → Result → Prop
  | .continue d', .normal rt' => StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
  | .stop d', .normal rt' => d'.observedStop = false ∧ d'.observedReturnWords = some [] ∧
      StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
  | .stop d', .returned rt' vs => d'.observedStop = false ∧ d'.observedReturnWords = some [] ∧
      vs = [] ∧ StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
  | .revertWithData bytes, .reverted _ rd => RevertAgrees X.P bytes rd
  | _, _ => False

private theorem voidOutAgrees_of_outRel {X : DCtx} {S : DScope} {d0 : DenoteState} {D : List String}
    {ft : Bool} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (ho : OutRel X S d0 D ft false (.entry []) rt o r) : VoidOutAgrees X o r := by
  cases o <;> cases r <;> simp only [OutRel, VoidOutAgrees] at ho ⊢
  · exact ⟨ho.2.1.storage, ho.2.1.logs⟩
  · obtain ⟨hobs, mws, cws, hrw, hvs, hwm, hst, hlg⟩ := ho
    cases mws <;> cases cws <;> simp [WordsMatch] at hwm
    exact ⟨hobs, hrw, hvs, hst, hlg⟩
  · exact ho

private theorem eval_cdDecode_inner {X : DCtx} {S2 S3 : DScope} {o3ft : Bool}
    {d0 d2 : DenoteState} {rt2 : Runtime} {isBool : Bool} {decTy : Ty}
    {tptr tlen dp dl p q dv dec decC p4 : String} {callMs : List MStmt} {callStmt : CStmt}
    {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hR2 : SRel X S2 d0 d2 rt2) (hcd : CdDecodeCalldata d2.world w0 w1 w2 w3 bs)
    (hptr : lookupValue d2.bindings tptr = 196) (hlen : lookupValue d2.bindings tlen = bs.length)
    (hS2fmp : S2.fmp = some 128) (hlk2 : rt2.lookupLocal? p4 = some (Value.bytes bs))
    (hty : decTy = if isBool then .bool else .uint256)
    (hdp : dp ≠ tlen) (hpq : p ≠ q) (hdp_p : dp ≠ p) (hdp_q : dp ≠ q) (hdp_dl : dp ≠ dl) (hp_dv : p ≠ dv)
    (hdecC : decC ∉ S2.cnames) (hdpM : dp ∉ S2.mnames) (hdlM : dl ∉ S2.mnames)
    (hpM : p ∉ S2.mnames) (hqM : q ∉ S2.mnames) (hdvM : dv ∉ S2.mnames) (hdecM : dec ∉ S2.mnames)
    (hCall : StmtOK X { S2.addLocal ⟨dec, decC, if isBool then 1 else 256, false⟩ with fmp := some 160 }
      S3 o3ft false (.entry []) callMs callStmt) :
    ∃ r, StmtListEvals X.table X.ctx rt2
        [.varDecl decTy decC (some (cdDecodeCExpr isBool p4)), callStmt] r ∧
      VoidOutAgrees X
        (execStmtList X.oracle X.fields d2 (cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec ++ callMs)) r := by
  by_cases h32 : 32 ≤ bs.length
  · have hge := exec_cdDecodeWordStmts_ge32 (X := X) (d := d2) (isBool := isBool) (dec := dec)
      hcd h32 hptr hlen (hR2.fmp 128 hS2fmp).1 hdp hpq hdp_p hdp_q hdp_dl hp_dv
    by_cases hbool : isBool = true ∧ 2 ≤ bytesToWordBE (bs.take 32)
    · simp only [hbool, and_self, ↓reduceIte] at hge
      have hrevC := stmtEvals_varDecl_cdDecode_rev (table := X.table) (ctx := X.ctx) (decC := decC)
        hty hlk2 hcd.hbs (Or.inr hbool)
      refine ⟨.reverted rt2 .empty, stmtListEvals_cons_reverted hrevC, ?_⟩
      rw [hbool.1, Proofs.ModularCalls.execStmtList_append, hge]
      rfl
    · simp only [hbool, ↓reduceIte] at hge
      have hvb : isBool = true → bytesToWordBE (bs.take 32) < 2 := by
        intro hb; by_contra hge'; exact hbool ⟨hb, Nat.le_of_not_lt hge'⟩
      have hokC := stmtEvals_varDecl_cdDecode_ok (table := X.table) (ctx := X.ctx) (decC := decC)
        hty hlk2 hcd.hbs h32 hvb
      have hR3 := srel_after_decode (bsLen := bs.length) hR2 (norm_bytesToWordBE_lt bs) hvb hdecC hdpM hdlM hpM hqM hdvM hdecM
      obtain ⟨r, hr, ho⟩ := hCall d0 _ _ hR3
      refine ⟨r, stmtListEvals_cons_normal hokC (stmtListEvals_singleton hr), ?_⟩
      rw [execStmtList_append_continue _ hge]
      exact voidOutAgrees_of_outRel ho
  · have hlt32 : bs.length < 32 := Nat.lt_of_not_ge h32
    have hrevM := exec_cdDecodeWordStmts_short (oracle := X.oracle) (fields := X.fields) (dec := dec)
      (isBool := isBool) (tptr := tptr) (dl := dl) (p := p) (q := q) (dv := dv) hlen hlt32 hdp
    have hrevC := stmtEvals_varDecl_cdDecode_rev (table := X.table) (ctx := X.ctx) (decC := decC)
      hty hlk2 hcd.hbs (Or.inl hlt32)
    refine ⟨.reverted rt2 .empty, stmtListEvals_cons_reverted hrevC, ?_⟩
    rw [Proofs.ModularCalls.execStmtList_append, hrevM]
    rfl

private theorem eval_cdDecode_wrap {X : DCtx} {rt0 rt1 rt2 : Runtime} {r3 : Result}
    {preStmt callStmt : CStmt} {argDecls : List CStmt} {decTy : Ty} {decC p4 : String} {isBool : Bool}
    {d1 d2 : DenoteState} {preMs tailMs : List MStmt}
    (hpreM : execStmtList X.oracle X.fields d1 preMs = .continue d2)
    (hblk1 : StmtEvals X.table X.ctx rt0.pushScope.pushScope (.block [preStmt]) (.normal rt1.popScope))
    (hr2 : StmtListEvals X.table X.ctx rt1.popScope.pushScope.pushScope argDecls (.normal rt2))
    (hr3 : StmtListEvals X.table X.ctx rt2 [.varDecl decTy decC (some (cdDecodeCExpr isBool p4)), callStmt] r3)
    (ho3 : VoidOutAgrees X (execStmtList X.oracle X.fields d2 tailMs) r3) :
    ∃ r, StmtEvals X.table X.ctx rt0 (.block [.block [.block [preStmt],
        .captureReturn [] (.block [.block (argDecls ++ [.varDecl decTy decC (some (cdDecodeCExpr isBool p4)), callStmt])])]]) r ∧
      VoidOutAgrees X (execStmtList X.oracle X.fields d1 (preMs ++ tailMs)) r := by
  cases r3 with
  | normal rt3 =>
    have hinner := stmtEvals_captureReturn (ts := []) (stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_append_normal hr2 hr3)))) (by intro _ _ h; cases h)
    refine ⟨_, stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_cons_normal hblk1 (stmtListEvals_singleton hinner)))), ?_⟩
    rw [execStmtList_append_continue _ hpreM]
    cases hst2 : execStmtList X.oracle X.fields d2 tailMs <;> rw [hst2] at ho3 <;> simp only [VoidOutAgrees, Result.mapRuntime] at ho3 ⊢ <;> exact ho3
  | reverted rt3 rd =>
    have hinner := stmtEvals_captureReturn (ts := []) (stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_append_normal hr2 hr3)))) (by intro _ _ h; cases h)
    refine ⟨_, stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_cons_normal hblk1 (stmtListEvals_singleton hinner)))), ?_⟩
    rw [execStmtList_append_continue _ hpreM]
    cases hst2 : execStmtList X.oracle X.fields d2 tailMs <;> rw [hst2] at ho3 <;> simp only [VoidOutAgrees, Result.mapRuntime] at ho3 ⊢ <;> exact ho3
  | returned rt3 vs =>
    cases hst2 : execStmtList X.oracle X.fields d2 tailMs with
    | stop d' =>
      rw [hst2] at ho3; simp only [VoidOutAgrees] at ho3; obtain ⟨hobs, hrw, rfl, hst, hlg⟩ := ho3
      have hinner := stmtEvals_captureReturn_nil (stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_append_normal hr2 hr3))))
      refine ⟨_, stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_cons_normal hblk1 (stmtListEvals_singleton hinner)))), ?_⟩
      rw [execStmtList_append_continue _ hpreM, hst2]; exact ⟨hobs, hrw, hst, hlg⟩
    | _ => rw [hst2] at ho3; simp [VoidOutAgrees] at ho3
  | broke _ | continued _ | selfdestructed _ => cases execStmtList X.oracle X.fields d2 tailMs <;> simp [VoidOutAgrees] at ho3

private theorem eval_cdDecode_main {X : DCtx} {S0 S1 S2 S3 : DScope} {o3ft : Bool}
    {d0 d1 : DenoteState} {rt0 : Runtime} {isBool : Bool} {decTy : Ty}
    {tptr tlen dp dl p q dv dec decC p4 : String} {preMs callMs : List MStmt} {preStmt callStmt : CStmt}
    {argDecls : List CStmt} {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hR0 : SRel X S0 d0 d1 rt0) (hcd : CdDecodeCalldata d1.world w0 w1 w2 w3 bs)
    (hptr : lookupValue d1.bindings tptr = 196) (hlen : lookupValue d1.bindings tlen = bs.length)
    (hlk0 : rt0.lookupLocal? p4 = some (Value.bytes bs)) (hty : decTy = if isBool then .bool else .uint256)
    (hdp : dp ≠ tlen) (hpq : p ≠ q) (hdp_p : dp ≠ p) (hdp_q : dp ≠ q) (hdp_dl : dp ≠ dl) (hp_dv : p ≠ dv)
    (hfrPtr : tptr ∉ stmtListAssignedVars preMs) (hfrLen : tlen ∉ stmtListAssignedVars preMs)
    (hcdp : cdPreservingMStmts preMs = true) (hpr : declsPreserve p4 argDecls = true)
    (hzv : isZeroArgVoidCall preStmt = true) (hS2fmp : S2.fmp = some 128) (hdecC : decC ∉ S2.cnames)
    (hdpM : dp ∉ S2.mnames) (hdlM : dl ∉ S2.mnames) (hpM : p ∉ S2.mnames) (hqM : q ∉ S2.mnames) (hdvM : dv ∉ S2.mnames) (hdecM : dec ∉ S2.mnames)
    (hPre : StmtOK X S0 S1 true false (.entry []) preMs preStmt) (hArgs : StmtListOK X S1 S2 true false (.entry []) [] argDecls)
    (hCall : StmtOK X { S2.addLocal ⟨dec, decC, if isBool then 1 else 256, false⟩ with fmp := some 160 } S3 o3ft false (.entry []) callMs callStmt) :
    ∃ r, StmtEvals X.table X.ctx rt0 (.block [.block [.block [preStmt],
      .captureReturn [] (.block [.block (argDecls ++ [.varDecl decTy decC (some (cdDecodeCExpr isBool p4)), callStmt])])]]) r ∧
      VoidOutAgrees X (execStmtList X.oracle X.fields d1 (preMs ++ cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec ++ callMs)) r := by
  obtain ⟨r1, hr1, ho1⟩ := hPre d0 d1 rt0.pushScope.pushScope.pushScope hR0.pushScope.pushScope.pushScope
  have hblk1 := stmtEvals_block (stmtListEvals_singleton hr1)
  cases hpreM : execStmtList X.oracle X.fields d1 preMs with
  | «continue» d2 => cases r1 with
    | normal rt1 =>
      simp only [hpreM, OutRel] at ho1
      have hlk1 : rt1.popScope.lookupLocal? p4 = some (Value.bytes bs) := by
        simpa [Runtime.lookupLocal?, Runtime.popScope, Runtime.pushScope, lookupLocal_of_zeroArgVoidCall hzv hr1, LocalEnv.lookup?, Frame.lookup?] using hlk0
      have hcdw := execStmtList_cdPreserving preMs hcdp hpreM
      have hcd2 : CdDecodeCalldata d2.world w0 w1 w2 w3 bs :=
        ⟨hcd.hw0, hcd.hw1, hcd.hw2, hcd.hw3, hcd.hbs, hcd.hlen, hcdw.2 ▸ hcd.hsz_lo, hcdw.2 ▸ hcd.hsz_hi,
          hcdw.1 ▸ hcd.hcd0, hcdw.1 ▸ hcd.hcd1, hcdw.1 ▸ hcd.hcd2, hcdw.1 ▸ hcd.hcd3, hcdw.1 ▸ hcd.hcd4, hcdw.1 ▸ hcd.hcd5, fun h => hcdw.1 ▸ hcd.hcd6 h⟩
      have hdp0 : declsOf preStmt = [] := by cases preStmt <;> simp [isZeroArgVoidCall, declsOf] at hzv ⊢
      have hR1 : SRel X S1 d0 d2 rt1.popScope := (SRel.popBlock ho1.2.1 ho1.2.2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ (fun _ _ h => by rw [hdp0] at h; cases h) (by simp [Runtime.pushScope])).1
      obtain ⟨r2, hr2, ho2⟩ := hArgs d0 d2 rt1.popScope.pushScope.pushScope hR1.pushScope.pushScope
      cases r2 with
      | normal rt2 =>
        simp only [execStmtList_nil, OutRel] at ho2
        have hlk2 : rt2.lookupLocal? p4 = some (Value.bytes bs) := (declsPreserve_lookup hpr hr2).trans (by simpa [Runtime.lookupLocal?, Runtime.pushScope, LocalEnv.lookup?, Frame.lookup?] using hlk1)
        obtain ⟨r3, hr3, ho3⟩ := eval_cdDecode_inner ho2.2.1 hcd2 ((execStmtList_preserves_unwritten_binding hfrPtr hpreM).trans hptr) ((execStmtList_preserves_unwritten_binding hfrLen hpreM).trans hlen) hS2fmp hlk2 hty hdp hpq hdp_p hdp_q hdp_dl hp_dv hdecC hdpM hdlM hpM hqM hdvM hdecM hCall
        simpa only [List.append_assoc] using eval_cdDecode_wrap hpreM hblk1 hr2 hr3 ho3
      | _ => simp [execStmtList_nil, OutRel] at ho2
    | _ => simp [hpreM, OutRel] at ho1
  | revertWithData bytes => cases r1 with
    | reverted rt1 rd =>
      simp only [hpreM, OutRel] at ho1
      refine ⟨_, stmtEvals_block (stmtListEvals_singleton (stmtEvals_block (stmtListEvals_cons_reverted hblk1))), ?_⟩
      rw [List.append_assoc, Proofs.ModularCalls.execStmtList_append, hpreM]; exact ho1
    | _ => simp [hpreM, OutRel] at ho1
  | stop d2 => cases r1 with
    | returned rt1 vs => exact False.elim (not_returned_of_zeroArgVoidCall hzv hr1)
    | _ => simp [hpreM, OutRel] at ho1
  | _ => cases r1 <;> simp [hpreM, OutRel] at ho1

private theorem unCdDecodeBody_eq {p0 p1 p4 : String} {isBool : Bool} {body : CStmt}
    {preStmt callStmt : CStmt} {argDecls : List CStmt} {decC : String}
    (hb : unCdDecodeBody p0 p1 p4 isBool body = some (preStmt, argDecls, decC, callStmt)) :
    body = .block ([.assign (.var p0) (.castOp .uintCleanup 256 (.var p0)),
      .assign (.var p1) (.castOp .uintCleanup 256 (.var p1)), .skip, .skip, .skip] ++
      [.block [.block [.block [preStmt],
        .captureReturn [] (.block [.block (argDecls ++
          [.varDecl (if isBool then .bool else .uint256) decC (some (cdDecodeCExpr isBool p4)), callStmt])])]]]) := by
  unfold unCdDecodeBody at hb
  split at hb <;> try cases hb
  rename_i a0 a0' a1 a1' pre' innerStmts
  split at hb <;> try cases hb
  rename_i hc1
  cases hdrop : innerStmts.drop (innerStmts.length - 2) with
  | nil => simp [hdrop] at hb
  | cons s1 r1 => cases r1 with
    | nil => simp [hdrop] at hb
    | cons s2 r2 => cases r2 with
      | cons _ _ => simp [hdrop] at hb
      | nil =>
        cases s1 with
        | varDecl decTy decC' optE =>
          cases optE with
          | none => simp only [hdrop] at hb; cases hb
          | some decExpr =>
            simp only [hdrop] at hb
            have hsp0 : innerStmts = innerStmts.take (innerStmts.length - 2) ++
                [.varDecl decTy decC' (some decExpr), s2] := by
              rw [← hdrop, List.take_append_drop]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, _⟩ := hc1
            cases isBool <;> cases decTy <;> (simp only [CV.isBoolTy, Bool.false_and, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte] at hb; try cases hb)
            · cases hcd' : isCdDecodeCExpr false p4 decExpr with
              | false => simp [hcd'] at hb
              | true =>
                simp only [hcd', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
                conv => lhs; rw [hsp0]
                rw [isCdDecodeCExpr_eq hcd']; rfl
            · cases hcd' : isCdDecodeCExpr true p4 decExpr with
              | false => simp [hcd'] at hb
              | true =>
                simp only [hcd', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
                conv => lhs; rw [hsp0]
                rw [isCdDecodeCExpr_eq hcd']; rfl
        | _ => simp [hdrop] at hb

private theorem cdDecode_frame_lookups {p0 p1 p2 p3 p4 t0 t1 t2 t3 toff tbase tlen tptr : String}
    {w0 w1 w2 w3 : Nat} {bs : List Nat} {b0 : Env}
    (hcd_w0 : w0 < 2 ^ 256) (hcd_w1 : w1 < 2 ^ 256) (hcd_w2 : w2 < 2 ^ 160) (hcd_w3 : w3 < 2 ^ 160)
    (hndC : [p0, p1, p2, p3, p4].Nodup)
    (hndM : [t0, t1, t2, t3, toff, tbase, tlen, tptr].Nodup) :
    let fr : Frame := [(p0, Value.word w0), (p1, Value.word w1), (p2, Value.word w2),
      (p3, Value.word w3), (p4, Value.bytes bs)]
    let b1 := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue
      b0 t0 w0) t1 w1) t2 w2) t3 w3) toff 160) tbase 164) tlen bs.length) tptr 196
    let ls : List LocalLink := [⟨t0, p0, 256, false⟩, ⟨t1, p1, 256, false⟩,
      ⟨t2, p2, 160, false⟩, ⟨t3, p3, 160, false⟩]
    (∀ l ∈ ls, Frame.lookup? fr l.c = some (l.val (lookupValue b1 l.m)) ∧ lookupValue b1 l.m < 2 ^ l.bits) ∧
    Frame.lookup? fr p4 = some (Value.bytes bs) ∧
    Frame.lookup? fr p0 = some (Value.word w0) ∧ Frame.lookup? fr p1 = some (Value.word w1) := by
  intro fr b1 ls
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndC hndM
  obtain ⟨⟨hp01, hp02, hp03, hp04⟩, ⟨hp12, hp13, hp14⟩, ⟨hp23, hp24⟩, hp34, _⟩ := hndC
  obtain ⟨⟨ht01, ht02, ht03, ht0o, ht0b, ht0l, ht0p⟩, ⟨ht12, ht13, ht1o, ht1b, ht1l, ht1p⟩,
    ⟨ht23, ht2o, ht2b, ht2l, ht2p⟩, ⟨ht3o, ht3b, ht3l, ht3p⟩, _⟩ := hndM
  refine ⟨fun l hl => ?_,
    by simp [fr, Frame.lookup?, hp04, hp14, hp24, hp34],
    by simp [fr, Frame.lookup?],
    by simp [fr, Frame.lookup?, hp01]⟩
  simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨by simp [fr, Frame.lookup?, LocalLink.val, b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq,
      ht0p, ht0l, ht0b, ht0o, ht03, ht02, ht01],
      by simpa [b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq, ht0p, ht0l, ht0b, ht0o, ht03, ht02, ht01] using hcd_w0⟩
  · exact ⟨by simp [fr, Frame.lookup?, LocalLink.val, hp01, b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq,
      ht1p, ht1l, ht1b, ht1o, ht13, ht12],
      by simpa [b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq, ht1p, ht1l, ht1b, ht1o, ht13, ht12] using hcd_w1⟩
  · exact ⟨by simp [fr, Frame.lookup?, LocalLink.val, hp02, hp12, b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq,
      ht2p, ht2l, ht2b, ht2o, ht23],
      by simpa [b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq, ht2p, ht2l, ht2b, ht2o, ht23] using hcd_w2⟩
  · exact ⟨by simp [fr, Frame.lookup?, LocalLink.val, hp03, hp13, hp23, b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq,
      ht3p, ht3l, ht3b, ht3o],
      by simpa [b1, lookupValue_bindValue_ne, lookupValue_bindValue_eq, ht3p, ht3l, ht3b, ht3o] using hcd_w3⟩

private theorem exec_cdDecodePrologue_full {oracle : DenoteOracle} {fields : List Field}
    {d0 : DenoteState} {t0 t1 t2 t3 toff tbase tlen tptr : String}
    {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hcd : CdDecodeCalldata d0.world w0 w1 w2 w3 bs)
    (hndM : [t0, t1, t2, t3, toff, tbase, tlen, tptr].Nodup) :
    execStmtList oracle fields d0 (cdDecodePrologue t0 t1 t2 t3 toff tbase tlen tptr) =
      .continue { d0 with
        world := d0.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128),
        bindings := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue
          d0.bindings t0 w0) t1 w1) t2 w2) t3 w3) toff 160) tbase 164) tlen bs.length) tptr 196 } := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndM
  have h1 := exec_cdDecodePrologue_part1 (oracle := oracle) (fields := fields) (d := d0)
    (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) hcd
  set dMid : DenoteState := { d0 with
    world := d0.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128),
    bindings := bindValue (bindValue (bindValue (bindValue d0.bindings t0 w0) t1 w1) t2 w2) t3 w3 }
  have hcdMid : CdDecodeCalldata dMid.world w0 w1 w2 w3 bs :=
    ⟨hcd.hw0, hcd.hw1, hcd.hw2, hcd.hw3, hcd.hbs, hcd.hlen, hcd.hsz_lo, hcd.hsz_hi,
      hcd.hcd0, hcd.hcd1, hcd.hcd2, hcd.hcd3, hcd.hcd4, hcd.hcd5, hcd.hcd6⟩
  have h2 := exec_cdDecodePrologue_part2 (oracle := oracle) (fields := fields) (d := dMid)
    (toff := toff) (tbase := tbase) (tlen := tlen) (tptr := tptr)
    hcdMid hndM.2.2.2.2.2.1.1 (Ne.symm hndM.2.2.2.2.2.2.1)
  have hsp : cdDecodePrologue t0 t1 t2 t3 toff tbase tlen tptr =
      [ .mstore (.literal 64) (.literal 128),
        .letVar t0 (.calldataload (.literal 4)),
        .letVar t1 (.calldataload (.literal 36)),
        .ite (.lt (.calldataload (.literal 68)) (.literal (2 ^ 160))) [] [.revertEmpty],
        .letVar t2 (.calldataload (.literal 68)),
        .ite (.lt (.calldataload (.literal 100)) (.literal (2 ^ 160))) [] [.revertEmpty],
        .letVar t3 (.calldataload (.literal 100)) ] ++
      [ .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
        .letVar toff (.calldataload (.literal 132)),
        .ite (.le (.localVar toff) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tbase (.add (.literal 4) (.localVar toff)),
        .ite (.slt (.add (.localVar tbase) (.literal 31)) .calldatasize) [] [.revertEmpty],
        .letVar tlen (.calldataload (.localVar tbase)),
        .ite (.le (.localVar tlen) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tptr (.add (.localVar tbase) (.literal 32)),
        .ite (.le (.add (.localVar tptr) (.localVar tlen)) .calldatasize) [] [.revertEmpty] ] := rfl
  rw [hsp, execStmtList_append_continue _ h1]; exact h2

private theorem cdDecode_finish_cases {X : DCtx} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {cfn : FunctionDef}
    {prol mainMs body : List MStmt} {d1 : DenoteState} {args : List Value} {r : Result} {n : Nat}
    (hS : StorageAgrees world cs) (hev0 : X.ev0 = cs.events) (hret : cfn.returns = [])
    (hbody : body = prol ++ (mainMs ++ [.stop]))
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) prol = .continue d1)
    (hn : ∀ m, n ≤ m → cfn.call m X.table X.ctx cs args = some (pure (cfn.callBodyResult cs (r.mapRuntime Runtime.popScope))))
    (ho : VoidOutAgrees X (execStmtList X.oracle X.fields d1 mainMs) r) :
    DirectAgrees X.oracle X.fields X.errs X.evs body X.P X.table cfn world bindings bc imm X.ctx cs args := by
  apply DirectAgreesT.direct
  cases hst : execStmtList X.oracle X.fields d1 mainMs <;> cases r <;> rw [hst] at ho <;> simp only [VoidOutAgrees] at ho
  · rename_i d' rt'
    have hcb : cfn.callBodyResult cs (.normal rt'.popScope) = .returned rt'.state [] := by
      simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, hret, collectReturnBindings, collectReturnBindings.collect, Runtime.popScope]
    refine ⟨⟨true, [], d'.world⟩, by rw [hbody, executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_continue _ hst, execStmtList_singleton, exec_stop]; rfl,
      n, fun m hm => ⟨_, hn m hm, by simp only [Result.mapRuntime]; rw [hcb, hret]; exact ⟨rfl, by simp [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, ABI.encodeValuesAux?], ho.1, by rw [← hev0]; exact ho.2⟩⟩⟩
  · rename_i d' rt'; obtain ⟨hobs, hrw, hst', hlg⟩ := ho
    have hcb : cfn.callBodyResult cs (.normal rt'.popScope) = .returned rt'.state [] := by
      simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, hret, collectReturnBindings, collectReturnBindings.collect, Runtime.popScope]
    refine ⟨⟨true, [], d'.world⟩, by rw [hbody, executeBody_eq, execStmtList_append_continue _ hpro, Proofs.ModularCalls.execStmtList_append, hst]; simp [finishFrame, hobs, hrw],
      n, fun m hm => ⟨_, hn m hm, by simp only [Result.mapRuntime]; rw [hcb, hret]; exact ⟨rfl, by simp [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, ABI.encodeValuesAux?], hst', by rw [← hev0]; exact hlg⟩⟩⟩
  · rename_i d' rt' vs; obtain ⟨hobs, hrw, rfl, hst', hlg⟩ := ho
    have hcb : cfn.callBodyResult cs (.returned rt'.popScope []) = .returned rt'.state [] := by
      simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, FunctionDef.coerceReturnValues, hret, collectReturnBindings, collectReturnBindings.collect, coerceReturnBindings, Runtime.popScope]
    refine ⟨⟨true, [], d'.world⟩, by rw [hbody, executeBody_eq, execStmtList_append_continue _ hpro, Proofs.ModularCalls.execStmtList_append, hst]; simp [finishFrame, hobs, hrw],
      n, fun m hm => ⟨_, hn m hm, by simp only [Result.mapRuntime]; rw [hcb, hret]; exact ⟨rfl, by simp [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, ABI.encodeValuesAux?], hst', by rw [← hev0]; exact hlg⟩⟩⟩
  · rename_i bytes rt' rd
    refine ⟨⟨false, bytes, beginTransaction world⟩, by rw [hbody, executeBody_eq, execStmtList_append_continue _ hpro, Proofs.ModularCalls.execStmtList_append, hst]; rfl,
      n, fun m hm => ⟨_, hn m hm, by simp only [Result.mapRuntime]; exact ⟨rfl, ho, storageAgrees_begin hS, by rw [← hev0]; exact logsAgree_nil _ _ _⟩⟩⟩

private theorem cdDecode_finish {X : DCtx} {c : CdDecodeCert}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {cfn : FunctionDef} {body preMs callMs : List MStmt}
    {p0 p1 p2 p3 p4 decC : String} {preStmt callStmt : CStmt} {argDecls : List CStmt}
    {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hcd : CdDecodeCalldata (beginTransaction world) w0 w1 w2 w3 bs)
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world X.ctx) (hV0 : world.msgValue.val = 0)
    (hev0 : X.ev0 = cs.events)
    (hp : isCdDecodeParams cfn.params = some (p0, p1, p2, p3, p4))
    (hb : unCdDecodeBody p0 p1 p4 c.isBool cfn.body = some (preStmt, argDecls, decC, callStmt))
    (hret : cfn.returns = []) (hpay : cfn.payable = false)
    (hbody : body = cdDecodePrologue c.t0 c.t1 c.t2 c.t3 c.toff c.tbase c.tlen c.tptr ++
      ((preMs ++ cdDecodeWordStmts c.isBool c.tptr c.tlen c.dp c.dl c.p c.q c.dv c.dec ++ callMs) ++ [.stop]))
    (hndM : [c.t0, c.t1, c.t2, c.t3, c.toff, c.tbase, c.tlen, c.tptr].Nodup)
    (hmain : let d0 := initState X.errs world bindings bc imm
      let d1 : DenoteState := { d0 with world := d0.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128), bindings := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue d0.bindings c.t0 w0) c.t1 w1) c.t2 w2) c.t3 w3) c.toff 160) c.tbase 164) c.tlen bs.length) c.tptr 196 }
      let rt0 := (entryRuntime X.ctx cs [(p0, Value.word w0), (p1, Value.word w1), (p2, Value.word w2), (p3, Value.word w3), (p4, Value.bytes bs)]).pushScope
      ∃ r, StmtEvals X.table X.ctx rt0 (.block [.block [.block [preStmt],
        .captureReturn [] (.block [.block (argDecls ++ [.varDecl (if c.isBool then .bool else .uint256) decC (some (cdDecodeCExpr c.isBool p4)), callStmt])])]]) r ∧
        VoidOutAgrees X (execStmtList X.oracle X.fields d1 (preMs ++ cdDecodeWordStmts c.isBool c.tptr c.tlen c.dp c.dl c.p c.q c.dv c.dec ++ callMs)) r) :
    DirectAgrees X.oracle X.fields X.errs X.evs body X.P X.table cfn world bindings bc imm X.ctx cs
      [Value.word w0, Value.word w1, Value.word w2, Value.word w3, Value.bytes bs] := by
  have hpro := exec_cdDecodePrologue_full (oracle := X.oracle) (fields := X.fields) (d0 := initState X.errs world bindings bc imm) hcd hndM
  have hfr := cdDecode_initialFrame (bs := bs) hp hret hcd.hw0 hcd.hw1 hcd.hw2 hcd.hw3
  have hAcc : cfn.acceptsValue X.ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  obtain ⟨_, _, hl0, hl1⟩ := cdDecode_frame_lookups (bs := bs) (b0 := bindings) hcd.hw0 hcd.hw1 hcd.hw2 hcd.hw3 (cdDecode_params_inv hp).2 hndM
  have hpref := stmtEvals_cdDecode_prefix (X := X) (p0 := p0) (p1 := p1)
    (rt0 := (entryRuntime X.ctx cs [(p0, Value.word w0), (p1, Value.word w1), (p2, Value.word w2), (p3, Value.word w3), (p4, Value.bytes bs)]).pushScope)
    (by simp only [Runtime.pushScope, entryRuntime, Runtime.lookupLocal?, LocalEnv.lookup?]; rw [Frame.lookup?]; dsimp only; rw [hl0]) hcd.hw0
    (by simp only [Runtime.pushScope, entryRuntime, Runtime.lookupLocal?, LocalEnv.lookup?]; rw [Frame.lookup?]; dsimp only; rw [hl1]) hcd.hw1
  obtain ⟨r, hr, ho⟩ := hmain
  have hEvBody : StmtEvals X.table X.ctx (entryRuntime X.ctx cs [(p0, Value.word w0), (p1, Value.word w1), (p2, Value.word w2), (p3, Value.word w3), (p4, Value.bytes bs)]) cfn.body (r.mapRuntime Runtime.popScope) := by
    rw [unCdDecodeBody_eq hb]; exact stmtEvals_block (stmtListEvals_append_normal hpref (stmtListEvals_singleton hr))
  obtain ⟨n, hn⟩ := call_of_bodyEvals hAcc hfr hEvBody
  exact cdDecode_finish_cases hS hev0 hret hbody hpro hn ho

private theorem cdDecode_sound_run {st : DStatic} {c : CdDecodeCert} {body : List MStmt} {cfn : FunctionDef}
    {X : DCtx} {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {w0 w1 w2 w3 : Nat} {bs : List Nat}
    {p0 p1 p2 p3 p4 decC : String} {preStmt callStmt : CStmt} {argDecls : List CStmt} {o1 o2 o3}
    (hX : Conforms X st c.assume) (hcd : CdDecodeCalldata (beginTransaction world) w0 w1 w2 w3 bs)
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world X.ctx) (hV0 : world.msgValue.val = 0)
    (hev0 : X.ev0 = cs.events) (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees X.ctx cs imm ib.1 ib.2)
    (hT : X.usesTime = true → TimeAgrees world X.ctx) (hCB : X.cleanBoolSlots = true → CleanBoolSlots world)
    (hXimm : X.imm0 = cs.immutables) (hXimms : X.imms = c.assume.imms) (hXcb : X.cleanBoolSlots = c.assume.cleanBoolSlots)
    (hp : isCdDecodeParams cfn.params = some (p0, p1, p2, p3, p4))
    (hb : unCdDecodeBody p0 p1 p4 c.isBool cfn.body = some (preStmt, argDecls, decC, callStmt))
    (hlen : ¬ body.length < 16 + c.preLen + (if c.isBool then 12 else 11) + 1)
    (ho1 : chkStmt st c.assume { locals := [⟨c.t0, p0, 256, false⟩, ⟨c.t1, p1, 256, false⟩, ⟨c.t2, p2, 160, false⟩, ⟨c.t3, p3, 160, false⟩], fmp := some 128 } (.entry []) c.preCert ((body.drop 16).take c.preLen) preStmt = some o1)
    (ho2 : chkList st c.assume o1.S (.entry []) c.argCert [] argDecls = some o2)
    (ho3 : chkStmt st c.assume { o2.S.addLocal ⟨c.dec, decC, if c.isBool then 1 else 256, false⟩ with fmp := some 160 } (.entry []) c.callCert ((body.drop (16 + c.preLen + (if c.isBool then 12 else 11))).dropLast) callStmt = some o3)
    (hret : cfn.returns = []) (hpay : cfn.payable = false)
    (hprol : isCdPrologue c.t0 c.t1 c.t2 c.t3 c.toff c.tbase c.tlen c.tptr (body.take 16) = true)
    (hdec : isCdDec c.isBool c.tptr c.tlen c.dp c.dl c.p c.q c.dv c.dec ((body.drop (16 + c.preLen)).take (if c.isBool then 12 else 11)) = true)
    (hstop : body.getLast?.map MSV.isStop = some true) (hndM : nodupB [c.t0, c.t1, c.t2, c.t3, c.toff, c.tbase, c.tlen, c.tptr] = true)
    (hdp : c.dp ≠ c.tlen) (hpq : c.p ≠ c.q) (hdp_p : c.dp ≠ c.p) (hdp_q : c.dp ≠ c.q) (hdp_dl : c.dp ≠ c.dl) (hp_dv : c.p ≠ c.dv)
    (hfrPtr : (asgL ((body.drop 16).take c.preLen)).contains c.tptr = false) (hfrLen : (asgL ((body.drop 16).take c.preLen)).contains c.tlen = false)
    (ho1ft : o1.ft = true) (ho1rv : o1.rv = false) (ho2ft : o2.ft = true) (ho2rv : o2.rv = false) (ho2fmp : o2.S.fmp = some 128)
    (hpr : declsPreserve p4 argDecls = true) (hzv : isZeroArgVoidCall preStmt = true) (hdecC : o2.S.cnames.contains decC = false)
    (hdpM : o2.S.mnames.contains c.dp = false) (hdlM : o2.S.mnames.contains c.dl = false) (hpM : o2.S.mnames.contains c.p = false)
    (hqM : o2.S.mnames.contains c.q = false) (hdvM : o2.S.mnames.contains c.dv = false) (hdecM : o2.S.mnames.contains c.dec = false)
    (ho3rv : o3.rv = false) (hcdp : cdPreservingMStmts ((body.drop 16).take c.preLen) = true) :
    DirectAgrees X.oracle X.fields X.errs X.evs body X.P X.table cfn world bindings bc imm X.ctx cs [Value.word w0, Value.word w1, Value.word w2, Value.word w3, Value.bytes bs] := by
  have hndM' := nodupB_sound hndM
  obtain ⟨hloc, hlk4, _, _⟩ := cdDecode_frame_lookups (bs := bs) (b0 := bindings) hcd.hw0 hcd.hw1 hcd.hw2 hcd.hw3 (cdDecode_params_inv hp).2 hndM'
  have hR0 := initial_sRel (X := X) (ls := [⟨c.t0, p0, 256, false⟩, ⟨c.t1, p1, 256, false⟩, ⟨c.t2, p2, 160, false⟩, ⟨c.t3, p3, 160, false⟩]) (fmp := some 128) (sa := [])
    (d := { initState X.errs world bindings bc imm with world := (initState X.errs world bindings bc imm).world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128), bindings := bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue (bindValue bindings c.t0 w0) c.t1 w1) c.t2 w2) c.t3 w3) c.toff 160) c.tbase 164) c.tlen bs.length) c.tptr 196 })
    rfl hS rfl hloc ⟨hEnv.sender, hEnv.self, hT⟩ ⟨hXimm.symm, fun ib hib => by rw [hXimms] at hib; simpa [ImmOK, ImmAgrees, initState, hXimm] using hImm ib hib⟩ rfl hev0
    (fun fp hfp => by cases hfp; exact ⟨by rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by decide), writePhysicalMemoryWord_coherent _ _ _⟩)
    (hcb := hCB) (hsa := fun _ h => by cases h)
  have hPre := chkStmt_sound hX c.preCert ho1; rw [ho1ft, ho1rv] at hPre
  have hArgs := chkList_sound hX c.argCert ho2; rw [ho2ft, ho2rv] at hArgs
  have hCall := chkStmt_sound hX c.callCert ho3; rw [ho3rv] at hCall
  have hcd1 : CdDecodeCalldata ((initState X.errs world bindings bc imm).world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128)) w0 w1 w2 w3 bs :=
    ⟨hcd.hw0, hcd.hw1, hcd.hw2, hcd.hw3, hcd.hbs, hcd.hlen, hcd.hsz_lo, hcd.hsz_hi, hcd.hcd0, hcd.hcd1, hcd.hcd2, hcd.hcd3, hcd.hcd4, hcd.hcd5, hcd.hcd6⟩
  have hltp : c.tlen ≠ c.tptr := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndM'; exact hndM'.2.2.2.2.2.2.1
  have hmain := eval_cdDecode_main (tptr := c.tptr) (tlen := c.tlen) hR0.pushScope hcd1
    (by simp [lookupValue_bindValue_eq]) (by rw [lookupValue_bindValue_ne _ _ hltp, lookupValue_bindValue_eq])
    (by simp only [Runtime.pushScope, entryRuntime, Runtime.lookupLocal?, LocalEnv.lookup?]; rw [Frame.lookup?]; dsimp only; rw [hlk4]) rfl
    hdp hpq hdp_p hdp_q hdp_dl hp_dv (by rw [← asgL_eq]; exact not_mem_of_false hfrPtr) (by rw [← asgL_eq]; exact not_mem_of_false hfrLen) hcdp
    hpr hzv ho2fmp (not_mem_of_false hdecC) (not_mem_of_false hdpM) (not_mem_of_false hdlM) (not_mem_of_false hpM) (not_mem_of_false hqM) (not_mem_of_false hdvM) (not_mem_of_false hdecM) hPre hArgs hCall
  have hbody := exec_cdDecode_body_split hlen hstop; rw [isCdPrologue_eq hprol, isCdDec_eq hdec] at hbody
  exact cdDecode_finish hcd hS hEnv hV0 hev0 hp hb hret hpay hbody hndM' hmain

/-- **Soundness of `chkCdDecode`:** any `(uint256, uint256, address, address, bytes calldata)`
    void entry point accepted by `chkCdDecode` satisfies `DirectAgrees` on arbitrary storage,
    environment, and well-formed `CdDecodeCalldata`. -/
theorem cdDecode_sound {st : DStatic} {c : CdDecodeCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkCdDecode st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hcd : CdDecodeCalldata (beginTransaction world) w0 w1 w2 w3 bs)
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls) (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx cs
      [Value.word w0, Value.word w1, Value.word w2, Value.word w3, Value.bytes bs] := by
  unfold chkCdDecode at hc
  cases hp : isCdDecodeParams cfn.params with
  | none => simp [hp] at hc
  | some ps =>
    rcases ps with ⟨p0, p1, p2, p3, p4⟩; simp only [hp] at hc
    cases hb : unCdDecodeBody p0 p1 p4 c.isBool cfn.body with
    | none => simp [hb] at hc
    | some bparts =>
      rcases bparts with ⟨preStmt, argDecls, decC, callStmt⟩; simp only [hb] at hc
      by_cases hlen : body.length < 16 + c.preLen + (if c.isBool then 12 else 11) + 1
      · simp [hlen] at hc
      · simp only [hlen, ↓reduceIte] at hc
        cases ho1 : chkStmt st c.assume { locals := [⟨c.t0, p0, 256, false⟩, ⟨c.t1, p1, 256, false⟩, ⟨c.t2, p2, 160, false⟩, ⟨c.t3, p3, 160, false⟩], fmp := some 128 } (.entry []) c.preCert ((body.drop 16).take c.preLen) preStmt with
        | none => simp [ho1] at hc
        | some o1 =>
          simp only [ho1] at hc
          cases ho2 : chkList st c.assume o1.S (.entry []) c.argCert [] argDecls with
          | none => simp [ho2] at hc
          | some o2 =>
            simp only [ho2] at hc
            cases ho3 : chkStmt st c.assume { o2.S.addLocal ⟨c.dec, decC, if c.isBool then 1 else 256, false⟩ with fmp := some 160 } (.entry []) c.callCert ((body.drop (16 + c.preLen + (if c.isBool then 12 else 11))).dropLast) callStmt with
            | none => simp [ho3] at hc
            | some o3 =>
              simp only [ho3, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hc
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hret, hpay⟩, hprol⟩, hdec⟩, hstop⟩, hndM⟩, hdp⟩, hpq⟩, hdp_p⟩, hdp_q⟩, hdp_dl⟩, hp_dv⟩, hfrPtr⟩, hfrLen⟩,
                ho1ft⟩, ho1rv⟩, _⟩, ho2ft⟩, ho2rv⟩, ho2fmp⟩, hpr⟩, hzv⟩, hdecC⟩, hdpM⟩, hdlM⟩, hpM⟩, hqM⟩, hdvM⟩, hdecM⟩, ho3rv⟩, _⟩, hcdp⟩, hstChk⟩, hnoAK⟩ := hc
              let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, c.assume.cleanBoolSlots⟩
              have hX : Conforms X st c.assume := ⟨rfl, rfl, rfl, rfl, rfl, hL, hstChk ▸ hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, rfl, fun h => by rw [hnoAK] at h; cases h⟩
              exact cdDecode_sound_run hX hcd hS hEnv hV0 rfl hImm hT hCB rfl rfl rfl hp hb hlen ho1 ho2 ho3 hret hpay hprol hdec hstop hndM hdp hpq hdp_p hdp_q hdp_dl hp_dv hfrPtr hfrLen ho1ft ho1rv ho2ft ho2rv ho2fmp hpr hzv hdecC hdpM hdlM hpM hqM hdvM hdecM ho3rv hcdp

end VeritySolidCore.Direct.Bytes
