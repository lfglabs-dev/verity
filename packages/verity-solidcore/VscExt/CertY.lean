-- Generic library content. See README.md, section "How to use", "v3 layer".
import VscExt.CertX
import VscExt.SafeEnv

/-!
# The v3 checker layer (`VscExt.CertY`)

ext-lib v2 (`StX` / `LCX`, `VscExt.CertX`) is frozen. New statement rules are added in a layer on
top of it: `StY` / `LCY` embed every v2 certificate unchanged (`StY.x`, `LCY.x`) and add

* `StY.envPure c` — one statement checked at the source level by the library's `chkStmt` (`c : StC`)
  and lifted with `envSafe` (`VscExt.SafeEnv`): an assignment or declaration whose right-hand side
  reads the environment (e.g. a packed-lane store of `uintN(block.timestamp)`);
* `StY.block b`, `LCY.item n y t`, `LCY.last y` — the list structure, so a `StY` can appear anywhere
  in a body;
* `LCY.pre nM nC c t` — a closed prefix (`nM` model / `nC` SolidCore statements) checked by the v2
  list checker (`c : LCX`, e.g. a storage-pointer prelude `LCX.mutList`), falling through, then `t`;
* `StY.callRet1 …` — an internal call returning one word whose callee body is checked by this layer
  (as `StX.callRet1`);
* `StY.callVoid …` / `StY.captureVoid …` — a void internal call / a `captureReturn` wrapper whose
  body is checked by this layer (as the library's `StCA.callVoid` / `StCA.captureVoid`).

`chkStY_sound` / `chkListY_sound` give the library's byte-level judgments `StmtOKAE` /
`StmtListOKAE`, with the same hypotheses as `chkStX_sound` (`Conforms`, `ExecEnv`, `ModeOK`; value
calls / SafeERC20 environments only for embedded library certificates that use them).
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

open private chkStmtE_callRet1_step chkStmtE_callVoid_step stmtOKAE_captureVoid
  from VeritySolidCore.Direct.Bytes.CertFnESound

set_option autoImplicit false

/-- Side condition of `StY.envPure` (as the library's `mutPure`, with `envSafe`). -/
def envPureSide (st : DStatic) (noAlias sv : List String) (ms : List VeritySolidCore.Direct.MStmt)
    (s : CStmt) : Bool :=
  sv.all (fun v => !(asgL ms).contains v) && noAlias.isEmpty && mutSafeMStmts st.fields ms && envSafe s

theorem envPure_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas cap : Nat}
    {ans : Answerer} {noAlias sv : List String} {S S1 : DScope} {ft rv : Bool} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {s : CStmt} (hX : Conforms X st A)
    (hc : envPureSide st noAlias sv ms s = true) (hP : StmtOK X S S1 ft rv md ms s) :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S1 ft rv md ms s := by
  simp only [envPureSide, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hfr, rfl⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM
  exact stmtOK_to_mutOKAE_env hP (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC

mutual
/-- v3 statement certificate. -/
inductive StY where
  | x (c : StX)
  | envPure (c : StC)
  | block (b : LCY)
  | callRet1 (mret : String) (retBits : Nat) (srcs : List ArgSrc) (noAliasC : List String) (body : StY)
  | callVoid (srcs : List ArgSrc) (noAliasC : List String) (body : StY)
  | captureVoid (body : StY)
  deriving Repr

/-- v3 list certificate. -/
inductive LCY where
  | x (c : LCX)
  | pre (nM nC : Nat) (c : LCX) (t : LCY)
  | item (n : Nat) (y : StY) (t : LCY)
  | last (y : StY)
  deriving Repr
end

mutual
def StY.usesValueCall : StY → Bool
  | .x c => c.usesValueCall
  | .envPure _ => false
  | .block b => b.usesValueCall
  | .callRet1 _ _ _ _ body => body.usesValueCall
  | .callVoid _ _ body => body.usesValueCall
  | .captureVoid body => body.usesValueCall

def LCY.usesValueCall : LCY → Bool
  | .x c => c.usesValueCall
  | .pre _ _ c t => c.usesValueCall || t.usesValueCall
  | .item _ y t => y.usesValueCall || t.usesValueCall
  | .last y => y.usesValueCall
end

mutual
def StY.usesSafeERC20 : StY → Bool
  | .x c => c.usesSafeERC20
  | .envPure _ => false
  | .block b => b.usesSafeERC20
  | .callRet1 _ _ _ _ body => body.usesSafeERC20
  | .callVoid _ _ body => body.usesSafeERC20
  | .captureVoid body => body.usesSafeERC20

def LCY.usesSafeERC20 : LCY → Bool
  | .x c => c.usesSafeERC20
  | .pre _ _ c t => c.usesSafeERC20 || t.usesSafeERC20
  | .item _ y t => y.usesSafeERC20 || t.usesSafeERC20
  | .last y => y.usesSafeERC20
end

mutual
/-- The v3 statement checker. -/
def chkStY (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : StY → List VeritySolidCore.Direct.MStmt → CStmt → Option OutE
  | .x c, ms, cs => chkStX st A noAlias S cap sv md c ms cs
  | .envPure c, ms, s =>
      if envPureSide st noAlias sv ms s then
        match chkStmt st A S md c ms s with
        | some o => if o.S.fmp.isNone && o.S.smallArr.isEmpty then some ⟨o.S, cap, true, o.ft, o.rv⟩ else none
        | none => none
      else none
  | .block b, ms, cs =>
      match cs with
      | .block css => (chkListY st A noAlias S cap sv md b ms css).map fun o =>
          { o with S := o.S.filterC (declsOfList css) }
      | _ => none
  | .callRet1 mret retBits srcs noAliasC body, ms, cs =>
      match CV.captureReturn? cs with
      | some ([t], inner) =>
          match CV.internalCall? inner with
          | some ([t'], g, args) =>
              match argVars args, st.lk g with
              | some as, some G =>
                  match G.returns with
                  | [b] =>
                      if t == t' && sv.isEmpty && !b.isStorageRef &&
                          isWordRetTyB b.ty retBits && S.holdsWord t &&
                          !S.mnames.contains mret &&
                          srcs.all argSrcNonPtr && callOKAnyB S G as srcs ms then
                        match chkStY { st with checked := true } A noAliasC
                            (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap []
                            (.callee [(.localVar mret, retBits)]) body ms G.body with
                        | some o =>
                            if !o.ft && o.rv then
                              some ⟨{ (S.dropC t).addLocal ⟨mret, t, retBits, false⟩ with
                                fmp := none, smallArr := o.S.smallArr }, o.cap, o.keepE, true, false⟩
                            else none
                        | none => none
                      else none
                  | _ => none
              | _, _ => none
          | _ => none
      | _ => none
  | .callVoid srcs noAliasC body, ms, cs =>
      match CV.captureReturn? cs with
      | some ([], inner) =>
          match CV.internalCall? inner with
          | some ([], g, args) =>
              match argVars args, st.lk g with
              | some as, some G =>
                  if sv.isEmpty && G.returns.isEmpty && srcs.all argSrcNonPtr &&
                      callOKAnyB S G as srcs ms then
                    match chkStY { st with checked := true } A noAliasC
                        (calleeScope G.params srcs S.fmp S.smallArr S.consts) cap [] (.callee [])
                        body ms G.body with
                    | some o =>
                        if !o.rv then
                          some ⟨{ S with fmp := o.S.fmp, smallArr := o.S.smallArr }, o.cap, o.keepE, true, false⟩
                        else none
                    | none => none
                  else none
              | _, _ => none
          | _ => none
      | _ => none
  | .captureVoid body, ms, cs =>
      match CV.captureReturn? cs with
      | some (_, inner) =>
          if (declsOf inner).isEmpty then
            match chkStY st A noAlias S cap sv (.callee []) body ms inner with
            | some o => if !o.rv then some ⟨o.S, o.cap, o.keepE, o.ft, false⟩ else none
            | none => none
          else none
      | none => none

/-- The v3 list checker. -/
def chkListY (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : LCY → List VeritySolidCore.Direct.MStmt → List CStmt → Option OutE
  | .x c, ms, cs => chkListX st A noAlias S cap sv md c ms cs
  | .pre nM nC c t, ms, cs =>
      if nM ≤ ms.length && nC ≤ cs.length then
        match chkListX st A noAlias S cap sv md c (ms.take nM) (cs.take nC) with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListY st A noAlias o1.S o1.cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .item n y t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStY st A noAlias S cap sv md y (ms.take n) c with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListY st A noAlias o1.S o1.cap sv md t (ms.drop n) cs
            else none
        | none => none
      else none
  | .item _ _ _, _, [] => none
  | .last y, ms, [c] => chkStY st A noAlias S cap sv md y ms c
  | .last _, _, _ => none
end

mutual
/-- **Soundness of the v3 statement checker.** -/
theorem chkStY_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : StY) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkStY st A noAlias S cap sv md c ms cs = some o →
      StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .x c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkStX_sound hX E c hVF hSE hmd h
  | .envPure c, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [chkStY] at h
      split at h; swap; · cases h
      rename_i hc
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      cases h
      exact envPure_step hX hc (chkStmt_sound hX c ho1)
  | .block b, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      cases cs with
      | block css =>
        simp only [chkStY, Option.map_eq_some_iff] at h
        obtain ⟨o1, ho1, rfl⟩ := h
        exact stmtOKAE_block_pub hmd (chkListY_sound hX E b hVF hSE hmd ho1)
      | _ => simp [chkStY] at h
  | .callRet1 mret retBits srcs noAliasC body, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      unfold chkStY at h; split at h; swap; cases h; rename_i t inner hcr; split at h; swap; cases h
      rename_i t' g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h
      rename_i b hret; split at h; swap; cases h; rename_i hc; split at h; swap; cases h
      rename_i o1 ho1; split at h; swap; cases h; rename_i hfrv; cases h
      exact chkStmtE_callRet1_step (o1 := o1) hX hcr hic has hG hret hc hfrv
        (chkStY_sound (Adv0 := Adv0) (gas := gas) hX.chk
          ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (modeOK_callee _ _) ho1)
  | .callVoid _ _ body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStY at h; split at h; swap; cases h; rename_i inner hcr; split at h; swap; cases h
      rename_i g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h
      rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h
      rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      exact chkStmtE_callVoid_step (o1 := o1) hX hcr hic has hG hc hrv
        (chkStY_sound (Adv0 := Adv0) (gas := gas) hX.chk
          ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (hrv' ▸ modeOK_callee []) ho1)
  | .captureVoid body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStY at h; split at h; swap; cases h; rename_i ts inner hcr; split at h; swap; cases h
      rename_i hd; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h
      rename_i hrv; cases h
      simp only [Bool.not_eq_true', List.isEmpty_iff] at hd hrv; rw [CV.captureReturn?_eq hcr]
      have hb := chkStY_sound (Adv0 := Adv0) (gas := gas) hX E body hVF hSE (hrv ▸ modeOK_callee []) ho1
      rw [hrv] at hb; exact stmtOKAE_captureVoid hb hd

/-- **Soundness of the v3 list checker.** -/
theorem chkListY_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCY) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : List CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkListY st A noAlias S cap sv md c ms cs = some o →
      StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .x c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkListX_sound hX E c hVF hSE hmd h
  | .pre nM nC c t, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      simp only [chkListY] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkListX_sound (gas := gas) hX E c (fun hu => hVF (by simp [LCY.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCY.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListY_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCY.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCY.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
      exact stmtListOKAE_append_pub hmd h1 h2
  | .item n y t, S, cap, sv, md, ms, c :: cs, o, hVF, hSE, hmd, h => by
      simp only [chkListY] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkStY_sound (gas := gas) hX E y (fun hu => hVF (by simp [LCY.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCY.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListY_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCY.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCY.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop n ms]
      exact stmtListOKAE_cons_pub hmd h1 h2
  | .item _ _ _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListY] at h
  | .last y, S, cap, sv, md, ms, [c], o, hVF, hSE, hmd, h => by
      simp only [chkListY] at h
      exact stmtListOKAE_singleton_pub (chkStY_sound (gas := gas) hX E y
        (fun hu => hVF (by simp [LCY.usesValueCall, hu])) (fun hu => hSE (by simp [LCY.usesSafeERC20, hu]))
        hmd h)
  | .last _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListY] at h
  | .last _, _, _, _, _, _, _ :: _ :: _, _, _, _, _, h => by simp [chkListY] at h
end

end VscExt
