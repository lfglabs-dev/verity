-- Generic library content. See README.md, section "Pointer getters (v5)".
import VscExt.CertY
import VscExt.PtrGet

/-!
# The v5 checker layer (`VscExt.CertZ`)

ext-lib v3/v4 (`StY` / `LCY`, `VscExt.CertY`) is frozen. `StZ` / `LCZ` embed every v3 certificate
unchanged (`StZ.y`, `LCZ.y`) and add

* `StZ.ptr c` — one statement certified by the pointer-getter layer (`c : SP`, `VscExt.PtrGet`):
  a call to an internal function returning a storage pointer whose body uses
  `storageAliasAssignFrom`, nested pointer-getter calls and field checks through the pointer;
* the list structure and the call forms of `StY` (`block`, `callRet1`, `callVoid`, `captureVoid`,
  `pre`, `item`, `last`), with bodies checked by this layer.

`chkStZ_sound` / `chkListZ_sound` give the library's byte-level judgments `StmtOKAE` /
`StmtListOKAE`, with the same hypotheses as `chkStY_sound`.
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

mutual
/-- v5 statement certificate. -/
inductive StZ where
  | y (c : StY)
  | ptr (c : SP)
  | block (b : LCZ)
  | callRet1 (mret : String) (retBits : Nat) (srcs : List ArgSrc) (noAliasC : List String) (body : StZ)
  | callVoid (srcs : List ArgSrc) (noAliasC : List String) (body : StZ)
  | captureVoid (body : StZ)
  deriving Repr

/-- v5 list certificate. -/
inductive LCZ where
  | y (c : LCY)
  | pre (nM nC : Nat) (c : LCX) (t : LCZ)
  | item (n : Nat) (y : StZ) (t : LCZ)
  | last (y : StZ)
  deriving Repr
end

mutual
def StZ.usesValueCall : StZ → Bool
  | .y c => c.usesValueCall
  | .ptr _ => false
  | .block b => b.usesValueCall
  | .callRet1 _ _ _ _ body => body.usesValueCall
  | .callVoid _ _ body => body.usesValueCall
  | .captureVoid body => body.usesValueCall

def LCZ.usesValueCall : LCZ → Bool
  | .y c => c.usesValueCall
  | .pre _ _ c t => c.usesValueCall || t.usesValueCall
  | .item _ y t => y.usesValueCall || t.usesValueCall
  | .last y => y.usesValueCall
end

mutual
def StZ.usesSafeERC20 : StZ → Bool
  | .y c => c.usesSafeERC20
  | .ptr _ => false
  | .block b => b.usesSafeERC20
  | .callRet1 _ _ _ _ body => body.usesSafeERC20
  | .callVoid _ _ body => body.usesSafeERC20
  | .captureVoid body => body.usesSafeERC20

def LCZ.usesSafeERC20 : LCZ → Bool
  | .y c => c.usesSafeERC20
  | .pre _ _ c t => c.usesSafeERC20 || t.usesSafeERC20
  | .item _ y t => y.usesSafeERC20 || t.usesSafeERC20
  | .last y => y.usesSafeERC20
end

mutual
/-- The v5 statement checker. -/
def chkStZ (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : StZ → List VeritySolidCore.Direct.MStmt → CStmt → Option OutE
  | .y c, ms, cs => chkStY st A noAlias S cap sv md c ms cs
  | .ptr c, ms, s => chkPtrX st A noAlias S cap sv md c ms s
  | .block b, ms, cs =>
      match cs with
      | .block css => (chkListZ st A noAlias S cap sv md b ms css).map fun o =>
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
                        match chkStZ { st with checked := true } A noAliasC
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
                    match chkStZ { st with checked := true } A noAliasC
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
            match chkStZ st A noAlias S cap sv (.callee []) body ms inner with
            | some o => if !o.rv then some ⟨o.S, o.cap, o.keepE, o.ft, false⟩ else none
            | none => none
          else none
      | none => none

/-- The v5 list checker. -/
def chkListZ (st : DStatic) (A : DAssume) (noAlias : List String) (S : DScope) (cap : Nat)
    (sv : List String) (md : Mode) : LCZ → List VeritySolidCore.Direct.MStmt → List CStmt → Option OutE
  | .y c, ms, cs => chkListY st A noAlias S cap sv md c ms cs
  | .pre nM nC c t, ms, cs =>
      if nM ≤ ms.length && nC ≤ cs.length then
        match chkListX st A noAlias S cap sv md c (ms.take nM) (cs.take nC) with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListZ st A noAlias o1.S o1.cap sv md t (ms.drop nM) (cs.drop nC)
            else none
        | none => none
      else none
  | .item n y t, ms, c :: cs =>
      if n ≤ ms.length then
        match chkStZ st A noAlias S cap sv md y (ms.take n) c with
        | some o1 =>
            if o1.ft && !o1.rv && o1.keepE then
              chkListZ st A noAlias o1.S o1.cap sv md t (ms.drop n) cs
            else none
        | none => none
      else none
  | .item _ _ _, _, [] => none
  | .last y, ms, [c] => chkStZ st A noAlias S cap sv md y ms c
  | .last _, _, _ => none
end

mutual
/-- **Soundness of the v5 statement checker.** -/
theorem chkStZ_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : StZ) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkStZ st A noAlias S cap sv md c ms cs = some o →
      StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .y c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkStY_sound hX E c hVF hSE hmd h
  | .ptr c, _, _, _, _, _, _, _, _, _, _, h => chkPtrX_sound hX h
  | .block b, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      cases cs with
      | block css =>
        simp only [chkStZ, Option.map_eq_some_iff] at h
        obtain ⟨o1, ho1, rfl⟩ := h
        exact stmtOKAE_block_pub hmd (chkListZ_sound hX E b hVF hSE hmd ho1)
      | _ => simp [chkStZ] at h
  | .callRet1 mret retBits srcs noAliasC body, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      unfold chkStZ at h; split at h; swap; cases h; rename_i t inner hcr; split at h; swap; cases h
      rename_i t' g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h
      rename_i b hret; split at h; swap; cases h; rename_i hc; split at h; swap; cases h
      rename_i o1 ho1; split at h; swap; cases h; rename_i hfrv; cases h
      exact chkStmtE_callRet1_step (o1 := o1) hX hcr hic has hG hret hc hfrv
        (chkStZ_sound (Adv0 := Adv0) (gas := gas) hX.chk
          ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (modeOK_callee _ _) ho1)
  | .callVoid _ _ body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStZ at h; split at h; swap; cases h; rename_i inner hcr; split at h; swap; cases h
      rename_i g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h
      rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h
      rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      exact chkStmtE_callVoid_step (o1 := o1) hX hcr hic has hG hc hrv
        (chkStZ_sound (Adv0 := Adv0) (gas := gas) hX.chk
          ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF
          (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (hrv' ▸ modeOK_callee []) ho1)
  | .captureVoid body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStZ at h; split at h; swap; cases h; rename_i ts inner hcr; split at h; swap; cases h
      rename_i hd; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h
      rename_i hrv; cases h
      simp only [Bool.not_eq_true', List.isEmpty_iff] at hd hrv; rw [CV.captureReturn?_eq hcr]
      have hb := chkStZ_sound (Adv0 := Adv0) (gas := gas) hX E body hVF hSE (hrv ▸ modeOK_callee []) ho1
      rw [hrv] at hb; exact stmtOKAE_captureVoid hb hd

/-- **Soundness of the v5 list checker.** -/
theorem chkListZ_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv} {gas : Nat}
    {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCZ) {S : DScope} {cap : Nat} {sv : List String} {md : Mode}
      {ms : List VeritySolidCore.Direct.MStmt} {cs : List CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkListZ st A noAlias S cap sv md c ms cs = some o →
      StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .y c, _, _, _, _, _, _, _, hVF, hSE, hmd, h => chkListY_sound hX E c hVF hSE hmd h
  | .pre nM nC c t, S, cap, sv, md, ms, cs, o, hVF, hSE, hmd, h => by
      simp only [chkListZ] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkListX_sound (gas := gas) hX E c (fun hu => hVF (by simp [LCZ.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCZ.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListZ_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCZ.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCZ.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
      exact stmtListOKAE_append_pub hmd h1 h2
  | .item n y t, S, cap, sv, md, ms, c :: cs, o, hVF, hSE, hmd, h => by
      simp only [chkListZ] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i o1 ho1
      split at h; swap; · cases h
      rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨hft, hrv⟩, hke⟩ := hok
      have h1 := chkStZ_sound (gas := gas) hX E y (fun hu => hVF (by simp [LCZ.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCZ.usesSafeERC20, hu])) (fun r m l => hmd r m l) ho1
      rw [hft, hrv, hke] at h1
      have h2 := chkListZ_sound (gas := gas) hX E t (fun hu => hVF (by simp [LCZ.usesValueCall, hu]))
        (fun hu => hSE (by simp [LCZ.usesSafeERC20, hu])) hmd h
      rw [← List.take_append_drop n ms]
      exact stmtListOKAE_cons_pub hmd h1 h2
  | .item _ _ _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListZ] at h
  | .last y, S, cap, sv, md, ms, [c], o, hVF, hSE, hmd, h => by
      simp only [chkListZ] at h
      exact stmtListOKAE_singleton_pub (chkStZ_sound (gas := gas) hX E y
        (fun hu => hVF (by simp [LCZ.usesValueCall, hu])) (fun hu => hSE (by simp [LCZ.usesSafeERC20, hu]))
        hmd h)
  | .last _, _, _, _, _, _, [], _, _, _, _, h => by simp [chkListZ] at h
  | .last _, _, _, _, _, _, _ :: _ :: _, _, _, _, _, h => by simp [chkListZ] at h
end

end VscExt
