import VeritySolidCore.Direct.Bytes.CertFnE
import VeritySolidCore.Direct.D15b.Cert2Sound
import VeritySolidCore.Direct.Bytes.ModEntry
import VeritySolidCore.Direct.Bytes.InternalCallBytesA
import VeritySolidCore.Direct.Round5Rules

/-!
# Soundness of the general environment-relative direct checker (`CertFnESound`)

Proves `directCertE_sound`: every accepted `DFnCertE` (void or returning scalar/`fixedBytes`
values) proves `DirectAgreesE` for every caller, storage, argument words, and correlated external
adversary/answerer pair, with zero per-function unproved obligations.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.PhysicalMemory
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.D15b VeritySolidCore.Bridge
open EvmCompiler.Simulation (Interaction)

set_option autoImplicit false

/-! ## Environment-relative judgment with `SelfVarsOK`, `NoStorageAliasIn`, and `code256` -/

/-- Every model variable in `sv` holds `thisAddress` (`< 2^160`). -/
def SelfVarsOK (sv : List String) (d : DenoteState) : Prop :=
  ∀ v ∈ sv, lookupValue d.bindings v = d.world.thisAddress.val ∧ d.world.thisAddress.val < 2 ^ 160

/-- Environment hypotheses shared across all rules of a `DFnCertE` derivation. -/
structure ExecEnv (X : DCtx) (A : Adv) (ans : Answerer) : Prop where
  hns : X.ctx.selfDispatch? = none
  hCorr : EnvCorr X.ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hTxA : AdversaryPreservesTxEnv A
  hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
    ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256
  hImmL : X.ctx.immutableFields = X.P.immutableFields
  hcb : X.cleanBoolSlots = false

/-- Strengthened `SRelE` also carrying `SelfVarsOK`, `NoStorageAliasIn`, and `code256`. -/
structure SRelEA (X : DCtx) (A : Adv) (gas cap : Nat) (noAlias sv : List String)
    (S : DScope) (d0 d : DenoteState) (rt : Runtime) : Prop where
  base : SRelE X A gas cap S d0 d rt
  svOK : SelfVarsOK sv d
  naOK : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals
  code256 : ∀ a, (d.world.accountWorld a).code.length < 2 ^ 256

/-- Environment-relative outcome relation with `SelfVarsOK`, `NoStorageAliasIn`, and `code256`. -/
def OutRelEA (X : DCtx) (A : Adv) (gas cap : Nat) (keepE : Bool) (noAlias sv : List String)
    (S' : DScope) (d0 : DenoteState) (ds : List String) (ft rv : Bool) (md : Mode)
    (rt : Runtime) (o : StmtOutcome) (r : Result) : Prop :=
  OutRelE X A gas cap keepE S' d0 ds ft rv md rt o r ∧
  (keepE = true → match o, r with
    | .continue d', .normal rt' =>
        SelfVarsOK sv d' ∧ NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals ∧
        (∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256)
    | .continue d', .returned _ _ =>
        ∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256
    | _, _ => True)

/-- Environment-relative statement judgment with `SelfVarsOK`, `NoStorageAliasIn`, and `code256`. -/
def StmtOKAE (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool)
    (cap cap' : Nat) (noAlias sv : List String) (S S' : DScope) (ft rv : Bool) (md : Mode)
    (ms : List MStmt) (s : CStmt) : Prop :=
  ∀ d0 d rt, SRelEA X A gas cap noAlias sv S d0 d rt →
    ∃ r, StmtEvalsA ans X.table X.ctx rt s r ∧
      OutRelEA X A gas cap' keepE noAlias sv S' d0 (declsOf s) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

/-- Environment-relative statement-list judgment with `SelfVarsOK`, `NoStorageAliasIn`, and `code256`. -/
def StmtListOKAE (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool)
    (cap cap' : Nat) (noAlias sv : List String) (S S' : DScope) (ft rv : Bool) (md : Mode)
    (ms : List MStmt) (cs : List CStmt) : Prop :=
  ∀ d0 d rt, SRelEA X A gas cap noAlias sv S d0 d rt →
    ∃ r, StmtListEvalsA ans X.table X.ctx rt cs r ∧
      OutRelEA X A gas cap' keepE noAlias sv S' d0 (declsOfList cs) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

/-! ## `NoStorageAliasIn`, `SelfVarsOK`, and `StmtListEvalsA` helpers -/

private theorem noAlias_popScope {noAlias : List String} {rt : Runtime}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) rt.popScope.locals := by
  cases hl : rt.locals with
  | nil => simp [Runtime.popScope, hl]; intro _ hf; cases hf
  | cons _ fs =>
      intro f hf kv hkv hx; simp only [Runtime.popScope, hl] at hf
      exact h f (hl ▸ List.mem_cons_of_mem _ hf) kv hkv hx

private theorem noAlias_declareWord {noAlias : List String} {rt : Runtime} {x : String} {w : Nat}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) (rt.declareLocal x (.word w)).locals := by
  cases hl : rt.locals with
  | nil =>
      intro f hf kv hkv _; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      subst hf; simp at hkv; subst hkv; trivial
  | cons f0 fs =>
      intro f hf kv hkv hx; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      rcases hf with rfl | hfs
      · rcases List.mem_cons.mp hkv with rfl | hkv'
        · trivial
        · exact h f0 (hl ▸ List.mem_cons_self) kv hkv' hx
      · exact h f (hl ▸ List.mem_cons_of_mem _ hfs) kv hkv hx

private theorem noAlias_declareDefault {noAlias : List String} {rt : Runtime} {x : String} {ty : Ty}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) (rt.declareLocal x ty.defaultValue).locals := by
  have hv : NotStorageRefVal ty.defaultValue := by cases ty <;> simp [Ty.defaultValue, NotStorageRefVal]
  cases hl : rt.locals with
  | nil =>
      intro f hf kv hkv _; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      subst hf; simp at hkv; subst hkv; exact hv
  | cons f0 fs =>
      intro f hf kv hkv hx; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      rcases hf with rfl | hfs
      · rcases List.mem_cons.mp hkv with rfl | hkv'
        · exact hv
        · exact h f0 (hl ▸ List.mem_cons_self) kv hkv' hx
      · exact h f (hl ▸ List.mem_cons_of_mem _ hfs) kv hkv hx

private theorem sRelE_bindFresh {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} {r : String} {v : Nat}
    (hR : SRelE X A gas cap S d0 d rt) (hfr : ∀ n ∈ S.mnames, n ≠ r) :
    SRelE X A gas cap S d0 { d with bindings := bindValue d.bindings r v } rt :=
  ⟨hR.srel.bind v (fun hm => hfr r hm rfl), hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩

private theorem sRelE_addLocal {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} {l : LocalLink}
    (hR : SRelE X A gas cap S d0 d rt)
    (hlk : rt.lookupLocal? l.c = some (l.val (lookupValue d.bindings l.m)))
    (hlt : lookupValue d.bindings l.m < 2 ^ l.bits) :
    SRelE X A gas cap (S.addLocal l) d0 d rt :=
  ⟨hR.srel.addLocal hlk hlt, hR.wf, hR.wr, hR.seedCode, hR.adv, hR.gasEq, hR.coh, hR.fmp⟩

private theorem svOK_bindFresh {sv : List String} {d : DenoteState} {r : String} {v : Nat}
    (h : SelfVarsOK sv d) (hr : r ∉ sv) :
    SelfVarsOK sv { d with bindings := bindValue d.bindings r v } := fun u hu => by
  have hne : u ≠ r := fun he => hr (he ▸ hu)
  rw [lookupValue_bindValue_ne _ _ hne]; exact h u hu

private theorem exprOK_nil_true {X : DCtx} {S : DScope} {e : MExpr} {ce : CExpr} {bits : Nat}
    (hOK : ExprOK X S [] e ce bits true) {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∃ v, evalExpr X.oracle X.fields d e = some v ∧ v < 2 ^ bits ∧ ExprEvals X.ctx rt ce (.word v) rt := by
  rcases hOK d0 d rt hR with ⟨d', hpre, _, v, hvM, hvlt, hvC⟩ | ⟨hf, _⟩
  · simp [execStmtList_nil] at hpre; subst hpre; exact ⟨v, hvM, hvlt, hvC⟩
  · cases hf

private theorem interaction_bind_assoc {α β γ : Type}
    (t : SolI α) (f : α → SolI β) (g : β → SolI γ) :
    (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t with
  | done a => cases a <;> rfl
  | request q k ih => simp only [Interaction.bind]; congr 1; funext r; exact ih r

private theorem evalList_append (n : Nat) (table : FunctionTable) (ctx : Context) :
    ∀ (cs1 cs2 : List CStmt) (rt : Runtime),
      Stmt.evalList n table ctx rt (cs1 ++ cs2) =
        (Stmt.evalList n table ctx rt cs1) >>= fun
          | .normal rt1 => Stmt.evalList n table ctx rt1 cs2
          | r => pure r
  | [], cs2, rt => by simp [Stmt.evalList, bind, pure, Interaction.bind, Interaction.pure]
  | c :: cs1, cs2, rt => by
      simp only [List.cons_append, Stmt.evalList, bind]
      rw [interaction_bind_assoc]; congr 1; funext r
      cases r with
      | normal rt1 => exact evalList_append n table ctx cs1 cs2 rt1
      | _ => rfl

private theorem stmtListEvalsA_append_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {cs1 cs2 : List CStmt} {rt rt1 : Runtime} {r : Result}
    (h1 : StmtListEvalsA ans table ctx rt cs1 (.normal rt1))
    (h2 : StmtListEvalsA ans table ctx rt1 cs2 r) :
    StmtListEvalsA ans table ctx rt (cs1 ++ cs2) r := by
  obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2
  refine ⟨max n1 n2, fun m hm => ?_⟩
  rw [evalList_append, runAns_bind, hn1 m (le_trans (Nat.le_max_left _ _) hm)]
  exact hn2 m (le_trans (Nat.le_max_right _ _) hm)

private theorem stmtListEvalsA_append_abrupt {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {cs1 cs2 : List CStmt} {rt : Runtime} {r : Result}
    (h1 : StmtListEvalsA ans table ctx rt cs1 r) (hnot : ∀ rt1, r ≠ .normal rt1) :
    StmtListEvalsA ans table ctx rt (cs1 ++ cs2) r := by
  obtain ⟨n1, hn1⟩ := h1
  refine ⟨n1, fun m hm => ?_⟩
  rw [evalList_append, runAns_bind, hn1 m hm]
  cases r with
  | normal rt1 => exact False.elim (hnot rt1 rfl)
  | _ => rfl

/-! ## Helper inversions on `CertFnE` predicates -/

private theorem isParamOrLocal_eq {m : String} {e : MExpr} (h : isParamOrLocal m e = true) :
    e = .param m ∨ e = .localVar m :=
  (MV.read?_eq (beq_iff_eq.mp h)).symm

private theorem isBitAndMask160_eq {m : String} {e : MExpr} (h : isBitAndMask160 m e = true) :
    ∃ a, (a = .param m ∨ a = .localVar m) ∧
      (e = .bitAnd a (.literal (2 ^ 160 - 1)) ∨
       e = .bitAnd (.bitAnd a (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))) := by
  unfold isBitAndMask160 isMask160 at h; split at h; swap; cases h
  rename_i a mask hba; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with h1 | h2
  · exact ⟨a, isParamOrLocal_eq h1, Or.inl (by rw [MV.bitAnd?_eq hba, MV.lit?_eq h.1])⟩
  · split at h2; swap; cases h2
    rename_i a' mask' hba'; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨a', isParamOrLocal_eq h2.1,
      Or.inr (by rw [MV.bitAnd?_eq hba, MV.bitAnd?_eq hba', MV.lit?_eq h.1, MV.lit?_eq h2.2])⟩

private theorem isSelfMask160_eq {e : MExpr} (h : isSelfMask160 e = true) :
    e = .contractAddress ∨ e = .bitAnd .contractAddress (.literal (2 ^ 160 - 1)) := by
  unfold isSelfMask160 isContractAddrM isMask160 at h; split at h
  · rename_i a mask hba; simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases a <;> simp at h
    exact Or.inr (by rw [MV.bitAnd?_eq hba, MV.lit?_eq h]; rfl)
  · cases e <;> simp at h; exact Or.inl rfl

private theorem findLocalM_mem {S : DScope} {m : String} {l : LocalLink}
    (h : findLocalM S m = some l) : l ∈ S.locals ∧ l.m = m :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun l : LocalLink => l.m == m) h)⟩

private theorem isErrorDeclAddr1_sound {ctx : Context} {P : Contract} {errName : String}
    (hErr : ctx.errorDecls = P.errorDecls) (h : isErrorDeclAddr1 P errName = true) :
    ∃ decl, ctx.errorDecl? errName = some decl ∧ decl.fields = [.address] := by
  unfold isErrorDeclAddr1 at h; split at h; swap; cases h
  rename_i d hd; split at h; swap; cases h
  rename_i hf; exact ⟨d, by simp [Context.errorDecl?, hErr, hd], hf⟩

private theorem sameRead_eq {m : String} {e1 e2 : MExpr} (h : sameRead m e1 e2 = true) :
    (e1 = .param m ∨ e1 = .localVar m) ∧ e2 = e1 := by
  unfold sameRead at h; split at h <;> simp_all

private theorem byteTransport_extCodeSize_eq {bt : Option Compiler.ECM.ByteTransport} {r : String}
    (h : (bt == some (.extCodeSize r)) = true) : bt = some (.extCodeSize r) :=
  beq_iff_eq.mp h

private theorem byteTransport_staticUint256_eq {bt : Option Compiler.ECM.ByteTransport} {r : String}
    {sel k : Nat} (h : (bt == some (.staticUint256 r sel k)) = true) :
    bt = some (.staticUint256 r sel k) :=
  beq_iff_eq.mp h

private theorem isExtCodeMStmts_eq {r t1 t2 t3 targetM errName : String} {ms : List MStmt}
    (h : isExtCodeMStmts r t1 t2 t3 targetM errName ms = true) :
    ∃ mod targetE, mod.byteTransport = some (.extCodeSize r) ∧
      (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true ∧
      (targetE = .param targetM ∨ targetE = .localVar targetM) ∧
      ms = extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r := by
  unfold isExtCodeMStmts at h; split at h; swap; cases h
  rename_i mod tE t1' r' t2' t1'' t2'' t3' a mask en t3''
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbt, hm⟩, hsr⟩, hmk⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨hs1, hae⟩ := sameRead_eq hsr
  have hml := MV.lit?_eq (beq_iff_eq.mp hmk)
  simp only [beq_iff_eq] at h1 h2 h3 h4 h5 h6 h7 h8; subst h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨mod, tE, byteTransport_extCodeSize_eq hbt, hm, hs1, by rw [hae, hml]; rfl⟩

private theorem isExtCodeCStmt_eq {targetC errName : String} {s : CStmt}
    (h : isExtCodeCStmt targetC errName s = true) :
    s = extCodeZeroRevertCStmt targetC errName := by
  unfold isExtCodeCStmt at h; split at h; swap; cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

/-! ## Soundness of `StaticArgC` -/

private theorem chkStaticTarget_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {sv : List String} {r : String} {arg : StaticArgC} {tE : MExpr} {targetC : CExpr}
    (hX : Conforms X st A) (h : chkStaticTarget st A S sv r arg tE targetC = true) :
    isAtom tE = true ∧ atomAvoids r tE = true ∧
    ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ tv,
      Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧
      ExprEvals X.ctx rt targetC (.word tv) rt := by
  unfold chkStaticTarget at h; simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun d0 d rt hR hsv => ?_⟩
  cases arg with
  | expr ec =>
      have h2 := h.2
      cases hchk : chkExpr st A S ec [] tE targetC with
      | none => simp [hchk] at h2
      | some p =>
          cases p with
          | mk bits nr =>
              cases nr with
              | false => simp [hchk] at h2
              | true =>
                  simp only [hchk, decide_eq_true_eq] at h2
                  obtain ⟨v, hvM, hvlt, hvC⟩ := exprOK_nil_true (chkExpr_sound hX ec hchk) hR
                  exact ⟨v, hvM, Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) h2), hvC⟩
  | selfVar m =>
      have h2 := h.2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨hlk, hlt⟩ := hsv m (List.contains_iff_mem.mp h2.1.1)
      have htE := MV.lvar?_eq h2.1.2
      have htC : targetC = .self := by cases targetC <;> simp [isSelfC] at h2 ⊢
      refine ⟨d.world.thisAddress.val, ?_, hlt, ?_⟩
      · rw [htE]; simp [eval_localVar, hlk]
      · rw [htC, hR.env.this, ← hR.ctxEnv.2.1]; exact exprEvals_self X.ctx rt

private theorem chkStaticArg_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {sv : List String} {r : String} {arg : StaticArgC} {aE : MExpr} {argTy : Ty} {argC : CExpr}
    (hX : Conforms X st A) (h : chkStaticArg st A S sv r arg aE argTy argC = true) :
    isAtom aE = true ∧ atomAvoids r aE = true ∧
    ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ v,
      Denote.evalExpr X.oracle X.fields d aE = some v ∧
      ExprEvals X.ctx rt argC (.word v) rt ∧ StaticArgFits argTy v := by
  unfold chkStaticArg at h; simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun d0 d rt hR hsv => ?_⟩
  cases arg with
  | expr ec =>
      have h2 := h.2
      cases hchk : chkExpr st A S ec [] aE argC with
      | none => simp [hchk] at h2
      | some p =>
          cases p with
          | mk bits nr =>
              cases nr with
              | false => simp [hchk] at h2
              | true =>
                  simp only [hchk] at h2
                  obtain ⟨v, hvM, hvlt, hvC⟩ := exprOK_nil_true (chkExpr_sound hX ec hchk) hR
                  refine ⟨v, hvM, hvC, ?_⟩
                  cases argTy <;> simp [isStaticArgTy, StaticArgFits] at h2 ⊢
                  · exact Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) h2)
                  · exact Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) h2)
                  · exact Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) h2)
  | selfVar m =>
      have h2 := h.2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨hlk, hlt⟩ := hsv m (List.contains_iff_mem.mp h2.1.1.1)
      have haE := MV.lvar?_eq h2.1.1.2
      have haC : argC = .self := by cases argC <;> simp [isSelfC] at h2 ⊢
      have hty : argTy = .address := by cases argTy <;> simp [isAddrTy] at h2 ⊢
      refine ⟨d.world.thisAddress.val, ?_, ?_, ?_⟩
      · rw [haE]; simp [eval_localVar, hlk]
      · rw [haC, hR.env.this, ← hR.ctxEnv.2.1]; exact exprEvals_self X.ctx rt
      · rw [hty]; exact hlt

private theorem chkStaticArgs_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {sv : List String} {r : String} (hX : Conforms X st A) :
    ∀ {args : List StaticArgC} {aEs : List MExpr} {argTys : List Ty} {argCs : List CExpr},
      chkStaticArgs st A S sv r args aEs argTys argCs = true →
      (∀ e ∈ aEs, isAtom e = true) ∧ (∀ e ∈ aEs, atomAvoids r e = true) ∧
      ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ vals,
        Denote.evalExprList X.oracle X.fields d aEs = some vals ∧
        argCs.length = vals.length ∧ argTys.length = vals.length ∧
        (∀ p ∈ argCs.zip vals, ExprEvals X.ctx rt p.1 (.word p.2) rt) ∧
        (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)
  | [], [], [], [], _ =>
      ⟨nofun, nofun, fun _ _ _ _ _ => ⟨[], rfl, rfl, rfl, nofun, nofun⟩⟩
  | a :: as, e :: es, ty :: tys, c :: cs, h => by
      simp only [chkStaticArgs, Bool.and_eq_true] at h
      obtain ⟨ha1, ha2, ha3⟩ := chkStaticArg_sound hX h.1
      obtain ⟨hb1, hb2, hb3⟩ := chkStaticArgs_sound hX h.2
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [ha1, hb1 x hx'],
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [ha2, hb2 x hx'],
              fun d0 d rt hR hsv => ?_⟩
      obtain ⟨v, hvM, hvC, hvf⟩ := ha3 d0 d rt hR hsv
      obtain ⟨vs, hvsM, hlc, hlt, hvsC, hvsf⟩ := hb3 d0 d rt hR hsv
      refine ⟨v :: vs, by simp [Denote.evalExprList, hvM, hvsM], by simp [hlc], by simp [hlt],
        fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exacts [hvC, hvsC p hp'],
        fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exacts [hvf, hvsf p hp']⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by
      simp [chkStaticArgs] at h

/-! ## Statement & list rule combinators -/

private theorem noStateMutMStmts_of_all : ∀ {ms : List MStmt},
    ms.all noStateMutMStmt = true → noStateMutMStmts ms = true
  | [], _ => rfl
  | s :: ss, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [noStateMutMStmts, h.1, noStateMutMStmts_of_all h.2]

private theorem stmtListOK_to_readOKAE {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {cs : List CStmt}
    (hOK : StmtListOK X S S' ft rv md ms cs)
    (hfrSV : ∀ v ∈ sv, v ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars ms)
    (hmM : ms.all noStateMutMStmt = true)
    (hmC : cs.all (noStateMutCStmtE X.table (X.ctx.storageFields.map (·.name))
      (X.ctx.immutableFields.map (·.name)) noAlias 24) = true) :
    StmtListOKAE X A gas ans true cap cap noAlias sv S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := hOK d0 d rt hR.base.srel
  refine ⟨r, stmtListEvals_to_A ans hC, ⟨hO, ?_⟩, ?_⟩
  · intro _; cases hM : execStmtList X.oracle X.fields d ms with
    | «continue» d' =>
        cases r with
        | normal rt' =>
            rw [hM] at hO
            obtain ⟨hsM, haM, hAdv, hGas, hCoh, hFmp⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            obtain ⟨hsC, _⟩ := stmtListEvals_noStateMutE hmC hR.naOK hC
            exact ⟨hO.2.1, hsC ▸ hR.base.wf, worldRel_of_eq_storage_code (hsC ▸ hR.base.wr) hsM haM,
              fun hnone a ha => by rw [haM]; exact hR.base.seedCode (hsC ▸ hnone) a ha,
              hAdv.trans hR.base.adv, hGas.trans hR.base.gasEq, hCoh, hFmp ▸ hR.base.fmp⟩
        | returned rt' _ =>
            obtain ⟨hsM, haM, hAdv, hGas, hCoh, hFmp⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            obtain ⟨hsC, _⟩ := stmtListEvals_noStateMutE_ret hmC hR.naOK hC
            exact ⟨hsC ▸ hR.base.wf, worldRel_of_eq_storage_code (hsC ▸ hR.base.wr) hsM haM,
              fun hnone a ha => by rw [haM]; exact hR.base.seedCode (hsC ▸ hnone) a ha,
              hAdv.trans hR.base.adv, hGas.trans hR.base.gasEq, hCoh, hFmp ▸ hR.base.fmp⟩
        | _ => trivial
    | _ => trivial
  · intro _; cases hM : execStmtList X.oracle X.fields d ms with
    | «continue» d' =>
        cases r with
        | normal rt' =>
            rw [hM] at hO
            obtain ⟨_, haM, _, _, _, _⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            exact ⟨fun v hv => by
              rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_preserves_unwritten_binding (hfrSV v hv) hM,
                  hO.2.1.env.this.trans hR.base.srel.env.this.symm]
              exact hR.svOK v hv, (stmtListEvals_noStateMutE hmC hR.naOK hC).2, fun a => by rw [haM]; exact hR.code256 a⟩
        | returned _ _ =>
            obtain ⟨_, haM, _, _, _, _⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            exact fun a => by rw [haM]; exact hR.code256 a
        | _ => trivial
    | _ => trivial

private theorem stmtOK_to_readOKAE {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {s : CStmt}
    (hOK : StmtOK X S S' ft rv md ms s)
    (hfrSV : ∀ v ∈ sv, v ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars ms)
    (hmM : ms.all noStateMutMStmt = true)
    (hmC : noStateMutCStmtE X.table (X.ctx.storageFields.map (·.name))
      (X.ctx.immutableFields.map (·.name)) noAlias 24 s = true) :
    StmtOKAE X A gas ans true cap cap noAlias sv S S' ft rv md ms s := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := hOK d0 d rt hR.base.srel
  refine ⟨r, stmtEvals_to_A ans hC, ⟨hO, ?_⟩, ?_⟩
  · intro _; cases hM : execStmtList X.oracle X.fields d ms with
    | «continue» d' =>
        cases r with
        | normal rt' =>
            rw [hM] at hO
            obtain ⟨hsM, haM, hAdv, hGas, hCoh, hFmp⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            obtain ⟨hsC, _⟩ := stmtEvals_noStateMutE hmC hR.naOK hC
            exact ⟨hO.2.1, hsC ▸ hR.base.wf, worldRel_of_eq_storage_code (hsC ▸ hR.base.wr) hsM haM,
              fun hnone a ha => by rw [haM]; exact hR.base.seedCode (hsC ▸ hnone) a ha,
              hAdv.trans hR.base.adv, hGas.trans hR.base.gasEq, hCoh, hFmp ▸ hR.base.fmp⟩
        | returned rt' _ =>
            obtain ⟨hsM, haM, hAdv, hGas, hCoh, hFmp⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            obtain ⟨hsC, _⟩ := stmtEvals_noStateMutE_ret hmC hR.naOK hC
            exact ⟨hsC ▸ hR.base.wf, worldRel_of_eq_storage_code (hsC ▸ hR.base.wr) hsM haM,
              fun hnone a ha => by rw [haM]; exact hR.base.seedCode (hsC ▸ hnone) a ha,
              hAdv.trans hR.base.adv, hGas.trans hR.base.gasEq, hCoh, hFmp ▸ hR.base.fmp⟩
        | _ => trivial
    | _ => trivial
  · intro _; cases hM : execStmtList X.oracle X.fields d ms with
    | «continue» d' =>
        cases r with
        | normal rt' =>
            rw [hM] at hO
            obtain ⟨_, haM, _, _, _, _⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            exact ⟨fun v hv => by
              rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_preserves_unwritten_binding (hfrSV v hv) hM,
                  hO.2.1.env.this.trans hR.base.srel.env.this.symm]
              exact hR.svOK v hv, (stmtEvals_noStateMutE hmC hR.naOK hC).2, fun a => by rw [haM]; exact hR.code256 a⟩
        | returned _ _ =>
            obtain ⟨_, haM, _, _, _, _⟩ := execStmtList_noStateMut ms (noStateMutMStmts_of_all hmM) hR.base.coh hM
            exact fun a => by rw [haM]; exact hR.code256 a
        | _ => trivial
    | _ => trivial

def ModeOK (md : Mode) (_ : Bool) : Prop :=
  ∀ r m lay, md ≠ .calleePtr r m lay

theorem modeOK_entry (rtys : List (Nat × Nat)) (rv : Bool) : ModeOK (.entry rtys) rv :=
  fun _ _ _ h => by cases h

theorem modeOK_callee (cr : List (MExpr × Nat)) (rv : Bool := false) : ModeOK (.callee cr) rv :=
  fun _ _ _ h => by cases h

private theorem stmtOKAE_block {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {cs : List CStmt} (hmd : ModeOK md rv)
    (h : StmtListOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md ms cs) :
    StmtOKAE X A gas ans keepE cap cap' noAlias sv S (S'.filterC (declsOfList cs)) ft rv md ms (.block cs) := by
  intro d0 d rt hR
  obtain ⟨r, hc, ho, he⟩ := h d0 d rt.pushScope ⟨hR.base.pushScope, hR.svOK, noAlias_pushScope hR.naOK, hR.code256⟩
  have hle := DScope.filterC_le S' (declsOfList cs)
  have hD := DScope.filterC_fresh S' (declsOfList cs)
  refine ⟨r.mapRuntime Runtime.popScope, stmtEvalsA_block hc, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · cases md with
      | calleePtr r m lay => exact absurd rfl (hmd r m lay)
      | entry _ =>
        cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
          rw [hxm] at ho <;> simp only [OutRel, Result.mapRuntime] at ho ⊢ <;> try exact False.elim ho.1
        · obtain ⟨hft, hR', hsh⟩ := ho.1
          have hpop := hR'.popBlock hsh hle hD hR.base.srel.frames; exact ⟨hft, hpop.1, hpop.2⟩
        · simpa [OutRel, Runtime.popScope] using ho.1
        · exact ho.1
      | callee cr =>
        cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
          rw [hxm] at ho <;> simp only [OutRel, Result.mapRuntime] at ho ⊢ <;>
          try exact False.elim ho.1
        · obtain ⟨hft, hR', hsh⟩ := ho.1
          have hpop := hR'.popBlock hsh hle hD hR.base.srel.frames; exact ⟨hft, hpop.1, hpop.2⟩
        · exact ho.1
        · exact ho.1
    · intro hk; cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
        rw [hxm] at ho <;> simp only [Result.mapRuntime] at * <;> try trivial
      · exact ((ho.2 hk).popScope ho.1.2.2 hle hD hR.base.srel.frames).1
      · have h := ho.2 hk; exact ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩
  · intro hk; have h1 := he hk
    cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
      rw [hxm] at h1 <;> simp only [Result.mapRuntime] at * <;> try trivial
    exact ⟨h1.1, noAlias_popScope h1.2.1, h1.2.2⟩

private theorem dscope_empty_le (S : DScope) : ({} : DScope).Le S :=
  ⟨nofun, nofun, nofun, nofun, nofun, nofun, (fun _ h => by cases h), nofun⟩

private theorem calleeRet_mono_sa {X : DCtx} {sa1 sa2 : List Nat} {d0 d' : DenoteState}
    {cr : List (MExpr × Nat)} {rt' : Runtime} {vs : List Value}
    (h : CalleeRet X sa2 d0 cr d' rt' vs) (hsub : ∀ s ∈ sa1, s ∈ sa2) :
    CalleeRet X sa1 d0 cr d' rt' vs :=
  let ⟨a, b, c, d, e, f, g, hsa⟩ := h
  ⟨a, b, c, d, e, f, g, fun s hs => hsa s (hsub s hs)⟩

private theorem dscope_clearSA_le (S : DScope) (b : Bool) :
    { S with smallArr := if b then [] else S.smallArr }.Le S := by
  cases b <;> refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, ?_⟩
  · exact fun _ h => h
  · exact nofun

private theorem stmtOKAE_ifElse_branch {X : DCtx} {A : Adv} {gas capB capO : Nat}
    {keepEB keepEO ftB ftO rv : Bool} {noAlias sv : List String} {SB SO : DScope} {md : Mode}
    {bM : List MStmt} {cC : CExpr} {tC eC : CStmt} {d0 d : DenoteState} {rt : Runtime} {r : Result}
    (hmd : ModeOK md rv) (hdt : declsOf tC = []) (hde : declsOf eC = [])
    (ho : OutRelEA X A gas capB keepEB noAlias sv SB d0 [] ftB rv md rt
      (execStmtList X.oracle X.fields d bM) r)
    (hft : ftB = true → ftO = true ∧ SO.Le SB ∧ capB ≤ capO ∧ (keepEO = true → keepEB = true))
    (hret : rv = true → (∀ s ∈ SO.smallArr, s ∈ SB.smallArr) ∧ capB ≤ capO ∧ (keepEO = true → keepEB = true)) :
    OutRelEA X A gas capO keepEO noAlias sv SO d0 (declsOf (.ifElse cC tC eC)) ftO rv md rt
      (execStmtList X.oracle X.fields d bM) r := by
  obtain ⟨ho1, he⟩ := ho; refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases md with
    | calleePtr r m lay => exact absurd rfl (hmd r m lay)
    | entry _ =>
      cases hxm : execStmtList X.oracle X.fields d bM <;> cases r <;>
        rw [hxm] at ho1 <;> simp only [OutRel, declsOf, hdt, hde, List.append_nil] at ho1 ⊢ <;>
        try exact False.elim ho1.1
      · obtain ⟨hfo, hle, _, _⟩ := hft ho1.1.1; exact ⟨hfo, ho1.1.2.1.mono hle, ho1.1.2.2⟩
      · exact ho1.1
      · exact ho1.1
    | callee cr =>
      cases hxm : execStmtList X.oracle X.fields d bM <;> cases r <;>
        rw [hxm] at ho1 <;> simp only [OutRel, declsOf, hdt, hde, List.append_nil] at ho1 ⊢ <;>
        try exact False.elim ho1.1
      · obtain ⟨hfo, hle, _, _⟩ := hft ho1.1.1; exact ⟨hfo, ho1.1.2.1.mono hle, ho1.1.2.2⟩
      · exact ⟨ho1.1.1, calleeRet_mono_sa ho1.1.2 (hret ho1.1.1).1⟩
      · exact ho1.1
  · intro hk; cases hxm : execStmtList X.oracle X.fields d bM <;> cases r <;> rw [hxm] at ho1 <;> try trivial
    · simp only [OutRelE, OutRel] at ho1; obtain ⟨_, hle, hcap, hke⟩ := hft ho1.1.1
      exact ((ho1.2 (hke hk)).mono hle).widenCap hcap
    · cases md with
      | calleePtr r m lay => exact absurd rfl (hmd r m lay)
      | entry _ => exact False.elim ho1.1
      | callee _ =>
        simp only [OutRelE, OutRel] at ho1; obtain ⟨_, hcap, hke⟩ := hret ho1.1.1
        exact (ho1.2 (hke hk)).widenCap hcap
  · intro hk; cases hxm : execStmtList X.oracle X.fields d bM <;> cases r <;> rw [hxm] at ho1 he <;> try trivial
    · simp only [OutRelE, OutRel] at ho1; exact he ((hft ho1.1.1).2.2.2 hk)
    · cases md with
      | calleePtr r m lay => exact absurd rfl (hmd r m lay)
      | entry _ => exact False.elim ho1.1
      | callee _ => simp only [OutRelE, OutRel] at ho1; exact he ((hret ho1.1.1).2.2 hk)

private theorem stmtOKAE_ifElse {X : DCtx} {A : Adv} {gas cap cap1 cap2 capO : Nat} {ans : Answerer}
    {keepE1 keepE2 keepEO ft1 ft2 rv : Bool} {noAlias sv : List String}
    {S S1 S2 SO : DScope} {md : Mode} (hmd : ModeOK md rv)
    {cM : MExpr} {tM eM : List MStmt} {cC : CExpr} {tC eC : CStmt}
    (hC : ExprOK X S [] cM cC 1 true) (hdt : declsOf tC = []) (hde : declsOf eC = [])
    (hT : StmtOKAE X A gas ans keepE1 cap cap1 noAlias sv S S1 ft1 rv md tM tC)
    (hE : StmtOKAE X A gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv md eM eC)
    (h1 : ft1 = true → SO.Le S1 ∧ cap1 ≤ capO ∧ (keepEO = true → keepE1 = true))
    (h2 : ft2 = true → SO.Le S2 ∧ cap2 ≤ capO ∧ (keepEO = true → keepE2 = true))
    (h1r : rv = true → (∀ s ∈ SO.smallArr, s ∈ S1.smallArr) ∧ cap1 ≤ capO ∧ (keepEO = true → keepE1 = true))
    (h2r : rv = true → (∀ s ∈ SO.smallArr, s ∈ S2.smallArr) ∧ cap2 ≤ capO ∧ (keepEO = true → keepE2 = true)) :
    StmtOKAE X A gas ans keepEO cap capO noAlias sv S SO (ft1 || ft2) rv md
      [.ite cM tM eM] (.ifElse cC tC eC) := by
  intro d0 d rt hR
  obtain ⟨v, hvM, hv1, hvC⟩ := exprOK_nil_true hC hR.base.srel
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · obtain ⟨r, hce, ho⟩ := hE d0 d rt hR
    refine ⟨r, stmtEvalsA_ifElse_false (exprEvals_to_A ans hvC) rfl rfl hce, ?_⟩
    rw [execStmtList_singleton, exec_ite hvM]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact stmtOKAE_ifElse_branch (cC := cC) hmd hdt hde (hde ▸ ho) (fun hf => ⟨by simp [hf], h2 hf⟩) h2r
  · obtain ⟨r, hct, ho⟩ := hT d0 d rt hR
    refine ⟨r, stmtEvalsA_ifElse_true (exprEvals_to_A ans hvC) rfl (by decide) hct, ?_⟩
    rw [execStmtList_singleton, exec_ite hvM]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
    exact stmtOKAE_ifElse_branch (cC := cC) hmd hdt hde (hdt ▸ ho) (fun hf => ⟨by simp [hf], h1 hf⟩) h1r

private theorem outRelEA_seq_normal {X : DCtx} {A : Adv} {gas cap2 : Nat} {keepE2 : Bool}
    {noAlias sv : List String} {S2 : DScope} {ft2 rv2 : Bool} {md : Mode} {D1 D2 : List String}
    {d0 d d1 : DenoteState} {rt rt1 : Runtime} {ms1 ms2 : List MStmt} {r2 : Result}
    (hmd : ModeOK md rv2) (hm1 : execStmtList X.oracle X.fields d ms1 = .continue d1)
    (hsh1 : Shape D1 rt.locals rt1.locals)
    (h2 : OutRelEA X A gas cap2 keepE2 noAlias sv S2 d0 D2 ft2 rv2 md rt1 (execStmtList X.oracle X.fields d1 ms2) r2) :
    OutRelEA X A gas cap2 keepE2 noAlias sv S2 d0 (D1 ++ D2) ft2 rv2 md rt (execStmtList X.oracle X.fields d (ms1 ++ ms2)) r2 := by
  obtain ⟨ho2, he2⟩ := h2
  rw [execStmtList_append_continue _ hm1]; refine ⟨⟨?_, ho2.2⟩, he2⟩
  cases md with
  | calleePtr r m lay => exact absurd rfl (hmd r m lay)
  | entry _ =>
    cases hm2 : execStmtList X.oracle X.fields d1 ms2 <;> cases r2 <;>
      rw [hm2] at ho2 <;> try (unfold OutRelE OutRel at ho2; exact False.elim ho2.1)
    · exact ⟨ho2.1.1, ho2.1.2.1, hsh1.trans ho2.1.2.2⟩
    · exact ho2.1
    · exact ho2.1
  | callee cr =>
    cases hm2 : execStmtList X.oracle X.fields d1 ms2 <;> cases r2 <;>
      rw [hm2] at ho2 <;> try (unfold OutRelE OutRel at ho2; exact False.elim ho2.1)
    · exact ⟨ho2.1.1, ho2.1.2.1, hsh1.trans ho2.1.2.2⟩
    · exact ho2.1
    · exact ho2.1

private theorem stmtListOKAE_cons {X : DCtx} {A : Adv} {gas cap cap1 cap2 : Nat} {ans : Answerer}
    {keepE2 : Bool} {noAlias sv : List String} {S S1 S2 : DScope} {ft2 rv2 : Bool} {md : Mode}
    {ms1 ms2 : List MStmt} {c : CStmt} {cs : List CStmt} (hmd : ModeOK md rv2)
    (h1 : StmtOKAE X A gas ans true cap cap1 noAlias sv S S1 true false md ms1 c)
    (h2 : StmtListOKAE X A gas ans keepE2 cap1 cap2 noAlias sv S1 S2 ft2 rv2 md ms2 cs) :
    StmtListOKAE X A gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv2 md (ms1 ++ ms2) (c :: cs) := by
  intro d0 d rt hR
  obtain ⟨r1, hc1, ho1, he1⟩ := h1 d0 d rt hR
  cases hm1 : execStmtList X.oracle X.fields d ms1 <;> cases r1 <;>
    rw [hm1] at ho1 he1 <;> try (cases md with | calleePtr r m lay => exact absurd rfl (hmd r m lay) | _ => unfold OutRelE OutRel at ho1; first | exact False.elim ho1.1 | exact absurd ho1.1.1 Bool.false_ne_true)
  · rename_i d1 rt1
    obtain ⟨r2, hc2, h2o⟩ := h2 d0 d1 rt1 ⟨ho1.2 rfl, (he1 rfl).1, (he1 rfl).2.1, (he1 rfl).2.2⟩
    exact ⟨r2, stmtListEvalsA_cons_normal hc1 hc2,
      outRelEA_seq_normal hmd hm1 (by cases md with | calleePtr r m lay => exact absurd rfl (hmd r m lay) | _ => exact ho1.1.2.2) h2o⟩
  · rename_i d1 rt1 vs
    cases md with
    | calleePtr r m lay => exact absurd rfl (hmd r m lay)
    | callee cr => exact False.elim ho1.1
    | entry _ =>
      refine ⟨.returned rt1 vs, stmtListEvalsA_cons_abrupt hc1 (fun _ h => by cases h),
        ⟨by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; exact ho1.1,
         fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩,
        fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩
  · rename_i bytes rt1 rd
    refine ⟨.reverted rt1 rd, stmtListEvalsA_cons_abrupt hc1 (fun _ h => by cases h),
      ⟨by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; exact ho1.1,
       fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩,
      fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩

private theorem declsOfList_append (cs1 cs2 : List CStmt) :
    declsOfList (cs1 ++ cs2) = declsOfList cs1 ++ declsOfList cs2 := by
  induction cs1 with
  | nil => rfl
  | cons c cs ih => simp [declsOfList, List.append_assoc]

private theorem stmtListOKAE_append {X : DCtx} {A : Adv} {gas cap cap1 cap2 : Nat} {ans : Answerer}
    {keepE2 : Bool} {noAlias sv : List String} {S S1 S2 : DScope} {ft2 rv2 : Bool} {md : Mode}
    {ms1 ms2 : List MStmt} {cs1 cs2 : List CStmt} (hmd : ModeOK md rv2)
    (h1 : StmtListOKAE X A gas ans true cap cap1 noAlias sv S S1 true false md ms1 cs1)
    (h2 : StmtListOKAE X A gas ans keepE2 cap1 cap2 noAlias sv S1 S2 ft2 rv2 md ms2 cs2) :
    StmtListOKAE X A gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv2 md (ms1 ++ ms2) (cs1 ++ cs2) := by
  intro d0 d rt hR
  obtain ⟨r1, hc1, ho1, he1⟩ := h1 d0 d rt hR
  cases hm1 : execStmtList X.oracle X.fields d ms1 <;> cases r1 <;>
    rw [hm1] at ho1 he1 <;> try (cases md with | calleePtr r m lay => exact absurd rfl (hmd r m lay) | _ => unfold OutRelE OutRel at ho1; first | exact False.elim ho1.1 | exact absurd ho1.1.1 Bool.false_ne_true)
  · rename_i d1 rt1
    obtain ⟨r2, hc2, h2o⟩ := h2 d0 d1 rt1 ⟨ho1.2 rfl, (he1 rfl).1, (he1 rfl).2.1, (he1 rfl).2.2⟩
    refine ⟨r2, stmtListEvalsA_append_normal hc1 hc2, ?_⟩
    rw [declsOfList_append]
    exact outRelEA_seq_normal hmd hm1 (by cases md with | calleePtr r m lay => exact absurd rfl (hmd r m lay) | _ => exact ho1.1.2.2) h2o
  · rename_i d1 rt1 vs
    cases md with
    | calleePtr r m lay => exact absurd rfl (hmd r m lay)
    | callee cr => exact False.elim ho1.1
    | entry _ =>
      refine ⟨.returned rt1 vs, stmtListEvalsA_append_abrupt hc1 (fun _ h => by cases h),
        ⟨by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; exact ho1.1,
         fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩,
        fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩
  · rename_i bytes rt1 rd
    refine ⟨.reverted rt1 rd, stmtListEvalsA_append_abrupt hc1 (fun _ h => by cases h),
      ⟨by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; exact ho1.1,
       fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩,
      fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hm1]; trivial⟩

private theorem stmtListOKAE_mLetAddr {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {r m : String} {l : LocalLink} {ms0 : MStmt} {ms : List MStmt} {cs : List CStmt}
    (hl : l ∈ S.locals) (hlm : l.m = m) (hfb : l.fb32 = false) (h160 : l.bits ≤ 160)
    (hfr : ∀ n ∈ S.mnames, n ≠ r) (hrsv : r ∉ sv)
    (hms0 : ∃ a, (a = .param m ∨ a = .localVar m) ∧
      (ms0 = .letVar r (.bitAnd a (.literal (2 ^ 160 - 1))) ∨
       ms0 = .letVar r (.bitAnd (.bitAnd a (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1)))))
    (ht : StmtListOKAE X A gas ans keepE cap cap' noAlias sv (S.addLocal ⟨r, l.c, 160, false⟩) S' ft rv md ms cs) :
    StmtListOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms) cs := by
  intro d0 d rt hR
  obtain ⟨a, ha, hms0⟩ := hms0; obtain ⟨hlk, hlt⟩ := hR.base.srel.locals l hl
  have hlt160 : lookupValue d.bindings l.m < 2 ^ 160 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h160)
  have hevA : evalExpr X.oracle X.fields d a = some (lookupValue d.bindings l.m) := by
    rw [hlm]; rcases ha with rfl | rfl <;> simp [eval_param, eval_localVar]
  have hev1 : evalExpr X.oracle X.fields d (.bitAnd a (.literal (2 ^ 160 - 1))) =
      some (lookupValue d.bindings l.m) := by
    rw [eval_bitAnd hevA (eval_literal _), wordNormalize_eq_of_lt (by decide),
      uint256_and_val (Nat.lt_trans hlt160 (by decide)) (by decide),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt160]
  have hstep : execStmt X.oracle X.fields d ms0 =
      .continue { d with bindings := bindValue d.bindings r (lookupValue d.bindings l.m) } := by
    rcases hms0 with rfl | rfl
    · exact exec_letVar hev1
    · refine exec_letVar ?_
      rw [eval_bitAnd hev1 (eval_literal _), wordNormalize_eq_of_lt (by decide),
        uint256_and_val (Nat.lt_trans hlt160 (by decide)) (by decide),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt160]
  have hR1 : SRelEA X A gas cap noAlias sv (S.addLocal ⟨r, l.c, 160, false⟩) d0
      { d with bindings := bindValue d.bindings r (lookupValue d.bindings l.m) } rt :=
    ⟨sRelE_addLocal (sRelE_bindFresh hR.base hfr)
       (by simp [LocalLink.val, hfb, lookupValue_bindValue_eq] at hlk ⊢; exact hlk)
       (by simpa [lookupValue_bindValue_eq] using hlt160),
     svOK_bindFresh hR.svOK hrsv, hR.naOK, hR.code256⟩
  obtain ⟨res, hc, ho, he⟩ := ht d0 _ rt hR1
  refine ⟨res, hc, by rw [execStmtList_cons, hstep]; exact ho,
    by rw [execStmtList_cons, hstep]; exact he⟩

private theorem stmtListOKAE_mLetSelf {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {r : String} {ms0 : MStmt} {ms : List MStmt} {cs : List CStmt}
    (hfr : ∀ n ∈ S.mnames, n ≠ r) (hrsv : r ∉ sv)
    (hms0 : ms0 = .letVar r .contractAddress ∨ ms0 = .letVar r (.bitAnd .contractAddress (.literal (2 ^ 160 - 1))))
    (ht : StmtListOKAE X A gas ans keepE cap cap' noAlias (r :: sv) S S' ft rv md ms cs) :
    StmtListOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms) cs := by
  intro d0 d rt hR
  have h160 : d.world.thisAddress.val < 2 ^ 160 := d.world.thisAddress.isLt
  have hstep : execStmt X.oracle X.fields d ms0 =
      .continue { d with bindings := bindValue d.bindings r d.world.thisAddress.val } := by
    have hca : evalExpr X.oracle X.fields d .contractAddress = some d.world.thisAddress.val := by
      simp [Denote.evalExpr, wordNormalize_eq_of_lt (Nat.lt_trans h160 (by decide))]
    rcases hms0 with rfl | rfl
    · exact exec_letVar hca
    · refine exec_letVar ?_
      rw [eval_bitAnd hca (eval_literal _), wordNormalize_eq_of_lt (by decide),
        uint256_and_val (Nat.lt_trans h160 (by decide)) (by decide),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]
  have hsv1 : SelfVarsOK (r :: sv) { d with bindings := bindValue d.bindings r d.world.thisAddress.val } := by
    intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨lookupValue_bindValue_eq _ _ _, h160⟩
    · exact svOK_bindFresh hR.svOK hrsv u hu'
  obtain ⟨res, hc, ho, he⟩ := ht d0 _ rt ⟨sRelE_bindFresh hR.base hfr, hsv1, hR.naOK, hR.code256⟩
  refine ⟨res, hc, by rw [execStmtList_cons, hstep]; exact ho, ?_⟩
  rw [execStmtList_cons, hstep]; dsimp only; intro hk
  have h1 := he hk; cases hm : execStmtList X.oracle X.fields _ ms with
  | «continue» d' => rw [hm] at h1; cases res with
    | normal rt' => exact ⟨fun u hu => h1.1 u (List.mem_cons_of_mem _ hu), h1.2.1, h1.2.2⟩
    | _ => trivial
  | _ => trivial

private theorem stmtListOKAE_mLetWord {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {r m : String} {l : LocalLink} {ms0 : MStmt} {ms : List MStmt} {cs : List CStmt}
    (hl : l ∈ S.locals) (hlm : l.m = m) (hfb : l.fb32 = false)
    (hfr : ∀ n ∈ S.mnames, n ≠ r) (hrsv : r ∉ sv)
    (hms0 : ∃ a, (a = .param m ∨ a = .localVar m) ∧ ms0 = .letVar r a)
    (ht : StmtListOKAE X A gas ans keepE cap cap' noAlias sv (S.addLocal ⟨r, l.c, l.bits, false⟩) S' ft rv md ms cs) :
    StmtListOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms) cs := by
  intro d0 d rt hR
  obtain ⟨a, ha, rfl⟩ := hms0; obtain ⟨hlk, hlt⟩ := hR.base.srel.locals l hl
  have hev : evalExpr X.oracle X.fields d a = some (lookupValue d.bindings l.m) := by
    rw [hlm]; rcases ha with rfl | rfl <;> simp [eval_param, eval_localVar]
  have hR1 : SRelEA X A gas cap noAlias sv (S.addLocal ⟨r, l.c, l.bits, false⟩) d0
      { d with bindings := bindValue d.bindings r (lookupValue d.bindings l.m) } rt :=
    ⟨sRelE_addLocal (sRelE_bindFresh hR.base hfr)
       (by simp [LocalLink.val, hfb, lookupValue_bindValue_eq] at hlk ⊢; exact hlk)
       (by simpa [lookupValue_bindValue_eq] using hlt),
     svOK_bindFresh hR.svOK hrsv, hR.naOK, hR.code256⟩
  obtain ⟨res, hc, ho, he⟩ := ht d0 _ rt hR1
  refine ⟨res, hc, by rw [execStmtList_cons, exec_letVar hev]; exact ho,
    by rw [execStmtList_cons, exec_letVar hev]; exact he⟩

private theorem stmtListOKAE_staticUint256 {X : DCtx} {A : Adv} {gas cap sel : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode} {mod : Compiler.ECM.ExternalCallModule}
    {r hoistVar extVar : String} {tE : MExpr} {aEs : List MExpr}
    {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr}
    (E : ExecEnv X A ans) (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hSel : sel < 2 ^ 32) (hne : hoistVar ≠ extVar)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hrsv : r ∉ sv) (hcFresh : hoistVar ∉ S.cnames)
    (hCap : cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hfmpNone : S.fmp = none) (hsa : S.smallArr = [])
    (hTarget : ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ tv,
      Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧ ExprEvals X.ctx rt targetC (.word tv) rt)
    (hArgs : ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ vals,
      Denote.evalExprList X.oracle X.fields d aEs = some vals ∧ argCs.length = vals.length ∧
      argTys.length = vals.length ∧ (∀ p ∈ argCs.zip vals, ExprEvals X.ctx rt p.1 (.word p.2) rt) ∧
      (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)) :
    StmtListOKAE X A gas ans true cap (cap + ((4 + aEs.length * 32 + 31) / 32) * 32)
      noAlias sv S (S.addLocal ⟨r, hoistVar, 256, false⟩) true false md
      [.ecm mod (tE :: aEs)]
      [.varDecl .uint256 hoistVar none,
       .tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] argTys argCs)
         (.word 0) none false false [⟨extVar, .uint256, false⟩] [.uint 256]
         (.assign (.var hoistVar) (.castOp .uintCleanup 256 (.var extVar))) []] := by
  intro d0 d rt hR
  obtain ⟨res, hL, hO, hP⟩ := stmtListOKA_staticUint256_at hBT hMod hSel hne hAtoms hAvoid hrFresh
    hcFresh hCap E.hns E.hCorr E.hEvA E.hTxA hfmpNone E.hcb hsa hR.base
    (hTarget d0 d _ (hR.base.srel.declare (.word 0) hcFresh) hR.svOK)
    (hArgs d0 d _ (hR.base.srel.declare (.word 0) hcFresh) hR.svOK)
  refine ⟨res, hL, hO, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs)] with
  | «continue» d' =>
      rw [hM] at hP; cases res with
      | normal rt' =>
          obtain ⟨hbd, ⟨w, hloc⟩, hthis, ⟨req, W, hWaw, hdaw⟩⟩ := hP
          refine ⟨fun u hu => ?_, hloc ▸ noAlias_declareWord hR.naOK, fun a => ?_⟩
          · have hne' : u ≠ r := fun he => hrsv (he ▸ hu)
            rw [hbd u hne', hthis]; exact hR.svOK u hu
          · rw [hdaw]; exact E.hCodeA req W (fun b => by rw [hWaw]; exact hR.code256 b) a
      | returned _ _ => rw [hM] at hO; cases md <;> simp [OutRelE, OutRel] at hO
      | _ => trivial
  | _ => trivial

/-! ## Mutual soundness of `chkStmtE` and `chkListE` -/

private theorem chkStmtE_extCode {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {r t1 t2 t3 targetM errName : String} {ms : List MStmt} {s : CStmt} {o : OutE}
    (hX : Conforms X st A)
    (h : chkStmtE st A noAlias S cap sv md (.extCodeZeroRevert r t1 t2 t3 targetM errName) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h
  rename_i l hl; split at h; swap; cases h
  rename_i hcond; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    bne_iff_ne, List.any_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfb, h160⟩, hfr⟩, hfrsv⟩, hrev⟩, ⟨e, heA, he1, he2⟩⟩, hed⟩, hms⟩, hcs⟩ := hcond
  obtain ⟨hlmem, hlm⟩ := findLocalM_mem hl
  obtain ⟨mod, targetE, hbt, hmod, htE, rfl⟩ := isExtCodeMStmts_eq hms
  rw [isExtCodeCStmt_eq hcs]
  obtain ⟨decl, hdecl, hfields⟩ := isErrorDeclAddr1_sound (hX.reverts hrev) hed
  have hErr : ErrorAgrees X errName [160] := by
    have := hX.errors e heA; rw [← he1, ← he2]; exact this
  intro d0 d rt hR
  obtain ⟨res, hc, ho, hp⟩ := stmtOKA_extCodeSizeZeroRevert_at hbt hmod hlmem hfb h160 (hlm ▸ htE)
    (fun n hn hm => by
      have hn' := hfr n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hn'.1.1.1 rfl
      · exact hn'.1.1.2 rfl
      · exact hn'.1.2 rfl
      · exact hn'.2 rfl)
    hErr hdecl hfields hR.code256 hR.base
  refine ⟨res, hc, ho, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d (extCodeZeroRevertMStmts mod t1 t2 t3 errName targetE r) with
  | «continue» d' =>
      rw [hM] at hp; cases res with
      | normal rt' =>
          obtain ⟨rfl, hw, hbd⟩ := hp
          refine ⟨fun u hu => ?_, hR.naOK, fun a => by rw [hw]; exact hR.code256 a⟩
          have hu' := hfrsv u hu
          rw [hbd u (by simp [hu'.1.1.1, hu'.1.1.2, hu'.1.2]), hw]; exact hR.svOK u hu
      | returned _ _ => rw [hM] at ho; cases md <;> simp [OutRelE, OutRel] at ho
      | _ => trivial
  | _ => trivial

private theorem stmtOKAE_declNone {X : DCtx} {Adv0 : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode} {ty : Ty} {x : String} :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S (S.filterC [x]) true false md [] (.varDecl ty x none) := fun _ _ rt hR =>
  let hS' := (hR.base.srel.mono (DScope.filterC_le S [x])).declare ty.defaultValue
    (fun hm => DScope.filterC_fresh S [x] x hm (List.mem_singleton.mpr rfl))
  ⟨.normal (rt.declareLocal x ty.defaultValue), stmtEvalsA_varDecl_none _ _ _ _ _ _,
    ⟨⟨rfl, hS', shape_declareLocal _ hR.base.srel.frames⟩,
     fun _ => ⟨hS', hR.base.wf, hR.base.wr, hR.base.seedCode,
       hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩⟩,
    fun _ => ⟨hR.svOK, noAlias_declareDefault hR.naOK, hR.code256⟩⟩

private theorem stmtListOKAE_singleton {X : DCtx} {Adv0 : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode}
    {ms : List MStmt} {c : CStmt}
    (h1 : StmtOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md ms c) :
    StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md ms [c] := fun d0 d rt hR => by
  obtain ⟨r1, hev1, ho1', hE1⟩ := h1 d0 d rt hR
  refine ⟨r1, ?_, by simpa [declsOfList] using ho1', hE1⟩
  cases r1 with
  | normal _ => exact stmtListEvalsA_cons_normal hev1 (stmtListEvalsA_nil _ _ _ _)
  | _ => exact stmtListEvalsA_cons_abrupt hev1 (fun _ h => by cases h)

private theorem chkListE_mLetAddr_step {X : DCtx} {Adv0 : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {r m r' : String} {e : MExpr} {l : LocalLink} {ms0 : MStmt} {ms' : List MStmt} {cs : List CStmt}
    (hlv : MSV.letVar? ms0 = some (r', e)) (hfl : findLocalM S m = some l)
    (hcond : (r' == r && !l.fb32 && decide (l.bits ≤ 160) && !S.mnames.contains r && !sv.contains r && isBitAndMask160 m e) = true)
    (htl : StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv (S.addLocal ⟨r, l.c, 160, false⟩) S' ft rv md ms' cs) :
    StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms') cs := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨rfl, hfb⟩, h160⟩, hfr⟩, hrsv⟩, hba⟩ := hcond
  obtain ⟨hlmem, hlm⟩ := findLocalM_mem hfl; obtain ⟨a, ha, he⟩ := isBitAndMask160_eq hba
  exact stmtListOKAE_mLetAddr hlmem hlm hfb h160
    (fun n hn he' => by rw [← he', List.contains_iff_mem.mpr hn] at hfr; cases hfr)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hrsv; cases hrsv)
    ⟨a, ha, by rcases he with rfl | rfl <;> [exact Or.inl (MSV.letVar?_eq hlv); exact Or.inr (MSV.letVar?_eq hlv)]⟩ htl

private theorem chkListE_mLetSelf_step {X : DCtx} {Adv0 : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {r r' : String} {e : MExpr} {ms0 : MStmt} {ms' : List MStmt} {cs : List CStmt}
    (hlv : MSV.letVar? ms0 = some (r', e))
    (hcond : (r' == r && !S.mnames.contains r && !sv.contains r && isSelfMask160 e) = true)
    (htl : StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias (r :: sv) S S' ft rv md ms' cs) :
    StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms') cs := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond; obtain ⟨⟨⟨rfl, hfr⟩, hrsv⟩, hsm⟩ := hcond
  exact stmtListOKAE_mLetSelf (fun n hn he => by rw [← he, List.contains_iff_mem.mpr hn] at hfr; cases hfr)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hrsv; cases hrsv)
    (by rcases isSelfMask160_eq hsm with rfl | rfl <;> [exact Or.inl (MSV.letVar?_eq hlv); exact Or.inr (MSV.letVar?_eq hlv)]) htl

private theorem chkListE_mLetWord_step {X : DCtx} {Adv0 : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {r m r' : String} {e : MExpr} {l : LocalLink} {ms0 : MStmt} {ms' : List MStmt} {cs : List CStmt}
    (hlv : MSV.letVar? ms0 = some (r', e)) (hfl : findLocalM S m = some l)
    (hcond : (r' == r && !l.fb32 && !S.mnames.contains r && !sv.contains r && isParamOrLocal m e) = true)
    (htl : StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv (S.addLocal ⟨r, l.c, l.bits, false⟩) S' ft rv md ms' cs) :
    StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md (ms0 :: ms') cs := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨⟨rfl, hfb⟩, hfr⟩, hrsv⟩, hpl⟩ := hcond
  obtain ⟨hlmem, hlm⟩ := findLocalM_mem hfl
  exact stmtListOKAE_mLetWord hlmem hlm hfb
    (fun n hn he => by rw [← he, List.contains_iff_mem.mpr hn] at hfr; cases hfr)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hrsv; cases hrsv) ⟨e, isParamOrLocal_eq hpl, MSV.letVar?_eq hlv⟩ htl

private theorem matchSelfCodeZeroAndM?_eq {r t1 t2 vM : String} {ms : List MStmt} {cM : MExpr}
    (h : matchSelfCodeZeroAndM? r t1 t2 vM ms = some cM) :
    ∃ mod, t1 ≠ t2 ∧ mod.byteTransport = some (.extCodeSize r) ∧
      (mod == Compiler.ECM.SolidityExtCodeSize.module r) = true ∧
      ms = selfCodeZeroAndMStmts mod r t1 t2 vM cM := by
  unfold matchSelfCodeZeroAndM? at h; split at h; swap; cases h
  rename_i t1' cM' t2' t1'' t1''' mod r' t2'' vM' t2'''
  split at h; swap; cases h; rename_i hcond; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne⟩, hbt⟩, hmod⟩ := hcond
  exact ⟨mod, hne, hbt, hmod, rfl⟩

private theorem matchSelfCodeZeroAndC?_eq {vC : String} {s : CStmt} {cC : CExpr}
    (h : matchSelfCodeZeroAndC? vC s = some cC) : s = selfCodeZeroAndCStmt vC cC := by
  unfold matchSelfCodeZeroAndC? at h; split at h; swap; cases h
  split at h; swap; cases h; rename_i heq; cases h
  simp only [beq_iff_eq] at heq; subst heq; rfl

private theorem chkStmtE_selfCodeZeroAnd {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {r t1 t2 vM vC : String} {cond : ECert} {ms : List MStmt} {s : CStmt} {o : OutE}
    (hX : Conforms X st A)
    (h : chkStmtE st A noAlias S cap sv md (.selfCodeZeroAnd r t1 t2 vM vC cond) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i cM cC hM hC
  split at h; swap; cases h; rename_i hce; split at h; swap; cases h; rename_i hfr; cases h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.not_eq_true'] at hfr
  obtain ⟨⟨hfrM, hfrsv⟩, hfrC⟩ := hfr
  obtain ⟨mod, hne12, hbt, hmod, rfl⟩ := matchSelfCodeZeroAndM?_eq hM
  rw [matchSelfCodeZeroAndC?_eq hC]
  intro d0 d rt hR
  obtain ⟨res, hc, ho, w, rfl⟩ := stmtOKA_selfCodeZeroAnd_at (ans := ans) (md := md) hR.base
    (chkExpr_sound hX cond hce) hne12 hbt hmod
    (fun n hn => let h' := hfrM n hn; ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hfrC; cases hfrC)
    (hR.code256 _)
  refine ⟨_, hc, ho, fun _ => ?_⟩
  cases hxm : execStmtList X.oracle X.fields d (selfCodeZeroAndMStmts mod r t1 t2 vM cM) <;>
    rw [hxm] at ho <;> try trivial
  rename_i d'
  obtain ⟨hcv, hdv, hlt1, _⟩ := exprOK_nil_true (chkExpr_sound hX cond hce) hR.base.srel
  have h01 : hcv = 0 ∨ hcv = 1 := by omega
  have hsv' : SelfVarsOK sv d' ∧ ∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256 := by
    rcases h01 with rfl | rfl
    · rw [exec_selfCodeZeroAnd_zero hdv] at hxm; cases hxm
      refine ⟨fun u hu => ?_, hR.code256⟩; have hu' := hfrsv u hu
      simp only [lookupValue_bindValue_ne _ _ hu'.2, lookupValue_bindValue_ne _ _ hu'.1.2,
        lookupValue_bindValue_ne _ _ hu'.1.1.2]; exact hR.svOK u hu
    · rw [exec_selfCodeZeroAnd_one hdv hne12 hbt hmod] at hxm; cases hxm
      refine ⟨fun u hu => ?_, hR.code256⟩; have hu' := hfrsv u hu
      simp only [lookupValue_bindValue_ne _ _ hu'.2, lookupValue_bindValue_ne _ _ hu'.1.2,
        lookupValue_bindValue_ne _ _ hu'.1.1.1, lookupValue_bindValue_ne _ _ hu'.1.1.2]
      exact hR.svOK u hu
  exact ⟨hsv'.1, noAlias_declareWord hR.naOK, hsv'.2⟩

private theorem isStaticWordRetTy_eq {k : StaticRetKind} {ty : Ty} {cl : AbiCleanup}
    (h : isStaticWordRetTy k ty cl = true) : ty = k.ty ∧ cl = k.cleanup := by
  cases k <;> cases ty <;> cases cl <;> simp [isStaticWordRetTy, StaticRetKind.ty, StaticRetKind.cleanup] at h ⊢
  exact h.1

private theorem isStaticWordHoistBody_eq {k : StaticRetKind} {hv ev : String} {s : CStmt}
    (h : isStaticWordHoistBody k hv ev s = true) : s = k.hoistBody hv ev := by
  unfold isStaticWordHoistBody at h; split at h
  · cases k <;> simp [StaticRetKind.hoistBody] at h ⊢ <;> exact h
  · cases k <;> simp [StaticRetKind.hoistBody] at h ⊢; exact ⟨h.1.1, h.2, h.1.2⟩
  · cases h

private theorem isStaticWordMGuard_eq {k : StaticRetKind} {r : String} {s : MStmt}
    (h : isStaticWordMGuard k r s = true) : s = k.mGuard r := by
  unfold isStaticWordMGuard at h; split at h
  · cases k <;> simp [StaticRetKind.mGuard] at h ⊢; exact h
  · cases k <;> simp [StaticRetKind.mGuard] at h ⊢ <;> exact h
  · cases h

private theorem stmtListOKAE_staticWord {X : DCtx} {A : Adv} {gas cap sel : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode} {k : StaticRetKind}
    {mod : Compiler.ECM.ExternalCallModule} {r hoistVar extVar : String}
    {tE : MExpr} {aEs : List MExpr} {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr}
    (E : ExecEnv X A ans) (hk : k.ok = true)
    (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hSel : sel < 2 ^ 32) (hne : hoistVar ≠ extVar)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hrsv : r ∉ sv) (hcFresh : hoistVar ∉ S.cnames)
    (hCap : cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hfmpNone : S.fmp = none) (hsa : S.smallArr = [])
    (hTarget : ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ tv,
      Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧ ExprEvals X.ctx rt targetC (.word tv) rt)
    (hArgs : ∀ d0 d rt, SRel X S d0 d rt → SelfVarsOK sv d → ∃ vals,
      Denote.evalExprList X.oracle X.fields d aEs = some vals ∧ argCs.length = vals.length ∧
      argTys.length = vals.length ∧ (∀ p ∈ argCs.zip vals, ExprEvals X.ctx rt p.1 (.word p.2) rt) ∧
      (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)) :
    StmtListOKAE X A gas ans true cap (cap + ((4 + aEs.length * 32 + 31) / 32) * 32)
      noAlias sv S (S.addLocal ⟨r, hoistVar, k.bits, false⟩) true false md
      [.ecm mod (tE :: aEs), k.mGuard r]
      [.varDecl k.ty hoistVar none,
       .tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] argTys argCs)
         (.word 0) none false false [⟨extVar, k.ty, false⟩] [k.cleanup] (k.hoistBody hoistVar extVar) []] := by
  intro d0 d rt hR
  obtain ⟨res, hL, hO, hP⟩ := stmtListOKA_staticWord_at hk hBT hMod hSel hne hAtoms hAvoid hrFresh
    hcFresh hCap E.hns E.hCorr E.hEvA E.hTxA hfmpNone E.hcb hsa hR.base
    (hTarget d0 d _ (hR.base.srel.declare (.word 0) hcFresh) hR.svOK)
    (hArgs d0 d _ (hR.base.srel.declare (.word 0) hcFresh) hR.svOK)
  refine ⟨res, hL, hO, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs), k.mGuard r] with
  | «continue» d' =>
      rw [hM] at hP; cases res with
      | normal rt' =>
          obtain ⟨hbd, ⟨w, hloc⟩, hthis, ⟨req, W, hWaw, hdaw⟩⟩ := hP
          refine ⟨fun u hu => ?_, hloc ▸ noAlias_declareWord hR.naOK, fun a => ?_⟩
          · have hne' : u ≠ r := fun he => hrsv (he ▸ hu)
            rw [hbd u hne', hthis]; exact hR.svOK u hu
          · rw [hdaw]; exact E.hCodeA req W (fun b => by rw [hWaw]; exact hR.code256 b) a
      | returned _ _ => rw [hM] at hO; cases md <;> simp [OutRelE, OutRel] at hO
      | _ => trivial
  | _ => trivial

private theorem chkListE_staticWord_head {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap sel sel' : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {k : StaticRetKind} {r hoistVar extVar hv ev : String} {mod : Compiler.ECM.ExternalCallModule}
    {mg : MStmt} {tyH tyR : Ty} {cl : AbiCleanup} {bodyH : CStmt}
    {tE : MExpr} {aEs : List MExpr} {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr}
    {tArg : StaticArgC} {args : List StaticArgC} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (hcond : (k.ok && isStaticWordRetTy k tyH cl && isStaticWordRetTy k tyR cl &&
      isStaticWordHoistBody k hoistVar extVar bodyH && isStaticWordMGuard k r mg &&
      hv == hoistVar && ev == extVar && sel' == sel && decide (sel < 2 ^ 32) && hoistVar != extVar &&
      (mod.byteTransport == some (.staticUint256 r sel aEs.length)) &&
      (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) &&
      S.mnames.all (· != r) && !sv.contains r && !S.cnames.contains hoistVar &&
      decide (cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256) && S.fmp.isNone && S.smallArr.isEmpty &&
      chkStaticTarget st A S sv r tArg tE targetC && chkStaticArgs st A S sv r args aEs argTys argCs) = true) :
    StmtListOKAE X Adv0 gas ans true cap (cap + ((4 + aEs.length * 32 + 31) / 32) * 32) noAlias sv S
      (S.addLocal ⟨r, hoistVar, k.bits, false⟩) true false md [.ecm mod (tE :: aEs), mg]
      [.varDecl tyH hv none, .tryExternalCall .staticcall targetC
        (.encode .withSelector (some (.word sel')) [] argTys argCs) (.word 0) none false false
        [⟨ev, tyR, false⟩] [cl] bodyH []] := by
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, List.isEmpty_iff] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, htyH⟩, htyR⟩, hbd⟩, hmg⟩, h1⟩, h2⟩, h3⟩, hsel⟩, hne⟩, hBT⟩, hMod⟩, hfr⟩, hrsv⟩, hcfr⟩, hCap⟩, hfmp⟩, hsa⟩, hT⟩, hA⟩ := hcond
  simp only [beq_iff_eq] at h1 h2 h3; subst h1 h2 h3
  obtain ⟨rfl, rfl⟩ := isStaticWordRetTy_eq htyH; obtain ⟨rfl, _⟩ := isStaticWordRetTy_eq htyR
  rw [isStaticWordHoistBody_eq hbd, isStaticWordMGuard_eq hmg]
  obtain ⟨htA, htAv, htS⟩ := chkStaticTarget_sound hX hT; obtain ⟨haA, haAv, haS⟩ := chkStaticArgs_sound hX hA
  exact stmtListOKAE_staticWord (gas := gas) (noAlias := noAlias) (md := md) E hk
    (byteTransport_staticUint256_eq hBT) hMod hsel hne
    (fun e he => by rcases List.mem_cons.mp he with rfl | he'; exacts [htA, haA e he'])
    (fun e he => by rcases List.mem_cons.mp he with rfl | he'; exacts [htAv, haAv e he'])
    hfr (fun hm => by rw [List.contains_iff_mem.mpr hm] at hrsv; cases hrsv)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hcfr; cases hcfr) hCap hfmp hsa htS haS

private theorem chkListE_static_head {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap sel sel' : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {r hoistVar extVar hv hv' ev ev' : String} {mod : Compiler.ECM.ExternalCallModule}
    {tE : MExpr} {aEs : List MExpr} {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr}
    {tArg : StaticArgC} {args : List StaticArgC} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    (hcond : (hv == hoistVar && hv' == hoistVar && ev == extVar && ev' == extVar && sel' == sel &&
      decide (sel < 2 ^ 32) && hoistVar != extVar &&
      (mod.byteTransport == some (.staticUint256 r sel aEs.length)) &&
      (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) &&
      S.mnames.all (· != r) && !sv.contains r && !S.cnames.contains hoistVar &&
      decide (cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256) && S.fmp.isNone && S.smallArr.isEmpty &&
      chkStaticTarget st A S sv r tArg tE targetC && chkStaticArgs st A S sv r args aEs argTys argCs) = true) :
    StmtListOKAE X Adv0 gas ans true cap (cap + ((4 + aEs.length * 32 + 31) / 32) * 32) noAlias sv S
      (S.addLocal ⟨r, hoistVar, 256, false⟩) true false md [.ecm mod (tE :: aEs)]
      [.varDecl .uint256 hv none, .tryExternalCall .staticcall targetC
        (.encode .withSelector (some (.word sel')) [] argTys argCs) (.word 0) none false false
        [⟨ev, .uint256, false⟩] [.uint 256] (.assign (.var hv') (.castOp .uintCleanup 256 (.var ev'))) []] := by
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, List.isEmpty_iff] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hsel⟩, hne⟩, hBT⟩, hMod⟩, hfr⟩, hrsv⟩, hcfr⟩, hCap⟩, hfmp⟩, hsa⟩, hT⟩, hA⟩ := hcond
  simp only [beq_iff_eq] at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
  obtain ⟨htA, htAv, htS⟩ := chkStaticTarget_sound hX hT; obtain ⟨haA, haAv, haS⟩ := chkStaticArgs_sound hX hA
  exact stmtListOKAE_staticUint256 (gas := gas) (noAlias := noAlias) (md := md) E
    (byteTransport_staticUint256_eq hBT) hMod hsel hne
    (fun e he => by rcases List.mem_cons.mp he with rfl | he'; exacts [htA, haA e he'])
    (fun e he => by rcases List.mem_cons.mp he with rfl | he'; exacts [htAv, haAv e he'])
    hfr (fun hm => by rw [List.contains_iff_mem.mpr hm] at hrsv; cases hrsv)
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hcfr; cases hcfr) hCap hfmp hsa htS haS

private theorem stmtOKAE_ifElse_join {X : DCtx} {Adv0 : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode}
    {cM : MExpr} {tM eM : List MStmt} {cC : CExpr} {tC eC : CStmt} {o1 o2 o : OutE}
    (hmd : ModeOK md o.rv)
    (hC : ExprOK X S [] cM cC 1 true) (hdt : declsOf tC = []) (hde : declsOf eC = []) (hrv : o1.rv = o2.rv)
    (h1 : StmtOKAE X Adv0 gas ans o1.keepE cap o1.cap noAlias sv S o1.S o1.ft o1.rv md tM tC)
    (h2 : StmtOKAE X Adv0 gas ans o2.keepE cap o2.cap noAlias sv S o2.S o2.ft o2.rv md eM eC)
    (h : (if !o1.ft && !o2.ft then some ⟨{}, max o1.cap o2.cap, o1.rv && o1.keepE && o2.keepE, false, o1.rv⟩
          else if o1.ft && !o2.ft then some ⟨{ o1.S with smallArr := if o1.rv then [] else o1.S.smallArr }, max o1.cap o2.cap, o1.keepE && (!o1.rv || o2.keepE), true, o1.rv⟩
          else if !o1.ft && o2.ft then some ⟨{ o2.S with smallArr := if o1.rv then [] else o2.S.smallArr }, max o1.cap o2.cap, o2.keepE && (!o1.rv || o1.keepE), true, o1.rv⟩
          else some ⟨o1.S.meet o2.S, max o1.cap o2.cap, o1.keepE && o2.keepE, true, o1.rv⟩) = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md
      [.ite cM tM eM] (.ifElse cC tC eC) := by
  rcases o1 with ⟨S1, cap1, k1, ft1, rv1⟩; rcases o2 with ⟨S2, cap2, k2, ft2, rv2⟩
  dsimp only at *; subst hrv
  cases ft1 <;> cases ft2 <;> simp only [Bool.not_false, Bool.not_true,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;> subst h <;> dsimp only
  · refine stmtOKAE_ifElse hmd hC hdt hde h1 h2 (fun hc => by cases hc) (fun hc => by cases hc) ?_ ?_
    · intro _; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1.2⟩
    · intro _; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.2⟩
  · refine stmtOKAE_ifElse hmd hC hdt hde h1 h2 (fun hc => by cases hc) ?_ ?_ ?_
    · intro _; exact ⟨dscope_clearSA_le _ _, Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk; exact hk.2⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
  · refine stmtOKAE_ifElse hmd hC hdt hde h1 h2 ?_ (fun hc => by cases hc) ?_ ?_
    · intro _; exact ⟨dscope_clearSA_le _ _, Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk; exact hk.2⟩
  · exact stmtOKAE_ifElse hmd hC hdt hde h1 h2
      (fun _ => ⟨DScope.meet_le_left _ _, Nat.le_max_left _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).1⟩)
      (fun _ => ⟨DScope.meet_le_right _ _, Nat.le_max_right _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).2⟩)
      (fun _ => ⟨(DScope.meet_le_left _ _).smallArr, Nat.le_max_left _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).1⟩)
      (fun _ => ⟨(DScope.meet_le_right _ _).smallArr, Nat.le_max_right _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).2⟩)

private theorem eval_boolAnd_word {ctx : Context} {rt : Runtime} {c1 c2 : CExpr} {v1 v2 : Nat}
    (h1 : ExprEvals ctx rt c1 (.word v1) rt) (h2 : ExprEvals ctx rt c2 (.word v2) rt)
    (hv1 : v1 < 2) (hv2 : v2 < 2) :
    ExprEvals ctx rt (.binary .boolAnd c1 c2) (.word (if v1 = 0 then 0 else v2)) rt := by
  intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have e1 := h1 g (by simp [Expr.orderFuel] at hf ⊢; omega)
  have e2 := h2 g (by simp [Expr.orderFuel] at hf ⊢; omega)
  rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl
  · simp [e1, Value.expectWord, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]
  · rcases (by omega : v2 = 0 ∨ v2 = 1) with rfl | rfl <;>
      simp [e1, e2, Value.expectWord, wordTruthy, SolidCore.Solidity.Source.boolWord, solidcore_simps]

private theorem stmtOKAE_ifShortAnd {X : DCtx} {A : Adv} {gas cap cap1 cap2 capO : Nat} {ans : Answerer}
    {keepE1 keepE2 keepEO ft1 ft2 rv : Bool} {noAlias sv : List String}
    {S S1 S2 SO : DScope} {md : Mode} (hmd : ModeOK md rv)
    {t1 t2 t3 : String} {c1M c2M : MExpr} {tM eM : List MStmt} {c1C c2C : CExpr} {tC eC : CStmt}
    (hne12 : t1 ≠ t2) (hf1 : ∀ n ∈ S.mnames, n ≠ t1) (hf2 : ∀ n ∈ S.mnames, n ≠ t2) (hf3 : ∀ n ∈ S.mnames, n ≠ t3)
    (hs1 : t1 ∉ sv) (hs2 : t2 ∉ sv) (hs3 : t3 ∉ sv)
    (hC1 : ExprOK X S [] c1M c1C 1 true) (hC2 : ExprOK X S [] c2M c2C 1 true)
    (hdt : declsOf tC = []) (hde : declsOf eC = [])
    (hT : StmtOKAE X A gas ans keepE1 cap cap1 noAlias sv S S1 ft1 rv md tM tC)
    (hE : StmtOKAE X A gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv md eM eC)
    (h1 : ft1 = true → SO.Le S1 ∧ cap1 ≤ capO ∧ (keepEO = true → keepE1 = true))
    (h2 : ft2 = true → SO.Le S2 ∧ cap2 ≤ capO ∧ (keepEO = true → keepE2 = true))
    (h1r : rv = true → (∀ s ∈ SO.smallArr, s ∈ S1.smallArr) ∧ cap1 ≤ capO ∧ (keepEO = true → keepE1 = true))
    (h2r : rv = true → (∀ s ∈ SO.smallArr, s ∈ S2.smallArr) ∧ cap2 ≤ capO ∧ (keepEO = true → keepE2 = true)) :
    StmtOKAE X A gas ans keepEO cap capO noAlias sv S SO (ft1 || ft2) rv md
      [.letVar t1 c1M, .letVar t2 (.localVar t1),
       .ite (.localVar t1) [.assignVar t2 c2M] [],
       .letVar t3 (.localVar t2), .ite (.localVar t3) tM eM]
      (.ifElse (.binary .boolAnd c1C c2C) tC eC) := by
  intro d0 d rt hR
  obtain ⟨v1, hv1M, hv1lt, hv1C⟩ := exprOK_nil_true hC1 hR.base.srel
  have hR2 := (sRelE_bindFresh (v := 1) (sRelE_bindFresh (v := 1) hR.base hf1) hf2).srel
  obtain ⟨v2, hv2M, hv2lt, hv2C⟩ := exprOK_nil_true hC2 hR2
  have handC := eval_boolAnd_word hv1C hv2C hv1lt hv2lt
  rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl
  · have hM : execStmtList X.oracle X.fields d [.letVar t1 c1M, .letVar t2 (.localVar t1),
        .ite (.localVar t1) [.assignVar t2 c2M] [], .letVar t3 (.localVar t2), .ite (.localVar t3) tM eM] =
        execStmtList X.oracle X.fields { d with bindings := bindValue (bindValue (bindValue d.bindings t1 0) t2 0) t3 0 } eM := by
      simp [execStmtList, execStmt, hv1M, Denote.evalExpr, lookupValue_bindValue_ne _ _ hne12]
      cases execStmtList X.oracle X.fields _ eM <;> rfl
    have hR0 : SRelEA X A gas cap noAlias sv S d0 { d with bindings := bindValue (bindValue (bindValue d.bindings t1 0) t2 0) t3 0 } rt :=
      ⟨sRelE_bindFresh (sRelE_bindFresh (sRelE_bindFresh hR.base hf1) hf2) hf3,
       svOK_bindFresh (svOK_bindFresh (svOK_bindFresh hR.svOK hs1) hs2) hs3, hR.naOK, hR.code256⟩
    obtain ⟨r, hce, ho⟩ := hE d0 _ rt hR0
    exact ⟨r, stmtEvalsA_ifElse_false (exprEvals_to_A ans handC) rfl rfl hce,
      by rw [hM]; exact stmtOKAE_ifElse_branch (cC := .binary .boolAnd c1C c2C) hmd hdt hde (hde ▸ ho) (fun hf => ⟨by simp [hf], h2 hf⟩) h2r⟩
  · have hM : execStmtList X.oracle X.fields d [.letVar t1 c1M, .letVar t2 (.localVar t1),
        .ite (.localVar t1) [.assignVar t2 c2M] [], .letVar t3 (.localVar t2), .ite (.localVar t3) tM eM] =
        execStmtList X.oracle X.fields { d with bindings := bindValue (bindValue (bindValue d.bindings t1 1) t2 v2) t3 v2 }
          (if v2 != 0 then tM else eM) := by
      simp [execStmtList, execStmt, hv1M, hv2M, Denote.evalExpr, lookupValue_bindValue_ne _ _ hne12]
      split_ifs <;> (cases execStmtList X.oracle X.fields _ _ <;> rfl)
    have hR3 : SRelEA X A gas cap noAlias sv S d0 { d with bindings := bindValue (bindValue (bindValue d.bindings t1 1) t2 v2) t3 v2 } rt :=
      ⟨sRelE_bindFresh (sRelE_bindFresh (sRelE_bindFresh hR.base hf1) hf2) hf3,
       svOK_bindFresh (svOK_bindFresh (svOK_bindFresh hR.svOK hs1) hs2) hs3, hR.naOK, hR.code256⟩
    rcases (by omega : v2 = 0 ∨ v2 = 1) with rfl | rfl
    · obtain ⟨r, hce, ho⟩ := hE d0 _ rt hR3
      exact ⟨r, stmtEvalsA_ifElse_false (exprEvals_to_A ans handC) rfl rfl hce,
        by rw [hM]; exact stmtOKAE_ifElse_branch (cC := .binary .boolAnd c1C c2C) hmd hdt hde (hde ▸ ho) (fun hf => ⟨by simp [hf], h2 hf⟩) h2r⟩
    · obtain ⟨r, hct, ho⟩ := hT d0 _ rt hR3
      exact ⟨r, stmtEvalsA_ifElse_true (exprEvals_to_A ans handC) rfl (by decide) hct,
        by rw [hM]; exact stmtOKAE_ifElse_branch (cC := .binary .boolAnd c1C c2C) hmd hdt hde (hdt ▸ ho) (fun hf => ⟨by simp [hf], h1 hf⟩) h1r⟩

private theorem stmtOKAE_ifShortAnd_join {X : DCtx} {Adv0 : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {md : Mode}
    {t1 t2 t3 : String} {c1M c2M : MExpr} {tM eM : List MStmt} {c1C c2C : CExpr} {tC eC : CStmt} {o1 o2 o : OutE}
    (hmd : ModeOK md o.rv)
    (hne12 : t1 ≠ t2) (hf1 : ∀ n ∈ S.mnames, n ≠ t1) (hf2 : ∀ n ∈ S.mnames, n ≠ t2) (hf3 : ∀ n ∈ S.mnames, n ≠ t3)
    (hs1 : t1 ∉ sv) (hs2 : t2 ∉ sv) (hs3 : t3 ∉ sv)
    (hC1 : ExprOK X S [] c1M c1C 1 true) (hC2 : ExprOK X S [] c2M c2C 1 true)
    (hdt : declsOf tC = []) (hde : declsOf eC = []) (hrv : o1.rv = o2.rv)
    (h1 : StmtOKAE X Adv0 gas ans o1.keepE cap o1.cap noAlias sv S o1.S o1.ft o1.rv md tM tC)
    (h2 : StmtOKAE X Adv0 gas ans o2.keepE cap o2.cap noAlias sv S o2.S o2.ft o2.rv md eM eC)
    (h : (if !o1.ft && !o2.ft then some ⟨{}, max o1.cap o2.cap, o1.rv && o1.keepE && o2.keepE, false, o1.rv⟩
          else if o1.ft && !o2.ft then some ⟨{ o1.S with smallArr := if o1.rv then [] else o1.S.smallArr }, max o1.cap o2.cap, o1.keepE && (!o1.rv || o2.keepE), true, o1.rv⟩
          else if !o1.ft && o2.ft then some ⟨{ o2.S with smallArr := if o1.rv then [] else o2.S.smallArr }, max o1.cap o2.cap, o2.keepE && (!o1.rv || o1.keepE), true, o1.rv⟩
          else some ⟨o1.S.meet o2.S, max o1.cap o2.cap, o1.keepE && o2.keepE, true, o1.rv⟩) = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md
      [.letVar t1 c1M, .letVar t2 (.localVar t1),
       .ite (.localVar t1) [.assignVar t2 c2M] [],
       .letVar t3 (.localVar t2), .ite (.localVar t3) tM eM]
      (.ifElse (.binary .boolAnd c1C c2C) tC eC) := by
  rcases o1 with ⟨S1, cap1, k1, ft1, rv1⟩; rcases o2 with ⟨S2, cap2, k2, ft2, rv2⟩
  dsimp only at *; subst hrv
  cases ft1 <;> cases ft2 <;> simp only [Bool.not_false, Bool.not_true,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;> subst h <;> dsimp only
  · refine stmtOKAE_ifShortAnd hmd hne12 hf1 hf2 hf3 hs1 hs2 hs3 hC1 hC2 hdt hde h1 h2 (fun hc => by cases hc) (fun hc => by cases hc) ?_ ?_
    · intro _; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1.2⟩
    · intro _; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.2⟩
  · refine stmtOKAE_ifShortAnd hmd hne12 hf1 hf2 hf3 hs1 hs2 hs3 hC1 hC2 hdt hde h1 h2 (fun hc => by cases hc) ?_ ?_ ?_
    · intro _; exact ⟨dscope_clearSA_le _ _, Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk; exact hk.2⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
  · refine stmtOKAE_ifShortAnd hmd hne12 hf1 hf2 hf3 hs1 hs2 hs3 hC1 hC2 hdt hde h1 h2 ?_ (fun hc => by cases hc) ?_ ?_
    · intro _; exact ⟨dscope_clearSA_le _ _, Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_left _ _, fun hk => by simp only [Bool.and_eq_true] at hk; exact hk.1⟩
    · intro hrv1; subst hrv1; exact ⟨(fun _ hs => (by cases hs)), Nat.le_max_right _ _, fun hk => by simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk; exact hk.2⟩
  · exact stmtOKAE_ifShortAnd hmd hne12 hf1 hf2 hf3 hs1 hs2 hs3 hC1 hC2 hdt hde h1 h2
      (fun _ => ⟨DScope.meet_le_left _ _, Nat.le_max_left _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).1⟩)
      (fun _ => ⟨DScope.meet_le_right _ _, Nat.le_max_right _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).2⟩)
      (fun _ => ⟨(DScope.meet_le_left _ _).smallArr, Nat.le_max_left _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).1⟩)
      (fun _ => ⟨(DScope.meet_le_right _ _).smallArr, Nat.le_max_right _ _, fun hk => (Bool.and_eq_true .. |>.mp hk).2⟩)

private theorem notStorageRef_argSrc_cv {d0 d : DenoteState} {s : ArgSrc}
    (h : argSrcNonPtr s = true) : NotStorageRefVal (s.cv d0 d) := by
  cases s with
  | loc l => rcases l with ⟨m, c, bits, fb⟩; cases fb <;> simp [ArgSrc.cv, LocalLink.val, NotStorageRefVal]
  | env w => cases w <;> simp [ArgSrc.cv, EnvW.val, NotStorageRefVal]
  | ptr _ => simp [argSrcNonPtr] at h

private theorem noAlias_calleeFrame {noAlias : List String} {d0 d : DenoteState}
    {G : InternalFunction} {srcs : List ArgSrc}
    (hnp : ∀ s ∈ srcs, argSrcNonPtr s = true) (hG : G.returns = []) :
    NoStorageAliasIn (fun x => noAlias.contains x = true)
      [((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings)] := by
  intro f hf kv hkv _
  simp only [List.mem_singleton] at hf; subst hf
  have hdef : G.returnDefaultBindings = [] := by simp [InternalFunction.returnDefaultBindings, hG]
  rw [hdef, List.append_nil] at hkv; simp only [List.mem_map] at hkv
  obtain ⟨⟨_, s⟩, hmem, rfl⟩ := hkv
  exact notStorageRef_argSrc_cv (hnp s (List.of_mem_zip hmem).2)

private theorem stmtOKAE_captureVoid {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {ts : List String} {ms : List MStmt} {body : CStmt}
    (h : StmtOKAE X A gas ans keepE cap cap' noAlias sv S S' ft false (.callee []) ms body)
    (hd : declsOf body = []) :
    StmtOKAE X A gas ans keepE cap cap' noAlias sv S S' ft false md ms (.captureReturn ts body) := by
  intro d0 d rt hR
  obtain ⟨r, hr, ⟨ho, hE⟩, hXtra⟩ := h d0 d rt hR
  have hdecls : declsOf (.captureReturn ts body) = [] := rfl
  rw [hdecls]; rw [hd] at ho
  cases hx : execStmtList X.oracle X.fields d ms <;> cases r <;>
    rw [hx] at ho hE hXtra <;> simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    exact ⟨_, stmtEvalsA_captureReturn_passthrough hr (fun _ _ h => by cases h), ⟨ho, hE⟩, hXtra⟩
  case «continue».returned => exact absurd ho.1 Bool.false_ne_true
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvalsA_captureReturn_passthrough hr (fun _ _ h => by cases h),
      ⟨ho, fun _ => trivial⟩, fun _ => trivial⟩

private theorem stmtOKAE_callVoid {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ftG : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {md : Mode}
    {g : String} {as : List String} {G : InternalFunction} {srcs : List ArgSrc} {msG : List MStmt}
    (hlk : X.table.lookup? g = some G) (hps : ParamSrcs G.params srcs)
    (hnd : (G.params.map (·.name)).Nodup) (hlen : G.params.length = srcs.length)
    (hlinks : ArgsLinked S as srcs)
    (hfresh : ∀ n ∈ S.mnames, n ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars msG)
    (hnp : ∀ s ∈ srcs, argSrcNonPtr s = true) (hG : G.returns = [])
    (hbody : StmtOKAE X.chk A gas ans keepE cap cap' noAliasC []
      (calleeScope G.params srcs S.fmp S.smallArr S.consts) SG' ftG false (.callee []) msG G.body) :
    StmtOKAE X A gas ans keepE cap cap' noAlias [] S
      { S with fmp := SG'.fmp, smallArr := SG'.smallArr } true false md msG (callStmt [] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR.base.srel hps hnd hlen hlinks
  have hfrEq : frame = (G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings := by
    have := calleeFrame hR.base.srel hps hlinks; rw [hfr, Option.some.injEq] at this; exact this
  have hRGC : SRelEA X.chk A gas cap noAliasC [] (calleeScope G.params srcs S.fmp S.smallArr S.consts)
      d0 d { rt with locals := [frame] } :=
    ⟨⟨hRG.chk, hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
     nofun, hfrEq ▸ noAlias_calleeFrame hnp hG, hR.code256⟩
  obtain ⟨r, hr, ⟨ho, hE⟩, hXtra⟩ := hbody d0 d _ hRGC
  dsimp only [DCtx.chk] at hr ho hE hXtra; rw [declsOf_call]
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;>
    rw [hx] at ho hE hXtra <;> simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    have hSR' := hR.base.srel.restore hx hfresh ho.2.1.storage ho.2.1.env ho.2.1.errors ho.2.1.imm.1
      ho.2.1.logs ho.2.1.cleanBool SG'.fmp ho.2.1.fmp SG'.smallArr ho.2.1.smallArr
    have hic := stmtEvalsA_internalCall_void (by rw [hargs]; rfl) hlk hG hfr hr
    refine ⟨_, stmtEvalsA_captureReturn_passthrough hic (fun _ _ h => by cases h),
      ⟨⟨rfl, hSR', Shape.refl _ _⟩, fun hk => ?_⟩, fun hk => ⟨nofun, hR.naOK, (hXtra hk).2.2⟩⟩
    have hEk := hE hk
    exact ⟨hSR', hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩
  case «continue».returned => exact absurd ho.1 Bool.false_ne_true
  case revertWithData.reverted bytes rt' rd =>
    have hic := stmtEvalsA_internalCall_revert (targets := []) (by rw [hargs]; rfl) hlk hfr hr
    exact ⟨_, stmtEvalsA_captureReturn_passthrough hic (fun _ _ h => by cases h),
      ⟨ho, fun _ => trivial⟩, fun _ => trivial⟩

private theorem chkListE_emptyValueCall {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {p p' ptr r successVar tmpTuple tM vM p0 p0' ptr0 ptr' sv' r' svC svC' tmpC tmpC' tC vC : String}
    {tE vE : MExpr} {mod : Compiler.ECM.ExternalCallModule} {ms msTail : List MStmt} {csTail : List CStmt}
    {lt lv : LocalLink} {tail : LC} {o : SOut}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) (hVF : ValueCallFaithful X.ctx.self ans)
    (hza : matchZeroAllocMStmts? ms = some (p0, p0', ptr0,
      (.ecm mod [tE, vE, .localVar ptr', .literal 0, .literal 0, .literal 0]) :: (.letVar sv' (.localVar r')) :: msTail))
    (hlt : findLocalM S tM = some lt) (hlv : findLocalM S vM = some lv)
    (hcond : (p0 == p && p0' == p' && ptr0 == ptr &&
      !lt.fb32 && decide (lt.bits ≤ 160) && !lv.fb32 && decide (lv.bits ≤ 256) &&
      lt.c == tC && lv.c == vC &&
      MV.read? tE == some tM && MV.read? vE == some vM && ptr' == ptr && sv' == successVar && r' == r &&
      svC == successVar && svC' == successVar && tmpC == tmpTuple && tmpC' == tmpTuple &&
      (mod.byteTransport == some (.yulMemoryValueCall r)) &&
      (mod == Compiler.ECM.YulMemoryValueCall.module r) &&
      p != p' && successVar != tmpTuple && successVar != tC && successVar != vC &&
      decide (cap ≤ 18446744073709551615) && S.fmp.isNone && S.smallArr.isEmpty &&
      S.mnames.all (fun n => n != p && n != p' && n != ptr && n != r && n != successVar) &&
      S.cnames.all (fun n => n != successVar && n != tmpTuple)) = true)
    (htail : chkList st A (S.addLocal ⟨successVar, successVar, 1, false⟩) md tail msTail csTail = some o) :
    StmtListOKAE X Adv0 gas ans false cap cap noAlias sv S o.S o.ft o.rv md ms
      (.varDecl .bool svC none ::
        .varDecl (.tuple [.bool, .bytesCalldata]) tmpC
          (some (.lowLevelCall .call (.var tC) (.newBytes (.word 0)) (.var vC) none false)) ::
        .assignTuple [some (.var svC'), none] (.var tmpC') :: csTail) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none, List.isEmpty_iff, List.all_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hltf⟩, hltb⟩, hlvf⟩, hlvb⟩, rfl⟩, rfl⟩,
    htE⟩, hvE⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hBT⟩, hMod⟩, hneP⟩, hneST⟩, hneSt⟩, hneSv⟩,
    hcap⟩, hfmp⟩, hsa⟩, hFM⟩, hFC⟩ := hcond
  rw [matchZeroAllocMStmts?_eq hza, show zeroAllocMStmts p0 p0' ptr' ++
    (.ecm mod [tE, vE, .localVar ptr', .literal 0, .literal 0, .literal 0] :: .letVar svC' (.localVar r') :: msTail) =
    zeroAllocMStmts p0 p0' ptr' ++ [.ecm mod [tE, vE, .localVar ptr', .literal 0, .literal 0, .literal 0],
       .letVar svC' (.localVar r')] ++ msTail by simp]
  obtain ⟨hltMem, hltM⟩ := findLocalM_mem hlt; obtain ⟨hlvMem, hlvM⟩ := findLocalM_mem hlv
  have hlt' : ⟨tM, lt.c, lt.bits, false⟩ ∈ S.locals := by cases lt; simp_all
  have hlv' : ⟨vM, lv.c, lv.bits, false⟩ ∈ S.locals := by cases lv; simp_all
  have hOK := stmtListOKA_emptyValueCall (gas := gas) (ptr := ptr') htE hvE hBT hMod E.hns E.hCorr hVF E.hEvA E.hTxA hcap hneP
    hneST hneSt hneSv hltb hlvb hlt' hlv'
    (fun n hn => let ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hFM n hn; ⟨h1, h2, h3, h4, h5⟩)
    (fun c hc => hFC c hc) hfmp E.hcb hsa (chkList_sound hX tail htail)
  exact fun d0 d rt hR => let ⟨res, hC, hO⟩ := hOK d0 d rt hR.base; ⟨res, hC, hO, fun h => by cases h⟩

private theorem coerceWordRet_ok {ty : Ty} {bits w : Nat}
    (ht : isWordRetTyB ty bits = true) (hw : w < 2 ^ bits) :
    ty.coerceValue? (.word w) = some (.word w) := by
  cases ty with
  | uint256 =>
      have hle : bits ≤ 256 := of_decide_eq_true ht
      have hlt : w < 2 ^ 256 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hle)
      simp [Ty.coerceValue?, Verity.Core.UINT256_MODULUS, Nat.mod_eq_of_lt hlt]
  | address =>
      have hle : bits ≤ 160 := of_decide_eq_true ht
      have hlt : w < 2 ^ 160 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hle)
      simp [Ty.coerceValue?, Nat.mod_eq_of_lt hlt]
  | bool =>
      have hle : bits ≤ 1 := of_decide_eq_true ht
      have hlt : w < 2 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hle)
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl
  | _ => simp [isWordRetTyB] at ht

private theorem noAlias_calleeFrame_ret1 {noAlias : List String} {d0 d : DenoteState}
    {G : InternalFunction} {srcs : List ArgSrc} {b : BindingDecl} {retBits : Nat}
    (hnp : ∀ s ∈ srcs, argSrcNonPtr s = true) (hG : G.returns = [b])
    (hnb : b.isStorageRef = false) (hwt : isWordRetTyB b.ty retBits = true) :
    NoStorageAliasIn (fun x => noAlias.contains x = true)
      [((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings)] := by
  intro f hf kv hkv _
  simp only [List.mem_singleton] at hf; subst hf
  rcases List.mem_append.mp hkv with hm | hm
  · simp only [List.mem_map] at hm; obtain ⟨⟨_, s⟩, hmem, rfl⟩ := hm
    exact notStorageRef_argSrc_cv (hnp s (List.of_mem_zip hmem).2)
  · simp only [InternalFunction.returnDefaultBindings, hG, List.map_cons, List.map_nil,
      List.mem_singleton] at hm
    rcases b with ⟨bn, bty, bsr⟩; simp only at hnb hwt; subst hnb
    cases bty <;> simp only [isWordRetTyB, Bool.false_eq_true] at hwt
    all_goals (subst hm; simp [BindingDecl.defaultBinding, Ty.defaultValue, NotStorageRefVal])

private theorem frame_assign_mem {f f' : Frame} {t : String} {w : Nat}
    (hfr : Frame.assign? f t (.word w) = some f') :
    ∀ p ∈ f', p = (t, Value.word w) ∨ p ∈ f := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at hfr
  | cons a as ihf =>
      rcases a with ⟨k, v⟩
      simp only [Frame.assign?] at hfr
      split at hfr
      · rename_i heq; subst heq; cases hfr; intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem')
      · cases hfr' : Frame.assign? as t (.word w) with
        | none => rw [hfr'] at hfr; cases hfr
        | some as' =>
            rw [hfr'] at hfr; cases hfr; intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihf hfr' p hmem' with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem noAlias_assignWord {noAlias : List String} {L L' : LocalEnv} {t : String} {w : Nat}
    (hna : NoStorageAliasIn (fun x => noAlias.contains x = true) L)
    (ha : LocalEnv.assign? L t (.word w) = some L') :
    NoStorageAliasIn (fun x => noAlias.contains x = true) L' := by
  induction L generalizing L' with
  | nil => simp [LocalEnv.assign?] at ha
  | cons hd fs ih =>
      simp only [LocalEnv.assign?] at ha
      cases hfr : Frame.assign? hd t (.word w) with
      | some hd' =>
          rw [hfr] at ha; cases ha
          intro g hg kv hkv hx
          rcases List.mem_cons.mp hg with rfl | hmem
          · rcases frame_assign_mem hfr kv hkv with h | h
            · rw [h]; trivial
            · exact hna hd (List.mem_cons_self ..) kv h hx
          · exact hna g (List.mem_cons_of_mem _ hmem) kv hkv hx
      | none =>
          rw [hfr] at ha
          cases hfs : LocalEnv.assign? fs t (.word w) with
          | none => rw [hfs] at ha; cases ha
          | some fs' =>
              rw [hfs] at ha; cases ha
              intro g hg kv hkv hx
              rcases List.mem_cons.mp hg with rfl | hmem
              · exact hna g (List.mem_cons_self ..) kv hkv hx
              · exact ih (fun g' hg' => hna g' (List.mem_cons_of_mem _ hg')) hfs g hmem kv hkv hx

private theorem assignNamedValuesRef_word {rt : Runtime} {t : String} {w0 w : Nat} {L' : LocalEnv}
    (hw0 : rt.lookupLocal? t = some (.word w0)) (hL : LocalEnv.assign? rt.locals t (.word w) = some L') :
    rt.assignNamedValuesRef? [t] [.word w] = some { rt with locals := L' } := by
  simp [Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, hw0, Runtime.assignLocal?, hL,
    Value.coerceLike?, Verity.Core.UINT256_MODULUS]

private theorem stmtOKAE_callRet1 {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {md : Mode}
    {t mret g : String} {retBits : Nat} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt}
    (hlk : X.table.lookup? g = some G) (hps : ParamSrcs G.params srcs)
    (hnd : (G.params.map (·.name)).Nodup) (hlen : G.params.length = srcs.length)
    (hlinks : ArgsLinked S as srcs)
    (hfresh : ∀ n ∈ S.mnames, n ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars msG)
    (hnp : ∀ s ∈ srcs, argSrcNonPtr s = true) (hG : G.returns = [b])
    (hnb : b.isStorageRef = false) (hwt : isWordRetTyB b.ty retBits = true)
    (ht : S.holdsWord t = true)
    (hbody : StmtOKAE X.chk A gas ans keepE cap cap' noAliasC []
      (calleeScope G.params srcs S.fmp S.smallArr S.consts) SG' false true
      (.callee [(.localVar mret, retBits)]) msG G.body) :
    StmtOKAE X A gas ans keepE cap cap' noAlias [] S
      { (S.dropC t).addLocal ⟨mret, t, retBits, false⟩ with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR.base.srel hps hnd hlen hlinks
  have hfrEq : frame = (G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings := by
    have := calleeFrame hR.base.srel hps hlinks; rw [hfr, Option.some.injEq] at this; exact this
  have hRGC : SRelEA X.chk A gas cap noAliasC [] (calleeScope G.params srcs S.fmp S.smallArr S.consts)
      d0 d { rt with locals := [frame] } :=
    ⟨⟨hRG.chk, hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
     nofun, hfrEq ▸ noAlias_calleeFrame_ret1 hnp hG hnb hwt,
     hR.code256⟩
  obtain ⟨r, hr, ⟨ho, hE⟩, hXtra⟩ := hbody d0 d _ hRGC
  dsimp only [DCtx.chk] at hr ho hE hXtra; rw [declsOf_call]
  obtain ⟨w0, hw0⟩ := hR.base.srel.word_of_holds ht
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;>
    rw [hx] at ho hE hXtra <;> simp only [OutRel] at ho <;> try contradiction
  case «continue».normal => exact absurd ho.1 Bool.false_ne_true
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hEv, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [lookupValue d'.bindings mret] := by
      simp only [List.map_cons, List.map_nil] at hws
      rw [denoteEvalExprList_cons, eval_localVar, denoteEvalExprList_nil] at hws
      simp at hws; exact hws.symm
    subst hw; subst hvs
    obtain ⟨L', hL, hx', hlk'⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings mret)) hw0
    have ha := assignNamedValuesRef_word (rt := { rt' with locals := rt.locals }) hw0 hL
    have hic := stmtEvalsA_internalCall_ret1 (by rw [hargs]; rfl) hlk hG hfr hr
      (coerceWordRet_ok hwt hfit.1) ha
    have hR' := hR.base.srel.restore (rt' := rt') hx hfresh hst hEv herr himm hlog hcb none
      (by intro _ h; cases h) SG'.smallArr hsa
    have hSR' := (hR'.assignC (rt := { rt' with locals := rt.locals }) hL hlk').addLocal (l := ⟨mret, t, retBits, false⟩)
      (by simpa [Runtime.lookupLocal?, LocalLink.val] using hx') hfit.1
    refine ⟨_, stmtEvalsA_captureReturn_passthrough hic (fun _ _ h => by cases h),
      ⟨⟨rfl, hSR', Shape.assign hL⟩, fun hk => ?_⟩,
      fun hk => ⟨nofun, noAlias_assignWord hR.naOK hL, hXtra hk⟩⟩
    have hEk := hE hk
    exact ⟨hSR', hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩
  case revertWithData.reverted bytes rt' rd =>
    have hic := stmtEvalsA_internalCall_revert (targets := [t]) (by rw [hargs]; rfl) hlk hfr hr
    exact ⟨_, stmtEvalsA_captureReturn_passthrough hic (fun _ _ h => by cases h),
      ⟨ho, fun _ => trivial⟩, fun _ => trivial⟩

private theorem chkStmtE_callRet1_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String} {S : DScope} {md : Mode}
    {t t' mret g : String} {retBits : Nat} {srcs : List ArgSrc} {args : List CExpr}
    {as : List String} {G : InternalFunction} {b : BindingDecl} {ms : List MStmt}
    {s inner : CStmt} {o1 : OutE}
    (hX : Conforms X st A) (hcr : CV.captureReturn? s = some ([t], inner))
    (hic : CV.internalCall? inner = some ([t'], g, args)) (has : argVars args = some as)
    (hG : st.lk g = some G) (hret : G.returns = [b])
    (hcond : (t == t' && sv.isEmpty && !b.isStorageRef && isWordRetTyB b.ty retBits &&
      S.holdsWord t && !S.mnames.contains mret && srcs.all argSrcNonPtr &&
      callOKAnyB S G as srcs ms) = true)
    (hfrv : (!o1.ft && o1.rv) = true)
    (hb : StmtOKAE X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScope G.params srcs S.fmp S.smallArr S.consts) o1.S o1.ft o1.rv
      (.callee [(.localVar mret, retBits)]) ms G.body) :
    StmtOKAE X Adv0 gas ans o1.keepE cap o1.cap noAlias sv S
      { (S.dropC t).addLocal ⟨mret, t, retBits, false⟩ with fmp := none, smallArr := o1.S.smallArr }
      true false md ms s := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, callOKAnyB,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hcond hfrv
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hnb⟩, hwt⟩, ht⟩, _⟩, hnp⟩, ⟨⟨⟨⟨hw, hnd⟩, hlen⟩, hl⟩, hf⟩⟩ := hcond
  obtain ⟨hft, hrv⟩ := hfrv
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  rw [hft, hrv] at hb
  exact stmtOKAE_callRet1 (hX.lk hG) (paramSrcsB_sound hw) hnd hlen (argsLinkedB_sound hl)
    (fun n hn => not_mem_of_false (asgL_eq _ ▸ (hf n hn))) hnp hret hnb hwt ht hb

private theorem chkStmtE_callVoid_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias noAliasC sv : List String} {S : DScope} {md : Mode}
    {srcs : List ArgSrc} {g : String} {args : List CExpr} {as : List String}
    {G : InternalFunction} {ms : List MStmt} {s inner : CStmt} {o1 : OutE}
    (hX : Conforms X st A) (hcr : CV.captureReturn? s = some ([], inner))
    (hic : CV.internalCall? inner = some ([], g, args)) (has : argVars args = some as)
    (hG : st.lk g = some G)
    (hcond : (sv.isEmpty && G.returns.isEmpty && srcs.all argSrcNonPtr &&
      callOKAnyB S G as srcs ms) = true)
    (hrv : (!o1.rv) = true)
    (hb : StmtOKAE X.chk Adv0 gas ans o1.keepE cap o1.cap noAliasC []
      (calleeScope G.params srcs S.fmp S.smallArr S.consts) o1.S o1.ft o1.rv (.callee []) ms G.body) :
    StmtOKAE X Adv0 gas ans o1.keepE cap o1.cap noAlias sv S
      { S with fmp := o1.S.fmp, smallArr := o1.S.smallArr } true false md ms s := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, callOKAnyB,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hcond hrv
  obtain ⟨⟨⟨rfl, hret⟩, hnp⟩, ⟨⟨⟨⟨hw, hnd⟩, hlen⟩, hl⟩, hf⟩⟩ := hcond
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic, argVars_eq has]
  rw [hrv] at hb
  exact stmtOKAE_callVoid (hX.lk hG) (paramSrcsB_sound hw) hnd hlen (argsLinkedB_sound hl)
    (fun n hn => not_mem_of_false (asgL_eq _ ▸ (hf n hn))) hnp hret hb

private theorem chkStmtE_readPure_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    {c : StC} (h : chkStmtE st A noAlias S cap sv md (.readPure c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1
  split at h; swap; cases h; cases h; simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  rw [← hX.table, ← hX.layout, ← hX.P, ← E.hImmL] at hc
  exact stmtOK_to_readOKAE (chkStmt_sound hX c ho1)
    (fun v hv => not_mem_of_false (asgL_eq _ ▸ hc.1.1 v hv)) (List.all_eq_true.mpr hc.1.2) hc.2

private theorem chkStmtE_readPure2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans)
    {c : StC2} (h : chkStmtE st A noAlias S cap sv md (.readPure2 c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1
  split at h; swap; cases h; cases h; simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  rw [← hX.table, ← hX.layout, ← hX.P, ← E.hImmL] at hc
  exact stmtOK_to_readOKAE (chkStmt2_sound hX ho1)
    (fun v hv => not_mem_of_false (asgL_eq _ ▸ hc.1.1 v hv)) (List.all_eq_true.mpr hc.1.2) hc.2

private theorem chkStmtE_tailPure_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    {c : StC} (h : chkStmtE st A noAlias S cap sv md (.tailPure c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i o1 ho1; cases h
  exact fun d0 d rt hR => let ⟨r, hc, ho⟩ := chkStmt_sound hX c ho1 d0 d rt hR.base.srel
    ⟨r, stmtEvals_to_A ans hc, ⟨ho, fun h => by cases h⟩, fun h => by cases h⟩

private theorem chkStmtE_tailPure2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    {c : StC2} (h : chkStmtE st A noAlias S cap sv md (.tailPure2 c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i o1 ho1; cases h
  exact fun d0 d rt hR => let ⟨r, hc, ho⟩ := chkStmt2_sound hX ho1 d0 d rt hR.base.srel
    ⟨r, stmtEvals_to_A ans hc, ⟨ho, fun h => by cases h⟩, fun h => by cases h⟩

private theorem chkListE_tailPureList_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {cs : List CStmt} {o : OutE} (hX : Conforms X st A)
    {lc : LC} (h : chkListE st A noAlias S cap sv md (.tailPureList lc) ms cs = some o) :
    StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs := by
  unfold chkListE at h; split at h; swap; cases h; rename_i o1 ho1; cases h
  exact fun d0 d rt hR => let ⟨r, hc, ho⟩ := chkList_sound hX lc ho1 d0 d rt hR.base.srel
    ⟨r, stmtListEvals_to_A ans hc, ⟨ho, fun h => by cases h⟩, fun h => by cases h⟩

private theorem chkListE_tailPureList2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {cs : List CStmt} {o : OutE} (hX : Conforms X st A)
    {lc : LC2} (h : chkListE st A noAlias S cap sv md (.tailPureList2 lc) ms cs = some o) :
    StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs := by
  unfold chkListE at h; split at h; swap; cases h; rename_i o1 ho1; cases h
  exact fun d0 d rt hR => let ⟨r, hc, ho⟩ := chkList2_sound hX ho1 d0 d rt hR.base.srel
    ⟨r, stmtListEvals_to_A ans hc, ⟨ho, fun h => by cases h⟩, fun h => by cases h⟩

private theorem stmtOK_to_mutOKAE_ea {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {s : CStmt}
    (hOK : StmtOK X S S' ft rv md ms s)
    (hfrSV : ∀ v ∈ sv, v ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars ms)
    (hmM : mutSafeMStmts X.fields ms = true)
    (hmC : stateEnvSafeCStmtE X.table 24 s = true) :
    StmtOKAE X A gas ans true cap cap [] sv S S' ft rv md ms s := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := stmtOK_to_mutOKAE (A := A) (gas := gas) (cap := cap) (ans := ans) hOK hmM hmC d0 d rt hR.base
  refine ⟨r, hC, hO, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d ms with
  | «continue» d' =>
      cases r with
      | normal rt' =>
          rw [hM] at hO
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact ⟨fun v hv => by
            rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_preserves_unwritten_binding (hfrSV v hv) hM,
                hO.1.2.1.env.this.trans hR.base.srel.env.this.symm]
            exact hR.svOK v hv, (fun _ _ _ _ h => by simp at h), fun a => by rw [hc]; exact hR.code256 a⟩
      | returned _ _ =>
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact fun a => by rw [hc]; exact hR.code256 a
      | _ => trivial
  | _ => trivial

private theorem stmtListOK_to_mutOKAE_ea {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : List CStmt}
    (hOK : StmtListOK X S S' ft rv md ms cs)
    (hfrSV : ∀ v ∈ sv, v ∉ Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.stmtListAssignedVars ms)
    (hmM : mutSafeMStmts X.fields ms = true)
    (hmC : stateEnvSafeCStmtsE X.table 24 cs = true) :
    StmtListOKAE X A gas ans true cap cap [] sv S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := stmtListOK_to_mutOKAE (A := A) (gas := gas) (cap := cap) (ans := ans) hOK hmM hmC d0 d rt hR.base
  refine ⟨r, hC, hO, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d ms with
  | «continue» d' =>
      cases r with
      | normal rt' =>
          rw [hM] at hO
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact ⟨fun v hv => by
            rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_preserves_unwritten_binding (hfrSV v hv) hM,
                hO.1.2.1.env.this.trans hR.base.srel.env.this.symm]
            exact hR.svOK v hv, (fun _ _ _ _ h => by simp at h), fun a => by rw [hc]; exact hR.code256 a⟩
      | returned _ _ =>
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact fun a => by rw [hc]; exact hR.code256 a
      | _ => trivial
  | _ => trivial

private theorem chkStmtE_mutPure_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    {c : StC} (h : chkStmtE st A noAlias S cap sv md (.mutPure c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1
  split at h; swap; cases h; cases h; simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hfr, rfl⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM; rw [← hX.table] at hmC
  exact stmtOK_to_mutOKAE_ea (chkStmt_sound hX c ho1) (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC

private theorem chkStmtE_mutPure2_ok {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {cap : Nat} {md : Mode}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    {c : StC2} (h : chkStmtE st A noAlias S cap sv md (.mutPure2 c) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1
  split at h; swap; cases h; cases h; simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hfr, rfl⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM; rw [← hX.table] at hmC
  exact stmtOK_to_mutOKAE_ea (chkStmt2_sound hX ho1) (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC

private theorem stmtListOK_callSlotPtr_ea {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S : DScope} {md : Mode}
    {slotVar rawVar retVar aliasVar fnName slotFn : String} {K : Nat} {lay : StorageLayout}
    {G Gslot : InternalFunction}
    (hK : K < 2 ^ 256) (hFn : X.table.lookup? fnName = some G) (hSl : X.table.lookup? slotFn = some Gslot)
    (hG : extractSlotPtrHelperFn? G = some (slotFn, lay)) (hGsl : isConstBytes32Fn K Gslot = true)
    (hm1 : slotVar ∉ S.mnames) (hm2 : rawVar ∉ S.mnames)
    (hs1 : slotVar ∉ sv) (hs2 : rawVar ∉ sv)
    (hc1 : retVar ∉ S.cnames) (hc2 : aliasVar ∉ S.cnames) (hne : retVar ≠ aliasVar) :
    let S' : DScope := { S with
      consts := (rawVar, .lit K) :: (slotVar, .lit K) :: S.consts
      ptrs := ⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs }
    StmtListOKAE X A gas ans true cap cap [] sv S S' true false md
      [.letVar slotVar (.literal K), .letVar rawVar (.localVar slotVar)]
      [.storageAlias retVar "__solidcore_uninitialized_storage_return",
       .captureReturn [retVar] (.internalCall [retVar] fnName []),
       .storageAliasFrom aliasVar retVar] := by
  intro S' d0 d rt hR
  have hwn : wordNormalize K = K := Nat.mod_eq_of_lt hK
  have hxm : execStmtList X.oracle X.fields d
      [.letVar slotVar (.literal K), .letVar rawVar (.localVar slotVar)] =
      .continue { d with bindings := bindValue (bindValue d.bindings slotVar K) rawVar K } := by
    simp [execStmtList, execStmt, Denote.evalExpr, hwn]
  have hS' := sRel_callSlotPtr hR.base.srel hK hm1 hm2 hc1 hc2 hne (lay := lay)
  have hsh : Shape (declsOfList [.storageAlias retVar "__solidcore_uninitialized_storage_return",
      .captureReturn [retVar] (.internalCall [retVar] fnName []),
      .storageAliasFrom aliasVar retVar]) rt.locals
      ((rt.declareLocal retVar (.storageSlotRef K lay)).declareLocal aliasVar (.storageSlotRef K lay)).locals := by
    refine ⟨(declareLocal_locals_len (declareLocal_locals_ne_nil _ _ _)).trans (declareLocal_locals_len hR.base.srel.frames),
      fun i x hx hnone => ?_⟩
    cases hl : rt.locals with
    | nil => exact absurd hl hR.base.srel.frames
    | cons f fs =>
        cases i with
        | zero =>
            have hx1 : x ≠ retVar := fun he => hx rfl (by simp [declsOfList, declsOf, he])
            have hx2 : x ≠ aliasVar := fun he => hx rfl (by simp [declsOfList, declsOf, he])
            simp [Runtime.declareLocal, LocalEnv.declare, frameLookup, Frame.lookup?, hl, hx1.symm, hx2.symm] at hnone ⊢
            exact hnone
        | succ j => simpa [Runtime.declareLocal, LocalEnv.declare, frameLookup, hl] using hnone
  refine ⟨_, stmtListEvals_to_A ans (stmtListEvals_callSlotPtr hK hFn hSl hG hGsl), ?_, ?_⟩
  · rw [hxm]
    exact ⟨⟨rfl, hS', hsh⟩, fun _ =>
      ⟨hS', hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩⟩
  · rw [hxm]; intro _
    exact ⟨svOK_bindFresh (svOK_bindFresh hR.svOK hs1) hs2, (fun _ _ _ _ h => by simp at h), hR.code256⟩

private theorem chkListE_callSlotPtr_head {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {slotVar rawVar retVar aliasVar fnName slotFn sv1 sv2 rv1 ret1 ret2 ret3 ret4 al1 fn' sf : String}
    {K k1 : Nat} {lay : StorageLayout} {G Gslot : InternalFunction}
    (hX : Conforms X st A)
    (hc : (sv1 == slotVar && sv2 == slotVar && rv1 == rawVar && k1 == K &&
        ret1 == retVar && ret2 == retVar && ret3 == retVar && ret4 == retVar &&
        al1 == aliasVar && fn' == fnName &&
        decide (K < 2 ^ 256) && noAlias.isEmpty &&
        !S.mnames.contains slotVar && !S.mnames.contains rawVar &&
        !sv.contains slotVar && !sv.contains rawVar &&
        !S.cnames.contains retVar && !S.cnames.contains aliasVar &&
        retVar != aliasVar) = true)
    (hFn : st.table.lookup? fnName = some G) (hSl : st.table.lookup? slotFn = some Gslot)
    (hG : extractSlotPtrHelperFn? G = some (sf, lay))
    (hGsl : (sf == slotFn && isConstBytes32Fn K Gslot) = true) :
    let S' : DScope := { S with
      consts := (rawVar, .lit K) :: (slotVar, .lit K) :: S.consts
      ptrs := ⟨aliasVar, K, lay, none⟩ :: ⟨retVar, K, lay, none⟩ :: S.ptrs }
    StmtListOKAE X Adv0 gas ans true cap cap noAlias sv S S' true false md
      [.letVar sv1 (.literal k1), .letVar rv1 (.localVar sv2)]
      [.storageAlias ret1 "__solidcore_uninitialized_storage_return",
       .captureReturn [ret2] (.internalCall [ret3] fn' []),
       .storageAliasFrom al1 ret4] := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', bne_iff_ne] at hc hGsl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    hK⟩, rfl⟩, hm1⟩, hm2⟩, hs1⟩, hs2⟩, hc1⟩, hc2⟩, hne⟩ := hc
  obtain ⟨rfl, hcb⟩ := hGsl
  rw [← hX.table] at hFn hSl
  exact stmtListOK_callSlotPtr_ea hK hFn hSl hG hcb
    (fun h => by rw [List.contains_iff_mem.mpr h] at hm1; cases hm1)
    (fun h => by rw [List.contains_iff_mem.mpr h] at hm2; cases hm2)
    (fun h => by rw [List.contains_iff_mem.mpr h] at hs1; cases hs1)
    (fun h => by rw [List.contains_iff_mem.mpr h] at hs2; cases hs2)
    (fun h => by rw [List.contains_iff_mem.mpr h] at hc1; cases hc1)
    (fun h => by rw [List.contains_iff_mem.mpr h] at hc2; cases hc2) hne

private theorem isErrorDecl0_sound {ctx : Context} {P : Contract} {errName : String}
    (hErr : ctx.errorDecls = P.errorDecls) (h : isErrorDecl0 P errName = true) :
    ∃ decl, ctx.errorDecl? errName = some decl ∧ decl.fields = [] := by
  unfold isErrorDecl0 at h; split at h; swap; cases h
  rename_i d hd; simp only [List.isEmpty_iff] at h
  exact ⟨d, by unfold Context.errorDecl?; rw [hErr]; exact hd, h⟩

private theorem isCheckInitMStmts_eq {arrName slotVar rawVar t1 t2 errName : String} {K : Nat}
    {ms : List MStmt} (h : isCheckInitMStmts arrName slotVar rawVar t1 t2 errName K ms = true) :
    ms = [.letVar slotVar (.literal K), .letVar rawVar (.localVar slotVar),
      .letVar t1 (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rawVar))) (.literal 255)))),
      .letVar t2 (.logicalNot (.localVar t1)),
      .ite (.localVar t2) [.requireError (.literal 0) errName []] []] := by
  unfold isCheckInitMStmts at h; split at h; swap; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩, _⟩ := h; rfl

private theorem eval_checkInit_model {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {arrName slotVar rawVar t1 t2 errName : String} {K : Nat} {bytes : List UInt8}
    (hK : K < 2 ^ 256) (hraw : RawField X.fields arrName) (hR : SRel X S d0 d rt)
    (hcb : customErrorBytes X.oracle X.errs errName [] = some bytes) :
    let w := rt.state.loadSlot K
    let b := if laneOf w 8 1 = 0 then 0 else 1
    let d4 := { d with bindings := bindValue (bindValue (bindValue (bindValue d.bindings slotVar K) rawVar K) t1 b) t2 (if b = 0 then 1 else 0) }
    execStmtList X.oracle X.fields d
      [.letVar slotVar (.literal K), .letVar rawVar (.localVar slotVar),
       .letVar t1 (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rawVar))) (.literal 255)))),
       .letVar t2 (.logicalNot (.localVar t1)),
       .ite (.localVar t2) [.requireError (.literal 0) errName []] []] =
    if laneOf w 8 1 = 0 then .revertWithData bytes else .continue d4 := by
  intro w b d4
  obtain ⟨f, slot, hf, hty, ht⟩ := hraw
  have hwnK : wordNormalize K = K := Nat.mod_eq_of_lt hK
  have hwn0 : wordNormalize 0 = 0 := by decide
  have hwn1 : wordNormalize 1 = 1 := by decide
  set d2 : DenoteState := { d with bindings := bindValue (bindValue d.bindings slotVar K) rawVar K }
  have h1 : execStmtList X.oracle X.fields d [.letVar slotVar (.literal K), .letVar rawVar (.localVar slotVar)] = .continue d2 := by
    simp [execStmtList, execStmt, Denote.evalExpr, hwnK, d2]
  have hrv : Denote.evalExpr X.oracle X.fields d2 (.localVar rawVar) = some K := by simp [Denote.evalExpr, d2]
  have hsl : Denote.evalExpr X.oracle X.fields d2 (.storageArrayElement arrName (.localVar rawVar)) = some w := by
    rw [eval_rawRead hrv hf hty, readFieldWord_persistent ht hK]; exact congrArg some (hR.storage K hK).symm
  have hwlt : w < 2 ^ 256 := by dsimp only [w]; rw [hR.storage K hK]; exact (d.world.storageWords (.slot K)).isLt
  have hand : Denote.evalExpr X.oracle X.fields d2 (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rawVar))) (.literal 255)) = some (laneOf w 8 1) :=
    eval_packedRead (o := 8) (bytes := 1) hsl hwlt (by omega) (by omega)
  have hnot2 : Denote.evalExpr X.oracle X.fields d2
      (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rawVar))) (.literal 255)))) = some b := by
    rw [eval_logicalNot (eval_logicalNot hand)]
    by_cases hz : laneOf w 8 1 = 0 <;> simp [hz, b, Denote.boolWord]
  have h3 : execStmtList X.oracle X.fields d2
      [.letVar t1 (.logicalNot (.logicalNot (.bitAnd (.shr (.literal 64) (.storageArrayElement arrName (.localVar rawVar))) (.literal 255)))),
       .letVar t2 (.logicalNot (.localVar t1))] = .continue d4 := by
    rw [execStmtList_cons, exec_letVar hnot2]; dsimp only
    rw [execStmtList_singleton, exec_letVar (eval_logicalNot (va := b) (by simp [Denote.evalExpr]))]
    by_cases hz : laneOf w 8 1 = 0 <;> simp [hz, b, d4, d2, Denote.boolWord]
  have h5 : execStmtList X.oracle X.fields d4 [.ite (.localVar t2) [.requireError (.literal 0) errName []] []] =
      if laneOf w 8 1 = 0 then .revertWithData bytes else .continue d4 := by
    by_cases hz : laneOf w 8 1 = 0 <;>
      simp [execStmtList, execStmt, Denote.evalExpr, Denote.evalExprList, d4, b, hz, hwn0, hR.errors, hcb]
  rw [show [_, _, _, _, _] = [_, _] ++ [_, _] ++ [_] from rfl,
    execStmtList_append_continue _ (execStmtList_append_continue _ h1 |>.trans h3)]
  exact h5

private theorem chkStmtE_checkInitializing {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {arrName slotVar rawVar t1 t2 errName fnCheck fnIsInit fnPtr fnSlot : String} {K : Nat}
    {ms : List MStmt} {s : CStmt} {o : OutE} (hX : Conforms X st A)
    (h : chkStmtE st A noAlias S cap sv md (.checkInitializing arrName slotVar rawVar t1 t2 errName fnCheck fnIsInit fnPtr fnSlot K) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  unfold chkStmtE at h; split at h; swap; cases h; rename_i fnC; split at h; swap; cases h; rename_i hcond
  split at h; swap; cases h; rename_i Gchk Gis Gptr Gsl hChk hIs hPtr hSl
  split at h; swap; cases h; rename_i fnIs' err' fnPtr' fnSlot' hGchk hGis hGptr
  split at h; swap; cases h; rename_i hFns; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, bne_iff_ne, List.isEmpty_iff] at hcond hFns
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hK⟩, hrf⟩, hrev⟩, ⟨e, heA, he1, he2⟩⟩, hed⟩, hfr⟩, hfrsv⟩, hms⟩ := hcond
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hGsl⟩ := hFns
  rw [isCheckInitMStmts_eq hms]; rw [← hX.table] at hChk hIs hPtr hSl
  obtain ⟨decl, hdecl, hfields⟩ := isErrorDecl0_sound (hX.reverts hrev) hed
  have hErr : ErrorAgrees X err' [] := by have := hX.errors e heA; rw [← he1, ← he2]; exact this
  obtain ⟨bytes, hcb, hceB⟩ := hErr [] trivial
  have hRaw : RawField X.fields arrName := by
    unfold isRawWriteField at hrf; split at hrf; swap; cases hrf; rename_i f slot hf
    cases hty : f.ty <;> simp [hty] at hrf; rw [← hX.fields] at hf; exact ⟨f, slot, hf, hty, hrf⟩
  intro d0 d rt hR
  have hwlt : rt.state.loadSlot K < 2 ^ 256 := by
    rw [hR.base.srel.storage K hK]; exact (d.world.storageWords (.slot K)).isLt
  have hC := stmtEvals_to_A ans (stmtEvals_checkInitializing hK hwlt hChk hIs hPtr hSl hGchk hGis hGptr hGsl hdecl hfields)
  have hM := eval_checkInit_model (X := X) (slotVar := slotVar) (rawVar := rawVar) (t1 := t1) (t2 := t2) hK hRaw hR.base.srel hcb
  refine ⟨_, hC, ?_, ?_⟩
  · rw [hM]; by_cases hz : laneOf (rt.state.loadSlot K) 8 1 = 0
    · simp only [hz, ↓reduceIte]; exact ⟨by cases md <;> exact hceB, fun _ => trivial⟩
    · simp only [hz, ↓reduceIte]
      have hS' := (((hR.base.srel.bind K (fun hm => (hfr _ hm).1.1.1 rfl)).bind K (fun hm => (hfr _ hm).1.1.2 rfl)).bind
        1 (fun hm => (hfr _ hm).1.2 rfl)).bind (if 1 = 0 then 1 else 0) (fun hm => (hfr _ hm).2 rfl)
      have hE' : SRelE X Adv0 gas cap S d0 _ rt :=
        ⟨hS', hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩
      exact ⟨by cases md <;> exact ⟨rfl, hS', Shape.refl _ _⟩, fun _ => hE'⟩
  · rw [hM]; intro _; by_cases hz : laneOf (rt.state.loadSlot K) 8 1 = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hsv' := svOK_bindFresh (v := if 1 = 0 then 1 else 0) (svOK_bindFresh (v := 1)
        (svOK_bindFresh (v := K) (svOK_bindFresh (v := K) hR.svOK
          (fun hm => (hfrsv _ hm).1.1.1 rfl)) (fun hm => (hfrsv _ hm).1.1.2 rfl))
        (fun hm => (hfrsv _ hm).1.2 rfl)) (fun hm => (hfrsv _ hm).2 rfl)
      exact ⟨hsv', hR.naOK, hR.code256⟩

private theorem chkListE_readPure_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap cap2 : Nat} {ans : Answerer} {keepE2 o1_ft o1_rv ft2 rv2 : Bool}
    {noAlias sv : List String} {S S1 S2 : DScope} {md : Mode} {nM nC : Nat}
    {ms : List MStmt} {cs : List CStmt} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) (hmd : ModeOK md rv2)
    (hc : (sv.all (fun v => !(asgL (ms.take nM)).contains v) && nM ≤ ms.length && nC ≤ cs.length && (ms.take nM).all noStateMutMStmt &&
      (cs.take nC).all (noStateMutCStmtE st.table (st.P.storageFields.map (·.name)) (st.P.immutableFields.map (·.name)) noAlias 24)) = true)
    (h1 : (o1_ft && !o1_rv && S1.fmp.isNone && S1.smallArr.isEmpty) = true)
    (hP : StmtListOK X S S1 o1_ft o1_rv md (ms.take nM) (cs.take nC))
    (hT : StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S1 S2 ft2 rv2 md (ms.drop nM) (cs.drop nC)) :
    StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv2 md ms cs := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc h1
  obtain ⟨⟨⟨⟨hfr, _⟩, _⟩, hmM⟩, hmC⟩ := hc; rw [← hX.table, ← hX.layout, ← hX.P, ← E.hImmL] at hmC
  rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
  have h1s := stmtListOK_to_readOKAE (A := Adv0) (gas := gas) (cap := cap) (ans := ans) hP
    (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) (List.all_eq_true.mpr hmM) (List.all_eq_true.mpr hmC)
  rw [h1.1.1.1, h1.1.1.2] at h1s; exact stmtListOKAE_append hmd h1s hT

private theorem chkListE_mutPure_step {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap cap2 : Nat} {ans : Answerer} {keepE2 o1_ft o1_rv ft2 rv2 : Bool}
    {noAlias sv : List String} {S S1 S2 : DScope} {md : Mode} {nM nC : Nat}
    {ms : List MStmt} {cs : List CStmt} (hX : Conforms X st A) (hmd : ModeOK md rv2)
    (hc : (sv.all (fun v => !(asgL (ms.take nM)).contains v) && noAlias.isEmpty && nM ≤ ms.length && nC ≤ cs.length &&
      mutSafeMStmts st.fields (ms.take nM) && stateEnvSafeCStmtsE st.table 24 (cs.take nC)) = true)
    (h1 : (o1_ft && !o1_rv && S1.fmp.isNone && S1.smallArr.isEmpty) = true)
    (hP : StmtListOK X S S1 o1_ft o1_rv md (ms.take nM) (cs.take nC))
    (hT : StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S1 S2 ft2 rv2 md (ms.drop nM) (cs.drop nC)) :
    StmtListOKAE X Adv0 gas ans keepE2 cap cap2 noAlias sv S S2 ft2 rv2 md ms cs := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at hc h1
  obtain ⟨⟨⟨⟨⟨hfr, rfl⟩, _⟩, _⟩, hmM⟩, hmC⟩ := hc; rw [← hX.fields] at hmM; rw [← hX.table] at hmC
  rw [← List.take_append_drop nM ms, ← List.take_append_drop nC cs]
  have h1s := stmtListOK_to_mutOKAE_ea (A := Adv0) (gas := gas) (cap := cap) (ans := ans) hP
    (fun v hv => not_mem_of_false (asgL_eq _ ▸ hfr v hv)) hmM hmC
  rw [h1.1.1.1, h1.1.1.2] at h1s; exact stmtListOKAE_append hmd h1s hT

private theorem stmtListOKAE_dropC {X : DCtx} {Adv0 : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope} {md : Mode}
    {x : String} {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv (S.filterC [x]) S' ft rv md ms cs) :
    StmtListOKAE X Adv0 gas ans keepE cap cap' noAlias sv S S' ft rv md ms cs :=
  fun d0 d rt hR => h d0 d rt ⟨hR.base.mono (DScope.filterC_le S [x]), hR.svOK, hR.naOK, hR.code256⟩

private theorem chkSafeERC20Args_sound {X : DCtx} {st : DStatic} {A : DAssume} {S : DScope}
    {k : SafeERC20Kind} {argCerts : List ECert} {argMs : List MExpr} {argCs : List CExpr}
    (hX : Conforms X st A) (h : chkSafeERC20Args st A S k argCerts argMs argCs = true) :
    match k, argMs, argCs with
    | .transfer, [dM, vM], [dC, vC] => ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
    | .transferFrom, [fM, dM, vM], [fC, dC, vC] =>
        ExprOK X S [] fM fC 160 true ∧ ExprOK X S [] dM dC 160 true ∧ ExprOK X S [] vM vC 256 true
    | _, _, _ => False := by
  unfold chkSafeERC20Args at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨chkExpr_sound hX _ h.1, chkExpr_sound hX _ h.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨chkExpr_sound hX _ h.1.1, chkExpr_sound hX _ h.1.2, chkExpr_sound hX _ h.2⟩
  · cases h

private theorem chkStmtE_safeERC20 {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S : DScope} {md : Mode}
    {k : SafeERC20Kind} {n : SafeERC20Names} {tCert : ECert} {argCerts : List ECert}
    {fnPub fnImpl retVar : String} {ms : List MStmt} {s : CStmt} {o : OutE}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) (hSE : SafeERC20Env X.ctx ans)
    (h : chkStmtE st A noAlias S cap sv md (.safeERC20 k n tCert argCerts fnPub fnImpl retVar) ms s = some o) :
    StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s := by
  simp only [chkStmtE, chkSafeERC20Stmt] at h
  split at h; swap; cases h; rename_i inner hcr
  split at h; swap; cases h; rename_i fnC tC argCs hic
  split at h; swap; cases h; rename_i k' n' tM argMs hmatch
  split at h; swap; cases h; rename_i hc; cases h
  rw [CV.captureReturn?_eq hcr, CV.internalCall?_eq hic]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none,
    List.isEmpty_iff, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hDist⟩, hRev⟩, ⟨e, heA, heN, heW⟩⟩, hDeclB⟩, hPair⟩,
    hSimp⟩, hPlain⟩, hfmp⟩, hsa⟩, hFrM⟩, hFrSV⟩, hT⟩, hArgsB⟩ := hc
  simp [List.all_eq_true] at hFrM hFrSV
  have hErr : ErrorAgrees X n.errName [160] := heN ▸ heW ▸ hX.errors e heA
  obtain ⟨decl, hdecl, hfields⟩ := isErrorDeclAddr1_sound (hX.reverts hRev) hDeclB
  have hMs := matchSafeERC20MStmts?_exec hmatch
  have hTOK : ExprOK X S [] tM tC 160 true := chkExpr_sound hX tCert hT
  have hArgsOK := chkSafeERC20Args_sound hX hArgsB
  intro d0 d rt hR; rw [hMs X.oracle X.fields d]
  obtain ⟨r, hsc, ho, hex⟩ := stmtOKA_safeERC20 (hX.table ▸ hPair) hDist rfl hErr ⟨decl, hdecl, hfields⟩ hSimp hPlain
    hfmp E.hcb hsa hFrM hSE E.hns E.hCorr E.hEvA E.hTxA hTOK
    (by cases k <;> rcases argMs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
        rcases argCs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> exact hArgsOK)
    d0 d rt hR.base
  refine ⟨r, hsc, ho, fun _ => ?_⟩
  cases hm : execStmtList X.oracle X.fields d (safeERC20MStmts k n tM argMs) <;> cases r <;> simp only [hm] at hex ⊢ <;> try trivial
  · have hSE' := ho.2 rfl; simp only [hm] at hSE'
    have hthis := hSE'.srel.env.this.trans hR.base.srel.env.this.symm
    exact ⟨fun v hv => by rw [hex.1 v (hFrSV v hv), hthis]; exact hR.svOK v hv, by rw [hex.2.1]; exact hR.naOK, hex.2.2⟩
  · simp only [hm] at ho; cases md <;> simp [OutRelE, OutRel] at ho

mutual
theorem chkStmtE_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias : List String}
    (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : StCA) {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {ms : List MStmt} {s : CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkStmtE st A noAlias S cap sv md c ms s = some o →
      StmtOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms s
  | .skip, _, _, _, _, ms, s, _, _, _, _, hh => by
      cases ms <;> cases s <;> try (simp only [chkStmtE] at hh; cases hh)
      exact fun _ _ rt hR => ⟨.normal rt, stmtEvalsA_skip _ _ _ _, ⟨⟨rfl, hR.base.srel, Shape.refl _ _⟩, fun _ => hR.base⟩, fun _ => ⟨hR.svOK, hR.naOK, hR.code256⟩⟩
  | .declNone, _, _, _, _, ms, s, _, _, _, _, h => by
      cases ms <;> cases s <;> try (simp only [chkStmtE] at h; cases h)
      rename_i _ x init; cases init; swap; simp only [chkStmtE] at h; cases h
      simp only [chkStmtE] at h; cases h; exact stmtOKAE_declNone
  | .readPure _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_readPure_ok hX E h
  | .readPure2 _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_readPure2_ok hX E h
  | .mutPure _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_mutPure_ok hX h
  | .mutPure2 _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_mutPure2_ok hX h
  | .tailPure _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_tailPure_ok hX h
  | .tailPure2 _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_tailPure2_ok hX h
  | .extCodeZeroRevert _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_extCode hX h
  | .selfCodeZeroAnd _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_selfCodeZeroAnd hX h
  | .checkInitializing _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, h => chkStmtE_checkInitializing hX h
  | .safeERC20 _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, hSE, _, h => chkStmtE_safeERC20 hX E (hSE rfl) h
  | .block body, _, _, _, _, _, s, _, hVF, hSE, hmd, h => by
      cases s <;> try (simp only [chkStmtE] at h; cases h)
      simp only [chkStmtE] at h; split at h; swap; cases h; rename_i o1 ho1; cases h; exact stmtOKAE_block hmd (chkListE_sound hX E body hVF hSE hmd ho1)
  | .ifElse cond th el, _, _, _, _, ms, s, o, hVF, hSE, hmd, h => by
      cases ms with | nil => simp only [chkStmtE] at h; cases h | cons _ ms' =>
      cases ms' with | cons _ _ => simp only [chkStmtE] at h; cases h | nil =>
      cases s <;> try (simp only [chkStmtE] at h; cases h)
      simp only [chkStmtE] at h; split at h; swap; cases h; rename_i _ _ _ hite; split at h; swap; cases h; rename_i hce; split at h; swap; cases h; rename_i o1 o2 ho1 ho2; split at h; swap; cases h; rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at heq; obtain ⟨⟨hrv, hdt⟩, hde⟩ := heq; rw [MSV.ite?_eq hite]
      have hrvO : o.rv = o1.rv := by cases hft1 : o1.ft <;> cases hft2 : o2.ft <;> simp [hft1, hft2] at h <;> cases h <;> rfl
      exact stmtOKAE_ifElse_join hmd (chkExpr_sound hX cond hce) hdt hde hrv (chkStmtE_sound (gas := gas) hX E th (fun hu => hVF (by simp [StCA.usesValueCall, hu])) (fun hu => hSE (by simp [StCA.usesSafeERC20, hu])) (hrvO ▸ hmd) ho1) (chkStmtE_sound (gas := gas) hX E el (fun hu => hVF (by simp [StCA.usesValueCall, hu])) (fun hu => hSE (by simp [StCA.usesSafeERC20, hu])) (hrv ▸ hrvO ▸ hmd) ho2) h
  | .ifShortAnd t1 t2 t3 c1 c2 th el, _, _, _, _, ms, s, o, hVF, hSE, hmd, h => by
      unfold chkStmtE at h; split at h; swap; cases h; split at h; swap; cases h; rename_i hcond; split at h; swap; cases h; rename_i hce1 hce2; split at h; swap; cases h; rename_i o1 o2 ho1 ho2; split at h; swap; cases h; rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, List.isEmpty_iff] at hcond heq; obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne12⟩, hmf⟩, hsf⟩ := hcond; obtain ⟨⟨hrv, hdt⟩, hde⟩ := heq
      have hrvO : o.rv = o1.rv := by cases hft1 : o1.ft <;> cases hft2 : o2.ft <;> simp [hft1, hft2] at h <;> cases h <;> rfl
      exact stmtOKAE_ifShortAnd_join hmd hne12 (fun n hn => (hmf n hn).1.1) (fun n hn => (hmf n hn).1.2) (fun n hn => (hmf n hn).2) (fun hm => (hsf _ hm).1.1 rfl) (fun hm => (hsf _ hm).1.2 rfl) (fun hm => (hsf _ hm).2 rfl) (chkExpr_sound hX c1 hce1) (chkExpr_sound hX c2 hce2) hdt hde hrv (chkStmtE_sound (gas := gas) hX E th (fun hu => hVF (by simp [StCA.usesValueCall, hu])) (fun hu => hSE (by simp [StCA.usesSafeERC20, hu])) (hrvO ▸ hmd) ho1) (chkStmtE_sound (gas := gas) hX E el (fun hu => hVF (by simp [StCA.usesValueCall, hu])) (fun hu => hSE (by simp [StCA.usesSafeERC20, hu])) (hrv ▸ hrvO ▸ hmd) ho2) h
  | .captureVoid body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStmtE at h; split at h; swap; cases h; rename_i ts inner hcr; split at h; swap; cases h; rename_i hd; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hrv; cases h
      simp only [Bool.not_eq_true', List.isEmpty_iff] at hd hrv; rw [CV.captureReturn?_eq hcr]
      have hb := chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX E body hVF hSE (hrv ▸ modeOK_callee []) ho1; rw [hrv] at hb; exact stmtOKAE_captureVoid hb hd
  | .callVoid _ _ body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStmtE at h; split at h; swap; cases h; rename_i inner hcr; split at h; swap; cases h; rename_i g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hrv; cases h
      have hrv' : o1.rv = false := by simpa using hrv
      exact chkStmtE_callVoid_step (o1 := o1) hX hcr hic has hG hc hrv (chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (hrv' ▸ modeOK_callee []) ho1)
  | .callRet1 mret retBits _ _ body, _, _, _, _, _, _, _, hVF, hSE, _, h => by
      unfold chkStmtE at h; split at h; swap; cases h; rename_i t inner hcr; split at h; swap; cases h; rename_i t' g args hic; split at h; swap; cases h; rename_i as G has hG; split at h; swap; cases h; rename_i b hret; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i hfrv; cases h
      exact chkStmtE_callRet1_step (o1 := o1) hX hcr hic has hG hret hc hfrv (chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX.chk ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, E.hcb⟩ body hVF (fun hu => ⟨(hSE hu).memLim, (hSE hu).ret256, (hSE hu).code256⟩) (modeOK_callee _ _) ho1)

theorem chkListE_sound {X : DCtx} {st : DStatic} {A : DAssume} {Adv0 : Adv}
    {gas : Nat} {ans : Answerer} {noAlias : List String} (hX : Conforms X st A) (E : ExecEnv X Adv0 ans) :
    ∀ (c : LCA) {S : DScope} {cap : Nat} {sv : List String} {md : Mode} {ms : List MStmt} {cs : List CStmt} {o : OutE},
      (c.usesValueCall = true → ValueCallFaithful X.ctx.self ans) →
      (c.usesSafeERC20 = true → SafeERC20Env X.ctx ans) → ModeOK md o.rv →
      chkListE st A noAlias S cap sv md c ms cs = some o →
      StmtListOKAE X Adv0 gas ans o.keepE cap o.cap noAlias sv S o.S o.ft o.rv md ms cs
  | .nil, _, _, _, _, ms, cs, _, _, _, _, hh => by
      cases ms <;> cases cs <;> try (simp only [chkListE] at hh; cases hh)
      exact fun _ _ rt hR => ⟨.normal rt, stmtListEvalsA_nil _ _ _ _, ⟨⟨rfl, hR.base.srel, Shape.refl _ _⟩, fun _ => hR.base⟩, fun _ => ⟨hR.svOK, hR.naOK, hR.code256⟩⟩
  | .cons n hd tl, _, _, _, _, ms, c :: cs', _, hVF, hSE, hmd, h => by
      simp only [chkListE] at h; split at h; swap; cases h; split at h; swap; cases h; rename_i o1 ho1
      have hVF1 := fun (hu : hd.usesValueCall = true) => hVF (by simp [LCA.usesValueCall, hu]); have hVF2 := fun (hu : tl.usesValueCall = true) => hVF (by simp [LCA.usesValueCall, hu])
      have hSE1 := fun (hu : hd.usesSafeERC20 = true) => hSE (by simp [LCA.usesSafeERC20, hu]); have hSE2 := fun (hu : tl.usesSafeERC20 = true) => hSE (by simp [LCA.usesSafeERC20, hu])
      cases tl with
      | nil => cases cs' with
        | nil => dsimp only at h; split at h; swap; cases h; rename_i hlen; simp only [beq_iff_eq] at hlen; cases h; have h1s := chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX E hd hVF1 hSE1 hmd ho1; rw [hlen, List.take_length] at h1s; exact stmtListOKAE_singleton h1s
        | cons _ _ => dsimp only at h; split at h; swap; cases h; rename_i h1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; rw [← List.take_append_drop n ms]; have h1s := chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX E hd hVF1 hSE1 (fun r m lay => hmd r m lay) ho1; rw [h1.1.1, h1.1.2, h1.2] at h1s; exact stmtListOKAE_cons hmd h1s (chkListE_sound hX E .nil hVF2 hSE2 hmd h)
      | _ => dsimp only at h; split at h; swap; cases h; rename_i h1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; rw [← List.take_append_drop n ms]; have h1s := chkStmtE_sound (Adv0 := Adv0) (gas := gas) hX E hd hVF1 hSE1 (fun r m lay => hmd r m lay) ho1; rw [h1.1.1, h1.1.2, h1.2] at h1s; exact stmtListOKAE_cons hmd h1s (chkListE_sound hX E _ hVF2 hSE2 hmd h)
  | .cons _ _ _, _, _, _, _, _, [], _, _, _, _, h => by simp only [chkListE] at h; cases h
  | .readPureList _ _ lc tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; dsimp only at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i h1; exact chkListE_readPure_step hX E hmd hc h1 (chkList_sound hX lc ho1) (chkListE_sound hX E tl hVF hSE hmd h)
  | .readPureList2 _ _ _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; dsimp only at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i h1; exact chkListE_readPure_step hX E hmd hc h1 (chkList2_sound hX ho1) (chkListE_sound hX E tl hVF hSE hmd h)
  | .mutPureList _ _ lc tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; dsimp only at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i h1; exact chkListE_mutPure_step hX hmd hc h1 (chkList_sound hX lc ho1) (chkListE_sound hX E tl hVF hSE hmd h)
  | .mutPureList2 _ _ _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; dsimp only at h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; split at h; swap; cases h; rename_i h1; exact chkListE_mutPure_step hX hmd hc h1 (chkList2_sound hX ho1) (chkListE_sound hX E tl hVF hSE hmd h)
  | .callSlotPtr _ _ _ _ _ _ _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; split at h; swap; cases h; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i _ _ hFn hSl; split at h; swap; cases h; rename_i _ _ hG; split at h; swap; cases h; rename_i hGsl; exact stmtListOKAE_append hmd (ms1 := [_, _]) (cs1 := [_, _, _]) (chkListE_callSlotPtr_head hX hc hFn hSl hG hGsl) (chkListE_sound hX E tl hVF hSE hmd h)
  | .tailPureList _, _, _, _, _, _, _, _, _, _, _, h => chkListE_tailPureList_ok hX h
  | .tailPureList2 _, _, _, _, _, _, _, _, _, _, _, h => chkListE_tailPureList2_ok hX h
  | .mLetAddr _ _ tl, _, _, _, _, _ :: _, _, _, hVF, hSE, hmd, h => by simp only [chkListE] at h; split at h; swap; cases h; rename_i _ _ _ hlv hfl; split at h; swap; cases h; rename_i hc; exact chkListE_mLetAddr_step hlv hfl hc (chkListE_sound hX E tl hVF hSE hmd h)
  | .mLetSelf _ tl, _, _, _, _, _ :: _, _, _, hVF, hSE, hmd, h => by simp only [chkListE] at h; split at h; swap; cases h; rename_i _ _ hlv; split at h; swap; cases h; rename_i hc; exact chkListE_mLetSelf_step hlv hc (chkListE_sound hX E tl hVF hSE hmd h)
  | .mLetWord _ _ tl, _, _, _, _, _ :: _, _, _, hVF, hSE, hmd, h => by simp only [chkListE] at h; split at h; swap; cases h; rename_i _ _ _ hlv hfl; split at h; swap; cases h; rename_i hc; exact chkListE_mLetWord_step hlv hfl hc (chkListE_sound hX E tl hVF hSE hmd h)
  | .mLetAddr _ _ _, _, _, _, _, [], _, _, _, _, _, h | .mLetSelf _ _, _, _, _, _, [], _, _, _, _, _, h | .mLetWord _ _ _, _, _, _, _, [], _, _, _, _, _, h => by simp only [chkListE] at h; cases h
  | .staticUint256 _ _ _ _ _ _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; split at h; swap; cases h; dsimp only at h; split at h; swap; cases h; rename_i hc; exact stmtListOKAE_append hmd (ms1 := [_]) (cs1 := [_, _]) (chkListE_static_head hX E hc) (chkListE_sound hX E tl hVF hSE hmd h)
  | .staticWord _ _ _ _ _ _ _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => by unfold chkListE at h; split at h; swap; cases h; dsimp only at h; split at h; swap; cases h; rename_i hc; exact stmtListOKAE_append hmd (ms1 := [_, _]) (cs1 := [_, _]) (chkListE_staticWord_head hX E hc) (chkListE_sound hX E tl hVF hSE hmd h)
  | .emptyValueCall _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, hVF, _, _, h => by unfold chkListE at h; split at h; swap; cases h; rename_i hza; split at h; swap; cases h; rename_i lt lv hlt hlv; split at h; swap; cases h; rename_i hc; split at h; swap; cases h; rename_i o1 ho1; cases h; exact chkListE_emptyValueCall hX E (hVF rfl) hza hlt hlv hc ho1
  | .dropC _ tl, _, _, _, _, _, _, _, hVF, hSE, hmd, h => stmtListOKAE_dropC (chkListE_sound hX E tl hVF hSE hmd h)
end

/-! ## Entry composition and `directCertE_sound` -/

private theorem noAlias_entry {noAlias : List String} {ctx : Context} {cs : State}
    {ps : List BindingDecl} {ws : List Nat} {rets : List BindingDecl}
    (hrets : rets.all (fun b => !b.isStorageRef) = true) :
    NoStorageAliasIn (fun x => noAlias.contains x = true)
      (entryRuntime ctx cs (bindFrame ps ws ++ rets.map BindingDecl.defaultBinding)).locals := by
  intro f hf kv hkv _; simp only [entryRuntime, List.mem_singleton] at hf; subst hf
  rcases List.mem_append.mp hkv with h1 | h2
  · simp only [bindFrame, List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩; trivial
  · simp only [List.mem_map] at h2; rcases h2 with ⟨b, hb, rfl⟩
    have hns : b.isStorageRef = false := by
      have := (List.all_eq_true.mp hrets) b hb; simp only [Bool.not_eq_true'] at this; exact this
    unfold BindingDecl.defaultBinding; simp only [hns, Bool.false_eq_true, ↓reduceIte]
    cases b.ty <;> simp [Ty.defaultValue, NotStorageRefVal]

private theorem directAgreesE_of_stmtOKAE {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {noAlias : List String} {c : DFnCertE} {cfn : FunctionDef}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {d1 : DenoteState} {ms tail : List MStmt} {o : OutE}
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf c.guards c.fmp) = .continue d1)
    (hAcc : cfn.acceptsValue X.ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hR : SRelEA X A gas 128 noAlias [] { locals := c.params, smallArr := c.assume.smallArraySlots } d1 d1
      (entryRuntime X.ctx cs (bindFrame cfn.params ws ++ cfn.returnDefaultBindings)))
    (hB : StmtOKAE X A gas ans o.keepE 128 o.cap noAlias [] { locals := c.params, smallArr := c.assume.smallArraySlots } o.S c.void false
      (.entry (c.rets.map retSpec)) ms cfn.body)
    (hend : EndOK c.void cfn tail c.rets (c.rets.map retSpec))
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    DirectAgreesE X.oracle X.fields X.errs (prologueOf c.guards c.fmp ++ (ms ++ tail)) X.P X.table cfn
      world bindings ⟨some A, some gas⟩ imm X.ctx cs (ws.map Value.word) ans := by
  obtain ⟨r, hC, ⟨hO, _⟩, _⟩ := hB d1 d1 _ hR
  obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame hC
  obtain ⟨fr, hfr, hres⟩ := final_of_out hO hend hS hev
  refine ⟨fr, ?_, n, fun m hm => ?_⟩
  · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append]; exact hfr
  · rw [hn m hm]; cases hcb : cfn.callBodyResult cs r with
    | returned cs' vs => rw [hcb] at hres; exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
    | reverted cs' rd => rw [hcb] at hres; exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

private theorem body_splitE {c : DFnCertE} {body rest : List MStmt}
    (hp : chkPrologue c.guards c.fmp body = some rest)
    (hv : (!c.void || rest.getLast?.map MSV.isStop == some true) = true) :
    body = prologueOf c.guards c.fmp ++ ((if c.void then rest.dropLast else rest) ++
      (if c.void then [.stop] else [])) := by
  rw [chkPrologue_eq hp]; congr 1
  cases hc : c.void
  · simp
  · simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at hv
    obtain ⟨m, hm, hs⟩ := Option.map_eq_some_iff.mp hv
    simp only [↓reduceIte]; rw [split_last hm, MSV.isStop_eq hs]; simp

private theorem initial_sRelEA {X : DCtx} {A : Adv} {gas : Nat} {c : DFnCertE} {cfn : FunctionDef}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world X.ctx) (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hwr : WorldRel X.ctx.self world (snapshotWorld X.ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt X.ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hpar : paramsOKB c.params cfn.params = true) (hnd : (cfn.params.map (·.name)).Nodup)
    (hretNS : cfn.returns.all (fun b => !b.isStorageRef) = true)
    (hT : X.usesTime = true → TimeAgrees world X.ctx)
    (hImm : ∀ ib ∈ X.imms, ImmAgrees X.ctx cs imm ib.1 ib.2)
    (hcsImm : X.imm0 = cs.immutables) (hev0 : X.ev0 = cs.events) (hcb : X.cleanBoolSlots = false)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s) :
    let d1 : DenoteState := { initState X.errs world bindings ⟨some A, some gas⟩ imm with
      world := (initState X.errs world bindings ⟨some A, some gas⟩ imm).world.writePhysicalMemoryValue 64 128 }
    SRelEA X A gas 128 c.noAlias [] { locals := c.params, smallArr := c.assume.smallArraySlots } d1 d1
      (entryRuntime X.ctx cs (bindFrame cfn.params ws ++ cfn.returnDefaultBindings)) := by
  intro d1
  have hR0 := initial_sRel (X := X) (ls := c.params) (d := d1) (fmp := none) (sa := c.assume.smallArraySlots)
    rfl hS rfl (fun l hl => lookup_bindFrame (rest := cfn.returnDefaultBindings) hpar hArgs hnd l hl)
    ⟨hEnv.sender, hEnv.self, hT⟩ ⟨hcsImm.symm, fun ib hib => by unfold ImmOK; rw [hcsImm]; exact hImm ib hib⟩ rfl hev0
    (hcb := fun h => by rw [hcb] at h; cases h) (hsa := hSA)
  have hFmp1 : (d1.world.memory 64).val = 128 := by rw [writePhysicalMemoryValue_at]; exact wordNormalize_eq_of_lt (by decide)
  exact ⟨⟨hR0, hWF, worldRel_of_eq_storage_code (worldRel_entryRuntime (storageAgrees_begin hS) hWF (worldRel_beginTransaction hwr)) rfl rfl,
    hSeedCode, rfl, rfl, PhysicalMemory.writePhysicalMemoryWord_coherent _ _ _, by rw [hFmp1]; omega⟩,
    nofun, noAlias_entry hretNS, hCode256⟩

/-- **Soundness of the general environment-relative direct checker (`directCertE_sound`).**
    An accepted `DFnCertE` proves `DirectAgreesE` for every caller, storage, argument words, and
    correlated external adversary/answerer pair, with zero per-function unproved obligations. -/
theorem directCertE_sound {st : DStatic} {c : DFnCertE} {body : List MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnE st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot world s := by intro s hs; cases hs)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, false⟩
  unfold chkFnE at hc; split at hc; · cases hc
  rename_i rest hp; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgs, hfmpB⟩, hcb⟩, hv⟩, hchk⟩, hret⟩, hretNS⟩, hvoid⟩, hpar⟩, hnd⟩, hpay⟩, hgd⟩ := hc
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hgc : c.guards with
  | none => simp [hgc] at hgs
  | some gs =>
      set d0 : DenoteState := initState st.errs world bindings ⟨some A, some gas⟩ imm
      have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := d0) (guardsPass_of (hgc ▸ hgd) hArgs hCd)
      have hR1 := initial_sRelEA (X := X) (A := A) (gas := gas) (c := c) (cfn := cfn) hS hWF hEnv hArgs hwr hSeedCode hCode256 hpar hnd hretNS (fun ht => hT ht) hImm rfl rfl rfl hSA
      rw [body_splitE hp hv]; obtain ⟨o, ho, hoo⟩ := Option.map_eq_some_iff.mp hchk; simp only [Prod.mk.injEq] at hoo
      have hB := chkStmtE_sound (Adv0 := A) (gas := gas) hX ⟨hns, hCorr, hEvA, hTxA, hCodeA, hImmL, rfl⟩ c.body hVF hSE (modeOK_entry _ _) ho; rw [hoo.1, hoo.2] at hB
      exact directAgreesE_of_stmtOKAE (by simpa [prologueOf, hgc, hfmpB, d0] using hpro)
        (by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq, X])
        (by simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs]) hR1 hB
        ⟨retsOKB_sound hret, fun h => ⟨by simp [h], by simpa [h] using hvoid⟩, fun h => by simp [h]⟩ hS rfl

end VeritySolidCore.Direct.Bytes
