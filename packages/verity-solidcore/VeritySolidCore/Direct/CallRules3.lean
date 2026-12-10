import VeritySolidCore.Direct.PtrRules

/-!
# Direct rule: a callee that falls through with a named word return

`function f(…) returns (uint256 value) { …; value = e; }`: SolidCore binds the named return to
`0` in the callee's frame (`returnDefaultBindings`) and, when the body falls through, collects
it (`collectReturnBindingsRef`). The importer inlines the callee and initialises the model
binding `value := 0` itself. The rule:

* checks the callee body in the scope `calleeScopeN` (the parameters, and the named return
  holding the constant `0`);
* at a fall-through, the scope after the body links the named return to the model binding
  `m`, whose value is SolidCore's returned word (`finish_normal_one`);
* a `return e;` inside the body is the callee mode of `stmtOK_callOne`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- The callee's scope with its named word return `r`, which holds `0` at entry. -/
def calleeScopeN (ps : List BindingDecl) (srcs : List ArgSrc) (r : String) : DScope :=
  (calleeScope ps srcs).addEnv (r, .lit 0)

theorem defaultValue_word {ty : Ty} (h : ty = Ty.uint256 ∨ ty = Ty.address) :
    ty.defaultValue = Value.word 0 := by
  rcases h with rfl | rfl <;> simp [Ty.defaultValue]

theorem call_enterN {d0 d : DenoteState} {rt : Runtime} {g : String} {as : List String}
    {msG : List MStmt} {G : InternalFunction} {b : BindingDecl} {srcs : List ArgSrc}
    (hR : SRel X S d0 d rt)
    (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b]) (hb : b.isStorageRef = false)
    (hw : b.ty = Ty.uint256 ∨ b.ty = Ty.address) (hbn : b.name ∉ G.params.map (·.name)) :
    ∃ frame, Expr.evalRefArgList X.ctx rt (as.map Expr.var) =
        pure (srcs.map (ArgSrc.cv d0 d), rt) ∧
      G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some frame ∧
      SRel X { calleeScopeN G.params srcs b.name with smallArr := S.smallArr } d0 d
        { rt with locals := [frame] } := by
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enter hR hc.params hc.nodup hc.len hc.links
  refine ⟨frame, hargs, hfr, (hRG.mono (calleeScope_le_fmp _ _ _ _ _)).addEnv ?_⟩
  rw [calleeFrame hR hc.params hc.links, Option.some.injEq] at hfr
  subst hfr
  have hnone : Frame.lookup? ((G.params.zip srcs).map fun q =>
      (q.1.name, q.2.cv d0 d)) b.name = none :=
    frame_lookup_map_none (key := fun q : BindingDecl × ArgSrc => q.1.name) fun q hq he =>
      hbn (he ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)
  simp only [Runtime.lookupLocal?, LocalEnv.lookup?, frame_lookup_append_none hnone,
    InternalFunction.returnDefaultBindings, hG, List.map_cons, List.map_nil,
    BindingDecl.defaultBinding, hb, Bool.false_eq_true, ↓reduceIte, Frame.lookup?,
    defaultValue_word hw]
  rfl

/-- Finishing a word-returning callee that falls through: the named return's word. -/
theorem finish_normal_one {G : InternalFunction} {b : BindingDecl} (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) {L L' : LocalEnv} {r : Runtime} {t : String}
    {w0 w : Word} (hl : r.lookupLocal? b.name = some (Value.word w))
    (ht : LocalEnv.lookup? L t = some (Value.word w0))
    (hL : LocalEnv.assign? L t (Value.word w) = some L') :
    internalCallFinish G [t] L (.normal r) = pure (.normal { r with locals := L' }) := by
  have hl' : LocalEnv.lookup? r.locals b.name = some (Value.word w) := hl
  rcases hb with hb | hb <;>
  simp [internalCallFinish, hG, collectReturnBindingsRef, collectReturnBindingsRef.collect, hl',
    derefDeep_word, hb, internalCallAssign, Runtime.assignNamedValuesRef?,
    Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, ht, hL,
    Value.coerceLike?, Ty.coerceValue?, solidcore_simps]

/-- The caller after the call: the target holds the model binding `m`. -/
theorem callNamed_cont {d0 d d' : DenoteState} {rt rt' : Runtime} {t m : String} {bits : Nat}
    {msG : List MStmt} {L' : LocalEnv} (hR : SRel X S d0 d rt)
    (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hst : StorageAgrees d'.world rt'.state) (hE : EnvFixed d0 d') (herr : d'.errors = X.errs)
    (himm : rt'.state.immutables = X.imm0) (hlog : LogsRel X d' rt')
    (hcb : X.cleanBoolSlots = true → CleanBoolSlots d'.world)
    (sa' : List Nat) (hsa : ∀ s ∈ sa', SmallArraySlot d'.world s)
    (hlt : lookupValue d'.bindings m < 2 ^ bits)
    (hL : LocalEnv.assign? rt.locals t (Value.word (lookupValue d'.bindings m)) = some L')
    (hl' : LocalEnv.lookup? L' t = some (Value.word (lookupValue d'.bindings m)))
    (ho' : ∀ c, c ≠ t → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c) :
    SRel X { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with fmp := none, smallArr := sa' } d0 d' { rt' with locals := L' } :=
  ((hR.restore (rt' := rt') hx hfresh hst hE herr himm hlog hcb none (by intro _ h; cases h) sa' hsa).assignC
    (rt := { rt' with locals := rt.locals }) hL ho').addLocal
    (by simpa [Runtime.lookupLocal?, LocalLink.val] using hl') hlt

/-- The named return's link in the scope after the body. -/
def NamedLink (S' : DScope) (r m : String) (bits : Nat) : Prop :=
  ∃ l ∈ S'.locals, l.c = r ∧ l.m = m ∧ l.fb32 = false ∧ l.bits ≤ bits

/-- **A call to a callee with a named word return**, which may fall through. -/
theorem stmtOK_callNamed {md : Mode} {g t m : String} {as : List String} {G : InternalFunction}
    {b : BindingDecl} {srcs : List ArgSrc} {msG : List MStmt} {SG' : DScope} {ftG rvG : Bool}
    {bits : Nat} (hc : CallOK X S g as G srcs msG) (hG : G.returns = [b])
    (hb : b.ty = Ty.uint256 ∨ b.ty = Ty.address) (hsr : b.isStorageRef = false)
    (hbn : b.name ∉ G.params.map (·.name)) (ht : S.holdsWord t = true)
    (hbody : StmtOK X { calleeScopeN G.params srcs b.name with smallArr := S.smallArr } SG' ftG rvG
      (.callee [(.localVar m, bits)]) msG G.body)
    (hlink : NamedLink SG' b.name m bits) :
    StmtOK X S { (S.dropC t).addLocal ⟨m, t, bits, false⟩ with fmp := none, smallArr := SG'.smallArr }
      true false md msG (callStmt [t] g as) := by
  intro d0 d rt hR
  obtain ⟨frame, hargs, hfr, hRG⟩ := call_enterN hR hc hG hsr hb hbn
  obtain ⟨r, hr, ho⟩ := hbody d0 d _ hRG
  rw [← ctx_checked_eq hc.checked] at hr
  rw [declsOf_call]
  obtain ⟨w0, hw0⟩ := hR.word_of_holds ht
  revert ho
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> intro ho <;>
    simp only [OutRel] at ho <;> try contradiction
  case «continue».normal d' rt' =>
    obtain ⟨-, hR', -⟩ := ho
    obtain ⟨l, hl, hlc, hlm, hfb, hlb⟩ := hlink
    have hlk := (hR'.locals l hl).1
    have hlt := pow_mono_lt (hR'.locals l hl).2 hlb
    simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hlk
    rw [hlc, hlm] at hlk; rw [hlm] at hlt
    obtain ⟨L', hL, hx', hlk'⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m)) hw0
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_normal_one hG hb hlk hw0 hL)) nofun, rfl, callNamed_cont hR hx hc.fresh
      hR'.storage hR'.env hR'.errors hR'.imm.1 hR'.logs hR'.cleanBool SG'.smallArr hR'.smallArr
      hlt hL hx' hlk', Shape.assign hL⟩
  case «continue».returned d' rt' vs =>
    obtain ⟨-, ⟨ws, hws, hvs, hfit⟩, hst, hE, herr, himm, hlog, hcb, hsa⟩ := ho
    have hw : ws = [lookupValue d'.bindings m] := by
      simp only [List.map_cons, List.map_nil] at hws
      rw [denoteEvalExprList_cons, eval_localVar, denoteEvalExprList_nil] at hws
      simp at hws
      exact hws.symm
    subst hw; subst hvs
    obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word (lookupValue d'.bindings m)) hw0
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_returned_one hG hb hw0 hL)) nofun, rfl, callNamed_cont hR hx hc.fresh hst hE herr
      himm hlog hcb SG'.smallArr hsa hfit.1 hL hx' hlk, Shape.assign hL⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvals_captureReturn (stmtEvals_internalCall hargs hc.lookup hfr hr
      (finish_reverted _ _ _ _ _)) nofun, ho⟩

end VeritySolidCore.Direct
