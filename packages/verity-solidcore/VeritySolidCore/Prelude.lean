import VeritySolidCore.StmtSim

/-!
# The ERC-7201 getter prelude, on both sides

A function body starts with the getter calls `PreludeCorr` relates (`DESIGN.md` §3.2):

* SolAST (which inlined each getter) runs `declLocal x (storagePtr S) (erc7201Root C)` for
  each getter that was bound to a named pointer, and nothing for getters it inlined into
  a path: `evalStmtList_prelude` (the locals become `sPrelude`).
* SolidCore runs the three-statement call sequence for each getter
  (`stmtListEvals_getterPrelude`): the head frame gains `preludeFrame`.

Freshness of the names (`FnCorr.body`) then gives the pointer relation `PtrRel` and leaves
every parameter lookup unchanged.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (SolcoreExecState)
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value Frame LocalEnv Result FunctionTable)
open VeritySolidCore.Core

/-! ## SolAST -/

/-- SolAST locals after the prelude's pointer declarations. -/
def sPrelude : List PtrBinding → SolcoreExecState → SolcoreExecState
  | [], sx => sx
  | b :: bs, sx => sPrelude bs (match b.sname with
      | some x => sx.setLocal x b.slot
      | none => sx)

theorem sPrelude_frame : ∀ (bs : List PtrBinding) (sx : SolcoreExecState),
    sPrelude bs sx = { sx with locals := (sPrelude bs sx).locals }
  | [], _ => rfl
  | b :: bs, sx => by
      rw [sPrelude, sPrelude_frame bs]
      cases b.sname <;> rfl

theorem evalStmtList_prelude {table : FunctionTable} {bs : List PtrBinding} {ss : List SolStmt}
    {css : List CStmt} {ns : List String} (h : PreludeCorr table bs ss css ns) {fuel : Nat}
    {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ st : SolState, evalStmtList fuel c oracle assumed none st ss =
      .cont { st with exec := sPrelude bs st.exec } := by
  induction h with
  | nil => intro st; rw [evalStmtList_nil]; rfl
  | inlined hs _ _ _ ih => intro st; rw [ih st]; simp [sPrelude, hs]
  | declared hs _ _ _ ih =>
      intro st
      rw [evalStmtList_cons]
      simp only [evalStmt_declLocal, evalExpr_erc7201Root, ExprOutcome.toOne_ok_singleton,
        SolType.clean_storagePtr]
      rw [ih]
      simp [sPrelude, hs]

theorem sPrelude_getLocal_of_not_mem : ∀ (bs : List PtrBinding) (sx : SolcoreExecState)
    (y : String), y ∉ PtrBinding.snames bs → (sPrelude bs sx).getLocal y = sx.getLocal y
  | [], _, _, _ => rfl
  | b :: bs, sx, y, hy => by
      rw [sPrelude, sPrelude_getLocal_of_not_mem bs _ y (fun h => hy (by
        simp only [PtrBinding.snames, List.filterMap_cons] at h ⊢
        cases b.sname <;> simp_all))]
      cases hb : b.sname with
      | none => rfl
      | some x =>
          have hne : y ≠ x := by
            intro he; subst he; apply hy
            simp [PtrBinding.snames, hb]
          simp [SolcoreExecState.getLocal, SolcoreExecState.setLocal, hne]

theorem sPrelude_getLocal_of_mem : ∀ (bs : List PtrBinding) (sx : SolcoreExecState),
    (PtrBinding.snames bs).Nodup → ∀ b ∈ bs, ∀ x, b.sname = some x →
      (sPrelude bs sx).getLocal x = b.slot
  | [], _, _, _, hb, _, _ => by simp at hb
  | b :: bs, sx, hn, b', hb', x, hx => by
      rw [sPrelude]
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · have hnot : x ∉ PtrBinding.snames bs := by
          simp only [PtrBinding.snames, List.filterMap_cons, hx, List.nodup_cons] at hn
          exact hn.1
        rw [sPrelude_getLocal_of_not_mem bs _ x hnot, hx]
        simp [SolcoreExecState.getLocal, SolcoreExecState.setLocal]
      · have hn' : (PtrBinding.snames bs).Nodup := by
          simp only [PtrBinding.snames, List.filterMap_cons] at hn
          cases hbs : b.sname <;> simp only [hbs, List.nodup_cons] at hn
          · exact hn
          · exact hn.2
        exact sPrelude_getLocal_of_mem bs _ hn' b' hb' x hx

/-! ## SolidCore -/

/-- The head frame after the getter calls. -/
def preludeFrame : List PtrBinding → List String → Frame → Frame
  | b :: bs, r :: _ :: ns, f =>
      preludeFrame bs ns ((b.cname, Value.storageSlotRef b.slot.val b.layout) ::
        (r, Value.storageSlotRef b.slot.val b.layout) :: f)
  | _, _, f => f

theorem stmtListEvals_prelude {table : FunctionTable} {bs : List PtrBinding}
    {ss : List SolStmt} {css : List CStmt} {ns : List String} (h : PreludeCorr table bs ss css ns)
    {ctx : Context} {css' : List CStmt} {res : Result} :
    ∀ {rt : Runtime} {f : Frame} {rest : LocalEnv}, rt.locals = f :: rest →
      StmtListEvals table ctx { rt with locals := preludeFrame bs ns f :: rest } css' res →
      StmtListEvals table ctx rt (css ++ css') res := by
  induction h with
  | nil =>
      intro rt f rest hloc hs
      have : { rt with locals := f :: rest } = rt := by cases rt; simp_all
      simpa [preludeFrame, this] using hs
  | inlined _ hg hG _ ih =>
      intro rt f rest hloc hs
      rw [List.append_assoc]
      exact stmtListEvals_getterPrelude hloc hg hG (ih rfl (by simpa [afterGetter,
        preludeFrame] using hs))
  | declared _ hg hG _ ih =>
      intro rt f rest hloc hs
      rw [List.append_assoc]
      exact stmtListEvals_getterPrelude hloc hg hG (ih rfl (by simpa [afterGetter,
        preludeFrame] using hs))

theorem preludeFrame_lookup_not_mem {table : FunctionTable} {bs : List PtrBinding}
    {ss : List SolStmt} {css : List CStmt} {ns : List String} (h : PreludeCorr table bs ss css ns)
    {x : String} (hx : x ∉ ns) :
    ∀ f : Frame, Frame.lookup? (preludeFrame bs ns f) x = Frame.lookup? f x := by
  induction h with
  | nil => intro f; rfl
  | @inlined b g r _ _ _ _ ns _ _ _ _ ih =>
      intro f
      simp only [List.mem_cons, not_or] at hx
      simp [preludeFrame, ih hx.2.2, Frame.lookup?, Ne.symm hx.1, Ne.symm hx.2.1]
  | @declared b _ _ _ g r _ _ _ _ ns _ _ _ _ ih =>
      intro f
      simp only [List.mem_cons, not_or] at hx
      simp [preludeFrame, ih hx.2.2, Frame.lookup?, Ne.symm hx.1, Ne.symm hx.2.1]

theorem preludeFrame_lookup_mem {table : FunctionTable} {bs : List PtrBinding}
    {ss : List SolStmt} {css : List CStmt} {ns : List String} (h : PreludeCorr table bs ss css ns)
    (hn : ns.Nodup) :
    ∀ f : Frame, ∀ b ∈ bs, Frame.lookup? (preludeFrame bs ns f) b.cname =
      some (Value.storageSlotRef b.slot.val b.layout) := by
  induction h with
  | nil => intro f b hb; simp at hb
  | @inlined b g r _ _ _ _ ns _ _ _ hrest ih =>
      intro f b' hb'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      simp only [preludeFrame]
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [preludeFrame_lookup_not_mem hrest hn.2.1]; simp [Frame.lookup?]
      · exact ih hn.2.2 _ b' hb'
  | @declared b _ _ _ g r _ _ _ _ ns _ _ _ hrest ih =>
      intro f b' hb'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      simp only [preludeFrame]
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [preludeFrame_lookup_not_mem hrest hn.2.1]; simp [Frame.lookup?]
      · exact ih hn.2.2 _ b' hb'

end VeritySolidCore.Bridge
