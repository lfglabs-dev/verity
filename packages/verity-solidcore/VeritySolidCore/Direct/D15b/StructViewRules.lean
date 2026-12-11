import VeritySolidCore.Direct.Entry
import VeritySolidCore.Direct.D15b.BranchRules

/-!
# D15b: Static multi-word scalar-struct / tuple return views (`StructViewRules`)

Proves `DirectAgrees` for external view functions whose SolidCore return type is a static tuple
of `k` `uint256` words (`Ty.tuple (List.replicate k Ty.uint256)`) and whose Verity model returns
those `k` words via `returnValues [e₁, …, eₖ]`.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (stmtListAssignedVars)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Bridge

set_option autoImplicit false

/-- The SolidCore type of a `k`-field static `uint256` tuple. -/
def uintTupleTy (k : Nat) : Ty := Ty.tuple (List.replicate k Ty.uint256)

private theorem coerceTupleValues_u256 : ∀ {k : Nat} {ws : List Word},
    ws.length = k → (∀ w ∈ ws, w < 2 ^ 256) →
    Ty.coerceTupleValues? (List.replicate k Ty.uint256) (ws.map Value.word) =
      some (ws.map Value.word)
  | 0, [], _, _ => rfl
  | k + 1, w :: ws, hlen, hlt => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hw : w < 2 ^ 256 := hlt w (by simp)
    have ih := coerceTupleValues_u256 hlen (fun w' hw' => hlt w' (by simp [hw']))
    simp [List.replicate_succ, Ty.coerceTupleValues?, Ty.coerceValue?, ih]

/-- Coercing a `k`-word tuple at `uintTupleTy k` succeeds identically when every word fits `< 2^256`. -/
theorem coerceValue_uintTuple {k : Nat} {ws : List Word}
    (hlen : ws.length = k) (hlt : ∀ w ∈ ws, w < 2 ^ 256) :
    (uintTupleTy k).coerceValue? (Value.tuple (ws.map Value.word)) =
      some (Value.tuple (ws.map Value.word)) := by
  simp [uintTupleTy, Ty.coerceValue?, coerceTupleValues_u256 hlen hlt]

private theorem listHasDynamicAbi_u256 (k : Nat) :
    ABI.Ty.listHasDynamicAbi (List.replicate k Ty.uint256) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, ABI.Ty.listHasDynamicAbi, ABI.Ty.isDynamicAbi] using ih

/-- `ABI.Ty.isDynamicAbi` is `false` for `uintTupleTy k`. -/
theorem isDynamicAbi_uintTuple (k : Nat) : ABI.Ty.isDynamicAbi (uintTupleTy k) = false := by
  simpa [uintTupleTy, ABI.Ty.isDynamicAbi] using listHasDynamicAbi_u256 k

private theorem listStaticAbiHeadWords_u256 (k : Nat) :
    ABI.Ty.listStaticAbiHeadWords? (List.replicate k Ty.uint256) = some k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, ABI.Ty.listStaticAbiHeadWords?, ABI.Ty.staticAbiHeadWords?, ih, Nat.add_comm]

/-- `abiHeadWords?` of `uintTupleTy k` is `some k`. -/
theorem abiHeadWords_uintTuple (k : Nat) : ABI.Ty.abiHeadWords? (uintTupleTy k) = some k := by
  simp [uintTupleTy, ABI.Ty.abiHeadWords?, ABI.Ty.isDynamicAbi, listHasDynamicAbi_u256,
    ABI.Ty.staticAbiHeadWords?, listStaticAbiHeadWords_u256]

private theorem encodeTupleValues_u256 : ∀ {k : Nat} {ws : List Word},
    ws.length = k → (∀ w ∈ ws, w < 2 ^ 256) →
    ABI.encodeStaticValue?.encodeTupleValues? (List.replicate k Ty.uint256) (ws.map Value.word) =
      some ((ws.flatMap wordBytes).map UInt8.toNat)
  | 0, [], _, _ => rfl
  | k + 1, w :: ws, hlen, hlt => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hw : w < 2 ^ 256 := hlt w (by simp)
    have ih := encodeTupleValues_u256 hlen (fun w' hw' => hlt w' (by simp [hw']))
    simp [List.replicate_succ, ABI.encodeStaticValue?.encodeTupleValues?, ABI.encodeStaticValue?,
      encodeWord_eq_wordBytes hw, ih]

/-- ABI encoding of a `k`-word static `uint256` tuple equals the flat concatenation of `wordBytes`. -/
theorem abiEncode_uintTuple {k : Nat} {ws : List Word}
    (hlen : ws.length = k) (hlt : ∀ w ∈ ws, w < 2 ^ 256) :
    ABI.encodeValues? [uintTupleTy k] [Value.tuple (ws.map Value.word)] =
      some ((ws.flatMap wordBytes).map UInt8.toNat) := by
  have hstat : ABI.encodeStaticValue? (uintTupleTy k) (Value.tuple (ws.map Value.word)) =
      some ((ws.flatMap wordBytes).map UInt8.toNat) := by
    simp [uintTupleTy, ABI.encodeStaticValue?, hlen, listHasDynamicAbi_u256,
      encodeTupleValues_u256 hlen hlt]
  simp [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, abiHeadWords_uintTuple, ABI.encodeValuesAux?,
    isDynamicAbi_uintTuple, hstat]

/-- Default value of `uintTupleTy k` is `Value.tuple (List.replicate k (Value.word 0))`. -/
theorem defaultValue_uintTuple (k : Nat) :
    (uintTupleTy k).defaultValue = Value.tuple (List.replicate k (Value.word 0)) := by
  have h1 : Ty.uint256.defaultValue = Value.word 0 := by simp [Ty.defaultValue]
  simp [uintTupleTy, Ty.defaultValue, List.map_replicate, h1]

/-- `memoryStoredValue` on a word tuple leaves `runtime` and the tuple unchanged. -/
private theorem memoryStoredValue_wordTuple (rt : Runtime) (ws : List Word) :
    rt.memoryStoredValue (Value.tuple (ws.map Value.word)) = (rt, Value.tuple (ws.map Value.word)) := by
  have haux : ∀ (xs : List Word) (r : Runtime),
      r.memoryStoredValues (xs.map Value.word) = (r, xs.map Value.word) := by
    intro xs; induction xs with
    | nil => intro r; rfl
    | cons w ws ih =>
      intro r
      simp [Runtime.memoryStoredValues, Value.isMemoryObject, ih]
  simp [Runtime.memoryStoredValue, haux]

/-- `derefMemoryValueDeep` on a word tuple returns `.ok` of the tuple unchanged. -/
theorem derefDeep_wordTuple (rt : Runtime) (ws : List Word) :
    rt.derefMemoryValueDeep (Value.tuple (ws.map Value.word)) = .ok (Value.tuple (ws.map Value.word)) := by
  have hlist : ∀ (fuel : Nat) (ys : List Word),
      rt.derefMemoryValuesWithFuel (fuel + 1) (ys.map Value.word) = .ok (ys.map Value.word) := by
    intro fuel ys; induction ys with
    | nil => simp [Runtime.derefMemoryValuesWithFuel]
    | cons w ys ih =>
      simp [Runtime.derefMemoryValuesWithFuel, Runtime.derefMemoryValueWithFuel, ih, solidcore_simps]
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hlist, solidcore_simps]

/-- `untagFixedBytes` on a word tuple is the identity. -/
theorem untagFixedBytes_wordTuple (ws : List Word) :
    (Value.tuple (ws.map Value.word)).untagFixedBytes = Value.tuple (ws.map Value.word) := by
  have haux : ∀ (xs : List Word), (xs.map Value.word).map Value.untagFixedBytes = xs.map Value.word := by
    intro xs; induction xs with | nil => rfl | cons w xs ih => simp [Value.untagFixedBytes, ih]
  simp [Value.untagFixedBytes, haux]

/-- `memoryLocalize (uintTupleTy k) r` on a runtime holding `r = defaultValue` updates only `r` and memory. -/
theorem stmtEvals_memoryLocalize_uintTuple {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {k : Nat} {r : String}
    (hr : rt.lookupLocal? r = some ((uintTupleTy k).defaultValue)) :
    ∃ id L', LocalEnv.assign? rt.locals r (Value.memoryRef id) = some L' ∧
      (∀ c, c ≠ r → LocalEnv.lookup? L' c = LocalEnv.lookup? rt.locals c) ∧
      StmtEvals table ctx rt (.memoryLocalize (uintTupleTy k) r)
        (.normal { (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1 with locals := L' }) := by
  have hdef := defaultValue_uintTuple k
  have hrep : List.replicate k (Value.word 0) = (List.replicate k (0 : Word)).map Value.word := by
    simp [List.map_replicate]
  have hcoe : (uintTupleTy k).coerceValue? (Value.tuple (List.replicate k (Value.word 0))) =
      some (Value.tuple (List.replicate k (Value.word 0))) := by
    rw [hrep]
    exact coerceValue_uintTuple (by simp) (fun w hw => by
      have h0 : w = 0 := List.eq_of_mem_replicate hw
      subst h0; decide)
  have hmsv : rt.memoryStoredValue (Value.tuple (List.replicate k (Value.word 0))) =
      (rt, Value.tuple (List.replicate k (Value.word 0))) := by
    rw [hrep]; exact memoryStoredValue_wordTuple rt _
  set alloc := rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))
  have hloc : alloc.1.locals = rt.locals := by simp [alloc, Runtime.allocMemory]
  obtain ⟨id, hid⟩ : ∃ id, alloc.2 = Value.memoryRef id := ⟨rt.nextMemory, by simp [alloc, Runtime.allocMemory]⟩
  obtain ⟨L', hL', _, hlk_o⟩ := localEnv_assign (v := Value.memoryRef id) hr
  refine ⟨id, L', hL', hlk_o, ⟨1, ?_⟩⟩
  rw [Stmt.eval]
  simp [Runtime.localizeMemoryLocal, hr, hdef, hcoe, hmsv, Runtime.assignLocalRaw?, hloc, hid, hL',
    alloc, solidcore_simps]

/-- `memoryVarDecl (uintTupleTy k) x none` declares `x := Value.memoryRef id` without touching storage or other locals. -/
theorem stmtEvals_memoryVarDecl_uintTuple {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {k : Nat} {x : String} :
    let alloc := rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))
    StmtEvals table ctx rt (.memoryVarDecl (uintTupleTy k) x none)
      (.normal (alloc.1.declareLocal x alloc.2)) ∧
    alloc.1.state = rt.state ∧ alloc.1.locals = rt.locals ∧
    alloc.2 = Value.memoryRef rt.nextMemory := by
  have hdef := defaultValue_uintTuple k
  have hrep : List.replicate k (Value.word 0) = (List.replicate k (0 : Word)).map Value.word := by
    simp [List.map_replicate]
  have hcoe : (uintTupleTy k).coerceValue? (uintTupleTy k).defaultValue =
      some (Value.tuple (List.replicate k (Value.word 0))) := by
    rw [hdef, hrep]
    exact coerceValue_uintTuple (by simp) (fun w hw => by
      have h0 : w = 0 := List.eq_of_mem_replicate hw
      subst h0; decide)
  have hmsv : rt.memoryStoredValue (Value.tuple (List.replicate k (Value.word 0))) =
      (rt, Value.tuple (List.replicate k (Value.word 0))) := by
    rw [hrep]; exact memoryStoredValue_wordTuple rt _
  refine ⟨⟨1, ?_⟩, rfl, rfl, rfl⟩
  rw [Stmt.eval]
  simp [Runtime.declareMemoryLocal, hcoe, hmsv, solidcore_simps]

private theorem evalTupleList_vars {ctx : Context} {rt : Runtime} {cs : List String} {ws : List Word}
    (h : List.Forall₂ (fun c w => rt.lookupLocal? c = some (Value.word w)) cs ws) :
    ∀ f, Expr.listEvalFuel (cs.map Expr.var) < f →
      Expr.evalTupleListFuel f ctx rt (cs.map Expr.var) = pure (ws.map Value.word, rt) := by
  induction h with
  | nil =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    rw [Expr.evalTupleListFuel.eq_def]; rfl
  | @cons c w cs ws h1 _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.listEvalFuel] at hf; omega⟩
    rw [List.map_cons, Expr.evalTupleListFuel.eq_def]
    have hg : Expr.listEvalFuel (cs.map Expr.var) < g := by
      simp only [List.map_cons, Expr.listEvalFuel, Expr.orderFuel] at hf ⊢; omega
    have hg0 : 0 < g := by
      have hpos : 0 < Expr.listEvalFuel (cs.map Expr.var) := by
        cases cs <;> simp [Expr.listEvalFuel]
      omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hnm : rt.lookupMemoryRef? c = none := by simp [Runtime.lookupMemoryRef?, h1]
    have hg' : 0 < g' := by
      simp only [List.map_cons, Expr.listEvalFuel, Expr.orderFuel] at hf
      omega
    obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
    have hnsb : rt.lookupStorageBase? c = none := by simp [Runtime.lookupStorageBase?, h1]
    have hmrv : Expr.memoryRefOrValueFuel (g'' + 1 + 1) ctx rt (Expr.var c) =
        pure (none, some (Value.word w), rt) := by
      rw [Expr.memoryRefOrValueFuel.eq_def]
      simp [hnm, Expr.evalFuel.eq_def, h1, hnsb, Runtime.derefMemoryValue, solidcore_simps]
    dsimp only
    rw [hmrv]
    simp only [ih (g'' + 1 + 1) hg, solidcore_simps]
    rfl

/-- Evaluating `Expr.tuple [var c₁, …, var cₖ]` when each `cᵢ` holds `Value.word wᵢ`. -/
theorem exprEvals_tuple_vars {ctx : Context} {rt : Runtime} {cs : List String} {ws : List Word}
    (h : List.Forall₂ (fun c w => rt.lookupLocal? c = some (Value.word w)) cs ws) :
    ExprEvals ctx rt (.tuple (cs.map Expr.var)) (Value.tuple (ws.map Value.word)) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  simp only [evalTupleList_vars h g (by simp only [Expr.orderFuel] at hf; omega), solidcore_simps]

/-- `returnValues [Expr.tuple [var c₁, …, var cₖ]]` returns `[Value.tuple (ws.map Value.word)]`. -/
theorem stmtEvals_return_tuple_vars {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {cs : List String} {ws : List Word}
    (h : List.Forall₂ (fun c w => rt.lookupLocal? c = some (Value.word w)) cs ws) :
    StmtEvals table ctx rt (.returnValues [.tuple (cs.map Expr.var)])
      (.returned rt [Value.tuple (ws.map Value.word)]) := by
  have hret : ExprReturnListEvals ctx rt [.tuple (cs.map Expr.var)] [Value.tuple (ws.map Value.word)] rt := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hf; omega⟩
    rw [Expr.evalReturnListFuel.eq_def]
    simp only [Expr.evalReturnValue, (exprEvals_tuple_vars (ctx := ctx) h).eval,
      Expr.evalReturnListFuel.eq_def, solidcore_simps]
  exact stmtEvals_returnValues hret

/-- `derefMemoryValueDeep` on a `memoryRef id` pointing to a word tuple returns that tuple. -/
theorem derefDeep_memRef_wordTuple {rt : Runtime} {id : Nat} {ws : List Word}
    (hpos : 0 < rt.nextMemory)
    (hlk : rt.loadMemory? id = some (Value.tuple (ws.map Value.word))) :
    rt.derefMemoryValueDeep (Value.memoryRef id) = .ok (Value.tuple (ws.map Value.word)) := by
  obtain ⟨m, hm⟩ : ∃ m, rt.nextMemory = m + 1 := ⟨rt.nextMemory - 1, by omega⟩
  have hlist : ∀ (fuel : Nat) (ys : List Word),
      rt.derefMemoryValuesWithFuel (fuel + 1) (ys.map Value.word) = .ok (ys.map Value.word) := by
    intro fuel ys; induction ys with
    | nil => simp [Runtime.derefMemoryValuesWithFuel]
    | cons w ys ih =>
      simp [Runtime.derefMemoryValuesWithFuel, Runtime.derefMemoryValueWithFuel, ih, solidcore_simps]
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hlk, hm, hlist, solidcore_simps]

/-- `FunctionDef.callBodyResult` for a single static `uintTupleTy k` return value (direct or memoryRef). -/
theorem callBodyResult_uintTuple {cfn : FunctionDef} {b : BindingDecl} {k : Nat}
    {cs : State} {rt : Runtime} {v : Value} {ws : List Word}
    (hret : cfn.returns = [b]) (hty : b.ty = uintTupleTy k)
    (hderef : rt.derefMemoryValueDeep v = .ok (Value.tuple (ws.map Value.word)))
    (hlen : ws.length = k) (hlt : ∀ w ∈ ws, w < 2 ^ 256) :
    cfn.callBodyResult cs (.returned rt [v]) =
      .returned rt.state [Value.tuple (ws.map Value.word)] := by
  have hcoe := coerceValue_uintTuple hlen hlt
  simp [FunctionDef.callBodyResult, FunctionDef.coerceReturnValues, hret, hty,
    coerceReturnBindings, coerceReturnBindings.coerce, hderef, hcoe,
    untagFixedBytes_wordTuple, solidcore_simps]

/-- `ResultAgrees` when Verity returns `ws` and SolidCore returns `[v]` dereferencing to `ws`. -/
theorem resultAgrees_uintTuple {X : DCtx} {cfn : FunctionDef} {b : BindingDecl} {k : Nat}
    {cs : State} {d' : DenoteState} {rt' : Runtime} {v : Value} {ws : List Word}
    (hret : cfn.returns = [b]) (hty : b.ty = uintTupleTy k)
    (hderef : rt'.derefMemoryValueDeep v = .ok (Value.tuple (ws.map Value.word)))
    (hlen : ws.length = k) (hlt : ∀ w ∈ ws, w < 2 ^ 256)
    (hsto : StorageAgrees d'.world rt'.state) (hlog : LogsRel X d' rt') :
    ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs X.ev0
      ⟨true, ws.flatMap wordBytes, d'.world⟩
      (some (cfn.callBodyResult cs (.returned rt' [v]))) := by
  rw [callBodyResult_uintTuple hret hty hderef hlen hlt, hret, List.map_singleton, hty]
  exact ⟨rfl, abiEncode_uintTuple hlen hlt, hsto, hlog⟩

/-- `Stmt.assign (.var h) (.var r)` when both locals hold `memoryRef` aliases `h` to `r`'s id. -/
theorem stmtEvals_assign_memRef {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {h r : String} {idH idR : Nat}
    (hh : rt.lookupLocal? h = some (Value.memoryRef idH))
    (hr : rt.lookupLocal? r = some (Value.memoryRef idR)) :
    ∃ L', LocalEnv.assign? rt.locals h (Value.memoryRef idR) = some L' ∧
      L'.lookup? h = some (Value.memoryRef idR) ∧
      StmtEvals table ctx rt (.assign (.var h) (.var r)) (.normal { rt with locals := L' }) := by
  obtain ⟨L', hL', hlk, _⟩ := localEnv_assign (v := Value.memoryRef idR) hh
  refine ⟨L', hL', hlk, ⟨1, ?_⟩⟩
  rw [Stmt.eval]
  simp [Runtime.lookupMemoryRef?, hh, hr, Runtime.assignLocalRaw?, hL', solidcore_simps]

/-- `Stmt.returnValues [.var h]` when `h` holds `Value.memoryRef id`. -/
theorem stmtEvals_return_memRef {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {h : String} {id : Nat}
    (hh : rt.lookupLocal? h = some (Value.memoryRef id)) :
    StmtEvals table ctx rt (.returnValues [.var h]) (.returned rt [Value.memoryRef id]) := by
  have hret : ExprReturnListEvals ctx rt [.var h] [Value.memoryRef id] rt := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hf; omega⟩
    rw [Expr.evalReturnListFuel.eq_def]
    simp [Expr.evalReturnValue, Runtime.lookupMemoryRef?, hh,
      Expr.evalReturnListFuel.eq_def, solidcore_simps]
  exact stmtEvals_returnValues hret

/-- A SolidCore return value `v` is either a direct word tuple or a `memoryRef` pointing to one. -/
def TupleValAt (rt : Runtime) (v : Value) (ws : List Word) : Prop :=
  v = Value.tuple (ws.map Value.word) ∨
  ∃ id, v = Value.memoryRef id ∧ 0 < rt.nextMemory ∧
    rt.loadMemory? id = some (Value.tuple (ws.map Value.word))

theorem TupleValAt.deref {rt : Runtime} {v : Value} {ws : List Word}
    (h : TupleValAt rt v ws) :
    rt.derefMemoryValueDeep v = .ok (Value.tuple (ws.map Value.word)) := by
  rcases h with rfl | ⟨id, rfl, hpos, hlk⟩
  · exact derefDeep_wordTuple rt ws
  · exact derefDeep_memRef_wordTuple hpos hlk

/-- Statement-list agreement for a `k`-word static `uint256` tuple return. -/
def TupleStmtListOK (X : DCtx) (k : Nat) (S : DScope) (ms : List MStmt) (cs : List CStmt) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt →
    match execStmtList X.oracle X.fields d ms with
    | .revertWithData bytes =>
        ∃ rt' err, StmtListEvals X.table X.ctx rt cs (.reverted rt' err) ∧
          RevertAgrees X.P bytes err
    | .stop d' =>
        d'.observedStop = false ∧
        ∃ ws, d'.observedReturnWords = some ws ∧ ws.length = k ∧ (∀ w ∈ ws, w < 2 ^ 256) ∧
          ∃ rt' v, StmtListEvals X.table X.ctx rt cs (.returned rt' [v]) ∧
            TupleValAt rt' v ws ∧ StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
    | .revert | .return _ _ | .continue _ => False

theorem sle_append_normal {table : FunctionTable} {ctx : Context}
    {rt rt1 : Runtime} {cs₁ cs₂ : List CStmt} {r : Result}
    (h1 : StmtListEvals table ctx rt cs₁ (.normal rt1))
    (h2 : StmtListEvals table ctx rt1 cs₂ r) :
    StmtListEvals table ctx rt (cs₁ ++ cs₂) r := by
  induction cs₁ generalizing rt with
  | nil =>
    obtain ⟨f1, hf1⟩ := h1
    simp [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure] at hf1
    subst hf1; exact h2
  | cons s ss ih =>
    obtain ⟨f, hf⟩ := h1
    simp only [Stmt.evalList, bind, pure] at hf
    cases hs : Stmt.eval f table ctx rt s with
    | request _ _ =>
      rw [hs] at hf; simp [EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure] at hf
    | done res =>
      rw [hs] at hf
      cases res with
      | error e => simp [EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure] at hf
      | ok r1 =>
        simp only [EvmCompiler.Simulation.Interaction.bind] at hf
        cases r1 with
        | normal rt' => exact stmtListEvals_cons_normal ⟨f, hs⟩ (ih ⟨f, hf⟩)
        | reverted _ _ | returned _ _ | broke _ | continued _ | selfdestructed _ =>
          cases hf

theorem sle_append_abrupt {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {cs₁ cs₂ : List CStmt} {r : Result}
    (hab : ∀ rt', r ≠ .normal rt') (h1 : StmtListEvals table ctx rt cs₁ r) :
    StmtListEvals table ctx rt (cs₁ ++ cs₂) r := by
  induction cs₁ generalizing rt with
  | nil =>
    obtain ⟨f1, hf1⟩ := h1
    simp [Stmt.evalList, pure, EvmCompiler.Simulation.Interaction.pure] at hf1
    exact absurd hf1.symm (hab rt)
  | cons s ss ih =>
    obtain ⟨f, hf⟩ := h1
    simp only [Stmt.evalList, bind, pure] at hf
    cases hs : Stmt.eval f table ctx rt s with
    | request _ _ =>
      rw [hs] at hf; simp [EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure] at hf
    | done res =>
      rw [hs] at hf
      cases res with
      | error e => simp [EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure] at hf
      | ok r1 =>
        simp only [EvmCompiler.Simulation.Interaction.bind] at hf
        cases r1 with
        | normal rt' => exact stmtListEvals_cons_normal ⟨f, hs⟩ (ih ⟨f, hf⟩)
        | reverted _ _ | returned _ _ | broke _ | continued _ | selfdestructed _ =>
          cases hf
          exact stmtListEvals_cons_abrupt ⟨f, hs⟩ hab

/-- Prefix a `TupleStmtListOK` with any fallthrough `StmtListOK` (`canRet = false`). -/
theorem tupleStmtListOK_prefix {X : DCtx} {k : Nat} {S S' : DScope}
    {ms₁ ms₂ : List MStmt} {cs₁ cs₂ : List CStmt}
    (h1 : StmtListOK X S S' true false (.callee []) ms₁ cs₁)
    (h2 : TupleStmtListOK X k S' ms₂ cs₂) :
    TupleStmtListOK X k S (ms₁ ++ ms₂) (cs₁ ++ cs₂) := by
  intro d0 d rt hrel
  obtain ⟨r, hsc1, hro⟩ := h1 d0 d rt hrel
  rw [execStmtList_append]
  cases hx1 : execStmtList X.oracle X.fields d ms₁ with
  | revert | «return» _ _ | stop _ =>
    rw [hx1] at hro; cases r <;> simp [OutRel] at hro
  | revertWithData bytes =>
    rw [hx1] at hro; cases r <;> simp [OutRel] at hro
    exact ⟨_, _, sle_append_abrupt (by simp) hsc1, hro⟩
  | «continue» d1 =>
    rw [hx1] at hro; cases r <;> simp [OutRel] at hro
    obtain ⟨hrel1, _⟩ := hro
    dsimp only
    have h2' := h2 d0 d1 _ hrel1
    cases hx2 : execStmtList X.oracle X.fields d1 ms₂ with
    | revert | «return» _ _ | «continue» _ => rw [hx2] at h2'; exact h2'
    | revertWithData bytes =>
      rw [hx2] at h2'; obtain ⟨rt', err, hsc2, hrev⟩ := h2'
      exact ⟨rt', err, sle_append_normal hsc1 hsc2, hrev⟩
    | stop d' =>
      rw [hx2] at h2'; obtain ⟨hns, ws, hrw, hlen, hlt, rt', v, hsc2, htv, hsto, hlog⟩ := h2'
      exact ⟨hns, ws, hrw, hlen, hlt, rt', v,
        sle_append_normal hsc1 hsc2, htv, hsto, hlog⟩

/-- Unwrap a single SolidCore `.block cs` around a `TupleStmtListOK`. -/
theorem tupleStmtListOK_block {X : DCtx} {k : Nat} {S : DScope}
    {ms : List MStmt} {cs : List CStmt}
    (h : TupleStmtListOK X k S ms cs) :
    TupleStmtListOK X k S ms [.block cs] := by
  intro d0 d rt hrel
  have h' := h d0 d rt.pushScope (SRel.pushScope hrel)
  cases hx : execStmtList X.oracle X.fields d ms with
  | revert | «return» _ _ | «continue» _ => rw [hx] at h'; exact h'
  | revertWithData bytes =>
    rw [hx] at h'; obtain ⟨rt', err, hsc, hrev⟩ := h'
    exact ⟨rt'.popScope, err, stmtListEvals_singleton (stmtEvals_block hsc), hrev⟩
  | stop d' =>
    rw [hx] at h'; obtain ⟨hns, ws, hrw, hlen, hlt, rt', v, hsc, htv, hsto, hlog⟩ := h'
    exact ⟨hns, ws, hrw, hlen, hlt, rt'.popScope, v,
      stmtListEvals_singleton (stmtEvals_block hsc), htv, hsto, hlog⟩

private theorem map_wordNormalize_eq {ws : List Nat} (hlt : ∀ w ∈ ws, w < 2 ^ 256) :
    ws.map wordNormalize = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : wordNormalize w = w := by
      have h1 := hlt w (List.mem_cons_self ..)
      exact Nat.mod_eq_of_lt (by simpa [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] using h1)
    simp [hw, ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]

/-- Base case: Verity `returnValues (vs.map .localVar)` vs SolidCore `returnValues [.tuple (cs.map .var)]`. -/
theorem tupleStmtListOK_returnVars {X : DCtx} {k : Nat} {S : DScope} {vs cs : List String}
    (hlenV : vs.length = k)
    (hpair : List.Forall₂
      (fun v c => ∃ lk ∈ S.locals, lk.m = v ∧ lk.c = c ∧ lk.fb32 = false ∧ lk.bits ≤ 256) vs cs) :
    TupleStmtListOK X k S [.returnValues (vs.map .localVar)] [.returnValues [.tuple (cs.map .var)]] := by
  intro d0 d rt hrel
  have hev : ∀ (vs' cs' : List String),
      List.Forall₂
        (fun v c => ∃ lk ∈ S.locals, lk.m = v ∧ lk.c = c ∧ lk.fb32 = false ∧ lk.bits ≤ 256) vs' cs' →
      ∃ ws, Denote.evalExprList X.oracle X.fields d (vs'.map .localVar) = some ws ∧
        ws.length = vs'.length ∧ (∀ w ∈ ws, w < 2 ^ 256) ∧
        List.Forall₂ (fun c w => rt.lookupLocal? c = some (Value.word w)) cs' ws := by
    intro vs' cs' hp; induction hp with
    | nil => exact ⟨[], rfl, rfl, by simp, .nil⟩
    | @cons v c vs' cs' h1 _ ih =>
      obtain ⟨lk, hmem, rfl, rfl, hfb, hbits⟩ := h1
      obtain ⟨hcw, hbd⟩ := hrel.locals lk hmem
      have hlt : lookupValue d.bindings lk.m < 2 ^ 256 :=
        Nat.lt_of_lt_of_le hbd (Nat.pow_le_pow_right (by omega) hbits)
      obtain ⟨ws, hws, hlen, hlt', hfa⟩ := ih
      exact ⟨lookupValue d.bindings lk.m :: ws,
        by simp [Denote.evalExprList, Denote.evalExpr, hws], by simp [hlen],
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [hlt, hlt' x hx],
        .cons (by simp [LocalLink.val, hfb] at hcw; exact hcw) hfa⟩
  obtain ⟨ws, hws, hlenW, hlt, hfa⟩ := hev vs cs hpair
  simp only [execStmtList, execStmt, hws, map_wordNormalize_eq hlt]
  refine ⟨trivial, ws, rfl, hlenW.trans hlenV, hlt, rt, Value.tuple (ws.map Value.word),
    stmtListEvals_singleton (stmtEvals_return_tuple_vars hfa),
    Or.inl rfl, hrel.storage, hrel.logs⟩

end VeritySolidCore.Direct.D15b
