import VeritySolidCore.Direct.Bytes.StaticCallRulesE
import Compiler.Proofs.SolidityImport.SolAST.ExtCall

/-!
# Rule E2: `SolidityStaticCall.uint256Module` (`StaticCallRuleE2`)

Proves `stmtListOKA_staticUint256`, matching a model `SolidityStaticCall.uint256Module r sel k`
`ecm` statement against SolidCore's 2-statement hoist+call pair:
`[Stmt.varDecl .uint256 hoistVar none, Stmt.tryExternalCall .staticcall ...]`
under `EnvCorr`, `AdversaryPreservesEvents`, and `AdversaryPreservesTxEnv`, preserving `SRelE`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld CallResponse)

set_option autoImplicit false

/-- An external call never alters the transaction-constant block header fields. -/
def AdversaryPreservesTxEnv (A : Adv) : Prop :=
  ∀ req w, A.accepts req w = true → (A.respond req w).succeeded = true →
    let w' := (A.respond req w).commit w
    w'.txOrigin = w.txOrigin ∧ w'.chainId = w.chainId ∧ w'.blockNumber = w.blockNumber ∧
    w'.baseFee = w.baseFee ∧ w'.gasPrice = w.gasPrice

/-! ## Helper 1: hoisted `uintCleanup` assignment inside `tryExternalCall` -/

private theorem hoistAssign_eval {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {st' : State} {ev : ExternalInteraction} {hoistVar extVar : String} {w : Nat}
    (hne : hoistVar ≠ extVar) (hw : w < 2 ^ 256) (hfr : rt.locals ≠ []) :
    let rt0 := rt.declareLocal hoistVar (.word 0)
    let rt1 := ({ rt0 with state := st' }.recordExternalInteraction ev)
    let rt2 := rt1.withFrame [(extVar, .word w)]
    let rtOut := ({ rt.declareLocal hoistVar (.word w) with state := st' }.recordExternalInteraction ev)
    StmtEvals table ctx rt2
      (Stmt.assign (.var hoistVar) (Expr.castOp .uintCleanup 256 (.var extVar)))
      (.normal (rtOut.withFrame [(extVar, .word w)])) := by
  intro rt0 rt1 rt2 rtOut
  cases hloc : rt.locals with
  | nil => exact absurd hloc hfr
  | cons f fs =>
    have hne' : extVar ≠ hoistVar := hne.symm
    have hext : rt2.lookupLocal? extVar = some (.word w) := by
      simp [rt2, Runtime.withFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]
    have hhoist : rt2.lookupLocal? hoistVar = some (.word 0) := by
      simp [rt2, rt1, rt0, Runtime.withFrame, Runtime.recordExternalInteraction,
        Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.declare,
        Frame.lookup?, hloc, hne']
    have hass : LocalEnv.assign? rt2.locals hoistVar (.word w) =
        some ((rtOut.withFrame [(extVar, .word w)]).locals) := by
      simp [rt2, rt1, rt0, rtOut, Runtime.withFrame, Runtime.recordExternalInteraction,
        Runtime.declareLocal, LocalEnv.assign?, LocalEnv.declare, Frame.assign?, hloc, hne']
    have hwR : (ResolvedLValue.local hoistVar).write ctx rt2 (.word w) =
        .ok (rtOut.withFrame [(extVar, .word w)]) := by
      have h := write_local_word (ctx := ctx) (rt := rt2) (x := hoistVar) (w₀ := 0) (w := w)
        hhoist hass
      simpa [rt2, rt1, rt0, rtOut, Runtime.withFrame, Runtime.recordExternalInteraction,
        Runtime.declareLocal, hloc] using h
    exact stmtEvals_assign (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (by simp [LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?, hhoist])
      (exprEvals_uintCleanup (exprEvals_var_word hext) (uintCleanup_word_of_lt (by decide) (by decide) hw))
      (resolve_var (by simp [Runtime.lookupStorageBase?, hhoist]) hhoist) hwR

/-! ## Helper 2: post-call `SRelE` on `staticUint256` success -/

private theorem copyPhysicalMemory_coherent (w : Verity.ContractState)
    (src : Nat → DenoteMemory.Byte) (dst srcOff len : Nat) :
    Compiler.CompilationModel.PhysicalMemory.Coherent (w.copyPhysicalMemory src dst srcOff len) := by
  intro o; rfl

private theorem copyPhysicalMemory_mem64 {w : Verity.ContractState}
    {src : Nat → DenoteMemory.Byte} {p : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w) (hp : 96 ≤ p) :
    (w.copyPhysicalMemory src p 0 32).memory 64 = w.memory 64 := by
  have hbyte : ∀ i : Fin 32,
      (w.copyPhysicalMemory src p 0 32).byteMemory.readWord 64 i = w.byteMemory.readWord 64 i := by
    intro i
    change (w.byteMemory.copyFrom src p 0 32).readByte (64 + i.val) = w.byteMemory.readByte (64 + i.val)
    exact Compiler.Proofs.SolidityImport.SolAST.ExtCall.readByte_copyFrom_outside _ _ _ _ _ (by have := i.isLt; omega)
  rw [hcoh 64]
  change DenoteMemory.wordValue ((w.copyPhysicalMemory src p 0 32).byteMemory.readWord 64) =
    DenoteMemory.wordValue (w.byteMemory.readWord 64)
  exact congrArg DenoteMemory.wordValue (funext hbyte)

private theorem lookup_declare_eq (rt : Runtime) (x : String) (v : Value) (hfr : rt.locals ≠ []) :
    (rt.declareLocal x v).lookupLocal? x = some v := by
  cases h : rt.locals with
  | nil => exact absurd h hfr
  | cons f fs => simp [Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, h]

theorem abiWordAt_lt (data : List UInt8) : (abiWordAt data 0).val < 2 ^ 256 :=
  (abiWordAt data 0).isLt

private theorem postStatic_env {A : Adv} {d0 d d' : DenoteState} {W : Verity.ContractState}
    {req : ByteExternalCall.Request} {p sel bump : Nat} {vals : List Nat}
    (hEnv : EnvFixed d0 d) (hW : W = preparedWorld d.world p sel bump vals)
    (hfk : FrameKept W ((A.respond req W).commit W)) (hTxA : AdversaryPreservesTxEnv A)
    (hAcc : A.accepts req W = true) (hS : (A.respond req W).succeeded = true)
    (hSame : d'.world.sender = ((A.respond req W).commit W).sender ∧
      d'.world.thisAddress = ((A.respond req W).commit W).thisAddress ∧
      d'.world.txOrigin = ((A.respond req W).commit W).txOrigin ∧
      d'.world.chainId = ((A.respond req W).commit W).chainId ∧
      d'.world.msgValue = ((A.respond req W).commit W).msgValue ∧
      d'.world.blockTimestamp = ((A.respond req W).commit W).blockTimestamp ∧
      d'.world.blockNumber = ((A.respond req W).commit W).blockNumber ∧
      d'.world.baseFee = ((A.respond req W).commit W).baseFee ∧
      d'.world.gasPrice = ((A.respond req W).commit W).gasPrice ∧
      d'.immutable = d.immutable) :
    EnvFixed d0 d' := by
  obtain ⟨mW, hmW⟩ := preparedWorld_eq_install d.world p sel bump vals
  obtain ⟨htx, hch, hbn, hbf, hgp⟩ := hTxA req W hAcc hS
  have hWe : W.sender = d.world.sender ∧ W.thisAddress = d.world.thisAddress ∧
      W.txOrigin = d.world.txOrigin ∧ W.chainId = d.world.chainId ∧ W.msgValue = d.world.msgValue ∧
      W.blockTimestamp = d.world.blockTimestamp ∧ W.blockNumber = d.world.blockNumber ∧
      W.baseFee = d.world.baseFee ∧ W.gasPrice = d.world.gasPrice := by
    rw [hW, hmW]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨by rw [hSame.1, hfk.env.1, hWe.1]; exact hEnv.sender,
    by rw [hSame.2.1, hfk.env.2.1, hWe.2.1]; exact hEnv.this,
    by rw [hSame.2.2.1, htx, hWe.2.2.1]; exact hEnv.origin,
    by rw [hSame.2.2.2.1, hch, hWe.2.2.2.1]; exact hEnv.chain,
    by rw [hSame.2.2.2.2.1, hfk.env.2.2.1, hWe.2.2.2.2.1]; exact hEnv.value,
    by rw [hSame.2.2.2.2.2.1, hfk.env.2.2.2, hWe.2.2.2.2.2.1]; exact hEnv.ts,
    by rw [hSame.2.2.2.2.2.2.1, hbn, hWe.2.2.2.2.2.2.1]; exact hEnv.bn,
    by rw [hSame.2.2.2.2.2.2.2.1, hbf, hWe.2.2.2.2.2.2.2.1]; exact hEnv.base,
    by rw [hSame.2.2.2.2.2.2.2.2.1, hgp, hWe.2.2.2.2.2.2.2.2]; exact hEnv.gas,
    by rw [hSame.2.2.2.2.2.2.2.2.2]; exact hEnv.imm⟩

theorem postStatic_sRelE {X : DCtx} {A : Adv} {gas cap bump : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} {r hoistVar : String} {sel : Nat}
    {vals : List Nat} {W : Verity.ContractState} {req : ByteExternalCall.Request}
    {cr : CallResponse} {ev : ExternalInteraction}
    (hR : SRelE X A gas cap S d0 d rt) (hW : W = preparedWorld d.world (d.world.memory 64).val sel bump vals)
    (hbLo : 96 ≤ bump) (hbCap : bump ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32) (hbHi : bump < 2 ^ 256)
    (hS : (A.respond req W).succeeded = true) (hwr' : WorldRel X.ctx.self ((A.respond req W).commit W) cr.postWorld)
    (hfk : FrameKept W ((A.respond req W).commit W)) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hAcc : A.accepts req W = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hLen32 : 32 ≤ (A.respond req W).returndata.length) (hfmpNone : S.fmp = none)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    let p := (d.world.memory 64).val
    let obs := ByteExternalCall.execute A req W
    let world := obs.world.copyPhysicalMemory (Denote.rawPhysicalByte obs.returndata) p 0 32
    let d' : DenoteState := { d with
      world := { world with rawReturndata := some obs.returndata },
      bindings := bindValue (bindValue d.bindings r 0) r (world.memory p).val,
      byteCallAccesses := d.byteCallAccesses ++ obs.touched }
    let rt' := ({ rt.declareLocal hoistVar (.word (abiWordAt obs.returndata 0).val) with
      state := adoptWorld cr.postWorld X.ctx rt.state }.recordExternalInteraction ev)
    SRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) (S.addLocal ⟨r, hoistVar, 256, false⟩) d0 d' rt' := by
  intro p obs world d' rt'
  obtain ⟨mW, hmW⟩ := preparedWorld_eq_install d.world p sel bump vals; have ⟨hSA', hWF'⟩ := storageAgrees_and_wf_adoptWorld (cs := rt.state) hwr'
  have hword : (world.memory p).val = (abiWordAt obs.returndata 0).val := copied_word_eq_abiWordAt obs.world obs.returndata p hLen32
  have hDecl := ((hR.srel.bind 0 (fun hm => (hrFresh r hm) rfl)).bind (world.memory p).val (fun hm => (hrFresh r hm) rfl)).declare (.word (abiWordAt obs.returndata 0).val) hcFresh
  have hlkEq : ∀ x, rt'.lookupLocal? x = (rt.declareLocal hoistVar (.word (abiWordAt obs.returndata 0).val)).lookupLocal? x := fun _ => rfl
  have hObsW : obs.world = (A.respond req W).commit W := by simp [obs, ByteExternalCall.execute, hS]
  have hSRel' : SRel X (S.addLocal ⟨r, hoistVar, 256, false⟩) d0 d' rt' :=
    ⟨fun s hs => by change _ = (obs.world.storageWords (.slot s)).val; rw [hObsW]; exact hSA' s hs,
     fun l hl => by
       rcases List.mem_cons.mp hl with rfl | hl'
       · exact ⟨by simp only [LocalLink.val, Bool.false_eq_true, ↓reduceIte, d', lookupValue_bindValue_eq, hword, hlkEq]; exact lookup_declare_eq _ _ _ hR.srel.frames,
                by simp only [d', lookupValue_bindValue_eq, hword]; exact abiWordAt_lt _⟩
       · simpa only [d', hlkEq] using hDecl.locals l hl',
     fun pt hpt => by have hs : pt.slotAt d' = pt.slotAt { d with bindings := bindValue (bindValue d.bindings r 0) r (world.memory p).val } := by cases pt; rfl
                      simpa only [hs, hlkEq] using hDecl.ptrs pt hpt,
     fun cn hcn => by simpa only [d'] using hDecl.consts cn hcn, fun e he => by simpa only [hlkEq] using hDecl.envs e he,
     postStatic_env hR.srel.env hW hfk hTxA hAcc hS (by rw [← hObsW]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
     hR.srel.ctxEnv, hR.srel.errors, hDecl.frames, fun c hc => hDecl.refs c hc, fun x hx => hDecl.fb x hx,
     by simpa [rt', Runtime.recordExternalInteraction, adoptWorld] using hR.srel.imm,
     hR.srel.logs.congr (by change obs.world.events = _; rw [hObsW, hEvA req W hS, hW, hmW]; rfl) rfl,
     (fun _ h => by simp [DScope.addLocal, hfmpNone] at h), (fun h => by rw [hcb] at h; cases h), (fun _ h => by simp [DScope.addLocal, hsa] at h)⟩
  refine ⟨hSRel', hWF', ?_, fun henv => by simp [rt', Runtime.recordExternalInteraction, adoptWorld] at henv,
    hR.adv, hR.gasEq, fun o => copyPhysicalMemory_coherent obs.world _ p 0 32 o, ?_⟩
  · change WorldRel X.ctx.self _ cr.postWorld
    exact worldRel_of_eq_storage_code hwr' (by change obs.world.storageWords = _; rw [hObsW]) (by change obs.world.accountWorld = _; rw [hObsW])
  · have hcohC : Compiler.CompilationModel.PhysicalMemory.Coherent obs.world := fun o => by rw [hObsW, hfk.memory, hfk.byteMemory, hW]; exact preparedWorld_coherent d.world p sel bump vals o
    have hm64 : (d'.world.memory 64).val = bump := by change (world.memory 64).val = bump; rw [copyPhysicalMemory_mem64 hcohC hR.fmp.1, hObsW, hfk.memory, hW]; exact preparedWorld_mem64 d.world p sel bump vals hbHi
    exact ⟨hm64 ▸ hbLo, hm64 ▸ hbCap⟩

/-! ## Helper 3: 3-way dispatch on `(A.respond req W).succeeded` and `returndata.length` -/

theorem evalExprList_length {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} :
    ∀ {es : List MExpr} {vs : List Nat},
      Denote.evalExprList oracle fields d es = some vs → es.length = vs.length
  | [], [], _ => rfl
  | e :: es, v :: vs, h => by
      simp only [Denote.evalExprList, bind, Option.bind, pure] at h
      cases h1 : Denote.evalExpr oracle fields d e with
      | none => rw [h1] at h; cases h
      | some x =>
        rw [h1] at h
        cases h2 : Denote.evalExprList oracle fields d es with
        | none => rw [h2] at h; cases h
        | some xs =>
          rw [h2] at h; cases h
          exact congrArg Nat.succ (evalExprList_length h2)
  | [], _ :: _, h => by simp [Denote.evalExprList] at h
  | e :: es, [], h => by
      simp only [Denote.evalExprList, bind, Option.bind, pure] at h
      cases h1 : Denote.evalExpr oracle fields d e with
      | none => rw [h1] at h; cases h
      | some x =>
        rw [h1] at h
        cases h2 : Denote.evalExprList oracle fields d es with
        | none => rw [h2] at h; cases h
        | some xs => rw [h2] at h; cases h

theorem cd_asBytes (sel : Nat) (vals : List Nat) :
    (Value.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32)).asBytes? = some (wordToBytesBE 4 sel ++ vals.flatMap w32) := by
  have hnb : ∀ n v, (wordToBytesBE n v).map normByte = wordToBytesBE n v := fun n v => by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < n := by simp [length_wordToBytesBE] at h2; exact h2
    simp only [List.getElem_map, wordToBytesBE_getElem n v i hi, normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_mod]
  have hfm : ∀ vs : List Nat, (vs.flatMap w32).map normByte = vs.flatMap w32 := fun vs => by
    induction vs with | nil => rfl | cons v vs ih => simp [List.flatMap_cons, List.map_append, w32, SolidCore.Solidity.Source.wordBytes, hnb, ih]
  simp [Value.asBytes?, List.map_append, hnb, hfm]

theorem revert_rawBytes_agrees {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 : DenoteState} {ds : List String} {ft rv : Bool} {md : Mode} {rt rt' : Runtime}
    {cr : CallResponse} {raw : List UInt8}
    (hOutEq : (byteArrayToBytes cr.returnData).map normByte = raw.map UInt8.toNat) :
    OutRelE X A gas cap true S d0 ds ft rv md rt (.revertWithData raw)
      (.reverted rt' (.fromRawBytes ((byteArrayToBytes cr.returnData).map normByte))) := by
  refine ⟨?_, fun _ => trivial⟩
  simp only [OutRel, RevertAgrees, VeritySolidCore.Bridge.RevertRel]; rw [hOutEq]
  have huntag : (RevertData.fromRawBytes (raw.map UInt8.toNat)).untagFixedBytes = RevertData.fromRawBytes (raw.map UInt8.toNat) := by
    unfold RevertData.fromRawBytes; split_ifs <;> rfl
  rw [huntag, encodeRevertData_fromRawBytes]; congr 1; rw [List.map_map]
  conv_rhs => rw [← List.map_id (raw.map UInt8.toNat), List.map_map]
  exact List.map_congr_left fun b _ => by simp [Function.comp, normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt b.toNat_lt]

private def staticCallStmt (hoistVar extVar : String) (sel : Nat) (targetC : CExpr)
    (argTys : List Ty) (argCs : List CExpr) : CStmt :=
  .tryExternalCall .staticcall targetC (.encode .withSelector (some (.word sel)) [] argTys argCs)
    (.word 0) none false false [⟨extVar, .uint256, false⟩] [.uint 256]
    (.assign (.var hoistVar) (.castOp .uintCleanup 256 (.var extVar))) []

def StaticPost (A : Adv) (req : ByteExternalCall.Request) (W : Verity.ContractState)
    (d : DenoteState) (rt : Runtime) (r hoistVar : String) (mr : StmtOutcome) (res : Result) : Prop :=
  match mr, res with
  | .continue d', .normal rt' =>
      (∀ u, u ≠ r → lookupValue d'.bindings u = lookupValue d.bindings u) ∧
      (∃ w, rt'.locals = (rt.declareLocal hoistVar (.word w)).locals) ∧
      d'.world.thisAddress.val = d.world.thisAddress.val ∧
      d'.world.accountWorld = ((A.respond req W).commit W).accountWorld
  | _, _ => True

private theorem staticUint256_ok_case {X : DCtx} {A : Adv} {gas cap sel tv : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {r hoistVar extVar : String} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {vals : List Nat}
    {d0 d : DenoteState} {rt : Runtime} {W : Verity.ContractState} {req : ByteExternalCall.Request}
    (hR : SRelE X A gas cap S d0 d rt) (hne : hoistVar ≠ extVar)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hns : X.ctx.selfDispatch? = none) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hbHi : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hbCap : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word tv, rt.declareLocal hoistVar (.word 0)))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) =
      .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt.declareLocal hoistVar (.word 0)))
    (hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word 0, rt.declareLocal hoistVar (.word 0)))
    (htn : SolidCore.Solidity.Shared.norm tv = tv)
    (hW : W = preparedWorld d.world (d.world.memory 64).val sel ((d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32) vals)
    (hAcc : A.accepts req W = true) (hS : (A.respond req W).succeeded = true)
    (hL32 : 32 ≤ (A.respond req W).returndata.length)
    (hS' : (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success = true)
    (hOutEq : (byteArrayToBytes (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData).map normByte = (A.respond req W).returndata.map UInt8.toNat)
    (hwr' : WorldRel X.ctx.self ((A.respond req W).commit W) (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).postWorld)
    (hfk : FrameKept W ((A.respond req W).commit W)) :
    ∃ res, StmtEvalsA ans X.table X.ctx (rt.declareLocal hoistVar (.word 0)) (staticCallStmt hoistVar extVar sel targetC argTys argCs) res ∧
      OutRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, 256, false⟩) d0 [hoistVar] true false md rt
        (staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W)) res ∧
      StaticPost A req W d rt r hoistVar (staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W)) res := by
  set rt0 := rt.declareLocal hoistVar (.word 0); set resp := A.respond req W
  set cd := wordToBytesBE 4 sel ++ vals.flatMap w32; set cr := ans (scCallQuery X.ctx rt0 .staticcall tv cd)
  have hL : ¬ resp.returndata.length < 32 := Nat.not_lt.mpr hL32
  have hDec : abiDecodeValuesExcept? [Ty.uint256] ((byteArrayToBytes cr.returnData).map normByte) = .ok [.word (abiWordAt resp.returndata 0).val] := by
    rw [abiDecode_uint256_ok _ (by rw [hOutEq]; simpa using hL32), hOutEq, bytesToWordBE_eq_abiWordAt resp.returndata hL32]
  have hCl : AbiCleanups.acceptOrUnspecified [.uint 256] [.word (abiWordAt resp.returndata 0).val] = true := by
    have hlt : SolidCore.Solidity.Shared.norm (abiWordAt resp.returndata 0).val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := VeritySolidCore.Core.norm_lt _
    simp [AbiCleanups.acceptOrUnspecified, AbiCleanups.accept, AbiCleanup.accepts, hlt]
  have hBody := stmtEvals_to_A ans (hoistAssign_eval (table := X.table) (ctx := X.ctx) (st' := adoptWorld cr.postWorld X.ctx rt0.state)
    (ev := ExternalInteraction.lowLevelCall (decodeCallResponse cr .staticcall tv cd 0 none)) hne (abiWordAt_lt resp.returndata) hR.srel.frames)
  have hCall := stmtEvalsA_tryExternalCall_typed_ok (ans := ans) (table := X.table) (returns := [⟨extVar, .uint256, false⟩])
    (cleanups := [.uint 256]) (catches := []) hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) hS' hDec hCl rfl hBody
  have hPost := postStatic_sRelE (ev := ExternalInteraction.lowLevelCall (decodeCallResponse cr .staticcall tv cd 0 none))
    hR hW (by have := hR.fmp.1; omega) hbCap hbHi hS hwr' hfk hEvA hTxA hAcc hrFresh hcFresh hL32 hfmpNone hcb hsa
  refine ⟨_, hCall, ⟨?_, ?_⟩, ?_⟩
  · simp only [staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OutRel, Result.mapRuntime, Runtime.popScope, Runtime.withFrame]
    exact ⟨trivial, hPost.srel, shape_declareLocal _ hR.srel.frames⟩
  · intro _; simp only [staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Result.mapRuntime, Runtime.popScope, Runtime.withFrame]; exact hPost
  · simp only [StaticPost, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Result.mapRuntime, Runtime.popScope, Runtime.withFrame]
    exact ⟨fun u hu => by rw [lookupValue_bindValue_ne _ _ hu, lookupValue_bindValue_ne _ _ hu], ⟨(abiWordAt resp.returndata 0).val, rfl⟩,
      by simpa [ByteExternalCall.execute, resp, hAcc] using hPost.srel.env.this.trans hR.srel.env.this.symm, rfl⟩

private theorem staticUint256_dispatch {X : DCtx} {A : Adv} {gas cap sel tv : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {r hoistVar extVar : String} {targetC : CExpr}
    {argTys : List Ty} {argCs : List CExpr} {vals : List Nat} {d0 d : DenoteState} {rt : Runtime}
    (hR : SRelE X A gas cap S d0 d rt) (hne : hoistVar ≠ extVar)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (htv160 : tv < 2 ^ 160) (hns : X.ctx.selfDispatch? = none)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hbHi : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hbCap : (d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32 ≤ cap + ((4 + vals.length * 32 + 31) / 32) * 32)
    (hT0 : targetC.evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) = .ok (.word tv, rt.declareLocal hoistVar (.word 0)))
    (hC0 : (Expr.encode .withSelector (some (.word sel)) [] argTys argCs).evalWithRuntimeByContext X.ctx (rt.declareLocal hoistVar (.word 0)) =
      .ok (.bytes (wordToBytesBE 4 sel ++ vals.flatMap w32), rt.declareLocal hoistVar (.word 0)))
    (W : Verity.ContractState) (hW : W = preparedWorld d.world (d.world.memory 64).val sel ((d.world.memory 64).val + ((4 + vals.length * 32 + 31) / 32) * 32) vals)
    (req : ByteExternalCall.Request) (hAcc : A.accepts req W = true)
    (hSuccEq : (A.respond req W).succeeded = (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).success)
    (hRetEq : (A.respond req W).returndata.map UInt8.toNat = (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).returnData.data.toList.map UInt8.toNat)
    (hOkPost : (A.respond req W).succeeded = true →
      WorldRel X.ctx.self ((A.respond req W).commit W) (ans (scCallQuery X.ctx (rt.declareLocal hoistVar (.word 0)) .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32))).postWorld ∧
      FrameKept W ((A.respond req W).commit W)) :
    ∃ res, StmtEvalsA ans X.table X.ctx (rt.declareLocal hoistVar (.word 0)) (staticCallStmt hoistVar extVar sel targetC argTys argCs) res ∧
      OutRelE X A gas (cap + ((4 + vals.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, 256, false⟩) d0 [hoistVar] true false md rt
        (staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W)) res ∧
      StaticPost A req W d rt r hoistVar (staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } (d.world.memory 64).val r (ByteExternalCall.execute A req W)) res := by
  set rt0 := rt.declareLocal hoistVar (.word 0); set resp := A.respond req W
  set cd := wordToBytesBE 4 sel ++ vals.flatMap w32; set cr := ans (scCallQuery X.ctx rt0 .staticcall tv cd)
  have hV0 : (Expr.word 0).evalWithRuntimeByContext X.ctx rt0 = .ok (.word 0, rt0) :=
    evalWithRuntime_of_exprEvals (by simpa [normWord, SolidCore.Solidity.Shared.norm] using exprEvals_word X.ctx rt0 0)
  have htn : SolidCore.Solidity.Shared.norm tv = tv := norm_of_lt (Nat.lt_trans htv160 (by decide))
  have hOutEq : (byteArrayToBytes cr.returnData).map normByte = resp.returndata.map UInt8.toNat := by
    rw [map_normByte_byteArrayToBytes, byteArrayToBytes_eq, hRetEq]
  by_cases hS : resp.succeeded = true
  · by_cases hL : resp.returndata.length < 32
    · have hCall := stmtEvalsA_tryExternalCall_decodeFail (ans := ans) (table := X.table)
        (successBody := .assign (.var hoistVar) (.castOp .uintCleanup 256 (.var extVar))) (catches := [])
        (returns := [⟨extVar, .uint256, false⟩]) (cleanups := [.uint 256]) hT0 hV0 hC0 (cd_asBytes sel vals) htn
        (Or.inl hns) (Or.inl rfl) (hSuccEq.symm.trans hS) (abiDecode_uint256_short _ (by rw [hOutEq]; simpa using hL))
      refine ⟨_, hCall, ⟨?_, fun _ => by simp [staticWordOutcome, ByteExternalCall.execute, resp, hS, hL]⟩, by simp [StaticPost, staticWordOutcome, ByteExternalCall.execute, resp, hS, hL]⟩
      simp only [staticWordOutcome, ByteExternalCall.execute, resp, hS, hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OutRel, RevertAgrees, VeritySolidCore.Bridge.RevertRel, RevertData.untagFixedBytes, ABI.Contract.encodeRevertData?, List.map_nil]
    · obtain ⟨hwr', hfk⟩ := hOkPost hS
      exact staticUint256_ok_case hR hne hrFresh hcFresh hns hEvA hTxA hfmpNone hcb hsa hbHi hbCap hT0 hC0 hV0 htn hW hAcc hS (Nat.le_of_not_lt hL) (hSuccEq.symm.trans hS) hOutEq hwr' hfk
  · have hSf : resp.succeeded = false := Bool.eq_false_iff.mpr hS
    have hCall := stmtEvalsA_tryExternalCall_revert (ans := ans) (table := X.table) (returns := [⟨extVar, .uint256, false⟩])
      (cleanups := [.uint 256]) (successBody := .assign (.var hoistVar) (.castOp .uintCleanup 256 (.var extVar)))
      hT0 hV0 hC0 (cd_asBytes sel vals) htn (Or.inl hns) (Or.inl rfl) (hSuccEq.symm.trans hSf)
    refine ⟨_, hCall, ?_, by simp [StaticPost, staticWordOutcome, ByteExternalCall.execute, resp, hSf]⟩
    simpa only [staticWordOutcome, ByteExternalCall.execute, resp, hSf, Bool.not_false, ↓reduceIte] using
      revert_rawBytes_agrees (X := X) (A := A) (gas := gas) (cap := cap + ((4 + vals.length * 32 + 31) / 32) * 32)
        (S := S.addLocal ⟨r, hoistVar, 256, false⟩) (d0 := d0) (ds := [hoistVar]) (ft := true) (rv := false) (md := md) (rt := rt) hOutEq

/-! ## Main Rule E2: `SolidityStaticCall.uint256Module` -/

/-- Pointwise form of `stmtListOKA_staticUint256` also exposing post-call bindings and locals. -/
theorem stmtListOKA_staticUint256_at {X : DCtx} {A : Adv} {gas cap sel : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {mod : Compiler.ECM.ExternalCallModule} {r hoistVar extVar : String}
    {tE : MExpr} {aEs : List MExpr} {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr} {d0 d : DenoteState} {rt : Runtime}
    (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hSel : sel < 2 ^ 32) (hne : hoistVar ≠ extVar)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hCap : cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hns : X.ctx.selfDispatch? = none) (hCorr : EnvCorr X.ctx.self A ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) (hR : SRelE X A gas cap S d0 d rt)
    (hTarget : ∃ tv, Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧
      ExprEvals X.ctx (rt.declareLocal hoistVar (.word 0)) targetC (.word tv) (rt.declareLocal hoistVar (.word 0)))
    (hArgs : ∃ vals, Denote.evalExprList X.oracle X.fields d aEs = some vals ∧ argCs.length = vals.length ∧ argTys.length = vals.length ∧
      (∀ p ∈ argCs.zip vals, ExprEvals X.ctx (rt.declareLocal hoistVar (.word 0)) p.1 (.word p.2) (rt.declareLocal hoistVar (.word 0))) ∧
      (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)) :
    ∃ res, StmtListEvalsA ans X.table X.ctx rt [.varDecl .uint256 hoistVar none, staticCallStmt hoistVar extVar sel targetC argTys argCs] res ∧
      OutRelE X A gas (cap + ((4 + aEs.length * 32 + 31) / 32) * 32) true (S.addLocal ⟨r, hoistVar, 256, false⟩) d0
        (declsOfList [.varDecl .uint256 hoistVar none, staticCallStmt hoistVar extVar sel targetC argTys argCs])
        true false md rt (execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs)]) res ∧
      (match execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs)], res with
       | .continue d', .normal rt' => (∀ u, u ≠ r → lookupValue d'.bindings u = lookupValue d.bindings u) ∧
           (∃ w, rt'.locals = (rt.declareLocal hoistVar (.word w)).locals) ∧ d'.world.thisAddress.val = d.world.thisAddress.val ∧
           (∃ req W, W.accountWorld = d.world.accountWorld ∧ d'.world.accountWorld = ((A.respond req W).commit W).accountWorld)
       | _, _ => True) := by
  set rt0 := rt.declareLocal hoistVar (.word 0); obtain ⟨tv, htvM, htv160, htvC⟩ := hTarget
  obtain ⟨vals, hvalsM, hlenC, hlenT, hvalsC, hfits⟩ := hArgs; have hlenA : aEs.length = vals.length := evalExprList_length hvalsM
  have hVals256 : ∀ v ∈ vals, v < 2 ^ 256 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact (hfits (argTys[i]'(hlenT ▸ hi), vals[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hlenT, hi], by simp⟩)).lt256
  set p := (d.world.memory 64).val; set bump := p + ((4 + aEs.length * 32 + 31) / 32) * 32; set W := preparedWorld d.world p sel bump vals
  set req : ByteExternalCall.Request :=
    { kind := .staticcall, caller := W.thisAddress.val, target := tv % 2 ^ 160, value := 0, gas := gas,
      calldata := (List.range (4 + aEs.length * 32)).map fun i => UInt8.ofNat (W.physicalByte (p + i)).val }
  have hReqImg : ReqImage req (scCallQuery X.ctx rt0 .staticcall tv (wordToBytesBE 4 sel ++ vals.flatMap w32)) := by
    simpa only [req, hlenA] using staticCall_reqImage (ctx := X.ctx) (rt := rt0) hSel hR.fmp.1 (by have := hR.fmp.2; rw [← hlenA]; omega) hVals256 htv160 (hR.srel.env.this.trans hR.srel.ctxEnv.2.1.symm)
  obtain ⟨hAcc, hSuccEq, hRetEq, hOkPost, _⟩ := hCorr W (snapshotWorld X.ctx rt0.state) req _ (preparedWorld_worldRel p sel bump vals hR.wr) hReqImg
  have hxM : execStmtList X.oracle X.fields d [.ecm mod (tE :: aEs)] = staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } p r (ByteExternalCall.execute A req W) := by
    rw [execStmtList_singleton]; exact execStmt_staticUint256_atoms hBT hMod hR.adv hSel hR.gasEq hAtoms hAvoid (by simp [Denote.evalExprList, htvM, hvalsM]) W rfl req rfl hAcc
  obtain ⟨res, hCall, ⟨hOut, hEOut⟩, hPostNA⟩ := staticUint256_dispatch (X := X) (A := A) (gas := gas) (cap := cap) (ans := ans) (md := md) (r := r) (hoistVar := hoistVar) (extVar := extVar)
    hR hne hrFresh hcFresh htv160 hns hEvA hTxA hfmpNone hcb hsa (by have := hR.fmp.2; rw [← hlenA]; omega) (by have := hR.fmp.2; rw [← hlenA]; omega)
    (evalWithRuntime_of_exprEvals htvC) (evalWithRuntime_of_exprEvals (exprEvals_encode_withSelector_static hSel hlenC hlenT hvalsC hfits)) W (by rw [← hlenA]) req hAcc hSuccEq hRetEq hOkPost
  refine ⟨res, stmtListEvalsA_cons_normal (stmtEvalsA_varDecl_none ans X.table X.ctx rt .uint256 hoistVar) (stmtListEvalsA_singleton (by simpa [Ty.defaultValue] using hCall)),
    ⟨by rw [hxM]; simpa [declsOfList, declsOf, staticCallStmt] using hOut, fun hk => by rw [hxM]; simpa [hlenA] using hEOut hk⟩, ?_⟩
  rw [hxM]; cases hst : staticWordOutcome { d with bindings := bindValue d.bindings r 0, world := W } p r (ByteExternalCall.execute A req W) with
  | «continue» d' => cases res with
    | normal rt' => dsimp only [StaticPost] at hPostNA; rw [show (d.world.memory 64).val = p from rfl, hst] at hPostNA; exact ⟨hPostNA.1, hPostNA.2.1, hPostNA.2.2.1, ⟨req, W, by obtain ⟨m, hm⟩ := preparedWorld_eq_install d.world p sel bump vals; dsimp only [W]; rw [hm]; rfl, hPostNA.2.2.2⟩⟩
    | _ => trivial
  | _ => trivial

/-- **Rule E2 (`SolidityStaticCall.uint256Module`):**
    Matches a model `SolidityStaticCall.uint256Module r sel k` call against SolidCore's
    `[varDecl .uint256 hoistVar none, tryExternalCall .staticcall ...]` returning `uint256`. -/
theorem stmtListOKA_staticUint256 {X : DCtx} {A : Adv} {gas cap sel : Nat} {ans : Answerer}
    {S : DScope} {md : Mode} {mod : Compiler.ECM.ExternalCallModule}
    {r hoistVar extVar : String} {tE : MExpr} {aEs : List MExpr}
    {targetC : CExpr} {argTys : List Ty} {argCs : List CExpr}
    (hBT : mod.byteTransport = some (.staticUint256 r sel aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r sel aEs.length) = true)
    (hSel : sel < 2 ^ 32) (hne : hoistVar ≠ extVar)
    (hAtoms : ∀ e ∈ tE :: aEs, isAtom e = true) (hAvoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true)
    (hrFresh : ∀ n ∈ S.mnames, n ≠ r) (hcFresh : hoistVar ∉ S.cnames)
    (hCap : cap + ((4 + aEs.length * 32 + 31) / 32) * 32 < 2 ^ 256)
    (hns : X.ctx.selfDispatch? = none) (hCorr : EnvCorr X.ctx.self A ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hTarget : ∀ d0 d rt, SRel X S d0 d rt → ∃ tv,
      Denote.evalExpr X.oracle X.fields d tE = some tv ∧ tv < 2 ^ 160 ∧
      ExprEvals X.ctx rt targetC (.word tv) rt)
    (hArgs : ∀ d0 d rt, SRel X S d0 d rt → ∃ vals,
      Denote.evalExprList X.oracle X.fields d aEs = some vals ∧
      argCs.length = vals.length ∧ argTys.length = vals.length ∧
      (∀ p ∈ argCs.zip vals, ExprEvals X.ctx rt p.1 (.word p.2) rt) ∧
      (∀ p ∈ argTys.zip vals, StaticArgFits p.1 p.2)) :
    StmtListOKA X A gas ans true cap (cap + ((4 + aEs.length * 32 + 31) / 32) * 32)
      S (S.addLocal ⟨r, hoistVar, 256, false⟩) true false md
      [.ecm mod (tE :: aEs)]
      [.varDecl .uint256 hoistVar none,
       .tryExternalCall .staticcall targetC
         (.encode .withSelector (some (.word sel)) [] argTys argCs)
         (.word 0) none false false [⟨extVar, .uint256, false⟩] [.uint 256]
         (.assign (.var hoistVar) (.castOp .uintCleanup 256 (.var extVar))) []] := by
  intro d0 d rt hR
  obtain ⟨res, hL, hO, _⟩ := stmtListOKA_staticUint256_at hBT hMod hSel hne hAtoms hAvoid hrFresh
    hcFresh hCap hns hCorr hEvA hTxA hfmpNone hcb hsa hR
    (hTarget d0 d _ (hR.srel.declare (.word 0) hcFresh))
    (hArgs d0 d _ (hR.srel.declare (.word 0) hcFresh))
  exact ⟨res, hL, hO⟩

end VeritySolidCore.Direct.Bytes
