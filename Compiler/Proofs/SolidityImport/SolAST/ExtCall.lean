import Compiler.Proofs.SolidityImport.SolAST.CertSound
import Compiler.Proofs.SolidityImport.SolAST.Proofs.CallBytes
import Compiler.Proofs.SolidityImport.SolAST.Proofs.CallFrames
import Verity.Core.Model.DenoteByteExternalCalls

set_option autoImplicit false

/-!
# External calls: environment agreement

SolAST gives `SolStmt.extCall` its meaning through the explicit environment
`AssumedSemantics.ext : ExtCallEnv`; the imported model gives the matching transport its
meaning through the byte-call adversary of `ByteCallEnvironment`. The certificate proves
everything the caller does (encoding, request, revert pass-through, decoding and validation,
state effects); what remains is one named hypothesis about the callee, `ExtCallEnvAgrees`:
the two environments answer every request alike, from any pair of caller states that agree on
what a callee can observe (`ExtCallCoupled`).

Reentrancy is explicit: after a successful state-changing call the caller adopts the
environment's post-call world (`ExtPost`), which may differ from the pre-call one in the
caller's own storage, transient storage and log journal; the hypothesis only asks that the
adopted SolAST state and the adversary's committed Verity world are again coupled, and that the
adversary leaves the caller's frame (memory, calldata, transaction context) alone, as an EVM
callee must (`commitCalleeWorld`). Nothing assumes the callee does not re-enter.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.ExtCall

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote (DenoteOracle DenoteState ByteCallEnvironment)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (SolcoreExecState)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.CallFrames
open Compiler.CompilationModel.PhysicalMemory (Coherent)

/-- What a callee may observe of its caller, on both sides: the caller's storage, transient
    storage and log count, and the transaction context. A callee cannot see the caller's
    memory, locals or calldata. -/
structure ExtCallCoupled (s : SolState) (w : Verity.ContractState) : Prop where
  storage_eq : ∀ slot : Word, (s.exec.sload slot).val = (w.readSlot slot.val).val
  transient_eq : ∀ slot : Word, (s.exec.tload slot).val = (w.readTransient slot.val).val
  events_len : s.exec.journal.logs.length = w.events.length
  thisAddress_eq : s.txEnv.thisAddress.val = w.thisAddress.val
  sender_eq : s.txEnv.msgSender.val = w.sender.val
  origin_eq : s.txEnv.txOrigin.val = w.txOrigin.val
  value_eq : s.txEnv.msgValue.val = w.msgValue.val
  timestamp_eq : s.txEnv.blockTimestamp.val = w.blockTimestamp.val
  number_eq : s.txEnv.blockNumber.val = w.blockNumber.val
  chainId_eq : s.txEnv.chainId.val = w.chainId.val
  baseFee_eq : s.txEnv.baseFee.val = w.baseFee.val
  gasPrice_eq : s.txEnv.gasPrice.val = w.gasPrice.val
  selfBalance_eq : s.txEnv.selfBalance.val = w.selfBalance.val

/-- The model's byte request for a SolAST request (the gas is the call boundary's allowance). -/
def toByteRequest (req : ExtRequest) (gas : Nat) : ByteExternalCall.Request :=
  { kind := if req.isStatic then .staticcall else .call
    caller := req.caller, target := req.target, value := 0, calldata := req.calldata, gas }

/-- After a successful state-changing call: the adopted SolAST state and the adversary's
    committed world are coupled again, and the commit only replaced the callee-side
    (persistent) channels of the caller's world. -/
structure PostAgrees (s : SolState) (w : Verity.ContractState) (post : ExtPost)
    (w' : Verity.ContractState) : Prop where
  coupled : ExtCallCoupled (post.adopt s) w'
  frame : ∃ callee, w' = DenoteByteExternalCalls.commitCalleeWorld w callee

/-- One answer of each environment agrees: same success, same bytes, and for a state-changing
    success, agreeing post-call worlds. -/
def ExtResponseAgrees (isStatic : Bool) (s : SolState) (w : Verity.ContractState) :
    ExtResponse → ByteExternalCall.Response Verity.ContractState Verity.StorageKey → Prop
  | .failure data, .revert data' _ => data = data'
  | .failure data, .exceptional _ => data = []
  | .success data post, .success w' data' _ =>
      data = data' ∧ (isStatic = false → PostAgrees s w post w')
  | _, _ => False

/-- The SolAST environment agrees with a model adversary and gas allowance. -/
structure AdversaryAgrees (env : ExtCallEnv)
    (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) (gas : Nat) :
    Prop where
  accepts : ∀ req s w, ExtCallCoupled s w → A.accepts (toByteRequest req gas) w = true
  responds : ∀ req s w, ExtCallCoupled s w →
    ExtResponseAgrees req.isStatic s w (env.call req s) (A.respond (toByteRequest req gas) w)

/-- **The environment hypothesis.** The model's call boundary is configured (an adversary and
    a gas allowance) and agrees with the SolAST environment. -/
def ExtCallEnvAgrees (env : ExtCallEnv) (byteCalls : ByteCallEnvironment) : Prop :=
  ∃ A gas, byteCalls.adversary = some A ∧ byteCalls.gas = some gas ∧ AdversaryAgrees env A gas

/-! ## Non-vacuity: an oracle answering a constant word -/

/-- A model adversary whose callee returns the word `v` and changes nothing. -/
def constWordAdversary (v : Nat) : DenoteByteExternalCalls.Adversary :=
  DenoteByteExternalCalls.staticAdversary fun _ _ => (true, Denote.wordBytes v, [])

/-- The SolAST environment of the same callee. -/
def constWordEnv (v : Nat) : ExtCallEnv where
  call := fun _ s => .success (Denote.wordBytes v)
    { world := s.exec.world, transientStorage := s.exec.transientStorage
      journal := s.exec.journal }
  codeSize := fun _ _ => 1

theorem adopt_self (s : SolState) :
    ({ world := s.exec.world, transientStorage := s.exec.transientStorage
       journal := s.exec.journal } : ExtPost).adopt s = s := rfl

/-- The hypothesis is satisfiable, by an environment that is not a constant failure. -/
theorem constWord_agrees (v gas : Nat) :
    AdversaryAgrees (constWordEnv v) (constWordAdversary v) gas where
  accepts := fun _ _ _ _ => rfl
  responds := fun req s w hC => by
    refine ⟨rfl, fun _ => ⟨?_, w, ?_⟩⟩
    · rw [adopt_self]; exact hC
    · exact (DenoteByteExternalCalls.commitCalleeWorld_self w).symm

theorem constWord_envAgrees (v gas : Nat) :
    ExtCallEnvAgrees (constWordEnv v)
      { adversary := some (constWordAdversary v), gas := some gas } :=
  ⟨_, _, rfl, rfl, constWord_agrees v gas⟩

/-! ## The call-boundary invariant

Along a certified body the model keeps its byte-call configuration, a coherent memory, and a
free-memory pointer that starts at `128` (the entry prologue) and grows by at most `2^16`
bytes per external call (`k` calls so far). The bound keeps every encoding far below `2^256`.
-/

structure CallInv (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey)
    (gas k : Nat) (d : DenoteState) : Prop where
  adv : d.byteCallAdversary = some A
  gas_eq : d.byteCallGas = some gas
  coherent : Coherent d.world
  ptr_lo : 128 ≤ (d.world.memory 64).val
  ptr_hi : (d.world.memory 64).val ≤ 128 + 2 ^ 16 * k

theorem CallInv.of_plainFrame {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas k : Nat} {d d' : DenoteState} (h : CallInv A gas k d) (hF : PlainFrame d d') :
    CallInv A gas k d' := by
  obtain ⟨hA, hG, hC⟩ := hF
  obtain ⟨hC', hM⟩ := hC h.coherent
  exact ⟨hA.trans h.adv, hG.trans h.gas_eq, hC', hM ▸ h.ptr_lo, hM ▸ h.ptr_hi⟩

theorem CallInv.mono {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas k k' : Nat} {d : DenoteState} (h : CallInv A gas k d) (hk : k ≤ k') :
    CallInv A gas k' d :=
  { h with ptr_hi := Nat.le_trans h.ptr_hi (by have := Nat.mul_le_mul_left (2 ^ 16) hk; omega) }

/-! ## The typed static call: checker -/

/-- How the importer validates a decoded return word: nothing for `uint256`, and an empty
    revert for a `bool` above `1` or an `address` at or above `2^160` (as solc's decoder,
    `test/SolAstExternalCalls.t.sol`, `testRangeValidation`). -/
def staticWordTail (r : String) (ty : SolType) : Option (List Stmt) :=
  if ty = .uintN 256 then some []
  else if ty = .bool then some [.ite (.gt (.localVar r) (.literal 1)) [.revertEmpty] []]
  else if ty = .address then some [.ite (.lt (.localVar r) (.literal (2 ^ 160))) [] [.revertEmpty]]
  else none

/-- Certificate of one typed static call: the target and argument certificates (against the
    model's operand prelude) and the transport's result variable. -/
structure StaticCallCert where
  argCerts : ExprCertList
  resultVar : String
  deriving Repr

/-- Split a model slice as `pre ++ [ecm mod margs] ++ tail` with `tail` of length `n`. -/
def splitAtCall (vs : List Stmt) (n : Nat) :
    Option (List Stmt × Compiler.ECM.ExternalCallModule × List Expr × List Stmt) :=
  if vs.length < n + 1 then none
  else
    match vs.drop (vs.length - n - 1) with
    | .ecm mod margs :: rest => some (vs.take (vs.length - n - 1), mod, margs, rest)
    | _ => none

theorem splitAtCall_eq {vs pre rest : List Stmt} {n : Nat} {mod : Compiler.ECM.ExternalCallModule}
    {margs : List Expr} (h : splitAtCall vs n = some (pre, mod, margs, rest)) :
    vs = pre ++ .ecm mod margs :: rest := by
  unfold splitAtCall at h
  split at h
  · cases h
  · split at h
    · rename_i mod' margs' rest' hD
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [← hD, List.take_append_drop]
    · cases h

/-- The side conditions of the static call rule. -/
def staticCallConds (spec : ExtCallSpec) (args : List SolExpr) (out r : String)
    (mod : Compiler.ECM.ExternalCallModule) (margs : List Expr) (lmap : LocalBindings) : Bool :=
  spec.isStatic && decide (spec.selector < 2 ^ 32) && spec.argTys.length == args.length &&
    decide (args.length ≤ 16) &&
    decide (mod.byteTransport = some (.staticUint256 r spec.selector args.length)) &&
    (mod == Compiler.ECM.SolidityStaticCall.uint256Module r spec.selector args.length) &&
    margs.all isAtom && margs.all (atomAvoids r) &&
    (spec.argTys.zip args).all (fun (t, a) => solExprAlwaysCleanFor t a) &&
    !out.isEmpty && lmap.disjointTarget r

/-- `out = I(target).f(args)` (a `view` function returning one word) against the importer's
    `solidityStaticUint256` transport: the operand prelude (certified by the ordinary
    expression rules), the `ecm` statement on those operands, then the decoder's validation. -/
def checkStaticWordCall (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String) (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (s : SolStmt) (vs : List Stmt) (cc : StaticCallCert) : Option LocalBindings :=
  match s with
  | .extCall [out] spec target args =>
      match spec.retTys with
      | [ty] =>
          match staticWordTail cc.resultVar ty with
          | some tail =>
              match splitAtCall vs tail.length with
              | some (pre, mod, margs, rest) =>
                  if staticCallConds spec args out cc.resultVar mod margs lmap &&
                      stmtListEq rest tail && plainSafeList pre &&
                      checkExprCertListExplicit fields c errs rawField inUnchecked lmap fuel
                        (target :: args) pre margs cc.argCerts then
                    some (lmap.insert out cc.resultVar)
                  else none
              | none => none
          | none => none
      | _ => none
  | _ => none

/-! ## The static call rule: helper facts -/

theorem checkStaticWordCall_spec {fields : List Field} {c : SolContract} {errs : List ErrorDef}
    {rawField : String} {inU : Bool} {lmap lmapOut : LocalBindings} {fuel : Nat} {s : SolStmt}
    {vs : List Stmt} {cc : StaticCallCert}
    (h : checkStaticWordCall fields c errs rawField inU lmap fuel s vs cc = some lmapOut) :
    ∃ out spec target args ty tail pre mod margs,
      s = .extCall [out] spec target args ∧ spec.retTys = [ty] ∧
      staticWordTail cc.resultVar ty = some tail ∧ vs = pre ++ .ecm mod margs :: tail ∧
      staticCallConds spec args out cc.resultVar mod margs lmap = true ∧
      plainSafeList pre = true ∧
      checkExprCertListExplicit fields c errs rawField inU lmap fuel (target :: args) pre margs
        cc.argCerts = true ∧
      lmapOut = lmap.insert out cc.resultVar := by
  unfold checkStaticWordCall at h
  split at h <;> try cases h
  rename_i out spec target args
  split at h <;> try cases h
  rename_i ty hRet
  split at h <;> try cases h
  rename_i tail hTail
  split at h <;> try cases h
  rename_i pre mod margs rest hSplit
  split at h <;> try cases h
  rename_i hConds
  simp only [Bool.and_eq_true] at hConds
  have hRest := stmtListEq_eq _ hConds.1.1.2
  subst hRest
  exact ⟨out, spec, target, args, ty, rest, pre, mod, margs, rfl, hRet, hTail,
    splitAtCall_eq hSplit, hConds.1.1.1, hConds.1.2, hConds.2, rfl⟩

/-- A memory-only change of the model world keeps the state relation. -/
theorem refines_installWorld {lm : LocalMap} {errs : List ErrorDef} {s : SolState}
    {d : DenoteState} {w0 : Verity.ContractState}
    (hRef : SolStateRefinesDenote lm errs s d w0)
    (m : DenoteMemory.Memory) (x : Option (List UInt8)) (acc : List Verity.StorageKey) :
    SolStateRefinesDenote lm errs s
      { d with world := { d.world.installPhysicalMemory m with rawReturndata := x }
               byteCallAccesses := acc } w0 :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    locals_eq := hRef.locals_eq
    journal_len_eq := hRef.journal_len_eq
    checkpoint_storage_eq := hRef.checkpoint_storage_eq
    checkpoint_transient_eq := hRef.checkpoint_transient_eq
    checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
    txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    errors_eq := hRef.errors_eq }

/-- Related states are coupled, after any memory-only change of the model world. -/
theorem coupled_of_refines {lm : LocalMap} {errs : List ErrorDef} {s : SolState}
    {d : DenoteState} {w0 : Verity.ContractState}
    (hRef : SolStateRefinesDenote lm errs s d w0) (m : DenoteMemory.Memory) :
    ExtCallCoupled s (d.world.installPhysicalMemory m) :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    events_len := hRef.journal_len_eq
    thisAddress_eq := hRef.txEnv_aligned.thisAddress_eq
    sender_eq := hRef.txEnv_aligned.msgSender_eq
    origin_eq := hRef.txEnv_aligned.txOrigin_eq
    value_eq := hRef.txEnv_aligned.msgValue_eq
    timestamp_eq := hRef.txEnv_aligned.blockTimestamp_eq
    number_eq := hRef.txEnv_aligned.blockNumber_eq
    chainId_eq := hRef.txEnv_aligned.chainId_eq
    baseFee_eq := hRef.txEnv_aligned.baseFee_eq
    gasPrice_eq := hRef.txEnv_aligned.gasPrice_eq
    selfBalance_eq := hRef.txEnv_aligned.selfBalance_eq }

theorem decodeReturn_single_short {ty : SolType} {data : List UInt8} (h : data.length < 32) :
    decodeReturn [ty] data = none := by
  simp [decodeReturn, h]

theorem decodeReturn_single {ty : SolType} {data : List UInt8} (h : ¬ data.length < 32) :
    decodeReturn [ty] data =
      if ty.inRange (abiWordAt data 0) then some [abiWordAt data 0] else none := by
  simp only [decodeReturn, List.length_singleton, Nat.mul_one, h, ↓reduceIte, List.range_one,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.all_cons,
    List.all_nil, Bool.and_true, id_eq]

theorem bindOuts_single (exec : SolcoreExecState) {out : String} (h : out.isEmpty = false)
    (w : Word) : bindOuts exec [out] [w] = exec.setLocal out w := by
  simp [bindOuts, h]

/-- What the model's validation tail does on the bound result word. -/
theorem staticWordTail_exec {oracle : DenoteOracle} {fields : List Field} {r : String}
    {ty : SolType} {tail : List Stmt} (hT : staticWordTail r ty = some tail) (d : DenoteState)
    (w : Word) (hv : Denote.lookupValue d.bindings r = w.val) :
    Denote.execStmtList oracle fields d tail =
      if ty.inRange w then .continue d else .revertWithData [] := by
  have hw := w.isLt
  have hN1 : Denote.wordNormalize 1 = 1 := rfl
  have hN160 : Denote.wordNormalize (2 ^ 160) = 2 ^ 160 := rfl
  unfold staticWordTail at hT
  split at hT
  · rename_i hTy; subst hTy; cases hT
    simp [Denote.execStmtList]
  split at hT
  · rename_i hTy; subst hTy; cases hT
    rw [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt]
    simp only [Denote.evalExpr, hv, hN1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    by_cases h1 : w.val ≤ 1
    · simp [Denote.boolWord, SolType.inRange, h1, Nat.not_lt.mpr h1, Denote.execStmtList]
    · simp [Denote.boolWord, SolType.inRange, h1, Nat.lt_of_not_le h1, Denote.execStmtList,
        Denote.execStmt]
  split at hT
  · rename_i hTy; subst hTy; cases hT
    rw [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt]
    simp only [Denote.evalExpr, hv, hN160, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    by_cases h1 : w.val < 2 ^ 160
    · simp [Denote.boolWord, SolType.inRange, h1, Denote.execStmtList]
    · simp [Denote.boolWord, SolType.inRange, h1, Denote.execStmtList, Denote.execStmt]
  · cases hT

/-- SolAST's typed static call returning one word, once target and arguments are evaluated. -/
theorem evalExtCall_staticWord (env : ExtCallEnv) (st : SolState) (out : String)
    (spec : ExtCallSpec) (tw : Word) (aws : List Word) {ty : SolType}
    (hS : spec.isStatic = true) (hRet : spec.retTys = [ty]) :
    evalExtCall env st [out] spec tw aws =
      match env.call { isStatic := true, caller := st.txEnv.thisAddress.val
                       target := tw.val % 2 ^ 160, calldata := extCalldata spec aws } st with
      | .failure data => .rev data st.exec.checkpoint
      | .success data _ =>
          match decodeReturn [ty] data with
          | none => .rev [] st.exec.checkpoint
          | some ws => .cont { st with exec := bindOuts st.exec [out] ws } := by
  unfold evalExtCall
  simp only [ExtCallSpec.checksCode, hRet, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hS]
  rfl

/-- The outcome obligations of one segment of a certified body that contains calls. -/
def CallStepOk (addr : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address)
    (lmapOut : LocalMap) (errs : List ErrorDef) (w0 : Verity.ContractState)
    (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) (gas k' : Nat)
    (sState : SolState) (sOut : SolOutcome) (dOut : Denote.StmtOutcome) : Prop :=
  SolOutcomeRefinesStmtOutcome addr lmapOut errs w0 sOut dOut ∧
    SolOutcomePreservesMeta sState sOut ∧
    (∀ d', dOut = .continue d' → CallInv A gas k' d') ∧
    (∀ vals st, sOut ≠ .ret vals st)

/-- A call that fails, or whose result is rejected by the decoder: both sides revert with the
    same bytes. -/
theorem callStepOk_rev {addr : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address}
    {lmapOut : LocalMap} {errs : List ErrorDef} {w0 : Verity.ContractState}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas k' : Nat}
    {sState : SolState} {cp : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreFrameSnapshot} {bytes : List UInt8}
    (hCp : SnapshotMatchesWorld addr cp w0) :
    CallStepOk addr lmapOut errs w0 A gas k' sState (.rev bytes cp) (.revertWithData bytes) :=
  ⟨⟨rfl, hCp⟩, ⟨trivial, ⟨fun _ h => Denote.StmtOutcome.noConfusion h,
    fun _ _ h => SolOutcome.noConfusion h⟩⟩⟩

/-! ## Memory after the call -/

theorem readByte_copyFrom_outside (m : DenoteMemory.Memory) (src : Nat → DenoteMemory.Byte)
    (dst size a : Nat) (ha : a < dst) :
    (m.copyFrom src dst 0 size).readByte a = m.readByte a := by
  unfold DenoteMemory.Memory.copyFrom
  split
  · rfl
  · have grows : m.size ≤ (m.expand (dst + size)).size := Nat.le_max_left _ _
    by_cases hIn : a < (m.expand (dst + size)).size
    · rw [DenoteMemory.Memory.readByte, if_pos hIn]
      simp only
      rw [dif_neg (by omega)]
    · have hOut : ¬ a < m.size := by omega
      rw [DenoteMemory.Memory.readByte, if_neg hIn, DenoteMemory.Memory.readByte, if_neg hOut]

/-- Copying the returned word to `p ≥ 96` leaves the free-memory pointer word. -/
theorem copy_memory_64 (w : Verity.ContractState) (src : Nat → DenoteMemory.Byte) (p : Nat)
    (hp : 96 ≤ p) (hC : Coherent w) :
    (w.copyPhysicalMemory src p 0 32).memory 64 = w.memory 64 := by
  change DenoteMemory.wordValue ((w.byteMemory.copyFrom src p 0 32).readWord 64) = _
  have hRW : (w.byteMemory.copyFrom src p 0 32).readWord 64 = w.byteMemory.readWord 64 := by
    funext i
    exact readByte_copyFrom_outside _ _ _ _ _ (by have := i.isLt; omega)
  rw [hRW]
  exact (hC 64).symm

theorem coherent_install_with (w : Verity.ContractState) (m : DenoteMemory.Memory)
    (x : Option (List UInt8)) :
    Coherent { w.installPhysicalMemory m with rawReturndata := x } :=
  PhysicalMemory.installPhysicalMemory_coherent w m

/-! ## The state after a successful call -/

/-- After a successful static call, the result local is bound on both sides. -/
theorem next_refines {lm : LocalMap} {errs : List ErrorDef} {st1 : SolState} {d1 : DenoteState}
    {w0 : Verity.ContractState} (hRef1 : SolStateRefinesDenote lm errs st1 d1 w0)
    {out r : String} (hDisj : lm.disjointTarget r) (w : Word) {W : Verity.ContractState}
    {m : DenoteMemory.Memory} (hW : W = d1.world.installPhysicalMemory m)
    (x : Option (List UInt8)) (acc : List Verity.StorageKey) :
    SolStateRefinesDenote (lm.insert out r) errs { st1 with exec := st1.exec.setLocal out w }
      { d1 with
        world := { W with rawReturndata := x }
        bindings := Denote.bindValue (Denote.bindValue d1.bindings r 0) r w.val
        byteCallAccesses := acc } w0 := by
  subst hW
  have h1 := refines_installWorld hRef1 m x acc
  have h2 := bindTemp_preserves_refines h1 0 hDisj
  exact setLocal_insert_preserves_refines h2 out w hDisj

/-- The call boundary invariant after one more call. -/
theorem next_inv {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas k : Nat} {d1 : DenoteState} (hInv : CallInv A gas k d1) (hk : k < 2 ^ 16)
    {bump : Nat} (hBump : (d1.world.memory 64).val ≤ bump)
    (hBump2 : bump ≤ (d1.world.memory 64).val + 2 ^ 16) (d' : DenoteState)
    (hA : d'.byteCallAdversary = d1.byteCallAdversary) (hG : d'.byteCallGas = d1.byteCallGas)
    (hC : Coherent d'.world) (hM : d'.world.memory 64 = Verity.Core.Uint256.ofNat bump) :
    CallInv A gas (k + 1) d' := by
  have hLo := hInv.ptr_lo
  have hHi := hInv.ptr_hi
  have hKK : 2 ^ 16 * k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_left _ (Nat.le_of_lt hk)
  have hBumpLt : bump < 2 ^ 256 := by omega
  have hVal : (d'.world.memory 64).val = bump := by rw [hM]; exact uint256_ofNat_val_of_lt hBumpLt
  have hSucc : 2 ^ 16 * (k + 1) = 2 ^ 16 * k + 2 ^ 16 := Nat.mul_succ _ _
  exact ⟨hA.trans hInv.adv, hG.trans hInv.gas_eq, hC, by omega, by omega⟩

/-! ## The static call rule: one call -/

/-- The request both sides make, and the facts the call needs about the prepared frame. -/
structure StaticCallSetup (oracle : DenoteOracle) (fields : List Field) (lm : LocalMap)
    (errs : List ErrorDef) (w0 : Verity.ContractState) (st1 : SolState) (d1 : DenoteState)
    (spec : ExtCallSpec) (r : String) (tE : Expr) (aEs : List Expr) (tw : Word) (aws : List Word) :
    Prop where
  ref : SolStateRefinesDenote lm errs st1 d1 w0
  sel : spec.selector < 2 ^ 32
  len : aEs.length = aws.length
  few : aws.length ≤ 16
  atoms : ∀ e ∈ tE :: aEs, isAtom e = true
  avoid : ∀ e ∈ tE :: aEs, atomAvoids r e = true
  eval : Denote.evalExprList oracle fields d1 (tE :: aEs) = some (tw.val :: aws.map (·.val))
  clean : List.zipWith SolType.clean spec.argTys aws = aws

/-- The model's request is the SolAST request. -/
theorem staticCall_request {oracle : DenoteOracle} {fields : List Field} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {st1 : SolState} {d1 : DenoteState}
    {spec : ExtCallSpec} {r : String} {tE : Expr} {aEs : List Expr} {tw : Word}
    {aws : List Word} (h : StaticCallSetup oracle fields lm errs w0 st1 d1 spec r tE aEs tw aws)
    (gas : Nat) (hP : 96 ≤ (d1.world.memory 64).val)
    (hRoom : (d1.world.memory 64).val + 4 + 32 * aws.length ≤ 2 ^ 256) (bump : Nat)
    (W : Verity.ContractState)
    (hW : W = preparedWorld d1.world (d1.world.memory 64).val spec.selector bump
      (aws.map (·.val))) :
    toByteRequest { isStatic := true, caller := st1.txEnv.thisAddress.val
                    target := tw.val % 2 ^ 160, calldata := extCalldata spec aws } gas =
      { kind := .staticcall, caller := W.thisAddress.val, target := tw.val % 2 ^ 160
        value := 0, gas
        calldata := (List.range (4 + aEs.length * 32)).map fun i =>
          UInt8.ofNat (W.physicalByte ((d1.world.memory 64).val + i)).val } := by
  subst hW
  obtain ⟨m, hm⟩ := preparedWorld_eq_install d1.world (d1.world.memory 64).val spec.selector bump
    (aws.map (·.val))
  have hThis : (preparedWorld d1.world (d1.world.memory 64).val spec.selector bump
      (aws.map (·.val))).thisAddress.val = st1.txEnv.thisAddress.val := by
    rw [hm]; exact h.ref.txEnv_aligned.thisAddress_eq.symm
  have hVals : ∀ v ∈ aws.map (·.val), v < 2 ^ 256 := by
    intro v hv; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv; exact w.isLt
  have hCd := transport_calldata d1.world (d1.world.memory 64).val spec.selector bump
    (aws.map (·.val)) h.sel hP (by simpa using hRoom) hVals
  rw [List.length_map, ← h.len] at hCd
  have hEnc : extCalldata spec aws = selectorBytes spec.selector ++
      (aws.map (·.val)).flatMap Denote.wordBytes := by
    simp only [extCalldata, h.clean, List.flatMap_map]
  simp only [toByteRequest, ↓reduceIte, hThis, hEnc, hCd]

theorem copy_install (w : Verity.ContractState) (m : DenoteMemory.Memory)
    (src : Nat → DenoteMemory.Byte) (p : Nat) :
    ∃ m', (w.installPhysicalMemory m).copyPhysicalMemory src p 0 32 = w.installPhysicalMemory m' :=
  ⟨_, rfl⟩

/-- A successful static call with a complete return word. -/
theorem staticCall_success_long {oracle : DenoteOracle} {fields : List Field} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {st1 : SolState} {d1 : DenoteState}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas k : Nat}
    {out r : String} {ty : SolType} {tail : List Stmt} {data : List UInt8}
    {touched : List Verity.StorageKey} {W : Verity.ContractState} {m : DenoteMemory.Memory}
    (hRef1 : SolStateRefinesDenote lm errs st1 d1 w0) (hInv : CallInv A gas k d1)
    (hk : k < 2 ^ 16) (hTail : staticWordTail r ty = some tail) (hOut : out.isEmpty = false)
    (hDisj : lm.disjointTarget r) (hLong : ¬ data.length < 32)
    (hW : W = d1.world.installPhysicalMemory m) (hWc : Coherent W) {bump : Nat}
    (hW64 : W.memory 64 = Verity.Core.Uint256.ofNat bump)
    (hB1 : (d1.world.memory 64).val ≤ bump) (hB2 : bump ≤ (d1.world.memory 64).val + 2 ^ 16) :
    let p := (d1.world.memory 64).val
    let world := W.copyPhysicalMemory (Denote.rawPhysicalByte data) p 0 32
    let next : DenoteState :=
      { d1 with world := { world with rawReturndata := some data }
                bindings := Denote.bindValue (Denote.bindValue d1.bindings r 0) r (world.memory p).val
                byteCallAccesses := d1.byteCallAccesses ++ touched }
    CallStepOk st1.exec.contractAddress (lm.insert out r) errs w0 A gas (k + 1) st1
      (match decodeReturn [ty] data with
        | none => .rev [] st1.exec.checkpoint
        | some ws => .cont { st1 with exec := bindOuts st1.exec [out] ws })
      (Denote.execStmtList oracle fields next tail) := by
  intro p world next
  have hv : (world.memory p).val = (abiWordAt data 0).val :=
    copied_word_eq_abiWordAt W data p (by omega)
  have hLook : Denote.lookupValue next.bindings r = (abiWordAt data 0).val := by
    rw [← hv]; simp [next, Denote.lookupValue, Denote.bindValue]
  rw [decodeReturn_single hLong, staticWordTail_exec hTail next _ hLook]
  by_cases hR : ty.inRange (abiWordAt data 0) = true
  · simp only [hR, ↓reduceIte, bindOuts_single _ hOut]
    obtain ⟨m', hm'⟩ := copy_install d1.world m (Denote.rawPhysicalByte data) p
    have hWorld : world = d1.world.installPhysicalMemory m' := by
      show W.copyPhysicalMemory _ p 0 32 = _; rw [hW]; exact hm'
    refine ⟨⟨next, rfl, ?_⟩, ⟨by simp, rfl, rfl⟩, ?_, fun _ _ h => by cases h⟩
    · have hN := next_refines hRef1 (out := out) hDisj (abiWordAt data 0) hWorld (some data)
        (d1.byteCallAccesses ++ touched)
      simp only [next, hv]; exact hN
    · intro d' hd'; cases hd'
      refine next_inv hInv hk hB1 hB2 next rfl rfl (coherent_install_with _ _ _) ?_
      show (W.copyPhysicalMemory _ p 0 32).memory 64 = _
      rw [copy_memory_64 W _ p (by have := hInv.ptr_lo; omega) hWc, hW64]
  · simp only [hR, Bool.false_eq_true, ↓reduceIte]
    exact callStepOk_rev hRef1.checkpointMatches

/-- SolAST's side of a typed static call once the environment answered. -/
def staticSolOutcome (st1 : SolState) (out : String) (ty : SolType) : ExtResponse → SolOutcome
  | .failure data => .rev data st1.exec.checkpoint
  | .success data _ =>
      match decodeReturn [ty] data with
      | none => .rev [] st1.exec.checkpoint
      | some ws => .cont { st1 with exec := bindOuts st1.exec [out] ws }

/-- The model's side of a typed static call once the adversary answered. -/
def staticModelOutcome (oracle : DenoteOracle) (fields : List Field) (d1 : DenoteState)
    (r : String) (W : Verity.ContractState) (tail : List Stmt)
    (resp : ByteExternalCall.Response Verity.ContractState Verity.StorageKey) :
    Denote.StmtOutcome :=
  match staticWordOutcome { d1 with bindings := Denote.bindValue d1.bindings r 0, world := W }
      (d1.world.memory 64).val r
      { success := resp.succeeded, world := resp.commit W, returndata := resp.returndata
        touched := resp.accesses } with
  | .continue next => Denote.execStmtList oracle fields next tail
  | .stop next => .stop next
  | .return v next => .return v next
  | .revert => .revert
  | .revertWithData data => .revertWithData data

/-- The cases of the callee's answer, once both sides made the same request. -/
theorem staticCall_cases {oracle : DenoteOracle} {fields : List Field} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {st1 : SolState} {d1 : DenoteState}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas k : Nat}
    {out r : String} {ty : SolType} {tail : List Stmt} {req : ByteExternalCall.Request}
    (hRef1 : SolStateRefinesDenote lm errs st1 d1 w0) (hInv : CallInv A gas k d1)
    (hk : k < 2 ^ 16) (hTail : staticWordTail r ty = some tail) (hOut : out.isEmpty = false)
    (hDisj : lm.disjointTarget r) {W : Verity.ContractState} {m : DenoteMemory.Memory}
    (hm : W = d1.world.installPhysicalMemory m) (hWc : Coherent W) {bump : Nat}
    (hW64 : W.memory 64 = Verity.Core.Uint256.ofNat bump)
    (hB1 : (d1.world.memory 64).val ≤ bump) (hB2 : bump ≤ (d1.world.memory 64).val + 2 ^ 16)
    (hKind : req.kind = .staticcall) (er : ExtResponse)
    (resp : ByteExternalCall.Response Verity.ContractState Verity.StorageKey)
    (hResp : ExtResponseAgrees true st1 W er resp) (hValid : resp.valid req W) :
    CallStepOk st1.exec.contractAddress (lm.insert out r) errs w0 A gas (k + 1) st1
      (staticSolOutcome st1 out ty er) (staticModelOutcome oracle fields d1 r W tail resp) := by
  unfold staticSolOutcome staticModelOutcome
  have hCp := hRef1.checkpointMatches
  cases er with
  | failure data =>
      cases resp with
      | success _ _ _ => exact hResp.elim
      | revert data' t => cases (hResp : data = data'); exact callStepOk_rev hCp
      | exceptional t => cases (hResp : data = []); exact callStepOk_rev hCp
  | success data post =>
      cases resp with
      | revert _ _ => exact hResp.elim
      | exceptional _ => exact hResp.elim
      | success w' data' t =>
          cases (hResp.1 : data = data')
          cases (hValid hKind : w' = W)
          by_cases hShort : data.length < 32
          · simp only [staticWordOutcome, ByteExternalCall.Response.succeeded,
              ByteExternalCall.Response.returndata, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hShort, decodeReturn_single_short hShort]
            exact callStepOk_rev hCp
          · simp only [staticWordOutcome, ByteExternalCall.Response.succeeded,
              ByteExternalCall.Response.returndata, ByteExternalCall.Response.commit,
              ByteExternalCall.Response.accesses, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hShort]
            exact staticCall_success_long hRef1 hInv hk hTail hOut hDisj hShort hm hWc hW64 hB1 hB2

/-- One typed static call, from the state after its operands: both sides make the same
    request; failure, short data and rejected words revert alike; otherwise both bind the
    decoded word. -/
theorem staticCall_after_args {oracle : DenoteOracle} {fields : List Field} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {st1 : SolState} {d1 : DenoteState}
    {spec : ExtCallSpec} {r : String} {tE : Expr} {aEs : List Expr} {tw : Word}
    {aws : List Word} {env : ExtCallEnv}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas k : Nat}
    {out : String} {ty : SolType} {tail : List Stmt} {mod : Compiler.ECM.ExternalCallModule}
    (hAgree : AdversaryAgrees env A gas)
    (h : StaticCallSetup oracle fields lm errs w0 st1 d1 spec r tE aEs tw aws)
    (hInv : CallInv A gas k d1) (hk : k < 2 ^ 16)
    (hS : spec.isStatic = true) (hRet : spec.retTys = [ty])
    (hTail : staticWordTail r ty = some tail)
    (hBT : mod.byteTransport = some (.staticUint256 r spec.selector aEs.length))
    (hMod : (mod == Compiler.ECM.SolidityStaticCall.uint256Module r spec.selector aEs.length) =
      true)
    (hOut : out.isEmpty = false) (hDisj : lm.disjointTarget r) :
    CallStepOk st1.exec.contractAddress (lm.insert out r) errs w0 A gas (k + 1) st1
      (evalExtCall env st1 [out] spec tw aws)
      (Denote.execStmtList oracle fields d1 (.ecm mod (tE :: aEs) :: tail)) := by
  have hLo := hInv.ptr_lo
  have hHi := hInv.ptr_hi
  have hKK : 2 ^ 16 * k ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_left _ (Nat.le_of_lt hk)
  have hFew := h.few
  have hLenA := h.len
  let p := (d1.world.memory 64).val
  let bump := p + ((4 + aEs.length * 32 + 31) / 32) * 32
  let W := preparedWorld d1.world p spec.selector bump (aws.map (·.val))
  let sreq : ExtRequest := { isStatic := true, caller := st1.txEnv.thisAddress.val
                             target := tw.val % 2 ^ 160, calldata := extCalldata spec aws }
  have hReq := staticCall_request h gas (by omega) (by omega) bump W rfl
  obtain ⟨m, hm⟩ := preparedWorld_eq_install d1.world p spec.selector bump (aws.map (·.val))
  have hCpl : ExtCallCoupled st1 W := by
    show ExtCallCoupled st1 (preparedWorld _ _ _ _ _); rw [hm]; exact coupled_of_refines h.ref m
  have hExec := execStmt_staticUint256_atoms (oracle := oracle) (fields := fields) hBT hMod
    hInv.adv h.sel hInv.gas_eq h.atoms h.avoid h.eval W rfl _ hReq (hAgree.accepts sreq st1 W hCpl)
  rw [Proofs.ControlFlow.execStmtList_cons, hExec,
    evalExtCall_staticWord env st1 out spec tw aws hS hRet]
  simp only [ByteExternalCall.execute]
  exact staticCall_cases (req := toByteRequest sreq gas) h.ref hInv hk hTail hOut hDisj hm
    (PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _)
    (PhysicalMemory.writePhysicalMemoryValue_at _ _ _) (by omega) (by omega)
    (by simp [toByteRequest, sreq]) _ _ (hAgree.responds sreq st1 W hCpl)
    (A.valid (toByteRequest sreq gas) W)

/-! ## The static call rule: soundness -/

theorem solEvalExprList_cons_ok {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st st1 : SolState} {e : SolExpr} {es : List SolExpr}
    {ws : List Word} (h : evalExprList fuel c oracle assumed st (e :: es) = .ok ws st1) :
    ∃ w ws' st0, (evalExpr fuel c oracle assumed st e).toOne = .ok w st0 ∧
      evalExprList fuel c oracle assumed st0 es = .ok ws' st1 ∧ ws = w :: ws' := by
  rw [evalExprList_cons] at h
  cases h1 : (evalExpr fuel c oracle assumed st e).toOne with
  | rev _ _ | outOfFuel => rw [h1] at h; cases h
  | ok w st0 =>
      rw [h1] at h; dsimp only at h
      cases h2 : evalExprList fuel c oracle assumed st0 es with
      | rev _ _ | outOfFuel => rw [h2] at h; cases h
      | ok ws' st2 =>
          rw [h2] at h; injection h with hW hS; subst hW hS
          exact ⟨w, ws', st0, rfl, h2, rfl⟩

theorem solEvalExprList_length {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} :
    ∀ {st st1 : SolState} {es : List SolExpr} {ws : List Word},
      evalExprList fuel c oracle assumed st es = .ok ws st1 → ws.length = es.length
  | _, _, [], ws, h => by rw [evalExprList_nil] at h; injection h with h; subst h; rfl
  | _, _, e :: es, ws, h => by
      obtain ⟨w, ws', _, _, h2, rfl⟩ := solEvalExprList_cons_ok h
      simp [solEvalExprList_length h2]

theorem denoteEvalExprList_length {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} :
    ∀ {es : List Expr} {vs : List Nat}, Denote.evalExprList oracle fields d es = some vs →
      vs.length = es.length
  | [], vs, h => by simp only [Denote.evalExprList, Option.some.injEq] at h; subst h; rfl
  | e :: es, vs, h => by
      simp only [Denote.evalExprList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, _, vs', hvs, rfl⟩ := h
      simp [denoteEvalExprList_length hvs]

/-- Arguments evaluated by expressions that are always clean at their ABI types are encoded
    unchanged (`solExprAlwaysCleanFor`). -/
theorem extArgs_clean {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} :
    ∀ {tys : List SolType} {es : List SolExpr} {st st1 : SolState} {ws : List Word},
      tys.length = es.length →
      (tys.zip es).all (fun (t, a) => solExprAlwaysCleanFor t a) = true →
      evalExprList fuel c oracle assumed st es = .ok ws st1 →
      List.zipWith SolType.clean tys ws = ws
  | [], [], _, _, ws, _, _, h => by
      rw [evalExprList_nil] at h; cases h; rfl
  | t :: tys, e :: es, _, _, ws, hLen, hAll, h => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      obtain ⟨w, ws', _, h1, h2, rfl⟩ := solEvalExprList_cons_ok h
      simp only [List.zipWith_cons_cons, solExprAlwaysCleanFor_sound hAll.1 h1,
        extArgs_clean (Nat.succ.inj hLen) hAll.2 h2]
  | [], _ :: _, _, _, _, hLen, _, _ => by cases hLen
  | _ :: _, [], _, _, _, hLen, _, _ => by cases hLen

theorem callStepOk_transfer {lmapOut : LocalMap} {errs : List ErrorDef}
    {w0 : Verity.ContractState}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas k' : Nat}
    {sState st1 : SolState} {sOut : SolOutcome} {dOut : Denote.StmtOutcome}
    (h : CallStepOk st1.exec.contractAddress lmapOut errs w0 A gas k' st1 sOut dOut)
    (hAddr : st1.exec.contractAddress = sState.exec.contractAddress)
    (hTx : st1.txEnv = sState.txEnv) (hUnc : st1.inUnchecked = sState.inUnchecked) :
    CallStepOk sState.exec.contractAddress lmapOut errs w0 A gas k' sState sOut dOut := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hAddr ▸ h1, ?_, h3, h4⟩
  cases sOut with
  | cont s' => exact ⟨h2.1.trans hAddr, h2.2.1.trans hTx, h2.2.2.trans hUnc⟩
  | ret v s' => exact ⟨h2.1.trans hAddr, h2.2.1.trans hTx, h2.2.2.trans hUnc⟩
  | rev _ _ | outOfFuel => trivial

/-- The unpacked side conditions of the static call rule. -/
theorem staticCallConds_spec {spec : ExtCallSpec} {args : List SolExpr} {out r : String}
    {mod : Compiler.ECM.ExternalCallModule} {margs : List Expr} {lmap : LocalBindings}
    (h : staticCallConds spec args out r mod margs lmap = true) :
    spec.isStatic = true ∧ spec.selector < 2 ^ 32 ∧ spec.argTys.length = args.length ∧
      args.length ≤ 16 ∧ mod.byteTransport = some (.staticUint256 r spec.selector args.length) ∧
      (mod == Compiler.ECM.SolidityStaticCall.uint256Module r spec.selector args.length) = true ∧
      (∀ e ∈ margs, isAtom e = true) ∧ (∀ e ∈ margs, atomAvoids r e = true) ∧
      (spec.argTys.zip args).all (fun (t, a) => solExprAlwaysCleanFor t a) = true ∧
      out.isEmpty = false ∧ lmap.disjointTarget r = true := by
  simp only [staticCallConds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, List.all_eq_true.mpr h9, h10, h11⟩

/-- The static call rule once target and arguments evaluated and the prelude ran. -/
theorem staticWordCall_ok {fields : List Field} {c : SolContract} {errs : List ErrorDef}
    {oracle : DenoteOracle} {assumed : AssumedSemantics} {w0 : Verity.ContractState}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas : Nat}
    (hAgree : AdversaryAgrees assumed.ext A gas) {lmap : LocalBindings} {fuel : Nat}
    {out : String} {spec : ExtCallSpec} {args : List SolExpr} {ty : SolType}
    {tail : List Stmt} {mod : Compiler.ECM.ExternalCallModule} {tE : Expr} {aEs : List Expr}
    {r : String} {st0 st1 : SolState} {d1 : DenoteState} {k : Nat} {tw : Word}
    {aws : List Word} (hk : k < 2 ^ 16) (hRet : spec.retTys = [ty])
    (hTail : staticWordTail r ty = some tail)
    (hConds : staticCallConds spec args out r mod (tE :: aEs) lmap = true)
    (hRef1 : SolStateRefinesDenote lmap.toLocalMap errs st1 d1 w0) (hInv1 : CallInv A gas k d1)
    (hArgsE : evalExprList fuel c oracle assumed st0 args = .ok aws st1)
    (hVals : Denote.evalExprList oracle fields d1 (tE :: aEs) =
      some ((tw :: aws).map (·.val))) :
    CallStepOk st1.exec.contractAddress (lmap.insert out r).toLocalMap errs w0 A gas (k + 1) st1
      (evalExtCall assumed.ext st1 [out] spec tw aws)
      (Denote.execStmtList oracle fields d1 (.ecm mod (tE :: aEs) :: tail)) := by
  obtain ⟨hS, hSel, hArgTys, hFew, hBT, hMod, hAtoms, hAvoid, hCleanAll, hOut, hDisj⟩ :=
    staticCallConds_spec hConds
  have hLenArgs := solEvalExprList_length hArgsE
  have hLenM := denoteEvalExprList_length hVals
  simp only [List.length_map, List.length_cons, Nat.succ.injEq] at hLenM
  have hSetup : StaticCallSetup oracle fields lmap.toLocalMap errs w0 st1 d1 spec r tE aEs tw aws :=
    ⟨hRef1, hSel, hLenM.symm, by omega, hAtoms, hAvoid, hVals,
      extArgs_clean hArgTys hCleanAll hArgsE⟩
  have hLenE : aEs.length = args.length := by omega
  rw [← hLenE] at hBT hMod
  rw [LocalBindings.toLocalMap_insert]
  exact staticCall_after_args (env := assumed.ext) hAgree hSetup hInv1 hk hS hRet hTail hBT hMod
    hOut (LocalBindings.disjointTarget_sound hDisj)

/-- **Static call rule, soundness.** A checked `out = I(target).f(args)` (one-word `view`
    call) refines the model's operand prelude, transport and validation, given the environment
    agreement and the call-boundary invariant. -/
theorem staticWordCall_sound {fields : List Field} {c : SolContract} {errs : List ErrorDef}
    {oracle : DenoteOracle} {assumed : AssumedSemantics} {rawField : String}
    {w0 : Verity.ContractState} (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas : Nat}
    (hAgree : AdversaryAgrees assumed.ext A gas)
    {inU : Bool} {lmap lmapOut : LocalBindings} {fuel : Nat} {s : SolStmt} {vs : List Stmt}
    {cc : StaticCallCert} (ib : Option (List SolStmt))
    (hRaw : certUsesRawStorageExprList cc.argCerts = true → HasRawStorageField fields rawField)
    (hAss : AssumedConsistentExprList assumed c errs oracle fields w0 cc.argCerts)
    (hChk : checkStaticWordCall fields c errs rawField inU lmap fuel s vs cc = some lmapOut)
    (sState : SolState) (dState : DenoteState) (k : Nat) (hk : k < 2 ^ 16)
    (hIn : sState.inUnchecked = inU)
    (hRef : SolStateRefinesDenote lmap.toLocalMap errs sState dState w0)
    (hInv : CallInv A gas k dState) :
    CallStepOk sState.exec.contractAddress lmapOut.toLocalMap errs w0 A gas (k + 1) sState
      (evalStmtList fuel c oracle assumed ib sState [s])
      (Denote.execStmtList oracle fields dState vs) := by
  obtain ⟨out, spec, target, args, ty, tail, pre, mod, margs, rfl, hRet, hTail, rfl, hConds,
    hPre, hVer, rfl⟩ := checkStaticWordCall_spec hChk
  have hL := checkExprCertListExplicit_sound fields c oracle assumed rawField w0 hK hM
    cc.argCerts inU lmap fuel (target :: args) pre margs hRaw hAss hVer sState dState hIn hRef
  rw [Proofs.ControlFlow.evalStmtList_singleton, evalStmt_extCall,
    Proofs.ControlFlow.execStmtList_append]
  cases hE : evalExprList fuel c oracle assumed sState (target :: args) with
  | rev bytes cp => rw [hE] at hL; rw [hL.1]; exact callStepOk_rev hL.2
  | outOfFuel => rw [hE] at hL; exact hL.elim
  | ok ws st1 =>
      rw [hE] at hL
      obtain ⟨hAddr, hTx, hUnc, d1, hPreEx, hRef1, hVals⟩ := hL
      rw [hPreEx]
      obtain ⟨tw, aws, st0, _, hArgsE, rfl⟩ := solEvalExprList_cons_ok hE
      obtain ⟨tE, aEs, rfl⟩ : ∃ tE aEs, margs = tE :: aEs := by
        cases margs with
        | nil => have := denoteEvalExprList_length hVals; simp at this
        | cons tE aEs => exact ⟨tE, aEs, rfl⟩
      have hInv1 := hInv.of_plainFrame
        (execStmtList_plainFrame oracle fields dState pre d1 hPre hPreEx)
      exact callStepOk_transfer (staticWordCall_ok hAgree hk hRet hTail hConds hRef1 hInv1 hArgsE
        hVals) hAddr hTx hUnc

end Compiler.Proofs.SolidityImport.SolAST.ExtCall
