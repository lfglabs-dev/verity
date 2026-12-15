import VeritySolidCore.Direct.Bytes.StaticCallRuleE2

/-!
# Rule E3b: Empty-calldata native value transfer (`ValueCallRuleE3`)

Proves `stmtListOKA_emptyValueCall`, matching Solidity's low-level native value transfer
`(bool success, ) = to.call{value: amount}("")` — lowered in Verity as a 0-byte FMP
allocation + `ECM[yulMemoryValueCall]` + `letVar success r`, and in SolidCore as
`varDecl .bool success none`, `varDecl (.tuple [.bool, .bytesCalldata]) tmp (some (lowLevelCall ...))`,
`assignTuple [some (.var success), none] (.var tmp)` — followed by a request-free `LC` tail.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CallBytes
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (Query ExternalRequest OpenWorld CallRequest CallResponse)

set_option autoImplicit false

/-- EVM balance-check faithfulness for nonzero-value low-level calls: when the caller's
    native balance is strictly below the transferred `value`, the host returns
    `success = false` and echoes `ow`. Vacuously true when `cr.transferValue = 0`. -/
def ValueCallFaithful (self : Nat) (ans : Answerer) : Prop :=
  ∀ (w : Verity.ContractState) (ow : OpenWorld)
    (r : ByteExternalCall.Request) (cr : CallRequest),
    WorldRel self w ow → ReqImage r (.external ow (.call cr)) →
    w.selfBalance.val < u256ToWord cr.transferValue →
    (ans (.external ow (.call cr))).success = false ∧
    (ans (.external ow (.call cr))).postWorld = ow

/-! ## Helper 1: 0-byte FMP allocation prefix in Verity model -/

/-- Model 6-statement 0-byte FMP allocation prefix for empty calldata `""`. -/
def zeroAllocMStmts (p p' ptr : String) : List MStmt :=
  [ .letVar p (.mload (.literal 64)),
    .letVar p' (.add (.localVar p) (.literal 0)),
    .ite (.le (.localVar p') (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
    .ite (.ge (.localVar p') (.localVar p)) [] [.panicCode (.literal 65)],
    .mstore (.literal 64) (.localVar p'),
    .letVar ptr (.localVar p) ]

private theorem add_zero_u256_val (x : Verity.Core.Uint256) :
    ((Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo 0).toUint256 + x).val = x.val := by
  have h0 : (Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo 0).toUint256 = 0 := by decide
  rw [h0, Verity.Core.Uint256.zero_add]

private theorem execStmtList_zeroAlloc {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {p p' ptr : String}
    (hne : p ≠ p') (hcap : (d.world.memory 64).val ≤ 18446744073709551615) :
    ∃ d1, execStmtList oracle fields d (zeroAllocMStmts p p' ptr) = .continue d1 ∧
      d1.world = d.world.writePhysicalMemoryValue 64 (d.world.memory 64) ∧
      d1.bindings = bindValue (bindValue (bindValue d.bindings p (d.world.memory 64).val)
        p' (d.world.memory 64).val) ptr (d.world.memory 64).val ∧
      d1.byteCallAdversary = d.byteCallAdversary ∧ d1.byteCallGas = d.byteCallGas ∧
      d1.immutable = d.immutable ∧ d1.selector = d.selector ∧ d1.errors = d.errors := by
  set fmp := (d.world.memory 64).val
  have hfmp256 : fmp < 2 ^ 256 := Nat.lt_of_le_of_lt hcap (by decide)
  have hmax : wordNormalize 18446744073709551615 = 18446744073709551615 := by decide
  have h64 : wordNormalize 64 = 64 := by decide
  have hadd := add_zero_u256_val (d.world.memory 64)
  have hmEq : Verity.Core.Uint256.ofNat fmp = d.world.memory 64 := by
    apply Verity.Core.Uint256.ext; simp [fmp]
  have hcap' : (d.world.memory 64).val ≤ 18446744073709551615 := hcap
  refine ⟨{ d with
    world := d.world.writePhysicalMemoryValue 64 (d.world.memory 64),
    bindings := bindValue (bindValue (bindValue d.bindings p fmp) p' fmp) ptr fmp },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [zeroAllocMStmts, execStmtList, execStmt, Denote.evalExpr,
    lookupValue_bindValue_ne _ _ hne, hadd, hmax, hcap', h64, Denote.boolWord, fmp, hmEq]

/-- Pattern-match the 6-statement zero-length memory-allocation prefix `zeroAllocMStmts`. -/
def matchZeroAllocMStmts? : List MStmt → Option (String × String × String × List MStmt)
  | .letVar p (.mload (.literal 64)) ::
    .letVar p' (.add (.localVar p1) (.literal 0)) ::
    .ite (.le (.localVar p'1) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)] ::
    .ite (.ge (.localVar p'2) (.localVar p2)) [] [.panicCode (.literal 65)] ::
    .mstore (.literal 64) (.localVar p'3) ::
    .letVar ptr (.localVar p3) :: rest =>
      if p1 == p && p2 == p && p3 == p && p'1 == p' && p'2 == p' && p'3 == p' then
        some (p, p', ptr, rest)
      else none
  | _ => none

theorem matchZeroAllocMStmts?_eq {ms rest : List MStmt} {p p' ptr : String}
    (h : matchZeroAllocMStmts? ms = some (p, p', ptr, rest)) :
    ms = zeroAllocMStmts p p' ptr ++ rest := by
  unfold matchZeroAllocMStmts? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases h; rfl
    · cases h
  · cases h

/-! ## Helper 2: `YulMemoryValueCall` with empty calldata and 0-byte output -/

private theorem reqImage_emptyValueCall {ctx : Context} {ow : OpenWorld}
    {targetW valW gas : Nat} (ht : targetW < 2 ^ 160) :
    ReqImage
      { kind := .call, caller := ctx.self, target := targetW % 2 ^ 160,
        value := valW, calldata := [], gas := gas }
      (.external ow (.call (buildCallRequest ctx .call targetW [] valW none))) := by
  have hmod : targetW % 1461501637330902918203684832716283019655932542976 = targetW :=
    Nat.mod_eq_of_lt ht
  simp [ReqImage, kindImage, lowLevelKindToCallKind, buildCallRequest, wordToAddress, hmod, bytesToByteArray]

/-- A world that keeps the caller's storage words and every account's code is still related: the
balance a value-carrying call debits is not part of `WorldRel`. -/
private theorem worldRel_of_eq_storage_code_balance {self : Nat} {w w' : Verity.ContractState}
    {ow : OpenWorld} (hwr : WorldRel self w ow)
    (hs : w'.storageWords = w.storageWords)
    (hc : ∀ a, (w'.accountWorld a).code = (w.accountWorld a).code) :
    WorldRel self w' ow := by
  obtain ⟨hself, hcode⟩ := hwr
  exact ⟨fun s hs256 => by rw [hs]; exact hself s hs256,
         fun a ha160 => by rw [hc a]; exact hcode a ha160⟩

private theorem worldRel_paid {self : Nat} {w : Verity.ContractState} {ow : OpenWorld}
    (target val : Nat) (h : WorldRel self w ow) :
    WorldRel self (if (target % 2 ^ 160 == w.thisAddress.val) = true then w
      else
        let debit := Verity.Core.Uint256.ofNat val
        let account := w.accountWorld w.thisAddress
        { w with
          selfBalance := w.selfBalance - debit
          accountWorld := Verity.Core.AccountWorld.write w.accountWorld w.thisAddress
            { account with
              balance := if account.balance.val < val then 0 else account.balance - debit } }) ow := by
  split
  · exact h
  · refine worldRel_of_eq_storage_code_balance h rfl ?_
    intro a
    by_cases same : a = w.thisAddress
    · subst same
      simp [Verity.Core.AccountWorld.write]
    · simp [Verity.Core.AccountWorld.write, same]

private theorem envFixed_of_eq_fields {d0 d1 d2 : DenoteState} (hEnv : EnvFixed d0 d1)
    (hs : d2.world.sender = d1.world.sender) (hth : d2.world.thisAddress = d1.world.thisAddress)
    (htx : d2.world.txOrigin = d1.world.txOrigin) (hch : d2.world.chainId = d1.world.chainId)
    (hmv : d2.world.msgValue = d1.world.msgValue) (hts : d2.world.blockTimestamp = d1.world.blockTimestamp)
    (hbn : d2.world.blockNumber = d1.world.blockNumber) (hbf : d2.world.baseFee = d1.world.baseFee)
    (hgp : d2.world.gasPrice = d1.world.gasPrice) (himm : d2.immutable = d1.immutable) :
    EnvFixed d0 d2 :=
  ⟨(congrArg (·.val) hs).trans hEnv.sender, (congrArg (·.val) hth).trans hEnv.this,
   (congrArg (·.val) htx).trans hEnv.origin, (congrArg (·.val) hch).trans hEnv.chain,
   (congrArg (·.val) hmv).trans hEnv.value, (congrArg (·.val) hts).trans hEnv.ts,
   (congrArg (·.val) hbn).trans hEnv.bn, (congrArg (·.val) hbf).trans hEnv.base,
   (congrArg (·.val) hgp).trans hEnv.gas, fun n => by rw [himm]; exact hEnv.imm n⟩

private theorem execStmt_yulMemValCall (oracle : DenoteOracle) (fields : List Field)
    (d : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (r : String) (args : List MExpr)
    (hBT : mod.byteTransport = some (.yulMemoryValueCall r)) :
    execStmt oracle fields d (.ecm mod args) =
      (match executeByteYulMemoryValueCall oracle fields d mod r args with
       | .ok (o, _) => o | .error _ => .revert) := by
  simp [execStmt, hBT]; rfl

private theorem u256ToWord_wordToU256 {w : Nat} (hw : w < 2 ^ 256) :
    u256ToWord (wordToU256 w) = w := by
  simp only [u256ToWord, wordToU256, EvmYul.UInt256.ofNat]
  exact Nat.mod_eq_of_lt hw

private theorem model_emptyValueCall_lowBal {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {d0 d1 : DenoteState} {ow : OpenWorld} {mod : Compiler.ECM.ExternalCallModule}
    {r successVar : String} {targetE valE ptrE : MExpr} {targetW valW ptrW : Nat}
    (hBT : mod.byteTransport = some (.yulMemoryValueCall r))
    (hMod : (mod == Compiler.ECM.YulMemoryValueCall.module r) = true)
    (hEnv : EnvFixed d0 d1) (hwr : WorldRel X.ctx.self d1.world ow)
    (hadv : d1.byteCallAdversary = some A) (hgas : d1.byteCallGas = some gas)
    (hEval6 : Denote.evalExprList X.oracle X.fields d1
      [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0] =
      some [targetW, valW, ptrW, 0, 0, 0])
    (hv256 : valW < 2 ^ 256) (hbal : d1.world.selfBalance.val < valW)
    (hReq : ReqImage (ByteExternalCall.Request.mk .call d1.world.thisAddress.val
        (targetW % 2 ^ 160) valW [] gas)
      (.external ow (.call (buildCallRequest X.ctx .call targetW [] valW none))))
    (hVF : ValueCallFaithful X.ctx.self ans) :
    let a := ans (.external ow (.call (buildCallRequest X.ctx .call targetW [] valW none)))
    ∃ d2, execStmtList X.oracle X.fields d1
        [ .ecm mod [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0],
          .letVar successVar (.localVar r) ] = .continue d2 ∧
      d2.bindings = bindValue (bindValue d1.bindings r (if a.success then 1 else 0))
        successVar (if a.success then 1 else 0) ∧
      WorldRel X.ctx.self d2.world a.postWorld ∧ EnvFixed d0 d2 ∧
      d2.world.events = d1.world.events ∧ d2.errors = d1.errors := by
  intro a
  have hcrVal : u256ToWord (buildCallRequest X.ctx .call targetW [] valW none).transferValue = valW := by
    simpa [buildCallRequest] using u256ToWord_wordToU256 hv256
  obtain ⟨hSucc, hPost⟩ := hVF d1.world ow _ _ hwr hReq (by rw [hcrVal]; exact hbal)
  let w2 : Verity.ContractState := { d1.world with rawReturndata := some [] }
  let d2 : DenoteState := { d1 with world := w2, bindings := bindValue (bindValue d1.bindings r 0) successVar 0 }
  refine ⟨d2, ?_, ?_, ?_, envFixed_of_eq_fields hEnv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
  · rw [execStmtList, execStmt_yulMemValCall _ _ _ _ _ _ hBT]
    simp only [executeByteYulMemoryValueCall, hMod, ↓reduceIte, hadv, hgas, hEval6,
      Nat.lt_irrefl, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, hbal,
      bind, pure, Except.pure, Except.bind, execStmtList, execStmt, Denote.evalExpr]
    rw [← hadv, ← hgas, lookupValue_bindValue_eq]
  · simp [d2, a, hSucc]
  · rw [show a.postWorld = ow from hPost]; exact worldRel_of_eq_storage_code hwr rfl rfl

private theorem paid_fields_eq (w : Verity.ContractState) (targetW valW : Nat) :
    let paid := if (targetW % 2 ^ 160 == w.thisAddress.val) = true then w
      else
        let debit := Verity.Core.Uint256.ofNat valW
        let account := w.accountWorld w.thisAddress
        { w with
          selfBalance := w.selfBalance - debit
          accountWorld := Verity.Core.AccountWorld.write w.accountWorld w.thisAddress
            { account with
              balance := if account.balance.val < valW then 0 else account.balance - debit } }
    paid.events = w.events ∧ paid.sender = w.sender ∧ paid.thisAddress = w.thisAddress ∧
    paid.txOrigin = w.txOrigin ∧ paid.chainId = w.chainId ∧ paid.msgValue = w.msgValue ∧
    paid.blockTimestamp = w.blockTimestamp ∧ paid.blockNumber = w.blockNumber ∧
    paid.baseFee = w.baseFee ∧ paid.gasPrice = w.gasPrice := by
  dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem model_emptyValueCall_okBal_step {X : DCtx} {A : Adv} {gas : Nat}
    {d1 : DenoteState} {mod : Compiler.ECM.ExternalCallModule} {r successVar : String}
    {targetE valE ptrE : MExpr} {targetW valW ptrW : Nat} {succ : Bool}
    (hBT : mod.byteTransport = some (.yulMemoryValueCall r))
    (hMod : (mod == Compiler.ECM.YulMemoryValueCall.module r) = true)
    (hadv : d1.byteCallAdversary = some A) (hgas : d1.byteCallGas = some gas)
    (hEval6 : Denote.evalExprList X.oracle X.fields d1
      [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0] = some [targetW, valW, ptrW, 0, 0, 0])
    (hbal : ¬ d1.world.selfBalance.val < valW)
    (paid : Verity.ContractState)
    (hpaid : paid = if (targetW % 2 ^ 160 == d1.world.thisAddress.val) = true then d1.world
      else
        let debit := Verity.Core.Uint256.ofNat valW
        let account := d1.world.accountWorld d1.world.thisAddress
        { d1.world with
          selfBalance := d1.world.selfBalance - debit
          accountWorld := Verity.Core.AccountWorld.write d1.world.accountWorld d1.world.thisAddress
            { account with
              balance := if account.balance.val < valW then 0 else account.balance - debit } })
    (req : ByteExternalCall.Request)
    (hreq : req = ByteExternalCall.Request.mk .call d1.world.thisAddress.val (targetW % 2 ^ 160) valW [] gas)
    (hAcc : A.accepts req paid = true)
    (hObsS : (ByteExternalCall.execute A req paid).success = succ) :
    let obs := ByteExternalCall.execute A req paid
    execStmtList X.oracle X.fields d1
        [.ecm mod [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0], .letVar successVar (.localVar r)] =
      .continue { d1 with
        world := { (if obs.success = true then obs.world else d1.world).copyPhysicalMemory
            (Denote.rawPhysicalByte obs.returndata) 0 0 0 with rawReturndata := some obs.returndata },
        bindings := bindValue (bindValue d1.bindings r (if succ = true then 1 else 0))
          successVar (if succ = true then 1 else 0),
        byteCallAccesses := d1.byteCallAccesses ++ obs.touched } := by
  intro obs
  have hchk : ByteExternalCall.executeChecked A req paid = .ok obs := by
    unfold ByteExternalCall.executeChecked; rw [if_pos hAcc]; rfl
  rw [execStmtList, execStmt_yulMemValCall _ _ _ _ _ _ hBT]
  simp only [executeByteYulMemoryValueCall, hMod, ↓reduceIte, hadv, hgas, hEval6,
    Nat.lt_irrefl, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, hbal,
    List.range_zero, List.map_nil, Nat.zero_min]
  rw [← hpaid, ← hreq, hchk]
  simp only [bind, pure, Except.pure, Except.bind, execStmtList, execStmt, Denote.evalExpr]
  rw [← hadv, ← hgas, hObsS, lookupValue_bindValue_eq]

private theorem model_emptyValueCall_okBal {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {d0 d1 : DenoteState} {ow : OpenWorld} {mod : Compiler.ECM.ExternalCallModule}
    {r successVar : String} {targetE valE ptrE : MExpr} {targetW valW ptrW : Nat}
    (hBT : mod.byteTransport = some (.yulMemoryValueCall r))
    (hMod : (mod == Compiler.ECM.YulMemoryValueCall.module r) = true)
    (hEnv : EnvFixed d0 d1) (hwr : WorldRel X.ctx.self d1.world ow)
    (hadv : d1.byteCallAdversary = some A) (hgas : d1.byteCallGas = some gas)
    (hEval6 : Denote.evalExprList X.oracle X.fields d1
      [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0] = some [targetW, valW, ptrW, 0, 0, 0])
    (hbal : ¬ d1.world.selfBalance.val < valW)
    (hReq : ReqImage (ByteExternalCall.Request.mk .call d1.world.thisAddress.val (targetW % 2 ^ 160) valW [] gas)
      (.external ow (.call (buildCallRequest X.ctx .call targetW [] valW none))))
    (hCorr : EnvCorr X.ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) :
    let a := ans (.external ow (.call (buildCallRequest X.ctx .call targetW [] valW none)))
    ∃ d2, execStmtList X.oracle X.fields d1
        [.ecm mod [targetE, valE, ptrE, .literal 0, .literal 0, .literal 0], .letVar successVar (.localVar r)] = .continue d2 ∧
      d2.bindings = bindValue (bindValue d1.bindings r (if a.success then 1 else 0)) successVar (if a.success then 1 else 0) ∧
      WorldRel X.ctx.self d2.world a.postWorld ∧ EnvFixed d0 d2 ∧
      d2.world.events = d1.world.events ∧ d2.errors = d1.errors := by
  intro a
  set paid := if (targetW % 2 ^ 160 == d1.world.thisAddress.val) = true then d1.world
    else
      let debit := Verity.Core.Uint256.ofNat valW
      let account := d1.world.accountWorld d1.world.thisAddress
      { d1.world with
        selfBalance := d1.world.selfBalance - debit
        accountWorld := Verity.Core.AccountWorld.write d1.world.accountWorld d1.world.thisAddress
          { account with
            balance := if account.balance.val < valW then 0 else account.balance - debit } }
  set req : ByteExternalCall.Request := ByteExternalCall.Request.mk .call d1.world.thisAddress.val (targetW % 2 ^ 160) valW [] gas
  obtain ⟨hAcc, hSucc, _, hOk, hFail⟩ := hCorr paid ow req _ (worldRel_paid targetW valW hwr) hReq
  set obs := ByteExternalCall.execute A req paid
  have hObsS : obs.success = a.success := by simp [obs, ByteExternalCall.execute, hSucc, a]
  refine ⟨_, model_emptyValueCall_okBal_step hBT hMod hadv hgas hEval6 hbal paid rfl req rfl hAcc hObsS, rfl, ?_⟩
  cases hs : (A.respond req paid).succeeded with
  | false =>
      have hObsF : (ByteExternalCall.execute A req paid).success = false := by simp [ByteExternalCall.execute, hs]
      have hpw : a.postWorld = ow := hFail hs
      simp only [hObsF, Bool.false_eq_true, ↓reduceIte, hpw]
      exact ⟨worldRel_of_eq_storage_code hwr rfl rfl, envFixed_of_eq_fields hEnv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, trivial⟩
  | true =>
      obtain ⟨hwr', hfk⟩ := hOk hs; have hEv := hEvA req paid hs; have hTx := hTxA req paid hAcc hs
      have hP := paid_fields_eq d1.world targetW valW
      have hObsT : (ByteExternalCall.execute A req paid).success = true := by simp [ByteExternalCall.execute, hs]
      have hObsW : (ByteExternalCall.execute A req paid).world = (A.respond req paid).commit paid := by simp [ByteExternalCall.execute, hs]
      simp only [hObsT, ↓reduceIte, hObsW]
      exact ⟨worldRel_of_eq_storage_code hwr' rfl rfl, envFixed_of_eq_fields hEnv
        (hfk.env.1.trans hP.2.1) (hfk.env.2.1.trans hP.2.2.1) (hTx.1.trans hP.2.2.2.1)
        (hTx.2.1.trans hP.2.2.2.2.1) (hfk.env.2.2.1.trans hP.2.2.2.2.2.1) (hfk.env.2.2.2.trans hP.2.2.2.2.2.2.1)
        (hTx.2.2.1.trans hP.2.2.2.2.2.2.2.1) (hTx.2.2.2.1.trans hP.2.2.2.2.2.2.2.2.1)
        (hTx.2.2.2.2.trans hP.2.2.2.2.2.2.2.2.2) rfl, hEv.trans hP.1, trivial⟩

/-! ## Helper 3: SolidCore 3-statement low-level value call evaluation -/

private theorem checkMemoryAllocation_zero (ctx : Context) :
    ctx.checkMemoryAllocation 0 = .ok 0 := by
  have h0 : SolidCore.Solidity.Shared.norm 0 = 0 := by decide
  simp only [Context.checkMemoryAllocation, h0, Nat.not_lt_zero, ↓reduceIte]
  cases ctx.memoryAllocationLimit? <;> simp

private theorem exprEvals_newBytes_zero (ctx : Context) (rt : Runtime) :
    ExprEvals ctx rt (.newBytes (.word 0)) (.bytes []) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  have h0 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel]; omega)
  have h0n : SolidCore.Solidity.Shared.norm (normWord 0) = 0 := by decide
  rw [Expr.evalFuel, show Expr.evalFuel g ctx rt (.word 0) = _ from h0]
  simp only [solidcore_simps, Value.expectWord, h0n, checkMemoryAllocation_zero,
    liftM, monadLift, MonadLift.monadLift, SolI.ofExcept, List.replicate_zero]

private theorem exprEvals_var_tuple {ctx : Context} {rt : Runtime} {x : String} {vs : List Value}
    (h : rt.lookupLocal? x = some (.tuple vs)) :
    ExprEvals ctx rt (.var x) (.tuple vs) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have ha : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, h]
  rw [Expr.evalFuel]; simp [ha, h, Runtime.derefMemoryValue, solidcore_simps]

private theorem exprEvalsA_lowLevel_valueCall (ans : Answerer) (ctx : Context) (rt : Runtime)
    {tE vE : CExpr} {a v : Word}
    (hT : ExprEvals ctx rt tE (.word a) rt) (hV : ExprEvals ctx rt vE (.word v) rt)
    (hns : ctx.selfDispatch? = none) :
    let resp := ans (.external (snapshotWorld ctx rt.state)
      (.call (buildCallRequest ctx .call (normWord a) [] (normWord v) none)))
    ExprEvalsA ans ctx rt
      (.lowLevelCall .call tE (.newBytes (.word 0)) vE none false)
      (.tuple [.word (SolidCore.Solidity.Source.boolWord resp.success),
        .bytes (byteArrayToBytes resp.returnData)])
      ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
        (.lowLevelCall (decodeCallResponse resp .call (normWord a) [] (normWord v) none))) := by
  dsimp only; intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Expr.orderFuel] at hf
  have ht := hT g (by omega)
  have hv := hV g (by omega)
  have hc := exprEvals_newBytes_zero ctx rt g (by simp [Expr.orderFuel]; omega)
  rw [Expr.evalFuel]; simp only [ht, solidcore_simps]
  rw [show Expr.evalFuel g ctx rt vE = _ from hv]
  simp only [Value.expectWord, liftM]
  change runAns ans (Expr.evalFuel g ctx rt (.newBytes (.word 0)) >>= fun d => _) = _
  rw [hc]; simp only [solidcore_simps, Value.asBytes?]
  have hk : (LowLevelCallKind.call == SolidCore.Solidity.Shared.Call.ExternalCallKind.call) = true := by decide
  by_cases hcstr : ctx.construction = true
  · simp only [hcstr, Bool.true_or, ite_true, emitLowLevelCall]; rfl
  · simp only [hcstr, Bool.false_or, hk, Bool.not_true, Bool.false_eq_true,
      selfDispatchCall, hns, ite_self, emitLowLevelCall]; rfl

private theorem coerce_tuple_bool_bytes (b : Bool) (bs : List Nat) :
    (Ty.tuple [.bool, .bytesCalldata]).coerceValue?
      (.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) =
    some (.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) := by
  have hw0 : wordEq 0 0 = true := by decide
  have hw1 : wordEq 1 1 = true := by decide
  cases b <;> simp [Ty.coerceValue?, Ty.coerceTupleValues?, SolidCore.Solidity.Source.boolWord,
    hw0, hw1]

private theorem core_emptyValueCall_assign {table : FunctionTable} {ctx : Context}
    {ans : Answerer} {rt3 : Runtime} {successVar tmpTuple : String} {b : Bool} {bs : List Nat}
    {f : Frame} {fs : List Frame} (hneST : successVar ≠ tmpTuple)
    (hloc3 : rt3.locals = ((tmpTuple, Value.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) ::
      (successVar, .word 0) :: f) :: fs) :
    let rtOut := { rt3 with locals := ((tmpTuple, Value.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) ::
      (successVar, .word (SolidCore.Solidity.Source.boolWord b)) :: f) :: fs }
    StmtEvalsA ans table ctx rt3 (.assignTuple [some (.var successVar), none] (.var tmpTuple)) (.normal rtOut) ∧
    rtOut.lookupLocal? successVar = some (.word (SolidCore.Solidity.Source.boolWord b)) ∧
    (∀ x, x ≠ successVar → x ≠ tmpTuple → rtOut.lookupLocal? x = ({ rt3 with locals := f :: fs } : Runtime).lookupLocal? x) ∧
    Shape [successVar, tmpTuple] (f :: fs) rtOut.locals := by
  intro rtOut
  have htmp : rt3.lookupLocal? tmpTuple = some (.tuple [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) := by
    simp [Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hloc3]
  have hsucc : rt3.lookupLocal? successVar = some (.word 0) := by
    simp [Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hloc3, hneST.symm]
  have hAss : LocalEnv.assign? rt3.locals successVar (.word (SolidCore.Solidity.Source.boolWord b)) = some rtOut.locals := by
    simp [rtOut, LocalEnv.assign?, Frame.assign?, hloc3, hneST.symm]
  have hwT : runAns ans (LValues.writeTupleWithRuntime ctx rt3 [some (.var successVar), none]
      [.word (SolidCore.Solidity.Source.boolWord b), .bytes bs]) = .ok rtOut := by
    have hsuccAli : rt3.lookupStorageBase? successVar = none := by simp [Runtime.lookupStorageBase?, hsucc]
    simp [LValues.writeTupleWithRuntime, LValues.resolveTupleWithRuntime, LValues.writeResolvedRightToLeft,
      LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
      ResolvedLValue.freezeIndexedStoragePath, ResolvedLValue.asStoragePath?, ResolvedLValue.write,
      Runtime.assignLocal?, Value.coerceLike?, Value.isMemoryObject, hsuccAli, hsucc, hAss, solidcore_simps]; rfl
  refine ⟨stmtEvalsA_assignTuple (fun _ h => nomatch h) (exprEvals_to_A ans (exprEvals_var_tuple htmp)) hwT,
    by simp [rtOut, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hneST.symm],
    fun x hxs hxt => by simp [rtOut, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hxs.symm, hxt.symm],
    ⟨by simp [rtOut], fun i c hc hf => ?_⟩⟩
  cases i with
  | zero =>
      have hmem := hc rfl
      simpa [frameLookup, rtOut, Frame.lookup?, show successVar ≠ c from fun h => hmem (by simp [h]),
        show tmpTuple ≠ c from fun h => hmem (by simp [h])] using hf
  | succ _ => simpa [frameLookup, rtOut] using hf

private theorem core_emptyValueCall_steps {table : FunctionTable} {ctx : Context}
    {ans : Answerer} {rt : Runtime} {successVar tmpTuple tC vC : String} {tW vW : Nat}
    (hns : ctx.selfDispatch? = none) (hfr : rt.locals ≠ [])
    (ht256 : tW < 2 ^ 256) (hv256 : vW < 2 ^ 256)
    (hneST : successVar ≠ tmpTuple) (hneSt : successVar ≠ tC) (hneSv : successVar ≠ vC)
    (ht : rt.lookupLocal? tC = some (.word tW)) (hv : rt.lookupLocal? vC = some (.word vW)) :
    let cr := buildCallRequest ctx .call tW [] vW none
    let a := ans (.external (snapshotWorld ctx rt.state) (.call cr))
    ∃ rtOut,
      (∀ csTail rTail, StmtListEvalsA ans table ctx rtOut csTail rTail →
        StmtListEvalsA ans table ctx rt
          (.varDecl .bool successVar none ::
           .varDecl (.tuple [.bool, .bytesCalldata]) tmpTuple
             (some (.lowLevelCall .call (.var tC) (.newBytes (.word 0)) (.var vC) none false)) ::
           .assignTuple [some (.var successVar), none] (.var tmpTuple) :: csTail) rTail) ∧
      rtOut.state.storage = (adoptWorld a.postWorld ctx rt.state).storage ∧
      rtOut.state.events = rt.state.events ∧ rtOut.state.immutables = rt.state.immutables ∧
      rtOut.lookupLocal? successVar = some (.word (SolidCore.Solidity.Source.boolWord a.success)) ∧
      (∀ x, x ≠ successVar → x ≠ tmpTuple → rtOut.lookupLocal? x = rt.lookupLocal? x) ∧
      Shape [successVar, tmpTuple] rt.locals rtOut.locals := by
  intro cr a; cases hloc : rt.locals with | nil => exact absurd hloc hfr | cons f fs =>
  set rt1 := rt.declareLocal successVar (.word 0)
  set res := decodeCallResponse a .call tW [] vW none
  set rt2 := { rt1 with state := adoptWorld a.postWorld ctx rt.state }.recordExternalInteraction (.lowLevelCall res)
  set rt3 := rt2.declareLocal tmpTuple (Value.tuple [.word (SolidCore.Solidity.Source.boolWord a.success), .bytes (byteArrayToBytes a.returnData)])
  have hs1 : StmtEvalsA ans table ctx rt (.varDecl .bool successVar none) (.normal rt1) := by
    simpa [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt .bool successVar
  have hlk1 : ∀ x, x ≠ successVar → rt1.lookupLocal? x = rt.lookupLocal? x := fun x hne => by
    simp [rt1, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.lookup?, LocalEnv.declare, Frame.lookup?, hloc, hne.symm]
  have hll := exprEvalsA_lowLevel_valueCall ans ctx rt1 (exprEvals_var_word ((hlk1 tC hneSt.symm).trans ht))
    (exprEvals_var_word ((hlk1 vC hneSv.symm).trans hv)) hns
  dsimp only at hll; simp only [normWord, SolidCore.Solidity.Shared.norm, SolidCore.Solidity.Shared.wordModulus, EvmYul.UInt256.size] at hll
  rw [Nat.mod_eq_of_lt ht256, Nat.mod_eq_of_lt hv256] at hll
  have hs2 := stmtEvalsA_varDecl_some (table := table) (name := tmpTuple) (ty := .tuple [.bool, .bytesCalldata]) hll (coerce_tuple_bool_bytes _ _)
  have hloc3 : rt3.locals = ((tmpTuple, Value.tuple [.word (SolidCore.Solidity.Source.boolWord a.success), .bytes (byteArrayToBytes a.returnData)]) ::
      (successVar, .word 0) :: f) :: fs := by
    simp [rt3, rt2, rt1, Runtime.declareLocal, Runtime.recordExternalInteraction, LocalEnv.declare, hloc]
  obtain ⟨hs3, hSucc, hOther, hSh⟩ := core_emptyValueCall_assign (table := table) (ctx := ctx) (ans := ans) hneST hloc3
  refine ⟨_, fun csTail rTail hTail => stmtListEvalsA_cons_normal hs1 (stmtListEvalsA_cons_normal hs2 (stmtListEvalsA_cons_normal hs3 hTail)),
    rfl, rfl, rfl, hSucc, fun x hx1 hx2 => (hOther x hx1 hx2).trans (by simp [Runtime.lookupLocal?, hloc]), hSh⟩

/-! ## Helper 4: Post-call `SRel` construction -/

private theorem postEmptyValueCall_ptrs {X : DCtx} {S : DScope} {d0 d d2 : DenoteState}
    {rt rtOut : Runtime} (hS : SRel X S d0 d rt)
    (hBm : ∀ m ∈ S.mnames, lookupValue d2.bindings m = lookupValue d.bindings m)
    (hBc : ∀ c ∈ S.cnames, rtOut.lookupLocal? c = rt.lookupLocal? c) :
    ∀ pt ∈ S.ptrs, rtOut.lookupLocal? pt.c = some (Value.storageSlotRef (pt.slotAt d2) pt.layout) ∧ pt.slotAt d2 < 2 ^ 256 := by
  intro pt hpt
  have hsp : pt.slotAt d2 = pt.slotAt d := by
    cases pt with | mk c sl lo src =>
      cases src with
      | none => rfl
      | some m =>
          have hm : m ∈ S.mnames := by
            simp only [DScope.mnames, List.mem_append, List.mem_filterMap]
            exact Or.inr ⟨⟨c, sl, lo, some m⟩, hpt, rfl⟩
          simp [PtrLink.slotAt, hBm m hm]
  rw [hBc pt.c (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨pt, hpt, rfl⟩)), hsp]
  exact hS.ptrs pt hpt

private theorem postEmptyValueCall_sRel {X : DCtx} {S : DScope}
    {d0 d d1 d2 : DenoteState} {rt rtOut : Runtime}
    {p p' ptr r successVar tmpTuple : String} {a : CallResponse}
    (hS : SRel X S d0 d rt) (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false)
    (hsa : S.smallArr = []) (hFreshM : ∀ n ∈ S.mnames, n ≠ p ∧ n ≠ p' ∧ n ≠ ptr ∧ n ≠ r ∧ n ≠ successVar)
    (hFreshC : ∀ c ∈ S.cnames, c ≠ successVar ∧ c ≠ tmpTuple)
    (hd1b : d1.bindings = bindValue (bindValue (bindValue d.bindings p (d.world.memory 64).val)
      p' (d.world.memory 64).val) ptr (d.world.memory 64).val)
    (hd2b : d2.bindings = bindValue (bindValue d1.bindings r (if a.success then 1 else 0))
      successVar (if a.success then 1 else 0))
    (hwr2 : WorldRel X.ctx.self d2.world a.postWorld) (hEnv2 : EnvFixed d0 d2)
    (hEv2 : d2.world.events = d.world.events) (hErr2 : d2.errors = d.errors)
    (hStOut : rtOut.state.storage = (adoptWorld a.postWorld X.ctx rt.state).storage)
    (hLogOut : rtOut.state.events = rt.state.events) (hImmOut : rtOut.state.immutables = rt.state.immutables)
    (hSuccOut : rtOut.lookupLocal? successVar = some (.word (SolidCore.Solidity.Source.boolWord a.success)))
    (hOtherOut : ∀ x, x ≠ successVar → x ≠ tmpTuple → rtOut.lookupLocal? x = rt.lookupLocal? x)
    (hSh3 : Shape [successVar, tmpTuple] rt.locals rtOut.locals) :
    SRel X (S.addLocal ⟨successVar, successVar, 1, false⟩) d0 d2 rtOut := by
  have hBm : ∀ m ∈ S.mnames, lookupValue d2.bindings m = lookupValue d.bindings m := fun m hm => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hFreshM m hm
    simp [hd2b, hd1b, lookupValue_bindValue_ne _ _ h5, lookupValue_bindValue_ne _ _ h4,
      lookupValue_bindValue_ne _ _ h3, lookupValue_bindValue_ne _ _ h2, lookupValue_bindValue_ne _ _ h1]
  have hBc : ∀ c ∈ S.cnames, rtOut.lookupLocal? c = rt.lookupLocal? c := fun c hc =>
    let ⟨h1, h2⟩ := hFreshC c hc; hOtherOut c h1 h2
  have hfrOut : rtOut.locals ≠ [] := fun h =>
    hS.frames (List.eq_nil_of_length_eq_zero (by have := hSh3.1; rw [h] at this; exact this.symm))
  have hSA : StorageAgrees d2.world rtOut.state := fun s hs => by
    simpa [State.loadSlot, hStOut] using storageAgrees_adoptWorld (cs := rt.state) hwr2 s hs
  refine ⟨hSA, ?_, (fun pt hpt => postEmptyValueCall_ptrs hS hBm hBc pt hpt), ?_, ?_, hEnv2,
    hS.ctxEnv, hErr2.trans hS.errors, hfrOut, ?_, ?_, by simpa [hImmOut] using hS.imm,
    hS.logs.congr hEv2 hLogOut, (fun _ h => by simp [DScope.addLocal, hfmpNone] at h),
    (fun h => by rw [hcb] at h; cases h), (fun _ h => by simp [DScope.addLocal, hsa] at h)⟩
  · intro l hl; rcases List.mem_cons.mp hl with rfl | hl'
    · refine ⟨by simp [LocalLink.val, hd2b, hSuccOut, SolidCore.Solidity.Source.boolWord],
        by simp [hd2b]; cases a.success <;> decide⟩
    · rw [hBm l.m (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨l, hl', rfl⟩)),
          hBc l.c (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨l, hl', rfl⟩))]
      exact hS.locals l hl'
  · intro cn hcn
    rw [hBm cn.1 (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨cn, hcn, rfl⟩))]
    exact hS.consts cn hcn
  · intro e he
    rw [hBc e.1 (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inr (Or.inl ⟨e, he, rfl⟩))]
    exact hS.envs e he
  · intro c hc
    rw [hBc c (by simp only [DScope.cnames, List.mem_append]; exact Or.inr (Or.inr (Or.inl hc)))]
    exact hS.refs c hc
  · intro x hx
    rw [hBc x.1 (by simp only [DScope.cnames, List.mem_append, List.mem_map]; exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))]
    exact hS.fb x hx

/-! ## Main Rule E3b: `stmtListOKA_emptyValueCall` -/

private theorem evalEmptyValueCallArgs {X : DCtx} {S : DScope} {d d1 : DenoteState}
    {p p' ptr r successVar tM tC vM vC : String} {tBits vBits : Nat} {tE vE : MExpr}
    (htE : MV.read? tE = some tM) (hvE : MV.read? vE = some vM)
    (htLoc : ⟨tM, tC, tBits, false⟩ ∈ S.locals) (hvLoc : ⟨vM, vC, vBits, false⟩ ∈ S.locals)
    (hFreshM : ∀ n ∈ S.mnames, n ≠ p ∧ n ≠ p' ∧ n ≠ ptr ∧ n ≠ r ∧ n ≠ successVar)
    (hd1b : d1.bindings = bindValue (bindValue (bindValue d.bindings p (d.world.memory 64).val)
      p' (d.world.memory 64).val) ptr (d.world.memory 64).val) :
    Denote.evalExprList X.oracle X.fields d1 [tE, vE, .localVar ptr, .literal 0, .literal 0, .literal 0] =
      some [lookupValue d.bindings tM, lookupValue d.bindings vM, (d.world.memory 64).val, 0, 0, 0] := by
  have hFt := hFreshM tM (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨_, htLoc, rfl⟩))
  have hFv := hFreshM vM (by simp only [DScope.mnames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨_, hvLoc, rfl⟩))
  have htEv : Denote.evalExpr X.oracle X.fields d1 tE = some (lookupValue d.bindings tM) := by
    rcases MV.read?_eq htE with rfl | rfl <;>
      simp [Denote.evalExpr, hd1b, lookupValue_bindValue_ne _ _ hFt.2.2.1,
        lookupValue_bindValue_ne _ _ hFt.2.1, lookupValue_bindValue_ne _ _ hFt.1]
  have hvEv : Denote.evalExpr X.oracle X.fields d1 vE = some (lookupValue d.bindings vM) := by
    rcases MV.read?_eq hvE with rfl | rfl <;>
      simp [Denote.evalExpr, hd1b, lookupValue_bindValue_ne _ _ hFv.2.2.1,
        lookupValue_bindValue_ne _ _ hFv.2.1, lookupValue_bindValue_ne _ _ hFv.1]
  have h0w : wordNormalize 0 = 0 := by decide
  simp [Denote.evalExprList, htEv, hvEv, Denote.evalExpr, hd1b, h0w]

private theorem outRel_prepend_shape {X : DCtx} {S' : DScope} {d0 : DenoteState} {D1 D2 : List String}
    {ft rv : Bool} {md : Mode} {rt rtOut : Runtime} {o : StmtOutcome} {r : Result}
    (hSh1 : Shape D1 rt.locals rtOut.locals) (hO : OutRel X S' d0 D2 ft rv md rtOut o r) :
    OutRel X S' d0 (D1 ++ D2) ft rv md rt o r := by
  have hShPre : ∀ L', Shape D2 rtOut.locals L' → Shape (D1 ++ D2) rt.locals L' := fun L' h2 =>
    ⟨h2.1.trans hSh1.1, fun i c hc hf => h2.2 i c (fun hi hm => hc hi (List.mem_append_right _ hm))
      (hSh1.2 i c (fun hi hm => hc hi (List.mem_append_left _ hm)) hf)⟩
  cases o <;> cases r <;> simp only [OutRel] at hO ⊢
  · exact ⟨hO.1, hO.2.1, hShPre _ hO.2.2⟩
  · cases md with
    | entry _ | callee _ => exact hO
    | calleePtr _ _ _ => exact ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hShPre _ hO.2.2.2.2.2⟩
  all_goals exact hO

theorem stmtListOKA_emptyValueCall {X : DCtx} {A : Adv} {gas cap tBits vBits : Nat} {ans : Answerer}
    {S S' : DScope} {ft rv : Bool} {md : Mode} {mod : Compiler.ECM.ExternalCallModule}
    {p p' ptr r successVar tmpTuple tM tC vM vC : String} {tE vE : MExpr} {msTail : List MStmt} {csTail : List CStmt}
    (htE : MV.read? tE = some tM) (hvE : MV.read? vE = some vM)
    (hBT : mod.byteTransport = some (.yulMemoryValueCall r)) (hMod : (mod == Compiler.ECM.YulMemoryValueCall.module r) = true)
    (hns : X.ctx.selfDispatch? = none) (hCorr : EnvCorr X.ctx.self A ans) (hVF : ValueCallFaithful X.ctx.self ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) (hcap : cap ≤ 18446744073709551615)
    (hneP : p ≠ p') (hneST : successVar ≠ tmpTuple) (hneSt : successVar ≠ tC) (hneSv : successVar ≠ vC)
    (htBits : tBits ≤ 160) (hvBits : vBits ≤ 256)
    (htLoc : ⟨tM, tC, tBits, false⟩ ∈ S.locals) (hvLoc : ⟨vM, vC, vBits, false⟩ ∈ S.locals)
    (hFreshM : ∀ n ∈ S.mnames, n ≠ p ∧ n ≠ p' ∧ n ≠ ptr ∧ n ≠ r ∧ n ≠ successVar)
    (hFreshC : ∀ c ∈ S.cnames, c ≠ successVar ∧ c ≠ tmpTuple) (hfmpNone : S.fmp = none) (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = [])
    (hTail : StmtListOK X (S.addLocal ⟨successVar, successVar, 1, false⟩) S' ft rv md msTail csTail) :
    StmtListOKA X A gas ans false cap cap S S' ft rv md
      (zeroAllocMStmts p p' ptr ++ [.ecm mod [tE, vE, .localVar ptr, .literal 0, .literal 0, .literal 0], .letVar successVar (.localVar r)] ++ msTail)
      (.varDecl .bool successVar none :: .varDecl (.tuple [.bool, .bytesCalldata]) tmpTuple
        (some (.lowLevelCall .call (.var tC) (.newBytes (.word 0)) (.var vC) none false)) ::
        .assignTuple [some (.var successVar), none] (.var tmpTuple) :: csTail) := by
  intro d0 d rt hR
  obtain ⟨d1, hza, hd1w, hd1b, hd1adv, hd1gas, hd1imm, _, hd1err⟩ :=
    execStmtList_zeroAlloc (oracle := X.oracle) (fields := X.fields) (p := p) (p' := p') (ptr := ptr) hneP (Nat.le_trans hR.fmp.2 hcap)
  have hS := hR.srel; obtain ⟨htC, htB⟩ := hS.locals _ htLoc; obtain ⟨hvC, hvB⟩ := hS.locals _ hvLoc
  have ht160 : lookupValue d.bindings tM < 2 ^ 160 := Nat.lt_of_lt_of_le htB (Nat.pow_le_pow_right (by decide) htBits)
  have hv256 : lookupValue d.bindings vM < 2 ^ 256 := Nat.lt_of_lt_of_le hvB (Nat.pow_le_pow_right (by decide) hvBits)
  have hEval6 := evalEmptyValueCallArgs (X := X) htE hvE htLoc hvLoc hFreshM hd1b
  have hEnv1 : EnvFixed d0 d1 := envFixed_of_eq_fields hS.env (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) (by rw [hd1w]; rfl)
    (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) (by rw [hd1w]; rfl) hd1imm
  have hwr1 : WorldRel X.ctx.self d1.world (snapshotWorld X.ctx rt.state) := worldRel_of_eq_storage_code hR.wr (by rw [hd1w]; rfl) (by rw [hd1w]; rfl)
  have hself1 : d1.world.thisAddress.val = X.ctx.self := by rw [hd1w]; change d.world.thisAddress.val = X.ctx.self; rw [hS.env.this, hS.ctxEnv.2.1]
  have hReq := hself1 ▸ reqImage_emptyValueCall (ow := snapshotWorld X.ctx rt.state) (valW := lookupValue d.bindings vM) (gas := gas) ht160
  obtain ⟨d2, hvc, hd2b, hwr2, hEnv2, hd2ev, hd2err⟩ :=
    if hbal : d1.world.selfBalance.val < lookupValue d.bindings vM then
      model_emptyValueCall_lowBal (r := r) (successVar := successVar) hBT hMod hEnv1 hwr1 (hd1adv.trans hR.adv) (hd1gas.trans hR.gasEq) hEval6 hv256 hbal hReq hVF
    else
      model_emptyValueCall_okBal (r := r) (successVar := successVar) hBT hMod hEnv1 hwr1 (hd1adv.trans hR.adv) (hd1gas.trans hR.gasEq) hEval6 hbal hReq hCorr hEvA hTxA
  obtain ⟨rtOut, hCore3, hStOut, hLogOut, hImmOut, hSuccOut, hOtherOut, hSh3⟩ :=
    core_emptyValueCall_steps (table := X.table) (ans := ans) hns hS.frames (Nat.lt_trans ht160 (by decide)) hv256 hneST hneSt hneSv htC hvC
  obtain ⟨rTail, hTailC, hTailO⟩ := hTail d0 d2 rtOut (postEmptyValueCall_sRel hS hfmpNone hcb hsa hFreshM hFreshC hd1b hd2b hwr2 hEnv2
    (hd2ev.trans (by rw [hd1w]; rfl)) (hd2err.trans hd1err) hStOut hLogOut hImmOut hSuccOut hOtherOut hSh3)
  have hModEq : execStmtList X.oracle X.fields d (zeroAllocMStmts p p' ptr ++
      [.ecm mod [tE, vE, .localVar ptr, .literal 0, .literal 0, .literal 0], .letVar successVar (.localVar r)] ++ msTail) =
      execStmtList X.oracle X.fields d2 msTail := by rw [List.append_assoc, execStmtList_append, hza]; dsimp only; rw [execStmtList_append, hvc]
  exact ⟨rTail, hCore3 csTail rTail (stmtListEvals_to_A ans hTailC), ⟨by rw [hModEq]; simpa only [declsOfList, List.flatMap_cons, declsOf, List.cons_append, List.nil_append] using outRel_prepend_shape hSh3 hTailO, fun hc => by cases hc⟩⟩

end VeritySolidCore.Direct.Bytes
