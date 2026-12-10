import VeritySolidCore.EntrySim
import VeritySolidCore.Checker
import VeritySolidCore.Examples.CounterCore
import VeritySolidCore.Examples.CounterSol

/-!
# Walking skeleton: the counter, end to end

The per-contract obligation (`counter_fnCorr`) is discharged in the kernel on the
two literals (`counterSol` from Verity's reifier, `counterCore` from SolidCore's
front end, each checked against its producer by `#guard`). The three behaviours
are then instances of the general `entry_sim`; only the SolAST side is computed
here (by SolAST's own step lemmas), and SolidCore's result is *derived* from it.
-/

namespace VeritySolidCore.Examples.CounterBridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData FunctionTable)
open VeritySolidCore.Bridge VeritySolidCore.Core
open VeritySolidCore.Examples.CounterCore VeritySolidCore.Examples.CounterSol

/-- The layout of the lowered counter. -/
abbrev counterLayout : Layout := counterCore.storageFields

/-- The `total` field. -/
def totalField : SolidCore.Solidity.Source.StorageField :=
  { name := "total", slot := 0, ty? := some .uint256,
    layout? := some (.scalar .uint256) }

theorem totalField_for : FieldFor counterLayout totalField.name totalField := rfl

theorem totalField_at :
    ScalarU256At totalField (Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Per-contract obligation**: the reified `add` corresponds to the lowered `add`,
    decided in the kernel by the checker (`fnCorr?_sound`). -/
theorem counter_fnCorr :
    FnCorr counterLayout counterCore.table false counterSol.errors addSol addCore :=
  fnCorr?_sound (by decide)

/-- The single declared error agrees, given the selector fact for its signature. -/
theorem counter_errorsAgree {oracle : DenoteOracle} {ctx : Context}
    (hSel : ErrorSelectorAgrees oracle "TooLarge(uint256)" 525163198)
    (hDecls : ctx.errorDecls = counterCore.errorDecls) :
    CustomErrorsAgree oracle counterSol counterSol.errors ctx counterCore := by
  intro d hd ws hlen
  simp only [counterSol, List.mem_singleton] at hd
  subst hd
  match ws, hlen with
  | [w], _ =>
    refine ⟨{ name := "TooLarge", selector := 525163198, fields := [.uint256] }, ?_, ?_, ?_⟩
    · simp [SolidCore.Solidity.Source.Context.errorDecl?, hDecls, counterCore]
    · simp [SolidCore.Solidity.Source.Ty.coerceTupleValues?, SolidCore.Solidity.Source.Ty.coerceValue?]
    · have hd : SolidCore.Solidity.Source.ABI.Contract.findErrorDecl? counterCore "TooLarge" =
          some { name := "TooLarge", selector := 525163198, fields := [.uint256] } := by
        simp [SolidCore.Solidity.Source.ABI.Contract.findErrorDecl?, counterCore]
      have he := encodeRevertData_custom_uint256 counterCore (ws := [w.val]) hd rfl
      simp only [List.map_cons, List.map_nil] at he
      simp only [RevertRel, SolidCore.Solidity.Source.RevertData.untagFixedBytes, List.map_cons,
        List.map_nil, Value.untagFixedBytes, he]
      have hc : Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
          "TooLarge" [w.val] =
          some ((Compiler.CompilationModel.Denote.wordBytes
            (Compiler.CompilationModel.Denote.oracleBytesHash oracle
              "TooLarge(uint256)".toUTF8.data.toList)).take 4 ++
            Compiler.CompilationModel.Denote.wordBytes w.val) := by
        have hw : w.val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
          pow256_eq ▸ w.isLt
        have h1 : "TooLarge(".toByteArray.data.toList ++ ("uint256".toByteArray.data.toList ++
            ")".toByteArray.data.toList) = "TooLarge(uint256)".toByteArray.data.toList := by
          decide
        have h2 : "TooLarge(".utf8ByteSize + ("uint256".utf8ByteSize + ")".utf8ByteSize) =
            "TooLarge(uint256)".utf8ByteSize := by decide
        simp [Compiler.CompilationModel.Denote.customErrorBytes, counterSol,
          Compiler.CompilationModel.Denote.customErrorScalarType,
          Compiler.CompilationModel.Denote.errorScalarType,
          Compiler.CompilationModel.Denote.customErrorArgWord,
          Compiler.CompilationModel.Denote.oracleBytesHash, Nat.mod_eq_of_lt hw, h1, h2]
      rw [hc]
      simp only [Option.getD_some, List.map_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      unfold ErrorSelectorAgrees at hSel
      rw [hSel, encodeWord_eq_wordBytes w.isLt]

/-! ## The SolAST side, computed with SolAST's own step lemmas -/

theorem entry_getLocal_v (st : SolState) (v : SWord) :
    (entryState st addSol [v]).exec.getLocal "v" = v := by
  simp [entryState, addSol, initNamedReturns, bindParams, getLocal_setLocal]

theorem entry_sload (st : SolState) (v : SWord) (q : SWord) :
    (entryState st addSol [v]).exec.sload q = st.exec.sload q := by
  rw [entryState_exec_frame st addSol [v] (by simp [addSol])]; rfl

theorem addSol_body_tooLarge {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (es : SolState) (v : SWord) (hv : es.exec.getLocal "v" = v) (h : 1000 < v.val) :
    evalStmtList fuel counterSol oracle assumed none es addSol.body =
      .rev ((Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
        "TooLarge" [v.val]).getD []) es.exec.checkpoint := by
  have hm : 1000 % Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus = 1000 := by decide
  have h1 : Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus ≠ 1 := by decide
  simp [addSol, evalStmtList_cons, evalStmt_ifStmt, evalExpr, evalPureBinOp, SolType.isSigned,
    hv, hm, h1, h, wordOfBool]

/-- The slot of `total`. -/
abbrev slot0 : SWord := Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo 0

theorem addSol_body_ok {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (es : SolState) (v : SWord) (hv : es.exec.getLocal "v" = v) (h : v.val ≤ 1000)
    (hU : es.inUnchecked = false) (hno : (es.exec.sload slot0).val + v.val < 2 ^ 256) :
    evalStmtList fuel counterSol oracle assumed none es addSol.body =
      .ret [(es.exec.sload slot0).add v]
        { es with exec := es.exec.sstore slot0 ((es.exec.sload slot0).add v) } := by
  have hm : 1000 % Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus = 1000 := by decide
  have hn : ¬ (1000 < v.val) := by omega
  have hc : 0 < 256 ∧ 256 ≤ 256 ∧ (es.exec.sload slot0).val + v.val < 2 ^ 256 :=
    ⟨by decide, le_refl _, hno⟩
  have hno' := hno
  rw [pow256_eq] at hno'
  simp only [slot0] at hc hno' ⊢
  simp [addSol, evalStmtList_cons, evalStmt_ifStmt, evalExpr, evalPureBinOp, SolType.isSigned,
    hv, hm, hn, wordOfBool, checkedAdd, hU, hc, hno', SolType.base]

theorem addSol_body_overflow {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (es : SolState) (v : SWord) (hv : es.exec.getLocal "v" = v) (h : v.val ≤ 1000)
    (hU : es.inUnchecked = false) (hov : 2 ^ 256 ≤ (es.exec.sload slot0).val + v.val) :
    evalStmtList fuel counterSol oracle assumed none es addSol.body =
      .rev (Compiler.CompilationModel.Denote.panicBytes 0x11) es.exec.checkpoint := by
  have hm : 1000 % Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus = 1000 := by decide
  have hn : ¬ (1000 < v.val) := by omega
  have hov' := hov
  rw [pow256_eq] at hov'
  have hlt : ¬ ((es.exec.sload slot0).val + v.val <
      115792089237316195423570985008687907853269984665640564039457584007913129639936) :=
    Nat.not_lt.mpr hov'
  simp only [slot0] at hlt ⊢
  simp [addSol, evalStmtList_cons, evalStmt_ifStmt, evalExpr, evalPureBinOp, SolType.isSigned,
    hv, hm, hn, wordOfBool, checkedAdd, hU, hlt, SolType.base]

/-! ## End to end -/

/-- Everything the counter theorems assume about the caller, the two states and
    the oracle. -/
structure CounterSetup (oracle : DenoteOracle) (ctx : Context) (st : SolState) (cs : State) :
    Prop where
  layout : ctx.storageFields = counterCore.storageFields
  errorDecls : ctx.errorDecls = counterCore.errorDecls
  checked : ctx.checked = true
  sender : ctx.sender = st.txEnv.msgSender.val
  value : ctx.value = st.txEnv.msgValue.val
  self : ctx.self = st.txEnv.thisAddress.val
  noValue : st.txEnv.msgValue = Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero
  storage : StorageRel st.exec cs
  transient : TransientRel st.exec cs
  selector : ErrorSelectorAgrees oracle "TooLarge(uint256)" 525163198

theorem counter_evalEntry {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (st : SolState) (v : SWord)
    (hV : st.txEnv.msgValue = Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero) :
    evalEntry fuel counterSol oracle assumed addSol [v] st =
      match evalStmtList fuel counterSol oracle assumed none (entryState st addSol [v]) addSol.body with
      | .cont stEnd => .ret [Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero] stEnd
      | .ret vals stEnd =>
          if vals.isEmpty then .ret [Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero] stEnd
          else if vals.length != 1 then .rev [] stEnd.exec.checkpoint
          else .ret (List.zipWith SolType.clean [.uintN 256] vals) stEnd
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalEntry_eq (by simp [addSol, hV]) (paramsInRange_uint256 _ _ (by simp [addSol]) rfl) rfl]
  cases evalStmtList fuel counterSol oracle assumed none (entryState st addSol [v]) addSol.body <;>
    simp [addSol, collectNamedReturnWords] <;> split_ifs <;> simp_all

/-- The general theorem, instantiated on the counter. -/
theorem counter_entry_sim {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {ctx : Context} {st : SolState} {cs : State} (v : SWord) (H : CounterSetup oracle ctx st cs)
    (hNF : evalEntry fuel counterSol oracle assumed addSol [v] st ≠ .outOfFuel) :
    ∃ n, ∀ m, n ≤ m → EntryResultRel counterCore [.uintN 256] cs
      (evalEntry fuel counterSol oracle assumed addSol [v] st)
      (addCore.call? m counterCore.table ctx cs [Value.word v.val]) :=
  entry_sim counter_fnCorr H.layout (counter_errorsAgree H.selector H.errorDecls) nofun H.checked
    H.sender H.value H.self H.storage H.transient
    (paramsInRange_uint256 _ _ (by simp [addSol]) rfl) hNF

/-- **Success path** (symbolic `v ≤ 1000` and prior `total`, no overflow): SolAST
    returns `total + v` and stores it; SolidCore's `FunctionDef.call?` returns the
    same word and its final state stores it in slot 0. -/
theorem counter_add_success {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {ctx : Context} {st : SolState} {cs : State} (v : SWord) (H : CounterSetup oracle ctx st cs)
    (hv : v.val ≤ 1000) (hno : (st.exec.sload slot0).val + v.val < 2 ^ 256) :
    (∃ st', evalEntry fuel counterSol oracle assumed addSol [v] st =
        .ret [(st.exec.sload slot0).add v] st' ∧
      st'.exec.sload slot0 = (st.exec.sload slot0).add v) ∧
    ∃ n, ∀ m, n ≤ m → ∃ cs',
      addCore.call? m counterCore.table ctx cs [Value.word v.val] =
        some (.returned cs' [Value.word ((st.exec.sload slot0).val + v.val)]) ∧
      cs'.loadSlot 0 = (st.exec.sload slot0).val + v.val := by
  have hb := addSol_body_ok (fuel := fuel) (oracle := oracle) (assumed := assumed)
    (entryState st addSol [v]) v (entry_getLocal_v st v) hv rfl
    (by rw [entry_sload]; exact hno)
  have hE := counter_evalEntry (fuel := fuel) (oracle := oracle) (assumed := assumed) st v
    H.noValue
  rw [hb, entry_sload] at hE
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton,
    bne_self_eq_false, List.zipWith_cons_cons, List.zipWith_nil_right,
    SolType.clean_uint256] at hE
  have hsum : ((st.exec.sload slot0).add v).val = (st.exec.sload slot0).val + v.val := by
    rw [word_add_val, Nat.mod_eq_of_lt hno]
  refine ⟨⟨_, hE, ?_⟩, ?_⟩
  · simp
  · obtain ⟨n, hn⟩ := counter_entry_sim v H (by rw [hE]; exact nofun)
    refine ⟨n, fun m hm => ?_⟩
    have hr := hn m hm
    rw [hE] at hr
    revert hr
    cases addCore.call? m counterCore.table ctx cs [Value.word v.val] with
    | none => exact False.elim
    | some r =>
        cases r with
        | returned cs' vs =>
            rintro ⟨hs, hvs⟩
            refine ⟨cs', ?_, ?_⟩
            · match vs, hvs with
              | [v'], ⟨hv', _, _⟩ =>
                  change v' = Value.word _ at hv'
                  rw [hv', hsum]
            · have := hs slot0
              simp only [entry_sload,
                Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState.sload_sstore_same]
                at this
              rw [show (0 : Nat) = slot0.val from rfl, this, hsum]
        | reverted _ _ => exact False.elim

/-- From a SolAST revert, `entry_sim` yields a SolidCore revert with the same bytes. -/
theorem counter_revert_of {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {ctx : Context} {st : SolState} {cs : State} (v : SWord) (H : CounterSetup oracle ctx st cs)
    {bytes : List UInt8} {cp : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreFrameSnapshot}
    (hE : evalEntry fuel counterSol oracle assumed addSol [v] st = .rev bytes cp) :
    ∃ n, ∀ m, n ≤ m → ∃ rd,
      addCore.call? m counterCore.table ctx cs [Value.word v.val] = some (.reverted cs rd) ∧
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? counterCore rd =
        some (bytes.map UInt8.toNat) := by
  obtain ⟨n, hn⟩ := counter_entry_sim v H (by rw [hE]; exact nofun)
  refine ⟨n, fun m hm => ?_⟩
  have hr := hn m hm
  rw [hE] at hr
  revert hr
  cases addCore.call? m counterCore.table ctx cs [Value.word v.val] with
  | none => exact False.elim
  | some r =>
      cases r with
      | returned _ _ => exact False.elim
      | reverted cs' rd => rintro ⟨henc, rfl⟩; exact ⟨rd, rfl, henc⟩

/-- **Custom-error revert** (`v > 1000`): SolAST reverts with the `TooLarge(v)`
    payload its oracle computes; SolidCore reverts from the entry state with a datum
    whose ABI encoding is that payload, namely the `TooLarge` selector followed by `v`. -/
theorem counter_add_tooLarge {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {ctx : Context} {st : SolState} {cs : State} (v : SWord) (H : CounterSetup oracle ctx st cs)
    (hv : 1000 < v.val) :
    evalEntry fuel counterSol oracle assumed addSol [v] st =
      .rev ((Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
        "TooLarge" [v.val]).getD []) (entryState st addSol [v]).exec.checkpoint ∧
    ∃ n, ∀ m, n ≤ m → ∃ rd,
      addCore.call? m counterCore.table ctx cs [Value.word v.val] = some (.reverted cs rd) ∧
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? counterCore rd =
        some (((Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
          "TooLarge" [v.val]).getD []).map UInt8.toNat) ∧
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? counterCore rd =
        some (SolidCore.Solidity.Source.ABI.encodeSelector 525163198 ++
          SolidCore.Solidity.Source.ABI.encodeWord v.val) := by
  have hE : evalEntry fuel counterSol oracle assumed addSol [v] st =
      .rev ((Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
        "TooLarge" [v.val]).getD []) (entryState st addSol [v]).exec.checkpoint := by
    rw [counter_evalEntry st v H.noValue, addSol_body_tooLarge _ v (entry_getLocal_v st v) hv]
  refine ⟨hE, ?_⟩
  obtain ⟨n, hn⟩ := counter_revert_of v H hE
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨rd, hc, henc⟩ := hn m hm
  refine ⟨rd, hc, henc, ?_⟩
  -- the SolAST payload is the selector followed by `v` (`counter_errorsAgree`)
  obtain ⟨cd, _, _, hrev⟩ := counter_errorsAgree (ctx := ctx) H.selector H.errorDecls
    { name := "TooLarge", params := [.uint256] } (by simp [counterSol]) [v] rfl
  have hrev' : SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? counterCore
      (RevertData.custom "TooLarge" [Value.word v.val]) =
      some (((Compiler.CompilationModel.Denote.customErrorBytes oracle counterSol.errors
        "TooLarge" [v.val]).getD []).map UInt8.toNat) := by
    simpa [RevertRel, SolidCore.Solidity.Source.RevertData.untagFixedBytes,
      Value.untagFixedBytes] using hrev
  have hd : SolidCore.Solidity.Source.ABI.Contract.findErrorDecl? counterCore "TooLarge" =
      some { name := "TooLarge", selector := 525163198, fields := [.uint256] } := by
    simp [SolidCore.Solidity.Source.ABI.Contract.findErrorDecl?, counterCore]
  have he := encodeRevertData_custom_uint256 counterCore (ws := [v.val]) hd rfl
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at he
  rw [henc, ← hrev', he]

/-- **Checked-add overflow** (`v ≤ 1000`, `total + v ≥ 2^256`): both sides revert with
    `Panic(0x11)`, SolidCore from the entry state. -/
theorem counter_add_overflow {fuel : Nat} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {ctx : Context} {st : SolState} {cs : State} (v : SWord) (H : CounterSetup oracle ctx st cs)
    (hv : v.val ≤ 1000) (hov : 2 ^ 256 ≤ (st.exec.sload slot0).val + v.val) :
    evalEntry fuel counterSol oracle assumed addSol [v] st =
      .rev (Compiler.CompilationModel.Denote.panicBytes 0x11)
        (entryState st addSol [v]).exec.checkpoint ∧
    ∃ n, ∀ m, n ≤ m → ∃ rd,
      addCore.call? m counterCore.table ctx cs [Value.word v.val] = some (.reverted cs rd) ∧
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? counterCore rd =
        some ((Compiler.CompilationModel.Denote.panicBytes 0x11).map UInt8.toNat) := by
  have hE : evalEntry fuel counterSol oracle assumed addSol [v] st =
      .rev (Compiler.CompilationModel.Denote.panicBytes 0x11)
        (entryState st addSol [v]).exec.checkpoint := by
    rw [counter_evalEntry st v H.noValue, addSol_body_overflow _ v (entry_getLocal_v st v) hv rfl
      (by rw [entry_sload]; exact hov)]
  exact ⟨hE, counter_revert_of v H hE⟩

end VeritySolidCore.Examples.CounterBridge
