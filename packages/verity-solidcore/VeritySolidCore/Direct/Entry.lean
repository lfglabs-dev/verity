import VeritySolidCore.Direct.GetterRule
import VeritySolidCore.Compose

/-!
# From a body judgment to the direct statement

`directAgrees_of_entry` turns `StmtOK` of a model body against SolidCore's function body into
`DirectAgrees`: SolidCore's entry (`call?_of_bodyEvals`), Verity's frame runner
(`executeBody`, with the importer's entry prologue run first), and the result encodings.

Typed returns: the declared SolidCore return types are word types (`uint256` for every
`uintN`, `address`, `bool`), checked against the type list `tys` (Verity's `SolType`
vocabulary, used only as a type tag); the bridge's ABI facts (`encodeValues_words`,
`coerceReturnBindings_typed`) are reused as they are.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Bridge

/-! ## The model's entry -/

/-- The state `executeBody` starts the body in. -/
def initState (errs : List ErrorDef) (world : Verity.ContractState) (bindings : Env)
    (bc : ByteCallEnvironment) (imm : String → Verity.Core.Uint256) : DenoteState :=
  { world := beginTransaction world, bindings, errors := errs, immutable := imm,
    selector := (beginTransaction world).selector, byteCallAdversary := bc.adversary,
    byteCallGas := bc.gas }

theorem executeBody_eq (oracle : DenoteOracle) (fields : List Field) (world : Verity.ContractState)
    (bindings : Env) (body : List MStmt) (errs : List ErrorDef) (bc : ByteCallEnvironment)
    (imm : String → Verity.Core.Uint256) :
    executeBody oracle fields world bindings body errs bc imm =
      finishFrame (beginTransaction world)
        (execStmtList oracle fields (initState errs world bindings bc imm) body) := rfl

/-- The importer's calldata range check of the narrow parameter at argument position `i`. -/
def entryGuard (i bits : Nat) : MStmt :=
  .ite (.lt (.calldataload (.literal (4 + 32 * i))) (.literal (2 ^ bits))) [] [.revertEmpty]

/-- The importer's entry prologue: the free-memory pointer, then the range checks. -/
def entryPrologue (guards : List (Nat × Nat)) : List MStmt :=
  .mstore (.literal 64) (.literal 128) :: guards.map (fun g => entryGuard g.1 g.2)

theorem calldataloadWord_arg {sel : Nat} {cd : List Nat} {i w : Nat} (h : cd[i]? = some w)
    (hw : w < 2 ^ 256) : calldataloadWord sel cd (4 + 32 * i) = w := by
  have hq : (4 + 32 * i - 4) / 32 = i := by omega
  have hr : (4 + 32 * i - 4) % 32 = 0 := by omega
  simp only [calldataloadWord, show 4 + 32 * i ≠ 0 by omega, ↓reduceIte,
    show ¬ (4 + 32 * i < 4) by omega, hq, hr]
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  exact Nat.mod_eq_of_lt hw

theorem exec_entryGuard {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {i bits w : Nat} (h : d.world.calldata[i]? = some w) (hw : w < 2 ^ bits) (hb : bits < 256) (hi : 4 + 32 * i < 2 ^ 256) :
    execStmt oracle fields d (entryGuard i bits) = .continue d := by
  have hp : 2 ^ bits < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hb
  have h256 : w < 2 ^ 256 := Nat.lt_trans hw hp
  have hc : Denote.evalExpr oracle fields d (.calldataload (.literal (4 + 32 * i))) = some w := by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt hi,
      calldataloadWord_arg h h256]
  have hl : Denote.evalExpr oracle fields d (.literal (2 ^ bits)) = some (2 ^ bits) := by
    rw [eval_literal, wordNormalize_eq_of_lt hp]
  rw [entryGuard, exec_ite (eval_lt hc hl), boolWord_decide]
  simp [hw, execStmtList_nil]

/-- The guards pass when every checked argument is in range. -/
def GuardsPass (cd : List Nat) (guards : List (Nat × Nat)) : Prop :=
  ∀ g ∈ guards, g.2 < 256 ∧ 4 + 32 * g.1 < 2 ^ 256 ∧ ∃ w, cd[g.1]? = some w ∧ w < 2 ^ g.2

theorem execGuards {oracle : DenoteOracle} {fields : List Field} :
    ∀ {guards : List (Nat × Nat)} {d : DenoteState}, GuardsPass d.world.calldata guards →
      execStmtList oracle fields d (guards.map (fun g => entryGuard g.1 g.2)) = .continue d
  | [], d, _ => execStmtList_nil _ _ _
  | g :: gs, d, h => by
      obtain ⟨hb, hi, w, hw, hlt⟩ := h g (List.mem_cons_self ..)
      rw [List.map_cons, execStmtList_cons, exec_entryGuard hw hlt hb hi]
      exact execGuards (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- The prologue only writes the free-memory pointer. -/
theorem exec_entryPrologue {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {guards : List (Nat × Nat)} (h : GuardsPass d.world.calldata guards) :
    execStmtList oracle fields d (entryPrologue guards) =
      .continue { d with world := d.world.writePhysicalMemoryValue 64 128 } := by
  rw [entryPrologue, execStmtList_cons,
    exec_mstore (eval_literal 64) (eval_literal 128),
    wordNormalize_eq_of_lt (show (64 : Nat) < 2 ^ 256 by decide),
    wordNormalize_eq_of_lt (show (128 : Nat) < 2 ^ 256 by decide)]
  exact execGuards h

/-! ## Returned values -/

/-- A return type supported at the entry boundary: word types (`uintN`, `address`, `bool`)
    and fixed-size bytes (`bytes1`..`bytes32`). -/
def isRetTy : SolType → Bool
  | .bytesN n => decide (0 < n ∧ n ≤ 32)
  | ty => isWordTy ty

/-- SolidCore's declaration type for a supported return type. -/
def retCTy : SolType → Ty
  | .bytesN n => .fixedBytes n
  | ty => cTyD ty

/-- Entry return spec `(bits, shift)`: SolidCore returns `v < 2^bits`, model returns `v * 2^shift`.
    Word types have `shift = 0`; `bytesN n` has `bits = 8 * n` and `shift = 8 * (32 - n)`. -/
def retSpec : SolType → Nat × Nat
  | .bytesN n => (8 * n, 8 * (32 - n))
  | ty => (wordBits ty, 0)

/-- The declared SolidCore return types match `tys` with entry specs `rets`. -/
def RetsOK (cfn : FunctionDef) (tys : List SolType) (rets : List (Nat × Nat)) : Prop :=
  (∀ ty ∈ tys, isRetTy ty = true) ∧ cfn.returns.map (·.ty) = tys.map retCTy ∧
    rets = tys.map retSpec

theorem wordBits_le {ty : SolType} (h : isWordTy ty = true) : wordBits ty ≤ 256 := by
  cases ty <;> simp_all [isWordTy, wordBits]

theorem inRange_of_lt {ty : SolType} (h : isWordTy ty = true) {w : SWord}
    (hw : w.val < 2 ^ wordBits ty) : ty.inRange w = true := by
  cases ty <;> simp_all [isWordTy, SolType.inRange, wordBits]
  omega

theorem retSpec_le {ty : SolType} (h : isRetTy ty = true) :
    (retSpec ty).1 + (retSpec ty).2 ≤ 256 := by
  cases ty <;> simp_all [isRetTy, retSpec, isWordTy, wordBits]
  all_goals omega

theorem untag_words (ws : List Nat) :
    (ws.map Value.word).map Value.untagFixedBytes = ws.map Value.word := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Value.untagFixedBytes]

theorem wordToBytesBE_mul_pow (n : Nat) : ∀ (k v : Nat),
    ABI.wordToBytesBE (n + k) (v * 2 ^ (8 * k)) = ABI.wordToBytesBE n v ++ List.replicate k 0
  | 0, v => by simp
  | k + 1, v => by
      have h1 : v * 2 ^ (8 * (k + 1)) = v * 2 ^ (8 * k) * 256 := by
        rw [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc]
      have hdiv : v * 2 ^ (8 * (k + 1)) / 256 = v * 2 ^ (8 * k) := by
        rw [h1, Nat.mul_div_cancel _ (by decide)]
      rw [show n + (k + 1) = (n + k) + 1 by omega, ABI.wordToBytesBE, hdiv,
        wordToBytesBE_mul_pow n k v, List.replicate_succ', List.append_assoc]
      congr 1; simp [h1, normByte, SolidCore.Solidity.Shared.Account.byte]

theorem isRetTy_cases {ty : SolType} (h : isRetTy ty = true) :
    (∃ n, ty = .bytesN n ∧ 0 < n ∧ n ≤ 32) ∨
      (isWordTy ty = true ∧ retCTy ty = cTyD ty ∧ retSpec ty = (wordBits ty, 0)) := by
  cases ty <;> simp_all [isRetTy, isWordTy, retCTy, retSpec]

theorem retCTy_coerce_word {ty : SolType} (h : isRetTy ty = true) {v : Nat}
    (hv : v < 2 ^ (retSpec ty).1) :
    ∃ rv, (retCTy ty).coerceValue? (Value.word v) = some rv ∧
      rv.untagFixedBytes = Value.word v := by
  rcases isRetTy_cases h with ⟨n, rfl, _, _⟩ | ⟨hw, hct, hsp⟩
  · exact ⟨Value.fixedBytes n v, rfl, by simp [Value.untagFixedBytes]⟩
  · rw [hsp] at hv; rw [hct]
    have hlt : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) (wordBits_le hw))
    have hc := coerceValue_cTyD hw (inRange_of_lt hw (w := ⟨v, hlt⟩) hv)
    exact ⟨Value.word v, hc, by simp [Value.untagFixedBytes]⟩

theorem retCTy_encodeStatic {ty : SolType} (h : isRetTy ty = true) {v : Nat}
    (hv : v < 2 ^ (retSpec ty).1) :
    ABI.encodeStaticValue? (retCTy ty) (Value.word v) =
      some ((wordBytes (v * 2 ^ (retSpec ty).2)).map UInt8.toNat) := by
  rcases isRetTy_cases h with ⟨n, rfl, h1, h2⟩ | ⟨hw, hct, hsp⟩
  · simp only [retSpec] at hv ⊢
    have h256 : v * 2 ^ (8 * (32 - n)) < 2 ^ 256 := by
      have hm : v * 2 ^ (8 * (32 - n)) < 2 ^ (8 * n) * 2 ^ (8 * (32 - n)) :=
        Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      rw [← Nat.pow_add, show 8 * n + 8 * (32 - n) = 256 by omega] at hm
      exact hm
    have hv256 : v < 2 ^ 256 :=
      Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    have hfit : ABI.fixedBytesFits n v = true := by
      simp [ABI.fixedBytesFits, ABI.wordBytes, norm_of_lt hv256, h1, h2, hv]
    have hwb : (wordBytes (v * 2 ^ (8 * (32 - n)))).map UInt8.toNat =
        ABI.wordToBytesBE 32 (v * 2 ^ (8 * (32 - n))) := by
      rw [← encodeWord_eq_wordBytes h256]; simp [ABI.encodeWord, ABI.wordBytes, norm_of_lt h256]
    have h32 : ABI.wordToBytesBE 32 (v * 2 ^ (8 * (32 - n))) =
        ABI.wordToBytesBE n v ++ List.replicate (32 - n) 0 := by
      have hm := wordToBytesBE_mul_pow n (32 - n) v
      rwa [show n + (32 - n) = 32 by omega] at hm
    rw [retCTy, ABI.encodeStaticValue?, hfit, if_pos rfl, hwb, h32, ABI.wordBytes]
  · rw [hsp] at hv ⊢; rw [hct]
    simp only [Nat.pow_zero, Nat.mul_one] at hv ⊢
    have hlt : v < 2 ^ 256 := Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) (wordBits_le hw))
    have henc : ABI.encodeStaticValue? (cTyD ty) (Value.word v) = some (ABI.encodeWord v) := by
      cases ty with
      | uintN bits =>
          simp only [isWordTy, decide_eq_true_eq] at hw
          have hc : cTyD (.uintN bits) = Ty.uint256 := by simp [cTyD, cTy?, hw]
          rw [hc]; rfl
      | address =>
          have hv160 : v < 2 ^ 160 := by simpa [wordBits] using hv
          simp [cTyD, cTy?, ABI.encodeStaticValue?, ABI.addressFits, norm_of_lt hlt]
          omega
      | bool =>
          have h01 : v = 0 ∨ v = 1 := by simp [wordBits] at hv; omega
          rcases h01 with rfl | rfl <;> simp [cTyD, cTy?, ABI.encodeStaticValue?, wordEq]
      | _ => simp [isWordTy] at hw
    rw [henc, encodeWord_eq_wordBytes hlt]

theorem retCTy_isDynamic {ty : SolType} (h : isRetTy ty = true) :
    ABI.Ty.isDynamicAbi (retCTy ty) = false := by
  cases ty <;> simp_all [isRetTy, isWordTy, retCTy, cTyD, cTy?, ABI.Ty.isDynamicAbi]

theorem retCTy_headWords {ty : SolType} (h : isRetTy ty = true) :
    ABI.Ty.abiHeadWords? (retCTy ty) = some 1 := by
  cases ty <;> simp_all [isRetTy, isWordTy, retCTy, cTyD, cTy?, ABI.Ty.abiHeadWords?,
    ABI.Ty.isDynamicAbi, ABI.Ty.staticAbiHeadWords?]

theorem listAbiHeadWords_ret : ∀ {tys : List SolType}, (∀ ty ∈ tys, isRetTy ty = true) →
    ABI.Ty.listAbiHeadWords? (tys.map retCTy) = some tys.length
  | [], _ => rfl
  | ty :: tys, h => by
      have ih := listAbiHeadWords_ret (tys := tys) (fun t ht => h t (by simp [ht]))
      simp [ABI.Ty.listAbiHeadWords?, retCTy_headWords (h ty (by simp)), ih, Nat.add_comm]

theorem encodeValuesAux_ret : ∀ {tys : List SolType} {mws cws : List Nat} {off : Nat},
    (∀ ty ∈ tys, isRetTy ty = true) → WordsMatch (tys.map retSpec) mws cws →
    ABI.encodeValuesAux? (tys.map retCTy) (cws.map Value.word) off =
      some ((mws.flatMap wordBytes).map UInt8.toNat, [], off)
  | [], [], [], _, _, _ => rfl
  | ty :: tys, w :: mws, v :: cws, off, h, ⟨hv, hw, hm⟩ => by
      have hty := h ty (by simp)
      have hw' : w = v * 2 ^ (retSpec ty).2 := hw
      subst hw'
      simp only [List.map_cons, ABI.encodeValuesAux?, retCTy_isDynamic hty, Bool.false_eq_true,
        ↓reduceIte, retCTy_encodeStatic hty hv,
        encodeValuesAux_ret (fun t ht => h t (by simp [ht])) hm, List.flatMap_cons,
        List.map_append]
  | [], _, _ :: _, _, _, h | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h |
    _ :: _, _ :: _, [], _, _, h => by simp [WordsMatch] at h

theorem coerce_ret_list {rt : Runtime} :
    ∀ {bs : List BindingDecl} {tys : List SolType} {mws cws : List Nat},
    bs.map (·.ty) = tys.map retCTy → (∀ ty ∈ tys, isRetTy ty = true) →
    WordsMatch (tys.map retSpec) mws cws →
    ∃ rvs, coerceReturnBindings.coerce rt bs (cws.map Value.word) = .ok rvs ∧
      rvs.map Value.untagFixedBytes = cws.map Value.word
  | [], [], [], [], _, _, _ => ⟨[], rfl, rfl⟩
  | b :: bs, ty :: tys, w :: mws, v :: cws, hb, h, ⟨hv, _, hm⟩ => by
      simp only [List.map_cons, List.cons.injEq] at hb
      obtain ⟨rv, hrc, hru⟩ := retCTy_coerce_word (h ty (by simp)) hv
      obtain ⟨rvs, hcs, hus⟩ := coerce_ret_list (rt := rt) hb.2 (fun t ht => h t (by simp [ht])) hm
      exact ⟨rv :: rvs, by
        have hd : rt.derefMemoryValueDeep (Value.word v) = .ok (Value.word v) := by
          simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]
        simp [coerceReturnBindings.coerce, hd, hb.1, hrc, hcs, bind, Except.bind],
        by simp [hru, hus]⟩
  | [], _ :: _, _, _, hb, _, _ | _ :: _, [], _, _, hb, _, _ => by simp at hb
  | _, _ :: _, [], _, _, _, h | _, _ :: _, _ :: _, [], _, _, h => by simp [WordsMatch] at h
  | _, [], _ :: _, _, _, _, h | _, [], [], _ :: _, _, _, h => by simp [WordsMatch] at h

theorem callBodyResult_ret {cfn : FunctionDef} {cs : State} {rt' : Runtime}
    {tys : List SolType} {rets : List (Nat × Nat)} {mws cws : List Nat}
    (hR : RetsOK cfn tys rets) (hm : WordsMatch rets mws cws) :
    cfn.callBodyResult cs (.returned rt' (cws.map Value.word)) =
      .returned rt'.state (cws.map Value.word) := by
  rw [hR.2.2] at hm
  cases cws with
  | nil =>
      cases tys with
      | nil =>
          have hr : cfn.returns = [] := List.map_eq_nil_iff.mp hR.2.1
          simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, hr,
            collectReturnBindings, collectReturnBindings.collect]
      | cons _ _ => cases mws <;> simp [WordsMatch] at hm
  | cons v vs =>
      obtain ⟨rvs, hrc, hru⟩ := coerce_ret_list (rt := rt') hR.2.1 hR.1 hm
      simp only [FunctionDef.callBodyResult, List.map_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, FunctionDef.coerceReturnValues, coerceReturnBindings]
      rw [List.map_cons] at hrc hru
      simp [hrc, hru]

theorem encodeValues_match {cfn : FunctionDef} {tys : List SolType} {rets : List (Nat × Nat)}
    {mws cws : List Nat} (hR : RetsOK cfn tys rets) (hm : WordsMatch rets mws cws) :
    ABI.encodeValues? (cfn.returns.map (·.ty)) (cws.map Value.word) =
      some ((mws.flatMap wordBytes).map UInt8.toNat) := by
  rw [hR.2.2] at hm
  rw [hR.2.1]
  simp [ABI.encodeValues?, listAbiHeadWords_ret hR.1, encodeValuesAux_ret hR.1 hm]

/-! ## The entry theorem -/

/-- How the body ends: a body that may fall through is a void function whose model body ends
    with `stop`; the return types are `tys` with specs `rets`. -/
def EndOK (ft : Bool) (cfn : FunctionDef) (tail : List MStmt) (tys : List SolType)
    (rets : List (Nat × Nat)) : Prop :=
  RetsOK cfn tys rets ∧ (ft = true → tail = [.stop] ∧ cfn.returns = []) ∧
    (ft = false → tail = [])

theorem final_of_out {X : DCtx} {S0 : DScope} {d0 : DenoteState} {D : List String} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {rt : Runtime} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {o : StmtOutcome} {r : Result} {tail : List MStmt}
    (ho : OutRel X S0 d0 D ft false (.entry rets) rt o r) (hend : EndOK ft cfn tail tys rets)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    ∃ fr, finishFrame (beginTransaction world) (match o with
        | .continue next => execStmtList X.oracle X.fields next tail
        | .stop next => .stop next
        | .return value next => .return value next
        | .revert => .revert
        | .revertWithData data => .revertWithData data) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs X.ev0 fr
        (some (cfn.callBodyResult cs r)) := by
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    obtain ⟨hft, hR', _⟩ := ho
    obtain ⟨htail, hret⟩ := hend.2.1 hft
    subst htail
    have hcb : cfn.callBodyResult cs (.normal rt') = .returned rt'.state [] := by
      simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, hret, collectReturnBindings,
        collectReturnBindings.collect]
    refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.stop]) = _
      rw [execStmtList_singleton, exec_stop]; rfl
    · rw [hcb, hret]
      exact ⟨rfl, by simp [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, ABI.encodeValuesAux?],
        hR'.storage, hR'.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    have henc := encodeValues_match hend.1 hm
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    rw [callBodyResult_ret hend.1 hm]
    exact ⟨rfl, henc, hsto, hlog⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, rfl, rfl, ho, storageAgrees_begin hS, by rw [hev]; exact logsAgree_nil _ _ _⟩

/-- A terminating body gives a leaf call tree (no request), at every large fuel. -/
theorem call_of_bodyEvals {table : FunctionTable} {ctx : Context} {fn : FunctionDef}
    {cs : State} {args : List Value} {frame : Frame} {r : Result}
    (hAcc : fn.acceptsValue ctx.value = true) (hFrame : fn.initialFrame? args = some frame)
    (hBody : StmtEvals table ctx (entryRuntime ctx cs frame) fn.body r) :
    ∃ n, ∀ m, n ≤ m → fn.call m table ctx cs args = some (pure (fn.callBodyResult cs r)) := by
  obtain ⟨n, hn⟩ := hBody.mono
  refine ⟨n, fun m hm => ?_⟩
  have h := hn m hm
  simp only [entryRuntime] at h
  simp [FunctionDef.call, FunctionDef.evalBodyEntry, Functor.map, Pure.pure,
    EvmCompiler.Simulation.Interaction.pure, EvmCompiler.Simulation.Interaction.map,
    EvmCompiler.Simulation.Interaction.bind, hAcc, hFrame, h]

/-- **Entry**, request-free form: the call tree is a leaf whose result agrees. -/
theorem directAgreesT_of_entry {X : DCtx} {S0 S' : DScope} {ft : Bool} {tys : List SolType}
    {rets : List (Nat × Nat)} {pro ms tail : List MStmt} {cfn : FunctionDef}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {args : List Value} {frame : Frame}
    {d1 : DenoteState}
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) pro =
      .continue d1)
    (hR : SRel X S0 d1 d1 (entryRuntime X.ctx cs frame))
    (hAcc : cfn.acceptsValue X.ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hbody : StmtOK X S0 S' ft false (.entry rets) ms cfn.body) (hend : EndOK ft cfn tail tys rets)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    DirectAgreesT X.oracle X.fields X.errs X.evs (pro ++ (ms ++ tail)) X.P X.table cfn world
      bindings bc imm X.ctx cs args := by
  obtain ⟨r, hr, ho⟩ := hbody d1 d1 _ hR
  obtain ⟨n, hn⟩ := call_of_bodyEvals hAcc hFrame hr
  obtain ⟨fr, hfr, hres⟩ := final_of_out ho hend hS hev
  refine ⟨fr, ?_, n, fun m hm => ⟨_, hn m hm, by rw [← hev]; exact hres⟩⟩
  rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append]
  exact hfr

/-- **Entry**: a body judgment and the entry facts give the direct statement. -/
theorem directAgrees_of_entry {X : DCtx} {S0 S' : DScope} {ft : Bool} {tys : List SolType}
    {rets : List (Nat × Nat)} {pro ms tail : List MStmt} {cfn : FunctionDef}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {args : List Value} {frame : Frame}
    {d1 : DenoteState}
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) pro =
      .continue d1)
    (hR : SRel X S0 d1 d1 (entryRuntime X.ctx cs frame))
    (hAcc : cfn.acceptsValue X.ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hbody : StmtOK X S0 S' ft false (.entry rets) ms cfn.body) (hend : EndOK ft cfn tail tys rets)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    DirectAgrees X.oracle X.fields X.errs X.evs (pro ++ (ms ++ tail)) X.P X.table cfn world
      bindings bc imm X.ctx cs args :=
  (directAgreesT_of_entry hpro hR hAcc hFrame hbody hend hS hev).direct

end VeritySolidCore.Direct
