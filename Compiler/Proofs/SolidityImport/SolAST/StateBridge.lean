import Compiler.Proofs.SolidityImport.SolAST.Eval
import Compiler.Proofs.SolidityImport.SolcoreBridge
import Compiler.SolidityImport.EntryPointInvariants

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (Address Account WorldState TransactionJournal SolcoreFrameSnapshot SolcoreExecState)

/-!
# Stage 1 Backbone: `SolAST` ↔ `Verity.Core.Model.Denote` State & Outcome Bridge (`WP-1B`)

Establishes the shared semantic refinement infrastructure connecting `SolAST`
(`Eval.lean`) to `Verity.Core.Model.Denote` and `Transactions.lean` (`executeBody` /
`finishFrame` / `DecodedCall`):

1. **Keccak-256 Memory-Slice Locality & Mapping Slot Consistency**:
   `KeccakLocal`, `hashWord`, `hashPair` (matching the downstream proof library's definitions word-for-word),
   `MappingSlotConsistent`, and scratch-memory `mstore 0; mstore 32; keccak256` lemmas.
2. **Local Variable Renaming / Scope Map (`LocalMap`)**:
   Partial renaming map decoupling `SolAST` source locals from compiler-synthesized
   Verity temporaries (`__sol_tmp_*`) and scratch memory offsets.
3. **Transaction Environment & State Refinement**:
   `TxEnvAligned`, `SolStateRefinesDenote`, and `of_solcoreStateRefines`.
4. **Core State Preservation & Framing Lemmas**:
   Preservation across `sstore`, `tstore`, `setLocal` (in-place update and fresh
   insertion), unmapped Verity temp binding (`bindTemp`), scratch `mstore`
   (`writePhysicalMemoryValue`), `emitLog`, `inUnchecked` toggling, and
   `_verity_raw_storage` (`HasRawStorageField`) reads and writes.
5. **Initial World Alignment, `beginTransaction`, Outcome Refinement, & Entry Bridging**:
   `worldToSolTxEnv`, `mkInitialSolState`, `InitialWorldAligned`,
   `SolOutcomeRefinesStmtOutcome`, `SolOutcomeRefinesFrameResult`,
   `solOutcomeRefinesStmtOutcome_to_frameResult`, `solOutcomeRefinesFrameResult_revert_rollback`,
   `nonpayable_guard_refines_revert`, and `DecodedCall` / `bindParams` bridges.
-/

/-! ## 1. Keccak-256 Memory-Slice Locality & Mapping Slot Consistency -/

/-- Standard EVM Keccak-256 slice locality on memory offsets `0..32` and `0..64`,
    plus 256-bit word range. Matches the downstream proof library's definition exactly. -/
structure KeccakLocal (oracle : DenoteOracle) : Prop where
  word256 : ∀ m off sz, oracle.keccakMemorySlice m off sz < 2 ^ 256
  local32 : ∀ m₁ m₂, m₁ 0 = m₂ 0 →
    oracle.keccakMemorySlice m₁ 0 32 = oracle.keccakMemorySlice m₂ 0 32
  local64 : ∀ m₁ m₂, m₁ 0 = m₂ 0 → m₁ 32 = m₂ 32 →
    oracle.keccakMemorySlice m₁ 0 64 = oracle.keccakMemorySlice m₂ 0 64

/-- Canonical 1-word Keccak-256 hash `keccak256(abi.encode(a))` (dynamic array base slot). -/
def hashWord (oracle : DenoteOracle) (a : Nat) : Nat :=
  oracle.keccakMemorySlice (fun i => if i = 0 then Verity.Core.Uint256.ofNat a else 0) 0 32

/-- Canonical 2-word Keccak-256 hash `keccak256(abi.encode(k, base))` (Solidity mapping slot). -/
def hashPair (oracle : DenoteOracle) (k base : Nat) : Nat :=
  oracle.keccakMemorySlice
    (fun i => if i = 0 then Verity.Core.Uint256.ofNat k
              else if i = 32 then Verity.Core.Uint256.ofNat base else 0) 0 64

/-- Agreement between `oracle.mappingSlot base key` and `keccak256(abi.encode(key, base))`
    at the 256-bit `Word` level. -/
def MappingSlotConsistent (oracle : DenoteOracle) : Prop :=
  ∀ base key : Word,
    Word.ofNatModulo (oracle.mappingSlot base.val key.val) =
      Word.ofNatModulo (hashPair oracle key.val base.val)

theorem hashWord_lt {oracle : DenoteOracle} (hK : KeccakLocal oracle) (a : Nat) :
    hashWord oracle a < 2 ^ 256 :=
  hK.word256 _ _ _

theorem hashPair_lt {oracle : DenoteOracle} (hK : KeccakLocal oracle) (k base : Nat) :
    hashPair oracle k base < 2 ^ 256 :=
  hK.word256 _ _ _

theorem wordNormalize_eq_of_lt {x : Nat} (hx : x < 2 ^ 256) :
    Denote.wordNormalize x = x := by
  unfold Denote.wordNormalize Verity.Core.Uint256.ofNat Verity.Core.Uint256.modulus
  exact Nat.mod_eq_of_lt hx

theorem wordNormalize_hashWord {oracle : DenoteOracle} (hK : KeccakLocal oracle) (a : Nat) :
    Denote.wordNormalize (hashWord oracle a) = hashWord oracle a :=
  wordNormalize_eq_of_lt (hashWord_lt hK a)

theorem wordNormalize_hashPair {oracle : DenoteOracle} (hK : KeccakLocal oracle) (k base : Nat) :
    Denote.wordNormalize (hashPair oracle k base) = hashPair oracle k base :=
  wordNormalize_eq_of_lt (hashPair_lt hK k base)

theorem keccakSlice_eq_hashWord {oracle : DenoteOracle} (hK : KeccakLocal oracle)
    (m : Nat → Verity.Core.Uint256) (a : Nat) (h0 : m 0 = Verity.Core.Uint256.ofNat a) :
    oracle.keccakMemorySlice m 0 32 = hashWord oracle a :=
  hK.local32 m _ (by simpa using h0)

theorem keccakSlice_eq_hashPair {oracle : DenoteOracle} (hK : KeccakLocal oracle)
    (m : Nat → Verity.Core.Uint256) (k base : Nat)
    (h0 : m 0 = Verity.Core.Uint256.ofNat k) (h32 : m 32 = Verity.Core.Uint256.ofNat base) :
    oracle.keccakMemorySlice m 0 64 = hashPair oracle k base :=
  hK.local64 m _ (by simpa using h0) (by simpa using h32)

theorem writePhysicalMemoryValue_read_zero (w : Verity.ContractState) (v : Nat) :
    (w.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat v)).memory 0 =
      Verity.Core.Uint256.ofNat v :=
  PhysicalMemory.writePhysicalMemoryValue_at w 0 (Verity.Core.Uint256.ofNat v)

theorem writePhysicalMemoryValue_read_32 (w : Verity.ContractState) (v : Nat) :
    (w.writePhysicalMemoryValue 32 (Verity.Core.Uint256.ofNat v)).memory 32 =
      Verity.Core.Uint256.ofNat v :=
  PhysicalMemory.writePhysicalMemoryValue_at w 32 (Verity.Core.Uint256.ofNat v)

theorem writePhysicalMemoryValue_0_then_32_read_0 (w : Verity.ContractState) (v0 v32 : Nat) :
    ((w.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat v0)).writePhysicalMemoryValue 32
      (Verity.Core.Uint256.ofNat v32)).memory 0 = Verity.Core.Uint256.ofNat v0 := by
  have hcoh := PhysicalMemory.writePhysicalMemoryValue_coherent w 0 (Verity.Core.Uint256.ofNat v0)
  rw [PhysicalMemory.writePhysicalMemoryValue_aligned_cell _ 32 0 _ hcoh rfl (by decide)
    (Or.inl (by omega))]
  exact PhysicalMemory.writePhysicalMemoryValue_at w 0 (Verity.Core.Uint256.ofNat v0)

/-- Writing scratch memory slot `0` then slot `32` establishes both words simultaneously. -/
theorem writePhysicalMemoryValue_0_then_32 (w : Verity.ContractState) (v0 v32 : Nat) :
    let w' := (w.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat v0)).writePhysicalMemoryValue 32
      (Verity.Core.Uint256.ofNat v32)
    w'.memory 0 = Verity.Core.Uint256.ofNat v0 ∧
      w'.memory 32 = Verity.Core.Uint256.ofNat v32 :=
  ⟨writePhysicalMemoryValue_0_then_32_read_0 w v0 v32,
   PhysicalMemory.writePhysicalMemoryValue_at _ 32 (Verity.Core.Uint256.ofNat v32)⟩

theorem keccakSlice_writePhysicalMemoryValue_0_then_32
    {oracle : DenoteOracle} (hK : KeccakLocal oracle)
    (w : Verity.ContractState) (k base : Nat) :
    oracle.keccakMemorySlice
      (((w.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat k)).writePhysicalMemoryValue 32
        (Verity.Core.Uint256.ofNat base)).memory) 0 64 =
      hashPair oracle k base := by
  rcases writePhysicalMemoryValue_0_then_32 w k base with ⟨h0, h32⟩
  exact keccakSlice_eq_hashPair hK _ k base h0 h32

theorem MappingSlotConsistent.val_ofNatModulo_eq_hashPair
    {oracle : DenoteOracle} (hM : MappingSlotConsistent oracle) (hK : KeccakLocal oracle)
    (base key : Word) :
    (Word.ofNatModulo (oracle.mappingSlot base.val key.val)).val =
      hashPair oracle key.val base.val := by
  rw [hM base key, Word.val_ofNatModulo]
  exact Nat.mod_eq_of_lt (hashPair_lt hK key.val base.val)

theorem MappingSlotConsistent.mod_eq_hashPair
    {oracle : DenoteOracle} (hM : MappingSlotConsistent oracle) (hK : KeccakLocal oracle)
    (base key : Word) :
    oracle.mappingSlot base.val key.val % 2 ^ 256 = hashPair oracle key.val base.val := by
  simpa [Word.val_ofNatModulo, wordModulus] using
    hM.val_ofNatModulo_eq_hashPair hK base key

theorem MappingSlotConsistent.wordNormalize_eq_hashPair
    {oracle : DenoteOracle} (hM : MappingSlotConsistent oracle) (hK : KeccakLocal oracle)
    (base key : Word) :
    Denote.wordNormalize (oracle.mappingSlot base.val key.val) =
      hashPair oracle key.val base.val := by
  change oracle.mappingSlot base.val key.val % 2 ^ 256 = hashPair oracle key.val base.val
  exact hM.mod_eq_hashPair hK base key

theorem mappingSlotConsistent_iff_mod_eq
    {oracle : DenoteOracle} (hK : KeccakLocal oracle) :
    MappingSlotConsistent oracle ↔
      ∀ base key : Word,
        oracle.mappingSlot base.val key.val % 2 ^ 256 = hashPair oracle key.val base.val := by
  constructor
  · intro hM base key
    exact hM.mod_eq_hashPair hK base key
  · intro hMod base key
    apply Fin.ext
    rw [Word.val_ofNatModulo, Word.val_ofNatModulo]
    unfold wordModulus
    rw [hMod base key, Nat.mod_eq_of_lt (hashPair_lt hK key.val base.val)]

/-! ## 2. Local Variable Scope / Renaming Map (`LocalMap`) -/

/-- Partial renaming map from `SolAST` local variable names to `Denote` binding names. -/
abbrev LocalMap := String → Option String

namespace LocalMap

def empty : LocalMap := fun _ => none

def id : LocalMap := fun s => some s

def insert (m : LocalMap) (solName verName : String) : LocalMap :=
  fun s => if s = solName then some verName else m s

def erase (m : LocalMap) (solName : String) : LocalMap :=
  fun s => if s = solName then none else m s

/-- `verName` is not in the image of `m` (e.g. a fresh `__sol_tmp_*` Verity temporary). -/
def disjointTarget (m : LocalMap) (verName : String) : Prop :=
  ∀ solName, m solName ≠ some verName

/-- Distinct `SolAST` locals mapped by `m` never alias the same `Denote` local. -/
def injectiveOn (m : LocalMap) : Prop :=
  ∀ s₁ s₂ v, m s₁ = some v → m s₂ = some v → s₁ = s₂

@[simp] theorem empty_apply (s : String) : empty s = none := rfl

@[simp] theorem id_apply (s : String) : id s = some s := rfl

@[simp] theorem insert_same (m : LocalMap) (solName verName : String) :
    (m.insert solName verName) solName = some verName := by
  simp [insert]

@[simp] theorem insert_other (m : LocalMap) {solName query : String} (verName : String)
    (hNe : query ≠ solName) :
    (m.insert solName verName) query = m query := by
  simp [insert, hNe]

@[simp] theorem erase_same (m : LocalMap) (solName : String) :
    (m.erase solName) solName = none := by
  simp [erase]

@[simp] theorem erase_other (m : LocalMap) {solName query : String}
    (hNe : query ≠ solName) :
    (m.erase solName) query = m query := by
  simp [erase, hNe]

theorem disjointTarget_empty (verName : String) :
    empty.disjointTarget verName := by
  intro _ h; cases h

theorem injectiveOn_empty : empty.injectiveOn := by
  intro _ _ _ h; cases h

theorem injectiveOn_id : id.injectiveOn := by
  intro _ _ _ h1 h2
  injection h1 with e1
  injection h2 with e2
  exact e1.trans e2.symm

theorem disjointTarget_erase {m : LocalMap} {verName : String}
    (hDisj : m.disjointTarget verName) (solName : String) :
    (m.erase solName).disjointTarget verName := by
  intro s
  by_cases hEq : s = solName
  · subst hEq; simp
  · simpa [hEq] using hDisj s

theorem disjointTarget_insert {m : LocalMap} {solName verName otherVer : String}
    (hDisj : m.disjointTarget otherVer) (hNe : verName ≠ otherVer) :
    (m.insert solName verName).disjointTarget otherVer := by
  intro s
  by_cases hEq : s = solName
  · subst hEq
    simp [Option.some.injEq, hNe]
  · simpa [hEq] using hDisj s

theorem injectiveOn_erase {m : LocalMap} (hInj : m.injectiveOn) (solName : String) :
    (m.erase solName).injectiveOn := by
  intro s₁ s₂ v h1 h2
  by_cases e1 : s₁ = solName
  · subst e1; simp at h1
  · by_cases e2 : s₂ = solName
    · subst e2; simp at h2
    · simp only [erase_other _ e1] at h1
      simp only [erase_other _ e2] at h2
      exact hInj s₁ s₂ v h1 h2

theorem injectiveOn_insert_of_erase_disjoint {m : LocalMap} (hInj : m.injectiveOn)
    {solName verName : String} (hDisj : (m.erase solName).disjointTarget verName) :
    (m.insert solName verName).injectiveOn := by
  intro s₁ s₂ v h1 h2
  by_cases e1 : s₁ = solName <;> by_cases e2 : s₂ = solName
  · exact e1.trans e2.symm
  · subst e1
    simp only [insert_same, Option.some.injEq] at h1
    subst v
    simp only [insert_other _ _ e2] at h2
    have hErase : (m.erase s₁) s₂ = some verName := by simpa [e2] using h2
    exact False.elim (hDisj s₂ hErase)
  · subst e2
    simp only [insert_same, Option.some.injEq] at h2
    subst v
    simp only [insert_other _ _ e1] at h1
    have hErase : (m.erase s₂) s₁ = some verName := by simpa [e1] using h1
    exact False.elim (hDisj s₁ hErase)
  · simp only [insert_other _ _ e1] at h1
    simp only [insert_other _ _ e2] at h2
    exact hInj s₁ s₂ v h1 h2

theorem injectiveOn_insert {m : LocalMap} (hInj : m.injectiveOn)
    {solName verName : String} (hDisj : m.disjointTarget verName) :
    (m.insert solName verName).injectiveOn :=
  injectiveOn_insert_of_erase_disjoint hInj (disjointTarget_erase hDisj solName)

theorem insert_eq_self_of_apply {m : LocalMap} {solName verName : String}
    (hMap : m solName = some verName) :
    m.insert solName verName = m := by
  funext s
  by_cases hEq : s = solName
  · subst hEq; simp [hMap]
  · simp [hEq]

theorem erase_disjointTarget_of_apply {m : LocalMap} {solName verName : String}
    (hMap : m solName = some verName) (hInj : m.injectiveOn) :
    (m.erase solName).disjointTarget verName := by
  intro s hSome
  by_cases hEq : s = solName
  · subst hEq; simp at hSome
  · simp only [erase_other _ hEq] at hSome
    exact hEq (hInj s solName verName hSome hMap)

end LocalMap

/-! ## 3. Transaction Environment & State Refinement (`TxEnvAligned`, `SolStateRefinesDenote`) -/

/-- Exact word-level alignment of the 10 EVM transaction/block environment fields,
    the 4-byte function selector, and deployed immutables between `SolTxEnv` and `DenoteState`. -/
structure TxEnvAligned (txEnv : SolTxEnv) (dState : DenoteState) : Prop where
  msgSender_eq : txEnv.msgSender.val = dState.world.sender.val
  msgValue_eq : txEnv.msgValue.val = dState.world.msgValue.val
  thisAddress_eq : txEnv.thisAddress.val = dState.world.thisAddress.val
  txOrigin_eq : txEnv.txOrigin.val = dState.world.txOrigin.val
  blockTimestamp_eq : txEnv.blockTimestamp.val = dState.world.blockTimestamp.val
  blockNumber_eq : txEnv.blockNumber.val = dState.world.blockNumber.val
  chainId_eq : txEnv.chainId.val = dState.world.chainId.val
  baseFee_eq : txEnv.baseFee.val = dState.world.baseFee.val
  gasPrice_eq : txEnv.gasPrice.val = dState.world.gasPrice.val
  selfBalance_eq : txEnv.selfBalance.val = dState.world.selfBalance.val
  selector_eq : txEnv.selector = dState.selector
  immutables_eq : ∀ name : String, (txEnv.immutables name).val = (dState.immutable name).val

/-- Transfer `TxEnvAligned` across a `DenoteState` transition that preserves the 10
    EVM environment fields, `selector`, and `immutable`. -/
theorem TxEnvAligned.of_same_env
    {txEnv : SolTxEnv} {d₁ d₂ : DenoteState}
    (h : TxEnvAligned txEnv d₁)
    (hSender : d₂.world.sender = d₁.world.sender)
    (hValue : d₂.world.msgValue = d₁.world.msgValue)
    (hThis : d₂.world.thisAddress = d₁.world.thisAddress)
    (hOrigin : d₂.world.txOrigin = d₁.world.txOrigin)
    (hTs : d₂.world.blockTimestamp = d₁.world.blockTimestamp)
    (hBn : d₂.world.blockNumber = d₁.world.blockNumber)
    (hChain : d₂.world.chainId = d₁.world.chainId)
    (hBaseFee : d₂.world.baseFee = d₁.world.baseFee)
    (hGasPrice : d₂.world.gasPrice = d₁.world.gasPrice)
    (hSelfBal : d₂.world.selfBalance = d₁.world.selfBalance)
    (hSel : d₂.selector = d₁.selector)
    (hImm : d₂.immutable = d₁.immutable) :
    TxEnvAligned txEnv d₂ :=
  { msgSender_eq := by rw [hSender]; exact h.msgSender_eq
    msgValue_eq := by rw [hValue]; exact h.msgValue_eq
    thisAddress_eq := by rw [hThis]; exact h.thisAddress_eq
    txOrigin_eq := by rw [hOrigin]; exact h.txOrigin_eq
    blockTimestamp_eq := by rw [hTs]; exact h.blockTimestamp_eq
    blockNumber_eq := by rw [hBn]; exact h.blockNumber_eq
    chainId_eq := by rw [hChain]; exact h.chainId_eq
    baseFee_eq := by rw [hBaseFee]; exact h.baseFee_eq
    gasPrice_eq := by rw [hGasPrice]; exact h.gasPrice_eq
    selfBalance_eq := by rw [hSelfBal]; exact h.selfBalance_eq
    selector_eq := by rw [hSel]; exact h.selector_eq
    immutables_eq := fun name => by rw [hImm]; exact h.immutables_eq name }

/-- State refinement between `SolAST`'s `SolState` and Verity's `DenoteState` relative to
    `localMap`, `errors`, and the frame-entry `initialWorld`.
    Deliberately leaves scratch memory offsets and unmapped Verity temporaries unconstrained. -/
structure SolStateRefinesDenote
    (localMap : LocalMap)
    (errors : List ErrorDef)
    (sState : SolState)
    (dState : DenoteState)
    (initialWorld : Verity.ContractState) : Prop where
  storage_eq :
    ∀ slot : Word, (sState.exec.sload slot).val = (dState.world.readSlot slot.val).val
  transient_eq :
    ∀ slot : Word, (sState.exec.tload slot).val = (dState.world.readTransient slot.val).val
  locals_eq :
    ∀ solName verName, localMap solName = some verName →
      (sState.exec.getLocal solName).val = Denote.lookupValue dState.bindings verName
  journal_len_eq :
    sState.exec.journal.logs.length = dState.world.events.length
  checkpoint_storage_eq :
    ∀ slot : Word,
      (sState.exec.checkpoint.world.storageRead sState.exec.contractAddress slot).val =
        (initialWorld.readSlot slot.val).val
  checkpoint_transient_eq :
    ∀ slot : Word,
      (sState.exec.checkpoint.transientStorage slot).val =
        (initialWorld.readTransient slot.val).val
  checkpoint_journal_len_eq :
    sState.exec.checkpoint.journal.logs.length = initialWorld.events.length
  txEnv_aligned :
    TxEnvAligned sState.txEnv dState
  errors_eq :
    errors = dState.errors

/-- Bridge from `SolcoreBridge.StateRefines` to `SolStateRefinesDenote LocalMap.id`. -/
theorem of_solcoreStateRefines
    {errors : List ErrorDef} {sState : SolState} {dState : DenoteState}
    {initialWorld : Verity.ContractState}
    (hCore : SolcoreBridge.StateRefines sState.exec dState initialWorld)
    (hTx : TxEnvAligned sState.txEnv dState)
    (hErr : errors = dState.errors) :
    SolStateRefinesDenote LocalMap.id errors sState dState initialWorld :=
  { storage_eq := hCore.storage_eq
    transient_eq := hCore.transient_eq
    locals_eq := by
      intro solName verName hMap
      simp only [LocalMap.id_apply, Option.some.injEq] at hMap
      subst hMap
      exact hCore.locals_eq solName
    journal_len_eq := hCore.journal_len_eq
    checkpoint_storage_eq := hCore.checkpoint_storage_eq
    checkpoint_transient_eq := hCore.checkpoint_transient_eq
    checkpoint_journal_len_eq := hCore.checkpoint_journal_len_eq
    txEnv_aligned := hTx
    errors_eq := hErr }

/-! ## 4. Core State Preservation & Framing Lemmas -/

@[simp] theorem sstore_contractAddress (exec : SolcoreExecState) (slot valWord : Word) :
    (exec.sstore slot valWord).contractAddress = exec.contractAddress := rfl

@[simp] theorem tstore_contractAddress (exec : SolcoreExecState) (slot valWord : Word) :
    (exec.tstore slot valWord).contractAddress = exec.contractAddress := rfl

@[simp] theorem setLocal_contractAddress (exec : SolcoreExecState) (name : String) (valWord : Word) :
    (exec.setLocal name valWord).contractAddress = exec.contractAddress := rfl

@[simp] theorem emitLog_contractAddress (exec : SolcoreExecState) (topics : List Word) (payload : Word) :
    (exec.emitLog topics payload).contractAddress = exec.contractAddress := rfl

/-- Canonical lowering of `SolEnvVar` to `Compiler.CompilationModel.Expr`. -/
def solEnvVarToVerityExpr : SolEnvVar → Compiler.CompilationModel.Expr
  | .msgSender => .caller
  | .msgValue => .msgValue
  | .thisAddress => .contractAddress
  | .txOrigin => .txOrigin
  | .blockTimestamp => .blockTimestamp
  | .blockNumber => .blockNumber
  | .chainId => .chainid
  | .baseFee => .baseFee
  | .gasPrice => .gasPrice
  | .selfBalance => .selfBalance

theorem evalEnvVar_refines_denote_of_txEnvAligned
    {txEnv : SolTxEnv} {dState : DenoteState}
    (hTx : TxEnvAligned txEnv dState)
    (oracle : DenoteOracle) (fields : List Field) (v : SolEnvVar) :
    Denote.evalExpr oracle fields dState (solEnvVarToVerityExpr v) =
      some (evalEnvVar txEnv v).val := by
  cases v
  · exact congrArg some hTx.msgSender_eq.symm
  · exact congrArg some hTx.msgValue_eq.symm
  · exact congrArg some hTx.thisAddress_eq.symm
  · exact congrArg some hTx.txOrigin_eq.symm
  · exact congrArg some hTx.blockTimestamp_eq.symm
  · exact congrArg some hTx.blockNumber_eq.symm
  · exact congrArg some hTx.chainId_eq.symm
  · exact congrArg some hTx.baseFee_eq.symm
  · exact congrArg some hTx.gasPrice_eq.symm
  · exact congrArg some hTx.selfBalance_eq.symm

/-- Unified environment variable refinement theorem across all 10 `SolEnvVar` constructors. -/
theorem evalEnvVar_refines_denote
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (oracle : DenoteOracle) (fields : List Field) (v : SolEnvVar) :
    Denote.evalExpr oracle fields dState (solEnvVarToVerityExpr v) =
      some (evalEnvVar sState.txEnv v).val :=
  evalEnvVar_refines_denote_of_txEnvAligned hRef.txEnv_aligned oracle fields v

theorem evalImmutable_refines_denote
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (oracle : DenoteOracle) (fields : List Field) (name : String) :
    Denote.evalExpr oracle fields dState (.immutable name) =
      some (sState.txEnv.immutables name).val :=
  congrArg some (hRef.txEnv_aligned.immutables_eq name).symm

/-- Persistent storage write (`sstore` vs `Denote.writeUintSlots`) preserves `SolStateRefinesDenote`. -/
theorem sstore_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (slot valWord : Word) :
    SolStateRefinesDenote localMap errors
      { sState with exec := sState.exec.sstore slot valWord }
      { dState with world := Denote.writeUintSlots dState.world [slot.val] valWord.val }
      initialWorld := by
  refine
    { storage_eq := fun candidate => ?_
      transient_eq := hRef.transient_eq
      locals_eq := hRef.locals_eq
      journal_len_eq := hRef.journal_len_eq
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  by_cases hEq : candidate = slot
  · subst hEq
    simp [SolcoreExecState.sload_sstore_same, Denote.writeUintSlots,
      Verity.ContractState.readSlot, Verity.ContractState.storage,
      Verity.ContractState.writePhysicalSlots, SolcoreBridge.Word.wordNormalize_val,
      SolcoreBridge.Word.toUint256_ofNat_val]
  · have hValNe : candidate.val ≠ slot.val := fun h => hEq (Fin.ext h)
    rw [SolcoreExecState.sload_sstore_other _ _ hEq]
    simpa [Denote.writeUintSlots, Verity.ContractState.readSlot,
      Verity.ContractState.storage, Verity.ContractState.writePhysicalSlots,
      SolcoreBridge.Word.wordNormalize_val, hValNe, Ne.symm hValNe] using hRef.storage_eq candidate

/-- EIP-1153 transient storage write (`tstore` vs `writeTransient`) preserves `SolStateRefinesDenote`. -/
theorem tstore_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (slot valWord : Word) :
    SolStateRefinesDenote localMap errors
      { sState with exec := sState.exec.tstore slot valWord }
      { dState with
          world := dState.world.writeTransient (Denote.wordNormalize slot.val) valWord.toUint256 }
      initialWorld := by
  refine
    { storage_eq := hRef.storage_eq
      transient_eq := fun candidate => ?_
      locals_eq := hRef.locals_eq
      journal_len_eq := hRef.journal_len_eq
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  by_cases hEq : candidate = slot
  · subst hEq
    simp [SolcoreExecState.tload_tstore_same, Verity.ContractState.readTransient,
      Verity.ContractState.transientStorage, Verity.ContractState.writeTransient,
      SolcoreBridge.Word.wordNormalize_val]
  · have hValNe : candidate.val ≠ slot.val := fun h => hEq (Fin.ext h)
    rw [SolcoreExecState.tload_tstore_other _ _ hEq]
    simpa [Verity.ContractState.readTransient, Verity.ContractState.transientStorage,
      Verity.ContractState.writeTransient, SolcoreBridge.Word.wordNormalize_val,
      hValNe, Ne.symm hValNe] using hRef.transient_eq candidate

private theorem lookupValue_bindValue_same (bindings : Env) (name : String) (val : Nat) :
    Denote.lookupValue (Denote.bindValue bindings name val) name = val := by
  simp [Denote.lookupValue, Denote.bindValue]

private theorem lookupValue_bindValue_other (bindings : Env) {written query : String} (val : Nat)
    (hNe : query ≠ written) :
    Denote.lookupValue (Denote.bindValue bindings written val) query =
      Denote.lookupValue bindings query := by
  have hBeq : (written == query) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = written) && decide (a.1 = query))) =
      (fun a => a.1 == query) := by
    funext a
    by_cases h : a.1 = query <;> simp [h, hNe]
  simp [Denote.lookupValue, Denote.bindValue, hBeq, List.find?_filter, hPred]

/-- General `setLocal` preservation when inserting/rebinding `(solName, verName)` whose target
    does not collide with any *other* `SolAST` local in `localMap`. -/
theorem setLocal_insert_preserves_refines_of_erase_disjoint
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {solName verName : String} (valWord : Word)
    (hDisj : (localMap.erase solName).disjointTarget verName) :
    SolStateRefinesDenote (localMap.insert solName verName) errors
      { sState with exec := sState.exec.setLocal solName valWord }
      { dState with bindings := Denote.bindValue dState.bindings verName valWord.val }
      initialWorld := by
  refine
    { storage_eq := hRef.storage_eq
      transient_eq := hRef.transient_eq
      locals_eq := fun qSol qVer hMap => ?_
      journal_len_eq := hRef.journal_len_eq
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  by_cases hSol : qSol = solName
  · subst hSol
    simp only [LocalMap.insert_same, Option.some.injEq] at hMap
    subst hMap
    simp [SolcoreExecState.getLocal, SolcoreExecState.setLocal, lookupValue_bindValue_same]
  · simp only [LocalMap.insert_other _ _ hSol] at hMap
    have hErase : (localMap.erase solName) qSol = some qVer := by
      simpa [hSol] using hMap
    have hVerNe : qVer ≠ verName := fun hEq => by
      subst hEq
      exact hDisj qSol hErase
    have hGet : (sState.exec.setLocal solName valWord).getLocal qSol =
        sState.exec.getLocal qSol := by
      simp [SolcoreExecState.getLocal, SolcoreExecState.setLocal, hSol]
    rw [hGet, lookupValue_bindValue_other _ _ hVerNe]
    exact hRef.locals_eq qSol qVer hMap

/-- Inserting a fresh pair `(solName, verName)` via `LocalMap.insert` when
    `localMap.disjointTarget verName` preserves `SolStateRefinesDenote`. -/
theorem setLocal_insert_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (solName : String) {verName : String} (valWord : Word)
    (hDisj : localMap.disjointTarget verName) :
    SolStateRefinesDenote (localMap.insert solName verName) errors
      { sState with exec := sState.exec.setLocal solName valWord }
      { dState with bindings := Denote.bindValue dState.bindings verName valWord.val }
      initialWorld :=
  setLocal_insert_preserves_refines_of_erase_disjoint hRef valWord
    (LocalMap.disjointTarget_erase hDisj solName)

/-- Updating an already-mapped pair `(solName, verName)` under `localMap.injectiveOn`
    preserves `SolStateRefinesDenote` with the same `localMap`. -/
theorem setLocal_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {solName verName : String} (valWord : Word)
    (hMap : localMap solName = some verName)
    (hInj : localMap.injectiveOn) :
    SolStateRefinesDenote localMap errors
      { sState with exec := sState.exec.setLocal solName valWord }
      { dState with bindings := Denote.bindValue dState.bindings verName valWord.val }
      initialWorld := by
  have hIns := setLocal_insert_preserves_refines_of_erase_disjoint hRef valWord
    (LocalMap.erase_disjointTarget_of_apply hMap hInj)
  rwa [LocalMap.insert_eq_self_of_apply hMap] at hIns

/-- Binding an unmapped compiler temporary (`localMap.disjointTarget tmpName`) in
    `dState.bindings` leaves `SolStateRefinesDenote` unchanged. -/
theorem bindTemp_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {tmpName : String} (val : Nat)
    (hDisj : localMap.disjointTarget tmpName) :
    SolStateRefinesDenote localMap errors
      sState
      { dState with bindings := Denote.bindValue dState.bindings tmpName val }
      initialWorld := by
  refine
    { storage_eq := hRef.storage_eq
      transient_eq := hRef.transient_eq
      locals_eq := fun solName verName hMap => ?_
      journal_len_eq := hRef.journal_len_eq
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  have hNe : verName ≠ tmpName := fun hEq => by
    subst hEq
    exact hDisj solName hMap
  rw [lookupValue_bindValue_other _ _ hNe]
  exact hRef.locals_eq solName verName hMap

/-- Writing scratch memory (`writePhysicalMemoryValue` for `Stmt.mstore`) leaves
    `SolStateRefinesDenote` unchanged. -/
theorem writeMemory_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (off : Nat) (val : Verity.Core.Uint256) :
    SolStateRefinesDenote localMap errors
      sState
      { dState with world := dState.world.writePhysicalMemoryValue off val }
      initialWorld :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    locals_eq := hRef.locals_eq
    journal_len_eq := hRef.journal_len_eq
    checkpoint_storage_eq := hRef.checkpoint_storage_eq
    checkpoint_transient_eq := hRef.checkpoint_transient_eq
    checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
    txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    errors_eq := hRef.errors_eq }

theorem mstore_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {oracle : DenoteOracle} {fields : List Field}
    {offExpr valExpr : Compiler.CompilationModel.Expr} {off val : Nat}
    (hOff : Denote.evalExpr oracle fields dState offExpr = some off)
    (hVal : Denote.evalExpr oracle fields dState valExpr = some val) :
    Denote.execStmt oracle fields dState (.mstore offExpr valExpr) =
      .continue { dState with world := dState.world.writePhysicalMemoryValue off val } ∧
    SolStateRefinesDenote localMap errors
      sState
      { dState with world := dState.world.writePhysicalMemoryValue off val }
      initialWorld := by
  refine ⟨?_, writeMemory_preserves_refines hRef off val⟩
  unfold Denote.execStmt
  simp [hOff, hVal]

/-- Emitting an event log (`emitLog` vs appending to `dState.world.events`) preserves
    `SolStateRefinesDenote`. -/
theorem emitLog_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (topics : List Word) (payload : Word) (ev : Verity.Event) :
    SolStateRefinesDenote localMap errors
      { sState with exec := sState.exec.emitLog topics payload }
      { dState with world := { dState.world with events := dState.world.events ++ [ev] } }
      initialWorld := by
  refine
    { storage_eq := hRef.storage_eq
      transient_eq := hRef.transient_eq
      locals_eq := hRef.locals_eq
      journal_len_eq := ?_
      checkpoint_storage_eq := hRef.checkpoint_storage_eq
      checkpoint_transient_eq := hRef.checkpoint_transient_eq
      checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
      txEnv_aligned := hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      errors_eq := hRef.errors_eq }
  simp [SolcoreExecState.emitLog, TransactionJournal.recordLog, hRef.journal_len_eq]

/-- Toggling `sState.inUnchecked` preserves `SolStateRefinesDenote`. -/
theorem setInUnchecked_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (flag : Bool) :
    SolStateRefinesDenote localMap errors
      { sState with inUnchecked := flag }
      dState
      initialWorld :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    locals_eq := hRef.locals_eq
    journal_len_eq := hRef.journal_len_eq
    checkpoint_storage_eq := hRef.checkpoint_storage_eq
    checkpoint_transient_eq := hRef.checkpoint_transient_eq
    checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
    txEnv_aligned := hRef.txEnv_aligned
    errors_eq := hRef.errors_eq }

/-- Presence of the canonical unpacked persistent `uint256` raw-storage carrier field
    (by default `"_verity_raw_storage"`) in `fields`. -/
def HasRawStorageField (fields : List Field) (fieldName : String := "_verity_raw_storage") : Prop :=
  ∃ field slot,
    findFieldWithResolvedSlot fields fieldName = some (field, slot) ∧
    field.ty = .uint256 ∧
    field.isTransient = false ∧
    field.packedBits = none

/-- Raw storage read via `.storageArrayElement fieldName slotExpr` refines `sState.exec.sload`. -/
theorem rawStorageRead_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {oracle : DenoteOracle} {fields : List Field} {fieldName : String}
    {slotExpr : Compiler.CompilationModel.Expr} {slotWord : Word}
    (hRaw : HasRawStorageField fields fieldName)
    (hSlot : Denote.evalExpr oracle fields dState slotExpr = some slotWord.val) :
    Denote.evalExpr oracle fields dState (.storageArrayElement fieldName slotExpr) =
      some (sState.exec.sload slotWord).val := by
  rcases hRaw with ⟨field, slot, hFind, hTy, hTrans, _⟩
  cases field with
  | mk fName fTy fTrans fSlot fPacked fAlias =>
      dsimp only at hTy hTrans
      subst hTy hTrans
      have hDef : Denote.evalExpr oracle fields dState (.storageArrayElement fieldName slotExpr) =
          ((Denote.evalExpr oracle fields dState slotExpr).bind fun idx =>
            match findFieldWithResolvedSlot fields fieldName with
            | some ({ ty := .dynamicArray _, .. }, slot) =>
                match (dState.world.readArray slot)[idx]? with
                | some value => some value.val
                | none => none
            | some ({ ty := .fixedArrayUint128 size, .. }, slot) =>
                Denote.readFixedUint128ArrayElement dState.world slot size idx
            | some (field@{ ty := .uint256, .. }, _) =>
                some (Denote.readFieldWord dState.world field idx).val
            | _ => none) := rfl
      rw [hDef, hSlot]
      simp [hFind, Denote.readFieldWord, SolcoreBridge.Word.wordNormalize_val,
        hRef.storage_eq slotWord]

theorem rawStorageWrite_execStmt_eq
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {fieldName : String} {slotExpr valExpr : Compiler.CompilationModel.Expr}
    {slotWord valWord : Word}
    (hRaw : HasRawStorageField fields fieldName)
    (hSlot : Denote.evalExpr oracle fields dState slotExpr = some slotWord.val)
    (hVal : Denote.evalExpr oracle fields dState valExpr = some valWord.val) :
    Denote.execStmt oracle fields dState (.setStorageArrayElement fieldName slotExpr valExpr) =
      .continue { dState with world := Denote.writeUintSlots dState.world [slotWord.val] valWord.val } := by
  rcases hRaw with ⟨field, slot, hFind, hTy, hTrans, _⟩
  cases field with
  | mk fName fTy fTrans fSlot fPacked fAlias =>
      dsimp only at hTy hTrans
      subst hTy hTrans
      unfold Denote.execStmt
      simp [hFind, hSlot, hVal, Denote.writeMappingTargets, Denote.fieldIsTransient,
        Denote.writeUintSlots]

/-- Raw storage write via `.setStorageArrayElement fieldName slotExpr valExpr` produces
    `.continue dState'` refining `{ sState with exec := sState.exec.sstore slotWord valWord }`. -/
theorem rawStorageWrite_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    {oracle : DenoteOracle} {fields : List Field} {fieldName : String}
    {slotExpr valExpr : Compiler.CompilationModel.Expr}
    {slotWord valWord : Word}
    (hRaw : HasRawStorageField fields fieldName)
    (hSlot : Denote.evalExpr oracle fields dState slotExpr = some slotWord.val)
    (hVal : Denote.evalExpr oracle fields dState valExpr = some valWord.val) :
    ∃ dState',
      Denote.execStmt oracle fields dState (.setStorageArrayElement fieldName slotExpr valExpr) =
        .continue dState' ∧
      SolStateRefinesDenote localMap errors
        { sState with exec := sState.exec.sstore slotWord valWord }
        dState'
        initialWorld :=
  ⟨{ dState with world := Denote.writeUintSlots dState.world [slotWord.val] valWord.val },
   rawStorageWrite_execStmt_eq hRaw hSlot hVal,
   sstore_preserves_refines hRef slotWord valWord⟩

/-! ## 5. Initial World Alignment, `beginTransaction`, and Outcome Refinement -/

private theorem val_ofNatModulo_uint256 (u : Verity.Core.Uint256) :
    (Word.ofNatModulo u.val).val = u.val := by
  rw [Word.val_ofNatModulo]
  have hLt : u.val < wordModulus := by
    simpa [Solcore.Core.wordModulus_eq_uint256_modulus] using u.isLt
  exact Nat.mod_eq_of_lt hLt

private theorem val_ofNatModulo_address (a : Verity.Core.Address) :
    (Word.ofNatModulo a.val).val = a.val := by
  rw [Word.val_ofNatModulo]
  have hLt : a.val < wordModulus := by
    calc
      a.val < Verity.Core.Address.modulus := a.isLt
      _ < wordModulus := by decide
  exact Nat.mod_eq_of_lt hLt

/-- Extract a `SolTxEnv` from a `Verity.ContractState` and deployed `immutables` map. -/
def worldToSolTxEnv (world : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) : SolTxEnv :=
  { msgSender := Word.ofNatModulo world.sender.val
    msgValue := Word.ofNatModulo world.msgValue.val
    thisAddress := Word.ofNatModulo world.thisAddress.val
    txOrigin := Word.ofNatModulo world.txOrigin.val
    blockTimestamp := Word.ofNatModulo world.blockTimestamp.val
    blockNumber := Word.ofNatModulo world.blockNumber.val
    chainId := Word.ofNatModulo world.chainId.val
    baseFee := Word.ofNatModulo world.baseFee.val
    gasPrice := Word.ofNatModulo world.gasPrice.val
    selfBalance := Word.ofNatModulo world.selfBalance.val
    selector := world.selector
    immutables := fun name => Word.ofNatModulo (immutables name).val }

/-- Sparse `Solcore.ContractRuntime.Account` mirroring `world.readSlot`. -/
def worldToSolcoreAccount (world : Verity.ContractState) : Account :=
  { codeIdentity := none
    balance := world.selfBalance.val
    storage := fun slot =>
      let w := Word.ofNatModulo (world.readSlot slot.val).val
      if w = Word.zero then none else some w
    storage_nonzero := by
      intro slot value hSome
      dsimp only at hSome
      split at hSome
      · cases hSome
      · rename_i hNe
        injection hSome with hEq
        exact hEq ▸ hNe }

@[simp] theorem storageRead_worldToSolcoreAccount (world : Verity.ContractState) (slot : Word) :
    ((worldToSolcoreAccount world).storageRead slot).val = (world.readSlot slot.val).val := by
  unfold Account.storageRead worldToSolcoreAccount
  dsimp only
  by_cases hZero : Word.ofNatModulo (world.readSlot slot.val).val = Word.zero
  · rw [if_pos hZero]
    have hVal : (Word.ofNatModulo (world.readSlot slot.val).val).val = 0 := by
      rw [hZero]; rfl
    rw [val_ofNatModulo_uint256] at hVal
    exact hVal.symm
  · rw [if_neg hZero]
    exact val_ofNatModulo_uint256 (world.readSlot slot.val)

/-- `Solcore` `WorldState` installing `worldToSolcoreAccount world` at `world.thisAddress`. -/
def worldToSolcoreWorld (world : Verity.ContractState) : WorldState :=
  WorldState.empty.putAccount (Word.ofNatModulo world.thisAddress.val) (worldToSolcoreAccount world)

@[simp] theorem storageRead_worldToSolcoreWorld (world : Verity.ContractState) (slot : Word) :
    ((worldToSolcoreWorld world).storageRead (Word.ofNatModulo world.thisAddress.val) slot).val =
      (world.readSlot slot.val).val := by
  simp [worldToSolcoreWorld, WorldState.storageRead, WorldState.accountOrEmpty,
    WorldState.putAccount]

/-- Canonical initial `SolState` for a fresh external transaction frame over `world`. -/
def mkInitialSolState (world : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) : SolState :=
  { exec := SolcoreExecState.initFrame
      (Word.ofNatModulo world.thisAddress.val)
      (worldToSolcoreWorld world)
    txEnv := worldToSolTxEnv world immutables
    inUnchecked := false }

/-- Characterizes any initial `SolState` aligned with `Transactions.beginTransaction world`. -/
structure InitialWorldAligned
    (sState : SolState)
    (world : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256) : Prop where
  storage_eq :
    ∀ slot : Word, (sState.exec.sload slot).val = (world.readSlot slot.val).val
  transient_zero :
    ∀ slot : Word, (sState.exec.tload slot).val = 0
  journal_empty :
    sState.exec.journal.logs = []
  checkpoint_storage_eq :
    ∀ slot : Word,
      (sState.exec.checkpoint.world.storageRead sState.exec.contractAddress slot).val =
        (world.readSlot slot.val).val
  checkpoint_transient_zero :
    ∀ slot : Word, (sState.exec.checkpoint.transientStorage slot).val = 0
  checkpoint_journal_empty :
    sState.exec.checkpoint.journal.logs = []
  msgSender_eq : sState.txEnv.msgSender.val = world.sender.val
  msgValue_eq : sState.txEnv.msgValue.val = world.msgValue.val
  thisAddress_eq : sState.txEnv.thisAddress.val = world.thisAddress.val
  txOrigin_eq : sState.txEnv.txOrigin.val = world.txOrigin.val
  blockTimestamp_eq : sState.txEnv.blockTimestamp.val = world.blockTimestamp.val
  blockNumber_eq : sState.txEnv.blockNumber.val = world.blockNumber.val
  chainId_eq : sState.txEnv.chainId.val = world.chainId.val
  baseFee_eq : sState.txEnv.baseFee.val = world.baseFee.val
  gasPrice_eq : sState.txEnv.gasPrice.val = world.gasPrice.val
  selfBalance_eq : sState.txEnv.selfBalance.val = world.selfBalance.val
  selector_eq : sState.txEnv.selector = world.selector
  immutables_eq : ∀ name : String, (sState.txEnv.immutables name).val = (immutables name).val

@[simp] theorem beginTransaction_sender (world : Verity.ContractState) :
    (beginTransaction world).sender = world.sender := rfl
@[simp] theorem beginTransaction_msgValue (world : Verity.ContractState) :
    (beginTransaction world).msgValue = world.msgValue := rfl
@[simp] theorem beginTransaction_thisAddress (world : Verity.ContractState) :
    (beginTransaction world).thisAddress = world.thisAddress := rfl
@[simp] theorem beginTransaction_txOrigin (world : Verity.ContractState) :
    (beginTransaction world).txOrigin = world.txOrigin := rfl
@[simp] theorem beginTransaction_blockTimestamp (world : Verity.ContractState) :
    (beginTransaction world).blockTimestamp = world.blockTimestamp := rfl
@[simp] theorem beginTransaction_blockNumber (world : Verity.ContractState) :
    (beginTransaction world).blockNumber = world.blockNumber := rfl
@[simp] theorem beginTransaction_chainId (world : Verity.ContractState) :
    (beginTransaction world).chainId = world.chainId := rfl
@[simp] theorem beginTransaction_baseFee (world : Verity.ContractState) :
    (beginTransaction world).baseFee = world.baseFee := rfl
@[simp] theorem beginTransaction_gasPrice (world : Verity.ContractState) :
    (beginTransaction world).gasPrice = world.gasPrice := rfl
@[simp] theorem beginTransaction_selfBalance (world : Verity.ContractState) :
    (beginTransaction world).selfBalance = world.selfBalance := rfl
@[simp] theorem beginTransaction_selector (world : Verity.ContractState) :
    (beginTransaction world).selector = world.selector := rfl
@[simp] theorem beginTransaction_readSlot (world : Verity.ContractState) (slot : Nat) :
    (beginTransaction world).readSlot slot = world.readSlot slot := rfl
@[simp] theorem beginTransaction_readTransient (world : Verity.ContractState) (slot : Nat) :
    (beginTransaction world).readTransient slot = 0 := rfl
@[simp] theorem beginTransaction_events (world : Verity.ContractState) :
    (beginTransaction world).events = [] := rfl

/-- Bundled frame-reset theorem for `Transactions.beginTransaction`: preserves all 10 EVM
    environment fields, `selector`, and persistent `readSlot`, while clearing `readTransient`
    and `events`. -/
theorem beginTransaction_env_eq (world : Verity.ContractState) :
    (beginTransaction world).sender = world.sender ∧
    (beginTransaction world).msgValue = world.msgValue ∧
    (beginTransaction world).thisAddress = world.thisAddress ∧
    (beginTransaction world).txOrigin = world.txOrigin ∧
    (beginTransaction world).blockTimestamp = world.blockTimestamp ∧
    (beginTransaction world).blockNumber = world.blockNumber ∧
    (beginTransaction world).chainId = world.chainId ∧
    (beginTransaction world).baseFee = world.baseFee ∧
    (beginTransaction world).gasPrice = world.gasPrice ∧
    (beginTransaction world).selfBalance = world.selfBalance ∧
    (beginTransaction world).selector = world.selector ∧
    (∀ slot : Nat, (beginTransaction world).readSlot slot = world.readSlot slot) ∧
    (∀ slot : Nat, (beginTransaction world).readTransient slot = 0) ∧
    (beginTransaction world).events = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ => rfl, fun _ => rfl, rfl⟩

/-- `mkInitialSolState world immutables` satisfies `InitialWorldAligned`. -/
theorem mkInitialSolState_aligned
    (world : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) :
    InitialWorldAligned (mkInitialSolState world immutables) world immutables :=
  { storage_eq := fun slot => by
      simp [mkInitialSolState, SolcoreExecState.initFrame, SolcoreExecState.sload]
    transient_zero := fun _ => rfl
    journal_empty := rfl
    checkpoint_storage_eq := fun slot => by
      simp [mkInitialSolState, SolcoreExecState.initFrame]
    checkpoint_transient_zero := fun _ => rfl
    checkpoint_journal_empty := rfl
    msgSender_eq := val_ofNatModulo_address world.sender
    msgValue_eq := val_ofNatModulo_uint256 world.msgValue
    thisAddress_eq := val_ofNatModulo_address world.thisAddress
    txOrigin_eq := val_ofNatModulo_address world.txOrigin
    blockTimestamp_eq := val_ofNatModulo_uint256 world.blockTimestamp
    blockNumber_eq := val_ofNatModulo_uint256 world.blockNumber
    chainId_eq := val_ofNatModulo_uint256 world.chainId
    baseFee_eq := val_ofNatModulo_uint256 world.baseFee
    gasPrice_eq := val_ofNatModulo_uint256 world.gasPrice
    selfBalance_eq := val_ofNatModulo_uint256 world.selfBalance
    selector_eq := rfl
    immutables_eq := fun name => val_ofNatModulo_uint256 (immutables name) }

/-- Any `InitialWorldAligned` state refines the fresh `DenoteState` constructed by
    `Transactions.executeBody` over `beginTransaction world`. -/
theorem initialWorldAligned_refines_beginTransaction
    {sState : SolState} {world : Verity.ContractState}
    {immutables : String → Verity.Core.Uint256}
    (hInit : InitialWorldAligned sState world immutables)
    (bindings : Env) (errors : List ErrorDef) (byteCalls : ByteCallEnvironment := {}) :
    SolStateRefinesDenote LocalMap.empty errors sState
      { world := beginTransaction world
        bindings := bindings
        errors := errors
        immutable := immutables
        selector := (beginTransaction world).selector
        byteCallAdversary := byteCalls.adversary
        byteCallGas := byteCalls.gas }
      (beginTransaction world) :=
  { storage_eq := fun slot => by simpa using hInit.storage_eq slot
    transient_eq := fun slot => by simpa using hInit.transient_zero slot
    locals_eq := fun _ _ hMap => by cases hMap
    journal_len_eq := by simp [hInit.journal_empty]
    checkpoint_storage_eq := fun slot => by simpa using hInit.checkpoint_storage_eq slot
    checkpoint_transient_eq := fun slot => by simpa using hInit.checkpoint_transient_zero slot
    checkpoint_journal_len_eq := by simp [hInit.checkpoint_journal_empty]
    txEnv_aligned :=
      { msgSender_eq := hInit.msgSender_eq
        msgValue_eq := hInit.msgValue_eq
        thisAddress_eq := hInit.thisAddress_eq
        txOrigin_eq := hInit.txOrigin_eq
        blockTimestamp_eq := hInit.blockTimestamp_eq
        blockNumber_eq := hInit.blockNumber_eq
        chainId_eq := hInit.chainId_eq
        baseFee_eq := hInit.baseFee_eq
        gasPrice_eq := hInit.gasPrice_eq
        selfBalance_eq := hInit.selfBalance_eq
        selector_eq := hInit.selector_eq
        immutables_eq := hInit.immutables_eq }
    errors_eq := rfl }

/-- Storage, transient storage, and event count agreement between `SolcoreExecState`
    and `Verity.ContractState`. -/
structure WorldMatchesSolExec (exec : SolcoreExecState) (world : Verity.ContractState) : Prop where
  storage_eq : ∀ slot : Word, (exec.sload slot).val = (world.readSlot slot.val).val
  transient_eq : ∀ slot : Word, (exec.tload slot).val = (world.readTransient slot.val).val
  journal_len_eq : exec.journal.logs.length = world.events.length

/-- Storage, transient storage, and event count agreement between a `SolcoreFrameSnapshot`
    at `contractAddr` and `Verity.ContractState`. -/
structure SnapshotMatchesWorld
    (contractAddr : Address)
    (snap : SolcoreFrameSnapshot)
    (world : Verity.ContractState) : Prop where
  storage_eq :
    ∀ slot : Word, (snap.world.storageRead contractAddr slot).val = (world.readSlot slot.val).val
  transient_eq :
    ∀ slot : Word, (snap.transientStorage slot).val = (world.readTransient slot.val).val
  journal_len_eq :
    snap.journal.logs.length = world.events.length

theorem SolStateRefinesDenote.worldMatches
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld) :
    WorldMatchesSolExec sState.exec dState.world :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    journal_len_eq := hRef.journal_len_eq }

theorem SolStateRefinesDenote.checkpointMatches
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld) :
    SnapshotMatchesWorld sState.exec.contractAddress sState.exec.checkpoint initialWorld :=
  { storage_eq := hRef.checkpoint_storage_eq
    transient_eq := hRef.checkpoint_transient_eq
    journal_len_eq := hRef.checkpoint_journal_len_eq }

/-- Statement-level outcome refinement between `SolOutcome` and `Denote.StmtOutcome`. -/
def SolOutcomeRefinesStmtOutcome
    (contractAddr : Address)
    (localMap : LocalMap)
    (errors : List ErrorDef)
    (initialWorld : Verity.ContractState)
    (sOut : SolOutcome)
    (dOut : Denote.StmtOutcome) : Prop :=
  match sOut with
  | .cont sSt =>
      ∃ dSt, dOut = .continue dSt ∧
        SolStateRefinesDenote localMap errors sSt dSt initialWorld
  | .ret vals sSt =>
      ∃ dSt,
        ((∃ wWord, vals = [wWord] ∧ dOut = .return wWord.val dSt) ∨
         (dOut = .stop dSt ∧
           ((vals = [] ∧ dSt.observedStop = true) ∨
            (dSt.observedStop = false ∧
              dSt.observedReturnWords = some (vals.map (·.val)))))) ∧
        WorldMatchesSolExec sSt.exec dSt.world ∧
        TxEnvAligned sSt.txEnv dSt
  | .rev bytes cp =>
      dOut = .revertWithData bytes ∧
      SnapshotMatchesWorld contractAddr cp initialWorld
  | .outOfFuel => False

/-- Frame-level outcome refinement between `SolOutcome` and `Transactions.FrameResult`. -/
def SolOutcomeRefinesFrameResult
    (contractAddr : Address)
    (sOut : SolOutcome)
    (frameRes : FrameResult) : Prop :=
  match sOut with
  | .ret vals sSt =>
      frameRes.success = true ∧
      frameRes.data = (vals.map (·.val)).flatMap Denote.wordBytes ∧
      WorldMatchesSolExec sSt.exec frameRes.world
  | .rev bytes cp =>
      frameRes.success = false ∧
      frameRes.data = bytes ∧
      SnapshotMatchesWorld contractAddr cp frameRes.world
  | .cont _ | .outOfFuel => False

/-- Compositional sequencing rule for `SolOutcomeRefinesStmtOutcome`. -/
theorem solOutcomeRefinesStmtOutcome_seq
    {contractAddr : Address}
    {localMap₁ localMap₂ : LocalMap}
    {errors : List ErrorDef}
    {initialWorld : Verity.ContractState}
    {sOut₁ : SolOutcome} {dOut₁ : Denote.StmtOutcome}
    {nextS : SolState → SolOutcome}
    {nextD : DenoteState → Denote.StmtOutcome}
    (h₁ : SolOutcomeRefinesStmtOutcome contractAddr localMap₁ errors initialWorld sOut₁ dOut₁)
    (h₂ : ∀ sSt₁ dSt₁,
      SolStateRefinesDenote localMap₁ errors sSt₁ dSt₁ initialWorld →
      SolOutcomeRefinesStmtOutcome contractAddr localMap₂ errors initialWorld
        (nextS sSt₁) (nextD dSt₁)) :
    SolOutcomeRefinesStmtOutcome contractAddr localMap₂ errors initialWorld
      (match sOut₁ with
       | .cont sSt₁ => nextS sSt₁
       | .ret vals sSt₁ => .ret vals sSt₁
       | .rev bytes cp => .rev bytes cp
       | .outOfFuel => .outOfFuel)
      (match dOut₁ with
       | .continue dSt₁ => nextD dSt₁
       | .stop dSt₁ => .stop dSt₁
       | .return v dSt₁ => .return v dSt₁
       | .revert => .revert
       | .revertWithData bytes => .revertWithData bytes) := by
  cases sOut₁ with
  | cont sSt₁ =>
      rcases h₁ with ⟨dSt₁, rfl, hRef₁⟩
      exact h₂ sSt₁ dSt₁ hRef₁
  | ret vals sSt₁ =>
      rcases h₁ with ⟨dSt₁, hExit, hWorld, hTx⟩
      rcases hExit with ⟨wWord, rfl, rfl⟩ | ⟨rfl, hStop⟩
      · exact ⟨dSt₁, Or.inl ⟨wWord, rfl, rfl⟩, hWorld, hTx⟩
      · exact ⟨dSt₁, Or.inr ⟨rfl, hStop⟩, hWorld, hTx⟩
  | rev bytes cp =>
      rcases h₁ with ⟨rfl, hSnap⟩
      exact ⟨rfl, hSnap⟩
  | outOfFuel =>
      exact False.elim h₁

/-- Lift `SolOutcomeRefinesStmtOutcome` directly through `Transactions.finishFrame`
    to `SolOutcomeRefinesFrameResult`. -/
theorem solOutcomeRefinesStmtOutcome_to_frameResult
    {contractAddr : Address}
    {localMap : LocalMap}
    {errors : List ErrorDef}
    {initialWorld : Verity.ContractState}
    {sOut : SolOutcome}
    {dOut : Denote.StmtOutcome}
    {frameRes : FrameResult}
    (hRef : SolOutcomeRefinesStmtOutcome contractAddr localMap errors initialWorld sOut dOut)
    (hFinish : finishFrame initialWorld dOut = .ok frameRes) :
    SolOutcomeRefinesFrameResult contractAddr sOut frameRes := by
  cases sOut with
  | cont sSt =>
      rcases hRef with ⟨dSt, rfl, _⟩
      simp [finishFrame] at hFinish
  | ret vals sSt =>
      rcases hRef with ⟨dSt, hExit, hWorld, _⟩
      rcases hExit with ⟨wWord, rfl, rfl⟩ | ⟨rfl, hStop⟩
      · simp only [finishFrame, Except.ok.injEq] at hFinish
        subst hFinish
        refine ⟨rfl, ?_, hWorld⟩
        simp
      · rcases hStop with ⟨rfl, hObsTrue⟩ | ⟨hObsFalse, hObsWords⟩
        · simp only [finishFrame, hObsTrue, ↓reduceIte, Except.ok.injEq] at hFinish
          subst hFinish
          exact ⟨rfl, rfl, hWorld⟩
        · simp only [finishFrame, hObsFalse, Bool.false_eq_true, ↓reduceIte,
            hObsWords, Except.ok.injEq] at hFinish
          subst hFinish
          exact ⟨rfl, rfl, hWorld⟩
  | rev bytes cp =>
      rcases hRef with ⟨rfl, hSnap⟩
      simp only [finishFrame, Except.ok.injEq] at hFinish
      subst hFinish
      exact ⟨rfl, rfl, hSnap⟩
  | outOfFuel =>
      exact False.elim hRef

/-- On `.rev`, `finishFrame` rolls `frameRes.world` back to `initialWorld` (via
    `Transactions.finishFrame_failed_world`) and `SnapshotMatchesWorld` holds against `initialWorld`. -/
theorem solOutcomeRefinesFrameResult_revert_rollback
    {contractAddr : Address}
    {initialWorld : Verity.ContractState}
    {dOut : Denote.StmtOutcome}
    {frameRes : FrameResult}
    {bytes : List UInt8}
    {cp : SolcoreFrameSnapshot}
    (hFinish : finishFrame initialWorld dOut = .ok frameRes)
    (hRef : SolOutcomeRefinesFrameResult contractAddr (.rev bytes cp) frameRes) :
    frameRes.success = false ∧
    frameRes.data = bytes ∧
    frameRes.world = initialWorld ∧
    SnapshotMatchesWorld contractAddr cp initialWorld := by
  rcases hRef with ⟨hFail, hData, hSnap⟩
  have hWorld : frameRes.world = initialWorld :=
    finishFrame_failed_world initialWorld dOut frameRes hFinish hFail
  rw [hWorld] at hSnap
  exact ⟨hFail, hData, hWorld, hSnap⟩

/-! ### Nonpayable Entry Guard Refinement -/

/-- Canonical Verity statement guard rejecting non-zero `msg.value` with empty revert data. -/
def nonpayableGuardStmt : Compiler.CompilationModel.Stmt :=
  .ite (.eq .msgValue (.literal 0)) [] [.revertEmpty]

theorem nonpayable_guard_pass
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (hZero : dState.world.msgValue.val = 0) :
    Denote.execStmt oracle fields dState nonpayableGuardStmt = .continue dState := by
  have hEval : Denote.evalExpr oracle fields dState (.eq .msgValue (.literal 0)) = some 1 := by
    change some (Denote.boolWord (decide (dState.world.msgValue.val = Denote.wordNormalize 0))) = some 1
    have hNorm0 : Denote.wordNormalize 0 = 0 := rfl
    rw [hNorm0, hZero]
    rfl
  unfold nonpayableGuardStmt Denote.execStmt
  rw [hEval]
  rfl

/-- When `!fn.isPayable` and `dState.world.msgValue.val ≠ 0`, `evalEntry` returns
    `.rev [] sState.exec.checkpoint` refining `Denote.execStmt` of `nonpayableGuardStmt`. -/
theorem nonpayable_guard_refines_revert
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (fn : SolFunction) (argWords : List Word)
    (hNonPayable : fn.isPayable = false)
    (hNonZero : dState.world.msgValue.val ≠ 0) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMap errors initialWorld
      (evalEntry fuel c oracle assumed fn argWords sState)
      (Denote.execStmt oracle fields dState nonpayableGuardStmt) := by
  have hSolNz : sState.txEnv.msgValue ≠ Word.zero := by
    intro hEq
    apply hNonZero
    rw [← hRef.txEnv_aligned.msgValue_eq, hEq]
    rfl
  rw [evalEntry_nonpayable_nonzero_reverts fuel c oracle assumed fn argWords sState hNonPayable hSolNz]
  have hEval : Denote.evalExpr oracle fields dState (.eq .msgValue (.literal 0)) = some 0 := by
    change some (Denote.boolWord (decide (dState.world.msgValue.val = Denote.wordNormalize 0))) = some 0
    have hNorm0 : Denote.wordNormalize 0 = 0 := rfl
    rw [hNorm0, decide_eq_false hNonZero]
    rfl
  have hExec : Denote.execStmt oracle fields dState nonpayableGuardStmt = .revertWithData [] := by
    unfold nonpayableGuardStmt Denote.execStmt
    rw [hEval]
    rfl
  exact ⟨hExec, hRef.checkpointMatches⟩

theorem nonpayable_guard_list_refines_revert
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld)
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (fn : SolFunction) (argWords : List Word)
    (rest : List Compiler.CompilationModel.Stmt)
    (hNonPayable : fn.isPayable = false)
    (hNonZero : dState.world.msgValue.val ≠ 0) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMap errors initialWorld
      (evalEntry fuel c oracle assumed fn argWords sState)
      (Denote.execStmtList oracle fields dState (nonpayableGuardStmt :: rest)) := by
  have hGuard := nonpayable_guard_refines_revert hRef fuel c oracle assumed fields fn argWords
    hNonPayable hNonZero
  have hSolNz : sState.txEnv.msgValue ≠ Word.zero := by
    intro hEq
    apply hNonZero
    rw [← hRef.txEnv_aligned.msgValue_eq, hEq]
    rfl
  rw [evalEntry_nonpayable_nonzero_reverts fuel c oracle assumed fn argWords sState hNonPayable hSolNz]
    at hGuard ⊢
  rcases hGuard with ⟨hExec, hSnap⟩
  refine ⟨?_, hSnap⟩
  unfold Denote.execStmtList
  rw [hExec]

/-! ### Parameter Binding & `DecodedCall` Entry Bridging -/

/-- Resetting `sState.exec.locals` for a fresh function frame establishes `SolStateRefinesDenote`
    under `LocalMap.empty`. -/
theorem resetLocals_preserves_refines
    {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sState dState initialWorld) :
    SolStateRefinesDenote LocalMap.empty errors
      { exec := { sState.exec with locals := fun _ => none }
        txEnv := sState.txEnv
        inUnchecked := false }
      dState
      initialWorld :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    locals_eq := fun _ _ hMap => by cases hMap
    journal_len_eq := hRef.journal_len_eq
    checkpoint_storage_eq := hRef.checkpoint_storage_eq
    checkpoint_transient_eq := hRef.checkpoint_transient_eq
    checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
    txEnv_aligned := hRef.txEnv_aligned
    errors_eq := hRef.errors_eq }

theorem initNamedReturns_unnamed (exec : SolcoreExecState) :
    ∀ returns : List SolParam, (∀ r ∈ returns, r.name.isEmpty = true) →
      initNamedReturns exec returns = exec
  | [], _ => rfl
  | r :: rs, hAll => by
      have hr : r.name.isEmpty = true := hAll r (List.Mem.head rs)
      simp only [initNamedReturns, hr, ↓reduceIte]
      exact initNamedReturns_unnamed exec rs (fun x hx => hAll x (List.Mem.tail r hx))

/-- Extend `m : LocalMap` across paired `SolParam` and Verity parameter names
    (skipping unnamed `SolParam`s where `p.name.isEmpty`). -/
def paramsLocalMap (m : LocalMap) : List SolParam → List String → LocalMap
  | [], _ => m
  | _, [] => m
  | p :: ps, vName :: vNames =>
      let m' := if p.name.isEmpty then m else m.insert p.name vName
      paramsLocalMap m' ps vNames

/-- `bindParams` paired with `Denote.bindValues` preserves `SolStateRefinesDenote` whenever
    `paramsInRange` holds and each Verity parameter target name is fresh with respect to
    previously bound variables. -/
theorem bindParams_bindValues_preserves_refines :
    ∀ (params : List SolParam) (verNames : List String) (argWords : List Word)
      {localMap : LocalMap} {errors : List ErrorDef}
      {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState},
      SolStateRefinesDenote localMap errors sState dState initialWorld →
      paramsInRange params argWords = true →
      verNames.length = params.length →
      (∀ i (hi : i < verNames.length),
        localMap.disjointTarget verNames[i] ∧
        ∀ j (hj : j < i), verNames[j] ≠ verNames[i]) →
      SolStateRefinesDenote (paramsLocalMap localMap params verNames) errors
        { sState with exec := bindParams sState.exec params argWords }
        { dState with bindings := Denote.bindValues dState.bindings verNames (argWords.map (·.val)) }
        initialWorld
  | [], [], [], _, _, _, _, _, hRef, _, _, _ => hRef
  | [], _ :: _, _, _, _, _, _, _, _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, _, _, _, _, _, _, _, hLen, _ => by cases hLen
  | _ :: _, _, [], _, _, _, _, _, _, hRange, _, _ => by simp [paramsInRange] at hRange
  | [], [], _ :: _, _, _, _, _, _, _, hRange, _, _ => by simp [paramsInRange] at hRange
  | p :: ps, vName :: vNames, w :: ws, localMap, errors, sState, dState, initialWorld,
      hRef, hRange, hLen, hFresh => by
      simp only [paramsInRange_cons, Bool.and_eq_true] at hRange
      rcases hRange with ⟨hInR, hRestRange⟩
      have hClean : p.ty.clean w = w := SolType.clean_eq_self_of_inRange hInR
      have hHeadFresh := hFresh 0 (Nat.zero_lt_succ _)
      have hDisj0 : localMap.disjointTarget vName := hHeadFresh.1
      have hTailLen : vNames.length = ps.length := Nat.succ.inj hLen
      by_cases hEmpty : p.name.isEmpty
      · simp only [bindParams, paramsLocalMap, Denote.bindValues, List.map_cons, hEmpty, ↓reduceIte]
        have hStep := bindTemp_preserves_refines hRef w.val hDisj0
        refine bindParams_bindValues_preserves_refines ps vNames ws hStep hRestRange hTailLen ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        refine ⟨hSucc.1, fun j hj => ?_⟩
        exact hSucc.2 (j + 1) (Nat.succ_lt_succ hj)
      · simp only [bindParams, paramsLocalMap, Denote.bindValues, List.map_cons,
          hEmpty, Bool.false_eq_true, ↓reduceIte, hClean]
        have hStep := setLocal_insert_preserves_refines hRef p.name w hDisj0
        refine bindParams_bindValues_preserves_refines ps vNames ws hStep hRestRange hTailLen ?_
        intro i hi
        have hSucc := hFresh (i + 1) (Nat.succ_lt_succ hi)
        have hNe0 : vName ≠ vNames[i] := hSucc.2 0 (Nat.zero_lt_succ i)
        refine ⟨LocalMap.disjointTarget_insert hSucc.1 hNe0, fun j hj => ?_⟩
        exact hSucc.2 (j + 1) (Nat.succ_lt_succ hj)

/-- `bindParams` against a `dState` whose `bindings` already hold the decoded argument words
    (as in `Transactions.executeBody` under `EntryPointInvariants.DecodedCall`). -/
theorem bindParams_lookup_preserves_refines :
    ∀ (params : List SolParam) (verNames : List String) (argWords : List Word)
      {localMap : LocalMap} {errors : List ErrorDef}
      {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState},
      SolStateRefinesDenote localMap errors sState dState initialWorld →
      paramsInRange params argWords = true →
      verNames.length = params.length →
      (∀ i (hi : i < params.length) (hw : i < argWords.length) (hv : i < verNames.length),
        params[i].name.isEmpty = false →
          Denote.lookupValue dState.bindings verNames[i] = argWords[i].val) →
      (∀ i (hi : i < params.length),
        params[i].name.isEmpty = false →
        (∀ j (hj : j < i), params[j].name.isEmpty = false → params[j].name ≠ params[i].name)) →
      SolStateRefinesDenote (paramsLocalMap localMap params verNames) errors
        { sState with exec := bindParams sState.exec params argWords }
        dState
        initialWorld
  | [], [], [], _, _, _, _, _, hRef, _, _, _, _ => hRef
  | [], _ :: _, _, _, _, _, _, _, _, _, hLen, _, _ => by cases hLen
  | _ :: _, [], _, _, _, _, _, _, _, _, hLen, _, _ => by cases hLen
  | _ :: _, _, [], _, _, _, _, _, _, hRange, _, _, _ => by simp [paramsInRange] at hRange
  | [], [], _ :: _, _, _, _, _, _, _, hRange, _, _, _ => by simp [paramsInRange] at hRange
  | p :: ps, vName :: vNames, w :: ws, localMap, errors, sState, dState, initialWorld,
      hRef, hRange, hLen, hLookup, hNoDup => by
      simp only [paramsInRange_cons, Bool.and_eq_true] at hRange
      rcases hRange with ⟨hInR, hRestRange⟩
      have hClean : p.ty.clean w = w := SolType.clean_eq_self_of_inRange hInR
      have hTailLen : vNames.length = ps.length := Nat.succ.inj hLen
      by_cases hEmpty : p.name.isEmpty
      · simp only [bindParams, paramsLocalMap, hEmpty, ↓reduceIte]
        exact bindParams_lookup_preserves_refines ps vNames ws hRef hRestRange hTailLen
          (fun i hi hw hv hNe =>
            hLookup (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hw) (Nat.succ_lt_succ hv) hNe)
          (fun i hi hNe j hj hNeJ =>
            hNoDup (i + 1) (Nat.succ_lt_succ hi) hNe (j + 1) (Nat.succ_lt_succ hj) hNeJ)
      · have hEmptyFalse : p.name.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
        simp only [bindParams, paramsLocalMap, hEmptyFalse, Bool.false_eq_true, ↓reduceIte, hClean]
        have hVal0 : Denote.lookupValue dState.bindings vName = w.val :=
          hLookup 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hEmptyFalse
        have hStep : SolStateRefinesDenote (localMap.insert p.name vName) errors
            { sState with exec := sState.exec.setLocal p.name w } dState initialWorld :=
          { storage_eq := hRef.storage_eq
            transient_eq := hRef.transient_eq
            locals_eq := fun qSol qVer hMap => by
              by_cases hSol : qSol = p.name
              · subst hSol
                simp only [LocalMap.insert_same, Option.some.injEq] at hMap
                subst hMap
                simp [SolcoreExecState.getLocal, SolcoreExecState.setLocal, hVal0]
              · simp only [LocalMap.insert_other _ _ hSol] at hMap
                simp only [SolcoreExecState.getLocal, SolcoreExecState.setLocal, hSol, ↓reduceIte]
                exact hRef.locals_eq qSol qVer hMap
            journal_len_eq := hRef.journal_len_eq
            checkpoint_storage_eq := hRef.checkpoint_storage_eq
            checkpoint_transient_eq := hRef.checkpoint_transient_eq
            checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
            txEnv_aligned := hRef.txEnv_aligned
            errors_eq := hRef.errors_eq }
        exact bindParams_lookup_preserves_refines ps vNames ws hStep hRestRange hTailLen
          (fun i hi hw hv hNe =>
            hLookup (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hw) (Nat.succ_lt_succ hv) hNe)
          (fun i hi hNe j hj hNeJ =>
            hNoDup (i + 1) (Nat.succ_lt_succ hi) hNe (j + 1) (Nat.succ_lt_succ hj) hNeJ)

theorem decodeSupportedParamWord_eq_wordNormalize
    {ty : ParamType} {raw val : Nat}
    (h : Denote.decodeSupportedParamWord ty raw = some val) :
    val = Denote.wordNormalize raw ∧ val < 2 ^ 256 := by
  have hBound : Denote.wordNormalize raw < 2 ^ 256 :=
    (Verity.Core.Uint256.ofNat raw).isLt
  unfold Denote.decodeSupportedParamWord at h
  cases ty <;> simp only [DynamicAbi.validatedWord_eq_some_iff, Option.some.injEq] at h
  all_goals
    cases h <;> exact ⟨by omega, by omega⟩

private theorem denote_decodeSupportedParamWord_eq_dynamicAbi (ty : ParamType) (w : Nat) :
    Denote.decodeSupportedParamWord ty w = DynamicAbi.decodeSupportedParamWord ty w := by
  cases ty <;> rfl

theorem denote_bindSupportedParams_eq_dynamicAbi :
    ∀ (params : List Param) (args : List Nat),
      Denote.bindSupportedParams params args = DynamicAbi.bindSupportedParams params args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, a :: as_ => by
      unfold Denote.bindSupportedParams DynamicAbi.bindSupportedParams
      rw [denote_decodeSupportedParamWord_eq_dynamicAbi,
        denote_bindSupportedParams_eq_dynamicAbi ps as_]

theorem bindSupportedParams_length_le :
    ∀ {params : List Param} {args : List Nat} {bindings : Env},
      Denote.bindSupportedParams params args = some bindings →
      params.length ≤ args.length ∧ bindings.length = params.length
  | [], _, bindings, h => by
      simp only [Denote.bindSupportedParams, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_le _, rfl⟩
  | _ :: _, [], _, h => by
      simp [Denote.bindSupportedParams] at h
  | p :: ps, a :: as_, bindings, h => by
      unfold Denote.bindSupportedParams at h
      cases hd : Denote.decodeSupportedParamWord p.ty a with
      | none => rw [hd] at h; cases h
      | some val =>
          cases ht : Denote.bindSupportedParams ps as_ with
          | none => rw [hd, ht] at h; cases h
          | some tailB =>
              rw [hd, ht] at h
              injection h with hEq
              subst hEq
              rcases bindSupportedParams_length_le ht with ⟨hLe, hLen⟩
              exact ⟨Nat.succ_le_succ hLe, congrArg Nat.succ hLen⟩

/-- Scalar ABI decoding (`Denote.bindSupportedParams`) immediately implies
    `EntryPointInvariants.DecodedCall`. -/
theorem decodedCall_of_bindSupportedParams
    {fn : FunctionSpec} {world : Verity.ContractState} {bindings : Env}
    (hBind : Denote.bindSupportedParams fn.bindingParams world.calldata = some bindings) :
    DecodedCall fn world bindings := by
  rcases bindSupportedParams_length_le hBind with ⟨hLe, _⟩
  unfold DecodedCall Denote.bindExternalParams DynamicAbi.bindExternalParams
  have hDyn : DynamicAbi.bindSupportedParams fn.bindingParams world.calldata = some bindings := by
    rwa [← denote_bindSupportedParams_eq_dynamicAbi]
  simp [hLe, hDyn]

theorem lookupValue_bindSupportedParams :
    ∀ {params : List Param} {args : List Nat} {bindings : Env},
      Denote.bindSupportedParams params args = some bindings →
      ∀ i (hi : i < params.length) (ha : i < args.length),
        (∀ j (hj : j < i), params[j].name ≠ params[i].name) →
        Denote.lookupValue bindings params[i].name = Denote.wordNormalize args[i]
  | [], _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | p :: ps, a :: as_, bindings, hBind, i, hi, ha, hNoDup => by
      unfold Denote.bindSupportedParams at hBind
      cases hd : Denote.decodeSupportedParamWord p.ty a with
      | none => rw [hd] at hBind; cases hBind
      | some val =>
          cases ht : Denote.bindSupportedParams ps as_ with
          | none => rw [hd, ht] at hBind; cases hBind
          | some tailB =>
              rw [hd, ht] at hBind
              injection hBind with hEq
              subst hEq
              have hValNorm := (decodeSupportedParamWord_eq_wordNormalize hd).1
              cases i with
              | zero =>
                  simp [Denote.lookupValue, hValNorm]
              | succ i' =>
                  have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
                  have ha' : i' < as_.length := Nat.lt_of_succ_lt_succ ha
                  have hNe0 : p.name ≠ ps[i'].name := hNoDup 0 (Nat.zero_lt_succ i')
                  have hBeq : (p.name == ps[i'].name) = false := beq_eq_false_iff_ne.mpr hNe0
                  simp only [List.getElem_cons_succ, Denote.lookupValue, List.find?_cons, hBeq]
                  exact lookupValue_bindSupportedParams ht i' hi' ha'
                    (fun j hj => hNoDup (j + 1) (Nat.succ_lt_succ hj))

/-- End-to-end entry-frame state refinement bridging `InitialWorldAligned` and scalar
    `DecodedCall` (`bindSupportedParams`) directly to the parameter-bound `entrySt` of `evalEntry`. -/
theorem decodedCall_entryState_refines
    {sState : SolState} {world : Verity.ContractState}
    {immutables : String → Verity.Core.Uint256}
    {solFn : SolFunction} {verFn : FunctionSpec}
    {bindings : Env} {errors : List ErrorDef} {byteCalls : ByteCallEnvironment}
    {argWords : List Word}
    (hInit : InitialWorldAligned sState world immutables)
    (hBind : Denote.bindSupportedParams verFn.bindingParams world.calldata = some bindings)
    (hReturnsUnnamed : ∀ r ∈ solFn.returns, r.name.isEmpty = true)
    (hRange : paramsInRange solFn.params argWords = true)
    (hParamLen : verFn.bindingParams.length = solFn.params.length)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hVerNoDup : ∀ i (hi : i < verFn.bindingParams.length) j (hj : j < i),
      verFn.bindingParams[j].name ≠ verFn.bindingParams[i].name)
    (hSolNoDup : ∀ i (hi : i < solFn.params.length),
      solFn.params[i].name.isEmpty = false →
      ∀ j (hj : j < i), solFn.params[j].name.isEmpty = false →
        solFn.params[j].name ≠ solFn.params[i].name) :
    let freshExec : SolcoreExecState := { sState.exec with locals := fun _ => none }
    let withReturns := initNamedReturns freshExec solFn.returns
    let withParams := bindParams withReturns solFn.params argWords
    let entrySt : SolState := { exec := withParams, txEnv := sState.txEnv, inUnchecked := false }
    let dState0 : DenoteState :=
      { world := beginTransaction world
        bindings := bindings
        errors := errors
        immutable := immutables
        selector := (beginTransaction world).selector
        byteCallAdversary := byteCalls.adversary
        byteCallGas := byteCalls.gas }
    DecodedCall verFn world bindings ∧
    SolStateRefinesDenote
      (paramsLocalMap LocalMap.empty solFn.params (verFn.bindingParams.map (·.name)))
      errors entrySt dState0 (beginTransaction world) := by
  refine ⟨decodedCall_of_bindSupportedParams hBind, ?_⟩
  have hBase := initialWorldAligned_refines_beginTransaction hInit bindings errors byteCalls
  have hReset := resetLocals_preserves_refines hBase
  dsimp only
  rw [initNamedReturns_unnamed _ solFn.returns hReturnsUnnamed]
  rcases bindSupportedParams_length_le hBind with ⟨hCalldataLe, _⟩
  refine bindParams_lookup_preserves_refines
    solFn.params (verFn.bindingParams.map (·.name)) argWords
    hReset hRange (by simp [hParamLen]) ?_ hSolNoDup
  intro i hi hw hv _
  have hiVer : i < verFn.bindingParams.length := by omega
  have hiCd : i < world.calldata.length := Nat.lt_of_lt_of_le hiVer hCalldataLe
  simp only [List.getElem_map]
  rw [lookupValue_bindSupportedParams hBind i hiVer hiCd (fun j hj => hVerNoDup i hiVer j hj)]
  exact (hArgsEq i hw hiCd).symm

end Compiler.Proofs.SolidityImport.SolAST
