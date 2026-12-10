import VeritySolidCore.Direct.Bytes.ModSliceModel
import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayed

/-!
# Cross-semantics bridge helpers for OpenZeppelin 5 `restricted` (`ModSliceBridge`)

Connects `Verity.ContractState` and SolidCore `State` across the `staticcall` and `call`
boundaries of OpenZeppelin 5 `AccessManaged._checkCanCall`: memory scratch/frame lemmas,
`WorldRel` / `StorageMap.WF` preservation under `entryRuntime` and `adoptWorld`, `scPad`
decoding (`ozCanCall_decode_rel`), and revert-data encoding (`encodeRevertData_unauth`,
`encodeRevertData_fromRawBytes`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation

/-- Error-selector oracle agreement: the top 4 bytes of `oracleBytesHash` equal `sel`. -/
def ErrorSelectorAgrees (oracle : DenoteOracle) (sig : String) (sel : Nat) : Prop :=
  oracleBytesHash oracle sig.toUTF8.data.toList / 2 ^ 224 = sel

/-- Scratch `Runtime` with empty locals and returnData. -/
def mkRt (s : State) (mem : MemoryMap) (nm nmb : Nat) : Runtime :=
  { state := s, locals := [], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := [] }

theorem cd_map_normByte {w : Verity.ContractState} {ctx : Context}
    (hcd : CalldataAgrees w ctx) : ctx.calldata.map normByte = ctx.calldata := by
  apply List.ext_getElem
  · simp
  · intro i _ hi2
    simp only [List.getElem_map]
    have hlt : ctx.calldata[i] < 256 := by
      rw [hcd.bytes i hi2]; unfold modelCdByte; split <;> exact Nat.mod_lt _ (by decide : 0 < 256)
    simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt hlt]

theorem bytesToWordBE_take4_norm {w : Verity.ContractState} {ctx : Context}
    (hcd : CalldataAgrees w ctx) :
    bytesToWordBE ((ctx.calldata.take 4).map normByte) = bytesToWordBE (ctx.calldata.take 4) := by
  rw [List.map_take, cd_map_normByte hcd]

theorem readByte_copyFrom (m : Memory) (src : Nat → DenoteMemory.Byte) (dst sOff len x : Nat) :
    (m.copyFrom src dst sOff len).readByte x =
      if dst ≤ x ∧ x < dst + len then src (sOff + (x - dst)) else m.readByte x := by
  cases len with
  | zero => simp [Memory.copyFrom]
  | succ k =>
    simp only [Memory.copyFrom, Memory.readByte, Memory.expand, Nat.add_one_ne_zero, ↓reduceIte]
    have hexp : dst + (k + 1) ≤ expandedLength (dst + (k + 1)) := by
      unfold expandedLength; split <;> omega
    have hm1 : m.size ≤ m.size.max (expandedLength (dst + (k + 1))) := Nat.le_max_left _ _
    have hm2 : expandedLength (dst + (k + 1)) ≤ m.size.max (expandedLength (dst + (k + 1))) :=
      Nat.le_max_right _ _
    by_cases hx : x < m.size.max (expandedLength (dst + (k + 1)))
    · rw [if_pos hx]
      by_cases hrange : dst ≤ x ∧ x < dst + (k + 1)
      · rw [dif_pos hrange, if_pos hrange]
      · rw [dif_neg hrange, if_neg hrange]
    · rw [if_neg hx, if_neg (by omega), if_neg (by omega)]

theorem readByte_wSc0_ge64 (w : Verity.ContractState) (m : Memory) (x : Nat) (hx : 64 ≤ x) :
    ((((w.installPhysicalMemory m).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0).byteMemory).readByte x =
      m.readByte x := by
  simp only [Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord,
    Verity.ContractState.installPhysicalMemory]
  rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inr (by omega)),
    Memory.readByte_writeWord_outside _ _ _ _ (Or.inr (by omega))]

theorem readByte_wSc0_lt64 (w : Verity.ContractState) (m : Memory) (x : Nat) (hx : x < 64) :
    (((((w.installPhysicalMemory m).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0).byteMemory).readByte x).val = 0 := by
  simp only [Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord,
    Verity.ContractState.installPhysicalMemory]
  by_cases h32 : 32 ≤ x
  · have hr := Memory.readByte_writeWord_at (m.writeWord 0 (valueWord 0)) 32 (valueWord 0) ⟨x - 32, by omega⟩
    rw [show 32 + (x - 32) = x by omega] at hr
    rw [hr]; simp [valueWord]
  · rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega))]
    have hr := Memory.readByte_writeWord_at m 0 (valueWord 0) ⟨x, by omega⟩
    simp only [Nat.zero_add] at hr; rw [hr]; simp [valueWord]

theorem memAllocInv_of_agree_ge64 {m1 m2 : Memory} {fp : Nat} (h : MemAllocInv m1 fp)
    (heq : ∀ x, 64 ≤ x → m2.readByte x = m1.readByte x) : MemAllocInv m2 fp :=
  memAllocInv_congr (fun x h1 _ => heq x h1) h

theorem bytesObs_of_agree_ge64 {m1 m2 : Memory} {p : Nat} {bs : List Nat} (h : BytesObs m1 p bs)
    (hp : 64 ≤ p) (heq : ∀ x, 64 ≤ x → m2.readByte x = m1.readByte x) : BytesObs m2 p bs :=
  fun i hi => by rw [heq (p + i) (by omega)]; exact h i hi

theorem world_loadSlot_lt {w : Verity.ContractState} {cs : State}
    (hS : StorageAgrees w cs) {s : Nat} (hs : s < 2 ^ 256) : cs.loadSlot s < 2 ^ 256 := by
  rw [hS s hs]; exact (w.storageWords (.slot s)).isLt

theorem wordReplaceBitRange_lt (shift width word val : Nat) :
    wordReplaceBitRange shift width word val < 2 ^ 256 := by
  unfold wordReplaceBitRange; split <;> exact VeritySolidCore.Core.norm_lt _

theorem storageAgrees_of_storage_eq {w : Verity.ContractState} {cs1 cs2 : State}
    (hS : StorageAgrees w cs1) (heq : cs2.storage = cs1.storage) : StorageAgrees w cs2 := by
  intro s hs; have h1 := hS s hs; unfold State.loadSlot at h1 ⊢; rw [heq]; exact h1

theorem storageAgrees_after_adopt_record {w : Verity.ContractState} {ow : OpenWorld}
    {ctx : Context} {cs : State} (inter : ExternalInteraction) (hrel : WorldRel ctx.self w ow) :
    StorageAgrees w (((mkRt (adoptWorld ow ctx cs) default 0 0).recordExternalInteraction inter).state) :=
  @storageAgrees_adoptWorld w ow ctx cs hrel

theorem worldRel_entryRuntime {w : Verity.ContractState} {ctx : Context} {cs : State} {frame : Frame}
    (hS : StorageAgrees w cs) (hWF : StorageMap.WF cs.storage)
    (hrel : WorldRel ctx.self w (snapshotWorld ctx cs)) :
    WorldRel ctx.self w (snapshotWorld ctx (entryRuntime ctx cs frame).state) := by
  set cs0 := (entryRuntime ctx cs frame).state
  refine ⟨worldRel_snapshotWorld_self (w := w) (ctx := ctx) (cs := cs0) hS (Or.inr rfl) hWF, fun a ha => ?_⟩
  obtain ⟨_, hcode⟩ := hrel
  have hca := hcode a ha
  have hsnap : (((snapshotWorld ctx cs0).accounts.get? (wordToAddress a)).getD default).codeBytes =
      (((snapshotWorld ctx cs).accounts.get? (wordToAddress a)).getD default).codeBytes := by
    cases hEW : cs.envWorld? with
    | none =>
      simp only [cs0, entryRuntime, snapshotWorld, snapshotWorldSeed, hEW]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert_self, Std.TreeMap.getElem?_insert_self]
        simp [snapshotSelfAccount, hEW]
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]; simp [hne]
    | some ow =>
      simp only [cs0, entryRuntime, snapshotWorld, hEW, ↓reduceIte]
      by_cases heq : wordToAddress a = wordToAddress ctx.self
      · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
        by_cases hm : cs.worldMutatedSinceAdoption = true
        · rw [if_pos hm, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
          simp [snapshotSelfAccount, hEW]
        · rw [if_neg hm, Option.getD_some]; simp only [snapshotSelfAccount]
          cases ow.accounts.get? (wordToAddress ctx.self) <;> rfl
      · have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
          heq (Std.LawfulEqCmp.eq_of_compare hc).symm
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        by_cases hm : cs.worldMutatedSinceAdoption = true
        · rw [if_pos hm, Std.TreeMap.getElem?_insert]; simp [hne]
        · rw [if_neg hm]; simp [hne]
  rw [hsnap]; exact hca

theorem worldRel_installPhysicalMemory {self : Nat} {w : Verity.ContractState} {m : Memory} {ow : OpenWorld}
    (h : WorldRel self w ow) : WorldRel self (w.installPhysicalMemory m) ow :=
  let ⟨hs, hc⟩ := h; ⟨hs, hc⟩

theorem worldRel_writePhysicalMemoryValue {self : Nat} {w : Verity.ContractState} {a v : Nat} {ow : OpenWorld}
    (h : WorldRel self w ow) : WorldRel self (w.writePhysicalMemoryValue a v) ow :=
  let ⟨hs, hc⟩ := h; ⟨hs, hc⟩

theorem worldRel_copyAndReturndata {self : Nat} {w : Verity.ContractState} {ow : OpenWorld}
    {f : Nat → DenoteMemory.Byte} {dst src len : Nat} {rd : Option (List UInt8)}
    (h : WorldRel self w ow) :
    WorldRel self { w.copyPhysicalMemory f dst src len with rawReturndata := rd } ow :=
  let ⟨hs, hc⟩ := h; ⟨hs, hc⟩

theorem wf_adoptWorld (ow : OpenWorld) (ctx : Context) (cs : State) :
    StorageMap.WF (adoptWorld ow ctx cs).storage := by
  unfold adoptWorld storageToWordMap
  suffices ∀ (xs : List (EvmYul.UInt256 × EvmYul.UInt256)) (acc : StorageMap), StorageMap.WF acc →
      StorageMap.WF (xs.foldl (fun m kv => StorageMap.insertLoop m (u256ToWord kv.1) (u256ToWord kv.2)) acc) from
    this _ {} (by intro p hp; simp at hp)
  intro xs; induction xs with
  | nil => intro acc hacc; exact hacc
  | cons kv tl ih =>
    intro acc hacc; refine ih _ (fun p hp => ?_)
    have hmem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    unfold StorageMap.insertLoop at hmem; rw [Std.HashMap.getElem?_insert] at hmem
    by_cases hk : SolidCore.Solidity.Shared.norm (u256ToWord kv.1) == p.1
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hmem
      rw [(beq_iff_eq.mp hk).symm, ← hmem]
      exact ⟨VeritySolidCore.Core.norm_of_lt (VeritySolidCore.Core.norm_lt _),
             VeritySolidCore.Core.norm_of_lt (VeritySolidCore.Core.norm_lt _)⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hmem
      exact hacc p (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hmem)

theorem worldRel_after_adopt_record {w : Verity.ContractState} {ow : OpenWorld} {ctx : Context}
    {cs : State} {ei : ExternalInteraction} (hrel : WorldRel ctx.self w ow) :
    WorldRel ctx.self w (snapshotWorld ctx
      ({ state := adoptWorld ow ctx cs, locals := [] : Runtime }.recordExternalInteraction ei).state) := by
  obtain ⟨hself, hcode⟩ := hrel
  exact ⟨fun s hs => by simpa [Runtime.recordExternalInteraction, snapshotWorld, adoptWorld] using hself s hs,
    fun a ha => by simpa [Runtime.recordExternalInteraction, snapshotWorld, adoptWorld] using hcode a ha⟩

theorem code_length_eq_of_worldRel {self auth : Nat} {w : Verity.ContractState} {ow : OpenWorld}
    (hrel : WorldRel self w ow) (hauth : auth < 2 ^ 160) :
    (((ow.accounts.get? (wordToAddress auth)).getD default).codeBytes.data.toList).length =
      (w.accountWorld (Verity.Core.Address.ofNat auth)).code.length := by
  obtain ⟨_, hcode⟩ := hrel
  simpa [List.length_map] using congrArg List.length (hcode auth hauth)

theorem code_length_storeSlot_worldRel {w : Verity.ContractState} {ow : OpenWorld} {ctx : Context}
    {cs : State} {ei : ExternalInteraction} {s v auth : Nat}
    (hrel : WorldRel ctx.self w ow) (hauth : auth < 2 ^ 160) :
    let cs1 := ({ state := adoptWorld ow ctx cs, locals := [] : Runtime }.recordExternalInteraction ei).state
    (((snapshotWorld ctx (cs1.storeSlot s v)).accounts.get? (wordToAddress auth)).getD default).codeBytes.data.toList.length =
      (w.accountWorld (Verity.Core.Address.ofNat auth)).code.length := by
  intro cs1
  exact (congrArg (fun cb => cb.data.toList.length) (snapshotWorld_code_storeSlot ctx cs1 s v auth)).trans
    (code_length_eq_of_worldRel (worldRel_after_adopt_record (ei := ei) (cs := cs) hrel) hauth)

theorem wordToBytesBE_getElem (n w i : Nat) (hi : i < n) :
    (wordToBytesBE n w)[i]'(by rw [wordToBytesBE_len]; exact hi) = w / 256 ^ (n - 1 - i) % 256 := by
  induction n generalizing w with
  | zero => omega
  | succ k ih =>
    simp only [wordToBytesBE]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by rw [wordToBytesBE_len]; exact hik), ih (w / 256) hik,
        Nat.div_div_eq_div_mul]
      congr 2; rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    · have heq : i = k := by omega
      subst heq; rw [List.getElem_append_right (by rw [wordToBytesBE_len])]; simp [wordToBytesBE_len]; rfl

theorem wordBytes_map_toNat (w : Nat) :
    (Denote.wordBytes w).map UInt8.toNat = wordToBytesBE 32 w := by
  apply List.ext_getElem
  · simp [Denote.wordBytes, wordToBytesBE_len]
  · intro i _ hi2
    simp only [List.getElem_map, Denote.wordBytes, List.getElem_range]
    have hi32 : i < 32 := by rw [wordToBytesBE_len] at hi2; exact hi2
    rw [show 2 ^ (8 * (31 - i)) = 256 ^ (31 - i) by rw [Nat.pow_mul]]
    have hbyte : w / 256 ^ (31 - i) % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [show (UInt8.ofNat (w / 256 ^ (31 - i) % 256)).toNat = w / 256 ^ (31 - i) % 256 by
      simp [Nat.mod_eq_of_lt hbyte]]
    exact (wordToBytesBE_getElem 32 w i hi32).symm

theorem encodeRevertData_unauth {P : Contract} {oracle : DenoteOracle} {sender : Nat}
    (hUnauth : ABI.Contract.findErrorDecl? P "AccessManagedUnauthorized" =
      some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hsender : sender < 2 ^ 160)
    (hsel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816) :
    ABI.Contract.encodeRevertData? P (RevertData.custom "AccessManagedUnauthorized" [Value.word sender]) =
      some (((Denote.wordBytes (oracleBytesHash oracle "AccessManagedUnauthorized(address)".toUTF8.data.toList)).take 4 ++
        Denote.wordBytes sender).map UInt8.toNat) := by
  have htake : ((Denote.wordBytes (oracleBytesHash oracle "AccessManagedUnauthorized(address)".toUTF8.data.toList)).take 4).map UInt8.toNat =
      wordToBytesBE 4 109881816 := by
    rw [List.map_take, wordBytes_map_toNat]
    apply List.ext_getElem (by simp [wordToBytesBE_len])
    intro i _ hi2
    have hi4 : i < 4 := by rw [wordToBytesBE_len] at hi2; exact hi2
    rw [List.getElem_take, wordToBytesBE_getElem 32 _ i (by omega), wordToBytesBE_getElem 4 _ i hi4,
      ← hsel, Nat.div_div_eq_div_mul]
    congr 2; rw [show (2 : Nat) ^ 224 = 256 ^ 28 by norm_num, ← Nat.pow_add, show 28 + (4 - 1 - i) = 32 - 1 - i by omega]
  have hmod : SolidCore.Solidity.Shared.norm sender = sender :=
    VeritySolidCore.Core.norm_of_lt (Nat.lt_trans hsender (by decide))
  have hfit : ABI.addressFits sender = true := by unfold ABI.addressFits; rw [hmod]; exact decide_eq_true hsender
  have hval : ABI.encodeValues? [Ty.address] [Value.word sender] = some (wordToBytesBE 32 sender) := by
    simp only [ABI.encodeValues?, ABI.Ty.listAbiHeadWords?, ABI.Ty.abiHeadWords?, ABI.Ty.staticAbiHeadWords?,
      ABI.encodeValuesAux?, ABI.Ty.isDynamicAbi, ABI.encodeStaticValue?, ABI.encodeWord, ABI.wordBytes,
      hfit, hmod, bind, Option.bind, Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl
  simp only [ABI.Contract.encodeRevertData?, hUnauth, hval, bind, Option.bind, List.map_append, htake, wordBytes_map_toNat]
  congr 1

theorem byteArray_toList_eq_data_toList (ba : ByteArray) : ba.toList = ba.data.toList := by
  unfold ByteArray.toList
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop ba i r = r.reverse ++ (ba.data.toList.drop i) := by
    intro i; induction h : ba.size - i generalizing i with
    | zero =>
      intro r; unfold ByteArray.toList.loop
      rw [if_neg (by omega), List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; change ba.size ≤ i; omega), List.append_nil]
    | succ k ih =>
      intro r; unfold ByteArray.toList.loop
      have hlt : i < ba.size := by omega
      rw [if_pos hlt, ih (i + 1) (by omega) (ba.get! i :: r)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; congr 1
      have hlt' : i < ba.data.toList.length := by rw [Array.length_toList]; exact hlt
      have hget : ba.get! i = ba.data.toList[i] := by
        change (if h : i < ba.size then ba.data[i] else default) = ba.data.toList[i]; rw [dif_pos hlt]; rfl
      rw [hget, ← List.cons_getElem_drop_succ (h := hlt')]
  simpa using hloop 0 []

theorem wPost_memory_eq_scPad {w0 wObs : Verity.ContractState} {rd : List UInt8} {ba : ByteArray}
    (hfk : FrameKept w0 wObs) (hzero : ∀ j < 64, (w0.byteMemory.readByte j).val = 0)
    (hrd : rd.map UInt8.toNat = ba.data.toList.map UInt8.toNat)
    (off : Nat) (hoff : off = 0 ∨ off = 32) :
    let wPost := { wObs.copyPhysicalMemory (rawPhysicalByte rd) 0 0 (min 64 rd.length) with rawReturndata := some rd }
    (wPost.memory off).val = bytesToWordBE (((scPad ba.toList 64).drop off).take 32) := by
  intro wPost
  have hrdEq : rd = ba.toList := by
    rw [byteArray_toList_eq_data_toList]
    have hlen : rd.length = ba.data.toList.length := by simpa [List.length_map] using congrArg List.length hrd
    apply List.ext_getElem hlen; intro i hi1 hi2
    have hget := congrArg (fun l => l[i]?) hrd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.map_some, Option.some.injEq] at hget
    exact UInt8.ext hget
  have hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent
      (wObs.copyPhysicalMemory (rawPhysicalByte rd) 0 0 (min 64 rd.length)) := coherent_install _ _
  have hmem : wPost.memory off = wordValue (fun i : Fin 32 => rawPhysicalByte rd (off + i.val)) := by
    change (wObs.copyPhysicalMemory (rawPhysicalByte rd) 0 0 (min 64 rd.length)).memory off = _
    rw [hcoh off]; congr 1; funext i; apply Fin.ext
    change ((wObs.byteMemory.copyFrom (rawPhysicalByte rd) 0 0 (min 64 rd.length)).readByte (off + i.val)).val = _
    rw [readByte_copyFrom]
    by_cases hlt : off + i.val < rd.length
    · rw [if_pos (by omega)]; simp
    · rw [if_neg (by omega), hfk.byteMemory, hzero (off + i.val) (by omega)]; simp [rawPhysicalByte, hlt]
  rw [hmem, ← hrdEq]; exact scratch_word_agrees rd 64 off (by omega)

theorem ozCanCall_decode_rel {obs : ByteExternalCall.Observation Verity.ContractState Verity.StorageKey}
    {resp : CallResponse} {wSc0 : Verity.ContractState}
    (hsucc : obs.success = resp.success)
    (hrd : obs.returndata.map UInt8.toNat = resp.returnData.data.toList.map UInt8.toNat)
    (hfk : obs.success = true → FrameKept wSc0 obs.world)
    (hzero : ∀ x < 64, (wSc0.byteMemory.readByte x).val = 0) :
    let wPost := { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with
      rawReturndata := some obs.returndata }
    ((if obs.success then (wPost.memory 0).val else 0) = 0 ↔ (ozCanCallOutcome resp.success resp.returnData).1 = 0) ∧
    ((if obs.success then (wPost.memory 0).val else 0) ≠ 0 ↔ (ozCanCallOutcome resp.success resp.returnData).1 = 1) ∧
    ((if obs.success then
        ((wPost.memory 32).val * Denote.boolWord (decide ((wPost.memory 32).val >>> 32 = 0))) % 2 ^ 256
      else 0) &&& 4294967295) = (ozCanCallOutcome resp.success resp.returnData).2 := by
  intro wPost; cases h : resp.success with
  | false => simp [ozCanCallOutcome, hsucc, h]
  | true =>
    have hs1 : obs.success = true := by rw [hsucc, h]
    have hw0 : (wPost.memory 0).val = bytesToWordBE (((scPad resp.returnData.toList 64).drop 0).take 32) := by
      simpa [wPost] using wPost_memory_eq_scPad (hfk hs1) hzero hrd 0 (by decide)
    have hw32 : (wPost.memory 32).val = bytesToWordBE (((scPad resp.returnData.toList 64).drop 32).take 32) := by
      simpa [wPost] using wPost_memory_eq_scPad (hfk hs1) hzero hrd 32 (by decide)
    simp only [hs1, ↓reduceIte, ozCanCallOutcome, ozCanCallImmWord, ozCanCallDelayWord, hw0, hw32]
    refine ⟨by split <;> simp_all, by split <;> simp_all, ?_⟩
    rw [Nat.shiftRight_eq_div_pow _ 32]
    set w1 := bytesToWordBE (((scPad resp.returnData.toList 64).drop 32).take 32)
    by_cases hd : w1 / 2 ^ 32 = 0
    · have hw1lt : w1 < 2 ^ 32 := by
        have h1 := Nat.div_add_mod w1 (2 ^ 32)
        rw [hd, Nat.mul_zero, Nat.zero_add] at h1; rw [← h1]; exact Nat.mod_lt w1 (by decide)
      simp only [hd, decide_true, ↓reduceIte, Denote.boolWord, Nat.mul_one,
        Nat.mod_eq_of_lt (Nat.lt_trans hw1lt (by decide : 2 ^ 32 < 2 ^ 256)),
        show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw1lt]
    · simp only [hd, decide_false, ↓reduceIte, Denote.boolWord]; norm_num

theorem encodeRevertData_fromRawBytes_ba (P : Contract) (ba : ByteArray) :
    ABI.Contract.encodeRevertData? P (RevertData.fromRawBytes (byteArrayToBytes ba)).untagFixedBytes =
      some (ba.data.toList.map UInt8.toNat) := by
  have hnorm : (ba.data.toList.map UInt8.toNat).map normByte = ba.data.toList.map UInt8.toNat := by
    rw [List.map_map]; apply List.ext_getElem (by simp)
    intro i _ _; simp [Function.comp_def, normByte, SolidCore.Solidity.Shared.Account.byte]
  have hbt : byteArrayToBytes ba = ba.data.toList.map UInt8.toNat := by
    simp [byteArrayToBytes, byteArray_toList_eq_data_toList]
  have huntag : (RevertData.fromRawBytes (byteArrayToBytes ba)).untagFixedBytes =
      RevertData.fromRawBytes (byteArrayToBytes ba) := by
    unfold RevertData.fromRawBytes; split <;> rfl
  rw [huntag, encodeRevertData_fromRawBytes, hbt, hnorm]

theorem envAccountCode_length_adoptWorld (ow : OpenWorld) (ctx : Context) (cs : State)
    (ei : ExternalInteraction) (s v a : Nat) :
    let st1 := (((mkRt (adoptWorld ow ctx cs) default 0 0).recordExternalInteraction ei).state).storeSlot s v
    (st1.envAccountCode ctx a).length =
      (((ow.accounts.get? (wordToAddress a)).getD default).codeBytes.data.toList).length := by
  intro st1
  simp only [State.envAccountCode, State.envAccount?, show st1.envWorld? = some ow from rfl, Option.bind_some]
  cases ow.accounts.get? (wordToAddress a) with
  | none => rfl
  | some acc => simp [byteArrayToBytes, byteArray_toList_eq_data_toList]

theorem length_consumePayloadBytes (c : Nat) (cd : List Nat) :
    (consumePayloadBytes c cd).length = (3 + (cd.length + 31) / 32) * 32 + 4 := by
  simp only [consumePayloadBytes, abiPadRightWord, List.length_append, wordToBytesBE_len,
    List.length_replicate, List.length_map, SolidCore.Solidity.Source.wordBytes, abiPaddingLength]; omega

theorem bytesToByteArray_data_toList (bs : List Nat) :
    (bytesToByteArray bs).data.toList = bs.map UInt8.ofNat := by
  simp [bytesToByteArray]

theorem list_range_physicalByte_eq_of_bytesObs {w : Verity.ContractState} {m : Memory}
    {ptr : Nat} {bs : List Nat} (hm : w.byteMemory = m) (hobs : BytesObs m ptr bs) :
    ((List.range bs.length).map fun i => UInt8.ofNat (w.physicalByte (ptr + i)).val) = bs.map UInt8.ofNat := by
  apply List.ext_getElem (by simp)
  intro i _ hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [show (w.physicalByte (ptr + i)).val = (m.readByte (ptr + i)).val by rw [← hm]; rfl,
    hobs i (by simpa using hi2)]

end VeritySolidCore.Direct.Bytes
