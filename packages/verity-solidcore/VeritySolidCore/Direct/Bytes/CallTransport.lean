import VeritySolidCore.Direct.Bytes.AnswererJudgments
import VeritySolidCore.Direct.Bytes.ZeroFillLoop
import SolidCore.Solidity.AdoptionLaws

/-!
# Call transport, scratch-memory return decoding, and environment correspondence (`CallTransport`)

Model-side and cross-semantics call transport foundations:
- Arbitrary-length return-data scratch copy (`scratch_byte`, `scratch64_byte`,
  `scratch_word_agrees`) and branch-condition agreement (`immediate_agrees`, `delay_agrees`).
- `kindImage`, `ReqImage`, `WorldRel`, `FrameKept`, and modular `EnvCorr`.
- `adoptWorld` and `snapshotWorld` storage-correspondence bridges (`storageAgrees_adoptWorld`,
  `storageAgrees_echo_noop`, `worldRel_snapshotWorld_self`).
- Model-side transport equations for `executeByteYulMemoryCall` (`yulMemoryStaticCall` /
  `yulMemoryCall`) and `Stmt.revertReturndata`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open Verity.Core
open EvmCompiler.Simulation (Query ExternalRequest CallKind OpenWorld CallRequest CallResponse)

/-! ## Return-data scratch copy and word decoding -/

/-- Generalized scratch-buffer byte lemma: after zero-filling `nw` words at `out` and copying
    `min (32 * nw) r.length` returned bytes to `out`, every byte `k < 32 * nw` is
    `rawPhysicalByte r k` (the returned byte or 0 past the end). -/
theorem scratch_byte (m : Memory) (r : List UInt8) (out nw : Nat) {k : Nat} (hk : k < 32 * nw) :
    ((zeroFillMem m out nw).copyFrom (rawPhysicalByte r) out 0
      (Nat.min (32 * nw) r.length)).readByte (out + k) = rawPhysicalByte r k := by
  by_cases hin : k < Nat.min (32 * nw) r.length
  · rw [readByte_copyFrom_in (dst := out) (so := 0) (n := Nat.min (32 * nw) r.length) _ _
      (by omega)]
    congr 1; omega
  · rw [readByte_copyFrom_out (dst := out) (so := 0) (n := Nat.min (32 * nw) r.length) _ _
      (by omega)]
    have hr : r.length ≤ k := by
      have : Nat.min (32 * nw) r.length = min (32 * nw) r.length := rfl
      rw [this] at hin; omega
    apply Fin.ext
    rw [zeroFillMem_readByte, if_pos (by omega)]
    simp [rawPhysicalByte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : r.length ≤ k)]

/-- 64-byte scratch specialization: after `mstore(0,0); mstore(32,0)` and copying
    `min 64 r.length` returned bytes to offset `0`, every byte `k < 64` is `rawPhysicalByte r k`. -/
theorem scratch64_byte (m : Memory) (r : List UInt8) {k : Nat} (hk : k < 64) :
    (((m.writeWord 0 (valueWord (Uint256.ofNat 0))).writeWord 32
      (valueWord (Uint256.ofNat 0))).copyFrom (rawPhysicalByte r) 0 0
      (Nat.min 64 r.length)).readByte k = rawPhysicalByte r k := by
  simpa [zeroFillMem] using scratch_byte m r 0 2 (k := k) (by omega)

/-- SolidCore's zero-padded decode input `bytes.concat(ret, new bytes(padLen))`. -/
def scPad (r : List UInt8) (padLen : Nat := 64) : List Nat :=
  r.map UInt8.toNat ++ List.replicate padLen 0

/-- Every byte `k < padLen` of `scPad r padLen` equals `(rawPhysicalByte r k).val`. -/
theorem scPad_getD (r : List UInt8) (padLen k : Nat) (hk : k < padLen) :
    (scPad r padLen).getD k 0 = (rawPhysicalByte r k).val := by
  simp only [scPad, rawPhysicalByte]
  by_cases h : k < r.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact h)]
    simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.getElem?_replicate]
    have : k - r.length < padLen := by omega
    simp [List.getElem?_eq_none (by omega : r.length ≤ k), this]

/-- Big-endian fold bridge between `List.ofFn f` (bytes) and `List Nat` with `normByte`. -/
theorem foldl_ofFn_eq (f : Fin 32 → DenoteMemory.Byte) (l : List Nat)
    (hl : l = (List.ofFn f).map Fin.val) (acc : Nat) :
    (List.ofFn f).foldl (fun a b => a * 256 + b.val) acc =
      l.foldl (fun a b => a * 256 + normByte b) acc := by
  subst hl
  generalize List.ofFn f = xs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 2
      simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt x.isLt]

/-- The model's `mload(o)` of the scratch buffer equals SolidCore's `bytesToWordBE` of the
    corresponding 32-byte slice of `scPad r padLen`, for every return-data length. -/
theorem scratch_word_agrees (r : List UInt8) (padLen o : Nat) (ho : o + 32 ≤ padLen) :
    (wordValue (fun i : Fin 32 => rawPhysicalByte r (o + i))).val =
      bytesToWordBE (((scPad r padLen).drop o).take 32) := by
  have hl : ((scPad r padLen).drop o).take 32 =
      (List.ofFn (fun i : Fin 32 => rawPhysicalByte r (o + i))).map Fin.val := by
    apply List.ext_getElem
    · simp [scPad]; omega
    · intro n h1 h2
      have hn : n < 32 := by simpa using h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_ofFn]
      have := scPad_getD r padLen (o + n) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [scPad]; omega)] at this
      simpa using this
  unfold wordValue bytesToWordBE
  rw [hl, ← foldl_ofFn_eq _ _ rfl]
  simp only [Uint256.val_ofNat]
  rw [modulus_eq]
  rfl

/-- `immediate` branch agreement: model's `iszero(mload(0))` vs SolidCore's `!(w != 0)`. -/
theorem immediate_agrees (w : Nat) :
    (Denote.boolWord (decide (w = 0)) != 0) = !(decide (w ≠ 0)) := by
  by_cases h : w = 0 <;> simp [h, Denote.boolWord]

/-- `delay` value agreement: model's `(w * iszero(w >>> 32)) % 2^256 &&& 0xffffffff` vs
    SolidCore's `if w >>> 32 = 0 then w % 2^32 else 0`. -/
theorem delay_agrees (w : Nat) :
    (w * Denote.boolWord (decide (w >>> 32 = 0))) % 2 ^ 256 &&& 4294967295 =
      if w >>> 32 = 0 then w % 2 ^ 32 else 0 := by
  have hmask : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : w >>> 32 = 0
  · simp only [h, decide_true, Denote.boolWord, Nat.mul_one, ite_true]
    exact Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 (by decide))
  · simp [h, Denote.boolWord]

/-! ## Request image, world relation, and environment correspondence -/

/-- SolidCore's `CallKind` corresponding to a model `ByteExternalCall.Kind`. -/
def kindImage : ByteExternalCall.Kind → CallKind
  | .call => .call
  | .staticcall => .staticcall
  | .delegatecall => .delegatecall

/-- **Request image**: a model `ByteExternalCall.Request` and a SolidCore `Query` represent
    the same EVM external call (gas excluded). -/
def ReqImage (r : ByteExternalCall.Request) : Query → Prop
  | .external _ (.call cr) =>
      cr.kind = kindImage r.kind ∧ cr.codeAddress = wordToAddress r.target ∧
      cr.caller = wordToAddress r.caller ∧ cr.transferValue = wordToU256 r.value ∧
      cr.calldata.data.toList = r.calldata.toArray.toList
  | _ => False

/-- **World correspondence at a call boundary**: caller's own storage and account code
    (other accounts' storage/balances/nonces and canonical logs are modular extension hooks). -/
structure WorldRel (self : Nat) (w : Verity.ContractState) (ow : OpenWorld) : Prop where
  selfStorage : ∀ s, s < 2 ^ 256 →
    u256ToWord ((((ow.accounts.get? (wordToAddress self)).getD default).storage.get?
      (wordToU256 s)).getD 0) = (w.storageWords (.slot s)).val
  code : ∀ a : Nat, a < 2 ^ 160 →
    (((ow.accounts.get? (wordToAddress a)).getD default).codeBytes.data.toList.map UInt8.toNat) =
      (w.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val

/-- Caller-frame channels preserved across a call (kept modular in `EnvCorr` so it simplifies
    trivially once the Verity model enforces frame preservation at the source). -/
structure FrameKept (w w' : Verity.ContractState) : Prop where
  memory : w'.memory = w.memory
  byteMemory : w'.byteMemory = w.byteMemory
  calldata : w'.calldata = w.calldata ∧ w'.calldataSize = w.calldataSize ∧ w'.selector = w.selector
  env : w'.sender = w.sender ∧ w'.thisAddress = w.thisAddress ∧ w'.msgValue = w.msgValue ∧
    w'.blockTimestamp = w.blockTimestamp

/-- **Environment correspondence**: related worlds and related requests receive the same
    status and return bytes, commit related post-worlds preserving the caller frame on
    success, and echo the sent world on failure. -/
def EnvCorr (self : Nat) (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey)
    (ans : Answerer) : Prop :=
  ∀ (w : Verity.ContractState) (ow : OpenWorld)
    (r : ByteExternalCall.Request) (cr : CallRequest),
    WorldRel self w ow → ReqImage r (.external ow (.call cr)) →
    A.accepts r w = true ∧
    let resp := A.respond r w
    let a : CallResponse := ans (.external ow (.call cr))
    resp.succeeded = a.success ∧
    resp.returndata.map UInt8.toNat = a.returnData.data.toList.map UInt8.toNat ∧
    (resp.succeeded = true →
      WorldRel self (resp.commit w) a.postWorld ∧ FrameKept w (resp.commit w)) ∧
    (resp.succeeded = false → a.postWorld = ow)

/-! ## `adoptWorld` and `snapshotWorld` storage-correspondence lemmas -/

/-- Re-establishing `StorageAgrees` after adopting a `WorldRel`-related `OpenWorld`. -/
theorem storageAgrees_adoptWorld {w : Verity.ContractState} {ow : OpenWorld}
    {ctx : Context} {cs : State} (hrel : WorldRel ctx.self w ow) :
    StorageAgrees w (adoptWorld ow ctx cs) := by
  intro s hs
  have hslot : (adoptWorld ow ctx cs).loadSlot s =
      u256ToWord ((((ow.accounts.get? (wordToAddress ctx.self)).getD default).storage.get?
        (wordToU256 s)).getD 0) := by
    simp only [State.loadSlot, adoptWorld, lookup?_storageToWordMap]
    cases (((ow.accounts.get? (wordToAddress ctx.self)).getD default).storage.get?
        (wordToU256 s)) with
    | none => rfl
    | some v => rfl
  rw [hslot]
  obtain ⟨hself, _⟩ := hrel
  exact hself s hs

/-- Echo adoption preserves `StorageAgrees` on rebuild states under `StorageMap.WF`. -/
theorem storageAgrees_echo_noop {w : Verity.ContractState} {ctx : Context} {cs : State}
    (hS : StorageAgrees w cs)
    (hmut : cs.envWorld? = none ∨ cs.worldMutatedSinceAdoption = true)
    (hWF : StorageMap.WF cs.storage) (hTWF : StorageMap.WF cs.transient) :
    StorageAgrees w (adoptWorld (snapshotWorld ctx cs) ctx cs) := by
  intro s hs
  have hnoop := (adoptWorld_echo_noop ctx cs hmut hWF hTWF).1 s
  rw [hnoop, hS s hs, VeritySolidCore.Core.norm_of_lt (u_lt _)]

/-- Self-storage component of `WorldRel` for `snapshotWorld ctx cs` on rebuild states. -/
theorem worldRel_snapshotWorld_self {w : Verity.ContractState} {ctx : Context} {cs : State}
    (hS : StorageAgrees w cs)
    (hmut : cs.envWorld? = none ∨ cs.worldMutatedSinceAdoption = true)
    (hWF : StorageMap.WF cs.storage) :
    ∀ s, s < 2 ^ 256 →
      u256ToWord (((((snapshotWorld ctx cs).accounts.get?
        (wordToAddress ctx.self)).getD default).storage.get? (wordToU256 s)).getD 0) =
        (w.storageWords (.slot s)).val := by
  intro s hs
  have hself := snapshotWorld_find_self ctx cs hmut
  rw [hself]
  change u256ToWord (((wordMapToStorage cs.storage).get? (wordToU256 s)).getD 0) = _
  rw [find?_wordMapToStorage cs.storage hWF s]
  cases hlu : cs.storage.lookup? s with
  | none =>
      have h0 : cs.loadSlot s = 0 := by simp [State.loadSlot, hlu]
      rw [← hS s hs, h0]; rfl
  | some v =>
      have hv : cs.loadSlot s = v := by simp [State.loadSlot, hlu]
      simp only [← hS s hs, hv]
      exact VeritySolidCore.Core.norm_of_lt (by rw [← hv, hS s hs]; exact u_lt _)

/-! ## Model-side byte-call transport and `revertReturndata` -/

/-- Executing `Stmt.revertReturndata` when `rawReturndata = some rd` reverts with `rd`. -/
theorem exec_revertReturndata {oracle : DenoteOracle} {fields : List Field}
    {st : DenoteState} {rd : List UInt8} (h : st.world.rawReturndata = some rd) :
    execStmt oracle fields st .revertReturndata = .revertWithData rd := by
  unfold execStmt
  rw [h]; rfl

/-- Local specification mirror of `executeByteYulMemoryCall` (definitionally equal to it). -/
private def yulMemCallSpec (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (isStatic : Bool)
    (resultVar : String) (args : List Compiler.CompilationModel.Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryCall.module isStatic resultVar do
    throw "closed Yul memory call metadata differs"
  let kind : ByteExternalCall.Kind := if isStatic then .staticcall else .call
  let some adversary := state.byteCallAdversary | throw "Yul memory call adversary missing"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let some [target, inOffset, inSize, outOffset, outSize] :=
      evalExprList oracle fields state args
    | throw "Yul memory call argument evaluation unsupported"
  if (inSize != 0 && yulMemoryCallRangeLimit < inOffset + inSize) ||
      (outSize != 0 && yulMemoryCallRangeLimit < outOffset + outSize) then
    return (.revertWithData [], [])
  let request : ByteExternalCall.Request :=
    { kind,
      caller := if kind == .delegatecall then state.world.sender.val else state.world.thisAddress.val,
      target := target % 2 ^ 160,
      value := if kind == .delegatecall then state.world.msgValue.val else 0,
      gas,
      calldata := (List.range inSize).map fun index =>
        UInt8.ofNat (state.world.physicalByte (inOffset + index)).val }
  let observed ← ByteExternalCall.executeChecked adversary request state.world
  let copied := Nat.min outSize observed.returndata.length
  let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
    outOffset 0 copied
  return (.continue { state with
    world := { world with rawReturndata := Option.some observed.returndata }
    bindings := bindValue state.bindings resultVar (if observed.success then 1 else 0)
    byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- Helper: `Compiler.ECM.YulMemoryCall.module` is reflexive under `==`. -/
private theorem yulMemoryCall_module_beq (isStatic : Bool) (resultVar : String) :
    (Compiler.ECM.YulMemoryCall.module isStatic resultVar ==
      Compiler.ECM.YulMemoryCall.module isStatic resultVar) = true := by
  cases isStatic <;> simp [Compiler.ECM.YulMemoryCall.module, BEq.beq, List.beq] <;>
    exact ⟨by show (Compiler.ECM.ByteTransport.yulMemoryCall _ resultVar ==
      Compiler.ECM.ByteTransport.yulMemoryCall _ resultVar) = true; simp [BEq.beq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Executing `executeByteYulMemoryCall` (`yulMemoryStaticCall` / `yulMemoryCall`) when the
    adversary accepts the request and memory ranges are within `yulMemoryCallRangeLimit`. -/
theorem executeByteYulMemoryCall_ok {oracle : DenoteOracle} {fields : List Field}
    {st : DenoteState} {isStatic : Bool} {resultVar : String}
    {args : List Compiler.CompilationModel.Expr}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas : Nat}
    {target inOff inSz outOff outSz : Nat}
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hargs : evalExprList oracle fields st args = some [target, inOff, inSz, outOff, outSz])
    (hin : inSz = 0 ∨ inOff + inSz ≤ yulMemoryCallRangeLimit)
    (hout : outSz = 0 ∨ outOff + outSz ≤ yulMemoryCallRangeLimit)
    (req : ByteExternalCall.Request)
    (hreq : req = {
      kind := if isStatic then .staticcall else .call
      caller := st.world.thisAddress.val
      target := target % 2 ^ 160
      value := 0
      gas := gas
      calldata := (List.range inSz).map fun i => UInt8.ofNat (st.world.physicalByte (inOff + i)).val })
    (hacc : A.accepts req st.world = true) :
    let observed := ByteExternalCall.execute A req st.world
    let world' := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
      outOff 0 (Nat.min outSz observed.returndata.length)
    executeByteYulMemoryCall oracle fields st
        (Compiler.ECM.YulMemoryCall.module isStatic resultVar) isStatic resultVar args =
      .ok (.continue { st with
        world := { world' with rawReturndata := some observed.returndata }
        bindings := bindValue st.bindings resultVar (if observed.success then 1 else 0)
        byteCallAccesses := st.byteCallAccesses ++ observed.touched }, observed.touched) := by
  have hdef : executeByteYulMemoryCall oracle fields st
      (Compiler.ECM.YulMemoryCall.module isStatic resultVar) isStatic resultVar args =
      yulMemCallSpec oracle fields st
        (Compiler.ECM.YulMemoryCall.module isStatic resultVar) isStatic resultVar args := rfl
  have hrange : ((inSz != 0 && yulMemoryCallRangeLimit < inOff + inSz) ||
      (outSz != 0 && yulMemoryCallRangeLimit < outOff + outSz)) = false := by
    rcases hin with h1 | h1 <;> rcases hout with h2 | h2 <;> simp [h1, h2, Nat.not_lt.mpr]
  have hkind : ((if isStatic then ByteExternalCall.Kind.staticcall else .call) ==
      ByteExternalCall.Kind.delegatecall) = false := by cases isStatic <;> rfl
  have hexec : ByteExternalCall.executeChecked A req st.world =
      .ok (ByteExternalCall.execute A req st.world) := by
    simp [ByteExternalCall.executeChecked, hacc]; rfl
  rw [hdef]; unfold yulMemCallSpec
  simp only [yulMemoryCall_module_beq, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    hA, hG, hargs, hrange, hkind, Bool.false_eq_true, ← hreq, hexec]

/-- **Request image from `BytesObs`**: a value-less `call` or `staticcall` request built
    from a `BytesObs` window `[inOff, inOff + cd.length)` satisfies `ReqImage` against
    SolidCore's `scCallQuery`. -/
theorem reqImage_of_obs {w : Verity.ContractState} {ctx : Context} {rt : Runtime}
    {isStatic : Bool} {target inOff gas : Nat} {cd : List Nat}
    (hself : ctx.self = w.thisAddress.val) (htgt : target < 2 ^ 160)
    (hobs : BytesObs w.byteMemory inOff cd) :
    ReqImage
      { kind := if isStatic then .staticcall else .call
        caller := w.thisAddress.val
        target := target % 2 ^ 160
        value := 0
        gas := gas
        calldata := (List.range cd.length).map fun i =>
          UInt8.ofNat (w.physicalByte (inOff + i)).val }
      (scCallQuery ctx rt (if isStatic then .staticcall else .call) (normWord target) cd) := by
  have hcd : (bytesToByteArray cd).data.toList =
      ((List.range cd.length).map fun i =>
        UInt8.ofNat (w.byteMemory.readByte (inOff + i)).val) := by
    apply List.ext_getElem
    · simp [bytesToByteArray]
    · intro k h1 h2
      have hk : k < cd.length := by simpa using h2
      simp only [bytesToByteArray, List.getElem_map, List.getElem_range]
      have hbyte := hobs k hk
      apply UInt8.ext
      simp only [← hbyte]
  have hnorm : normWord target = target := VeritySolidCore.Core.norm_of_lt (by omega)
  simp only [ReqImage, scCallQuery, buildCallRequest, hnorm, Nat.mod_eq_of_lt htgt, hself]
  cases isStatic <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;>
    simpa [Verity.ContractState.physicalByte] using hcd

end VeritySolidCore.Direct.Bytes
