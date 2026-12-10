import Compiler.Proofs.SolidityImport.SolAST.Eval
import SolidCore.Solidity.ABI
import VeritySolidCore.Core.StmtSteps

/-!
# Value, state and result relations between SolAST and SolidCore

See `DESIGN.md` §2 for the rationale. Naming: `S*` for SolAST, `C*` for SolidCore.
SolAST words are `Fin (2^256)`; SolidCore words are `Nat` kept below `2^256` by
`norm`. Relations are stated in the SolAST → SolidCore direction (forward
simulation): every SolAST fact has a SolidCore witness.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (SolcoreExecState SolcoreFrameSnapshot)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData)

/-- SolAST word. -/
abbrev SWord := Compiler.Proofs.SolidityImport.Solcore.Core.Word

/-! ## 1. Values -/

/-- Value correspondence for single-word SolAST values.

    * unsigned / address / bool / enum words are SolidCore `Value.word`s;
    * signed words (two's complement, already sign-extended by SolAST) are `Value.int`;
    * `bytesN`: SolAST keeps the value LEFT-aligned in the word, SolidCore keeps
      it RIGHT-aligned (`Value.fixedBytes n`, low `n` bytes meaningful). The
      relation shifts by `8 * (32 - n)` bits; SolidCore may also carry an
      untagged `Value.word` with the same payload.
    * storage pointers and opaque dynamic values have no scalar counterpart. -/
def ValRel (ty : SolType) (w : SWord) (v : Value) : Prop :=
  match ty.base with
  | .uintN _ | .address | .bool | .enumTy _ => v = Value.word w.val
  | .intN _ => v = Value.int w.val
  | .bytesN n =>
      v = Value.fixedBytes n (w.val / 2 ^ (8 * (32 - n))) ∨
        v = Value.word (w.val / 2 ^ (8 * (32 - n)))
  | _ => False

/-- An ABI-decoded argument may arrive wrapped in `Value.abiLazy` (deferred
    validation); it corresponds once forced. -/
def ArgRel (ty : SolType) (w : SWord) (v : Value) : Prop :=
  ∃ v', v.forceAbiLazy = .ok v' ∧ ValRel ty w v'

/-- Pointwise `ValRel` along a list of types. -/
def ValsRel : List SolType → List SWord → List Value → Prop
  | [], [], [] => True
  | ty :: tys, w :: ws, v :: vs => ValRel ty w v ∧ ValsRel tys ws vs
  | _, _, _ => False

theorem valRel_uint256 {w : SWord} {v : Value} :
    ValRel (.uintN 256) w v ↔ v = Value.word w.val := Iff.rfl

/-! ### Single-word unsigned value types

`uintN` (`0 < N ≤ 256`), `address` and `bool` are the SolAST types whose values
SolidCore keeps as a bare `Value.word` of the same number. Their SolidCore
declaration types (`cTy?`) are `Ty.uint256` (every width: SolidCore has no narrow
unsigned type and cleans at use sites), `Ty.address` and `Ty.bool`. -/

/-- `ty` is a single-word unsigned value type. -/
def isWordTy : SolType → Bool
  | .uintN n => decide (0 < n ∧ n ≤ 256)
  | .address | .bool => true
  | _ => false

/-- SolidCore's declaration type for a word type. -/
def cTy? : SolType → Option SolidCore.Solidity.Source.Ty
  | .uintN n => if 0 < n ∧ n ≤ 256 then some .uint256 else none
  | .address => some .address
  | .bool => some .bool
  | _ => none

theorem valRel_word {ty : SolType} (h : isWordTy ty = true) {w : SWord} {v : Value} :
    ValRel ty w v ↔ v = Value.word w.val := by
  cases ty <;> simp_all [isWordTy, ValRel, SolType.base]

/-- Bit width of a word type's canonical values. -/
def wordBits : SolType → Nat
  | .uintN n => n
  | .address => 160
  | .bool => 1
  | _ => 256

theorem inRange_lt {ty : SolType} (h : isWordTy ty = true) {w : SWord}
    (hr : ty.inRange w = true) : w.val < 2 ^ wordBits ty := by
  cases ty <;> simp_all [isWordTy, SolType.inRange, wordBits]
  omega

theorem sWordModulus_eq : Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus = 2 ^ 256 :=
  rfl

/-- Masking an `n`-bit number with the `n`-bit all-ones word is the identity. -/
theorem land_mask_of_lt {x n : Nat} (hx : x < 2 ^ n) (hn : n ≤ 256) :
    x &&& ((2 ^ n - 1) % Compiler.Proofs.SolidityImport.Solcore.Core.wordModulus) = x := by
  have hlt : 2 ^ n - 1 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) hn)
  rw [sWordModulus_eq, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- A word in range of its type is a fixed point of the type's cleanup. -/
theorem clean_of_inRange {ty : SolType} (h : isWordTy ty = true) {w : SWord}
    (hr : ty.inRange w = true) : ty.clean w = w := by
  cases ty with
  | uintN n =>
      simp only [isWordTy, decide_eq_true_eq] at h
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      simp only [SolType.clean]
      split
      · rfl
      · apply Fin.ext
        simp [Compiler.Proofs.SolidityImport.Solcore.Core.Word.bitAnd,
          Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo,
          land_mask_of_lt hr.2.2 hr.2.1]
  | address =>
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      apply Fin.ext
      have := land_mask_of_lt (n := 160) hr (by decide)
      simpa [SolType.clean, Compiler.Proofs.SolidityImport.Solcore.Core.Word.bitAnd,
        Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo] using this
  | bool =>
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      simp only [SolType.clean]
      split
      · apply Fin.ext; simp_all [Compiler.Proofs.SolidityImport.Solcore.Core.Word.zero]
      · apply Fin.ext
        simp only [Compiler.Proofs.SolidityImport.Solcore.Core.Word.ofNatModulo, sWordModulus_eq]
        omega
  | _ => simp [isWordTy] at h

/-- Typed values: corresponding and in range of their types (returned values). -/
def TypedVals : List SolType → List SWord → List Value → Prop
  | [], [], [] => True
  | ty :: tys, w :: ws, v :: vs => ValRel ty w v ∧ ty.inRange w = true ∧ TypedVals tys ws vs
  | _, _, _ => False

theorem TypedVals.valsRel : ∀ {tys : List SolType} {ws : List SWord} {vs : List Value},
    TypedVals tys ws vs → ValsRel tys ws vs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, _, hs⟩ => ⟨h, hs.valsRel⟩

theorem TypedVals.length : ∀ {tys : List SolType} {ws : List SWord} {vs : List Value},
    TypedVals tys ws vs → ws.length = tys.length ∧ vs.length = tys.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, _, hs⟩ => by
      simp only [List.length_cons, hs.length.1, hs.length.2, and_self]

/-! ## 2. States -/

/-- Persistent storage agreement on every slot (SolidCore normalises keys). -/
def StorageRel (sx : SolcoreExecState) (cs : State) : Prop :=
  ∀ slot : SWord, cs.loadSlot slot.val = (sx.sload slot).val

/-- Transient storage agreement on every slot. -/
def TransientRel (sx : SolcoreExecState) (cs : State) : Prop :=
  ∀ slot : SWord, cs.loadTransientSlot slot.val = (sx.tload slot).val

/-- A storage pointer in scope. SolidCore binds the local `cname` to the early-bound
    pointer `Value.storageSlotRef slot layout`; SolAST either keeps the slot as the
    word of a `storagePtr` local `sname` or (when it inlined the getter) uses the
    constant `erc7201Root slot` directly. -/
structure PtrBinding where
  sname : Option String
  cname : String
  slot : SWord
  layout : SolidCore.Solidity.Source.StorageLayout

/-- Typed names in scope (innermost last is irrelevant: names are distinct), and
    the storage pointers bound at function entry. -/
structure TyEnv where
  vars : List (String × SolType)
  ptrs : List PtrBinding := []
  /-- Whether reads through mappings are related (they need `MappingSlotAgrees`). -/
  mappings : Bool := false

/-- Every in-scope SolAST local has a SolidCore binding with a corresponding value,
    and its word is in range of its type (parameters are cleaned on entry).
    SolAST locals are a flat map; SolidCore's are a scope stack. Only names in
    `Γ` are constrained, so SolidCore's block scoping (`pushScope`/`popScope`)
    and SolAST's leftover bindings after a block are both harmless. -/
def LocalsRel (Γ : TyEnv) (sx : SolcoreExecState) (rt : Runtime) : Prop :=
  ∀ x ty, (x, ty) ∈ Γ.vars → ∃ v, rt.lookupLocal? x = some v ∧
    ValRel ty (sx.getLocal x) v ∧ ty.inRange (sx.getLocal x) = true

/-- Storage pointers: SolidCore holds the early-bound reference, SolAST (if it has
    a local for it) holds the slot word. -/
def PtrRel (Γ : TyEnv) (sx : SolcoreExecState) (rt : Runtime) : Prop :=
  ∀ b ∈ Γ.ptrs, rt.lookupLocal? b.cname = some (Value.storageSlotRef b.slot.val b.layout) ∧
    ∀ x, b.sname = some x → sx.getLocal x = b.slot

/-- Transaction-environment agreement (the fields the core fragment reads). The
    remaining `SolTxEnv` fields map to `ctx.blockEnv`/`ctx.txEnv` and are listed
    in `DESIGN.md` §2.3. -/
def EnvRel (st : SolState) (ctx : Context) : Prop :=
  ctx.checked = !st.inUnchecked ∧
  ctx.sender = st.txEnv.msgSender.val ∧
  ctx.value = st.txEnv.msgValue.val ∧
  ctx.self = st.txEnv.thisAddress.val

/-- The statement-level state relation. Events are not yet related (see
    `DESIGN.md` §2.4: SolAST's `emitLog` encoding is not the EVM log encoding). -/
structure StateRel (Γ : TyEnv) (st : SolState) (ctx : Context) (rt : Runtime) : Prop where
  storage : StorageRel st.exec rt.state
  transient : TransientRel st.exec rt.state
  locals : LocalsRel Γ st.exec rt
  ptrs : PtrRel Γ st.exec rt
  env : EnvRel st ctx

/-! ## 3. Results -/

/-- Revert payload agreement: SolidCore's ABI encoding of its revert datum is the
    SolAST byte string. `Panic(code)` / `Error(string)` are encoded by fixed
    selectors; a custom error uses the selector SolidCore's front end computed
    (`ErrorDecl.selector`). The datum is compared after SolidCore's public-boundary
    `untagFixedBytes`, which `FunctionDef.callBodyResult` applies. -/
def RevertRel (P : SolidCore.Solidity.Source.Contract) (bytes : List UInt8)
    (rd : RevertData) : Prop :=
  SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? P rd.untagFixedBytes =
    some (bytes.map UInt8.toNat)

/-- External-entry result agreement. A SolAST revert rolls back to the frame
    checkpoint; a SolidCore revert returns the entry state. -/
def EntryResultRel (P : SolidCore.Solidity.Source.Contract) (retTys : List SolType)
    (cs₀ : State) : SolOutcome → Option SolidCore.Solidity.Source.CallResult → Prop
  | .ret vals st, some (.returned cs vs) => StorageRel st.exec cs ∧ TypedVals retTys vals vs
  | .rev bytes _, some (.reverted cs rd) =>
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? P rd =
        some (bytes.map UInt8.toNat) ∧ cs = cs₀
  | _, _ => False

/-! ## 4. Keccak -/

/-- The oracle's mapping-slot derivation is SolidCore's: for every in-range base slot and
    key word, `oracle.mappingSlot base key` reduced to a word is SolidCore's pure Keccak
    `mappingStorageSlot base key = keccak256(key ‖ base)` (`solidity-lean`'s
    `SolidCore/Solidity/Keccak.lean`, byte-parity-checked against the FFI hash). It is a
    hypothesis only because neither Keccak reduces in the kernel (`DESIGN.md` R4);
    `Examples/KeccakOracle.lean` gives an oracle satisfying it together with Verity's
    `KeccakLocal` and `MappingSlotConsistent`. -/
def MappingSlotAgrees (oracle : Compiler.CompilationModel.Denote.DenoteOracle) : Prop :=
  ∀ base key : SWord, oracle.mappingSlot base.val key.val % 2 ^ 256 =
    SolidCore.Solidity.Source.mappingStorageSlot base.val key.val

end VeritySolidCore.Bridge
