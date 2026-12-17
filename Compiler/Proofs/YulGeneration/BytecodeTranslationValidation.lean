/-
Copyright (c) 2026 Verity Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Verity Authors
-/
import EvmYul.EVM.JumpdestTotal
import EvmYul.EVM.Proof.Block
import Compiler.ProofStatus
import Compiler.Proofs.VerifiedECMShims

set_option autoImplicit false

namespace Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

open EvmYul
open EvmYul.EVM
open Compiler
open Compiler.Yul
open Compiler.Proofs.VerifiedECMShims

/-!
# Bytecode metadata checks and EVM block execution

Helper lookup and status checks concern supplied tables only. Digest equality does not
establish semantic equivalence. The execution results below require `XReaches` proofs;
they do not prove Yul correspondence, path coverage or correctness of a compiler.
-/

/-! ## 1. Whole-Program Frozen Yul Function Table & `.proved` ECM Closure (Phase D1) -/

/-- A single outlined Yul helper function entry in a `YulObject` runtime block. -/
structure YulHelperDef where
  name : String
  params : List String
  rets : List String
  body : List YulStmt
  deriving Repr

/-- Frozen top-level function table extracted from a `YulObject`. -/
abbrev FrozenYulFunctionTable := List YulHelperDef

/-- Lookup an outlined helper definition by name in a `FrozenYulFunctionTable`. -/
def lookupYulHelper (table : FrozenYulFunctionTable) (name : String) : Option YulHelperDef :=
  table.find? (fun h => h.name == name)

/-- **Theorem D1.1 (Helper Table Monotonicity Under Non-Shadowing Extension)**:
    If `lookupYulHelper baseTable name = some defn`, then appending additional outlined
    helpers `extra` at the tail of `baseTable` preserves `lookupYulHelper (baseTable ++ extra) name = some defn`. -/
theorem lookupYulHelper_append_of_some
    (baseTable extra : FrozenYulFunctionTable)
    (name : String)
    (defn : YulHelperDef)
    (hfound : lookupYulHelper baseTable name = some defn) :
    lookupYulHelper (baseTable ++ extra) name = some defn := by
  unfold lookupYulHelper at *
  rw [List.find?_append, hfound]
  rfl

/-- Check whether a `Compiler.ProofStatus` is machine-checked `.proved` (zero `.assumed` TCB). -/
def isProvedProofStatus : Compiler.ProofStatus → Bool
  | .proved => true
  | .assumed => false
  | .unchecked => false

/-- Whole-contract ECM closure predicate: every registered ECM in `statuses` is `.proved`. -/
def allECMsProved (statuses : List Compiler.ProofStatus) : Bool :=
  statuses.all isProvedProofStatus

/-- **Theorem D1.2 (Zero-Assumed ECM Closure)**:
    Whenever `allECMsProved statuses = true`, neither `.assumed` nor `.unchecked` modules
    exist in `statuses`. -/
theorem no_assumed_of_allECMsProved
    (statuses : List Compiler.ProofStatus)
    (hproved : allECMsProved statuses = true) :
    Compiler.ProofStatus.assumed ∉ statuses ∧
    Compiler.ProofStatus.unchecked ∉ statuses := by
  unfold allECMsProved at hproved
  constructor
  · intro hassumed
    have h := List.all_eq_true.mp hproved _ hassumed
    simp [isProvedProofStatus] at h
  · intro hunchecked
    have h := List.all_eq_true.mp hproved _ hunchecked
    simp [isProvedProofStatus] at h

/-! ## 2. Yul-to-EVM Bytecode Translation Validator via `nextPcAfterOp` (Phase D2) -/

/-- Pure kernel-reducible `JUMPDEST` scanner over `code : List UInt8` using
    `EvmYul.EVM.nextPcAfterOp` to skip `PUSH1..PUSH32` (`0x60..0x7f`) immediate bytes. -/
def scanValidJumpdestsAux (code : List UInt8) (pc : Nat) (fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
      match code[pc]? with
      | none => acc
      | some opByte =>
          let acc' := if opByte == 0x5b then pc :: acc else acc
          scanValidJumpdestsAux code (nextPcAfterOp opByte pc) fuel' acc'

/-- Collect all valid `JUMPDEST` program counters in `code : List UInt8`. -/
def scanValidJumpdests (code : List UInt8) : List Nat :=
  scanValidJumpdestsAux code 0 code.length []

/-- Check whether `targetPc` is a certified `JUMPDEST` outside `PUSH` data in `code`. -/
def isValidJumpdestList (code : List UInt8) (targetPc : Nat) : Bool :=
  (scanValidJumpdests code).contains targetPc

/-- Per-basic-block translation validation obligation relating a Yul basic block `blockId`
    to an EVM bytecode slice `[entryPc, exitPc)`. -/
structure BytecodeBlockCert where
  blockId : String
  entryPc : Nat
  exitPc : Nat
  requiresJumpdestEntry : Bool := true
  yulBlockPostDigest : Nat
  evmSlicePostDigest : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Boolean checker verifying a single `BytecodeBlockCert` against `code : List UInt8`:
    1. `entryPc < exitPc` (non-empty instruction slice),
    2. If `requiresJumpdestEntry = true`, `entryPc` is a certified `JUMPDEST` in `code`,
    3. The symbolic post-state digest of the EVM slice matches the Yul block's digest. -/
def checkBytecodeBlockCert (code : List UInt8) (cert : BytecodeBlockCert) : Bool :=
  decide (cert.entryPc < cert.exitPc) &&
  (!cert.requiresJumpdestEntry || isValidJumpdestList code cert.entryPc) &&
  decide (cert.evmSlicePostDigest = cert.yulBlockPostDigest)

/-- Supplied block metadata, not a proof of compilation. -/
structure BytecodeTranslationCertificate where
  contractName : String
  bytecode : List UInt8
  blocks : List BytecodeBlockCert

/-- Boolean translation validator running over all basic blocks of a compiled EVM object. -/
def validateBytecodeTranslation (cert : BytecodeTranslationCertificate) : Bool :=
  cert.blocks.all (checkBytecodeBlockCert cert.bytecode)

/-- **Theorem D2.1 (Soundness of `checkBytecodeBlockCert`)**:
    Whenever `checkBytecodeBlockCert code blk = true`, the EVM slice has `entryPc < exitPc`,
    its symbolic post-state digest equals the Yul basic block digest, and (when required)
    `entryPc` is a verified `JUMPDEST` outside `PUSH` data. -/
theorem checkBytecodeBlockCert_sound
    (code : List UInt8) (blk : BytecodeBlockCert)
    (hok : checkBytecodeBlockCert code blk = true) :
    blk.entryPc < blk.exitPc ∧
    blk.evmSlicePostDigest = blk.yulBlockPostDigest ∧
    (blk.requiresJumpdestEntry = true → isValidJumpdestList code blk.entryPc = true) := by
  unfold checkBytecodeBlockCert at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hleft, hdigest⟩
  rcases Bool.and_eq_true_iff.mp hleft with ⟨hlt, hjd⟩
  refine ⟨of_decide_eq_true hlt, of_decide_eq_true hdigest, ?_⟩
  intro hreq
  rw [hreq] at hjd
  exact hjd

/-- Each listed block passes the metadata checks. -/
theorem validateBytecodeTranslation_sound
    (cert : BytecodeTranslationCertificate)
    (hvalid : validateBytecodeTranslation cert = true)
    (blk : BytecodeBlockCert)
    (hmem : blk ∈ cert.blocks) :
    blk.entryPc < blk.exitPc ∧
    blk.evmSlicePostDigest = blk.yulBlockPostDigest ∧
    (blk.requiresJumpdestEntry = true → isValidJumpdestList cert.bytecode blk.entryPc = true) := by
  unfold validateBytecodeTranslation at hvalid
  have hblk := List.all_eq_true.mp hvalid blk hmem
  exact checkBytecodeBlockCert_sound cert.bytecode blk hblk

/-- **Theorem D2.3 (`PUSH1 0x5b` Data Byte Rejection by `nextPcAfterOp`)**:
    In the 4-byte EVM snippet `PUSH1 0x5b; JUMPDEST; STOP` (`[0x60, 0x5b, 0x5b, 0x00]`),
    byte offset `1` (`0x5b` inside `PUSH1` immediate data) is **not** a valid `JUMPDEST`,
    whereas byte offset `2` (the actual `JUMPDEST` instruction) **is** certified (`by decide`). -/
theorem push1_immediate_0x5b_not_jumpdest :
    let sampleCode : List UInt8 := [0x60, 0x5b, 0x5b, 0x00]
    isValidJumpdestList sampleCode 1 = false ∧
    isValidJumpdestList sampleCode 2 = true ∧
    allECMsProved [.proved, .proved, .proved] = true := by
  decide

/-! ## 3. Semantic `EvmYul.EVM.Proof.XReaches` Basic-Block Simulation Certificates -/

open EvmYul.EVM.Proof

/-- A machine-checked basic-block simulation certificate grounded directly in
    `EvmYul.EVM.Proof.XReaches` (no opaque digest stubs).

    Starting from any EVM state satisfying `pre`, with at least `minFuel` fuel,
    the real EVM semantics `EvmYul.EVM.X` executes through the block to a state
    satisfying `post` with remaining fuel `rem`, preserving `X fuel validJumps s₀ = X rem validJumps s₁`. -/
structure XReachesBlockCert (validJumps : Array UInt256) where
  blockId : String
  entryPc : Nat
  exitPc : Nat
  requiresJumpdestEntry : Bool := true
  minFuel : Nat
  pre : EvmYul.EVM.State → Prop
  post : EvmYul.EVM.State → Prop
  reaches :
    ∀ (fuel : Nat) (s₀ : EvmYul.EVM.State),
      pre s₀ → minFuel ≤ fuel →
      ∃ rem s₁, post s₁ ∧ fuel - minFuel ≤ rem ∧ rem < fuel ∧ XReaches validJumps fuel s₀ rem s₁

/-- Any `XReachesBlockCert` collapses `EvmYul.EVM.X` from entry to exit. -/
theorem XReachesBlockCert.X_eq
    {validJumps : Array UInt256}
    (cert : XReachesBlockCert validJumps)
    {fuel : Nat} {s₀ : EvmYul.EVM.State}
    (hpre : cert.pre s₀)
    (hfuel : cert.minFuel ≤ fuel) :
    ∃ rem s₁, cert.post s₁ ∧ fuel - cert.minFuel ≤ rem ∧ rem < fuel ∧
      X fuel validJumps s₀ = X rem validJumps s₁ := by
  obtain ⟨rem, final, post, bound, progress, reach⟩ := cert.reaches fuel s₀ hpre hfuel
  exact ⟨rem, final, post, bound, progress, reach.X_eq⟩

/-- Sequential composition of two `XReachesBlockCert`s when the first block's
    postcondition implies the second block's precondition and preserves enough fuel. -/
def XReachesBlockCert.comp
    {validJumps : Array UInt256}
    (c₁ c₂ : XReachesBlockCert validJumps)
    (hlink : ∀ s, c₁.post s → c₂.pre s) :
    XReachesBlockCert validJumps where
  blockId := c₁.blockId ++ " ; " ++ c₂.blockId
  entryPc := c₁.entryPc
  exitPc := c₂.exitPc
  requiresJumpdestEntry := c₁.requiresJumpdestEntry
  minFuel := c₁.minFuel + c₂.minFuel
  pre := c₁.pre
  post := c₂.post
  reaches := fun fuel s₀ hpre hfuel => by
    obtain ⟨left, mid, post, bound, progress, first⟩ := c₁.reaches fuel s₀ hpre (by omega)
    obtain ⟨rem, final, result, limit, step, second⟩ :=
      c₂.reaches left mid (hlink mid post) (by omega)
    exact ⟨rem, final, result, by omega, by omega, first.trans second⟩

/-- A nonempty collection of inhabited block specifications for one concrete runtime. -/
structure XReachesTranslationCertificate where
  bytecode : ByteArray
  blocks : List (XReachesBlockCert (D_J_total bytecode))
  nonempty : blocks ≠ []
  valid : ∀ block ∈ blocks,
    (∃ state, block.pre state) ∧
    (block.requiresJumpdestEntry = true → UInt256.ofNat block.entryPc ∈ D_J_total bytecode) ∧
    (∀ state, block.pre state → state.executionEnv.code = bytecode ∧ state.pc.toNat = block.entryPc) ∧
    (∀ state, block.post state → state.executionEnv.code = bytecode ∧ state.pc.toNat = block.exitPc)

theorem XReachesTranslationCertificate.block_sound
    (cert : XReachesTranslationCertificate)
    (block : XReachesBlockCert (D_J_total cert.bytecode))
    (hmem : block ∈ cert.blocks)
    {fuel : Nat} {initial : EvmYul.EVM.State}
    (hpre : block.pre initial) (hfuel : block.minFuel ≤ fuel) :
    initial.executionEnv.code = cert.bytecode ∧ initial.pc.toNat = block.entryPc ∧
    (block.requiresJumpdestEntry = true → UInt256.ofNat block.entryPc ∈ D_J_total cert.bytecode) ∧
    ∃ rem final, block.post final ∧ final.executionEnv.code = cert.bytecode ∧
      final.pc.toNat = block.exitPc ∧ fuel - block.minFuel ≤ rem ∧ rem < fuel ∧
      X fuel (D_J_total cert.bytecode) initial = X rem (D_J_total cert.bytecode) final := by
  obtain ⟨_, hjump, hentry, hexit⟩ := cert.valid block hmem
  obtain ⟨hcode, hpc⟩ := hentry initial hpre
  obtain ⟨rem, final, hpost, bound, progress, heq⟩ := block.X_eq hpre hfuel
  obtain ⟨hfinal, hend⟩ := hexit final hpost
  exact ⟨hcode, hpc, hjump, rem, final, hpost, hfinal, hend, bound, progress, heq⟩

private def jumpCode : ByteArray := ⟨#[0x5b, 0x00]⟩

private def jumpEntry : EvmYul.EVM.State :=
  let base : EvmYul.EVM.State := default
  { base with
    executionEnv := { base.executionEnv with code := jumpCode }
    pc := 0
    stack := []
    gasAvailable := UInt256.ofNat 1 }

private def jumpBlock : XReachesBlockCert (D_J_total jumpCode) where
  blockId := "JUMPDEST"
  entryPc := 0
  exitPc := 1
  minFuel := 2
  pre := fun state => state = jumpEntry
  post := fun state => state.executionEnv.code = jumpCode ∧ state.pc.toNat = 1
  reaches := by
    intro fuel initial entry enough
    subst initial
    match fuel with
    | 0 | 1 => omega
    | rest + 2 =>
      have step := xReaches_one_JUMPDEST (validJumps := D_J_total jumpCode)
        (fuel := rest) (pre := jumpEntry) (by rfl) (by decide) (by decide)
      exact ⟨rest + 1, _, ⟨rfl, rfl⟩, by omega, by omega, step⟩

/-- A concrete nonempty witness: one paid instruction reaches the STOP byte. -/
def jumpExample : XReachesTranslationCertificate where
  bytecode := jumpCode
  blocks := [jumpBlock]
  nonempty := by simp
  valid := by
    intro block member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨⟨jumpEntry, rfl⟩, fun _ => ?_, ?_, fun _ post => post⟩
    · change UInt256.ofNat 0 ∈ #[UInt256.ofNat 0]
      simp
    · intro state entry
      change state = jumpEntry at entry
      subst state
      exact ⟨rfl, rfl⟩

end Compiler.Proofs.YulGeneration.BytecodeTranslationValidation
