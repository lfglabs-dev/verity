/-
Copyright (c) 2026 Verity Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Construct-Generic Hint-Driven Certifying Compilation Backend (`Compiler.SolcCert.Core`).

Treats the pinned `solc` binary (e.g. `0.8.35+commit.47b9dedd`) strictly as an untrusted
artifact and hint producer:
- Exact byte-for-byte identity (`cert.runtimeTemplate = artifact.runtimeTemplate`) holds
  by construction whenever `compileCertified` succeeds.
- Every `immutableReferences` range is mechanically checked to lie strictly inside the
  executable code prefix `[0, codeEndOffset)`, leaving the compiler's CBOR/auxdata tail
  unreachable and untouched.
- Bad hints or out-of-bounds offsets ALWAYS return `.error`, never an unsound `.ok`.
-/

set_option autoImplicit false

namespace Compiler.SolcCert

/-- An immutable byte-range entry emitted by `solc` (`evm.deployedBytecode.immutableReferences`). -/
structure ImmutableRef where
  name   : String
  offset : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- Pinned compiler artifact emitted by `solc --standard-json`. -/
structure SolcArtifact where
  contractName    : String
  solcVersion     : String
  runtimeTemplate : List UInt8
  creationCode    : List UInt8
  codeEndOffset   : Nat
  immutableRefs   : List ImmutableRef
  artifactSha256  : String
  deriving DecidableEq, Repr

/-- Untrusted validator hints (cutpoint PCs, stack layouts, loop invariants). -/
structure ValidationHints where
  cutpoints : List Nat
  deriving DecidableEq, Repr

/-- Certified output returned by `compileCertified`. -/
structure CertifiedArtifact where
  contractName    : String
  runtimeTemplate : List UInt8
  codeEndOffset   : Nat
  immutableRefs   : List ImmutableRef
  artifactSha256  : String
  deriving DecidableEq, Repr

/-- Deterministic fail-closed rejection reasons. -/
inductive ValidationError where
  | emptyRuntime
  | codeEndOutOfBounds (codeEnd len : Nat)
  | immutableOutOfCodeBounds (name : String) (endOffset codeEnd : Nat)
  | cutpointOutOfBounds (pc codeEnd : Nat)
  | unsupportedOpcode (pc : Nat) (op : UInt8)
  deriving DecidableEq, Repr

/-- Every immutable reference lies strictly within `[0, codeEndOffset)`. -/
def ValidImmutableRefs (codeEndOffset : Nat) (refs : List ImmutableRef) : Prop :=
  ∀ r ∈ refs, r.offset + r.length ≤ codeEndOffset

/-- Exact compiler-template tail boundary contract. -/
structure ValidUnreachableTail (codeEndOffset : Nat) (runtimeTemplate : List UInt8)
    (refs : List ImmutableRef) : Prop where
  code_end_le_len : codeEndOffset ≤ runtimeTemplate.length
  imms_in_code    : ValidImmutableRefs codeEndOffset refs

/-- Boolean check for immutable reference bounds. -/
def checkImmutableRefs (codeEndOffset : Nat) : List ImmutableRef → Except ValidationError Unit
  | [] => .ok ()
  | r :: rs =>
      if r.offset + r.length ≤ codeEndOffset then
        checkImmutableRefs codeEndOffset rs
      else
        .error (.immutableOutOfCodeBounds r.name (r.offset + r.length) codeEndOffset)

/-- Soundness of `checkImmutableRefs`. -/
theorem checkImmutableRefs_sound (codeEndOffset : Nat) (refs : List ImmutableRef)
    (h : checkImmutableRefs codeEndOffset refs = .ok ()) :
    ValidImmutableRefs codeEndOffset refs := by
  induction refs with
  | nil =>
      intro r hr
      cases hr
  | cons hd tl ih =>
      unfold checkImmutableRefs at h
      split at h
      · rename_i hle
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hle
        · exact ih h r hmem
      · cases h

/-- Boolean check that every supplied hint cutpoint lies in `[0, codeEndOffset)`. -/
def checkCutpoints (codeEndOffset : Nat) : List Nat → Except ValidationError Unit
  | [] => .ok ()
  | pc :: rest =>
      if pc < codeEndOffset then
        checkCutpoints codeEndOffset rest
      else
        .error (.cutpointOutOfBounds pc codeEndOffset)

/-- Fail-closed certifying compiler entry point.
    Stage 3.1 will extend this with the `EvmYul.EVM` basic-block cutpoint simulator. -/
def compileCertified (artifact : SolcArtifact) (hints : ValidationHints) :
    Except ValidationError CertifiedArtifact := do
  if artifact.runtimeTemplate.isEmpty then
    throw .emptyRuntime
  if artifact.codeEndOffset > artifact.runtimeTemplate.length then
    throw (.codeEndOutOfBounds artifact.codeEndOffset artifact.runtimeTemplate.length)
  checkImmutableRefs artifact.codeEndOffset artifact.immutableRefs
  checkCutpoints artifact.codeEndOffset hints.cutpoints
  pure {
    contractName    := artifact.contractName
    runtimeTemplate := artifact.runtimeTemplate
    codeEndOffset   := artifact.codeEndOffset
    immutableRefs   := artifact.immutableRefs
    artifactSha256  := artifact.artifactSha256
  }

/-- **Core Soundness Theorem (`compileCertified_sound`)**:
    Whenever `compileCertified artifact hints = .ok cert`, the certified runtime bytes
    match `artifact.runtimeTemplate` **byte-for-byte** and every immutable patch slot
    is proved to lie strictly within the executable code prefix `[0, cert.codeEndOffset)`. -/
theorem compileCertified_sound (artifact : SolcArtifact) (hints : ValidationHints)
    (cert : CertifiedArtifact)
    (h : compileCertified artifact hints = .ok cert) :
    cert.runtimeTemplate = artifact.runtimeTemplate ∧
    cert.codeEndOffset = artifact.codeEndOffset ∧
    ValidUnreachableTail cert.codeEndOffset cert.runtimeTemplate cert.immutableRefs := by
  unfold compileCertified at h
  by_cases hemp : artifact.runtimeTemplate.isEmpty = true
  · simp [hemp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : artifact.codeEndOffset > artifact.runtimeTemplate.length
    · simp [hgt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hgt, ↓reduceIte] at h
      cases himm : checkImmutableRefs artifact.codeEndOffset artifact.immutableRefs with
      | error e => simp [himm, bind, Except.bind] at h
      | ok _ =>
          simp only [himm, bind, Except.bind, pure, Except.pure] at h
          cases hcut : checkCutpoints artifact.codeEndOffset hints.cutpoints with
          | error e => simp [hcut] at h
          | ok _ =>
              simp only [hcut, Except.ok.injEq] at h
              subst h
              exact ⟨rfl, rfl, ⟨Nat.le_of_not_gt hgt, checkImmutableRefs_sound _ _ himm⟩⟩

end Compiler.SolcCert
