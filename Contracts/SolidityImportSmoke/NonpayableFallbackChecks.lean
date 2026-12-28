import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.SolidityImport.SequenceRunner
import Verity.Core.Model.DenoteRawDispatch
import Compiler.CompilationModel

/-! Checks for a non-payable parameterless `fallback()` (`NonpayableFallback.sol`,
`NonpayableFallbackInherited.sol`, `NonpayableFallbackForward.sol`): selection by declaration kind
in explicit and whole-contract imports (declared, inherited unchanged, overridden), the payability
flag in the model, in the certified dispatch surface and in the compiled dispatcher, refusal of a
certificate whose fallback payability was flipped, and the raw Denote entry: a nonzero value
reverts with empty data before the body runs (no storage write, no event, no balance), while a
zero value runs the body.

`check_nonpayable_fallback.py` runs the same fixtures A/B/C on both solc pipelines.
-/

namespace SolidityImportSmoke.NonpayableFallbackChecks

open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport

solidity_import whole from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallback

solidity_import wholeLegacy from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallback

-- An explicit import selects the non-payable fallback by its declaration kind.
solidity_import explicit from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallback
  function fallback
  function named

solidity_import inherited from "Contracts/SolidityImportSmoke" entry "NonpayableFallbackInherited.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallbackInherited

solidity_import overridden from "Contracts/SolidityImportSmoke" entry "NonpayableFallbackInherited.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallbackOverride
  function fallback

solidity_import forward from "Contracts/SolidityImportSmoke" entry "NonpayableFallbackForward.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallbackForward

private def fallbackOf (m : CompilationModel) : Option FunctionSpec :=
  m.functions.find? (fun fn => !fn.isInternal && fn.name == "fallback")

private def payableOf (m : CompilationModel) (name : String) : Option Bool :=
  (m.functions.find? (·.name == name)).map (·.isPayable)

-- The fallback is imported non-payable, parameterless and without returns, on every path that
-- selects it; ordinary roots keep solc's own flags.
#guard (fallbackOf whole.model).map (fun fn => (fn.isPayable, fn.params.isEmpty, fn.returns.isEmpty))
  == some (false, true, true)
#guard (fallbackOf wholeLegacy.model).map (·.isPayable) == some false
#guard (fallbackOf explicit.model).map (·.isPayable) == some false
#guard (fallbackOf inherited.model).map (·.isPayable) == some false
#guard (fallbackOf overridden.model).map (·.isPayable) == some false
#guard (fallbackOf forward.model).map (·.isPayable) == some false
#guard payableOf whole.model "pay" == some true
#guard payableOf whole.model "named" == some false
#guard payableOf whole.model "held" == some false
#guard !(whole.model.functions.map (·.name)).contains ""

-- The certified surface records the non-payable fallback from solc's ABI, beside the ordinary
-- entrypoints, and resolves against the model; an explicit import certifies nothing.
#guard whole.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard wholeLegacy.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard inherited.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard forward.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard whole.report.certifiedDispatch.map
  (fun cert => cert.ordinary.map (fun entry => (entry.name, entry.isPayable)))
  == some [("hits", false), ("lastSig", false), ("named", false), ("pay", true), ("held", false)]
#guard explicit.report.certifiedDispatch.isNone
#guard (match whole.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch whole.model cert).isOk
        | none => false)

-- A certificate whose fallback payability was flipped is refused, as is one that drops or invents
-- the fallback.
private def refused (m : CompilationModel) (cert : Option CertifiedDispatch)
    (tamper : CertifiedDispatch → CertifiedDispatch) : Bool :=
  match cert with
  | some c => !(SequenceRunner.certifiedSourceDispatch m (tamper c)).isOk
  | none => false

#guard refused whole.model whole.report.certifiedDispatch
  fun c => { c with fallbackPayable := some true }
#guard refused whole.model whole.report.certifiedDispatch
  fun c => { c with fallbackPayable := none }
#guard refused forward.model forward.report.certifiedDispatch
  fun c => { c with fallbackPayable := some true }

-- The compiled dispatcher keeps the value guard on the fallback branch.
#guard (match Compiler.CompilationModel.compile whole.model
          [0xcf2470f6, 0xa05c8706, 0x80812f27, 0x1b9265b8, 0xa285aed7] .osaka with
        | .ok ir => ir.fallbackEntrypoint.map (·.payable) == some false
        | .error _ => false)
#guard (match fallbackOf whole.model with
        | some fn => (Differential.compileRoot whole.model fn).isOk
        | none => false)

-- Raw execution against the certified surface.
private def word (n : Nat) : List UInt8 := Denote.wordBytes n

private def surface (m : CompilationModel) (cert : Option CertifiedDispatch) :
    Option SourceDispatch :=
  cert.bind fun c => (SequenceRunner.certifiedSourceDispatch m c).toOption

/-- Success, return or revert bytes, the two storage words, the event count and the balance. -/
private def run (m : CompilationModel) (d? : Option SourceDispatch) (b : List UInt8)
    (value : Nat) (byteCalls : ByteCallEnvironment := {}) :
    Option (Bool × Option (List UInt8) × Option (List UInt8) × Nat × Nat × Nat × Nat) := do
  let d ← d?
  let tx : DenoteTransaction :=
    { sender := 2, txOrigin := 2, thisAddress := 1, msgValue := value, functionSelector := 0,
      args := [] }
  let (result, world) ← (denoteRawWithWorld Differential.oracle m d b tx
    Verity.defaultState byteCalls).toOption
  return (result.success, result.returnData, result.revertData,
    (world.storageWords (.slot 0)).val, (world.storageWords (.slot 1)).val,
    result.events.length, world.selfBalance.val)

private def runEffects (b : List UInt8) (value : Nat := 0) :=
  run whole.model (surface whole.model whole.report.certifiedDispatch) b value

-- A zero value runs the body: one hit, `msg.sig` of the first four bytes (zero-padded), one event,
-- and the length and first calldata word as raw return bytes.
#guard runEffects [] == some (true, some (word 0 ++ word 0), none, 1, 0, 1, 0)
#guard runEffects [0x80] ==
  some (true, some (word 1 ++ word (0x80 * 2 ^ 248)), none, 1, 0x80000000, 1, 0)
#guard runEffects [0x80, 0x81, 0x2f] ==
  some (true, some (word 3 ++ word (0x80812f * 2 ^ 232)), none, 1, 0x80812f00, 1, 0)
#guard runEffects [0xde, 0xad, 0xbe, 0xef, 0x01] ==
  some (true, some (word 5 ++ word (0xdeadbeef01 * 2 ^ 216)), none, 1, 0xdeadbeef, 1, 0)

-- Two bytes revert with the custom error `TooShort(2)` and no effect.
#guard runEffects [0x80, 0x81] ==
  some (false, none, some ([0x83, 0xee, 0x47, 0x81] ++ word 2), 0, 0, 0, 0)

-- A nonzero value reverts with empty data before the body: no hit, no event, no balance.
#guard runEffects [] 1 == some (false, none, some [], 0, 0, 0, 0)
#guard runEffects [0x80] 7 == some (false, none, some [], 0, 0, 0, 0)
#guard runEffects [0x80, 0x81] 7 == some (false, none, some [], 0, 0, 0, 0)
#guard runEffects [0xde, 0xad, 0xbe, 0xef] 7 == some (false, none, some [], 0, 0, 0, 0)

-- A known selector never reaches the fallback: an incomplete head reverts `0x`, a value sent to a
-- nonpayable root reverts `0x`, and the payable root keeps the value.
#guard (runEffects [0x80, 0x81, 0x2f, 0x27]).map (·.1) == some false
#guard (runEffects [0x80, 0x81, 0x2f, 0x27]).map (·.2.2.1) == some (some [])
#guard (runEffects ([0x80, 0x81, 0x2f, 0x27] ++ word 7) 7).map (·.2.2.1) == some (some [])
#guard (runEffects [0x1b, 0x92, 0x65, 0xb8] 7).map (fun r => (r.1, r.2.2.2.2.2.2)) == some (true, 7)

-- The overriding declaration is the effective one; the inherited one runs unchanged.
private def inheritedSurface := surface inherited.model inherited.report.certifiedDispatch

#guard (run overridden.model (some { entries := [], fallback := fallbackOf overridden.model })
  [0x80] 0).map (·.2.1) == some (some (word 101))
#guard (run overridden.model (some { entries := [], fallback := fallbackOf overridden.model })
  [0x80] 1).map (·.2.2.1) == some (some [])
#guard (run inherited.model inheritedSurface [0x80, 0x81] 0).map (·.2.1) == some (some (word 2))
#guard (run inherited.model inheritedSurface [0x80] 1).map (·.2.2.1) == some (some [])

-- The forwarder: a zero value delegates the whole calldata and returns the child's bytes; a
-- nonzero value reverts with empty data and never reaches the delegate.
private def responder (payload : List UInt8) :
    ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey where
  accepts r _ := r.kind == .delegatecall && r.target == 17 && r.calldata == payload && r.value == 0
  respond r w := if r.kind = .delegatecall then .success w [0x5a, 0xa5] [] else .revert [] []
  valid r w := by
    cases r with
    | mk kind _ _ _ _ _ => cases kind <;> simp [ByteExternalCall.Response.valid]

private def runForward (b : List UInt8) (value : Nat) :=
  run forward.model (surface forward.model forward.report.certifiedDispatch) b value
    { adversary := some (responder b), gas := some 90000 }

#guard (runForward [0xaa, 0xbb] 0).map (fun r => (r.1, r.2.1)) == some (true, some [0x5a, 0xa5])
#guard (runForward [0xaa, 0xbb] 3).map (fun r => (r.1, r.2.2.1)) == some (false, some [])

end SolidityImportSmoke.NonpayableFallbackChecks
