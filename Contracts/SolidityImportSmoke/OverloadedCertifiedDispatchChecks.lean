import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Verity.Core.Model.DenoteRawDispatch
import Compiler.CompilationModel

/-! Regression checks for `CertifiedDispatch` on contracts with overloaded external entrypoints
(`OverloadedCertifiedDispatch.sol`): whole-contract certification under legacy and via-IR,
signature-keyed `SequenceRunner.certifiedSourceDispatch` validation, raw `Denote.denoteRaw`
dispatch across both overloads with distinct payability, and tampered-certificate refusals. -/
namespace SolidityImportSmoke.OverloadedCertifiedDispatchChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0828ViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import wholeLegacy from "Contracts/SolidityImportSmoke"
  entry "OverloadedCertifiedDispatch.sol"
  using solc0828Legacy
  contract OverloadedCertifiedDispatch

solidity_import wholeViaIR from "Contracts/SolidityImportSmoke"
  entry "OverloadedCertifiedDispatch.sol"
  using solc0828ViaIR
  contract OverloadedCertifiedDispatch

private def selTotal : Nat := (KeccakEngine.keccak256_selector "total()").toNat
private def selDeposit1 : Nat := (KeccakEngine.keccak256_selector "deposit(uint256)").toNat
private def selDeposit2 : Nat := (KeccakEngine.keccak256_selector "deposit(uint256,uint256)").toNat

private def bytes4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2^24 % 256), UInt8.ofNat (n / 2^16 % 256),
   UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)]

private def word (n : Nat) : List UInt8 := Denote.wordBytes n

-- Both legacy and via-IR whole-contract imports certify the full overloaded surface.
#guard wholeLegacy.report.certifiedDispatch.isSome
#guard wholeViaIR.report.certifiedDispatch.isSome

#guard wholeLegacy.report.certifiedDispatch.map (·.fallbackPayable) == some none
#guard wholeLegacy.report.certifiedDispatch.map
  (fun cert => cert.ordinary.map fun e => (e.name, e.signature, e.selector, e.isPayable))
  == some [ ("total", some "total()", selTotal, false)
          , ("deposit", some "deposit(uint256)", selDeposit1, false)
          , ("deposit", some "deposit(uint256,uint256)", selDeposit2, true) ]
#guard wholeViaIR.report.certifiedDispatch == wholeLegacy.report.certifiedDispatch

#guard (match wholeLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeLegacy.model cert).isOk
        | none => false)
#guard (match wholeViaIR.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeViaIR.model cert).isOk
        | none => false)

-- Raw Denote dispatch through the certified table routes each overload by its 4-byte selector
-- and enforces each overload's individual payability (`deposit(uint256)` nonpayable,
-- `deposit(uint256,uint256)` payable).
private def runRaw (b : List UInt8) (value : Nat) : Option DenoteResult := do
  let cert ← wholeLegacy.report.certifiedDispatch
  let table ← (SequenceRunner.certifiedSourceDispatch wholeLegacy.model cert).toOption
  (denoteRaw Differential.oracle wholeLegacy.model table b
    { sender := 1, functionSelector := 0, args := [], msgValue := value }
    Verity.defaultState).toOption

#guard (runRaw (bytes4 selTotal) 0).map (fun r => (r.success, r.returnWords))
  == some (true, [0])
#guard (runRaw (bytes4 selDeposit1 ++ word 5) 0).map (fun r => (r.success, r.returnWords))
  == some (true, [5])
#guard (runRaw (bytes4 selDeposit1 ++ word 5) 1).map (fun r => (r.success, r.revertData))
  == some (false, some [])
#guard (runRaw (bytes4 selDeposit2 ++ word 5 ++ word 3) 10).map (fun r => (r.success, r.returnWords))
  == some (true, [18])

-- Tampered certificates fail closed on overloaded surfaces.
private def tamperedRefused (cert : CertifiedDispatch) : Bool :=
  (SequenceRunner.certifiedSourceDispatch wholeLegacy.model cert).isOk == false

-- Bare-name entry without a canonical signature is ambiguous across the two `deposit` overloads.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "deposit", signature := none, selector := selDeposit1, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256,uint256)", selector := selDeposit2, isPayable := true } ]
    fallbackPayable := none }

-- Mismatched base name paired with a valid canonical signature is refused.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "wrong", signature := some "deposit(uint256)", selector := selDeposit1, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256,uint256)", selector := selDeposit2, isPayable := true } ]
    fallbackPayable := none }

-- Swapped selectors across overloads are refused.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256)", selector := selDeposit2, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256,uint256)", selector := selDeposit1, isPayable := true } ]
    fallbackPayable := none }

-- Flipped payability on one overload is refused.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256)", selector := selDeposit1, isPayable := true }
                , { name := "deposit", signature := some "deposit(uint256,uint256)", selector := selDeposit2, isPayable := true } ]
    fallbackPayable := none }

-- Duplicating one overload in place of the other is refused.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256)", selector := selDeposit1, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256)", selector := selDeposit1, isPayable := false } ]
    fallbackPayable := none }

-- Omitting one overload is refused.
#guard tamperedRefused
  { ordinary := [ { name := "total", signature := some "total()", selector := selTotal, isPayable := false }
                , { name := "deposit", signature := some "deposit(uint256)", selector := selDeposit1, isPayable := false } ]
    fallbackPayable := none }

end SolidityImportSmoke.OverloadedCertifiedDispatchChecks
