import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Verity.Core.Model.DenoteRawDispatch
import Compiler.CompilationModel

/-! Regression checks for `CertifiedDispatch` when overloaded external entrypoints arrive via
inheritance across different levels of an inheritance chain
(`InheritedOverloadedCertifiedDispatch.sol`), including leaf contracts that declare neither
overload themselves. Covers both static-scalar overloads (with full `Denote.denoteRaw` execution
and payability checks) and dynamic-`bytes` 3-arg / 4-arg overloads under solc 0.8.28 (legacy and
via-IR). -/
namespace SolidityImportSmoke.InheritedOverloadedCertifiedDispatchChecks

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

-- 1. Static-scalar hierarchy: `InheritedScalarMid` (base declares 1-arg, derived declares 2-arg)
--    and `InheritedScalarLeaf` (leaf declares neither overload; both arrive from different levels).
solidity_import scalarMidLegacy from "Contracts/SolidityImportSmoke"
  entry "InheritedOverloadedCertifiedDispatch.sol"
  using solc0828Legacy
  contract InheritedScalarMid

solidity_import scalarLeafLegacy from "Contracts/SolidityImportSmoke"
  entry "InheritedOverloadedCertifiedDispatch.sol"
  using solc0828Legacy
  contract InheritedScalarLeaf

solidity_import scalarLeafViaIR from "Contracts/SolidityImportSmoke"
  entry "InheritedOverloadedCertifiedDispatch.sol"
  using solc0828ViaIR
  contract InheritedScalarLeaf

-- 2. Dynamic-`bytes` 3-arg / 4-arg hierarchy: `InheritedBytesLeaf` declares neither overload;
--    `handle(uint256,uint64,bytes)` arrives from root and `handle(uint256,uint64,bytes,bytes)`
--    arrives from middle.
solidity_import bytesLeafLegacy from "Contracts/SolidityImportSmoke"
  entry "InheritedOverloadedCertifiedDispatch.sol"
  using solc0828Legacy
  contract InheritedBytesLeaf

solidity_import bytesLeafViaIR from "Contracts/SolidityImportSmoke"
  entry "InheritedOverloadedCertifiedDispatch.sol"
  using solc0828ViaIR
  contract InheritedBytesLeaf

private def selOf (sig : String) : Nat :=
  (KeccakEngine.keccak256_selector sig).toNat

private def selTotal : Nat := selOf "total()"
private def selCredit1 : Nat := selOf "credit(uint256)"
private def selCredit2 : Nat := selOf "credit(uint256,uint256)"
private def selLeafTag : Nat := selOf "leafTag()"

private def selLastId : Nat := selOf "lastId()"
private def selHandle3 : Nat := selOf "handle(uint256,uint64,bytes)"
private def selHandle4 : Nat := selOf "handle(uint256,uint64,bytes,bytes)"
private def selVersion : Nat := selOf "version()"

private def bytes4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2^24 % 256), UInt8.ofNat (n / 2^16 % 256),
   UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)]

private def word (n : Nat) : List UInt8 := Denote.wordBytes n

private def entryTuples (cert : CertifiedDispatch) :
    List (String × Option String × Nat × Bool) :=
  cert.ordinary.map fun e => (e.name, e.signature, e.selector, e.isPayable)

-- All inherited-overload contracts certify under both legacy and via-IR.
#guard scalarMidLegacy.report.certifiedDispatch.isSome
#guard scalarLeafLegacy.report.certifiedDispatch.isSome
#guard scalarLeafViaIR.report.certifiedDispatch.isSome
#guard bytesLeafLegacy.report.certifiedDispatch.isSome
#guard bytesLeafViaIR.report.certifiedDispatch.isSome

#guard scalarMidLegacy.report.certifiedDispatch.map (·.ordinary.length) == some 3
#guard scalarLeafLegacy.report.certifiedDispatch.map (·.ordinary.length) == some 4
#guard scalarLeafViaIR.report.certifiedDispatch == scalarLeafLegacy.report.certifiedDispatch

#guard bytesLeafLegacy.report.certifiedDispatch.map (·.ordinary.length) == some 4
#guard bytesLeafViaIR.report.certifiedDispatch == bytesLeafLegacy.report.certifiedDispatch

-- Exact canonical signatures, selectors, and per-overload payability on both leaf contracts.
#guard match scalarLeafLegacy.report.certifiedDispatch with
  | some cert =>
      let rows := entryTuples cert
      rows.contains ("total", some "total()", selTotal, false) &&
      rows.contains ("credit", some "credit(uint256)", selCredit1, false) &&
      rows.contains ("credit", some "credit(uint256,uint256)", selCredit2, true) &&
      rows.contains ("leafTag", some "leafTag()", selLeafTag, false)
  | none => false

#guard match bytesLeafLegacy.report.certifiedDispatch with
  | some cert =>
      let rows := entryTuples cert
      rows.contains ("lastId", some "lastId()", selLastId, false) &&
      rows.contains ("handle", some "handle(uint256,uint64,bytes)", selHandle3, false) &&
      rows.contains ("handle", some "handle(uint256,uint64,bytes,bytes)", selHandle4, true) &&
      rows.contains ("version", some "version()", selVersion, false)
  | none => false

-- `SequenceRunner.certifiedSourceDispatch` accepts every inherited-overload certificate.
#guard (match scalarMidLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch scalarMidLegacy.model cert).isOk
        | none => false)
#guard (match scalarLeafLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch scalarLeafLegacy.model cert).isOk
        | none => false)
#guard (match scalarLeafViaIR.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch scalarLeafViaIR.model cert).isOk
        | none => false)
#guard (match bytesLeafLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch bytesLeafLegacy.model cert).isOk
        | none => false)
#guard (match bytesLeafViaIR.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch bytesLeafViaIR.model cert).isOk
        | none => false)

-- Full raw `Denote.denoteRaw` dispatch through the certified table on `InheritedScalarLeaf`:
-- routes both inherited `credit` overloads by 4-byte selector and enforces each overload's
-- individual payability (`credit(uint256)` nonpayable, `credit(uint256,uint256)` payable).
private def runScalarLeafRaw (b : List UInt8) (value : Nat) : Option DenoteResult := do
  let cert ← scalarLeafLegacy.report.certifiedDispatch
  let table ← (SequenceRunner.certifiedSourceDispatch scalarLeafLegacy.model cert).toOption
  (denoteRaw Differential.oracle scalarLeafLegacy.model table b
    { sender := 1, functionSelector := 0, args := [], msgValue := value }
    Verity.defaultState).toOption

#guard (runScalarLeafRaw (bytes4 selLeafTag) 0).map (fun r => (r.success, r.returnWords))
  == some (true, [7])
#guard (runScalarLeafRaw (bytes4 selCredit1 ++ word 5) 0).map (fun r => (r.success, r.returnWords))
  == some (true, [5])
#guard (runScalarLeafRaw (bytes4 selCredit1 ++ word 5) 1).map (fun r => (r.success, r.revertData))
  == some (false, some [])
#guard (runScalarLeafRaw (bytes4 selCredit2 ++ word 5 ++ word 3) 10).map
  (fun r => (r.success, r.returnWords))
  == some (true, [18])

-- `SourceDispatch.selectRaw` on `InheritedBytesLeaf` routes each 4-byte selector to the exact
-- inherited `handle` overload with its own payability flag.
private def selectedBytesSigAndPayable (sel : Nat) : Option (String × Bool) := do
  let cert ← bytesLeafLegacy.report.certifiedDispatch
  let table ← (SequenceRunner.certifiedSourceDispatch bytesLeafLegacy.model cert).toOption
  match table.selectRaw (bytes4 sel) with
  | .ok (.ordinary _ fn) => some (functionSignature fn, fn.isPayable)
  | _ => none

#guard selectedBytesSigAndPayable selHandle3 == some ("handle(uint256,uint64,bytes)", false)
#guard selectedBytesSigAndPayable selHandle4 == some ("handle(uint256,uint64,bytes,bytes)", true)
#guard selectedBytesSigAndPayable selVersion == some ("version()", false)

-- Tampered inherited-overload certificates fail closed (missing signature on overloaded name,
-- flipped payability on one inherited overload).
private def bytesTamperedRefused (f : CertifiedEntry → CertifiedEntry) : Bool :=
  match bytesLeafLegacy.report.certifiedDispatch with
  | some cert =>
      let tampered := { cert with ordinary := cert.ordinary.map f }
      (SequenceRunner.certifiedSourceDispatch bytesLeafLegacy.model tampered).isOk == false
  | none => false

#guard bytesTamperedRefused fun e =>
  if e.selector == selHandle3 then { e with signature := none } else e
#guard bytesTamperedRefused fun e =>
  if e.selector == selHandle3 then { e with isPayable := true } else e
#guard bytesTamperedRefused fun e =>
  if e.selector == selHandle3 then { e with selector := selHandle4 } else e

end SolidityImportSmoke.InheritedOverloadedCertifiedDispatchChecks
