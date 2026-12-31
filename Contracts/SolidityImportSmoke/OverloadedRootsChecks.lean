import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.ModelResponders
import Compiler.SolidityImport.SequenceRunner
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
Overloaded external/public entry points in a single `solidity_import` (#3052),
across `OverloadExample` (`OverloadedRootsRejections.sol`), `OverloadedRootsOneSlot.sol`,
and `OverloadedRootsTwoSlots.sol` under both `viaIR := false` and `viaIR := true`.

Covers:
1. Whole-contract `solidity_import` (no explicit `function` filter) on `#3052`'s
   `OverloadExample` (`balances(address)`, `credit(address,uint256)`, and
   `credit(address,uint256,uint256)` calling `credit(to, amount + bonus)` internally)
   and on `OverloadedRootsOneSlot` (ERC-721-style `safeTransferFrom` 3-arg and 4-arg
   `bytes` overloads, struct/tuple `(uint256,address)` overloads, C3-inherited +
   overridden `compute` overloads, and derived `public` mapping getter `ledger(address)`
   overloaded with inherited `ledger()`).
2. Explicit signature-qualified `function` imports (including canonical tuple syntax
   `function applyRecord((uint256, address))` and bare non-overloaded `function increment`)
   plus 1-slot vs 2-slot state-count invariance (`oneLegacy` = `twoLegacy`, `oneIr` = `twoIr`).
3. Exact 4-byte Solidity selector preservation across `functionSignature`,
   `ModelResponders.externalDispatchTable`, `Denote.buildSelfDelegateHandler`, and
   compiled Yul (`CompilationModel.compile` -> `Compiler.emitYulSpilled`).
4. Backward-compatible non-overloaded names (`increment`) alongside disambiguated
   typed Lean accessors (`compute__uint256`, `compute__uint256_uint256`, `ledger__address`,
   `ledger__0`), and universal proof obligations over overloaded entry points.
5. Located fail-closed rejections: ambiguous bare `function credit`, duplicate
   `function credit(address, uint256)` listed twice, and whole-contract `receive()`.
-/
namespace SolidityImportSmoke.OverloadedRootsChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.ByteExternalCall
open Compiler.CompilationModel.SolidityImport
open Verity.Core

solidity_profile legacyProfile where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile irProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

-- 1. Whole-contract import of #3052's minimal reproduction under legacy and via-IR.
solidity_import exampleLegacy from "Contracts/SolidityImportSmoke" entry "OverloadedRootsRejections.sol"
  using legacyProfile
  contract OverloadExample

solidity_import exampleIr from "Contracts/SolidityImportSmoke" entry "OverloadedRootsRejections.sol"
  using irProfile
  contract OverloadExample

#guard exampleLegacy.report.roots ==
  ["balances", "credit(address,uint256)", "credit(address,uint256,uint256)"]
#guard exampleIr.report.roots ==
  ["balances", "credit(address,uint256)", "credit(address,uint256,uint256)"]
#guard exampleLegacy.model.functions.map functionSignature ==
  ["balances(address)", "credit(address,uint256)", "credit(address,uint256,uint256)"]
#guard exampleIr.model.functions.map functionSignature ==
  ["balances(address)", "credit(address,uint256)", "credit(address,uint256,uint256)"]
-- Overloaded `credit` roots carry distinct canonical signatures and selectors, so whole-contract
-- import certifies the dispatch surface and `SequenceRunner.certifiedSourceDispatch` accepts it.
#guard exampleLegacy.report.certifiedDispatch.isSome
#guard exampleIr.report.certifiedDispatch.isSome
#guard (match exampleLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch exampleLegacy.model cert).isOk
        | none => false)
#guard (match exampleIr.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch exampleIr.model cert).isOk
        | none => false)

-- Non-overloaded `balances` keeps its exact bare Lean accessor name!
example := @exampleIr.balances
example := @exampleIr.credit__address_uint256
example := @exampleIr.credit__address_uint256_uint256

-- 2. Whole-contract import of `OverloadedRootsOneSlot` (inheritance + override + tuple + bytes).
solidity_import wholeOneLegacy from "Contracts/SolidityImportSmoke" entry "OverloadedRootsOneSlot.sol"
  using legacyProfile
  contract OverloadedRootsOneSlot

solidity_import wholeOneIr from "Contracts/SolidityImportSmoke" entry "OverloadedRootsOneSlot.sol"
  using irProfile
  contract OverloadedRootsOneSlot

-- Only the C3-resolved overriding leaf `OverloadedRootsOneSlot.compute(uint256)` is imported
-- alongside inherited `OverloadedRootsOneSlotBase.compute(uint256,uint256)` and `ledger()`.
#guard wholeOneIr.model.functions.map functionSignature ==
  [ "ledger(address)"
  , "credit(address,uint256)"
  , "credit(address,uint256,uint256)"
  , "safeTransferFrom(address,address,uint256,bytes)"
  , "safeTransferFrom(address,address,uint256)"
  , "applyRecord((uint256,address))"
  , "applyRecord((uint256,address),uint256)"
  , "applyRecord(uint256)"
  , "compute(uint256)"
  , "compute(uint256,uint256)"
  , "ledger()" ]
#guard wholeOneLegacy.model.functions.map functionSignature ==
  wholeOneIr.model.functions.map functionSignature
-- Tuple and inherited overloads all have canonical model signatures and distinct selectors,
-- so whole-contract import certifies the full 11-entrypoint surface.
#guard wholeOneIr.report.certifiedDispatch.isSome
#guard wholeOneLegacy.report.certifiedDispatch.isSome
#guard (match wholeOneIr.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeOneIr.model cert).isOk
        | none => false)
#guard (match wholeOneLegacy.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeOneLegacy.model cert).isOk
        | none => false)

-- 3. Explicit signature-qualified imports (including canonical tuple syntax `(uint256, address)`)
--    on the 1-slot / 2-slot state-count-invariance pair under legacy and via-IR.
solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "OverloadedRootsOneSlot.sol"
  using legacyProfile
  contract OverloadedRootsOneSlot
  function ledger(address)
  function ledger()
  function credit(address, uint256)
  function credit(address, uint256, uint256)
  function safeTransferFrom(address, address, uint256, bytes)
  function safeTransferFrom(address, address, uint256)
  function applyRecord((uint256, address))
  function applyRecord(Record, uint256)
  function applyRecord(uint256)
  function compute(uint256)
  function compute(uint256, uint256)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "OverloadedRootsTwoSlots.sol"
  using legacyProfile
  contract OverloadedRootsTwoSlots
  function ledger(address)
  function ledger()
  function credit(address, uint256)
  function credit(address, uint256, uint256)
  function safeTransferFrom(address, address, uint256, bytes)
  function safeTransferFrom(address, address, uint256)
  function applyRecord((uint256, address))
  function applyRecord(Record, uint256)
  function applyRecord(uint256)
  function compute(uint256)
  function compute(uint256, uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "OverloadedRootsOneSlot.sol"
  using irProfile
  contract OverloadedRootsOneSlot
  function ledger(address)
  function ledger()
  function credit(address, uint256)
  function credit(address, uint256, uint256)
  function safeTransferFrom(address, address, uint256, bytes)
  function safeTransferFrom(address, address, uint256)
  function applyRecord((uint256, address))
  function applyRecord(Record, uint256)
  function applyRecord(uint256)
  function compute(uint256)
  function compute(uint256, uint256)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "OverloadedRootsTwoSlots.sol"
  using irProfile
  contract OverloadedRootsTwoSlots
  function ledger(address)
  function ledger()
  function credit(address, uint256)
  function credit(address, uint256, uint256)
  function safeTransferFrom(address, address, uint256, bytes)
  function safeTransferFrom(address, address, uint256)
  function applyRecord((uint256, address))
  function applyRecord(Record, uint256)
  function applyRecord(uint256)
  function compute(uint256)
  function compute(uint256, uint256)

private def bodyBySig (model : CompilationModel) (sig : String) : String :=
  match model.functions.find? (fun fn => functionSignature fn == sig) with
  | some f => (repr f.body).pretty 100000
  | none => ""

private def sameBody (one two : CompilationModel) (sig : String) : Bool :=
  bodyBySig one sig != "" && bodyBySig one sig == bodyBySig two sig

private def expectedOverloadSigs : List String :=
  [ "ledger(address)"
  , "ledger()"
  , "credit(address,uint256)"
  , "credit(address,uint256,uint256)"
  , "safeTransferFrom(address,address,uint256,bytes)"
  , "safeTransferFrom(address,address,uint256)"
  , "applyRecord((uint256,address))"
  , "applyRecord((uint256,address),uint256)"
  , "applyRecord(uint256)"
  , "compute(uint256)"
  , "compute(uint256,uint256)" ]

-- State-count invariance: every overload body is identical between 1-slot and 2-slot contracts.
#guard expectedOverloadSigs.all (sameBody oneLegacy.model twoLegacy.model)
#guard expectedOverloadSigs.all (sameBody oneIr.model twoIr.model)

-- Bare `function increment` works when `increment` is NOT overloaded, and keeps its bare name.
solidity_import bareUnique from "Contracts/SolidityImportSmoke" entry "OverloadedRootsRejections.sol"
  using irProfile
  contract FallbackWholeContractRejection
  function increment

#guard bareUnique.report.roots == ["increment"]
#guard bareUnique.model.functions.map (·.name) == ["increment"]
example := @bareUnique.increment

-- 4. Independent 4-byte Solidity selector verification across ModelResponders,
--    Denote.buildSelfDelegateHandler, and compiled Yul (`CompilationModel.compile` -> `emitYulSpilled`).
private def expectedSelectorPairs : List (Nat × String) :=
  [ (0xfbfa941f, "ledger(address)")
  , (0x56397c35, "ledger()")
  , (0xef6506db, "credit(address,uint256)")
  , (0xddb1bdc8, "credit(address,uint256,uint256)")
  , (0xb88d4fde, "safeTransferFrom(address,address,uint256,bytes)")
  , (0x42842e0e, "safeTransferFrom(address,address,uint256)")
  , (0xc38083f6, "applyRecord((uint256,address))")
  , (0xea253ddd, "applyRecord((uint256,address),uint256)")
  , (0x3498be32, "applyRecord(uint256)")
  , (0x5ed86d5c, "compute(uint256)")
  , (0x7a85644b, "compute(uint256,uint256)") ]

#guard (ModelResponders.externalDispatchTable oneIr.model).map
  (fun (sel, fn) => (sel, functionSignature fn)) == expectedSelectorPairs
#guard (ModelResponders.externalDispatchTable oneLegacy.model).map
  (fun (sel, fn) => (sel, functionSignature fn)) == expectedSelectorPairs

-- Compiled Yul (`compile` -> `emitYulSpilled`) emits every exact 4-byte selector case.
private def compiledYulChecks (model : CompilationModel) : Bool :=
  let selectors := expectedSelectorPairs.map Prod.fst
  match Compiler.CompilationModel.compile model selectors .osaka with
  | .error _ => false
  | .ok ir =>
      let rendered := Compiler.Yul.render (Compiler.emitYulSpilled ir)
      selectors.all fun sel =>
        let hexSel := Compiler.Hex.natToHex sel
        (rendered.splitOn s!"case {hexSel}").length == 2 ||
          (rendered.splitOn s!"case {sel}").length == 2

#guard compiledYulChecks oneIr.model
#guard compiledYulChecks oneLegacy.model

-- Denote behavioral checks: internal overload-to-overload call (`credit` 3-arg -> 2-arg),
-- ERC-721 3-arg `safeTransferFrom` -> 4-arg `""`, tuple `(uint256,address)` decoding,
-- overridden `compute(uint256)` (`(x + 1) + 10 * x`) vs inherited `compute(uint256,uint256)` (`3 * x + y`),
-- and `Denote.buildSelfDelegateHandler` dispatching overloaded selectors in place.
private def sel4Bytes (sel : Nat) : List UInt8 :=
  [ UInt8.ofNat ((sel >>> 24) % 256)
  , UInt8.ofNat ((sel >>> 16) % 256)
  , UInt8.ofNat ((sel >>> 8) % 256)
  , UInt8.ofNat (sel % 256) ]

private def callBySelector (handler : SelfDelegateHandler) (sel : Nat)
    (args : List Nat) (world : Verity.ContractState) :
    Option (Bool × Verity.ContractState × List UInt8) :=
  match handler (sel4Bytes sel ++ args.flatMap wordBytes) world with
  | Except.ok (ok, postW, ret, _) => some (ok, postW, ret)
  | Except.error _ => none

private def userA : Nat := 0x1111
private def userB : Nat := 0x2222

private def checkOverloadExecution (model : CompilationModel) : Bool := Id.run do
  let handler := buildSelfDelegateHandler Differential.oracle model
    (ModelResponders.externalDispatchTable model) false (fun _ => 0) {} 4
  -- 1. `credit(userA, 100)` then `credit(userA, 40, 15)` (calls 2-arg internally -> 155)
  let some (true, w1, []) := callBySelector handler 0xef6506db [userA, 100] Verity.defaultState
    | return false
  let some (true, w2, []) := callBySelector handler 0xddb1bdc8 [userA, 40, 15] w1
    | return false
  let some (true, _, balA) := callBySelector handler 0xfbfa941f [userA] w2 | return false
  let some (true, _, constLedger) := callBySelector handler 0x56397c35 [] w2 | return false
  unless balA == wordBytes 155 && constLedger == wordBytes 42 do return false
  -- 2. `safeTransferFrom` 3-arg (adds 0 payload len), insufficient-balance revert, and 4-arg `bytes`
  let some (true, w3, retT3) := callBySelector handler 0x42842e0e [userA, userB, 55] w2
    | return false
  unless retT3 == wordBytes 55 do return false
  let some (false, _, _) := callBySelector handler 0x42842e0e [userA, userB, 9999] w3
    | return false
  let some (true, w4, retT4) := callBySelector handler 0xb88d4fde
      [userA, userB, 20, 128, 3, 0x616263 * 2 ^ 232] w3 | return false
  unless retT4 == wordBytes 78 do return false
  -- 3. Struct/tuple `(uint256,address)` overloads vs scalar `applyRecord(uint256)`
  let some (true, w5, retRec1) := callBySelector handler 0xc38083f6 [7, userB] w4
    | return false
  unless retRec1 == wordBytes 85 do return false
  let some (true, w6, retRec2) := callBySelector handler 0xea253ddd [5, userB, 4] w5
    | return false
  unless retRec2 == wordBytes 105 do return false
  let some (true, _, retFlat) := callBySelector handler 0x3498be32 [11] w6
    | return false
  unless retFlat == wordBytes 20 do return false
  -- 4. Inherited vs overridden `compute`
  let some (true, _, retC1) := callBySelector handler 0x5ed86d5c [6] w6 | return false
  let some (true, _, retC2) := callBySelector handler 0x7a85644b [6, 5] w6 | return false
  unless retC1 == wordBytes 67 && retC2 == wordBytes 23 do return false
  -- 5. Confirm final `ledger(userA)` = 80 (`155 - 55 - 20`) and `ledger(userB)` = 105 (`55 + 23 + 7 + 20`)
  let some (true, _, endA) := callBySelector handler 0xfbfa941f [userA] w6 | return false
  let some (true, _, endB) := callBySelector handler 0xfbfa941f [userB] w6 | return false
  return endA == wordBytes 80 && endB == wordBytes 105

#guard checkOverloadExecution oneIr.model
#guard checkOverloadExecution oneLegacy.model

-- Disambiguated typed Lean accessors resolve each overload distinctly.
#guard oneIr.ledger__0 Differential.oracle Verity.defaultState == some (Uint256.ofNat 42)
#guard oneIr.compute__uint256 Differential.oracle Verity.defaultState (Uint256.ofNat 6) ==
  some (Uint256.ofNat 67)
#guard oneIr.compute__uint256_uint256 Differential.oracle Verity.defaultState
  (Uint256.ofNat 6) (Uint256.ofNat 5) == some (Uint256.ofNat 23)
-- Ambiguous bare name in `runFunction` fails closed (`none`) rather than picking the first overload.
#guard runFunction Differential.oracle oneIr.model "compute" Verity.defaultState [("x", 6)] == none

-- Universal theorems over the disambiguated `ledger()` overload accessor (independent of oracle & world).
private def legacyLedger0Body : List Stmt :=
  match oneLegacy.model.functions with
  | _ :: fn :: _ => fn.body
  | _ => []

private theorem oneLegacy_ledger0_body :
    functionBody oneLegacy.model "ledger()" = legacyLedger0Body := by
  have hc : ("ledger()".contains '(') = true := by simp
  simp only [functionBody, hc, ↓reduceIte, legacyLedger0Body]
  unfold functionBody.goSig
  have h0 : functionSignature (oneLegacy.model.functions[0]'(by decide)) ≠ "ledger()" := by decide
  have h1 : functionSignature (oneLegacy.model.functions[1]'(by decide)) = "ledger()" := by decide
  exact (ite_eq_right h0).trans (ite_eq_left h1)

theorem ledger_const_overload_legacy_spec (oracle : DenoteOracle) (world : Verity.ContractState) :
    oneLegacy.ledger__0 oracle world = some (Uint256.ofNat 42) := by
  unfold oneLegacy.ledger__0 runFunction
  rw [oneLegacy_ledger0_body]
  rfl

private def irLedger0Body : List Stmt :=
  match oneIr.model.functions with
  | _ :: fn :: _ => fn.body
  | _ => []

private theorem oneIr_ledger0_body :
    functionBody oneIr.model "ledger()" = irLedger0Body := by
  have hc : ("ledger()".contains '(') = true := by simp
  simp only [functionBody, hc, ↓reduceIte, irLedger0Body]
  unfold functionBody.goSig
  have h0 : functionSignature (oneIr.model.functions[0]'(by decide)) ≠ "ledger()" := by decide
  have h1 : functionSignature (oneIr.model.functions[1]'(by decide)) = "ledger()" := by decide
  exact (ite_eq_right h0).trans (ite_eq_left h1)

theorem ledger_const_overload_ir_spec (oracle : DenoteOracle) (world : Verity.ContractState) :
    oneIr.ledger__0 oracle world = some (Uint256.ofNat 42) := by
  unfold oneIr.ledger__0 runFunction
  rw [oneIr_ledger0_body]
  rfl

-- 5. Located fail-closed rejection controls.

/--
error: OverloadedRootsRejections.sol:9:5: FunctionDefinition: [solidity-import:unsupported] ambiguous function OverloadExample.credit; qualify the parameter types: #[credit(address, uint256), credit(address, uint256, uint256)]
closure:
function credit(address to, uint256 amount) public {
        balances[to] += amount;
    }
-/
#guard_msgs (whitespace := lax) in
solidity_import rejectAmbiguousBare from "Contracts/SolidityImportSmoke"
  entry "OverloadedRootsRejections.sol"
  using irProfile
  contract OverloadExample
  function credit

/--
error: OverloadedRootsRejections.sol:9:5: FunctionDefinition: [solidity-import:unsupported] function OverloadExample.credit(address, uint256) is imported twice
closure:
function credit(address to, uint256 amount) public {
        balances[to] += amount;
    }
-/
#guard_msgs (whitespace := lax) in
solidity_import rejectDuplicateOverload from "Contracts/SolidityImportSmoke"
  entry "OverloadedRootsRejections.sol"
  using irProfile
  contract OverloadExample
  function credit(address, uint256)
  function credit(address, uint256, uint256)
  function credit(address, uint256)

/--
error: OverloadedRootsRejections.sol:25:5: FunctionDefinition: [solidity-import:unsupported] whole-contract import of FallbackWholeContractRejection does not support receive entrypoints; list imported functions explicitly
closure:
receive() external payable {}
-/
#guard_msgs (whitespace := lax) in
solidity_import rejectReceiveWholeContract from "Contracts/SolidityImportSmoke"
  entry "OverloadedRootsRejections.sol"
  using irProfile
  contract FallbackWholeContractRejection

end SolidityImportSmoke.OverloadedRootsChecks
