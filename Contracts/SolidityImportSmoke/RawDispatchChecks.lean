import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.SolidityImport.TransactionAccess
import Compiler.SolidityImport.SequenceRunner
import Verity.Core.Model.DenoteRawDispatch
import Compiler.CompilationModel

/-! Kernel checks for the raw transaction entry: selection by physical bytes, decoding by the
physical ABI head, and execution on the payload's own frame.

The three routes of `RawDispatch.sol` are distinguishable by bytes alone — an ordinary selector with
a complete word, an ordinary selector with an incomplete head, and a fallback reached from a short
prefix — and `FallbackRoot.sol`'s payable fallback returns the payload's length and first four bytes.
-/

namespace SolidityImportSmoke.RawDispatchChecks

open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.CompilationModel.SolidityImport

solidity_import whole from "Contracts/SolidityImportSmoke" entry "RawDispatch.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RawDispatch

solidity_import wholeFallback from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot

-- A complete tuple parameter: solc's ABI says `tuple`, its method-ID map keys the canonical
-- `rootWrite((uint256,uint256))`, and the model's own signature is canonical too.
solidity_import wholeStruct from "Contracts/SolidityImportSmoke" entry "RootMutableSlice.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootMutableSlice

-- A genuine fallback-only contract: an empty ABI method-ID map and one payable fallback.
solidity_import wholeFallbackOnly from "Contracts/SolidityImportSmoke" entry "FallbackOnly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackOnly

-- A stateful contract with a payable ordinary entrypoint (`deposit`) beside a view one
-- (`counterValue`): whole-contract import certifies `deposit` as payable and `counterValue` as
-- nonpayable, matching solc's ABI.
solidity_import payableOrdinary from "Contracts/SolidityImportSmoke" entry "PayableOrdinaryDeposit.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableOrdinaryDeposit

private def model : CompilationModel := whole.model
private def fallbackModel : CompilationModel := wholeFallback.model

private def selectorOf (fn : FunctionSpec) : Nat :=
  (KeccakEngine.keccak256_selector (functionSignature fn)).toNat

/-- The dispatch surface, built the way a driver must build it: ordinary entries keyed by their real
selectors, and the fallback selected by declaration kind. -/
private def tableOf (m : CompilationModel) : SourceDispatch :=
  { entries := (m.functions.filter fun fn =>
        !fn.isInternal && fn.name != "fallback").map (fun fn => (selectorOf fn, fn))
    fallback := m.functions.find? (fun fn => fn.name == "fallback") }

private def table : SourceDispatch := tableOf model
private def fallbackTable : SourceDispatch := tableOf fallbackModel

private def selOf (name : String) : Nat :=
  match model.functions.find? (·.name == name) with
  | some fn => selectorOf fn
  | none => 0

private def selNamed : Nat := selOf "named"
private def selEdge : Nat := selOf "edge1169"

private def bytes4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2^24 % 256), UInt8.ofNat (n / 2^16 % 256),
   UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)]

private def word (n : Nat) : List UInt8 := Denote.wordBytes n

private def routes (d : SourceDispatch) (b : List UInt8) : String :=
  match d.selectRaw b with
  | .ok (.ordinary _ fn) => "ordinary:" ++ fn.name
  | .ok (.fallback _) => "fallback"
  | .error _ => "reject"

-- Selection is by bytes: four or more bytes own an ordinary match, anything shorter can only fall
-- back, and an unmatched selector falls back too.
#guard routes table [] == "fallback"
#guard routes table [0x80] == "fallback"
#guard routes table (bytes4 selNamed) == "ordinary:named"
#guard routes table (bytes4 selEdge) == "ordinary:edge1169"
#guard routes table (bytes4 selNamed ++ word 7) == "ordinary:named"
#guard routes table (bytes4 selNamed ++ word 7 ++ [0xab]) == "ordinary:named"
#guard routes table (bytes4 selNamed ++ List.replicate 31 0) == "ordinary:named"

-- A contract with no fallback rejects a short payload and an unknown selector.
#guard routes { table with fallback := none } [] == "reject"
#guard routes { table with fallback := none } [0x80] == "reject"
#guard routes { table with fallback := none } [0xde, 0xad, 0xbe, 0xef] == "reject"

-- The physical head: a complete word binds, a 31-byte argument does not.
private def namedFn : FunctionSpec :=
  (model.functions.find? (·.name == "named")).getD
    { name := "named", params := [], returnType := none, body := [] }

#guard (bindRaw selNamed namedFn (bytes4 selNamed ++ word 7)).isSome
#guard (bindRaw selNamed namedFn (bytes4 selNamed ++ List.replicate 31 0)).isNone
#guard (bindRaw selNamed namedFn (bytes4 selNamed)).isNone
#guard (bindRaw selNamed namedFn (bytes4 selNamed ++ word 7 ++ [0xab])).isSome

-- Execution: the ordinary route returns its argument exactly; an incomplete head reverts `0x` and
-- never reaches the fallback body.
private def tx : DenoteTransaction := { sender := 1, functionSelector := 0, args := [] }

private def runRaw (m : CompilationModel) (d : SourceDispatch) (b : List UInt8)
    (value : Nat := 0) : Option DenoteResult :=
  (denoteRaw SolidityImport.Differential.oracle m d b { tx with msgValue := value }
    Verity.defaultState).toOption

private def runNamed (b : List UInt8) (value : Nat := 0) : Option DenoteResult :=
  runRaw model table b value

-- A complete word binds and the ordinary body returns it; a 31-byte argument and a bare selector do
-- not decode, and revert with exactly `0x` instead of reaching the fallback body.
#guard (runNamed (bytes4 selNamed ++ word 7)).map (·.returnWords) == some [7]
#guard (runNamed (bytes4 selNamed ++ word 7 ++ [0xab])).map (·.returnWords) == some [7]
#guard (runNamed (bytes4 selNamed ++ List.replicate 31 0)).map (·.success) == some false
#guard (runNamed (bytes4 selNamed ++ List.replicate 31 0)).map (·.revertData) == some (some [])
#guard (runNamed (bytes4 selNamed)).map (·.success) == some false
#guard (runNamed (bytes4 selNamed)).map (·.revertData) == some (some [])
#guard (runNamed (bytes4 selEdge)).map (·.returnWords) == some [9]

-- A nonzero value is refused by a non-payable entrypoint before binding or execution, and accepted
-- by the payable fallback.
#guard (runNamed (bytes4 selNamed ++ word 7) 1).map (·.success) == some false
#guard (runNamed (bytes4 selNamed ++ word 7) 1).map (·.revertData) == some (some [])
#guard (runNamed [0x80] 1).map (·.success) == some true
#guard (runRaw fallbackModel fallbackTable [0x80] 1).map (·.returnData)
  == some (some (word 1 ++ word 0x80000000))

-- The fallback route reads the payload's own bytes: `calldataload(1)` sees byte one.
-- `calldataload(1)` of `aabbccddab` is `bbccddab` left-aligned in its word.
#guard (runNamed [0xaa, 0xbb, 0xcc, 0xdd, 0xab]).map (·.returnData)
  == some (some (word (0xbbccddab * 2 ^ 224)))

-- `FallbackRoot`'s payable fallback returns `W(calldatasize()) ‖ W(first four bytes)`.
private def runFallback (b : List UInt8) : Option (List UInt8) :=
  (runRaw fallbackModel fallbackTable b).bind (·.returnData)

#guard runFallback [] == some (word 0 ++ word 0)
#guard runFallback [0x80] == some (word 1 ++ word 0x80000000)
#guard runFallback [0x80, 0x81] == some (word 2 ++ word 0x80810000)
#guard runFallback [0x80, 0x81, 0x2f] == some (word 3 ++ word 0x80812f00)
#guard runFallback [0xaa, 0xbb, 0xcc, 0xdd] == some (word 4 ++ word 0xaabbccdd)
#guard runFallback [0xaa, 0xbb, 0xcc, 0xdd, 0xab] == some (word 5 ++ word 0xaabbccdd)

-- The frame the raw entry installs reports the payload's own length and carries no word view.
#guard (rawFrame Verity.defaultState [] 0 [0x80, 0x81] model.errors (fun _ => 0) {}).world.calldataSize
  == Verity.Core.Uint256.ofNat 2
#guard (rawFrame Verity.defaultState [] 0 [0x80] model.errors (fun _ => 0) {}).selector == 0

-- A partial import cannot claim the contract's dispatch table, and a tampered table is refused.
solidity_import partialImport from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot
  function fallback

#guard partialImport.report.certifiedDispatch.isNone

-- Raw execution against that partial model refuses at setup: without a certificate the runner
-- never rebuilds a dispatch table from `model.functions`, even though the import has a fallback
-- entry that an empty payload would otherwise select.
private def partialRaw : Except String Lean.Json :=
  SequenceRunner.execute partialImport.model SolidityImport.Differential.oracle
    (Lean.Json.mkObj [
      ("account", Lean.Json.str "1"), ("storage", Lean.Json.arr #[]),
      ("transactions", Lean.Json.arr #[Lean.Json.mkObj [
        ("id", Lean.Json.str "partial"), ("sender", Lean.Json.str "2"),
        ("target", Lean.Json.str "1"), ("value", Lean.Json.str "0"),
        ("timestamp", Lean.Json.str "0"), ("blockNumber", Lean.Json.str "1"),
        ("observe", Lean.Json.arr #[]), ("raw", Lean.Json.bool true),
        ("data", Lean.Json.str "0x")]])])
    (certifiedDispatch := partialImport.report.certifiedDispatch)

private def setupError : Except String Lean.Json → Option String
  | .error reason => some reason
  | .ok _ => none

#guard setupError partialRaw == some "raw mode requires a certified dispatch surface"

-- A whole-contract import carries the certified dispatch surface; the fallback-only one has no
-- ordinary entrypoints and a payable fallback.
#guard whole.report.certifiedDispatch.isSome
#guard whole.report.certifiedDispatch.map (·.ordinary.length) == some 2
#guard whole.report.certifiedDispatch.map (·.fallbackPayable) == some (some true)
#guard wholeFallback.report.certifiedDispatch.map (·.ordinary.length) == some 1
#guard wholeFallback.report.certifiedDispatch.map (·.fallbackPayable) == some (some true)

-- A genuine fallback-only whole-contract import certifies an empty ordinary surface with a
-- payable fallback, and the certificate resolves against its own model.
#guard wholeFallbackOnly.report.certifiedDispatch
  == some { ordinary := [], fallbackPayable := some true }
#guard (match wholeFallbackOnly.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeFallbackOnly.model cert).isOk
        | none => false)

-- A payable ordinary entrypoint certifies with matching `isPayable` flags: solc reports
-- `deposit()` payable and `counterValue()` view/nonpayable, and the model records both identically.
#guard payableOrdinary.report.certifiedDispatch.isSome
#guard payableOrdinary.model.functions.map (fun fn => (fn.name, fn.isPayable)) ==
  [("deposit", true), ("counterValue", false)]
#guard (match payableOrdinary.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch payableOrdinary.model cert).isOk
        | none => false)

-- A certificate that disagrees with the model's `isPayable` flag is refused.
#guard (match payableOrdinary.report.certifiedDispatch with
        | some cert =>
            let tampered :=
              { cert with ordinary := cert.ordinary.map fun entry =>
                  if entry.name == "deposit" then { entry with isPayable := false } else entry }
            !(SequenceRunner.certifiedSourceDispatch payableOrdinary.model tampered).isOk
        | none => false)

private def hex4 (n : Nat) : String :=
  "0x" ++ String.ofList ((bytes4 n).flatMap fun b =>
    [Compiler.Hex.hexDigit (b.toNat / 16), Compiler.Hex.hexDigit (b.toNat % 16)])

private def payableSel (name : String) : Nat :=
  match payableOrdinary.model.functions.find? (·.name == name) with
  | some fn => selectorOf fn
  | none => 0

-- Raw execution against `payableOrdinary` credits `msg.value` on `deposit()`, reverts `0x` on an
-- unknown selector or nonzero value sent to nonpayable `counterValue()`, and reads back `7`.
private def payableRawRows : Option (List (String × String)) :=
  let res := SequenceRunner.execute payableOrdinary.model SolidityImport.Differential.oracle
    (Lean.Json.mkObj [
      ("account", Lean.Json.str "1"), ("storage", Lean.Json.arr #[]),
      ("transactions", Lean.Json.arr #[
        Lean.Json.mkObj [
          ("id", Lean.Json.str "deposit"), ("sender", Lean.Json.str "2"),
          ("target", Lean.Json.str "1"), ("value", Lean.Json.str "7"),
          ("timestamp", Lean.Json.str "0"), ("blockNumber", Lean.Json.str "1"),
          ("observe", Lean.Json.arr #[]), ("raw", Lean.Json.bool true),
          ("data", Lean.Json.str (hex4 (payableSel "deposit")))],
        Lean.Json.mkObj [
          ("id", Lean.Json.str "unknown"), ("sender", Lean.Json.str "2"),
          ("target", Lean.Json.str "1"), ("value", Lean.Json.str "5"),
          ("timestamp", Lean.Json.str "0"), ("blockNumber", Lean.Json.str "1"),
          ("observe", Lean.Json.arr #[]), ("raw", Lean.Json.bool true),
          ("data", Lean.Json.str "0x00000000")],
        Lean.Json.mkObj [
          ("id", Lean.Json.str "nonpayable"), ("sender", Lean.Json.str "2"),
          ("target", Lean.Json.str "1"), ("value", Lean.Json.str "5"),
          ("timestamp", Lean.Json.str "0"), ("blockNumber", Lean.Json.str "1"),
          ("observe", Lean.Json.arr #[]), ("raw", Lean.Json.bool true),
          ("data", Lean.Json.str (hex4 (payableSel "counterValue")))],
        Lean.Json.mkObj [
          ("id", Lean.Json.str "read"), ("sender", Lean.Json.str "2"),
          ("target", Lean.Json.str "1"), ("value", Lean.Json.str "0"),
          ("timestamp", Lean.Json.str "0"), ("blockNumber", Lean.Json.str "1"),
          ("observe", Lean.Json.arr #[]), ("raw", Lean.Json.bool true),
          ("data", Lean.Json.str (hex4 (payableSel "counterValue")))]
      ])])
    (certifiedDispatch := payableOrdinary.report.certifiedDispatch)
  match res with
  | .error _ => none
  | .ok rows =>
      (rows.getArr?.toOption.map (·.toList)).bind fun rs =>
        rs.mapM fun r => do
          let status ← (r.getObjValAs? String "status").toOption
          let data ← (r.getObjValAs? String "data").toOption
          pure (status, data)

#guard payableRawRows == some
  [ ("ok", "0x"),
    ("revert", "0x"),
    ("revert", "0x"),
    ("ok", "0x0000000000000000000000000000000000000000000000000000000000000007") ]

-- A non-forwarding payable fallback keeps the incoming value: the raw transaction credits 7 wei to
-- the executing account and the body never spends it.
private def fallbackValueOutcome : Option (Bool × Nat × Nat) :=
  let bytes : List UInt8 := [0x01, 0x02, 0x03, 0x04]
  let world : Verity.ContractState := { Verity.defaultState with selfBalance := 0 }
  let tx : DenoteTransaction :=
    { sender := 2, msgValue := 7, thisAddress := 1, blockTimestamp := 0, blockNumber := 1
      chainId := 0, blobBaseFee := 0, txOrigin := 2, functionSelector := 0, args := [] }
  match denoteRawWithWorld SolidityImport.Differential.oracle fallbackModel
      { entries := [], fallback := fallbackModel.functions.find? (fun fn => fn.name == "fallback") }
      bytes tx world with
  | .ok (result, finalWorld) =>
      some (result.success, finalWorld.selfBalance.val,
        (finalWorld.accountWorld finalWorld.thisAddress).balance.val)
  | .error _ => none

#guard fallbackValueOutcome == some (true, 7, 7)

-- The complete tuple surface is certified one entry per ABI method, in model order, and resolves
-- against the model: a canonical tuple signature is eligible, not a blanket `none`.
#guard wholeStruct.report.certifiedDispatch.map (·.ordinary.length) == some 4
#guard wholeStruct.report.certifiedDispatch.map (·.fallbackPayable) == some none
#guard wholeStruct.report.certifiedDispatch.map
  (fun cert => cert.ordinary.map (fun entry => entry.name))
  == some ["rootWrite", "rootWriteB", "rootRead", "read"]
#guard (match wholeStruct.report.certifiedDispatch with
        | some cert => (SequenceRunner.certifiedSourceDispatch wholeStruct.model cert).isOk
        | none => false)

-- A tampered certified table is refused: a wrong selector, a missing entrypoint and a fallback
-- claim that the model does not support all fail closed.
private def tamperedRefused (cert : CertifiedDispatch) : Bool :=
  (SequenceRunner.certifiedSourceDispatch model cert).isOk == false

#guard tamperedRefused { ordinary := [{ name := "named", selector := 0, isPayable := false }],
                         fallbackPayable := none }
#guard tamperedRefused { ordinary := [], fallbackPayable := some true }
#guard tamperedRefused { ordinary := [{ name := "named", selector := selNamed, isPayable := false },
                                      { name := "edge1169", selector := selEdge, isPayable := false }],
                         fallbackPayable := none }
#guard (SequenceRunner.certifiedSourceDispatch model
  { ordinary := [{ name := "named", selector := selNamed, isPayable := false },
                 { name := "edge1169", selector := selEdge, isPayable := false }],
    fallbackPayable := some true }).isOk
-- A tampered payability flag is refused too: `named` is nonpayable in the model, so a certificate
-- that claims otherwise must not resolve.
#guard tamperedRefused { ordinary := [{ name := "named", selector := selNamed, isPayable := true },
                                      { name := "edge1169", selector := selEdge, isPayable := false }],
                         fallbackPayable := some true }

-- The physical `calldatacopy` on a raw frame: `Stmt.calldatacopy` copies the payload's own bytes,
-- zero-filling past EOF, and `SolidityReturnRawMemory` returns exactly the copied window.
private def calldataCopyReturn (src : Nat) (bytes : List UInt8) : Option (List UInt8) :=
  let state := rawFrame Verity.defaultState [] 0 bytes model.errors (fun _ => 0) {}
  match execStmtList SolidityImport.Differential.oracle (effectiveFields model) state
      [ .calldatacopy (.literal 0) (.literal src) (.literal 32)
      , .ecm Compiler.ECM.SolidityReturnRawMemory.module [.literal 0, .literal 32] ] with
  | .stop st => st.observedReturnBytes
  | _ => none

-- Bytes 1-3 of `aabbccddab`, then byte 4, then EOF: the copy reads the payload and zero-fills.
#guard calldataCopyReturn 1 [0xaa, 0xbb, 0xcc, 0xdd, 0xab]
  == some ([0xbb, 0xcc, 0xdd, 0xab] ++ List.replicate 28 0)
#guard calldataCopyReturn 3 [0xaa, 0xbb, 0xcc, 0xdd, 0xab]
  == some ([0xdd, 0xab] ++ List.replicate 30 0)
#guard calldataCopyReturn 4 [0xaa, 0xbb, 0xcc, 0xdd, 0xab]
  == some ([0xab] ++ List.replicate 31 0)
#guard calldataCopyReturn 1 [0xaa, 0xbb, 0xcc, 0xdd]
  == some ([0xbb, 0xcc, 0xdd] ++ List.replicate 29 0)
#guard calldataCopyReturn 0 []
  == some (List.replicate 32 0)

-- A raw frame has no internal-call handler, so a body with an internal call is a setup error even
-- when the model declares no internal function. It must never plan or run as a Solidity revert.
private def rawBodyRefused (body : List Stmt) : Bool :=
  let fn : FunctionSpec := { name := "fallback", params := [], returnType := none, body }
  let spec : CompilationModel :=
    { name := "UnresolvedCall", fields := [], «constructor» := none, functions := [fn] }
  let table : SourceDispatch := { entries := [], fallback := some fn }
  !spec.functions.any (·.isInternal) &&
    !(executeRaw spec fn [] 0).isOk &&
    !(planRaw SolidityImport.Differential.oracle spec table [] tx Verity.defaultState).isOk &&
    !(denoteRaw SolidityImport.Differential.oracle spec table [] tx Verity.defaultState).isOk

#guard !rawBodyRefused [.stop]
#guard !rawBodyRefused [.ite (.literal 1) [.stop] [.revertEmpty]]
#guard rawBodyRefused [.internalCall "missing" []]
#guard rawBodyRefused [.internalCallAssign ["x"] "missing" []]
#guard rawBodyRefused [.letVar "x" (.add (.literal 1) (.internalCall "missing" [])), .stop]
#guard rawBodyRefused [.ite (.literal 1) [.stop] [.internalCall "missing" []]]
#guard rawBodyRefused [.forEach "i" (.literal 1) [.internalCallAssign ["x"] "missing" []]]
#guard rawBodyRefused [.forEachSetBit "i" (.literal 1) [.internalCall "missing" []]]
#guard rawBodyRefused [.forEachWhile "i" (.literal 1) (.literal 1) [.internalCall "missing" []]]
#guard rawBodyRefused [.forEachWhile "i" (.literal 1) (.internalCall "missing" []) [], .stop]
#guard rawBodyRefused [.unsafeBlock "nested" [.internalCall "missing" []]]

-- The traced route must run the same frame: the tracer is what the runner compares against.
private def tracedFallback (b : List UInt8) : Except String TracedFrameResult :=
  match planRaw SolidityImport.Differential.oracle model table b tx Verity.defaultState with
  | .error reason => .error reason
  | .ok (.revert _) => .error "revert plan"
  | .ok (.execute fn bindings selector) =>
      let state := rawFrame (withTransactionContext Verity.defaultState tx) bindings selector b
        model.errors (fun _ => 0) {}
      executeTracedBodyFrom SolidityImport.Differential.oracle (effectiveFields model) state fn.body
        model.events

-- The tracer runs the same prepared frame the public entry runs.
#guard (tracedFallback [0xaa, 0xbb, 0xcc, 0xdd, 0xab]).toOption.map
  (fun (r : TracedFrameResult) => (r.frame.success, r.frame.data))
  == some (true, word (0xbbccddab * 2 ^ 224))

end SolidityImportSmoke.RawDispatchChecks
