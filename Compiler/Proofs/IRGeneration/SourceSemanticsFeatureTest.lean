import Compiler.Proofs.IRGeneration.SourceSemantics
import Verity.Core.Model.Denote
import Contracts.Smoke.ForEachWhileSmoke

namespace Compiler.Proofs.IRGeneration.SourceSemanticsFeatureTest

open Compiler
open Compiler.CompilationModel
open Compiler.Proofs.IRGeneration

private def storageArraySourceSpec : CompilationModel :=
  { name := "StorageArraySource"
    fields := [{ name := "queue", ty := .dynamicArray .uint256, «slot» := some 7 }]
    constructor := none
    functions :=
      [ { name := "length"
          params := []
          returnType := some .uint256
          body := [Stmt.return (Expr.storageArrayLength "queue")] }
      , { name := "first"
          params := []
          returnType := some .uint256
          body := [Stmt.return (Expr.storageArrayElement "queue" (.literal 0))] }
      , { name := "push"
          params := [{ name := "value", ty := .uint256 }]
          returnType := none
          body := [Stmt.storageArrayPush "queue" (.param "value"), .stop] }
      , { name := "write0"
          params := [{ name := "value", ty := .uint256 }]
          returnType := none
          body := [Stmt.setStorageArrayElement "queue" (.literal 0) (.param "value"), .stop] }
      , { name := "pop"
          params := []
          returnType := none
          body := [Stmt.storageArrayPop "queue", .stop] } ] }

private def storageArrayInitialWorld : Verity.ContractState :=
  Verity.defaultState.writeArray 7 [11, 17]

private def signedScalarSourceSpec : CompilationModel :=
  { name := "SignedScalarSource"
    fields := []
    constructor := none
    functions :=
      [ { name := "echoSigned"
          params := [{ name := "x", ty := .int256 }]
          returnType := none
          returns := [.int256]
          body := [Stmt.return (Expr.param "x")] } ] }

private def emitSourceSpec : CompilationModel :=
  { name := "EmitSource"
    fields := []
    events := [{ name := "Ping", params := [{ name := "value", ty := .uint256, kind := .unindexed }] }]
    constructor := none
    functions :=
      [ { name := "emitPing"
          params := [{ name := "value", ty := .uint256 }]
          returnType := none
          body := [Stmt.emit "Ping" [Expr.param "value"], .stop] } ] }

private def indexedEmitSourceSpec : CompilationModel :=
  { name := "IndexedEmitSource"
    fields := []
    events := [
      { name := "Ping"
        params := [
          { name := "topic", ty := .uint256, kind := .indexed },
          { name := "value", ty := .uint256, kind := .unindexed }
        ] }
    ]
    constructor := none
    functions :=
      [ { name := "emitPing"
          params := [
            { name := "topic", ty := .uint256 },
            { name := "value", ty := .uint256 }
          ]
          returnType := none
          body := [Stmt.emit "Ping" [Expr.param "topic", Expr.param "value"], .stop] } ] }

private def storageWordFields : List Field :=
  [{ name := "root", ty := .uint256, «slot» := some 10 }]

private def storageWordAliasFields : List Field :=
  [{ name := "root", ty := .uint256, «slot» := some 10, aliasSlots := [20] }]

private def storageWordSpec : CompilationModel :=
  { name := "StorageWordSource"
    fields := storageWordFields
    constructor := none
    functions := [] }

private def storageWordState : SourceSemantics.RuntimeState :=
  { world := Verity.defaultState, bindings := [] }

private def helperKeccakOffset : FunctionSpec :=
  { name := "hashOffset"
    params := []
    returnType := some .uint256
    isInternal := true
    body := [Stmt.return (.literal 64)] }

private def helperKeccakSize : FunctionSpec :=
  { name := "hashSize"
    params := []
    returnType := some .uint256
    isInternal := true
    body := [Stmt.return (.literal 32)] }

private def helperKeccakSpec : CompilationModel :=
  { name := "HelperKeccak"
    fields := []
    constructor := none
    functions := [helperKeccakOffset, helperKeccakSize] }

private def helperKeccakWorld : Verity.ContractState :=
  { Verity.defaultState with
    memory := fun offset => if offset = 64 then 0x1234 else 0 }

private def helperKeccakState : SourceSemantics.RuntimeState :=
  { world := helperKeccakWorld, bindings := [] }

private def resultStorageAt? (slot : Nat) : SourceSemantics.StmtResult → Option Nat
  | .continue st => some (st.world.storage slot).val
  | .stop st => some (st.world.storage slot).val
  | .return _ st => some (st.world.storage slot).val
  | .revert _ => none

private def resultStorageAddrAt? (slot : Nat) : SourceSemantics.StmtResult → Option Verity.Address
  | .continue st => some (st.world.storageAddr slot)
  | .stop st => some (st.world.storageAddr slot)
  | .return _ st => some (st.world.storageAddr slot)
  | .revert _ => none

example :
    (sourceContractSemantics simpleStorageSupportedSpecModel [0x2e64cec1]
      { sender := 7, functionSelector := 0x2e64cec1, args := [] }
      Verity.defaultState).success = true := by
  native_decide

example :
    (sourceContractSemantics counterSupportedSpecModel
      [0xa87d942c]
      { sender := 9, functionSelector := 0xa87d942c, args := [] }
      Verity.defaultState).returnValue = some 42 := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x11111111, args := [] }
      storageArrayInitialWorld).returnValue = some 2 := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x22222222, args := [] }
      storageArrayInitialWorld).returnValue = some 11 := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x33333333, args := [23] }
      storageArrayInitialWorld).finalStorage 7 = 3 := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x44444444, args := [29] }
      storageArrayInitialWorld).success = true := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x55555555, args := [] }
      storageArrayInitialWorld).finalStorage 7 = 1 := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x22222222, args := [] }
      Verity.defaultState).success = false := by
  native_decide

example :
    (sourceContractSemantics storageArraySourceSpec
      [0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555]
      { sender := 9, functionSelector := 0x55555555, args := [] }
      Verity.defaultState).success = false := by
  native_decide

example :
    SourceSemantics.decodeSupportedParamWord .int256 (2 ^ 256 - 1) = some (2 ^ 256 - 1) := by
  native_decide

example :
    (sourceContractSemantics signedScalarSourceSpec
      [0xabcdef01]
      { sender := 9, functionSelector := 0xabcdef01, args := [2 ^ 256 - 1] }
      Verity.defaultState).returnValue = some (2 ^ 256 - 1) := by
  native_decide

example :
    (sourceContractSemantics emitSourceSpec
      [0x13572468]
      { sender := 9, functionSelector := 0x13572468, args := [77] }
      Verity.defaultState).success = true := by
  native_decide

example :
    (sourceContractSemantics indexedEmitSourceSpec
      [0x24681357]
      { sender := 9, functionSelector := 0x24681357, args := [11, 22] }
      Verity.defaultState).events =
        SourceSemantics.encodeEvents
          [{ name := "Ping"
             args := [Verity.Core.Uint256.ofNat (22 % Compiler.Constants.evmModulus)]
             indexedArgs := [
               SourceSemantics.eventSignatureTopic
                 { name := "Ping"
                   params := [
                     { name := "topic", ty := .uint256, kind := .indexed },
                     { name := "value", ty := .uint256, kind := .unindexed }
                   ] },
               Verity.Core.Uint256.ofNat (11 % Compiler.Constants.evmModulus)] }] := by
  native_decide

example :
    SourceSemantics.evalExprWithHelpers helperKeccakSpec [] 1 helperKeccakState
      (Expr.keccak256
        (Expr.internalCall "hashOffset" [])
        (Expr.internalCall "hashSize" [])) =
      some (SourceSemantics.keccakMemorySlice helperKeccakWorld.memory 64 32) := by
  native_decide

example :
    resultStorageAt? 12
      (SourceSemantics.execStmtWithEvents storageWordFields [] storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) = some 99 := by
  native_decide

example :
    resultStorageAt? 12
      (SourceSemantics.execStmt storageWordFields storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) = some 99 := by
  native_decide

example :
    resultStorageAddrAt? 12
      (SourceSemantics.execStmt storageWordFields storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) =
        some (Verity.wordToAddress (99 : Verity.Uint256)) := by
  native_decide

example :
    resultStorageAt? 12
      (SourceSemantics.execStmtWithHelpers storageWordSpec storageWordFields 1 storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) = some 99 := by
  native_decide

example :
    resultStorageAt? 10
      (SourceSemantics.execStmt storageWordFields storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) = some 0 := by
  native_decide

example :
    resultStorageAt? 22
      (SourceSemantics.execStmt storageWordAliasFields storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) = some 99 := by
  native_decide

example :
    resultStorageAddrAt? 22
      (SourceSemantics.execStmtWithEvents storageWordAliasFields [] storageWordState
        (Stmt.setStorageWord "root" 2 (.literal 99))) =
        some (Verity.wordToAddress (99 : Verity.Uint256)) := by
  native_decide

/-- Custom-error guards and payloads use the broad call-surface gate. -/
example :
    stmtTouchesUnsupportedCallSurface
      (.requireError (.externalCall "oracle" []) "OracleFailed" []) = true := by
  native_decide

example :
    stmtTouchesUnsupportedCallSurface
      (.requireError (.literal 0) "OracleFailed" [.externalCall "oracle" []]) = true := by
  native_decide

example :
    stmtTouchesUnsupportedCallSurface
      (.revertError "OracleFailed" [.internalCall "helper" []]) = true := by
  native_decide

example :
    stmtTouchesUnsupportedCallSurface
      (.requireError (.literal 0) "CallFree" [.literal 1]) = false := by
  native_decide

/-- In the no-call fragment, EIP-211 makes `revertReturndata` exactly the
empty revert admitted by the generic step proof. -/
example :
    exprTouchesUnsupportedCoreSurface .returndataSize = false := by
  native_decide

example :
    stmtTouchesUnsupportedCallSurface .revertReturndata = false := by
  native_decide

example :
    stmtTouchesUnsupportedLowLevelSurface .revertReturndata = false := by
  native_decide

example :
    stmtTouchesUnsupportedForeignSurface .revertReturndata = false := by
  native_decide

/-- Typed-error guards and payloads remain behind the constructor raw-calldata gate. -/
example :
    stmtTouchesUnsupportedConstructorRawCalldataSurface
      (.requireError .calldatasize "RawCalldata" []) = true := by
  native_decide

example :
    stmtTouchesUnsupportedConstructorRawCalldataSurface
      (.revertError "RawCalldata" [.calldataload (.literal 0)]) = true := by
  native_decide

/-- Helper-aware typed-error expressions are classified as helper-executing. -/
example :
    stmtTouchesExprInternalHelperSurface
      (.requireError (.internalCall "helper" []) "HelperFailed" []) = true := by
  native_decide

example :
    stmtTouchesExprInternalHelperSurface
      (.revertError "HelperFailed" [.internalCall "helper" []]) = true := by
  native_decide

/-- Regression: extcodesize normalises its operand to 160-bit address width.
    `extcodesize(2^160 + 1)` must query address 1, not key `2^160 + 1`. -/
example :
    SourceSemantics.evalExpr [] { world := Verity.defaultState, bindings := [] }
      (.extcodesize (.literal (2 ^ 160 + 1))) =
    some (Verity.defaultState.codeSize 1).val := by
  native_decide

/-- Regression: IR evaluator normalises extcodesize operand to 160 bits. -/
example :
    evalIRCall (IRState.initial 0) "extcodesize" [Compiler.Yul.YulExpr.lit (2 ^ 160 + 1)] =
    some ((IRState.initial 0).codeSize 1) := by
  native_decide

/-- Regression (#2397): the reserved `exp` builtin lane must reduce modulo
    2^256 at every step. A full-domain uint256 exponent (here 2^256 - 1) may
    not materialise `Nat.pow` before reducing, or the evaluator hangs. -/
example :
    SourceSemantics.evalExpr [] { world := Verity.defaultState, bindings := [] }
      (.externalCall builtinExpName [.literal 3, .literal (2 ^ 256 - 1)]) =
    some 77194726158210796949047323339125271902179989777093709359638389338608753093291 := by
  native_decide

/-- Regression (#2397): the modular exponentiation stays faithful to
    `Uint256.pow` on exponents past the 256-bit reduction boundary
    (3 ^ 300 already wraps mod 2^256). -/
example :
    SourceSemantics.evalExpr [] { world := Verity.defaultState, bindings := [] }
      (.externalCall builtinExpName [.literal 3, .literal 300]) =
    some 87572657677406793603303376128395605907379627424338442757698266976936051615345 := by
  native_decide

/-- Regression (#2397): the helper-aware evaluator shares the incremental
    modular exponentiation, so the lane stays executable over its full input
    domain there too. -/
example :
    SourceSemantics.evalExprWithHelpers storageArraySourceSpec [] 1
      { world := Verity.defaultState, bindings := [] }
      (.externalCall builtinExpName [.literal 3, .literal (2 ^ 256 - 1)]) =
    some 77194726158210796949047323339125271902179989777093709359638389338608753093291 := by
  native_decide

/-- Regression (#2397): the denotation evaluates the same lane without an
    oracle round-trip and with the same incremental modular reduction. -/
private def expLaneDenoteOracle : Compiler.CompilationModel.Denote.DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ _ => 0 }

example :
    Compiler.CompilationModel.Denote.evalExpr expLaneDenoteOracle []
      { world := Verity.defaultState, bindings := [] }
      (.externalCall builtinExpName [.literal 3, .literal (2 ^ 256 - 1)]) =
    some 77194726158210796949047323339125271902179989777093709359638389338608753093291 := by
  native_decide

private def oracleSuccess42 : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [42], none, []⟩

private def oracleFail : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨false, [], none, []⟩

private def oracleSuccess99 : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [99], none, []⟩

private def oracleFail0 : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨false, [0], none, []⟩

private def oracleIndexed : Nat → SourceSemantics.ExternalCallOutcome :=
  fun n => if n == 0 then ⟨true, [7], none, []⟩ else ⟨false, [], none, []⟩

private def mkState (bindings : List (String × Nat))
    (oracle : Nat → SourceSemantics.ExternalCallOutcome := fun _ => ⟨false, [], none, []⟩)
    (callIdx : Nat := 0) : SourceSemantics.RuntimeState :=
  { world := Verity.defaultState, bindings, externalCallOracle := oracle,
    externalCallIndex := callIdx }

private def resultBindings (r : SourceSemantics.StmtResult) : Option (List (String × Nat)) :=
  match r with | .continue s => some s.bindings | _ => none

private def resultCallIndex (r : SourceSemantics.StmtResult) : Option Nat :=
  match r with | .continue s => some s.externalCallIndex | _ => none

private def isRevert (r : SourceSemantics.StmtResult) : Bool :=
  match r with | .revert _ => true | _ => false

private def isContinue (r : SourceSemantics.StmtResult) : Bool :=
  match r with | .continue _ => true | _ => false

/-- externalCallBind: oracle returns success → bindings updated, call index incremented -/
example :
    resultBindings (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccess42)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = some [("x", 42)] := by
  native_decide

example :
    resultCallIndex (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccess42)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = some 1 := by
  native_decide

/-- externalCallBind: oracle returns failure → revert -/
example :
    isRevert (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleFail)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = true := by
  native_decide

/-- `AmountTooLarge(uint256,uint256)` with arguments 101 and 100: 4 + 64 bytes,
    which no word list can hold. -/
private def customErrorBytes : List UInt8 :=
  [0x7f, 0x16, 0x27, 0x03] ++ Compiler.CompilationModel.Denote.wordBytes 101 ++
    Compiler.CompilationModel.Denote.wordBytes 100

private def revertPayload? (r : SourceSemantics.StmtResult) :
    Option Verity.Core.RevertPayload :=
  match r with | .revert p => some p | _ => none

/-- externalCallBind: a failed call re-raises the receipt's exact revert bytes -/
example :
    revertPayload? (SourceSemantics.execStmt []
      (mkState [("x", 0)] (fun _ => ⟨false, [], none, customErrorBytes⟩))
      (.externalCallBind ["x"] "transfer" [.literal 100])) =
    some (.raw customErrorBytes) := by
  native_decide

/-- A caught failed call keeps its exact 68 bytes: `revertReturndata` re-raises
    them unpadded (the word buffer alone would give 96 bytes). -/
example :
    revertPayload? (SourceSemantics.execStmtList []
      (mkState [("ok", 0)] (fun _ => ⟨false, [], none, customErrorBytes⟩))
      [.tryExternalCallBind "ok" [] "transfer" [.literal 100], .revertReturndata]) =
    some (.raw customErrorBytes) := by
  native_decide

/-- …and `returndatasize()` reads the exact byte length. -/
example :
    (match SourceSemantics.execStmt []
        (mkState [("ok", 0)] (fun _ => ⟨false, [], none, customErrorBytes⟩))
        (.tryExternalCallBind "ok" [] "transfer" [.literal 100]) with
      | .continue s => SourceSemantics.evalExpr [] s .returndataSize
      | _ => none) = some 68 := by
  native_decide

/-- A later successful call drops the raw buffer: the word view is exact again. -/
example :
    revertPayload? (SourceSemantics.execStmtList []
      (mkState [("ok", 0), ("y", 0)]
        (fun n => if n == 0 then ⟨false, [], none, customErrorBytes⟩ else ⟨true, [7], none, []⟩))
      [.tryExternalCallBind "ok" [] "transfer" [.literal 100],
       .externalCallBind ["y"] "read" [], .revertReturndata]) =
    some (.raw (Compiler.CompilationModel.Denote.wordBytes 7)) := by
  native_decide

/-- tryExternalCallBind: oracle returns success → successVar=1, bindings updated -/
example :
    resultBindings (SourceSemantics.execStmt [] (mkState [("ok", 0), ("result", 0)] oracleSuccess99)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) =
    some [("result", 99), ("ok", 1)] := by
  native_decide

example :
    resultCallIndex (SourceSemantics.execStmt [] (mkState [("ok", 0), ("result", 0)] oracleSuccess99)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) = some 1 := by
  native_decide

/-- tryExternalCallBind: oracle returns failure → successVar=0, no revert -/
example :
    resultBindings (SourceSemantics.execStmt [] (mkState [("ok", 0), ("result", 0)] oracleFail0)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) =
    some [("result", 0), ("ok", 0)] := by
  native_decide

example :
    isContinue (SourceSemantics.execStmt [] (mkState [("ok", 0), ("result", 0)] oracleFail0)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) = true := by
  native_decide

/-- externalCallBind with no args and oracle keyed on call index -/
example :
    resultBindings (SourceSemantics.execStmtWithEvents [] [] (mkState [("v", 0)] oracleIndexed)
      (.externalCallBind ["v"] "ping" [])) = some [("v", 7)] := by
  native_decide

example :
    resultCallIndex (SourceSemantics.execStmtWithEvents [] [] (mkState [("v", 0)] oracleIndexed)
      (.externalCallBind ["v"] "ping" [])) = some 1 := by
  native_decide

/-- P1-1: externalCallBind arity mismatch (too few return values) → revert -/
private def oracleSuccessEmpty : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [], none, []⟩

example :
    isRevert (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccessEmpty)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = true := by
  native_decide

/-- P1-1: tryExternalCallBind arity mismatch on success → revert -/
example :
    isRevert (SourceSemantics.execStmt []
      (mkState [("ok", 0), ("result", 0)] oracleSuccessEmpty)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) = true := by
  native_decide

/-- P1-1: a receipt carrying more return values than result variables is an arity
mismatch as well, so it reverts instead of silently dropping the extras. -/
private def oracleSuccessExtra : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [10, 20, 30], none, []⟩

private theorem externalCallBind_extraReturnValues_reverts :
    isRevert (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccessExtra)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = true := by
  decide +kernel

/-- P1-2: return values >= evmModulus are normalized (mod 2^256) -/
private def oracleSuccessOverflow : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [Compiler.Constants.evmModulus], none, []⟩

example :
    resultBindings (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccessOverflow)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = some [("x", 0)] := by
  native_decide

/-- P1-2: tryExternalCallBind failure path also normalizes -/
private def oracleFailOverflow : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨false, [Compiler.Constants.evmModulus], none, []⟩

example :
    resultBindings (SourceSemantics.execStmt []
      (mkState [("ok", 0), ("result", 0)] oracleFailOverflow)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) =
    some [("result", 0), ("ok", 0)] := by
  native_decide

/-- Surface gates: externalCallBind with literal args is now admitted by call/foreign/lowLevel. -/
example :
    stmtTouchesUnsupportedCallSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = false := by
  native_decide

example :
    stmtTouchesUnsupportedForeignSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = false := by
  native_decide

example :
    stmtTouchesUnsupportedLowLevelSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = false := by
  native_decide

/-- Surface gates: tryExternalCallBind with literal args is similarly admitted. -/
example :
    stmtTouchesUnsupportedCallSurface
      (.tryExternalCallBind "ok" ["x"] "safecall" [.literal 50]) = false := by
  native_decide

example :
    stmtTouchesUnsupportedForeignSurface
      (.tryExternalCallBind "ok" ["x"] "safecall" [.literal 50]) = false := by
  native_decide

/-- Surface gates: call-surface args still trigger when sub-exprs touch surfaces. -/
example :
    stmtTouchesUnsupportedCallSurface
      (.externalCallBind ["x"] "transfer" [.externalCall "oracle" []]) = true := by
  native_decide

/-- Helper surface: externalCallBind with helper-free args is helper-surface-closed. -/
example :
    stmtTouchesUnsupportedHelperSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = false := by
  native_decide

/-- Effect surface: externalCallBind remains blocked by the effect surface. -/
example :
    stmtTouchesUnsupportedEffectSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = true := by
  native_decide

private def probeEcmStatic : Compiler.ECM.ExternalCallModule :=
  { name := "probeStatic"
    numArgs := 1
    resultVars := ["h"]
    writesState := false
    readsState := false
    compile := fun _ _ => .ok [] }

private def probeEcmWriting : Compiler.ECM.ExternalCallModule :=
  { name := "probeWriting"
    numArgs := 1
    resultVars := ["h"]
    writesState := true
    readsState := false
    compile := fun _ _ => .ok [] }

private def oracleCommittedWorld : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [42], some { Verity.defaultState with blockNumber := 5 }, []⟩

private def resultBlockNumber (r : SourceSemantics.StmtResult) : Option Nat :=
  match r with | .continue s => some s.world.blockNumber.val | _ => none

/-- `.ecm`: a successful receipt binds the module's declared result variables. -/
private theorem ecm_success_binds_resultVars :
    resultBindings (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleSuccess42)
      (.ecm probeEcmStatic [.literal 7])) = some [("h", 42)] := by
  decide +kernel

/-- `.ecm`: a successful step consumes exactly one call receipt. -/
private theorem ecm_success_advances_callIndex :
    resultCallIndex (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleSuccess42)
      (.ecm probeEcmStatic [.literal 7])) = some 1 := by
  decide +kernel

/-- `.ecm`: a failing receipt reverts. -/
private theorem ecm_failed_receipt_reverts :
    isRevert (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleFail)
      (.ecm probeEcmStatic [.literal 7])) = true := by
  decide +kernel

private def oracleFailBytes : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨false, [], none, [1, 2, 3]⟩

private def revertBytesOf (r : SourceSemantics.StmtResult) : Option (List UInt8) :=
  match r with | .revert p => some p.encode | _ => none

/-- `.ecm`: a failing receipt of a bubbling module (`failurePayload = none`) reverts with
the receipt's bytes. -/
private theorem ecm_failed_receipt_bubbles :
    revertBytesOf (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleFailBytes)
      (.ecm probeEcmStatic [.literal 7])) = some [1, 2, 3] := by
  rfl

/-- `.ecm`: a module with its own `failurePayload` (a precompile's `revert(0, 0)`) reverts
with it, whatever bytes the receipt carries. -/
private theorem ecm_failed_receipt_module_payload :
    revertBytesOf (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleFailBytes)
      (.ecm { probeEcmStatic with failurePayload := some .empty } [.literal 7])) = some [] := by
  rfl

/-- `.ecm`: a receipt whose arity disagrees with `resultVars` reverts. -/
private theorem ecm_arity_mismatch_reverts :
    isRevert (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleSuccessEmpty)
      (.ecm probeEcmStatic [.literal 7])) = true := by
  decide +kernel

/-- `.ecm`: a module that does not write state preserves the receipt's
non-memory world fields. -/
private theorem ecm_static_module_does_not_commit_world :
    resultBlockNumber (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedWorld)
      (.ecm probeEcmStatic [.literal 7])) = some 0 := by
  decide +kernel

private def oracleCommittedMemory : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [42], some { Verity.defaultState with memory := fun _ => 7 }, []⟩

private def resultMemoryAt (r : SourceSemantics.StmtResult) (slot : Nat) : Option Nat :=
  match r with | .continue s => some (s.world.memory slot).val | _ => none

/-- `.ecm`: a successful read-only module commits the receipt's modeled
caller-local memory. A compiled `staticcall` (e.g.
`Compiler.Modules.Precompiles.sha256MemoryModule`) writes its output into
caller memory at the caller-supplied output offset, so `writesState = false`
must not discard that effect together with the external-world transition. -/
private theorem ecm_static_module_commits_receipt_memory :
    resultMemoryAt (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedMemory)
      (.ecm probeEcmStatic [.literal 7])) 0 = some 7 := by
  decide +kernel

/-- `.ecm`: the same read-only step still preserves every non-memory caller
world field (here `blockNumber`). -/
private theorem ecm_static_module_preserves_nonmemory_world_fields :
    resultBlockNumber (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedMemory)
      (.ecm probeEcmStatic [.literal 7])) = some 0 := by
  decide +kernel

private def journalEntry : Verity.ExternalCall :=
  { siteId := 0, kind := .staticcall, target := 0, control := .success }

private def oracleCommittedCalls : Nat → SourceSemantics.ExternalCallOutcome :=
  fun _ => ⟨true, [42], some { Verity.defaultState with calls := [journalEntry] }, []⟩

private def resultCallsLength (r : SourceSemantics.StmtResult) : Option Nat :=
  match r with | .continue s => some s.world.calls.length | _ => none

/-- `.ecm`: a successful read-only module preserves the receipt's call journal.
Regression: would fail if `committedWorld` dropped the `calls` field for
`writesState = false` modules (the caller starts with `calls = []` but the
receipt records one journal entry; the result must reflect it). -/
private theorem ecm_static_module_preserves_receipt_calls :
    resultCallsLength (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedCalls)
      (.ecm probeEcmStatic [.literal 7])) = some 1 := by
  decide +kernel

/-- `.ecm`: a state-writing module does commit the receipt's world. -/
private theorem ecm_writing_module_commits_world :
    resultBlockNumber (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedWorld)
      (.ecm probeEcmWriting [.literal 7])) = some 5 := by
  decide +kernel

/-- `.ecm`: the receipt is keyed on the call index, via the event-aware semantics. -/
private theorem ecm_receipt_keyed_on_callIndex :
    resultBindings (SourceSemantics.execStmtWithEvents [] [] (mkState [("h", 0)] oracleIndexed)
      (.ecm probeEcmStatic [.literal 7])) = some [("h", 7)] := by
  decide +kernel

/-- `.ecm` stays outside the call and foreign surfaces: this slice models the
statement without admitting it to the proved fragment. -/
private theorem ecm_callSurface_blocked :
    stmtTouchesUnsupportedCallSurface (.ecm probeEcmStatic [.literal 7]) = true := by
  decide +kernel

private theorem ecm_foreignSurface_blocked :
    stmtTouchesUnsupportedForeignSurface (.ecm probeEcmStatic [.literal 7]) = true := by
  decide +kernel

/-- Helper surface: `.ecm` now screens its argument expressions, so a helper call
in an argument is no longer silently treated as helper-free. -/
private theorem ecm_helperSurface_closed_for_helper_free_args :
    stmtTouchesUnsupportedHelperSurface (.ecm probeEcmStatic [.literal 7]) = false := by
  decide +kernel

private theorem ecm_helperSurface_open_for_helper_call_arg :
    stmtTouchesUnsupportedHelperSurface
      (.ecm probeEcmStatic [.internalCall "h" []]) = true := by
  decide +kernel

/-- Effect surface: structurally pure modules stay admitted, state-writing ones
remain blocked. -/
private theorem ecm_pure_module_effectSurface_closed :
    stmtTouchesUnsupportedEffectSurface (.ecm probeEcmStatic [.literal 7]) = false := by
  decide +kernel

private theorem ecm_writing_module_effectSurface_blocked :
    stmtTouchesUnsupportedEffectSurface (.ecm probeEcmWriting [.literal 7]) = true := by
  decide +kernel

/-! ### First-class EIP-211 returndata buffer

`returndatasize()` used to be modeled as the constant `0`, which was sound only
while the admitted fragment issued no call-family instruction. The oracle lanes
broke that premise, so the buffer is now a real field. -/

private def stateWithReturndata (ws : List Nat) : SourceSemantics.RuntimeState :=
  { world := { Verity.defaultState with returndata := ws }
    bindings := []
    externalCallOracle := fun _ => ⟨false, [], none, []⟩
    externalCallIndex := 0 }

private def worldWithReturndataAndMemory (ws : List Nat) (m : Nat) : Verity.ContractState :=
  { Verity.defaultState with
    returndata := ws
    memory := fun _ => (m : Verity.Core.Uint256) }

private def stateWithReturndataAndMemory (ws : List Nat) (m : Nat) :
    SourceSemantics.RuntimeState :=
  { world := worldWithReturndataAndMemory ws m
    bindings := []
    externalCallOracle := fun _ => ⟨false, [], none, []⟩
    externalCallIndex := 0 }

/-- `stateWithReturndataAndMemory` with the words at `0` and `32` written physically, so
a copy's untouched destination bytes are the bytes of `m`. -/
private def stateWithReturndataAndPhysicalWords (ws : List Nat) (m : Nat) :
    SourceSemantics.RuntimeState :=
  { world := Verity.ContractState.writePhysicalMemoryValue
      (Verity.ContractState.writePhysicalMemoryValue { Verity.defaultState with returndata := ws }
        0 (m : Verity.Core.Uint256)) 32 (m : Verity.Core.Uint256)
    bindings := []
    externalCallOracle := fun _ => ⟨false, [], none, []⟩
    externalCallIndex := 0 }

private def denoteStateWithReturndataAndMemory (ws : List Nat) (m : Nat) :
    Compiler.CompilationModel.Denote.DenoteState :=
  { world := worldWithReturndataAndMemory ws m, bindings := [] }

private def resultReturndata (r : SourceSemantics.StmtResult) : Option (List Nat) :=
  match r with | .continue s => some s.world.returndata | _ => none

/-- An untouched frame still reports an empty buffer, so every previously proved
statement about this fragment keeps its old meaning. -/
private theorem returndataSize_empty_buffer_is_zero :
    SourceSemantics.evalExpr [] (stateWithReturndata []) .returndataSize = some 0 := by
  decide +kernel

/-- `returndatasize()` is a *byte* count: three returned words are 96 bytes. -/
private theorem returndataSize_counts_bytes_not_words :
    SourceSemantics.evalExpr [] (stateWithReturndata [1, 2, 3]) .returndataSize = some 96 := by
  decide +kernel

/-- The compiler-free denotation agrees on the nose. -/
private theorem returndataSize_denote_agrees :
    Compiler.CompilationModel.Denote.evalExpr expLaneDenoteOracle []
      (denoteStateWithReturndataAndMemory [1, 2, 3] 0) .returndataSize = some 96 := by
  decide +kernel

/-- A successful external call installs the callee's words as the buffer. -/
private theorem externalCallBind_success_installs_returndata :
    resultReturndata (SourceSemantics.execStmt [] (mkState [("x", 0)] oracleSuccess42)
      (.externalCallBind ["x"] "transfer" [.literal 100])) = some [42] := by
  decide +kernel

/-- EIP-211 refills the buffer on failure too, which is what lets the compiled
`returndatacopy(0, 0, returndatasize())` idiom bubble a callee's revert reason.
Regression: would fail if only the success lane installed the buffer. -/
private theorem tryExternalCallBind_failure_installs_returndata :
    resultReturndata (SourceSemantics.execStmt []
      (mkState [("ok", 0), ("result", 0)] oracleFail0)
      (.tryExternalCallBind "ok" ["result"] "safecall" [.literal 50])) = some [0] := by
  decide +kernel

/-- A read-only module refills the buffer as well: a `staticcall` still returns data. -/
private theorem ecm_static_module_installs_returndata :
    resultReturndata (SourceSemantics.execStmt [] (mkState [("h", 0)] oracleCommittedCalls)
      (.ecm probeEcmStatic [.literal 7])) = some [42] := by
  decide +kernel

/-- The optional-bool check the compiler emits for ERC-20 style callees: a callee
that returns nothing counts as success. -/
private theorem returndataOptionalBool_empty_buffer_is_true :
    SourceSemantics.evalExpr [] (stateWithReturndata []) (.returndataOptionalBoolAt (.literal 0))
      = some 1 := by
  decide +kernel

/-- One returned word equal to `true` counts as success. -/
private theorem returndataOptionalBool_single_true_word_is_true :
    SourceSemantics.evalExpr [] (stateWithReturndataAndMemory [1] 1)
      (.returndataOptionalBoolAt (.literal 0)) = some 1 := by
  decide +kernel

/-- One returned word equal to `false` counts as failure. Under the old constant-`0`
model this evaluated to `1`, which was an unsound read of the frame. -/
private theorem returndataOptionalBool_single_false_word_is_false :
    SourceSemantics.evalExpr [] (stateWithReturndataAndMemory [0] 0)
      (.returndataOptionalBoolAt (.literal 0)) = some 0 := by
  decide +kernel

/-- A callee returning more than one word fails the check whatever memory holds. -/
private theorem returndataOptionalBool_two_words_is_false :
    SourceSemantics.evalExpr [] (stateWithReturndataAndMemory [1, 1] 1)
      (.returndataOptionalBoolAt (.literal 0)) = some 0 := by
  decide +kernel

private theorem returndataOptionalBool_denote_agrees :
    Compiler.CompilationModel.Denote.evalExpr expLaneDenoteOracle []
      (denoteStateWithReturndataAndMemory [0] 0)
      (.returndataOptionalBoolAt (.literal 0)) = some 0 := by
  decide +kernel

/-- The zero-extent copy still fits a populated buffer and writes nothing, so
the previously admitted fragment keeps its exact behaviour. -/
private theorem returndataCopy_zero_extent_continues_on_nonempty_buffer :
    isContinue (SourceSemantics.execStmt [] (stateWithReturndata [1, 2])
      (.returndataCopy (.literal 0) (.literal 0) (.literal 0))) = true := by
  decide +kernel

/-- An in-bounds copy from a populated buffer reads the buffer's first word
into memory — the readback that the conservative zero-extent model could not
express. -/
private theorem returndataCopy_in_bounds_reads_first_word :
    resultMemoryAt (SourceSemantics.execStmt [] (stateWithReturndataAndMemory [7, 9] 42)
      (.returndataCopy (.literal 0) (.literal 0) (.literal 64))) 0 = some 7 := by
  decide +kernel

/-- An in-bounds two-word copy writes both destination words from the buffer. -/
private theorem returndataCopy_in_bounds_reads_second_word :
    resultMemoryAt (SourceSemantics.execStmt [] (stateWithReturndataAndMemory [7, 9] 42)
      (.returndataCopy (.literal 0) (.literal 0) (.literal 64))) 32 = some 9 := by
  decide +kernel

/-- A nonzero source offset reads from that byte of the buffer onward. -/
private theorem returndataCopy_source_offset_reads_second_word :
    resultMemoryAt (SourceSemantics.execStmt [] (stateWithReturndataAndMemory [7, 9] 42)
      (.returndataCopy (.literal 0) (.literal 32) (.literal 32))) 0 = some 9 := by
  decide +kernel

/-- A one-byte copy writes the high byte of the destination ceiling word and
preserves its remaining 31 bytes. -/
private theorem returndataCopy_one_byte_merges_ceiling_word :
    resultMemoryAt
      (SourceSemantics.execStmt []
        (stateWithReturndataAndPhysicalWords [2 ^ 248] 42)
        (.returndataCopy (.literal 0) (.literal 0) (.literal 1))) 0 =
      some (2 ^ 248 + 42) := by
  decide +kernel

/-- The same merge applies after complete words: byte 33 comes from the high
byte of returndata word one while the low 31 destination bytes survive. -/
private theorem returndataCopy_unaligned_extent_merges_ceiling_word :
    resultMemoryAt
      (SourceSemantics.execStmt []
        (stateWithReturndataAndPhysicalWords [5, 2 ^ 248] 42)
        (.returndataCopy (.literal 0) (.literal 0) (.literal 33))) 32 =
      some (2 ^ 248 + 42) := by
  decide +kernel

/-- The copy reads *inside* the copied region when the extent fits. -/
private theorem returndataCopy_unaligned_extent_still_copies_whole_words :
    resultMemoryAt (SourceSemantics.execStmt [] (stateWithReturndataAndMemory [5, 9] 42)
      (.returndataCopy (.literal 0) (.literal 0) (.literal 33))) 0 = some 5 := by
  decide +kernel

/-- EVM `RETURNDATACOPY` exceptionally halts when `src + size` exceeds the
buffer; the frame is observed as reverting on every layer. -/
private theorem returndataCopy_out_of_bounds_extent_reverts :
    isRevert (SourceSemantics.execStmt [] (stateWithReturndata [1, 2])
      (.returndataCopy (.literal 0) (.literal 0) (.literal 96))) = true := by
  decide +kernel

/-- Out-of-bounds is about the far end of the read window, not the size alone:
a 32-byte read starting at byte 32 of a two-word buffer still fits. -/
private theorem returndataCopy_last_window_fits :
    isContinue (SourceSemantics.execStmt [] (stateWithReturndata [1, 2])
      (.returndataCopy (.literal 0) (.literal 32) (.literal 32))) = true := by
  decide +kernel

/-- The compiler-free denotation lane executes the same in-bounds readback. -/
private theorem returndataCopy_in_bounds_denote_agrees :
    (match Compiler.CompilationModel.Denote.execStmt expLaneDenoteOracle []
        (denoteStateWithReturndataAndMemory [7, 9] 42)
        (.returndataCopy (.literal 0) (.literal 0) (.literal 64)) with
    | .continue s => some (s.world.memory 0).val
    | _ => none) = some 7 := by
  decide +kernel

/-- The IR interpreter answers the same copy with the same words. -/
private def irStateWithReturndata (ws : List Nat) : IRState :=
  { IRState.initial 1 with returndata := ws }

private theorem returndataCopy_in_bounds_ir_agrees :
    (match execIRStmt 4 (irStateWithReturndata [7, 9])
        (Compiler.Yul.YulStmt.exprStmt
          (Compiler.Yul.YulExpr.call "returndatacopy" [Compiler.Yul.YulExpr.lit 0, Compiler.Yul.YulExpr.lit 0, Compiler.Yul.YulExpr.lit 64])) with
    | .continue s => some (s.memory 0, s.memory 32)
    | _ => none) = some (7, 9) := by
  decide +kernel

/-- The IR interpreter answers the same out-of-bounds extent with a reverting
frame, matching the source lane's exceptional-halt observation. -/
private def isIRRevert (r : IRExecResult) : Bool :=
  match r with | .revert _ => true | _ => false

private theorem returndataCopy_out_of_bounds_ir_agrees :
    isRevert (SourceSemantics.execStmt [] (stateWithReturndata [1, 2])
      (.returndataCopy (.literal 0) (.literal 0) (.literal 96))) = true ∧
    isIRRevert (execIRStmt 4 (irStateWithReturndata [1, 2])
        (Compiler.Yul.YulStmt.exprStmt
          (Compiler.Yul.YulExpr.call "returndatacopy"
            [Compiler.Yul.YulExpr.lit 0, Compiler.Yul.YulExpr.lit 0,
              Compiler.Yul.YulExpr.lit 96]))) = true := by
  decide +kernel

/-- This slice does not widen the proved fragment: the call-family constructors
that can now refill the buffer stay gated exactly as before. -/
private theorem returndata_slice_does_not_widen_effect_surface :
    stmtTouchesUnsupportedEffectSurface
      (.externalCallBind ["x"] "transfer" [.literal 100]) = true := by
  decide +kernel

/-! #### Frame-entry reset (EIP-211): the buffer is frame-local

Regression for the entry-helper family: a world carrying a stale buffer (for
example the post-state of an earlier transaction) must not leak into the next
transaction's frame. Every entry lane reads `returndatasize() == 0`. -/

private def runtimeStateIn (world : Verity.ContractState) : SourceSemantics.RuntimeState :=
  { world := world
    bindings := []
    externalCallOracle := fun _ => ⟨false, [], none, []⟩
    externalCallIndex := 0 }

private def irTxProbe : IRTransaction :=
  { sender := 1, functionSelector := 0x70a08231, args := [] }

/-- Regression: `SourceSemantics.withTransactionContext` drops the stale
buffer at frame entry. Under the pre-fix initializer this read `96`
(three stale words × 32 bytes). -/
private theorem transaction_frame_entry_reads_zero_returndatasize :
    SourceSemantics.evalExpr []
      (runtimeStateIn (SourceSemantics.withTransactionContext
        (worldWithReturndataAndMemory [9, 9, 9] 0) irTxProbe))
      .returndataSize = some 0 := by
  decide +kernel

/-- The constructor frame enters empty as well. -/
private theorem constructor_frame_entry_reads_zero_returndatasize :
    SourceSemantics.evalExpr []
      (runtimeStateIn (SourceSemantics.withConstructorTransactionContext
        (worldWithReturndataAndMemory [9, 9, 9] 0) irTxProbe))
      .returndataSize = some 0 := by
  decide +kernel

/-- Compiler-free denotation lane agrees: `Denote.withTransactionContext`
resets the buffer at entry too. -/
private theorem denote_transaction_frame_entry_reads_zero_returndatasize :
    Compiler.CompilationModel.Denote.evalExpr expLaneDenoteOracle []
      { world := Compiler.CompilationModel.Denote.withTransactionContext
          (worldWithReturndataAndMemory [9, 9, 9] 0)
          { sender := 1, functionSelector := 0x70a08231, args := [] }
        bindings := [] }
      .returndataSize = some 0 := by
  decide +kernel

/-! ## `Stmt.forEachWhile` (#2916)

The executable semantics of `Contracts.Smoke.ForEachWhileSmoke`; `test/ForEachWhileSmoke.t.sol`
checks the same values on the compiled bytecode against a Solidity `break` loop. Results
are `hit * 2^255 + found * 2^128 + iterations`. The cases are kernel-checked
(`decide +kernel`): the elaborator's `whnf` cannot evaluate the interpreter within the
heartbeat budget. -/

section ForEachWhile

open Contracts.Smoke.ForEachWhileSmoke

private def loopState (args : List (String × Nat)) : SourceSemantics.RuntimeState :=
  { world := Verity.defaultState, bindings := args }

private def returned? : SourceSemantics.StmtResult → Option Nat
  | .return value _ => some value
  | _ => none

private def packed (hit found iters : Nat) : Nat := hit * 2 ^ 255 + found * 2 ^ 128 + iters

private def firstMatch (n target : Nat) : Option Nat :=
  returned? (SourceSemantics.execStmtList [] (loopState [("n", n), ("target", target)])
    firstMatchBody)

private def firstMatchForEach (n target : Nat) : Option Nat :=
  returned? (SourceSemantics.execStmtList [] (loopState [("n", n), ("target", target)])
    firstMatchForEachBody)

private def countWhileBelow (n limit : Nat) : Option Nat :=
  returned? (SourceSemantics.execStmtList [] (loopState [("n", n), ("limit", limit)])
    countWhileBelowBody)

private def evenWordGuard (n limit : Nat) : Option Nat :=
  returned? (SourceSemantics.execStmtList [] (loopState [("n", n), ("limit", limit)])
    evenWordGuardBody)

-- Match on the first, a middle and the last iteration; no match; zero count.
example : firstMatch 10 0 = some (packed 1 0 1) := by decide +kernel
example : firstMatch 10 4 = some (packed 1 4 5) := by decide +kernel
example : firstMatch 10 9 = some (packed 1 9 10) := by decide +kernel
example : firstMatch 10 10 = some (packed 0 0 10) := by decide +kernel
example : firstMatch 0 0 = some (packed 0 0 0) := by decide +kernel

-- A huge count with an early exit runs only the iterations up to the match.
example : firstMatch (2 ^ 200) 3 = some (packed 1 3 4) := by decide +kernel
example : firstMatch (2 ^ 256 - 1) 0 = some (packed 1 0 1) := by decide +kernel

-- The `forEach` flag loop has the same result (it differs only in the empty
-- iterations it still runs, which gas observes and the semantics does not).
example : firstMatchForEach 10 4 = some (packed 1 4 5) := by decide +kernel
example : firstMatchForEach 10 10 = some (packed 0 0 10) := by decide +kernel

-- The guard reads the loop variable's previous value.
example : countWhileBelow 10 1 = some (packed 0 1 2) := by decide +kernel
example : countWhileBelow 10 0 = some (packed 0 0 0) := by decide +kernel
example : countWhileBelow 3 100 = some (packed 0 2 3) := by decide +kernel
example : countWhileBelow (2 ^ 200) 7 = some (packed 0 7 8) := by decide +kernel

-- Empty body, zero and nonzero count.
example : returned? (SourceSemantics.execStmtList [] (loopState [("n", 0)]) emptyLoopBody) =
    some 7 := by decide +kernel
example : returned? (SourceSemantics.execStmtList [] (loopState [("n", 25)]) emptyLoopBody) =
    some 7 := by decide +kernel

-- Even nonzero guard word (`2`), exercising `iszero(iszero(guard))` normalization.
example : evenWordGuard 10 5 = some (packed 0 5 6) := by decide +kernel
example : evenWordGuard 10 0 = some (packed 0 0 0) := by decide +kernel
example : evenWordGuard (2 ^ 200) 4 = some (packed 0 4 5) := by decide +kernel

end ForEachWhile

/-! ### Closed `SolidityExtCodeSize` ECM semantics

Valid single-target `SolidityExtCodeSize` calls read runtime code length from
`state.world.accountWorld`, while malformed calls and unrelated ECM modules
remain on the `externalCallOracle` path. -/

namespace ExtCodeSizeEcm

open Compiler.Proofs.IRGeneration.SourceSemantics

private def failOracle : Nat → ExternalCallOutcome :=
  fun _ => ⟨false, [], none, [0xde, 0xad]⟩

private def okOracle (ret : List Nat) (post : Option Verity.ContractState := none) :
    Nat → ExternalCallOutcome :=
  fun _ => ⟨true, ret, post, []⟩

private def worldWithCode (target : Verity.Core.Address) (bytes : List (Fin 256)) :
    Verity.ContractState :=
  { Verity.defaultState with
      returndata := [99]
      rawReturndata := some [0xaa]
      accountWorld := fun a =>
        if a == target then
          { (Verity.defaultState.accountWorld a) with code := bytes }
        else
          Verity.defaultState.accountWorld a }

private def mkRt (w : Verity.ContractState) (oracle : Nat → ExternalCallOutcome)
    (idx : Nat := 3) : RuntimeState :=
  { world := w
    bindings := [("sz", 777)]
    externalCallOracle := oracle
    externalCallIndex := idx }

private def genericStaticEcm : Compiler.ECM.ExternalCallModule :=
  { name := "genericStaticProbe"
    numArgs := 1
    resultVars := ["out"]
    writesState := false
    readsState := true
    axioms := []
    compile := fun _ _ => .ok [] }

private def emptySpec : CompilationModel :=
  { name := "GenericEmpty"
    fields := []
    constructor := none
    functions := [] }

/-- Valid 1-target `SolidityExtCodeSize` reads empty code as `0`, preserves `world`
(including `returndata`/`rawReturndata`) and `externalCallIndex`, even under a failing oracle. -/
private theorem valid_extCodeSize_empty_code :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) []
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x1234]) =
      .continue { st with bindings := bindValue st.bindings "sz" 0 } := by
  rfl

/-- Valid 1-target `SolidityExtCodeSize` reads non-empty runtime code length (`3`) from
`state.world.accountWorld`, preserving `world` and `externalCallIndex`. -/
private theorem valid_extCodeSize_nonempty_code :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60, 0x00, 0xf3]
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x1234]) =
      .continue { st with bindings := bindValue st.bindings "sz" 3 } := by
  rfl

/-- Target address is masked modulo `2^160` (`Address.ofNat`), matching EVM `EXTCODESIZE`. -/
private theorem valid_extCodeSize_masks_address_160 :
    let addrVal := 0x1234
    let highAddrVal := addrVal + (2 ^ 160)
    let w := worldWithCode (Verity.Core.Address.ofNat addrVal) [0x01, 0x02]
    let st := mkRt w failOracle 5
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal highAddrVal]) =
      .continue { st with bindings := bindValue st.bindings "sz" 2 } := by
  rfl

/-- `execStmt`, `execStmtWithEvents`, and `execStmtWithHelpers` all agree on valid
`SolidityExtCodeSize`. -/
private theorem valid_extCodeSize_three_evaluators_agree :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x42) [0xfe, 0xfe, 0xfe, 0xfe]
    let st := mkRt w failOracle 2
    let stmt := Stmt.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x42]
    execStmt [] st stmt = execStmtWithEvents [] [] st stmt ∧
    execStmtWithHelpers emptySpec [] 1 st stmt = execStmt [] st stmt := by
  refine ⟨rfl, ?_⟩
  simp [execStmtWithHelpers, execStmt, evalExprListWithHelpers, evalExprWithHelpers,
    evalExprList, evalExpr]

private theorem malformed_extCodeSize_zero_args_uses_oracle :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60]
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") []) =
      .revert (.raw [0xde, 0xad]) := by
  rfl

private theorem malformed_extCodeSize_two_args_uses_oracle :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60]
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x1234, .literal 0]) =
      .revert (.raw [0xde, 0xad]) := by
  rfl

private theorem malformed_extCodeSize_metadata_mismatch_uses_oracle :
    let badMod := { Compiler.ECM.SolidityExtCodeSize.module "sz" with writesState := true }
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60]
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm badMod [.literal 0x1234]) =
      .revert (.raw [0xde, 0xad]) := by
  rfl

private theorem malformed_extCodeSize_arg_eval_none_reverts_empty :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60]
    let st := mkRt w (okOracle [9]) 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.storage "missingField"]) =
      .revert .empty := by
  rfl

private theorem unrelated_extCodeHash_uses_oracle :
    let w := worldWithCode (Verity.Core.Address.ofNat 0x1234) [0x60]
    let st := mkRt w failOracle 3
    execStmt [] st (.ecm (Compiler.ECM.SolidityExtCodeHash.module "h") [.literal 0x1234]) =
      .revert (.raw [0xde, 0xad]) := by
  rfl

private theorem unrelated_no_transport_uses_oracle :
    let st := mkRt Verity.defaultState (okOracle [42]) 3
    execStmt [] st (.ecm genericStaticEcm [.literal 7]) =
      .continue
        { st with
            world := { Verity.defaultState with returndata := [42], rawReturndata := none }
            bindings := bindValues st.bindings ["out"] [42]
            externalCallIndex := 4 } := by
  rfl

private theorem isValidExtCodeSizeCall_classification :
    isValidExtCodeSizeCall (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 1] = true ∧
    isValidExtCodeSizeCall (Compiler.ECM.SolidityExtCodeSize.module "sz") [] = false ∧
    isValidExtCodeSizeCall (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 1, .literal 2] = false ∧
    isValidExtCodeSizeCall (Compiler.ECM.SolidityExtCodeHash.module "h") [.literal 1] = false ∧
    isValidExtCodeSizeCall genericStaticEcm [.literal 1] = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ecm_static_preserves_world_compat {st next : RuntimeState}
    (hrun : execStmt [] st (.ecm genericStaticEcm [.literal 7]) = .continue next) :
    next.world = { st.world with
      memory := ((st.externalCallOracle st.externalCallIndex).postCallWorld.getD st.world).memory
      calls := ((st.externalCallOracle st.externalCallIndex).postCallWorld.getD st.world).calls
      returndata := (st.externalCallOracle st.externalCallIndex).returnValues.map wordNormalize
      rawReturndata := none } :=
  execStmt_ecm_static_preserves_world_modulo_memory_calls_and_returndata rfl rfl hrun

private theorem ecm_static_preserves_calls_compat {st next : RuntimeState}
    (hrun : execStmt [] st (.ecm genericStaticEcm [.literal 7]) = .continue next) :
    next.world.calls =
      ((st.externalCallOracle st.externalCallIndex).postCallWorld.getD st.world).calls :=
  execStmt_ecm_static_preserves_calls rfl rfl hrun

private theorem ecm_advances_call_index_compat {st next : RuntimeState}
    (hrun : execStmt [] st (.ecm genericStaticEcm [.literal 7]) = .continue next) :
    next.externalCallIndex = st.externalCallIndex + 1 :=
  execStmt_ecm_advances_call_index rfl hrun

private theorem ecm_binds_resultVars_compat {st next : RuntimeState}
    (hrun : execStmt [] st (.ecm genericStaticEcm [.literal 7]) = .continue next) :
    next.bindings =
      bindValues st.bindings genericStaticEcm.resultVars
        ((st.externalCallOracle st.externalCallIndex).returnValues.map wordNormalize) :=
  execStmt_ecm_binds_resultVars rfl hrun

private theorem ecm_reverts_of_receipt_failure_compat (st : RuntimeState)
    (hfail : (st.externalCallOracle st.externalCallIndex).succeeded = false) :
    execStmt [] st (.ecm genericStaticEcm [.literal 7]) =
      .revert (.raw (genericStaticEcm.failedRevertBytes
        (st.externalCallOracle st.externalCallIndex).revertData)) :=
  execStmt_ecm_reverts_of_receipt_failure [] st genericStaticEcm [.literal 7] [7] rfl rfl hfail

private theorem extCodeSizeModule_beq_self (resultVar : String) :
    (Compiler.ECM.SolidityExtCodeSize.module resultVar ==
      Compiler.ECM.SolidityExtCodeSize.module resultVar) = true := by
  simp [BEq.beq, Compiler.ECM.SolidityExtCodeSize.module]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact beq_self_eq_true (some (Compiler.ECM.ByteTransport.extCodeSize resultVar))
  · exact beq_self_eq_true [resultVar]

/-- Valid `SolidityExtCodeSize` followed by `Stmt.returnReturndata` preserves `st.world`
(including `rawReturndata`/`returndata`) and returns the exact prior returndata bytes. -/
private theorem valid_extCodeSize_then_returnReturndata_execStmtList
    (fields : List Field) (st : RuntimeState) (resultVar : String)
    (targetExpr : Expr) (targetVal : Nat)
    (htarget : evalExpr fields st targetExpr = some targetVal) :
    let codeLen :=
      wordNormalize (DenoteExternalCode.extCodeSize st.world (Verity.Core.Address.ofNat targetVal))
    let expectedBytes :=
      st.world.rawReturndata.getD (Denote.returndataRevertBytes st.world.returndata)
    execStmtList fields st
      [ .ecm (Compiler.ECM.SolidityExtCodeSize.module resultVar) [targetExpr],
        .returnReturndata ] =
      .stop { st with
        bindings := bindValue st.bindings resultVar codeLen
        observedReturnBytes := some expectedBytes } := by
  have hbt : (Compiler.ECM.SolidityExtCodeSize.module resultVar).byteTransport =
      some (.extCodeSize resultVar) := rfl
  have hbeq := extCodeSizeModule_beq_self resultVar
  simp [execStmtList, execStmt, evalExprList, htarget, hbt, hbeq, wordNormalize,
    DenoteExternalCode.extCodeSize]

/-- Same byte-exact `returnReturndata` preservation under `execStmtListWithEvents`. -/
private theorem valid_extCodeSize_then_returnReturndata_execStmtListWithEvents
    (fields : List Field) (events : List EventDef) (st : RuntimeState) (resultVar : String)
    (targetExpr : Expr) (targetVal : Nat)
    (htarget : evalExpr fields st targetExpr = some targetVal) :
    let codeLen :=
      wordNormalize (DenoteExternalCode.extCodeSize st.world (Verity.Core.Address.ofNat targetVal))
    let expectedBytes :=
      st.world.rawReturndata.getD (Denote.returndataRevertBytes st.world.returndata)
    execStmtListWithEvents fields events st
      [ .ecm (Compiler.ECM.SolidityExtCodeSize.module resultVar) [targetExpr],
        .returnReturndata ] =
      .stop { st with
        bindings := bindValue st.bindings resultVar codeLen
        observedReturnBytes := some expectedBytes } := by
  have hbt : (Compiler.ECM.SolidityExtCodeSize.module resultVar).byteTransport =
      some (.extCodeSize resultVar) := rfl
  have hbeq := extCodeSizeModule_beq_self resultVar
  simp [execStmtListWithEvents, execStmtWithEvents, evalExprList, htarget, hbt, hbeq,
    wordNormalize, DenoteExternalCode.extCodeSize]

/-- Same byte-exact `returnReturndata` preservation under `execStmtListWithHelpers`. -/
private theorem valid_extCodeSize_then_returnReturndata_execStmtListWithHelpers
    (spec : CompilationModel) (fields : List Field) (fuel : Nat)
    (st : RuntimeState) (resultVar : String)
    (targetExpr : Expr) (targetVal : Nat)
    (htarget : evalExprWithHelpers spec fields (fuel + 1) st targetExpr = some targetVal) :
    let codeLen :=
      wordNormalize (DenoteExternalCode.extCodeSize st.world (Verity.Core.Address.ofNat targetVal))
    let expectedBytes :=
      st.world.rawReturndata.getD (Denote.returndataRevertBytes st.world.returndata)
    execStmtListWithHelpers spec fields (fuel + 1) st
      [ .ecm (Compiler.ECM.SolidityExtCodeSize.module resultVar) [targetExpr],
        .returnReturndata ] =
      .stop { st with
        bindings := bindValue st.bindings resultVar codeLen
        observedReturnBytes := some expectedBytes } := by
  have hbt : (Compiler.ECM.SolidityExtCodeSize.module resultVar).byteTransport =
      some (.extCodeSize resultVar) := rfl
  have hbeq := extCodeSizeModule_beq_self resultVar
  simp [execStmtListWithHelpers, execStmtWithHelpers, evalExprListWithHelpers, htarget, hbt, hbeq,
    wordNormalize, DenoteExternalCode.extCodeSize]

private def worldWithRaw (target : Verity.Core.Address) (code : List (Fin 256))
    (raw : Option (List UInt8)) (words : List Nat) : Verity.ContractState :=
  { Verity.defaultState with
      returndata := words
      rawReturndata := raw
      accountWorld := fun a =>
        if a == target then
          { (Verity.defaultState.accountWorld a) with code := code }
        else
          Verity.defaultState.accountWorld a }

private theorem concrete_raw_returndata_preserved :
    let w := worldWithRaw (Verity.Core.Address.ofNat 0x1234) [0x60, 0x00, 0xf3]
      (some [0xab, 0xcd, 0xef]) [99]
    let st : RuntimeState :=
      { world := w, bindings := [], externalCallOracle := failOracle, externalCallIndex := 7 }
    execStmtList [] st
      [ .ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x1234],
        .returnReturndata ] =
      .stop { st with
        bindings := bindValue st.bindings "sz" 3
        observedReturnBytes := some [0xab, 0xcd, 0xef] } := by
  rfl

private theorem concrete_word_returndata_preserved :
    let w := worldWithRaw (Verity.Core.Address.ofNat 0x1234) [0x60, 0x00] none [0x2a]
    let st : RuntimeState :=
      { world := w, bindings := [], externalCallOracle := failOracle, externalCallIndex := 7 }
    execStmtList [] st
      [ .ecm (Compiler.ECM.SolidityExtCodeSize.module "sz") [.literal 0x1234],
        .returnReturndata ] =
      .stop { st with
        bindings := bindValue st.bindings "sz" 2
        observedReturnBytes := some (Denote.returndataRevertBytes [0x2a]) } := by
  rfl

end ExtCodeSizeEcm

end Compiler.Proofs.IRGeneration.SourceSemanticsFeatureTest
