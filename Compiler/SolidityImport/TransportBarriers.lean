import Compiler.CompilationModel
import Compiler.ECM

set_option autoImplicit false

/-!
# Closed Byte-Transport CEI, Reentrancy & Free-Pointer Classifiers (`Compiler.SolidityImport.TransportBarriers`)

Construct-generic classifiers over `CompilationModel.Stmt` and
`Compiler.ECM.ExternalCallModule` used by `Compiler.SolidityImport.Import`:
* Closed byte-transport recognizers (`isClosedLowLevelCall`, `isClosedExtCodeSize`,
  `isClosedExtCodeHash`, `isClosedBlockHash`,
  `isClosedExtCodeCopy`, `isClosedReturnMemory`, `isClosedRevertMemory`, `isClosedStaticCall`,
  `isClosedCreate2`, `isClosedLog`)
* CEI and reentrancy barrier erasure / window classifiers (`eraseClosedStaticCalls`,
  `eraseClosedTransports`, `onlyClosedTransportCEIBarriers`,
  `onlyCreate2ReentrancyWindows`, `onlyStaticCallCEIBarriers`,
  `exprStorageFree`, `stmtAfterTrailingCall`, `onlyTrailingLowLevelCallWindows`,
  `onlyTrailingCallReentrancyWindows`, `eraseClosedInteractions`,
  `onlyClosedCallStateWindows`)
* Structural free-memory pointer (`0x40`) prologue detector
  (`ecmRequiresFreePointerInit`, `stmtRequiresFreePointerInit`,
  `stmtListRequiresFreePointerInit`) ensuring any root body that invokes a
  byte-transport ECM initializes `mstore(64, 128)`.
-/

namespace Compiler.CompilationModel.SolidityImport

open Compiler.CompilationModel

/-- The closed `delegatecall(gas(), target, ...)` transport emitted by the importer. The target is
not part of the module's identity, so this says nothing about *which* account is delegated to. -/
def isClosedSelfDelegateCall (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.yulMemoryDelegateCall resultVar) => mod == Compiler.ECM.YulMemoryDelegateCall.module resultVar
  | _ => false

/-- The closed self-dispatch `address(this).delegatecall(...)` transport: the module above with
`address(this)` as its target. The self-only CEI and `multicall`-loop exceptions may use this
predicate and must not use `isClosedSelfDelegateCall` alone, or an arbitrary-target delegate
would be treated as a self-call. -/
def isClosedSelfDelegateCallTo (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  isClosedSelfDelegateCall mod &&
    (match args with
     | .contractAddress :: _ => true
     | _ => false)

/-- Closed value-free low-level `CALL` transports emitted by the importer (excludes
value-bearing `YulMemoryValueCall` and `YulMemoryDelegateCall`, which stay trailing-only). -/
def isClosedValueFreeLowLevelCall (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.optionalBoolCall resultVar selector numWordArgs) =>
      mod == Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs
  | some (.callBytesUint256 resultVar selector) =>
      mod == Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector
  | some (.callBytesBool resultVar selector) =>
      mod == Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector
  | some (.yulMemoryCall false resultVar) => mod == Compiler.ECM.YulMemoryCall.module false resultVar
  | _ => false

/-- The closed dynamic `create2` transport emitted by the importer for
`type(C).creationCode` deployments (whose constructor may make external calls or re-enter). -/
def isClosedCreate2Dynamic (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.create2Dynamic resultVar) => mod == Compiler.ECM.SolidityCreate2Dynamic.module resultVar
  | _ => false

/-- Closed `CALL` transports (value-free or value-bearing) emitted by the importer
(excludes `YulMemoryDelegateCall`, which stays trailing-only). -/
def isClosedCallTransport (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  isClosedValueFreeLowLevelCall mod || isClosedCreate2Dynamic mod ||
    match mod.byteTransport with
    | some (.yulMemoryValueCall resultVar) => mod == Compiler.ECM.YulMemoryValueCall.module resultVar
    | _ => false

/-- The closed optional-bool low-level call transport emitted by the importer. -/
def isClosedLowLevelCall (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  isClosedCallTransport mod ||
    match mod.byteTransport with
    | some (.yulMemoryDelegateCall resultVar) => mod == Compiler.ECM.YulMemoryDelegateCall.module resultVar
    | _ => false

abbrev isClosedOptionalBoolCall := isClosedLowLevelCall

/-- The closed `<address>.code.length` transport emitted by the importer. -/
def isClosedExtCodeSize (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.extCodeSize resultVar) => mod == Compiler.ECM.SolidityExtCodeSize.module resultVar
  | _ => false

/-- The closed `<address>.codehash` transport emitted by the importer. -/
def isClosedExtCodeHash (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.extCodeHash resultVar) => mod == Compiler.ECM.SolidityExtCodeHash.module resultVar
  | _ => false

/-- The closed `blockhash(n)` transport emitted by the importer. The hash is fixed for the whole
transaction and the read hands control to no account, so it is no interaction. -/
def isClosedBlockHash (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.blockHash resultVar) => mod == Compiler.ECM.SolidityBlockHash.module resultVar
  | _ => false

/-- The closed `<address>.code` transport emitted by the importer. -/
def isClosedExtCodeCopy (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.extCodeCopy resultVar) => mod == Compiler.ECM.SolidityExtCodeCopy.module resultVar
  | _ => false

/-- The closed memory `return` transports emitted by the importer: the ABI word return and the
byte-exact raw slice return. Both end the frame without handing control to another account. -/
def isClosedReturnMemory (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some .returnMemory => mod == Compiler.ECM.SolidityReturnMemory.module
  | some .returnRawMemory => mod == Compiler.ECM.SolidityReturnRawMemory.module
  | _ => false

abbrev isClosedMemoryReturn := isClosedReturnMemory

/-- Copying frame-local input neither transfers control nor changes accounts. -/
def isClosedRawCalldataCopy (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  mod.byteTransport == some .rawCalldataCopy && mod == Compiler.ECM.RawCalldataCopy.module

private def isClosedPaddedInput (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.paddedCalldataInput sizeVar) => mod == Compiler.ECM.PaddedCalldataInput.module sizeVar
  | _ => false

/-- The closed read of a scratch word the source block did not write: frame-local. -/
def isClosedScratchLeftover (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.scratchLeftover resultVar) => mod == Compiler.ECM.YulScratchLeftover.module resultVar
  | _ => false

/-- The closed memory `revert` transport emitted by the importer. -/
def isClosedRevertMemory (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some .revertMemory => mod == Compiler.ECM.SolidityRevertMemory.module
  | _ => false

/-- The closed EVM `INVALID` (`0xfe`) halt transport emitted by the importer. -/
def isClosedInvalid (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some .invalid => mod == Compiler.ECM.SolidityInvalid.module
  | _ => false

/-- The closed typed-interface `staticcall` transport emitted by the importer. -/
def isClosedStaticCall (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.staticUint256 resultVar selector numStaticArgs) =>
      mod == Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs
  | some (.staticBool resultVar selector numStaticArgs) =>
      mod == Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs
  | some (.staticBytesUint256 resultVar selector) =>
      mod == Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector
  | some (.staticBytesBool resultVar selector) =>
      mod == Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector
  | some (.yulMemoryCall true resultVar) => mod == Compiler.ECM.YulMemoryCall.module true resultVar
  | _ => false

abbrev isClosedInterfaceStaticCall := isClosedStaticCall

/-- Replace each closed interface staticcall by its zero-initialised result
binding, so the CEI checker sees every other interaction barrier unchanged. -/
partial def eraseClosedStaticCalls : Stmt → Stmt
  | .ecm mod args =>
      if isClosedStaticCall mod then .letVar (mod.resultVars.headD "") (.literal 0) else .ecm mod args
  | .ite cond yes no => .ite cond (yes.map eraseClosedStaticCalls) (no.map eraseClosedStaticCalls)
  | .forEach name count body => .forEach name count (body.map eraseClosedStaticCalls)
  | .forEachSetBit name bitmap body => .forEachSetBit name bitmap (body.map eraseClosedStaticCalls)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseClosedStaticCalls)
  | .unsafeBlock reason body => .unsafeBlock reason (body.map eraseClosedStaticCalls)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseClosedStaticCalls))
  | statement => statement

/-- The closed `create2` transport emitted by the importer. -/
def isClosedCreate2 (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.create2 resultVar) => mod == Compiler.ECM.SolidityCreate2.module resultVar
  | _ => false

/-- The closed event-log transport emitted by the importer. -/
def isClosedLog (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  match mod.byteTransport with
  | some (.log eventName topicCount) => mod == Compiler.ECM.SolidityLog.module eventName topicCount
  | _ => false

/-- Replace every closed transport except the low-level `CALL` by a call-free
statement: a staticcall, `create2`, code length, code hash, code copy or block hash by its
zero-initialised result binding, a log by an empty branch, a memory return by
`stop`, a memory revert by an empty revert. -/
partial def eraseClosedTransports : Stmt → Stmt
  | .ecm mod args =>
      if isClosedStaticCall mod || isClosedCreate2 mod || isClosedExtCodeSize mod ||
          isClosedExtCodeHash mod || isClosedExtCodeCopy mod || isClosedPaddedInput mod ||
          isClosedScratchLeftover mod || isClosedBlockHash mod then
        .letVar (mod.resultVars.headD "") (.literal 0)
      else if isClosedLog mod || isClosedRawCalldataCopy mod then .ite (.literal 0) [] []
      else if isClosedReturnMemory mod then .stop
      else if isClosedRevertMemory mod || isClosedInvalid mod then .revertEmpty
      else .ecm mod args
  | .ite cond yes no => .ite cond (yes.map eraseClosedTransports) (no.map eraseClosedTransports)
  | .forEach name count body => .forEach name count (body.map eraseClosedTransports)
  | .forEachSetBit name bitmap body =>
      .forEachSetBit name bitmap (body.map eraseClosedTransports)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseClosedTransports)
  | .unsafeBlock reason body => .unsafeBlock reason (body.map eraseClosedTransports)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseClosedTransports))
  | statement => statement

abbrev eraseNonCallClosedTransports := eraseClosedTransports

/-- Replace the closed transports that change no account (code and block-hash reads, staticcalls,
logs, memory returns) by call-free statements. Every other interaction, including a low-level
`CALL` and `create2`, is kept. -/
partial def eraseAccountPreservingTransports : Stmt → Stmt
  | .ecm mod args =>
      if isClosedStaticCall mod || isClosedExtCodeSize mod || isClosedExtCodeHash mod ||
          isClosedExtCodeCopy mod || isClosedPaddedInput mod || isClosedScratchLeftover mod ||
          isClosedBlockHash mod then
        .letVar (mod.resultVars.headD "") (.literal 0)
      else if isClosedLog mod || isClosedRawCalldataCopy mod then .ite (.literal 0) [] []
      else if isClosedReturnMemory mod then .stop
      else if isClosedInvalid mod then .revertEmpty
      else .ecm mod args
  | .ite cond yes no =>
      .ite cond (yes.map eraseAccountPreservingTransports) (no.map eraseAccountPreservingTransports)
  | .forEach name count body => .forEach name count (body.map eraseAccountPreservingTransports)
  | .forEachSetBit name bitmap body =>
      .forEachSetBit name bitmap (body.map eraseAccountPreservingTransports)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseAccountPreservingTransports)
  | .unsafeBlock reason body => .unsafeBlock reason (body.map eraseAccountPreservingTransports)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseAccountPreservingTransports))
  | statement => statement

/-- `statement` may hand control to another account or create one, so the account world a
later code-hash read observes may differ: a value transfer makes an empty account exist,
`create2` gives an address code. -/
def stmtMayChangeAccounts (statement : Stmt) : Bool :=
  Compiler.CompilationModel.stmtOpensReentrancyWindow (eraseAccountPreservingTransports statement)

/-- Result bindings of the closed code-hash reads of `statements` that run after a
statement that may change accounts (`stmtMayChangeAccounts`), in program order, starting
from `seen`; also whether such a statement has run at the end. Either branch of a
conditional may have run, and a loop body's later iterations run after every account
change in it. -/
partial def codeHashesAfterChange (seen : Bool) (statements : List Stmt) : Bool × List String :=
  statements.foldl (fun (seen, found) statement =>
    let (seen', here) : Bool × List String := match statement with
      | .ecm mod _ =>
          match mod.byteTransport with
          | some (.extCodeHash result) =>
              if isClosedExtCodeHash mod then (seen, if seen then [result] else [])
              else (seen || stmtMayChangeAccounts statement, [])
          | _ => (seen || stmtMayChangeAccounts statement, [])
      | .ite _ yes no =>
          let (afterYes, foundYes) := codeHashesAfterChange seen yes
          let (afterNo, foundNo) := codeHashesAfterChange seen no
          (afterYes || afterNo, foundYes ++ foundNo)
      | .forEach _ _ body | .forEachSetBit _ _ body =>
          codeHashesAfterChange (seen || body.any stmtMayChangeAccounts) body
      | .forEachWhile _ _ _ body =>
          codeHashesAfterChange (seen || body.any stmtMayChangeAccounts) body
      | .unsafeBlock _ body => codeHashesAfterChange seen body
      | .matchAdt _ _ branches =>
          branches.foldl (fun (after, acc) (_, _, body) =>
            let (afterBody, foundBody) := codeHashesAfterChange seen body
            (after || afterBody, acc ++ foundBody)) (seen, [])
      | _ => (seen || stmtMayChangeAccounts statement, [])
    (seen', found ++ here)) (seen, [])

/-- A body whose only CEI barriers are closed transports. A log, code read or
memory return hands control to no account; Denote admits `create2` only for checked
initcode templates, which copy and return their payload without executing any
call. Low-level `CALL`s are never erased. -/
def onlyClosedTransportCEIBarriers (body : List Stmt) : Bool :=
  (Compiler.CompilationModel.stmtListCEIViolation body false).isSome &&
    (Compiler.CompilationModel.stmtListCEIViolation (body.map eraseClosedTransports) false).isNone

abbrev onlyClosedTransportBarriers := onlyClosedTransportCEIBarriers

/-- A body whose only cross-function reentrancy windows are closed `create2`s. -/
def onlyCreate2ReentrancyWindows (body : List Stmt) : Bool :=
  body.any Compiler.CompilationModel.stmtOpensReentrancyWindow &&
    !(body.map eraseClosedTransports).any Compiler.CompilationModel.stmtOpensReentrancyWindow

abbrev onlyClosedCreate2Reentrancy := onlyCreate2ReentrancyWindows

/-- A body whose only CEI interaction barriers are closed interface staticcalls.
STATICCALL executes the callee, and anything it calls, in a static context that
reverts on any state change, so a later write cannot follow a reentrant write. -/
def onlyStaticCallCEIBarriers (body : List Stmt) : Bool :=
  (Compiler.CompilationModel.stmtListCEIViolation body false).isSome &&
    (Compiler.CompilationModel.stmtListCEIViolation (body.map eraseClosedStaticCalls) false).isNone

/-- Expressions that read no persistent or transient storage, self-balance, or external call. -/
def exprStorageFree (expression : Expr) : Bool :=
  !expression.anyDeep fun
    | .storage _ | .storageAddr _ | .mapping _ _ | .mappingWord _ _ _ | .mappingPackedWord _ _ _ _
    | .mapping2 _ _ _ | .mapping2Word _ _ _ _ | .mappingUint _ _ | .mappingChain _ _
    | .structMember _ _ _ | .structMember2 _ _ _ _ | .storageArrayLength _
    | .storageArrayElement _ _ | .tload _ | .selfBalance
    | .call .. | .staticcall .. | .delegatecall ..
    | .internalCall _ _ | .externalCall _ _ | .adtTag _ _ | .adtField .. => true
    | _ => false

abbrev purePostCallExpr := exprStorageFree

/-- Statements allowed after a closed low-level call in a trailing-call body:
local bindings, memory writes (including copies of the call's return data), checks,
returns, memory reverts, reverts (including panics of checked arithmetic and forwarding
the call's return data) and further closed low-level calls, none of which reads or writes
storage or logs. (A second CALL after the first still fails the separate CEI check, since
the first CALL is not erased.) A code-hash read is not admitted: the call can change the
account world it observes (a value transfer makes an empty account exist, moving its hash
from `0` to `keccak256("")`). -/
partial def stmtAfterTrailingCall : Stmt → Bool
  | .letVar _ value | .assignVar _ value | .require value _ => exprStorageFree value
  | .mstore offset value => exprStorageFree offset && exprStorageFree value
  | .calldatacopy dest source size
  | .returndataCopy dest source size =>
      exprStorageFree dest && exprStorageFree source && exprStorageFree size
  | .revertMemory offset size => exprStorageFree offset && exprStorageFree size
  | .requireError condition _ args => exprStorageFree condition && args.all exprStorageFree
  | .ite condition yes no =>
      exprStorageFree condition && yes.all stmtAfterTrailingCall && no.all stmtAfterTrailingCall
  | .forEach _ count body => exprStorageFree count && body.all stmtAfterTrailingCall
  | .ecm mod args =>
      ((!isClosedCreate2Dynamic mod && isClosedLowLevelCall mod) || isClosedExtCodeSize mod ||
        isClosedBlockHash mod || isClosedReturnMemory mod || isClosedRevertMemory mod ||
          isClosedInvalid mod) && args.all exprStorageFree
  | .return value => exprStorageFree value
  | .returnValues values => values.all exprStorageFree
  | .returnBytes _ => true
  | .panicCode code => exprStorageFree code
  | .revertEmpty | .revertReturndata | .panic _ | .stop => true
  | _ => false

abbrev allowedPostCallStmt := stmtAfterTrailingCall

/-- Statements allowed inside a batch self-delegatecall (`multicall`) loop:
storage-free local/memory/returndata/revert statements and closed self-delegatecalls
(no arbitrary external `CALL`s, no storage reads/writes, no logs). -/
partial def stmtAfterTrailingSelfDelegate : Stmt → Bool
  | .letVar _ value | .assignVar _ value | .require value _ => exprStorageFree value
  | .mstore offset value => exprStorageFree offset && exprStorageFree value
  | .calldatacopy dest src size
  | .returndataCopy dest src size =>
      exprStorageFree dest && exprStorageFree src && exprStorageFree size
  | .revertMemory offset size => exprStorageFree offset && exprStorageFree size
  | .requireError condition _ args => exprStorageFree condition && args.all exprStorageFree
  | .ite condition yes no =>
      exprStorageFree condition && yes.all stmtAfterTrailingSelfDelegate &&
        no.all stmtAfterTrailingSelfDelegate
  | .forEach _ count body => exprStorageFree count && body.all stmtAfterTrailingSelfDelegate
  | .ecm mod args =>
      (isClosedSelfDelegateCallTo mod args || isClosedExtCodeSize mod ||
        isClosedBlockHash mod || isClosedReturnMemory mod || isClosedRevertMemory mod ||
          isClosedInvalid mod) && args.all exprStorageFree
  | .return value => exprStorageFree value
  | .returnValues values => values.all exprStorageFree
  | .returnBytes _ => true
  | .panicCode code => exprStorageFree code
  | .revertEmpty | .revertReturndata | .panic _ | .stop => true
  | _ => false

/-- `statement` or a nested body contains a closed self-delegatecall. -/
partial def stmtContainsClosedSelfDelegateCall : Stmt → Bool
  | .ecm mod args => isClosedSelfDelegateCallTo mod args
  | .ite _ yes no =>
      yes.any stmtContainsClosedSelfDelegateCall || no.any stmtContainsClosedSelfDelegateCall
  | .forEach _ _ body | .forEachSetBit _ _ body => body.any stmtContainsClosedSelfDelegateCall
  | .forEachWhile _ _ _ body => body.any stmtContainsClosedSelfDelegateCall
  | .unsafeBlock _ body => body.any stmtContainsClosedSelfDelegateCall
  | .matchAdt _ _ branches =>
      branches.any fun (_, _, body) => body.any stmtContainsClosedSelfDelegateCall
  | _ => false

/-- `statement` or a nested body contains a closed low-level `CALL`. -/
partial def stmtContainsClosedLowLevelCall : Stmt → Bool
  | .ecm mod _ => isClosedLowLevelCall mod
  | .ite _ yes no => yes.any stmtContainsClosedLowLevelCall || no.any stmtContainsClosedLowLevelCall
  | .forEach _ _ body | .forEachSetBit _ _ body => body.any stmtContainsClosedLowLevelCall
  | .forEachWhile _ _ _ body => body.any stmtContainsClosedLowLevelCall
  | .unsafeBlock _ body => body.any stmtContainsClosedLowLevelCall
  | .matchAdt _ _ branches => branches.any fun (_, _, body) => body.any stmtContainsClosedLowLevelCall
  | _ => false

/-- A statement list whose only reentrancy windows are closed low-level calls
after which only `stmtAfterTrailingCall` statements execute, or a storage-free
batch self-delegatecall loop (`multicall`). -/
partial def onlyTrailingLowLevelCallWindows : List Stmt → Bool
  | [] => true
  | statement :: rest =>
      if !Compiler.CompilationModel.stmtOpensReentrancyWindow statement then
        onlyTrailingLowLevelCallWindows rest
      else match statement with
        | .ecm mod _ =>
            if isClosedRawCalldataCopy mod || isClosedPaddedInput mod then onlyTrailingLowLevelCallWindows rest
            else !isClosedCreate2Dynamic mod && isClosedLowLevelCall mod && rest.all stmtAfterTrailingCall
        | .ite _ yes no =>
            onlyTrailingLowLevelCallWindows yes && onlyTrailingLowLevelCallWindows no &&
              rest.all stmtAfterTrailingCall
        | .forEach _ count body =>
            exprStorageFree count &&
              body.any stmtContainsClosedSelfDelegateCall &&
              body.all stmtAfterTrailingSelfDelegate &&
              rest.all stmtAfterTrailingCall
        | _ => false

abbrev onlyTrailingLowLevelCallWindow := onlyTrailingLowLevelCallWindows

/-- A body that opens a reentrancy window only through trailing closed
low-level calls. -/
def onlyTrailingCallReentrancyWindows (body : List Stmt) : Bool :=
  body.any Compiler.CompilationModel.stmtOpensReentrancyWindow &&
    onlyTrailingLowLevelCallWindows body

/-- Erase closed self-delegatecall transports so `stmtListCEIViolation` can verify
that no persistent storage writes follow them outside a storage-free `multicall` loop. -/
partial def eraseClosedSelfDelegateCalls : Stmt → Stmt
  | .ecm mod args =>
      if isClosedSelfDelegateCallTo mod args then
        .letVar (mod.resultVars.headD "") (.literal 0)
      else .ecm mod args
  | .ite cond yes no =>
      .ite cond (yes.map eraseClosedSelfDelegateCalls) (no.map eraseClosedSelfDelegateCalls)
  | .forEach name count body => .forEach name count (body.map eraseClosedSelfDelegateCalls)
  | .forEachSetBit name count body => .forEachSetBit name count (body.map eraseClosedSelfDelegateCalls)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseClosedSelfDelegateCalls)
  | .unsafeBlock reason body => .unsafeBlock reason (body.map eraseClosedSelfDelegateCalls)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseClosedSelfDelegateCalls))
  | statement => statement

/-- True when a function's only CEI conflict is a storage-free batch self-delegatecall
loop (`multicall`), with no storage reads, writes or logs following any self-delegatecall. -/
def onlySelfDelegateLoopCEIClean (body : List Stmt) : Bool :=
  (Compiler.CompilationModel.stmtListCEIViolation body false).isSome &&
    onlyTrailingCallReentrancyWindows body &&
    (Compiler.CompilationModel.stmtListCEIViolation (body.map eraseClosedSelfDelegateCalls) false).isNone

/-- `eraseClosedTransports`, and additionally replace each closed `CALL` transport
(value-free or value-bearing `YulMemoryValueCall`) by its zero-initialised result binding.
`YulMemoryDelegateCall` stays unerased so self-delegatecall remains trailing-only. What remains
after erasure is every interaction not admitted for post-CALL state access. -/
partial def eraseClosedInteractions : Stmt → Stmt
  | .ecm mod args =>
      if isClosedCallTransport mod then .letVar (mod.resultVars.headD "") (.literal 0)
      else eraseClosedTransports (.ecm mod args)
  | .ite cond yes no => .ite cond (yes.map eraseClosedInteractions) (no.map eraseClosedInteractions)
  | .forEach name count body => .forEach name count (body.map eraseClosedInteractions)
  | .forEachSetBit name bitmap body =>
      .forEachSetBit name bitmap (body.map eraseClosedInteractions)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseClosedInteractions)
  | .unsafeBlock reason body => .unsafeBlock reason (body.map eraseClosedInteractions)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseClosedInteractions))
  | statement => eraseClosedTransports statement

/-- A body that makes a closed low-level `CALL` and whose every CEI barrier and
reentrancy window is a closed `CALL` or read-only/log transport. Storage reads, storage writes
and logs may follow the call: Denote runs them against the world the callee's response committed
(`ByteExternalCall.Response.commit`, with value debit/refund for `YulMemoryValueCall`), which
an unconstrained adversary chooses freely, including by re-entering this contract, so admission
assumes nothing about the callee. Any interaction that is not a closed `CALL` transport
(including `YulMemoryDelegateCall`) keeps the body out. -/
def onlyClosedCallStateWindows (body : List Stmt) : Bool :=
  let erased := body.map eraseClosedInteractions
  body.any stmtContainsClosedLowLevelCall &&
    (Compiler.CompilationModel.stmtListCEIViolation erased false).isNone &&
    !erased.any Compiler.CompilationModel.stmtOpensReentrancyWindow

/-- True when a statement is a closed self-dispatch `address(this).delegatecall(...)`
transport whose target expression is literally `.contractAddress`. -/
def isClosedSelfDelegateStmt : Stmt → Bool
  | .ecm mod args => isClosedSelfDelegateCallTo mod args
  | _ => false

/-- True when a statement contains a closed self-dispatch `address(this).delegatecall(...)`
transport targeting `.contractAddress`. -/
partial def stmtContainsClosedSelfDelegateStmt : Stmt → Bool
  | s@(.ecm _ _) => isClosedSelfDelegateStmt s
  | .ite _ yes no =>
      yes.any stmtContainsClosedSelfDelegateStmt || no.any stmtContainsClosedSelfDelegateStmt
  | .forEach _ _ body | .forEachSetBit _ _ body | .forEachWhile _ _ _ body
  | .unsafeBlock _ body => body.any stmtContainsClosedSelfDelegateStmt
  | .matchAdt _ _ branches =>
      branches.any fun (_, _, body) => body.any stmtContainsClosedSelfDelegateStmt
  | _ => false

/-- True when a single statement node writes persistent (non-transient) storage or emits a log.
`transientFields` lists the contract's `transient` state-variable field names, whose
`setStorage*` writes lower to `TSTORE` rather than persistent `SSTORE`. -/
def stmtIsPersistentStorageWriteOrLogNode (transientFields : List String := []) : Stmt → Bool
  | .setStorage name _ | .setStorageAddr name _ | .setStorageWord name _ _ =>
      !transientFields.contains name
  | .storageArrayPush _ _ | .storageArrayPop _ | .setStorageArrayElement _ _ _
  | .setMapping _ _ _ | .setMappingWord _ _ _ _ | .setMappingPackedWord _ _ _ _ _ | .setMappingUint _ _ _
  | .setMappingChain _ _ _
  | .setMapping2 _ _ _ _ | .setMapping2Word _ _ _ _ _
  | .setStructMember _ _ _ _ | .setStructMember2 _ _ _ _ _
  | .emit _ _ | .rawLog _ _ _ => true
  | .ecm mod _ => isClosedLog mod || isClosedCreate2 mod || isClosedCreate2Dynamic mod
  | .unsafeYul fragment => !fragment.scopeEffects.storageWrites.isEmpty
  | _ => false

/-- True when no persistent (non-transient) storage write or log occurs at or after any
closed self-`delegatecall` in `stmts` (transient `tstore` / transient-field writes,
storage/transient reads, and closed `STATICCALL`/`CALL` deferred checks are permitted after
the self-`delegatecall`). -/
partial def noPersistentWriteOrLogAfterSelfDelegateList (transientFields : List String)
    (seenSelfDelegate : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest =>
      let okHere := match s with
        | .ite _ yes no =>
            noPersistentWriteOrLogAfterSelfDelegateList transientFields seenSelfDelegate yes &&
              noPersistentWriteOrLogAfterSelfDelegateList transientFields seenSelfDelegate no
        | .forEach _ _ body | .forEachSetBit _ _ body | .forEachWhile _ _ _ body
        | .unsafeBlock _ body =>
            let loopSeen := seenSelfDelegate || body.any stmtContainsClosedSelfDelegateStmt
            noPersistentWriteOrLogAfterSelfDelegateList transientFields loopSeen body
        | .matchAdt _ _ branches =>
            branches.all fun (_, _, body) =>
              noPersistentWriteOrLogAfterSelfDelegateList transientFields seenSelfDelegate body
        | _ => !(seenSelfDelegate && stmtIsPersistentStorageWriteOrLogNode transientFields s)
      okHere &&
        noPersistentWriteOrLogAfterSelfDelegateList transientFields
          (seenSelfDelegate || stmtContainsClosedSelfDelegateStmt s) rest

/-- Erase closed transports, closed `CALL` transports, and closed self-`delegatecall`
transports targeting `.contractAddress` (never arbitrary-target `YulMemoryDelegateCall`). -/
partial def eraseClosedSelfDelegateAndInteractions : Stmt → Stmt
  | s@(.ecm mod _) =>
      if isClosedSelfDelegateStmt s then .letVar (mod.resultVars.headD "") (.literal 0)
      else eraseClosedInteractions s
  | .ite cond yes no =>
      .ite cond (yes.map eraseClosedSelfDelegateAndInteractions)
        (no.map eraseClosedSelfDelegateAndInteractions)
  | .forEach name count body =>
      .forEach name count (body.map eraseClosedSelfDelegateAndInteractions)
  | .forEachSetBit name bitmap body =>
      .forEachSetBit name bitmap (body.map eraseClosedSelfDelegateAndInteractions)
  | .forEachWhile name count guard body =>
      .forEachWhile name count guard (body.map eraseClosedSelfDelegateAndInteractions)
  | .unsafeBlock reason body =>
      .unsafeBlock reason (body.map eraseClosedSelfDelegateAndInteractions)
  | .matchAdt adt scrutinee branches =>
      .matchAdt adt scrutinee (branches.map fun (tag, names, body) =>
        (tag, names, body.map eraseClosedSelfDelegateAndInteractions))
  | statement => eraseClosedTransports statement

/-- A body that performs a closed self-dispatch `address(this).delegatecall(...)` followed
only by transient resets (`tstore`), storage/transient reads, and closed transports
(`STATICCALL`/`CALL` deferred checks), with no persistent storage writes (`SSTORE`) or logs
at or after the self-`delegatecall`, and no non-closed interactions anywhere in the body.
Admitted functions carry `reentrancyAdversarial` and `solidity_post_call_state_access`. -/
def onlySelfDelegatePostCheckWindows (body : List Stmt)
    (transientFields : List String := []) : Bool :=
  let erasedSelf := body.map eraseClosedSelfDelegateAndInteractions
  body.any stmtContainsClosedSelfDelegateStmt &&
    noPersistentWriteOrLogAfterSelfDelegateList transientFields false body &&
    (Compiler.CompilationModel.stmtListCEIViolation erasedSelf false).isNone &&
    !erasedSelf.any Compiler.CompilationModel.stmtOpensReentrancyWindow

/-- True when `s` is a closed `YulMemoryDelegateCall` transport (any target). -/
def isClosedDelegateCallStmt : Stmt → Bool
  | .ecm mod _ => isClosedSelfDelegateCall mod
  | _ => false

/-- True when `s` or any nested body contains a closed `YulMemoryDelegateCall`. -/
def stmtContainsClosedDelegateCall (s : Stmt) : Bool := Stmt.anyDeep isClosedDelegateCallStmt s

mutual
/-- Storage-free statements and event logs (`Stmt.emit`, `SolidityLog`) allowed after a closed
`YulMemoryDelegateCall` (no storage/transient access, balance/codehash, or follow-up calls). -/
def stmtAfterDelegateLog : Stmt → Bool
  | .letVar _ v | .assignVar _ v | .require v _ | .return v | .panicCode v => exprStorageFree v
  | .mstore a v | .revertMemory a v => exprStorageFree a && exprStorageFree v
  | .calldatacopy d s n | .returndataCopy d s n =>
      exprStorageFree d && exprStorageFree s && exprStorageFree n
  | .requireError c _ args => exprStorageFree c && args.all exprStorageFree
  | .revertError _ args | .returnValues args => args.all exprStorageFree
  | .ite c y n => exprStorageFree c && stmtListAfterDelegateLog y && stmtListAfterDelegateLog n
  | .forEach _ n b => exprStorageFree n && stmtListAfterDelegateLog b
  | .emit _ values => values.all exprStorageFree
  | .ecm mod args => (isClosedLog mod || isClosedExtCodeSize mod ||
      isClosedReturnMemory mod || isClosedRevertMemory mod) && args.all exprStorageFree
  | .returnBytes _ | .revertEmpty | .revertReturndata | .panic _ | .stop => true
  | _ => false
def stmtListAfterDelegateLog : List Stmt → Bool
  | [] => true
  | s :: rest => stmtAfterDelegateLog s && stmtListAfterDelegateLog rest
end

mutual
/-- True when only `stmtAfterDelegateLog` runs after any closed `YulMemoryDelegateCall` and
no loop body contains a closed `YulMemoryDelegateCall`. -/
def onlyLogAfterDelegateList (seen : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest =>
      if seen then stmtAfterDelegateLog s && onlyLogAfterDelegateList true rest
      else
        let ok := match s with
          | .ite _ y n => onlyLogAfterDelegateList false y && onlyLogAfterDelegateList false n
          | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b =>
              !b.any stmtContainsClosedDelegateCall && onlyLogAfterDelegateList false b
          | .unsafeBlock _ b => onlyLogAfterDelegateList false b
          | .matchAdt _ _ bs => onlyLogAfterDelegateBranches bs
          | _ => true
        ok && onlyLogAfterDelegateList (stmtContainsClosedDelegateCall s) rest
def onlyLogAfterDelegateBranches : List (String × List String × List Stmt) → Bool
  | [] => true
  | (_, _, b) :: rest => onlyLogAfterDelegateList false b && onlyLogAfterDelegateBranches rest
end

mutual
/-- Erase closed transports, closed `CALL`s, and closed `YulMemoryDelegateCall`s (any target). -/
def eraseClosedDelegate : Stmt → Stmt
  | s@(.ecm mod _) =>
      if isClosedDelegateCallStmt s then .letVar (mod.resultVars.headD "") (.literal 0)
      else eraseClosedInteractions s
  | .ite c y n => .ite c (eraseClosedDelegateList y) (eraseClosedDelegateList n)
  | .forEach n c b => .forEach n c (eraseClosedDelegateList b)
  | .forEachSetBit n b body => .forEachSetBit n b (eraseClosedDelegateList body)
  | .forEachWhile n c g b => .forEachWhile n c g (eraseClosedDelegateList b)
  | .unsafeBlock r b => .unsafeBlock r (eraseClosedDelegateList b)
  | .matchAdt a s bs => .matchAdt a s (eraseClosedDelegateBranches bs)
  | statement => eraseClosedTransports statement
def eraseClosedDelegateList : List Stmt → List Stmt
  | [] => []
  | s :: rest => eraseClosedDelegate s :: eraseClosedDelegateList rest
def eraseClosedDelegateBranches :
    List (String × List String × List Stmt) → List (String × List String × List Stmt)
  | [] => []
  | (tag, names, b) :: rest =>
      (tag, names, eraseClosedDelegateList b) :: eraseClosedDelegateBranches rest
end

/-- Body with a closed `YulMemoryDelegateCall` (any target) followed only by storage-free
statements and logs (`Stmt.emit` / `SolidityLog`), no delegatecall loops, and all interactions
closed. Admitted functions carry `reentrancyAdversarial` and `solidity_post_call_state_access`. -/
def onlyClosedPostDelegateLogWindows (body : List Stmt) : Bool :=
  let erasedDelegate := eraseClosedDelegateList body
  body.any stmtContainsClosedDelegateCall &&
    onlyLogAfterDelegateList false body &&
    (Compiler.CompilationModel.stmtListCEIViolation erasedDelegate false).isNone &&
    !erasedDelegate.any Compiler.CompilationModel.stmtOpensReentrancyWindow

/-- True when an external call module uses a closed byte-transport descriptor
that may read or advance the Solidity free-memory pointer at address `0x40`. -/
def ecmRequiresFreePointerInit (mod : Compiler.ECM.ExternalCallModule) : Bool :=
  mod.byteTransport.isSome

mutual

/-- True when a statement or any nested branch/loop body invokes a byte-transport
external call module (`mod.byteTransport.isSome`). -/
def stmtRequiresFreePointerInit : Stmt → Bool
  | .ecm mod _ => ecmRequiresFreePointerInit mod
  | .ite _ yes no =>
      stmtListRequiresFreePointerInit yes || stmtListRequiresFreePointerInit no
  | .forEach _ _ body => stmtListRequiresFreePointerInit body
  | .forEachSetBit _ _ body => stmtListRequiresFreePointerInit body
  | .forEachWhile _ _ _ body => stmtListRequiresFreePointerInit body
  | .unsafeBlock _ body => stmtListRequiresFreePointerInit body
  | .matchAdt _ _ branches =>
      stmtBranchesRequireFreePointerInit branches
  | _ => false

/-- True when any statement in `stmts` invokes a byte-transport external call module. -/
def stmtListRequiresFreePointerInit : List Stmt → Bool
  | [] => false
  | s :: rest => stmtRequiresFreePointerInit s || stmtListRequiresFreePointerInit rest

/-- Helper over ADT match branches for `stmtRequiresFreePointerInit`. -/
def stmtBranchesRequireFreePointerInit : List (String × List String × List Stmt) → Bool
  | [] => false
  | (_, _, body) :: rest =>
      stmtListRequiresFreePointerInit body || stmtBranchesRequireFreePointerInit rest

end

@[simp] theorem stmtListRequiresFreePointerInit_nil :
    stmtListRequiresFreePointerInit [] = false := rfl

@[simp] theorem stmtListRequiresFreePointerInit_cons (s : Stmt) (rest : List Stmt) :
    stmtListRequiresFreePointerInit (s :: rest) =
      (stmtRequiresFreePointerInit s || stmtListRequiresFreePointerInit rest) := rfl

@[simp] theorem stmtRequiresFreePointerInit_ecm (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) :
    stmtRequiresFreePointerInit (.ecm mod args) = mod.byteTransport.isSome := rfl

end Compiler.CompilationModel.SolidityImport
