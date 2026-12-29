import Compiler.SolidityImport.Transactions

/-! Access instrumentation for scalar and mapping Denote bodies. Unsupported
forms fail before they can be reported as observed. Execution itself always
uses `Denote.execStmt`; this module does not reimplement arithmetic or writes. -/
namespace Compiler.CompilationModel.SolidityImport.Transactions
open Denote Verity.Core

private def fieldKey (field : Field) (slot : Nat) : Verity.StorageKey :=
  if field.isTransient then .transient (wordNormalize slot) else .slot (wordNormalize slot)

private def mappingMemberKeys (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (name memberName : String) (keys : List Expr)
    (writing : Bool) : Except String (List Verity.StorageKey) := do
  let some (field, slot) := findFieldWithResolvedSlot fields name
    | throw s!"unknown observed mapping {name}"
  let some members := findStructMembers fields name
    | throw s!"observed mapping {name} has no member layout"
  let some member := findStructMember members memberName
    | throw s!"unknown observed mapping member {name}.{memberName}"
  let values ← keys.mapM fun key => do
    let some value := evalExpr oracle fields state key
      | throw "mapping observation could not evaluate a key"
    pure value
  let slots ← if writing then do
      let some slots := findFieldWriteSlots fields name
        | throw s!"unknown observed mapping write slots for {name}"
      pure slots
    else pure [slot]
  return slots.map fun base =>
    fieldKey field (values.foldl oracle.mappingSlot base + member.wordOffset)

def expressionAccesses (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) : Expr → Except String (List Verity.StorageKey)
  | .literal _ | .param _ | .localVar _ => .ok []
  -- A deployment's immutable is code, not storage.
  | .immutable _ => .ok []
  | .caller | .contractAddress | .msgValue | .selfBalance | .txOrigin | .baseFee | .gasPrice | .blockTimestamp | .blockNumber | .chainid | .calldatasize | .returndataSize => .ok []
  | .storage name => do
      let some (field, slot) := findFieldWithResolvedSlot fields name
        | throw s!"unknown observed field {name}"
      return [fieldKey field slot]
  | .add left right | .sub left right | .mul left right | .div left right | .mod left right
  | .shl left right | .shr left right | .sar left right | .keccak256 left right
  | .bitAnd left right | .bitOr left right | .bitXor left right | .eq left right | .lt left right
  | .gt left right | .le left right | .ge left right
  | .slt left right | .sgt left right | .sdiv left right | .smod left right
  | .byte left right | .signextend left right => do
      return (← expressionAccesses oracle fields state left) ++ (← expressionAccesses oracle fields state right)
  | .calldataload value | .mload value | .returndataOptionalBoolAt value => expressionAccesses oracle fields state value
  | .tload value => do
      let reads ← expressionAccesses oracle fields state value
      let some slot := evalExpr oracle fields state value
        | throw "transient load observation could not evaluate the slot"
      return reads ++ [.transient (wordNormalize slot)]
  | .bitNot value | .logicalNot value => expressionAccesses oracle fields state value
  | .externalCall name [left, right] =>
      if name == builtinExpName then do
        return (← expressionAccesses oracle fields state left) ++ (← expressionAccesses oracle fields state right)
      else
        .error s!"unsupported storage observation expression: {repr (Expr.externalCall name [left, right])}"
  | .structMember name key member => do
      let reads ← expressionAccesses oracle fields state key
      return reads ++ (← mappingMemberKeys oracle fields state name member [key] false)
  | .structMember2 name key1 key2 member => do
      let reads1 ← expressionAccesses oracle fields state key1
      let reads2 ← expressionAccesses oracle fields state key2
      return reads1 ++ reads2 ++ (← mappingMemberKeys oracle fields state name member [key1, key2] false)
  | .storageArrayElement name slotExpr => do
      let reads ← expressionAccesses oracle fields state slotExpr
      let some (field, _) := findFieldWithResolvedSlot fields name
        | throw s!"unknown observed field {name}"
      unless field.ty == .uint256 do
        throw s!"unsupported storage observation field type for {name}"
      let some slot := evalExpr oracle fields state slotExpr
        | throw "computed slot observation could not evaluate the slot"
      return reads ++ [fieldKey field slot]
  | expression => .error s!"unsupported storage observation expression: {repr expression}"

def statementAccesses (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (statement : Stmt)
    (events : List EventDef := []) : Except String (List Verity.StorageKey) :=
  match statement with
  | .letVar _ value | .assignVar _ value | .return value | .panicCode value =>
      expressionAccesses oracle fields state value
  | .mstore address value | .revertMemory address value => do
      return (← expressionAccesses oracle fields state address) ++
        (← expressionAccesses oracle fields state value)
  | .tstore address value => do
      let addressReads ← expressionAccesses oracle fields state address
      let valueReads ← expressionAccesses oracle fields state value
      let some slot := evalExpr oracle fields state address
        | throw "transient store observation could not evaluate the slot"
      return addressReads ++ valueReads ++ [.transient (wordNormalize slot)]
  | .ecm mod args => do
      match mod.byteTransport with
      | some .rawCalldataCopy =>
          unless state.rawCalldata.isSome do throw "whole calldata copy requires a raw frame"
          return (← args.mapM (expressionAccesses oracle fields state)).flatten
      | some (.paddedCalldataInput _) =>
          unless state.rawCalldata.isSome do throw "padded calldata input requires a raw frame"
          return (← args.mapM (expressionAccesses oracle fields state)).flatten
      | some (.rawCalldataAppend _) =>
          unless state.rawCalldata.isSome do throw "whole calldata append requires a raw frame"
          return (← args.mapM (expressionAccesses oracle fields state)).flatten
      | some (.create2 _) | some (.log _ _) | some (.extCodeSize _) | some (.extCodeHash _)
      | some (.extCodeCopy _) | some .returnMemory | some .returnRawMemory
      | some .revertMemory =>
          -- CREATE2, LOG, EXTCODESIZE, EXTCODEHASH, EXTCODECOPY, RETURN and REVERT touch no
          -- persistent slot of any account here: the created account's storage is empty and
          -- only its code is committed; code reads see only the account's code.
          return (← args.mapM (expressionAccesses oracle fields state)).flatten
      | some (.optionalBoolCall resultVar selector numWordArgs) =>
          let preparation ← prepareByteWordCall .call oracle fields state resultVar selector
            numWordArgs args (bumpBeforeCall := false)
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteOptionalBoolCall oracle fields state mod resultVar selector
            numWordArgs args
          return reads.flatten ++ touched
      | some (.callBytesUint256 resultVar selector) =>
          let preparation ← prepareByteBytesCall oracle fields state resultVar selector args
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteCallBytesUint256 oracle fields state mod resultVar selector args
          return reads.flatten ++ touched
      | some (.callBytesBool resultVar selector) =>
          let preparation ← prepareByteBytesCall oracle fields state resultVar selector args
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteCallBytesBool oracle fields state mod resultVar selector args
          return reads.flatten ++ touched
      | some (.yulMemoryCall isStatic resultVar) =>
          let reads ← args.mapM (expressionAccesses oracle fields state)
          let (_, touched) ← executeByteYulMemoryCall oracle fields state mod isStatic resultVar args
          return reads.flatten ++ touched
      | some (.yulMemoryValueCall resultVar) =>
          let reads ← args.mapM (expressionAccesses oracle fields state)
          let (_, touched) ← executeByteYulMemoryValueCall oracle fields state mod resultVar args
          return reads.flatten ++ touched
      | some (.create2Dynamic resultVar) =>
          let reads ← args.mapM (expressionAccesses oracle fields state)
          let (_, touched) ← executeByteCreate2Dynamic oracle fields state mod resultVar args
          return reads.flatten ++ touched
      | some (.yulMemoryDelegateCall resultVar) =>
          let reads ← args.mapM (expressionAccesses oracle fields state)
          let (_, touched) ← executeByteYulMemoryDelegateCall oracle fields state mod resultVar args
          return reads.flatten ++ touched
      | some (.staticBool resultVar selector numStaticArgs) =>
          let preparation ← prepareByteStaticCall oracle fields state resultVar selector numStaticArgs args
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteStaticBoolCall oracle fields state mod resultVar selector numStaticArgs args
          return reads.flatten ++ touched
      | some (.staticBytesUint256 resultVar selector) =>
          let preparation ← prepareByteStaticBytesCall oracle fields state resultVar selector args
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteStaticBytesUint256Call oracle fields state mod resultVar selector args
          return reads.flatten ++ touched
      | some (.staticBytesBool resultVar selector) =>
          let preparation ← prepareByteStaticBytesCall oracle fields state resultVar selector args
          let reads ← preparation.reads.mapM fun (input, expr) =>
            expressionAccesses oracle fields input expr
          let (_, touched) ← executeByteStaticBytesBoolCall oracle fields state mod resultVar selector args
          return reads.flatten ++ touched
      | _ => pure ()
      let some (.staticUint256 resultVar selector numStaticArgs) := mod.byteTransport
        | throw "unsupported legacy ECM storage observation"
      let preparation ← prepareByteStaticCall oracle fields state resultVar selector numStaticArgs args
      let reads ← preparation.reads.mapM fun (input, expr) =>
        expressionAccesses oracle fields input expr
      let (_, touched) ← executeByteStaticCall oracle fields state mod resultVar selector numStaticArgs args
      return reads.flatten ++ touched
  | .calldatacopy destination source size
  | .returndataCopy destination source size => do
      return (← [destination, source, size].mapM (expressionAccesses oracle fields state)).flatten
  | .revertEmpty | .revertReturndata | .stop | .returnBytes _ => pure []
  | .returnValues values => do
      return (← values.mapM (expressionAccesses oracle fields state)).flatten
  | .panic _ => .ok []
  | .emit name values => do
      let [definition] := events.filter (·.name == name)
        | throw s!"observed event must resolve uniquely: {name}"
      unless definition.params.length == values.length do throw "event argument count differs"
      let signedScalar (ty : ParamType) : Bool := match ty with
        | .int256 => true
        | .intN bits => 0 < bits && bits < 256 && bits % 8 == 0
        | _ => false
      unless definition.params.all (fun p => (Denote.errorScalarType p.ty).isSome ||
          p.ty == .bytesN 4 || p.ty == .bytesN 1 || signedScalar p.ty) do
        throw "unsupported event observation parameter type"
      unless (definition.params.filter (fun p => p.kind == .indexed)).length ≤ 3 do
        throw "event has more than three indexed parameters"
      return (← values.mapM (expressionAccesses oracle fields state)).flatten
  | .setStorage name value => do
      let reads ← expressionAccesses oracle fields state value
      let some (field, _) := findFieldWithResolvedSlot fields name
        | throw s!"unknown observed field {name}"
      let some slots := findFieldWriteSlots fields name
        | throw s!"unknown observed write slots for {name}"
      return reads ++ slots.map (fieldKey field)
  | .setStorageArrayElement name slotExpr value => do
      let slotReads ← expressionAccesses oracle fields state slotExpr
      let valueReads ← expressionAccesses oracle fields state value
      let some (field, _) := findFieldWithResolvedSlot fields name
        | throw s!"unknown observed field {name}"
      unless field.ty == .uint256 do
        throw s!"unsupported storage observation field type for {name}"
      let some slot := evalExpr oracle fields state slotExpr
        | throw "computed slot observation could not evaluate the slot"
      return slotReads ++ valueReads ++ [fieldKey field slot]
  | .setStructMember name key member value => do
      let keyReads ← expressionAccesses oracle fields state key
      let valueReads ← expressionAccesses oracle fields state value
      return keyReads ++ valueReads ++ (← mappingMemberKeys oracle fields state name member [key] true)
  | .setStructMember2 name key1 key2 member value => do
      let keyReads1 ← expressionAccesses oracle fields state key1
      let keyReads2 ← expressionAccesses oracle fields state key2
      let valueReads ← expressionAccesses oracle fields state value
      return keyReads1 ++ keyReads2 ++ valueReads ++
        (← mappingMemberKeys oracle fields state name member [key1, key2] true)
  | statement => .error s!"unsupported storage observation statement: {repr statement}"

/-- The accesses of one outlined helper call `(name, argument words, caller state)`. The default
refuses, so a caller that supplies no observer never reports a helper's accesses as empty. -/
abbrev HelperObserver := String → List Nat → DenoteState → Except String (List Verity.StorageKey)

def noHelperObserver : HelperObserver := fun name _ _ =>
  .error s!"unsupported storage observation of internal helper {name}"

structure AccessResult where
  outcome : StmtOutcome
  touched : List Verity.StorageKey

/-- Observe the same executed iterations as `Denote.execForEachLoop`. The body
outcome and state advancement come from Denote itself; unsupported observation
is an error. Accesses before early return or revert remain in the trace. -/
def forEachAccesses (varName : String)
    (observeBody : DenoteState → Except String (List Verity.StorageKey))
    (runBody : DenoteState → StmtOutcome) :
    DenoteState → Nat → Nat → Except String (List Verity.StorageKey)
  | _, _, 0 => pure []
  | state, index, remaining + 1 => do
      let loopState :=
        { state with bindings := bindValue state.bindings varName (wordNormalize index) }
      let accesses ← observeBody loopState
      match runBody loopState with
      | .continue next =>
          return accesses ++ (← forEachAccesses varName observeBody runBody next (index + 1) remaining)
      | _ => return accesses

/-- Observe the same guard checks and executed iterations as
`Denote.execForEachWhileLoop`. Each iteration check observes the guard; once
the guard is zero or `remaining` reaches zero, the body is not observed. -/
def forEachWhileAccesses (varName : String)
    (observeGuard : DenoteState → Except String (List Verity.StorageKey))
    (evalGuard : DenoteState → Option Nat)
    (observeBody : DenoteState → Except String (List Verity.StorageKey))
    (runBody : DenoteState → StmtOutcome) :
    DenoteState → Nat → Nat → Except String (List Verity.StorageKey)
  | state, _, 0 => do
      let guardReads ← observeGuard state
      let some _ := evalGuard state
        | throw "loop observation could not evaluate the guard"
      return guardReads
  | state, index, remaining + 1 => do
      let guardReads ← observeGuard state
      let some guardValue := evalGuard state
        | throw "loop observation could not evaluate the guard"
      if guardValue == 0 then
        return guardReads
      else
        let loopState :=
          { state with bindings := bindValue state.bindings varName (wordNormalize index) }
        let accesses ← observeBody loopState
        match runBody loopState with
        | .continue next =>
            return guardReads ++ accesses ++
              (← forEachWhileAccesses varName observeGuard evalGuard observeBody runBody
                next (index + 1) remaining)
        | _ => return guardReads ++ accesses

mutual

/-- Error arguments are evaluated only on the failing Denote branch. Observe
that branch using the same evaluator, retaining condition reads in either case.
The accepted expressions remain the explicit scalar access subset above. -/
def observedStatementAccesses (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (statement : Stmt) (events : List EventDef)
    (helpers : HelperObserver := noHelperObserver) :
    Except String (List Verity.StorageKey) := do
  match statement with
  | .ite condition yes no => do
      let reads ← expressionAccesses oracle fields state condition
      match evalExpr oracle fields state condition with
      | none => throw "conditional observation could not evaluate the condition"
      | some value =>
          if value != 0 then
            return reads ++ (← observedBodyAccesses oracle fields state yes events helpers)
          else
            return reads ++ (← observedBodyAccesses oracle fields state no events helpers)
  | .forEach varName count body => do
      let reads ← expressionAccesses oracle fields state count
      let some bound := evalExpr oracle fields state count
        | throw "loop observation could not evaluate the count"
      let initial := { state with bindings := bindValue state.bindings varName (wordNormalize 0) }
      let accesses ← forEachAccesses varName
        (fun loopState => observedBodyAccesses oracle fields loopState body events helpers)
        (fun loopState => execStmtList oracle fields loopState body) initial 0 bound
      return reads ++ accesses
  | .forEachWhile varName count guard body => do
      let reads ← expressionAccesses oracle fields state count
      let some bound := evalExpr oracle fields state count
        | throw "loop observation could not evaluate the count"
      let initial := { state with bindings := bindValue state.bindings varName (wordNormalize 0) }
      let accesses ← forEachWhileAccesses varName
        (fun loopState => expressionAccesses oracle fields loopState guard)
        (fun loopState => evalExpr oracle fields loopState guard)
        (fun loopState => observedBodyAccesses oracle fields loopState body events helpers)
        (fun loopState => execStmtList oracle fields loopState body) initial 0 bound
      return reads ++ accesses
  | .require condition _ => expressionAccesses oracle fields state condition
  | .requireError condition _ arguments =>
      let reads ← expressionAccesses oracle fields state condition
      match evalExpr oracle fields state condition with
      | some 0 => return reads ++ (← arguments.mapM (expressionAccesses oracle fields state)).flatten
      | some _ | none => return reads
  | .revertError _ arguments =>
      return (← arguments.mapM (expressionAccesses oracle fields state)).flatten
  | .internalCall name arguments | .internalCallAssign _ name arguments => do
      let reads ← arguments.mapM (expressionAccesses oracle fields state)
      let some values := evalExprList oracle fields state arguments
        | throw "internal call observation could not evaluate the arguments"
      return reads.flatten ++ (← helpers name values state)
  | _ => statementAccesses oracle fields state statement events

/-- Follow only executed statements, retaining accesses before a stop or revert.
State advancement uses the original Denote executor. -/
def observedBodyAccesses (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (body : List Stmt) (events : List EventDef)
    (helpers : HelperObserver := noHelperObserver) :
    Except String (List Verity.StorageKey) := do
  match body with
  | [] => return []
  | head :: tail =>
      let accesses ← observedStatementAccesses oracle fields state head events helpers
      match execStmt oracle fields state head with
      | .continue next =>
          return accesses ++ (← observedBodyAccesses oracle fields next tail events helpers)
      | _ => return accesses

end

/-- Observe the helper bodies `Denote.buildInternalCallHandler` runs: the same helper, bindings,
frame and fuel. It reports accesses only; the call's outcome always comes from that handler. -/
def buildHelperObserver (oracle : DenoteOracle) (spec : CompilationModel) (selector : Nat)
    (immutables : String → Verity.Core.Uint256) (byteCalls : ByteCallEnvironment) :
    Nat → HelperObserver
  | 0, name, _, _ => .error s!"internal helper {name} is called past the depth limit"
  | fuel + 1, name, args, caller => do
      let some fn := spec.functions.find? (fun f => f.isInternal && f.name == name)
        | throw s!"unknown internal helper {name}"
      unless args.length == fn.params.length do
        throw s!"internal helper {name} is called with {args.length} arguments"
      let callee : DenoteState :=
        { world := caller.world
          immutable := immutables
          bindings := (fn.params.map (·.name)).zip (args.map wordNormalize)
          selector := selector
          errors := spec.errors
          byteCallAdversary := byteCalls.adversary
          byteCallGas := byteCalls.gas
          selfDelegate := byteCalls.selfDelegate
          internalCall := some
            (buildInternalCallHandler oracle spec selector immutables byteCalls fuel) }
      observedBodyAccesses oracle (effectiveFields spec) callee fn.body spec.events
        (buildHelperObserver oracle spec selector immutables byteCalls fuel)

/-- The two halves of outlined helper calls in a traced frame: what `Denote` runs and what is
observed. Empty for a model without helpers, as in `Denote.denoteFunction`. -/
structure HelperCalls where
  handler : Option InternalCallHandler := none
  observer : HelperObserver := noHelperObserver

def helperCalls (oracle : DenoteOracle) (spec : CompilationModel) (selector : Nat)
    (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) : HelperCalls :=
  if spec.functions.any (·.isInternal) then
    { handler := some (buildInternalCallHandler oracle spec selector immutables byteCalls
        defaultInternalCallFuel)
      observer := buildHelperObserver oracle spec selector immutables byteCalls
        defaultInternalCallFuel }
  else {}

/-- Keep accesses made before a revert, including writes rolled back later.
Only the continuation case executes another statement. -/
def traceStraightLine (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (body : List Stmt) (events : List EventDef := [])
    (helpers : HelperObserver := noHelperObserver) : Except String AccessResult :=
  match body with
  | [] => .ok ⟨.continue state, []⟩
  | statement :: rest => do
      let accesses ← observedStatementAccesses oracle fields state statement events helpers
      let outcome := execStmt oracle fields state statement
      match outcome with
      | .continue next =>
          let result ← traceStraightLine oracle fields next rest events helpers
          return ⟨result.outcome, accesses ++ result.touched⟩
      | stopped => return ⟨stopped, accesses⟩

structure TracedFrameResult where
  frame : FrameResult
  touched : List Verity.StorageKey

/-- Traced counterpart of `Denote.buildSelfDelegateHandler`: runs the same in-place
self-`delegatecall` dispatch via `traceStraightLine` (which agrees with `execStmtList` by
`traceStraightLine_agrees`), returning every storage key touched inside the child frame and
any nested external calls it makes. -/
def buildTracedSelfDelegateHandler (oracle : DenoteOracle) (spec : CompilationModel)
    (dispatchTable : List (Nat × FunctionSpec)) (hasFallbackOrReceive : Bool)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0)
    (byteCalls : ByteCallEnvironment := {}) : Nat → SelfDelegateHandler
  | 0, _, _ => .error "self-delegatecall recursion depth exceeded"
  | fuel + 1, payload, callerWorld =>
      match decodeSubcallPayload payload with
      | none =>
          if hasFallbackOrReceive then
            .error "self-delegatecall fallback/receive dispatch unsupported"
          else
            .ok (false, callerWorld, [], [])
      | some (selector, args) =>
          match dispatchTable.filter (·.1 == selector) with
          | [] =>
              if hasFallbackOrReceive then
                .error "self-delegatecall fallback/receive dispatch unsupported"
              else
                .ok (false, callerWorld, [], [])
          | [(_, fn)] =>
              if !fn.isPayable && callerWorld.msgValue.val != 0 then
                .ok (false, callerWorld, [], [])
              else
              let minHead := paramHeadSizeList (fn.bindingParams.map (·.ty))
              if !fn.bindingParams.isEmpty && payload.length < 4 + minHead then
                .ok (false, callerWorld, [], [])
              else
                match bindExternalParams selector fn.bindingParams args with
                | none => .ok (false, callerWorld, [], [])
                | some bindings => do
                    let childWorld := selfDelegateChildWorld callerWorld selector args payload.length
                    let childHandler := buildTracedSelfDelegateHandler oracle spec dispatchTable
                      hasFallbackOrReceive immutables byteCalls fuel
                    let helpers := helperCalls oracle spec selector byteCalls immutables
                    let childState : DenoteState :=
                      { world := childWorld
                        immutable := immutables
                        bindings := bindings
                        selector := selector
                        errors := spec.errors
                        byteCallAdversary := byteCalls.adversary
                        byteCallGas := byteCalls.gas
                        selfDelegate := some childHandler
                        internalCall := helpers.handler }
                    let traced ← traceStraightLine oracle (effectiveFields spec)
                      childState fn.body spec.events helpers.observer
                    let (ok, postWorld, data) ← selfDelegateChildOutcome callerWorld traced.outcome
                    return (ok, postWorld, data, traced.touched.eraseDups)
          | _ :: _ :: _ => .error "ambiguous self-delegatecall selector"

/-- Execute and retain accesses even when the frame rolls back. The frame holds the call's value
(`enterFrame`); a reverting frame rolls back to `beginTransaction world`, the world before the
value moved. The returned world is suitable as the persistent input to the next transaction. -/
def executeTracedBody (oracle : DenoteOracle) (fields : List Field)
    (world : Verity.ContractState) (bindings : Env) (body : List Stmt)
    (events : List EventDef := []) (errors : List ErrorDef := []) (selector : Nat := 0)
    (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) (helpers : HelperCalls := {}) :
    Except String TracedFrameResult := do
  let initial := beginTransaction world
  let traced ← traceStraightLine oracle fields
    { world := enterFrame world, bindings, errors, selector, immutable := immutables,
      byteCallAdversary := byteCalls.adversary, byteCallGas := byteCalls.gas,
      selfDelegate := byteCalls.selfDelegate, internalCall := helpers.handler }
    body events helpers.observer
  let frame ← finishFrame initial traced.outcome
  return ⟨frame, traced.touched⟩

/-- Trace a body from an already-prepared frame state. Unlike `executeTracedBody`, the frame's own
fields — the raw calldata view and the selector the dispatcher chose — survive into the trace: only
the world is finished, rolling back to `rollbackWorld` on revert (which defaults to `state.world`,
and for value-bearing top-level raw calls is the world before `msg.value` was credited). -/
def executeTracedBodyFrom (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (body : List Stmt) (events : List EventDef := [])
    (rollbackWorld : Verity.ContractState := state.world) :
    Except String TracedFrameResult := do
  let traced ← traceStraightLine oracle fields state body events
  let frame ← finishFrame rollbackWorld traced.outcome
  return ⟨frame, traced.touched⟩

/-- A successful access trace preserves the complete Denote outcome, including
its final world and exact revert payload. No observable projection is erased. -/
theorem traceStraightLine_agrees (oracle : DenoteOracle) (fields : List Field)
    (events : List EventDef) (helpers : HelperObserver)
    (state : DenoteState) (body : List Stmt) (result : AccessResult)
    (h : traceStraightLine oracle fields state body events helpers = .ok result) :
    result.outcome = execStmtList oracle fields state body := by
  induction body generalizing state result with
  | nil =>
      simp [traceStraightLine] at h
      cases h
      rfl
  | cons statement rest ih =>
      cases ha : observedStatementAccesses oracle fields state statement events helpers with
      | error reason => simp [traceStraightLine, ha, bind, Except.bind] at h
      | ok accesses =>
          cases he : execStmt oracle fields state statement with
          | «continue» next =>
              cases hr : traceStraightLine oracle fields next rest events helpers with
              | error reason => simp [traceStraightLine, ha, he, hr, bind, Except.bind] at h
              | ok tail =>
                  simp [traceStraightLine, ha, he, hr, bind, Except.bind, pure, Except.pure] at h
                  cases h
                  simpa [execStmtList, he] using ih next tail hr
          | stop final =>
              simp [traceStraightLine, ha, he, bind, Except.bind, pure, Except.pure] at h
              cases h
              simp [execStmtList, he]
          | «return» value final =>
              simp [traceStraightLine, ha, he, bind, Except.bind, pure, Except.pure] at h
              cases h
              simp [execStmtList, he]
          | revert =>
              simp [traceStraightLine, ha, he, bind, Except.bind, pure, Except.pure] at h
              cases h
              simp [execStmtList, he]
          | revertWithData bytes =>
              simp [traceStraightLine, ha, he, bind, Except.bind, pure, Except.pure] at h
              cases h
              simp [execStmtList, he]

end Compiler.CompilationModel.SolidityImport.Transactions
