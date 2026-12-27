import Verity.Core.Model.Denote

/-!
# Denotation coverage certificate for Solidity slices

The Solidity-slice importer (`Compiler/SolidityImport`) emits only a small,
explicitly listed fragment of the deep `CompilationModel`.  This module is the
machine-checked side of that contract:

* `exprCovered` / `executableStmtCovered` / `executableStmtListCovered` are the decidable
  whitelists of `Expr` / `Stmt` constructors the importer may emit.  A
  constructor is whitelisted only when `Compiler.CompilationModel.Denote`
  gives it a dedicated arm — never the catch-all `none` / `.revert` fallback.
* For every whitelisted constructor, an `*_arm` theorem pins the exact
  denotation equation by `rfl`.  If the corresponding `Denote` arm is removed
  or its meaning changes, the pin stops compiling, so the whitelist cannot
  silently drift away from the semantics.

The importer refuses to register a slice whose body fails `executableStmtListCovered`,
and registers the passing verdict as a theorem proved by `decide`.

This predicate is deliberately *not* `SupportedFunction`: that predicate is
the Denote↔IR raccord boundary (it rejects `panic`, `returnValues`, ...),
while this one characterizes the compiler-free `Denote` execution path only.
-/

namespace Compiler.CompilationModel.SolidityImport

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote

/-! ## Expression whitelist -/

/-- Expressions the slice importer may emit, mirrored against
`Denote.evalExpr`.  Every `true` case has a dedicated arm there; every other
constructor (including `paramDynamicMember*`, `paramDynamicStaticComposite`,
`mulDiv512*`, raw calls, `internalCall`, `intrinsic`, `forkIfAtLeast`, ADTs,
`arrayElementWord`, `mappingChain`, and any future constructor) is rejected. -/
def exprCovered : Expr → Bool
  | .calldataload offset | .mload offset | .tload offset => exprCovered offset
  | .calldatasize => true
  | .literal _ => true
  | .param _ => true
  | .storage _ => true
  | .localVar _ => true
  | .blockTimestamp => true
  | .blockNumber | .chainid | .caller | .contractAddress | .msgValue | .selfBalance | .txOrigin | .baseFee | .gasPrice => true
  | .immutable _ => true
  | .returndataSize => true
  | .structMember _ key _ => exprCovered key
  | .structMember2 _ key1 key2 _ => exprCovered key1 && exprCovered key2
  | .storageArrayElement _ index => exprCovered index
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .slt a b | .sgt a b | .sdiv a b | .smod a b | .sar a b
  | .byte a b | .signextend a b
  | .lt a b | .gt a b | .le a b | .ge a b | .eq a b
  | .shl a b | .shr a b | .keccak256 a b | .bitAnd a b | .bitOr a b | .bitXor a b => exprCovered a && exprCovered b
  | .bitNot a | .logicalNot a => exprCovered a
  | .externalCall name [base, exponent] =>
      name == builtinExpName && exprCovered base && exprCovered exponent
  | _ => false

/-- Every expression in the list is covered. -/
def exprListCovered : List Expr → Bool
  | [] => true
  | e :: es => exprCovered e && exprListCovered es

/-! ## Statement whitelist -/

mutual

/-- Read-only statements, mirrored against `Denote.execStmt`.
Multi-value returns are covered: `Stmt.returnValues` records the resolved words
in `DenoteState.observedReturnWords` and finishes with `.stop`. -/
def stmtCovered : Stmt → Bool
  | .letVar _ value => exprCovered value
  | .assignVar _ value => exprCovered value
  | .ite cond thenBranch elseBranch =>
      exprCovered cond && stmtListCovered thenBranch && stmtListCovered elseBranch
  | .panic _ => true
  | .require condition _ => exprCovered condition
  | .requireError condition _ args => exprCovered condition && exprListCovered args
  | .returnValues args => exprListCovered args
  | _ => false

/-- Every statement in the list is covered. -/
def stmtListCovered : List Stmt → Bool
  | [] => true
  | s :: ss => stmtCovered s && stmtListCovered ss

end

mutual
  /-- Statements admitted in a loop whose ABI memory header is hoisted.
  Explicit memory writes and unknown/call constructors are excluded, recursively. -/
  def abiHeaderPreservingStmt : Stmt → Bool
    | .tstore offset value => exprCovered offset && exprCovered value
    | .forEach _ count body => exprCovered count && abiHeaderPreservingList body
    | .forEachWhile _ count guard body =>
        exprCovered count && exprCovered guard && abiHeaderPreservingList body
    | .ite condition yes no =>
        exprCovered condition && abiHeaderPreservingList yes && abiHeaderPreservingList no
    | .panicCode code => exprCovered code
    | .revertEmpty | .revertReturndata | .stop => true
    | .emit _ args => exprListCovered args
    | .setStorage _ value => exprCovered value
    | .setStructMember _ key _ value => exprCovered key && exprCovered value
    | .setStructMember2 _ key1 key2 _ value =>
        exprCovered key1 && exprCovered key2 && exprCovered value
    | statement => stmtCovered statement
  def abiHeaderPreservingList : List Stmt → Bool
    | [] => true
    | head :: tail => abiHeaderPreservingStmt head && abiHeaderPreservingList tail
end

/-- The only admitted External Call Module: the closed Solidity typed-interface
`staticcall` with one `uint256` return. Its Denote arm runs the byte transport
against the explicit adversary; metadata must equal the canonical module, so the
data descriptor rather than an opaque closure fixes both Denote and compilation. -/
def staticUint256Covered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.staticUint256 resultVar selector numStaticArgs) =>
      mod == Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs &&
        decide (selector < 2 ^ 32) && args.length == numStaticArgs + 1 && exprListCovered args
  | _ => false

def staticBoolCovered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.staticBool resultVar selector numStaticArgs) =>
      mod == Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs &&
        decide (selector < 2 ^ 32) && args.length == numStaticArgs + 1 && exprListCovered args
  | _ => false

def staticBytesUint256Covered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.staticBytesUint256 resultVar selector) =>
      mod == Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector &&
        decide (selector < 2 ^ 32) && args.length == 3 && exprListCovered args
  | _ => false

def staticBytesBoolCovered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.staticBytesBool resultVar selector) =>
      mod == Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector &&
        decide (selector < 2 ^ 32) && args.length == 3 && exprListCovered args
  | _ => false

def callBytesUint256Covered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.callBytesUint256 resultVar selector) =>
      mod == Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector &&
        decide (selector < 2 ^ 32) && args.length == 3 && exprListCovered args
  | _ => false

def callBytesBoolCovered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.callBytesBool resultVar selector) =>
      mod == Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector &&
        decide (selector < 2 ^ 32) && args.length == 3 && exprListCovered args
  | _ => false

/-- The closed byte transports admitted by the importer: the typed-interface
`staticcall`, `create2` over physical memory, ABI event logs, the optional-bool
low-level `call`, `<address>.code.length`, `<address>.code` and the memory
`return`. Each has a dedicated Denote arm whose metadata must equal its
canonical module. -/
def closedTransportCovered (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) : Bool :=
  match mod.byteTransport with
  | some (.staticUint256 ..) => staticUint256Covered mod args
  | some (.staticBool ..) => staticBoolCovered mod args
  | some (.staticBytesUint256 ..) => staticBytesUint256Covered mod args
  | some (.staticBytesBool ..) => staticBytesBoolCovered mod args
  | some (.create2 resultVar) =>
      mod == Compiler.ECM.SolidityCreate2.module resultVar && args.length == 4 &&
        exprListCovered args
  | some (.create2Dynamic resultVar) =>
      mod == Compiler.ECM.SolidityCreate2Dynamic.module resultVar && args.length == 4 &&
        exprListCovered args
  | some (.log eventName topicCount) =>
      mod == Compiler.ECM.SolidityLog.module eventName topicCount &&
        decide (topicCount ≤ 4) && args.length == topicCount + 2 && exprListCovered args
  | some (.optionalBoolCall resultVar selector numWordArgs) =>
      mod == Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs &&
        decide (selector < 2 ^ 32) && args.length == numWordArgs + 1 && exprListCovered args
  | some (.callBytesUint256 ..) => callBytesUint256Covered mod args
  | some (.callBytesBool ..) => callBytesBoolCovered mod args
  | some (.extCodeSize resultVar) =>
      mod == Compiler.ECM.SolidityExtCodeSize.module resultVar && args.length == 1 &&
        exprListCovered args
  | some (.extCodeHash resultVar) =>
      mod == Compiler.ECM.SolidityExtCodeHash.module resultVar && args.length == 1 &&
        exprListCovered args
  | some (.extCodeCopy resultVar) =>
      mod == Compiler.ECM.SolidityExtCodeCopy.module resultVar && args.length == 1 &&
        exprListCovered args
  | some .returnMemory =>
      mod == Compiler.ECM.SolidityReturnMemory.module && args.length == 2 && exprListCovered args
  | some .returnRawMemory =>
      mod == Compiler.ECM.SolidityReturnRawMemory.module && args.length == 2 &&
        exprListCovered args
  | some .rawCalldataCopy =>
      mod == Compiler.ECM.RawCalldataCopy.module && args.length == 1 && exprListCovered args
  | some (.paddedCalldataInput sizeVar) =>
      mod == Compiler.ECM.PaddedCalldataInput.module sizeVar && args.length == 1 && exprListCovered args
  | some (.rawCalldataAppend metaCount) =>
      mod == Compiler.ECM.RawCalldataAppend.module metaCount &&
        args.length == 1 + metaCount && exprListCovered args
  | some .revertMemory =>
      mod == Compiler.ECM.SolidityRevertMemory.module && args.length == 2 && exprListCovered args
  | some (.yulMemoryCall isStatic resultVar) =>
      mod == Compiler.ECM.YulMemoryCall.module isStatic resultVar && args.length == 5 &&
        exprListCovered args
  | some (.yulMemoryValueCall resultVar) =>
      mod == Compiler.ECM.YulMemoryValueCall.module resultVar && args.length == 6 &&
        exprListCovered args
  | some (.yulMemoryDelegateCall resultVar) =>
      mod == Compiler.ECM.YulMemoryDelegateCall.module resultVar && args.length == 5 &&
        exprListCovered args
  | none => false

/- Executable coverage includes writes; `stmtCovered` retains its read-only
meaning and its original world-preservation theorems. -/
mutual
  def executableStmtCovered : Stmt → Bool
    | .mstore offset value => exprCovered offset && exprCovered value
    | .tstore offset value => exprCovered offset && exprCovered value
    | .calldatacopy dest source size =>
        exprCovered dest && exprCovered source && exprCovered size
    | .returndataCopy dest source size =>
        exprCovered dest && exprCovered source && exprCovered size
    | .panicCode code => exprCovered code
    | .forEach _ count body => exprCovered count && executableStmtListCovered body
    | .forEachWhile _ count guard body =>
        exprCovered count && exprCovered guard && executableStmtListCovered body
    | .revertEmpty | .revertReturndata => true
    | .revertMemory offset size => exprCovered offset && exprCovered size
    | .ecm mod args => closedTransportCovered mod args
    | .emit _ args => exprListCovered args
    | .stop => true
    | .returnBytes _ => true
    | .internalCall _ args => exprListCovered args
    | .internalCallAssign _ _ args => exprListCovered args
    | .setStorage _ value => exprCovered value
    | .setStorageArrayElement _ index value => exprCovered index && exprCovered value
    | .setStructMember _ key _ value => exprCovered key && exprCovered value
    | .setStructMember2 _ key1 key2 _ value =>
        exprCovered key1 && exprCovered key2 && exprCovered value
    | .ite condition yes no =>
        exprCovered condition && executableStmtListCovered yes && executableStmtListCovered no
    | statement => stmtCovered statement
  def executableStmtListCovered : List Stmt → Bool
    | [] => true
    | head :: tail => executableStmtCovered head && executableStmtListCovered tail
end

theorem evalExpr_calldataload_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset : Expr) :
    evalExpr oracle fields state (.calldataload offset) = (do
      let resolvedOffset ← evalExpr oracle fields state offset
      match state.rawCalldata with
      | some bytes => some (rawCalldataloadWord bytes resolvedOffset)
      | none => some (calldataloadWord state.selector state.world.calldata resolvedOffset)) := rfl

theorem evalExpr_calldatasize_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    evalExpr oracle fields state .calldatasize = some state.world.calldataSize.val := rfl

theorem evalExpr_mload_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset : Expr) :
    evalExpr oracle fields state (.mload offset) = (do
      let resolved ← evalExpr oracle fields state offset
      some (state.world.memory resolved).val) := rfl

theorem evalExpr_tload_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset : Expr) :
    evalExpr oracle fields state (.tload offset) = (do
      let resolved ← evalExpr oracle fields state offset
      some (state.world.readTransient resolved).val) := rfl

theorem evalExpr_shl_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (shift value : Expr) :
    evalExpr oracle fields state (.shl shift value) = (do
      let shiftValue ← evalExpr oracle fields state shift
      let word ← evalExpr oracle fields state value
      pure (Verity.Core.Uint256.shl shiftValue word).val) := rfl

theorem evalExpr_shr_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (shift value : Expr) :
    evalExpr oracle fields state (.shr shift value) = (do
      let shiftValue ← evalExpr oracle fields state shift
      let word ← evalExpr oracle fields state value
      pure (Verity.Core.Uint256.shr shiftValue word).val) := rfl

theorem evalExpr_keccak256_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset size : Expr) :
    evalExpr oracle fields state (.keccak256 offset size) = (do
      let address ← evalExpr oracle fields state offset
      let length ← evalExpr oracle fields state size
      some (oracle.keccakMemorySlice state.world.memory address length)) := rfl

theorem evalExpr_slt_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.slt a b) = (do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs) : Int) <
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs) : Int))))) := rfl

theorem evalExpr_sgt_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.sgt a b) = (do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs) : Int) <
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs) : Int))))) := rfl

theorem evalExpr_sdiv_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.sdiv a b) = (do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Int256.div
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val) := rfl

theorem evalExpr_smod_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.smod a b) = (do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Int256.mod
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val) := rfl

theorem evalExpr_byte_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.byte a b) = (do
      let index ← evalExpr oracle fields state a
      let value ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.byte
        (Verity.Core.Uint256.ofNat index)
        (Verity.Core.Uint256.ofNat value)).val) := rfl

theorem evalExpr_signextend_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.signextend a b) = (do
      let byteIdx ← evalExpr oracle fields state a
      let value ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.signextend
        (Verity.Core.Uint256.ofNat byteIdx)
        (Verity.Core.Uint256.ofNat value)).val) := rfl

theorem evalExpr_msgValue_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    evalExpr oracle fields state .msgValue = some state.world.msgValue.val := rfl

theorem execStmt_mstore_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset value : Expr) :
    execStmt oracle fields state (.mstore offset value) =
      (match evalExpr oracle fields state offset, evalExpr oracle fields state value with
       | some address, some resolved =>
           .continue { state with world :=
             (state.world.writePhysicalMemoryValue address
               (Verity.Core.Uint256.ofNat resolved)) }
       | _, _ => .revert) := rfl

theorem execStmt_tstore_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset value : Expr) :
    execStmt oracle fields state (.tstore offset value) =
      (match evalExpr oracle fields state offset, evalExpr oracle fields state value with
       | some resolvedOffset, some resolvedValue =>
           let resolvedOffset := wordNormalize resolvedOffset
           .continue { state with world := state.world.writeTransient resolvedOffset resolvedValue }
       | _, _ => .revert) := rfl

theorem execStmt_panicCode_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (code : Expr) :
    execStmt oracle fields state (.panicCode code) =
      (match evalExpr oracle fields state code with
       | some value => .revertWithData (panicBytes value)
       | none => .revert) := rfl

theorem execStmt_forEach_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (name : String) (count : Expr) (body : List Stmt) :
    execStmt oracle fields state (.forEach name count body) =
      (match evalExpr oracle fields state count with
       | some bound => execForEachLoop name
           (fun next => execStmtList oracle fields next body)
           { state with bindings := bindValue state.bindings name (wordNormalize 0) } 0 bound
       | none => .revert) := rfl

theorem execStmt_forEachWhile_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (name : String) (count guard : Expr) (body : List Stmt) :
    execStmt oracle fields state (.forEachWhile name count guard body) =
      (match evalExpr oracle fields state count with
       | some bound => execForEachWhileLoop name
           (fun next => evalExpr oracle fields next guard)
           (fun next => execStmtList oracle fields next body)
           { state with bindings := bindValue state.bindings name (wordNormalize 0) } 0 bound
       | none => .revert) := rfl

/-- The closed typed-interface `staticcall` arm: execution is exactly the byte
transport, and an instrumentation error (no adversary, no gas allowance, or a
request outside the adversary's domain) is a payload-free `.revert`, never a
Solidity revert observation. -/
theorem execStmt_ecm_staticUint256_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector numStaticArgs : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs) args) =
      (match executeByteStaticCall oracle fields state
          (Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs)
          resultVar selector numStaticArgs args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_staticBool_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector numStaticArgs : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs) args) =
      (match executeByteStaticBoolCall oracle fields state
          (Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs)
          resultVar selector numStaticArgs args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_staticBytesUint256_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector) args) =
      (match executeByteStaticBytesUint256Call oracle fields state
          (Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector)
          resultVar selector args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_staticBytesBool_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector) args) =
      (match executeByteStaticBytesBoolCall oracle fields state
          (Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector)
          resultVar selector args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

/-- The closed `create2` arm is exactly the physical-memory CREATE2 step; an
instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_create2_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.SolidityCreate2.module resultVar) args) =
      (match executeByteCreate2 oracle fields state
          (Compiler.ECM.SolidityCreate2.module resultVar) resultVar args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed dynamic `create2` arm delegates constructor execution to the
explicit byte-call adversary; an instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_create2Dynamic_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityCreate2Dynamic.module resultVar) args) =
      (match executeByteCreate2Dynamic oracle fields state
          (Compiler.ECM.SolidityCreate2Dynamic.module resultVar) resultVar args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

/-- The closed event-log arm records the physical-memory payload; an
instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_log_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (eventName : String) (topicCount : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityLog.module eventName topicCount) args) =
      (match executeByteLog oracle fields state
          (Compiler.ECM.SolidityLog.module eventName topicCount) eventName topicCount args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed optional-bool low-level `call` arm is exactly the byte transport;
an instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_optionalBoolCall_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector numWordArgs : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs)
          args) =
      (match executeByteOptionalBoolCall oracle fields state
          (Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs)
          resultVar selector numWordArgs args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_callBytesUint256_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector) args) =
      (match executeByteCallBytesUint256 oracle fields state
          (Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector)
          resultVar selector args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_callBytesBool_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    execStmt oracle fields state
        (.ecm (Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector) args) =
      (match executeByteCallBytesBool oracle fields state
          (Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector)
          resultVar selector args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

/-- The closed code-length arm reads the account world; an instrumentation error
is a payload-free `.revert`. -/
theorem execStmt_ecm_yulMemoryCall_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (isStatic : Bool) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.YulMemoryCall.module isStatic resultVar) args) =
      (match executeByteYulMemoryCall oracle fields state
          (Compiler.ECM.YulMemoryCall.module isStatic resultVar) isStatic resultVar args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

/-- The closed value-transferring memory call arm runs the byte-call adversary after the
balance check and debit; an instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_yulMemoryValueCall_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.YulMemoryValueCall.module resultVar) args) =
      (match executeByteYulMemoryValueCall oracle fields state
          (Compiler.ECM.YulMemoryValueCall.module resultVar) resultVar args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl

theorem execStmt_ecm_yulMemoryDelegateCall_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.YulMemoryDelegateCall.module resultVar) args) =
      (match executeByteYulMemoryDelegateCall oracle fields state
          (Compiler.ECM.YulMemoryDelegateCall.module resultVar) resultVar args with
       | .ok (outcome, _) => outcome
       | .error _ => .revert) := rfl
theorem execStmt_ecm_extCodeSize_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.SolidityExtCodeSize.module resultVar) args) =
      (match executeByteExtCodeSize oracle fields state
          (Compiler.ECM.SolidityExtCodeSize.module resultVar) resultVar args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed code-hash arm reads the account world; an instrumentation error
is a payload-free `.revert`. -/
theorem execStmt_ecm_extCodeHash_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.SolidityExtCodeHash.module resultVar) args) =
      (match executeByteExtCodeHash oracle fields state
          (Compiler.ECM.SolidityExtCodeHash.module resultVar) resultVar args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed `<address>.code` arm copies the account world's code into a
fresh allocation; an instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_extCodeCopy_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.SolidityExtCodeCopy.module resultVar) args) =
      (match executeByteExtCodeCopy oracle fields state
          (Compiler.ECM.SolidityExtCodeCopy.module resultVar) resultVar args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed memory `return` arm stops with the buffer's words; an
instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_returnMemory_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (args : List Expr) :
    execStmt oracle fields state (.ecm Compiler.ECM.SolidityReturnMemory.module args) =
      (match executeByteReturnMemory oracle fields state
          Compiler.ECM.SolidityReturnMemory.module args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed raw-slice `return` arm stops with the exact bytes; an instrumentation error is a
payload-free `.revert`. -/
theorem execStmt_ecm_returnRawMemory_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (args : List Expr) :
    execStmt oracle fields state (.ecm Compiler.ECM.SolidityReturnRawMemory.module args) =
      (match executeByteReturnRawMemory oracle fields state
          Compiler.ECM.SolidityReturnRawMemory.module args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed raw-calldata copy arm copies the frame's own calldata; an instrumentation error is a
payload-free `.revert`. -/
theorem execStmt_ecm_rawCalldataCopy_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (args : List Expr) :
    execStmt oracle fields state (.ecm Compiler.ECM.RawCalldataCopy.module args) =
      (match executeRawCalldataCopy oracle fields state
          Compiler.ECM.RawCalldataCopy.module args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed whole-calldata append arm copies the frame's calldata and writes the metadata
words; an instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_rawCalldataAppend_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (metaCount : Nat) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.RawCalldataAppend.module metaCount) args) =
      (match executeRawCalldataAppend oracle fields state
          (Compiler.ECM.RawCalldataAppend.module metaCount) metaCount args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed padded-calldata-input arm materializes the padded call argument; an instrumentation
error is a payload-free `.revert`. -/
theorem execStmt_ecm_paddedCalldataInput_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (sizeVar : String) (args : List Expr) :
    execStmt oracle fields state (.ecm (Compiler.ECM.PaddedCalldataInput.module sizeVar) args) =
      (match executePaddedCalldataInput oracle fields state
          (Compiler.ECM.PaddedCalldataInput.module sizeVar) sizeVar args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

/-- The closed memory `revert` arm reverts with the buffer's bytes; an
instrumentation error is a payload-free `.revert`. -/
theorem execStmt_ecm_revertMemory_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (args : List Expr) :
    execStmt oracle fields state (.ecm Compiler.ECM.SolidityRevertMemory.module args) =
      (match executeByteRevertMemory oracle fields state
          Compiler.ECM.SolidityRevertMemory.module args with
       | .ok outcome => outcome
       | .error _ => .revert) := rfl

theorem execStmt_revertEmpty_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    execStmt oracle fields state .revertEmpty = .revertWithData [] := rfl

theorem execStmt_revertReturndata_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    execStmt oracle fields state .revertReturndata = .revertWithData
      (state.world.rawReturndata.getD (returndataRevertBytes state.world.returndata)) := rfl

/-- A memory-range revert reverts with the bytes of `[offset, offset + size)` of the
frame's physical memory; an unevaluable argument is a payload-free `.revert`. -/
theorem execStmt_revertMemory_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offset size : Expr) :
    execStmt oracle fields state (.revertMemory offset size) =
      (match evalExpr oracle fields state offset, evalExpr oracle fields state size with
       | some off, some sz =>
           .revertWithData ((state.world.byteMemory.slice off sz).map fun byte =>
             UInt8.ofNat byte.val)
       | _, _ => .revert) := rfl

theorem execStmt_stop_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    execStmt oracle fields state .stop =
      .stop { state with observedStop := true } := rfl

theorem execStmt_setStorage_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (name : String) (value : Expr) :
    execStmt oracle fields state (.setStorage name value) =
      (match findFieldWriteSlots fields name, evalExpr oracle fields state value with
       | some slots, some resolved =>
           .continue { state with world := writeUintFieldSlots fields name state.world slots resolved }
       | _, _ => .revert) := rfl

theorem execStmt_setStorageArrayElement_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (fieldName : String) (index value : Expr) :
    execStmt oracle fields state (.setStorageArrayElement fieldName index value) =
      (match findFieldWithResolvedSlot fields fieldName,
          evalExpr oracle fields state index,
          evalExpr oracle fields state value with
       | some ({ ty := .dynamicArray _, .. }, slot), some idx, some resolved =>
           match storageArraySetAt (state.world.readArray slot) idx resolved with
           | some updated =>
               .continue { state with world := writeStorageArray state.world slot updated }
           | none => .revert
       | some ({ ty := .fixedArrayUint128 size, .. }, _), some idx, some resolved =>
           match findFieldWriteSlots fields fieldName >>= fun slots =>
               writeFixedUint128ArrayElementSlots state.world slots size idx resolved with
           | some world => .continue { state with world := world }
           | none => .revert
       | some ({ ty := .uint256, .. }, _), some idx, some resolved =>
           .continue { state with world := writeMappingTargets fields fieldName state.world [idx] resolved }
       | _, _, _ => .revert) := rfl

theorem execStmt_require_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (condition : Expr) (message : String) :
    execStmt oracle fields state (.require condition message) =
      (match evalExpr oracle fields state condition with
       | some value => if value != 0 then .continue state
           else .revertWithData (errorStringBytes message)
       | none => .revert) := rfl

theorem execStmt_requireError_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (condition : Expr) (name : String) (args : List Expr) :
    execStmt oracle fields state (.requireError condition name args) =
      (match evalExpr oracle fields state condition with
       | some value => if value != 0 then .continue state else
           match evalExprList oracle fields state args with
           | none => .revert
           | some values => match customErrorBytes oracle state.errors name values with
               | some bytes => .revertWithData bytes
               | none => .revert
       | none => .revert) := rfl

/-! ## Arm pins: expressions

Each pin restates the dedicated `Denote.evalExpr` arm.  They are proved by
`rfl`, so deleting the arm (falling back to the catch-all `none`) or changing
the arm's meaning breaks the build here. -/

theorem evalExpr_storage_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (name : String) :
    evalExpr oracle fields state (.storage name) =
      (match findFieldWithResolvedSlot fields name with
       | some (field, slot) =>
           let rawWord := (readFieldWord state.world field slot).val
           match field.packedBits with
           | none => some rawWord
           | some packed => some (Verity.Core.Uint256.and
               (Verity.Core.Uint256.shr packed.offset rawWord) (packedMaskNat packed)).val
       | none => none) := rfl

theorem evalExpr_storageArrayElement_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (fieldName : String) (index : Expr) :
    evalExpr oracle fields state (.storageArrayElement fieldName index) =
      (do
        let idx ← evalExpr oracle fields state index
        match findFieldWithResolvedSlot fields fieldName with
        | some ({ ty := .dynamicArray _, .. }, slot) =>
            match (state.world.readArray slot)[idx]? with
            | some value => some value.val
            | none => none
        | some ({ ty := .fixedArrayUint128 size, .. }, slot) =>
            readFixedUint128ArrayElement state.world slot size idx
        | some (field@{ ty := .uint256, .. }, _) =>
            some (readFieldWord state.world field idx).val
        | _ => none) := rfl

theorem evalExpr_literal_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (n : Nat) :
    evalExpr oracle fields s (.literal n) = some (wordNormalize n) := rfl

theorem evalExpr_param_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) :
    evalExpr oracle fields s (.param name) = some (lookupValue s.bindings name) := rfl

theorem evalExpr_localVar_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) :
    evalExpr oracle fields s (.localVar name) = some (lookupValue s.bindings name) := rfl

theorem evalExpr_blockTimestamp_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .blockTimestamp = some s.world.blockTimestamp.val := rfl

theorem evalExpr_blockNumber_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .blockNumber = some s.world.blockNumber.val := rfl

theorem evalExpr_chainid_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .chainid = some s.world.chainId.val := rfl

theorem evalExpr_caller_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .caller = some s.world.sender.val := rfl

theorem evalExpr_contractAddress_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .contractAddress = some s.world.thisAddress.val := rfl

theorem evalExpr_returndataSize_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .returndataSize =
      some s.world.returndataSize := rfl

theorem evalExpr_immutable_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) :
    evalExpr oracle fields s (.immutable name) = some (s.immutable name).val := rfl

theorem evalExpr_selfBalance_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .selfBalance = some s.world.selfBalance.val := rfl

theorem evalExpr_txOrigin_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .txOrigin = some s.world.txOrigin.val := rfl

theorem evalExpr_baseFee_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .baseFee = some s.world.baseFee.val := rfl

theorem evalExpr_gasPrice_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) :
    evalExpr oracle fields s .gasPrice = some s.world.gasPrice.val := rfl

theorem evalExpr_add_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.add a b) =
      (do
        let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields s a
        let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields s b
        pure (lhs + rhs).val) := rfl

theorem evalExpr_sub_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.sub a b) =
      (do
        let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields s a
        let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields s b
        pure (lhs - rhs).val) := rfl

theorem evalExpr_mul_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.mul a b) =
      (do
        let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields s a
        let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields s b
        pure (lhs * rhs).val) := rfl

theorem evalExpr_div_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.div a b) =
      (do
        let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields s a
        let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields s b
        pure (lhs / rhs).val) := rfl

theorem evalExpr_mod_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.mod a b) =
      (do
        let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields s a
        let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields s b
        pure (lhs % rhs).val) := rfl

theorem evalExpr_lt_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.lt a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (boolWord (decide (lhs < rhs)))) := rfl

theorem evalExpr_gt_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.gt a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (boolWord (decide (rhs < lhs)))) := rfl

theorem evalExpr_le_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.le a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (boolWord (decide (lhs ≤ rhs)))) := rfl

theorem evalExpr_ge_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.ge a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (boolWord (decide (rhs ≤ lhs)))) := rfl

theorem evalExpr_eq_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.eq a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (boolWord (decide (lhs = rhs)))) := rfl

theorem evalExpr_bitAnd_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.bitAnd a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (Verity.Core.Uint256.and lhs rhs).val) := rfl

theorem evalExpr_bitOr_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.bitOr a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (Verity.Core.Uint256.or lhs rhs).val) := rfl

theorem evalExpr_bitXor_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Expr) :
    evalExpr oracle fields s (.bitXor a b) =
      (do
        let lhs ← evalExpr oracle fields s a
        let rhs ← evalExpr oracle fields s b
        pure (Verity.Core.Uint256.xor lhs rhs).val) := rfl

theorem evalExpr_bitNot_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a : Expr) :
    evalExpr oracle fields s (.bitNot a) =
      (do
        let value ← evalExpr oracle fields s a
        pure (Verity.Core.Uint256.not value).val) := rfl

theorem evalExpr_sar_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (a b : Expr) :
    evalExpr oracle fields state (.sar a b) =
      (do
        let lhs ← evalExpr oracle fields state a
        let rhs ← evalExpr oracle fields state b
        pure (Verity.Core.Int256.sar
          (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
          (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val) := rfl

theorem evalExpr_externalCall_builtinExp_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (base exponent : Expr) :
    evalExpr oracle fields s (.externalCall builtinExpName [base, exponent]) =
      (do
        let baseVal ← evalExpr oracle fields s base
        let exponentVal ← evalExpr oracle fields s exponent
        pure (Verity.Core.Uint256.powEff
          (Verity.Core.Uint256.ofNat baseVal)
          (Verity.Core.Uint256.ofNat exponentVal)).val) := rfl

/-- `Expr.logicalOr` and `Expr.logicalAnd` are eager in `evalExpr`, so they are
not slice constructors. `Expr.paramDynamicHeadWord` is an ABI-head read and is
excluded from this certificate; the slice does not claim public ABI decoding. -/
theorem evalExpr_logicalNot_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a : Expr) :
    evalExpr oracle fields s (.logicalNot a) =
      (do
        let value ← evalExpr oracle fields s a
        pure (boolWord (decide (value = 0)))) := rfl

/-- Struct member reads through a single mapping key are denoted, including
packed sub-word slicing from the field's declared `StructMember` metadata. -/
theorem evalExpr_structMember_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (field : String) (key : Expr) (memberName : String) :
    evalExpr oracle fields s (.structMember field key memberName) =
      (do
        let keyVal ← evalExpr oracle fields s key
        match findFieldWithResolvedSlot fields field, findStructMembers fields field with
        | some (fieldInfo, slot), some members =>
            match findStructMember members memberName with
            | some member =>
                let targetSlot := wordNormalize
                  (oracle.mappingSlot slot keyVal + member.wordOffset)
                let rawWord := (readFieldWord s.world fieldInfo targetSlot).val
                match member.packed with
                | none => some rawWord
                | some packed =>
                    some (Verity.Core.Uint256.and
                      (Verity.Core.Uint256.shr packed.offset rawWord)
                      (packedMaskNat packed)).val
            | none => none
        | _, _ => none) := rfl

/-- Struct member reads through two mapping keys are denoted. -/
theorem evalExpr_structMember2_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (field : String) (key1 key2 : Expr) (memberName : String) :
    evalExpr oracle fields s (.structMember2 field key1 key2 memberName) =
      (do
        let key1Val ← evalExpr oracle fields s key1
        let key2Val ← evalExpr oracle fields s key2
        match findFieldWithResolvedSlot fields field, findStructMembers fields field with
        | some (fieldInfo, slot), some members =>
            match findStructMember members memberName with
            | some member =>
                let innerSlot := oracle.mappingSlot slot key1Val
                let outerSlot := oracle.mappingSlot innerSlot key2Val
                let targetSlot := wordNormalize (outerSlot + member.wordOffset)
                let rawWord := (readFieldWord s.world fieldInfo targetSlot).val
                match member.packed with
                | none => some rawWord
                | some packed =>
                    some (Verity.Core.Uint256.and
                      (Verity.Core.Uint256.shr packed.offset rawWord)
                      (packedMaskNat packed)).val
            | none => none
        | _, _ => none) := rfl

/-! ## Arm pins: statements -/

theorem execStmt_emit_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (eventName : String) (args : List Expr) :
    execStmt oracle fields state (.emit eventName args) =
      (
        match evalExprList oracle fields state args with
        | some resolved =>
            -- Event-less semantics: matches `SourceSemantics.execStmt`'s `.emit`
            -- arm, which calls the event helpers with an empty `EventDef` list.
            .continue { state with
              world := {
                state.world with
                events := state.world.events ++
                  [{ name := eventName
                     args := valuesAsEventArgs resolved
                     indexedArgs := [] }] } }
        | none => .revert) := rfl


theorem execStmt_setStructMember_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (fieldName memberName : String) (key value : Expr) :
    execStmt oracle fields state (.setStructMember fieldName key memberName value) =
      (
        match findFieldWriteSlots fields fieldName,
            findStructMembers fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some members, some resolvedKey, some resolved =>
            match findStructMember members memberName with
            | some { wordOffset := wordOffset, packed := none, .. } =>
                .continue
                  { state with
                      world := writeAddressKeyedMappingWordFieldSlots
                        oracle fields fieldName state.world slots resolvedKey wordOffset resolved }
            | some { wordOffset := wordOffset, packed := some packed, .. } =>
                if packedBitsValid packed then
                  .continue
                    { state with
                        world := writeAddressKeyedMappingPackedWordFieldSlots oracle
                          fields fieldName state.world slots resolvedKey wordOffset packed resolved }
                else
                  .revert
            | _ => .revert
        | _, _, _, _ => .revert) := rfl

theorem execStmt_setStructMember2_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (fieldName memberName : String) (key1 key2 value : Expr) :
    execStmt oracle fields state (.setStructMember2 fieldName key1 key2 memberName value) =
      (
        match findFieldWriteSlots fields fieldName,
            findStructMembers fields fieldName,
            evalExpr oracle fields state key1,
            evalExpr oracle fields state key2,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some members, some resolvedKey1, some resolvedKey2, some resolved =>
            match findStructMember members memberName with
            | some { wordOffset := wordOffset, packed := none, .. } =>
                .continue
                  { state with
                      world := writeAddressKeyedMapping2WordFieldSlots
                        oracle fields fieldName state.world slots resolvedKey1 resolvedKey2 wordOffset resolved }
            | some { wordOffset := wordOffset, packed := some packed, .. } =>
                if packedBitsValid packed then
                  .continue
                    { state with
                        world := writeAddressKeyedMapping2PackedWordFieldSlots oracle
                          fields fieldName state.world slots resolvedKey1 resolvedKey2 wordOffset packed resolved }
                else
                  .revert
            | _ => .revert
        | _, _, _, _, _ => .revert) := rfl



theorem execStmt_letVar_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) (value : Expr) :
    execStmt oracle fields s (.letVar name value) =
      (match evalExpr oracle fields s value with
      | some resolved => .continue { s with bindings := bindValue s.bindings name resolved }
      | none => .revert) := rfl

theorem execStmt_assignVar_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) (value : Expr) :
    execStmt oracle fields s (.assignVar name value) =
      (match evalExpr oracle fields s value with
      | some resolved => .continue { s with bindings := bindValue s.bindings name resolved }
      | none => .revert) := rfl

/-- `Stmt.ite` is lazy in the denotation: only the taken branch executes, so
guards inside an untaken branch cannot introduce a spurious revert. -/
theorem execStmt_ite_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (cond : Expr) (thenBranch elseBranch : List Stmt) :
    execStmt oracle fields s (.ite cond thenBranch elseBranch) =
      (match evalExpr oracle fields s cond with
      | some condVal =>
          if condVal != 0 then
            execStmtList oracle fields s thenBranch
          else
            execStmtList oracle fields s elseBranch
      | none => .revert) := rfl

theorem execStmt_panic_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (code : Verity.Core.PanicCode) :
    execStmt oracle fields s (.panic code) = .revertWithData (panicBytes code.toNat) := rfl

theorem execStmtList_panic_stops (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (code : Verity.Core.PanicCode) (rest : List Stmt) :
    execStmtList oracle fields s (.panic code :: rest) =
      .revertWithData (panicBytes code.toNat) := rfl

theorem execForEachLoop_preserves_revert_bytes (s : DenoteState)
    (name : String) (index remaining : Nat) (data : List UInt8) :
    execForEachLoop name (fun _ => .revertWithData data) s index (remaining + 1) =
      .revertWithData data := rfl

/-- Multi-value returns are denoted: the resolved words are recorded in source
order in `observedReturnWords` and execution stops. -/
theorem execStmt_returnValues_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (args : List Expr) :
    execStmt oracle fields s (.returnValues args) =
      (match evalExprList oracle fields s args with
      | some resolved =>
          .stop { s with observedReturnWords := some (resolved.map wordNormalize), observedStop := false }
      | none => .revert) := rfl

/-- A `returnValues` statement terminates the statement list: later statements
(a `panic` here) never execute, and the recorded words survive in source
order. -/
theorem execStmtList_returnValues_stop_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (a b : Nat) :
    execStmtList oracle fields s
        [.returnValues [.literal a, .literal b], .panic .arithmeticOverflow] =
      .stop { s with observedReturnWords := some [wordNormalize a, wordNormalize b], observedStop := false } := by
  simp [execStmtList, execStmt, evalExprList, evalExpr, wordNormalize]

/-- Dynamic `bytes` / `string` returns are denoted: `returnBytesWords` resolves
the offset and length bindings, reads the padded 32-byte words, and records
`[32, len] ++ words` in `observedReturnWords`. -/
theorem execStmt_returnBytes_arm (oracle : DenoteOracle) (fields : List Field)
    (s : DenoteState) (name : String) :
    execStmt oracle fields s (.returnBytes name) =
      (match dynamicArrayBinding? s.bindings name with
      | some (dataOffset, length) =>
          .stop { s with
            observedReturnWords := some (returnBytesWords s.selector s.world.calldata
              s.world.memory (name.startsWith "_verity_memret_") dataOffset length)
            observedStop := false }
      | none => .revert) := rfl

/-- `Stmt.calldatacopy` copies `size` bytes starting at `sourceOffset` from the
frame's calldata (zero-padded past `calldatasize`) into physical memory at
`destOffset`. -/
theorem execStmt_calldatacopy_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (destOffset sourceOffset size : Expr) :
    execStmt oracle fields state (.calldatacopy destOffset sourceOffset size) =
      (match evalExpr oracle fields state destOffset,
          evalExpr oracle fields state sourceOffset,
          evalExpr oracle fields state size with
      | some dst, some src, some sz =>
          .continue { state with
            world := state.world.copyPhysicalMemory
              (match state.rawCalldata with
               | some bytes => rawPhysicalByte bytes
               | none => DynamicAbi.calldataPhysicalByte state.selector state.world.calldata)
              dst src sz }
      | _, _, _ => .revert) := rfl

/-- `Stmt.returndataCopy` copies `size` bytes starting at `sourceOffset` from raw
byte returndata (`state.world.rawReturndata`) when present, or from word returndata
(`state.world.returndata`) otherwise, reverting out of bounds. -/
theorem execStmt_returndataCopy_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (destOffset sourceOffset size : Expr) :
    execStmt oracle fields state (.returndataCopy destOffset sourceOffset size) =
      (match evalExpr oracle fields state destOffset,
          evalExpr oracle fields state sourceOffset,
          evalExpr oracle fields state size with
      | some dst, some src, some sz =>
          match state.world.rawReturndata with
          | some bytes =>
              if src + sz ≤ bytes.length then
                .continue { state with
                  world := state.world.copyPhysicalMemory (rawPhysicalByte bytes) dst src sz }
              else .revert
          | none =>
              if src + sz ≤ 32 * state.world.returndata.length then
                .continue { state with
                  world := state.world.copyPhysicalMemory
                    (DenoteMemory.wordListByte state.world.returndata) dst src sz }
              else .revert
      | _, _, _ => .revert) := rfl

/-- `Stmt.internalCall` dispatches an outlined `isInternal := true` helper in the caller's
memory/storage/calldata frame via `state.internalCall`. -/
theorem execStmt_internalCall_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (functionName : String) (args : List Expr) :
    execStmt oracle fields state (.internalCall functionName args) =
      (match state.internalCall, evalExprList oracle fields state args with
      | some handler, some resolved =>
          match handler functionName resolved state.world with
          | .returned nextWorld _ =>
              .continue { state with world := nextWorld }
          | .haltedReturn nextWorld retWords retBytes obsStop =>
              .stop { state with
                world := nextWorld
                observedReturnWords := retWords
                observedReturnBytes := retBytes
                observedStop := obsStop }
          | .reverted => .revert
          | .revertedWithData data => .revertWithData data
      | _, _ => .revert) := rfl

/-- `Stmt.internalCallAssign` dispatches an outlined `isInternal := true` helper and binds its
returned words to `names` on normal return. -/
theorem execStmt_internalCallAssign_arm (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (names : List String) (functionName : String) (args : List Expr) :
    execStmt oracle fields state (.internalCallAssign names functionName args) =
      (match state.internalCall, evalExprList oracle fields state args with
      | some handler, some resolved =>
          match handler functionName resolved state.world with
          | .returned nextWorld values =>
              if values.length == names.length then
                .continue { state with
                  world := nextWorld
                  bindings := bindValues state.bindings names values }
              else .revert
          | .haltedReturn nextWorld retWords retBytes obsStop =>
              .stop { state with
                world := nextWorld
                observedReturnWords := retWords
                observedReturnBytes := retBytes
                observedStop := obsStop }
          | .reverted => .revert
          | .revertedWithData data => .revertWithData data
      | _, _ => .revert) := rfl

/-- Every function body of a model is in the slice whitelist. -/
def modelImportCovered (model : CompilationModel) : Bool :=
  model.functions.all fun fn => executableStmtListCovered fn.body

/-- Level A: run a body on scalar bindings. Arguments are Solidity words, not
ABI-decoded calldata. `some` is the source-order return list of a successful
run; `none` is a revert. The panic payload is not returned. -/
def denoteScalarBody
    (oracle : DenoteOracle) (fields : List Field)
    (world : Verity.ContractState) (timestamp : Nat)
    (bindings : Env) (body : List Stmt) : Option (List Nat) :=
  match execStmtList oracle fields
      { world := { world with blockTimestamp := Verity.Core.Uint256.ofNat timestamp }
        bindings := bindings } body with
  | .stop state | .continue state | .return _ state => state.observedReturnWords
  | .revert | .revertWithData _ => none

private theorem boolAnd2 {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem boolAnd3 {a b c : Bool} (h : (a && b && c) = true) :
    b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- `next.world = origin.world` whenever execution continues, stops, or returns.
A revert has no successor state. -/
def preservesWorld (origin : DenoteState) : StmtOutcome → Prop
  | .continue next | .stop next | .return _ next => next.world = origin.world
  | .revert | .revertWithData _ => True

mutual

theorem execStmt_slice_world
    (oracle : DenoteOracle) (fields : List Field) (state : DenoteState) (stmt : Stmt)
    (h : stmtCovered stmt = true) :
    preservesWorld state (execStmt oracle fields state stmt) := by
  unfold stmtCovered at h
  split at h
  · rename_i name value
    cases hEval : evalExpr oracle fields state value <;>
      simp [preservesWorld, execStmt, hEval]
  · rename_i name value
    cases hEval : evalExpr oracle fields state value <;>
      simp [preservesWorld, execStmt, hEval]
  · rename_i cond thenBranch elseBranch
    have ⟨hthen, helse⟩ := boolAnd3 h
    cases hEval : evalExpr oracle fields state cond
    · simp [preservesWorld, execStmt, hEval]
    · rename_i bit
      by_cases hbit : (bit != 0) = true
      · simpa [preservesWorld, execStmt, hEval, hbit] using
          execStmtList_slice_world oracle fields state thenBranch hthen
      · have hnot : (bit != 0) = false := by simpa using hbit
        simpa [preservesWorld, execStmt, hEval, hnot] using
          execStmtList_slice_world oracle fields state elseBranch helse
  · simp [preservesWorld, execStmt]
  · rename_i condition message
    cases hEval : evalExpr oracle fields state condition with
    | none => simp [preservesWorld, execStmt, hEval]
    | some value =>
        by_cases hzero : value = 0 <;>
          simp [preservesWorld, execStmt, hEval, hzero]
  · rename_i condition name args
    cases hEval : evalExpr oracle fields state condition with
    | none => simp [preservesWorld, execStmt, hEval]
    | some value =>
        by_cases hzero : value = 0
        · cases hArgs : evalExprList oracle fields state args with
          | none => simp [preservesWorld, execStmt, hEval, hzero, hArgs]
          | some values =>
              cases hBytes : customErrorBytes oracle state.errors name values <;>
                simp [preservesWorld, execStmt, hEval, hzero, hArgs, hBytes]
        · simp [preservesWorld, execStmt, hEval, hzero]
  · rename_i args
    cases hEval : evalExprList oracle fields state args <;>
      simp [preservesWorld, execStmt, hEval]
  · cases h

theorem execStmtList_slice_world
    (oracle : DenoteOracle) (fields : List Field) (state : DenoteState)
    (stmts : List Stmt) (h : stmtListCovered stmts = true) :
    preservesWorld state (execStmtList oracle fields state stmts) := by
  match stmts with
  | [] => simp [preservesWorld, execStmtList]
  | stmt :: rest =>
      unfold stmtListCovered at h
      have ⟨hstmt, hrest⟩ := boolAnd2 h
      have hone := execStmt_slice_world oracle fields state stmt hstmt
      simp only [execStmtList]
      cases hExec : execStmt oracle fields state stmt
      · rename_i next
        have hworld : next.world = state.world := by
          simpa [preservesWorld, hExec] using hone
        have htail := execStmtList_slice_world oracle fields next rest hrest
        simpa [preservesWorld, hworld] using htail
      · rename_i next
        simpa [preservesWorld, hExec] using hone
      · rename_i value next
        simpa [preservesWorld, hExec] using hone
      · simp [preservesWorld]
      · simp [preservesWorld]

end

/-- A covered slice does not write persistent storage. A revert leaves the
caller's pre-state in place because `denoteScalarBody` discards it. -/
theorem execStmtList_slice_storageWords
    (oracle : DenoteOracle) (fields : List Field)
    (world : Verity.ContractState) (timestamp : Nat)
    (bindings : Env) (body : List Stmt)
    (h : stmtListCovered body = true) :
    let state : DenoteState :=
      { world := { world with blockTimestamp := Verity.Core.Uint256.ofNat timestamp }
        bindings := bindings }
    preservesWorld state (execStmtList oracle fields state body) := by
  intro state
  exact execStmtList_slice_world oracle fields state body h

end Compiler.CompilationModel.SolidityImport
