import Compiler.CheckContract
import Contracts.Common

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

/-!
`returnReturndata` ends the call successfully with the last call's returndata, verbatim and of
any length (`returndatacopy(0, 0, returndatasize())` then `return(0, returndatasize())`): the
success twin of `revertReturndata`. `forward` calls `callee` with the words `flag, length` and
forwards its result, on success as returned bytes and on failure as revert bytes
(`test/ReturndataForwardSmoke.t.sol` checks lengths 0, 1, 31, 33 and 68 on the bytecode).
-/
verity_contract ReturndataForwardSmoke where
  storage
    lock : Uint256 := slot 0
    calls : Uint256 := slot 1

  constants
    ALL_GAS : Uint256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

  function reentrancy_trusted forward (callee : Address, flag : Uint256, length : Uint256)
    local_obligations [returndata_forwarding := assumed "callee result forwarded verbatim"]
    : Unit := do
    mstore 0 flag
    mstore 32 length
    let ok := call ALL_GAS (addressToWord callee) 0 0 64 0 0
    if ok == 0 then
      revertReturndata
    else
      returnReturndata

  -- The lock is released before the `return` (`spliceLockRelease`), so a second call in the
  -- same transaction enters again.
  function nonreentrant(lock) forwardLocked (callee : Address, flag : Uint256, length : Uint256)
    local_obligations [returndata_forwarding := assumed "callee result forwarded verbatim"]
    : Unit := do
    let current ← getStorage calls
    setStorage calls (add current 1)
    mstore 0 flag
    mstore 32 length
    let _ok := call ALL_GAS (addressToWord callee) 0 0 64 0 0
    returnReturndata

  -- Forwards the current buffer without a call of its own: the model's view of the bytes.
  function reentrancy_trusted forwardBuffer ()
    local_obligations [returndata_forwarding := assumed "buffer forwarded verbatim"]
    : Unit := do
    returnReturndata

  function callCount () : Uint256 := do
    let current ← getStorage calls
    return current

#check_contract ReturndataForwardSmoke

/-- The executable EDSL and the denotation end the call with the same bytes, for every state:
the exact buffer when the state holds it, else the bytes of its words. -/
theorem forwardBuffer_returns_denote_bytes (s : ContractState)
    (oracle : Compiler.CompilationModel.Denote.DenoteOracle) :
    (match ReturndataForwardSmoke.forwardBuffer.run s with
      | .success _ final => final.rawReturn
      | .revert _ _ => none) =
    (match Compiler.CompilationModel.Denote.execStmt oracle [] { world := s, bindings := [] }
        .returnReturndata with
      | .stop final => final.observedReturnBytes
      | _ => none) :=
  rfl

/-- A 3-byte (odd-length) buffer, as a callee's `return(0, 3)` leaves it. -/
private def oddReturndataWorld : ContractState :=
  { Verity.defaultState with returndata := [0xa1a2a3], rawReturndata := some [0xa1, 0xa2, 0xa3] }

private def zeroOracle : Compiler.CompilationModel.Denote.DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ _ => 0 }

/-- On the odd-length buffer, both the EDSL and the denotation return exactly its 3 bytes. -/
example :
    (match ReturndataForwardSmoke.forwardBuffer.run oddReturndataWorld with
      | .success _ final => final.rawReturn
      | .revert _ _ => none) = some [0xa1, 0xa2, 0xa3] ∧
    (match Compiler.CompilationModel.Denote.execStmt zeroOracle []
        { world := oddReturndataWorld, bindings := [] } .returnReturndata with
      | .stop final => final.observedReturnBytes
      | _ => none) = some [0xa1, 0xa2, 0xa3] :=
  ⟨rfl, rfl⟩

-- Tail position only: no statement may follow it ...
/--
error: `returnReturndata` ends the call: it is only allowed as the last statement of a Unit function body, directly or under if/else, with nothing after it on any path (not in loops, constructors or modifiers)
-/
#guard_msgs in
verity_contract ReturnReturndataRejectsStatementAfter where
  storage
    seen : Uint256 := slot 0

  function reentrancy_trusted forward ()
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    returnReturndata
    setStorage seen 1

-- ... nor follow the `if` it ends a branch of, ...
/--
error: `returnReturndata` ends the call: it is only allowed as the last statement of a Unit function body, directly or under if/else, with nothing after it on any path (not in loops, constructors or modifiers)
-/
#guard_msgs in
verity_contract ReturnReturndataRejectsNotTail where
  storage
    seen : Uint256 := slot 0

  function reentrancy_trusted forward (c : Uint256)
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    if c == 0 then
      returnReturndata
    setStorage seen 1

-- ... and it is never accepted inside a loop.
/--
error: `returnReturndata` ends the call: it is only allowed as the last statement of a Unit function body, directly or under if/else, with nothing after it on any path (not in loops, constructors or modifiers)
-/
#guard_msgs in
verity_contract ReturnReturndataRejectsLoop where
  storage

  function reentrancy_trusted forward (n : Uint256)
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    forEach "i" n (do
      returnReturndata)

-- The function must return Unit: the forwarded bytes replace any declared return value.
/--
error: function 'forward' uses `returnReturndata`, which ends the call with the forwarded bytes: its return type must be Unit
-/
#guard_msgs in
verity_contract ReturnReturndataRejectsNonUnit where
  storage

  function reentrancy_trusted forward (c : Uint256)
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Uint256 := do
    if c == 0 then
      returnReturndata
    return c

-- An internal function cannot end the whole call.
/--
error: internal function 'forwardHelper' uses `returnReturndata`, which ends the whole call: use it in an external function or fallback
-/
#guard_msgs in
verity_contract ReturnReturndataRejectsInternal where
  storage

  function internal reentrancy_trusted forwardHelper ()
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    returnReturndata

-- A function using it has no internal-helper form, so calling it from another one is rejected.
/--
error: helper call 'forward' uses `returnReturndata`, which ends the whole call: it has no internal-helper form
-/
#guard_msgs in
verity_contract ReturnReturndataNotAnInternalHelper where
  storage

  function reentrancy_trusted forward ()
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    returnReturndata

  function reentrancy_trusted relay ()
    local_obligations [returndata_forwarding := assumed "forwarded verbatim"]
    : Unit := do
    forward()

end Contracts.Smoke
