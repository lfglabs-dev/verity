import Verity.Core.Model.DelegateCall

/-!
# `DELEGATECALL` into known code: executable checks

A forwarding proxy at address 3 delegates every call to an implementation at address 17. Each
check enters the proxy through its raw entry with real calldata bytes and reads what the
implementation's code did to the proxy's storage and what it saw as `msg.sender`, `msg.value`
and `address(this)`.
-/

namespace Compiler.DelegateCallModelTest

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DelegateCall
open Compiler.CompilationModel.ByteExternalCall (Adversary Response)

private def oracle : DenoteOracle :=
  { mappingSlot := fun base key => base + key, keccakMemorySlice := fun _ _ _ => 0 }

/-- No other account answers. -/
private def nobody : Adversary Verity.ContractState Verity.StorageKey where
  accepts _ _ := false
  respond _ _ := .exceptional []
  valid _ _ := by simp [Response.valid]

/-- The body `DelegateCall.forwarder_runs_target` is about, with a literal target. -/
private def forwardTo (target : Nat) : List Stmt :=
  forwarder "ok" (.literal target)

/-- The same body with the copy written as the `calldatacopy` statement. -/
private def copyForwardTo (target : Nat) : List Stmt :=
  calldatacopyForwarder "ok" (.literal target)

private def proxy : CompilationModel :=
  { name := "Proxy", fields := [{ name := "admin", ty := .uint256 }], constructor := none
    functions := [] }

private def implementation : CompilationModel :=
  { name := "Implementation", fields := [{ name := "count", ty := .uint256 }]
    constructor := none, functions := [] }

/-- Selectors 1 to 5: a non-payable write, a payable read of the call context, a write followed
by a revert, a payable write, and a second hop into the library at address 18. -/
private def implementationDispatch : SourceDispatch :=
  { entries :=
      [ (1, { name := "bump", params := [{ name := "by", ty := .uint256 }], returnType := none
              body := [.setStorage "count" (.add (.storage "count") (.param "by")), .stop] }),
        (2, { name := "context", params := [], returnType := none, isPayable := true
              body := [.returnValues [.caller, .contractAddress, .msgValue]] }),
        (3, { name := "refuse", params := [], returnType := none
              body := [.setStorage "count" (.literal 99), .revertEmpty] }),
        (4, { name := "pay", params := [], returnType := none, isPayable := true
              body := [.setStorage "count" .msgValue, .stop] }),
        (5, { name := "relay", params := [], returnType := none, isPayable := true
              body := forwardTo 18 }) ] }

private def library : SourceDispatch :=
  { entries :=
      [ (5, { name := "relay", params := [], returnType := none, isPayable := true
              body := [.setStorage "count" (.add (.storage "count") (.literal 1000)),
                .returnValues [.caller, .contractAddress]] }) ] }

private def codeAt (target : Nat) : Option DelegateTarget :=
  if target = 17 then some (.code { spec := implementation, dispatch := implementationDispatch })
  else if target = 18 then some (.code { spec := implementation, dispatch := library })
  else if target = 19 then some .empty
  else none

private def initial : Verity.ContractState :=
  Verity.defaultState.withStorageWords fun key => if key == .slot 0 then 41 else 0

private def call (selector : Nat) (args : List Nat) : List UInt8 :=
  (wordBytes selector).drop 28 ++ args.flatMap wordBytes

/-- Split return data into 32-byte words. -/
private def words (bytes : List UInt8) : List Nat :=
  (List.range (bytes.length / 32)).map fun index =>
    ((bytes.drop (32 * index)).take 32).foldl (fun acc byte => acc * 256 + byte.toNat) 0

private def forwarding (target : Nat) (statement : Bool := false) : SourceDispatch :=
  { entries := []
    fallback := some
      { name := "fallback", params := [], returnType := none, isPayable := true
        body := if statement then copyForwardTo target else forwardTo target } }

/-- Call the proxy from account 5. Reports success, the exact return or revert data as words
(`none` when the model has no exact payload), and the proxy's slot 0. -/
private def observed (payload : List UInt8) (value : Nat := 0) (fuel : Nat := 2)
    (target : Nat := 17) (statement : Bool := false) : Option (Bool × Option (List Nat) × Nat) :=
  let tx : DenoteTransaction :=
    { sender := 5, msgValue := value, thisAddress := 3, functionSelector := 0, args := [] }
  match denoteRawWithWorld oracle proxy (forwarding target statement) payload tx initial
      (environment oracle codeAt nobody 90000 fuel) with
  | .ok (result, world) =>
      some (result.success,
        (if result.success then result.returnData else result.revertData).map words,
        (world.storageWords (.slot 0)).val)
  | .error _ => none

-- The implementation's code writes the proxy's storage.
#guard observed (call 1 [5]) == some (true, some [], 46)
-- It sees the proxy's caller, the proxy's address and the proxy's value.
#guard observed (call 2 []) (value := 7) == some (true, some [5, 3, 7], 41)
#guard observed (call 4 []) (value := 7) == some (true, some [], 7)
-- A non-payable function refuses the inherited value.
#guard observed (call 1 [5]) (value := 7) == some (false, some [], 41)
-- A revert undoes the write made before it.
#guard observed (call 3 []) == some (false, some [], 41)
-- Calldata the implementation's dispatch rejects reverts with no data.
#guard observed (call 9 []) == some (false, some [], 41)
#guard observed (call 1 []) == some (false, some [], 41)
#guard observed [] == some (false, some [], 41)
-- The implementation delegates again: the library still runs on the proxy.
#guard observed (call 5 []) == some (true, some [5, 3], 1041)
-- The body that copies with the `calldatacopy` statement behaves the same.
#guard observed (call 1 [5]) (statement := true) == some (true, some [], 46)
#guard observed (call 2 []) (value := 7) (statement := true) == some (true, some [5, 3, 7], 41)
#guard observed (call 3 []) (statement := true) == some (false, some [], 41)
-- A target without code succeeds and changes nothing.
#guard observed (call 1 [5]) (target := 19) == some (true, some [], 41)
-- Outside the domain the run has no exact outcome: an unknown target that the base adversary
-- rejects, and a frame nested deeper than the fuel.
#guard observed (call 1 [5]) (target := 20) == some (false, none, 41)
#guard observed (call 1 [5]) (fuel := 0) == some (false, none, 41)
#guard observed (call 5 []) (fuel := 1) == some (false, none, 41)

end Compiler.DelegateCallModelTest
