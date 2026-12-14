import Compiler.SolidityImport.SequenceRunner
import Contracts.SolidityImportSmoke.PayableDispatchModels

/-! What the Denote side does with a call's value and with a call that selects no function, on the
four models of `PayableDispatchSequence.sol` (the models route B of `check_payable_dispatch.py`
runs, there against solc's bytecode and the Verity-compiled model).

* A frame holds the call's value before its code runs (`enterFrame`): a payable function reads its
  own payment in its balance, the value stays after a success, and a revert gives it back (the
  rollback point is the world before the value moved).
* A function that is not payable reverts with empty data on a nonzero value, before its body.
* A call whose calldata selects no function (`defaultDispatch`) runs `receive` for empty calldata,
  else `fallback`, else reverts with empty data; a `fallback` that is not payable reverts on a
  value like any other function.

The selectors are keccak256 of the signatures, computed outside Lean. -/
namespace SolidityImportSmoke.PayableDispatchChecks
open Lean Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions
open SolidityImportSmoke.PayableDispatchModels

private def depositSelector : Nat := 0xd0e30db0
private def depositUpToSelector : Nat := 0xb68ce7a2
private def peekSelector : Nat := 0x59e02dd7
private def incrementSelector : Nat := 0x7cf5dab0
private def readSelector : Nat := 0x57de26a4
/-- A selector none of the models has. -/
private def unknownSelector : Nat := 0xdeadbeef

/-- One call: `calldata := none` is empty calldata, `some (selector, words)` a selector and whole
argument words; `defaulted` says the calldata selects no function of the model. -/
private structure Call where
  name : String
  calldata : Option (Nat × List Nat)
  value : Nat := 0
  defaulted : Bool := false

private def selectCall (name : String) (selector : Nat) (args : List Nat := [])
    (value : Nat := 0) : Call :=
  { name, calldata := some (selector, args), value }

/-- Empty calldata: `receive`, else `fallback`, else a revert. -/
private def bareCall (value : Nat := 0) : Call :=
  { name := "empty", calldata := none, value, defaulted := true }

/-- A selector the model does not have. -/
private def otherCall (value : Nat := 0) (args : List Nat := []) : Call :=
  { name := "unmatched", calldata := some (unknownSelector, args), value, defaulted := true }

private def readCall : Call := selectCall "read" readSelector

/-- The runner's input for `call`; `overrides` replace fields by name. -/
private def txJson (index : Nat) (call : Call) (overrides : List (String × Json) := []) : Json :=
  let fields : List (String × Json) := [
    ("id", toJson (toString index)), ("function", toJson call.name),
    ("args", toJson (((call.calldata.map (·.2)).getD []).map toString)),
    ("sender", toJson "2"), ("target", toJson "1"), ("value", toJson (toString call.value)),
    ("timestamp", toJson "100"), ("blockNumber", toJson "1"),
    ("observe", toJson (#[] : Array Json))] ++
    (match call.calldata with
      | some (selector, _) => [("selector", toJson (toString selector))]
      | none => [("calldataLength", toJson "0")]) ++
    (if call.defaulted then [("defaultDispatch", toJson true)] else [])
  Json.mkObj (fields.map fun (key, value) => (key, (overrides.lookup key).getD value))

private def input (transactions : List Json) : Json := Json.mkObj [
  ("account", toJson "1"), ("storage", toJson (#[] : Array Json)),
  ("transactions", Json.arr transactions.toArray)]

private def zeroOracle : Denote.DenoteOracle := ⟨fun _ _ => 0, fun _ _ _ => 0⟩

private def numbered (calls : List Call) : List Json :=
  ((List.range calls.length).zip calls).map fun (index, call) => txJson index call

/-- Status and return data of every call of `calls`, run in order on `model`. -/
private def outcomes (model : CompilationModel) (calls : List Call) :
    Option (List (String × String)) :=
  match SequenceRunner.execute model zeroOracle (input (numbered calls)) with
  | .error _ => none
  | .ok rows =>
      (rows.getArr?.toOption.map (·.toList)).bind fun rows =>
        rows.mapM fun row => do
          let status ← (row.getObjValAs? String "status").toOption
          let data ← (row.getObjValAs? String "data").toOption
          pure (status, data)

/-- The runner's error for `transactions`, if it has one. -/
private def rejection (model : CompilationModel) (transactions : List Json) : Option String :=
  match SequenceRunner.execute model zeroOracle (input transactions) with
  | .error message => some message
  | .ok _ => none

private def words (values : List Nat) : String :=
  "0x" ++ String.join (values.map fun value =>
    String.ofList ((Compiler.Hex.natToHex value 64).toList.drop 2))

private def succeeded (data : String := "0x") : String × String := ("ok", data)
private def reverted : String × String := ("revert", "0x")

-- Value credited before the code runs, kept on a success and given back on a revert; a function
-- that is not payable, a `view` function included, reverts on any value.
#guard outcomes modelNone
    [selectCall "deposit" depositSelector (value := 5), readCall,
     selectCall "peek" peekSelector (value := 7), readCall,
     -- Credits `total`, then reverts because 4 exceeds 3: nothing of it remains.
     selectCall "depositUpTo" depositUpToSelector [3] (value := 4), readCall,
     selectCall "depositUpTo" depositUpToSelector [4] (value := 4), readCall,
     selectCall "read" readSelector (value := 1),
     selectCall "increment" incrementSelector [2] (value := 1),
     selectCall "increment" incrementSelector [2], readCall] =
  some [succeeded, succeeded (words [5, 1, 5]), succeeded (words [7, 12]),
        succeeded (words [5, 1, 12]), reverted, succeeded (words [5, 1, 12]), succeeded,
        succeeded (words [9, 2, 16]), reverted, reverted, succeeded, succeeded (words [9, 4, 16])]

-- Neither `receive` nor `fallback`: every call that selects no function reverts, whatever it
-- carries, and leaves nothing behind.
#guard outcomes modelNone [bareCall, bareCall 3, otherCall, otherCall 4 [1, 2], readCall] =
  some [reverted, reverted, reverted, reverted, succeeded (words [0, 0, 0])]

-- `fallback` only, payable: it runs for empty calldata too, and takes the value.
#guard outcomes modelFallback [bareCall, bareCall 3, otherCall, otherCall 4 [1, 2], readCall] =
  some [succeeded, succeeded, succeeded, succeeded, succeeded (words [7, 40000, 7])]

-- `receive` only: empty calldata runs it, every other unmatched call reverts.
#guard outcomes modelReceive [bareCall, bareCall 3, otherCall, otherCall 4 [1, 2], readCall] =
  some [succeeded, succeeded, reverted, reverted, succeeded (words [3, 200, 3])]

-- Both: empty calldata runs `receive`, other unmatched calls run `fallback`, which is not
-- payable here, so a value sent with one reverts.
#guard outcomes modelBoth [bareCall, bareCall 3, otherCall, otherCall 4 [1, 2], readCall] =
  some [succeeded, succeeded, succeeded, reverted, succeeded (words [3, 10200, 3])]

-- A selector the model has is not a default call.
#guard rejection modelBoth
    [txJson 0 { selectCall "deposit" depositSelector with defaulted := true }] =
  some "default dispatch declared for calldata that selects a model function"

-- Empty calldata selects no function, so it is a default call or no call.
#guard rejection modelBoth [txJson 0 { bareCall with defaulted := false }] =
  some "empty calldata selects no model function"

-- Empty calldata has no argument words, and its length is zero.
#guard rejection modelBoth [txJson 0 bareCall [("args", toJson ["1"])]] =
  some "empty calldata has no argument words"
#guard rejection modelBoth [txJson 0 bareCall [("calldataLength", toJson "4")]] =
  some "model calldata length must be zero when given"

-- The entry points are reached by calldata, never by name: a call that names `receive` or
-- `fallback` and carries a selector still has to select a function of the model.
#guard rejection modelBoth [txJson 0 (selectCall "receive" 0)] =
  some "model function must resolve uniquely: receive"

-- Two entry points of one kind would not say which one runs.
#guard rejection { modelReceive with functions := modelReceive.functions ++ [receive] }
    [txJson 0 bareCall] = some "ambiguous model entry point"

/-! The frame itself (`enterFrame`), without dispatch. -/

private def holding (value : Nat) : Verity.ContractState :=
  { Verity.defaultState with msgValue := Verity.Core.Uint256.ofNat value }

-- The value is credited to both views of the account's balance, and only a value is.
#guard (enterFrame (holding 7)).selfBalance.val = 7
#guard ((enterFrame (holding 7)).accountWorld (holding 7).thisAddress).balance.val = 7
#guard (enterFrame (holding 0)).selfBalance.val = 0

/-- `depositUpTo` run as a frame with `limit`: a success holds the value (and `total`), a revert
rolls back to the world before the value moved. -/
private def depositUpToFrame (limit value : Nat) : Option (Bool × Nat × Nat) :=
  match executeBody zeroOracle fields (holding value) [("limit", limit)] depositUpTo.body with
  | .ok result =>
      some (result.success, result.world.selfBalance.val, (result.world.storage 0).val)
  | .error _ => none

#guard depositUpToFrame 10 7 = some (true, 7, 7)
#guard depositUpToFrame 3 7 = some (false, 0, 0)
#guard depositUpToFrame 7 7 = some (true, 7, 7)

end SolidityImportSmoke.PayableDispatchChecks
