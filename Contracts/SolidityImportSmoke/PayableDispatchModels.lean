import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! The models of `PayableDispatchSequence.sol`, written by hand: no importer root selects a
`fallback`, and the four combinations of default entry points (neither, `fallback` only, `receive`
only, both) are a property of the dispatcher rather than of an imported function, so the payable
entry points and the default entry points are stated here, once, and run on the three routes of
`check_payable_dispatch.py` (solc's bytecode of the Solidity twin, the Denote sequence runner, the
Verity-compiled model). -/
namespace SolidityImportSmoke.PayableDispatchModels
open Compiler.CompilationModel

def fields : List Field :=
  [{ name := "total", ty := .uint256 }, { name := "count", ty := .uint256 }]

def accepted : EventDef :=
  { name := "Accepted"
    params := [{ name := "from", ty := .address, kind := .indexed },
               { name := "amount", ty := .uint256, kind := .unindexed }] }

private def add (field : String) (delta : Expr) : Stmt :=
  .setStorage field (.add (.storage field) delta)

/-- `deposit()`, payable: the value is added to `total` and the call counted and logged. -/
def deposit : FunctionSpec :=
  { name := "deposit", params := [], returnType := none, isPayable := true
    body := [add "total" .msgValue, add "count" (.literal 1), .emit "Accepted" [.caller, .msgValue],
      .stop] }

/-- `depositUpTo(limit)`, payable: credits first and reverts, with empty data, above `limit`. -/
def depositUpTo : FunctionSpec :=
  { name := "depositUpTo", params := [{ name := "limit", ty := .uint256 }], returnType := none
    isPayable := true
    body := [add "total" .msgValue, .ite (.gt .msgValue (.param "limit")) [.revertEmpty] [],
      add "count" (.literal 1), .stop] }

/-- `peek()`, payable: its own payment and its own balance. -/
def peek : FunctionSpec :=
  { name := "peek", params := [], returnType := none, returns := [.uint256, .uint256]
    isPayable := true
    body := [.returnValues [.msgValue, .selfBalance]] }

/-- `increment(by)`, not payable. -/
def increment : FunctionSpec :=
  { name := "increment", params := [{ name := "by", ty := .uint256 }], returnType := none
    body := [add "count" (.param "by"), .stop] }

/-- `read()`, a `view` function, which is not payable either. -/
def read : FunctionSpec :=
  { name := "read", params := [], returnType := none, returns := [.uint256, .uint256, .uint256]
    isView := true
    body := [.returnValues [.storage "total", .storage "count", .selfBalance]] }

def common : List FunctionSpec := [deposit, depositUpTo, peek, increment, read]

/-- `receive() external payable`: counts 100 and takes the value. -/
def receive : FunctionSpec :=
  { name := "receive", params := [], returnType := none, isPayable := true
    body := [add "total" .msgValue, add "count" (.literal 100),
      .emit "Accepted" [.caller, .msgValue], .stop] }

/-- `fallback() external payable`: counts 10000 and takes the value. -/
def payableFallback : FunctionSpec :=
  { name := "fallback", params := [], returnType := none, isPayable := true
    body := [add "total" .msgValue, add "count" (.literal 10000),
      .emit "Accepted" [.caller, .msgValue], .stop] }

/-- `fallback() external`: counts 10000. -/
def nonpayableFallback : FunctionSpec :=
  { name := "fallback", params := [], returnType := none
    body := [add "count" (.literal 10000), .stop] }

def withEntries (name : String) (special : List FunctionSpec) : CompilationModel :=
  { name, fields, events := [accepted], constructor := none, functions := common ++ special }

/-- Neither default entry point. -/
def modelNone : CompilationModel := withEntries "PayableDispatchNone" []
/-- `fallback` only (payable). -/
def modelFallback : CompilationModel := withEntries "PayableDispatchFallback" [payableFallback]
/-- `receive` only. -/
def modelReceive : CompilationModel := withEntries "PayableDispatchReceive" [receive]
/-- Both: `receive` and a fallback that is not payable. -/
def modelBoth : CompilationModel :=
  withEntries "PayableDispatchBoth" [receive, nonpayableFallback]

def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

/-- A model driver: `compile SELECTORS OUT` writes the Yul of the compiled model, anything else is
the sequence runner. -/
def run (model : CompilationModel) (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ => SolidityImport.SequenceRunner.run model oracle args

end SolidityImportSmoke.PayableDispatchModels
