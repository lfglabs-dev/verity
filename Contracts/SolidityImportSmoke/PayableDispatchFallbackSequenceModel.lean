import Contracts.SolidityImportSmoke.PayableDispatchModels

/-! Model driver of the `PayableDispatchFallback` campaign: `compile SELECTORS OUT` or the Denote
sequence runner (`check_payable_dispatch.py`, variant `fallback`). -/

def main (args : List String) : IO UInt32 :=
  SolidityImportSmoke.PayableDispatchModels.run
    SolidityImportSmoke.PayableDispatchModels.modelFallback args
