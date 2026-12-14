import Contracts.SolidityImportSmoke.PayableDispatchModels

/-! Model driver of the `PayableDispatchNone` campaign: `compile SELECTORS OUT` or the Denote
sequence runner (`check_payable_dispatch.py`, variant `none`). -/

def main (args : List String) : IO UInt32 :=
  SolidityImportSmoke.PayableDispatchModels.run
    SolidityImportSmoke.PayableDispatchModels.modelNone args
