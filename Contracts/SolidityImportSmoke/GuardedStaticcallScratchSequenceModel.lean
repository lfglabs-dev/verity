import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Model driver for `check_yul_memory_call.py --variant guarded-staticcall` (`raw-static-oracle-v1`
plus EVM identity precompile `0x04` and configurable `leftoverConstant`). -/
namespace SolidityImportSmoke.GuardedStaticcallScratchSequenceModel
open Compiler.CompilationModel Compiler.CompilationModel.ByteExternalCall
solidity_import imported from "Contracts/SolidityImportSmoke" entry "GuardedStaticcallScratchSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract GuardedStaticcallScratchFixture
  function probeEqAnd(address,uint256,bytes)
  function probeGtIf(address,uint256,bytes)
  function probeIszeroLtAnd(address,uint256,bytes)
  function probeIfEqOverwrite(address,uint256,bytes)
  function probeViewScratchIn(address,uint256)
  function probeIdentity(uint256,bytes)
  function read(uint256)
#guard imported.report.functions.length == 7 && imported.report.functions.all (·.denoteCovered)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
def configure (input : Lean.Json) : Except String Denote.ByteCallEnvironment := do
  let base ← SolidityImport.StaticOracleMocks.configure input
  let word : Nat ← match (← input.getObjVal? "byteCallEnvironment").getObjVal? "leftoverConstant" with
    | .ok (.str s) => match s.toNat? with | some n => pure n | none => throw "invalid leftoverConstant"
    | _ => pure 0
  return { base with adversary := base.adversary.map fun adv =>
    { respond := fun req w => if req.kind == .staticcall && req.value == 0 && req.target == 4 then .success w req.calldata [] else adv.respond req w
      accepts := fun req w => (req.kind == .staticcall && req.value == 0 && req.target == 4) || adv.accepts req w
      valid := by
        intro req w
        by_cases h : (req.kind == .staticcall && req.value == 0 && req.target == 4) = true
        · simp [h, Response.valid]
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact adv.valid req w
      leftoverWord := fun _ _ => some word } }
end SolidityImportSmoke.GuardedStaticcallScratchSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do (← parsed.getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.GuardedStaticcallScratchSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.GuardedStaticcallScratchSequenceModel.model
        SolidityImportSmoke.GuardedStaticcallScratchSequenceModel.oracle args
        (configure := SolidityImportSmoke.GuardedStaticcallScratchSequenceModel.configure)
