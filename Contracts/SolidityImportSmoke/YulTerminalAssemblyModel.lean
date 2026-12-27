import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Model driver of the terminal inline-assembly campaign (`check_yul_terminal_assembly.py`). -/

namespace SolidityImportSmoke.YulTerminalAssemblyModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulTerminalAssembly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyFixture
  function verifyLike(bytes32,bytes32,bytes)
  function foldDigest(bytes32,bytes32,bytes)
  function revertBounded(uint256)
  function nestedHalt(uint256)
  function haltingValue(uint256)
  function reassignedParameter(uint256)
  function deepChain(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.YulTerminalAssemblyModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulTerminalAssemblyModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.YulTerminalAssemblyModel.model
        SolidityImportSmoke.YulTerminalAssemblyModel.oracle args
