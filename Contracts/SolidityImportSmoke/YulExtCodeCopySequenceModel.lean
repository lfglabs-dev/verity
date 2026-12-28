import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
/-! Differential sequence driver for bounded inline-assembly `extcodecopy` into scratch space. -/
namespace SolidityImportSmoke.YulExtCodeCopySequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulExtCodeCopySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulExtCodeCopyFixture
  function selfMarkers() function hasSelfMarker()
  function copySlices(address) function copyWideAndMasked(address)
  function copyZeroHugeDirty(uint256) function copyPreservesHeap(address,address)
  function copyDirtyHeap(address) function recordPrefix(address) function revertSlice(address)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulExtCodeCopySequenceModel
def main (args : List String) : IO UInt32 := match args with
  | ["compile", selectorsFile, output] => do
      let raw ← IO.FS.readFile selectorsFile
      let selectors ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.YulExtCodeCopySequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled)); return 0
  | _ => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulExtCodeCopySequenceModel.model SolidityImportSmoke.YulExtCodeCopySequenceModel.oracle args
