import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.RootLoopJumpSequenceModel

namespace SolidityImportSmoke.RootLoopJumpChecks
open Compiler.CompilationModel

-- `break` / `continue` in root `for` loops are imported (the A/C campaign is `check_root_loop_jump.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.RootLoopJumpSequenceModel.model
  (List.range SolidityImportSmoke.RootLoopJumpSequenceModel.model.functions.length)
  .osaka).isOk

-- `break` in a root `while` loop keeps the rejection.
/--
error: RootLoopJumpSequence.sol:163:13: IfStatement: [solidity-import:unsupported] break or continue inside a linear while loop is unsupported
closure: RootLoopJumpUnsupported.whileBreak
if (i == 2) break
-/
#guard_msgs in
solidity_import whileBreak from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function whileBreak(uint256)

-- `break` over a counter declared before the loop: its value after the loop would differ.
/--
error: RootLoopJumpSequence.sol:172:9: ForStatement: [solidity-import:unsupported] a for loop over a pre-declared counter must not break
closure: RootLoopJumpUnsupported.predeclaredBreak
for (i = 0; i < n; ++i) {
            if (i == 2) break;
        }
-/
#guard_msgs in
solidity_import predeclaredBreak from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function predeclaredBreak(uint256)

-- `continue` in a loop that steps its counter in the body.
/--
error: RootLoopJumpSequence.sol:180:9: ForStatement: [solidity-import:unsupported] a for loop without loopExpression must not continue
closure: RootLoopJumpUnsupported.bodyStepContinue
for (uint256 i = 0; i < n;) {
            if (i == 2) {
                unchecked { ++i; }
                continue;
-/
#guard_msgs in
solidity_import bodyStepContinue from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function bodyStepContinue(uint256)

end SolidityImportSmoke.RootLoopJumpChecks
