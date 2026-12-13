import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.RootLoopJumpSequenceModel

namespace SolidityImportSmoke.RootLoopJumpChecks
open Compiler.CompilationModel

-- `break` and `continue` in the counter `for` loops of root functions are imported (the A/B/C
-- campaign is `check_root_loop_jump.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.RootLoopJumpSequenceModel.model
  (List.range SolidityImportSmoke.RootLoopJumpSequenceModel.model.functions.length)
  .osaka).isOk

-- `break` in a loop over a counter declared before the loop keeps its rejection: the counter is
-- still readable after the loop, and its value at the exit is not modeled for a `break`.
/--
error: RootLoopJumpSequence.sol:216:9: ForStatement: [solidity-import:unsupported] a for loop over a pre-declared counter must not break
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

-- A narrow counter below a wider bound panics when it overflows, so the exit is not a plain
-- fall-through: a body with `break`, `continue` or `return` keeps the rejection.
/--
error: RootLoopJumpSequence.sol:224:14: VariableDeclaration: [solidity-import:unsupported] a uint8 for loop counter with a wider bound requires a body without return, break or continue
closure: RootLoopJumpUnsupported.narrowBreak
uint8 i
-/
#guard_msgs in
solidity_import narrowBreak from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function narrowBreak(uint256)

-- A condition other than `counter < bound` has no derivable iteration bound, jump or not.
/--
error: RootLoopJumpSequence.sol:232:29: BinaryOperation: [solidity-import:unsupported] a for loop condition must be counter < bound
closure: RootLoopJumpUnsupported.squareBound
i * i < n
-/
#guard_msgs in
solidity_import squareBound from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function squareBound(uint256)

-- A bound that the body assigns is not loop invariant: a jump does not make the loop importable.
/--
error: RootLoopJumpSequence.sol:240:33: Identifier: [solidity-import:unsupported] a for loop bound must be a literal, a parameter or an unassigned local
closure: RootLoopJumpUnsupported.movingBound
n
-/
#guard_msgs in
solidity_import movingBound from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function movingBound(uint256)

-- A counter that the body assigns has no stride: a `continue` does not make it importable.
/--
error: RootLoopJumpSequence.sol:249:14: VariableDeclaration: [solidity-import:unsupported] a for loop counter must not be assigned in the loop body
closure: RootLoopJumpUnsupported.movedCounter
uint256 i
-/
#guard_msgs in
solidity_import movedCounter from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function movedCounter(uint256)

-- A storage array length bound with a body that writes storage is not stable across iterations.
/--
error: RootLoopJumpSequence.sol:260:33: MemberAccess: [solidity-import:unsupported] a storage array length loop bound requires a body without state-changing calls, inline assembly or storage reference writes
closure: RootLoopJumpUnsupported.growingItems
items.length
-/
#guard_msgs in
solidity_import growingItems from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function growingItems(uint256)

-- `do { ... } while (...)` is not a counter loop: a `break` does not make it importable.
/--
error: RootLoopJumpSequence.sol:268:9: DoWhileStatement: [solidity-import:unsupported] unsupported statement DoWhileStatement
closure: RootLoopJumpUnsupported.doWhileBreak
do {
            if (n == 3) break;
            n -= 1;
        } while (n > 0);

-/
#guard_msgs in
solidity_import doWhileBreak from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpUnsupported
  function doWhileBreak(uint256)

end SolidityImportSmoke.RootLoopJumpChecks
