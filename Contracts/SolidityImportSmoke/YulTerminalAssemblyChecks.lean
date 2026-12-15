import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke, kernel coverage (`denoteCovered = true`), and located `#guard_msgs` fail-closed
rejection boundaries for terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`).
-/
namespace SolidityImportSmoke.YulTerminalAssemblyChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import termIr from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssembly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyFixture
  function verifyLike(bytes32, bytes32, bytes)
  function revertBounded(uint256)
  function nestedReturn(uint256)

example := termIr.covered

solidity_import cancunIr from "Contracts/SolidityImportSmoke"
  entry "SolcVersionProbe.sol"
  using { solc := "0.8.39+commit.ce47f2c8", evmVersion := "cancun", viaIR := true,
          optimizerRuns := some 1000000, bytecodeHash := "ipfs" }
  contract SolcVersionProbe
  function digest(bytes32)

example := cancunIr.covered

#guard termIr.report.functions.all (·.denoteCovered)
#guard termIr.model.functions.any (fun f => f.isInternal && f.name == "__yul_verifyLike_hashPair")

private def hasLocalCopy (helper localName : String) : Bool :=
  termIr.model.functions.any fun fn =>
    fn.isInternal && fn.name == "__yul_nestedReturn_" ++ helper &&
      match fn.params, fn.body with
      | [input], .letVar binding (.param source) :: _ =>
          binding == localName && source == input.name && source != binding
      | _, _ => false

#guard ["finish", "outer", "pair"].all fun helper => hasLocalCopy helper "word"
#guard hasLocalCopy "single" "_verity_arg_0"

private def nestedResult (value : Nat) : Option (Bool × List Nat) := do
  let fn ← termIr.model.functions.find? (·.name == "nestedReturn")
  let result := Denote.denoteFunction Differential.oracle termIr.model fn
    { sender := 0, functionSelector := 0, args := [value] } Verity.defaultState
  return (result.success, result.returnWords)

#guard nestedResult 0 == some (true, [9])
#guard nestedResult 1 == some (true, [42])
#guard nestedResult 2 == some (true, [42])
#guard nestedResult 7 == some (true, [7])
#guard runFunction Differential.oracle termIr.model "nestedReturn" Verity.defaultState
  [("value", 1)] == some [42]
#guard runFunction Differential.oracle termIr.model "__yul_nestedReturn_finish" Verity.defaultState
  [("word", 7)] == none

private def localHelper (body : List Stmt) : FunctionSpec :=
  { name := "local", params := [], returnType := none, isInternal := true, body }

private def twice : List Stmt := [.internalCall "local" [], .internalCall "local" []]

private def helperCovered (body : List Stmt) : Bool :=
  modelImportCovered { termIr.model with functions := [localHelper body] }

#guard !helperCovered [.internalCall "missing" []]
#guard !helperCovered [.ite (.literal 1) twice []]
#guard !modelImportCovered { termIr.model with functions := [localHelper [], localHelper []] }
#guard !modelImportCovered { termIr.model with functions := [localHelper [],
  { localHelper [.internalCall "local" [.literal 0]] with name := "caller" }] }
#guard !modelImportCovered { termIr.model with functions := [localHelper [],
  { localHelper [.internalCallAssign ["out"] "local" []] with name := "caller" }] }

#guard onlyLocalAssemblyBarriers #[localHelper []] twice
#guard !onlyLocalAssemblyBarriers #[localHelper [.internalCall "unknown" []]] twice
#guard !onlyLocalAssemblyBarriers #[localHelper [.internalCall "local" [.literal 0]]] twice
#guard !onlyLocalAssemblyBarriers #[localHelper [.externalCallBind [] "invoke" []]] twice
#guard !onlyLocalAssemblyBarriers #[localHelper [.ite (.literal 1) [.setStorage "slot" (.literal 1)] []]] twice
#guard !onlyLocalAssemblyBarriers #[localHelper []] (twice ++ [.setStorage "slot" (.literal 1)])

private def deepChainSucceeds : Bool :=
  let callNext := fun index : Nat => Stmt.internalCall s!"helper{index}" []
  let helpers := (List.range 17).map fun index =>
    { localHelper (if index == 16 then [] else [callNext (index + 1)]) with name := s!"helper{index}" }
  let root := { localHelper [callNext 0, .return (.literal 42)] with
    name := "entry", isInternal := false, returns := [.uint256] }
  let model := { termIr.model with functions := root :: helpers }
  let result := Denote.denoteFunction Differential.oracle model root
    { sender := 0, functionSelector := 0, args := [] } Verity.defaultState
  result.success && result.returnValue == some 42

#guard deepChainSucceeds

solidity_import frameIr from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssembly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyFixture
  function readFrame(uint256)
  function digestWord(uint256)

#guard frameIr.model.functions.any (fun fn => fn.isInternal && fn.name == "__yul_readFrame_readArgument")
#guard frameIr.readFrame Differential.oracle Verity.defaultState 7 == some 7
#guard frameIr.readFrame Differential.oracle
  { Verity.defaultState with calldata := [88, 99], calldataSize := 68 } 7 == some 7
#guard frameIr.model.functions.any (fun fn => fn.name == "digestWord" &&
  fn.localObligations.any (fun item => item.name == "solidity_assembly_memory" &&
    (item.proofStatus matches .unchecked)))

solidity_import termSurvey from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssembly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none",
          collectUnsupported := true }
  contract YulTerminalAssemblyFixture
  function verifyLike(bytes32, bytes32, bytes)
  function revertBounded(uint256)
  function nestedReturn(uint256)

#guard termSurvey.report.functions.all (·.denoteCovered)

#guard
  match Compiler.CompilationModel.compile termIr.model [1, 2, 3] .osaka with
  | .error _ => false
  | .ok _ => true

/--
error: YulTerminalAssemblyRejections.sol:8:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory offset must have a static bound
closure: YulTerminalAssemblyRejections.unboundedMstore
mstore(off, v)
-/
#guard_msgs in
solidity_import rejUnbounded from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function unboundedMstore(uint256, uint256)

/--
error: YulTerminalAssemblyRejections.sol:15:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory range may reach 4128, beyond 4096
closure: YulTerminalAssemblyRejections.beyondLimitMstore
mstore(0x1000, v)
-/
#guard_msgs in
solidity_import rejBeyondLimit from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function beyondLimitMstore(uint256)

/--
error: YulTerminalAssemblyRejections.sol:22:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly memory range may reach 4112, beyond 4096
closure: YulTerminalAssemblyRejections.beyondLimitMstore8
mstore8(0x0ff0, v)
-/
#guard_msgs in
solidity_import rejBeyondLimitMstore8 from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function beyondLimitMstore8(uint256)

/--
error: YulTerminalAssemblyRejections.sol:30:13: YulFunctionCall: [solidity-import:unsupported] terminal inline assembly return size must be a whole number of words
closure: YulTerminalAssemblyRejections.unalignedReturn
return(0, 17)
-/
#guard_msgs in
solidity_import rejUnalignedReturn from "Contracts/SolidityImportSmoke"
  entry "YulTerminalAssemblyRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulTerminalAssemblyRejections
  function unalignedReturn(uint256)

end SolidityImportSmoke.YulTerminalAssemblyChecks
