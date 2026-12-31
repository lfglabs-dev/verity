import Compiler.SolidityImport.Import

/-!
Shape checks for calldata elements and members as typed call arguments (#3265,
`CalldataElementCallArgumentSequence.sol`): on both pipelines every check of an argument (index
bound, dirty word, divisor) is a statement before the call module, none is after it but the
call's own result, and `note`'s code check stands between the last argument and the call. A/B/C
parity runs in `check_calldata_element_call_argument.py`.
-/
namespace SolidityImportSmoke.CalldataElementCallArgumentChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import viaIr from "Contracts/SolidityImportSmoke"
  entry "CalldataElementCallArgumentSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataElementCallArgumentSequence
  function word(address,bytes32[],uint256)
  function indexThenDivision(address,uint256[],uint256,uint256)
  function memberNarrow(address,(bytes32,address,uint64,bool)[],uint256,uint256)
  function callThenIndex(address,uint256[],uint256,uint256)
  function note(address,uint64[],bool[],uint256,uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke"
  entry "CalldataElementCallArgumentSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataElementCallArgumentSequence
  function word(address,bytes32[],uint256)
  function indexThenDivision(address,uint256[],uint256,uint256)
  function memberNarrow(address,(bytes32,address,uint64,bool)[],uint256,uint256)
  function callThenIndex(address,uint256[],uint256,uint256)
  function note(address,uint64[],bool[],uint256,uint256)

/-- A body's top-level checks (`check`) and external modules, in order. -/
private def order (body : List Stmt) : List String :=
  body.filterMap fun
    | .ite .. | .require .. => some "check"
    | .ecm module _ => some module.name
    | _ => none

/-- On both pipelines, `name`'s last argument check is followed by exactly `expected`. -/
private def endsWith (name : String) (expected : List String) : Bool :=
  [viaIr.model, legacy.model].all fun model =>
    (model.functions.find? (·.name == name)).any fun f =>
      let steps := (order f.body).dropWhile (· == "check")
      steps == expected && steps.length < (order f.body).length

-- Nothing is checked after a view call: its arguments' checks all precede it.
#guard endsWith "word" ["solidityStaticBool"]
#guard endsWith "indexThenDivision" ["solidityStaticUint256"]
#guard endsWith "memberNarrow" ["solidityStaticUint256"]
-- The inner call precedes the bound check of the element on its right.
#guard endsWith "callThenIndex" ["solidityStaticUint256", "check", "solidityStaticUint256"]
-- The code check follows the arguments; the call's own checks follow the call.
#guard endsWith "note" ["solidityExtCodeSize", "check", "yulMemoryCall", "check", "check"]

end SolidityImportSmoke.CalldataElementCallArgumentChecks
