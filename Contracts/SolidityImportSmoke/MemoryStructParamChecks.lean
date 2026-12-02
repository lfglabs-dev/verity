import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Memory struct parameters bound from the caller's own memory struct (`MemoryStructParam.sol`).

A memory struct is a reference. When a caller passes its own memory struct to an internal helper,
in-place member writes in the helper (direct assignment, compound assignment, increment, decrement,
`delete`, tuple destructuring, nested helper forwarding, and `using for` library receiver calls)
mutate the caller's struct in place via by-reference flat-struct bindings. Returning the parameter
directly (an alias to the caller's struct) stays rejected with a located error, even when the
caller never writes either struct afterwards. Reads, writes to a struct built in the argument or
copied from storage, and writes to the helper's own struct also import cleanly.
-/
namespace SolidityImportSmoke.MemoryStructParamChecks
open Compiler.CompilationModel

solidity_profile memoryStruct where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

private def returns (model : CompilationModel) (name : String) (args : List Nat) (n : Nat) : Bool :=
  match model.functions.find? (·.name == name) with
  | some f =>
      let r := Denote.denoteFunction SolidityImport.Differential.oracle model f
        { sender := 1, functionSelector := 0, args } Verity.defaultState
      r.success && (r.returnWords == [n] || (r.returnWords.isEmpty && r.returnValue == some n))
  | none => false

-- A member write in the helper mutates the caller's struct in place (`p.a = 5; return 5 + 7`).
#guard_msgs in
solidity_import case1 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeDirect(uint256)

#guard returns case1.model "writeDirect" [100] 12
#guard returns case1.model "writeDirect" [0] 12

-- A compound member write (`p.a += 1; return (x + 1) + 7`).
#guard_msgs in
solidity_import case2 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeCompound(uint256)

#guard returns case2.model "writeCompound" [10] 18
#guard returns case2.model "writeCompound" [0] 8

-- A member increment (`p.a++; return (x + 1) + 7`).
#guard_msgs in
solidity_import case3 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeIncrement(uint256)

#guard returns case3.model "writeIncrement" [10] 18

-- A member decrement (`p = P(x + 1, 4); p.a--; return x + 7`).
#guard_msgs in
solidity_import case4 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeDecrement(uint256)

#guard returns case4.model "writeDecrement" [10] 17

-- A member delete (`delete p.a; return 0 + 7`).
#guard_msgs in
solidity_import case5 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeDelete(uint256)

#guard returns case5.model "writeDelete" [99] 7

-- A member as a tuple-assignment target (`(p.a, k) = (5, 1); return 5 + 1`).
#guard_msgs in
solidity_import case6 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeTuple(uint256)

#guard returns case6.model "writeTuple" [99] 6

-- A member write in a helper the first helper passes the struct to (`p.a = 5; return 5 + 8`).
#guard_msgs in
solidity_import case7 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeNested(uint256)

#guard returns case7.model "writeNested" [99] 13

-- A member write in a `using for` library function called on the struct (`p.a = 1; return 1 + 2`).
#guard_msgs in
solidity_import case8 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeReceiver(uint256)

#guard returns case8.model "writeReceiver" [99] 3

-- Returning the parameter.
/--
error: MemoryStructParam.sol:38:16: Identifier: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MemoryStructParam.returnDirect -> MemoryStructParam.same
p
-/
#guard_msgs in
solidity_import case9 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function returnDirect(uint256)

-- Returning the parameter in parentheses.
/--
error: MemoryStructParam.sol:41:16: TupleExpression: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MemoryStructParam.returnParen -> MemoryStructParam.sameParen
(p)
-/
#guard_msgs in
solidity_import case10 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function returnParen(uint256)

-- Returning the parameter from one branch of a conditional.
/--
error: MemoryStructParam.sol:44:16: Conditional: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MemoryStructParam.returnConditional -> MemoryStructParam.pick
c ? p : P(0, 0)
-/
#guard_msgs in
solidity_import case11 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function returnConditional(uint256)

-- Returning the parameter as a tuple component.
/--
error: MemoryStructParam.sol:47:17: Identifier: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MemoryStructParam.returnTuple -> MemoryStructParam.pair
p
-/
#guard_msgs in
solidity_import case12 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function returnTuple(uint256)

-- Reading the parameter's members.
#guard_msgs in
solidity_import case13 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function readOnly(uint256)

-- Writing a struct built in the argument: the caller has no reference to it.
#guard_msgs in
solidity_import case14 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeTemporary(uint256)

-- Writing and returning the helper's own struct.
#guard_msgs in
solidity_import case15 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeOwnStruct(uint256)

-- Writing a struct solc copies from storage into memory for the call.
#guard_msgs in
solidity_import case16 from "Contracts/SolidityImportSmoke" entry "MemoryStructParam.sol"
  using memoryStruct
  contract MemoryStructParam
  function writeStorageCopy(uint256)

private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

private theorem uint_five_add_seven :
    (Verity.Core.Uint256.ofNat 5 + Verity.Core.Uint256.ofNat 7).val = 12 := by decide

/-- `setA(p)` mutates the caller's `p.a` in place to `5`, so `writeDirect(x)` returns `5 + 7 = 12`
for every `uint256` input `x < 2 ^ 256` on an arbitrary oracle, world, sender, and selector. -/
theorem writeDirect_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) :
    (Denote.denoteFunction oracle case1.model (fnOf case1.model "writeDirect")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [12] := by
  have h1 : ("writeDirect" == "writeDirect") = true := by decide
  simp only [fnOf, case1.model, List.find?, h1, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.successResult, Denote.lookupValue, Denote.bindValue, Denote.boolWord,
    Denote.wordNormalize, Denote.applySlotAliasRanges, Denote.applySlotAliasRanges.go,
    findFieldWriteSlots_cons, findFieldWithResolvedSlot_cons,
    Denote.writeUintFieldSlots, Denote.writeUintSlots, Denote.readFieldWord,
    Verity.ContractState.writePhysicalSlots, Verity.ContractState.readSlot,
    Verity.ContractState.storage, uint_five_add_seven,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, Nat.mod_eq_of_lt hx]

end SolidityImportSmoke.MemoryStructParamChecks
