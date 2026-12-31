import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.StaticStructTupleReturnSequenceModel

namespace SolidityImportSmoke.StaticStructTupleReturnChecks
open Compiler.CompilationModel

-- Functions with several results of which some are static `memory` structs are imported (the A/B/C
-- campaign is `check_static_struct_tuple_return.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.StaticStructTupleReturnSequenceModel.model
  (List.range SolidityImportSmoke.StaticStructTupleReturnSequenceModel.model.functions.length)
  .osaka).isOk

-- Every struct is inlined, one return word per member, nested members included.
#guard (SolidityImportSmoke.StaticStructTupleReturnSequenceModel.model.functions.find?
  (·.name == "forwards")).map (·.returns) ==
  some [.bytes32, .uintN 64, .uint256, .uint256, .uint256, .uint256]

-- `limit = other` makes the result share the local's memory: a later write through either name
-- is visible in both, which one binding per member cannot model.
/--
error: StaticStructTupleReturnRejections.sol:17:17: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: StaticStructTupleReturnRejections.assignedAlias
other
-/
#guard_msgs in
solidity_import assignedAlias from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function assignedAlias(uint256)

-- Two results that share one struct.
/--
error: StaticStructTupleReturnRejections.sol:23:13: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: StaticStructTupleReturnRejections.crossAlias
b
-/
#guard_msgs in
solidity_import crossAlias from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function crossAlias(uint256)

-- Exchanging two results' structs.
/--
error: StaticStructTupleReturnRejections.sol:29:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: StaticStructTupleReturnRejections.swappedAlias
b
-/
#guard_msgs in
solidity_import swappedAlias from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function swappedAlias(uint256)

-- A helper that hands one struct out twice: a write to one result changes the other.
/--
error: StaticStructTupleReturnRejections.sol:34:20: Identifier: [solidity-import:unsupported] returning one memory struct in two tuple components (an alias) is outside this slice
closure: StaticStructTupleReturnRejections.helperAlias -> StaticStructTupleReturnRejections._twice
l
-/
#guard_msgs in
solidity_import helperAlias from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function helperAlias(uint256)

-- Rebinding a parameter detaches it from the caller's struct.
/--
error: StaticStructTupleReturnRejections.sol:47:22: VariableDeclaration: [solidity-import:unsupported] reassigned flat struct parameters are outside this slice
closure: StaticStructTupleReturnRejections.parameterRebind -> StaticStructTupleReturnRejections._rebind
Limit memory target
-/
#guard_msgs in
solidity_import parameterRebind from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function parameterRebind(uint256)

-- A modifier that may skip or repeat the body.
/--
error: StaticStructTupleReturnRejections.sol:57:5: FunctionDefinition: [solidity-import:unsupported] a function whose modifier has _; in a branch or repeated must return scalar values
closure: StaticStructTupleReturnRejections.branchedModifier
function branchedModifier(uint256 x)
        external
        pure
        onlyPositive(x)
        returns (Limit memory
-/
#guard_msgs in
solidity_import branchedModifier from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function branchedModifier(uint256)

-- Beside a dynamic result, `abi.encode`'s lowering carries flat structs only.
/--
error: StaticStructTupleReturnRejections.sol:70:18: Identifier: [solidity-import:unsupported] unsupported ABI encoding argument type struct Receipt
closure: StaticStructTupleReturnRejections.nestedBesideArray
Receipt memory receipt
-/
#guard_msgs in
solidity_import nestedBesideArray from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function nestedBesideArray(uint256)

-- Results the return encoding does not carry: an array of dynamic structs, a dynamic struct, a
-- struct with a fixed array, a fixed array.
/--
error: StaticStructTupleReturnRejections.sol:79:38: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type struct Detail[]
closure: StaticStructTupleReturnRejections.structArray
Detail[] memory details
-/
#guard_msgs in
solidity_import structArray from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function structArray(uint256)

/--
error: StaticStructTupleReturnRejections.sol:86:82: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type struct Detail
closure: StaticStructTupleReturnRejections.dynamicStruct
Detail memory detail
-/
#guard_msgs in
solidity_import dynamicStruct from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function dynamicStruct(uint256)

/--
error: StaticStructTupleReturnRejections.sol:91:80: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type struct Pair
closure: StaticStructTupleReturnRejections.fixedMember
Pair memory pair
-/
#guard_msgs in
solidity_import fixedMember from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function fixedMember(uint256)

/--
error: StaticStructTupleReturnRejections.sol:96:79: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type uint256[2]
closure: StaticStructTupleReturnRejections.fixedArray
uint256[2] memory pair
-/
#guard_msgs in
solidity_import fixedArray from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function fixedArray(uint256)

-- Struct targets that are not a memory local: a root parameter, a storage struct.
/--
error: StaticStructTupleReturnRejections.sol:102:10: Identifier: [solidity-import:unsupported] only a memory struct local or result can be a struct target of a tuple assignment
closure: StaticStructTupleReturnRejections.rootParameterRebind
target
-/
#guard_msgs in
solidity_import rootParameterRebind from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function rootParameterRebind((uint256,uint256),uint256)

/--
error: StaticStructTupleReturnRejections.sol:109:10: Identifier: [solidity-import:unsupported] only a memory struct local or result can be a struct target of a tuple assignment
closure: StaticStructTupleReturnRejections.storageTarget
stored
-/
#guard_msgs in
solidity_import storageTarget from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnRejections
  function storageTarget(uint256)

end SolidityImportSmoke.StaticStructTupleReturnChecks
