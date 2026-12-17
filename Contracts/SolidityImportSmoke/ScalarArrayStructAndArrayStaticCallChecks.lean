import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke checks for dynamic memory structs with scalar-array (`T[] memory`) members
and typed external `view` interface staticcalls returning `T[] memory`:

* `constructAndPass`: struct constructor with `address[]` field, in-place scalar
  field mutation, `.items` passed to internal helpers as `address[] memory`,
  whole-struct helper return, and `delete s.items` (`0x60`).
* `namedReturn` / `fallthroughReturn` / `boxesReturn`: named dynamic struct
  returns (zero-init `.items.length == 0`, field assignment, helper
  `(S memory) -> (S memory)`, explicit and fallthrough return).
* `uintArrayStruct` / `uintNamedReturn`: `uint256[]` struct field with
  `new uint256[]`, element writes, `new`/helper field assignment, passing the
  field to `uint256[] memory` helpers, and whole-struct return.
* `readDirect` / `readSummary`: external `view` interface staticcalls returning
  `address[] memory` from a root return and a local declaration.
-/
namespace SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallChecks
open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_profile viaIrProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacyProfile where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import importedViaIR from "Contracts/SolidityImportSmoke"
  entry "ScalarArrayStructAndArrayStaticCallSequence.sol" using viaIrProfile
  contract ScalarArrayStructAndArrayStaticCallFixture
  function constructAndPass(uint256,uint256,address)
  function namedReturn(uint256,uint256,address)
  function fallthroughReturn(uint256,uint256,address)
  function boxesReturn(uint256,uint256,address)
  function uintArrayStruct(uint256,uint256)
  function uintNamedReturn(uint256,uint256)
  function readDirect(address,address)
  function readBytes4(address,address)
  function readSummary(address,address)

solidity_import importedLegacy from "Contracts/SolidityImportSmoke"
  entry "ScalarArrayStructAndArrayStaticCallSequence.sol" using legacyProfile
  contract ScalarArrayStructAndArrayStaticCallFixture
  function constructAndPass(uint256,uint256,address)
  function namedReturn(uint256,uint256,address)
  function fallthroughReturn(uint256,uint256,address)
  function boxesReturn(uint256,uint256,address)
  function uintArrayStruct(uint256,uint256)
  function uintNamedReturn(uint256,uint256)
  function readDirect(address,address)
  function readBytes4(address,address)
  function readSummary(address,address)

example := importedViaIR.covered
example := importedLegacy.covered

#guard importedViaIR.report.functions.length == 9
#guard importedViaIR.report.functions.all (·.denoteCovered)
#guard importedViaIR.model.functions.length == 9
#guard importedLegacy.report.functions.length == 9
#guard importedLegacy.report.functions.all (·.denoteCovered)
#guard importedLegacy.model.functions.length == 9

end SolidityImportSmoke.ScalarArrayStructAndArrayStaticCallChecks
