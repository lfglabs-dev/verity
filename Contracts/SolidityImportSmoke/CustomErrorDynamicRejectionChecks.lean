import Compiler.SolidityImport.Import

/-!
Custom errors outside the exact `string` / `bytes` slice (`CustomErrorDynamicRejections.sol`,
issue #3029): array, nested dynamic, static array and struct parameters reject at the
parameter, also beside a `string` parameter; `require(c, E(...))` with a `string` argument
whose evaluation allocates or writes rejects at the argument (solc evaluates it whatever `c`
is, while the encoding runs only when `c` is false).
-/
namespace SolidityImportSmoke.CustomErrorDynamicRejectionChecks

solidity_profile rejections where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

/--
error: CustomErrorDynamicRejections.sol:12:17: VariableDeclaration: [solidity-import:unsupported] unsupported custom-error parameter type uint256[]
closure: CustomErrorDynamicRejections.words
uint256[] xs
-/
#guard_msgs in
solidity_import wordsForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function words(«uint256[]»)

/--
error: CustomErrorDynamicRejections.sol:13:17: VariableDeclaration: [solidity-import:unsupported] unsupported custom-error parameter type string[]
closure: CustomErrorDynamicRejections.texts
string[] xs
-/
#guard_msgs in
solidity_import textsForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function texts()

/--
error: CustomErrorDynamicRejections.sol:14:22: VariableDeclaration: [solidity-import:unsupported] unsupported custom-error parameter type uint256[2]
closure: CustomErrorDynamicRejections.fixedWords
uint256[2] xs
-/
#guard_msgs in
solidity_import fixedWordsForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function fixedWords()

/--
error: CustomErrorDynamicRejections.sol:15:21: VariableDeclaration: [solidity-import:unsupported] unsupported custom-error parameter type struct CustomErrorDynamicRejections.Pair
closure: CustomErrorDynamicRejections.pair
Pair p
-/
#guard_msgs in
solidity_import pairForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function pair()

/--
error: CustomErrorDynamicRejections.sol:16:34: VariableDeclaration: [solidity-import:unsupported] unsupported custom-error parameter type uint256[]
closure: CustomErrorDynamicRejections.textAndWords
uint256[] xs
-/
#guard_msgs in
solidity_import textAndWordsForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function textAndWords(string,«uint256[]»)

/--
error: CustomErrorDynamicRejections.sol:50:36: FunctionCall: [solidity-import:unsupported] require with a string or bytes custom error needs variable or literal string and bytes arguments and effect-free scalar arguments
closure: CustomErrorDynamicRejections.requireComputed
string.concat(s, "!")
-/
#guard_msgs in
solidity_import requireComputedForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function requireComputed(bool,string)

/--
error: CustomErrorDynamicRejections.sol:54:36: FunctionCall: [solidity-import:unsupported] require with a string or bytes custom error needs variable or literal string and bytes arguments and effect-free scalar arguments
closure: CustomErrorDynamicRejections.requireEffect
label(s)
-/
#guard_msgs in
solidity_import requireEffectForm from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRejections.sol"
  using rejections
  contract CustomErrorDynamicRejections
  function requireEffect(bool,string)

end SolidityImportSmoke.CustomErrorDynamicRejectionChecks
