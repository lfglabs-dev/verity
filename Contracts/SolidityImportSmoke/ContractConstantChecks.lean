import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke, lowered-model identity, Denote `#guard` and located rejection checks for contract- and
interface-typed `constant`s (#3265).
- A typed call through a constant (`view` and non-`view`) lowers to the same statements as
  the call on its address literal, on solc 0.8.24 `cancun` legacy and via-IR and on 0.8.34.
- Constants defined from another constant (through a derived interface and `address`),
  file-level, library and inherited constants, `payable`, `uint160` and `keccak256` initializers,
  `address(NAME)`, `NAME` as an argument, a return value and a comparison operand, and a
  `public` constant getter import; their address words are checked in Denote.
- An enum-typed constant stays rejected with its location.
-/
namespace SolidityImportSmoke.ContractConstantChecks

open Compiler.CompilationModel Denote

solidity_profile solc0824CancunLegacy where
  solc := "0.8.24+commit.e11b9ed9"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 800
  bytecodeHash := "none"

solidity_profile solc0824CancunViaIR where
  solc := "0.8.24+commit.e11b9ed9"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 800
  bytecodeHash := "none"

solidity_profile solc0834OsakaLegacy where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import callLegacy from "Contracts/SolidityImportSmoke" entry "ContractConstantChecks.sol"
  using solc0824CancunLegacy
  contract ContractConstantCall
  function viaConstant(address)
  function viaLiteral(address)
  function signalViaConstant(uint256)
  function signalViaLiteral(uint256)
  function target()

solidity_import callViaIR from "Contracts/SolidityImportSmoke" entry "ContractConstantChecks.sol"
  using solc0824CancunViaIR
  contract ContractConstantCall
  function viaConstant(address)
  function viaLiteral(address)
  function signalViaConstant(uint256)
  function signalViaLiteral(uint256)
  function target()

solidity_import fixtureLegacy from "Contracts/SolidityImportSmoke" entry "ContractConstantSequence.sol"
  using solc0834OsakaLegacy
  contract ContractConstantFixture
  function allowedDirect(address)
  function allowedLiteral(address)
  function allowedAlias(address)
  function pick(bool)
  function addresses()
  function isKnown(address)
  function PUBLISHED()

solidity_import fixtureViaIR from "Contracts/SolidityImportSmoke" entry "ContractConstantSequence.sol"
  using solc0824CancunViaIR
  contract ContractConstantFixture
  function allowedDirect(address)
  function allowedLiteral(address)
  function allowedAlias(address)
  function pick(bool)
  function addresses()
  function isKnown(address)
  function PUBLISHED()

/-- The rendered lowered body of root `name`. -/
private def body (model : CompilationModel) (name : String) : Option String :=
  (model.functions.find? (·.name == name)).map fun fn => toString (repr fn.body)

/-- Root `name` lowers to statements, and to the same statements as root `twin`. -/
private def sameBody (model : CompilationModel) (name twin : String) : Bool :=
  (body model name).isSome && body model name == body model twin

-- A call through the constant is the call on the address literal, extcodesize check and
-- returndata decoding included.
#guard sameBody callLegacy.model "viaConstant" "viaLiteral"
#guard sameBody callViaIR.model "viaConstant" "viaLiteral"
#guard sameBody callLegacy.model "signalViaConstant" "signalViaLiteral"
#guard sameBody callViaIR.model "signalViaConstant" "signalViaLiteral"
#guard sameBody fixtureLegacy.model "allowedDirect" "allowedLiteral"
#guard sameBody fixtureViaIR.model "allowedDirect" "allowedLiteral"
#guard sameBody fixtureLegacy.model "allowedAlias" "allowedLiteral"
#guard sameBody fixtureViaIR.model "allowedAlias" "allowedLiteral"

private def observe (model : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × List Nat) := do
  let fn ← model.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle model fn
    { sender := 0, functionSelector := 0, args } Verity.defaultState
  return (r.success, r.returnWords)

private def allowing : Nat := 0xe7f1725E7734CE288F8367e1Bb143E90bb3F0512
private def folding : Nat := 0x9fE46736679d2D9a65F0992F2272dE9f3c7fa6e0
private def reverting : Nat := 0xCf7Ed3AccA5a467e9e704C703E8D87F634fB0Fc9
private def hashed : Nat := 0xf92c3832d729d431da79b7873a62cbeebd37beb6

#guard observe callLegacy.model "target" [] ==
  some (true, [0x1234567890123456789012345678901234567890])
#guard observe callViaIR.model "target" [] ==
  some (true, [0x1234567890123456789012345678901234567890])
#guard observe fixtureLegacy.model "addresses" [] == some (true, [allowing, reverting, 0x77, hashed])
#guard observe fixtureViaIR.model "addresses" [] == some (true, [allowing, reverting, 0x77, hashed])
#guard observe fixtureLegacy.model "PUBLISHED" [] == some (true, [folding])
#guard observe fixtureViaIR.model "PUBLISHED" [] == some (true, [folding])
#guard observe fixtureLegacy.model "pick" [1] == some (true, [folding])
#guard observe fixtureViaIR.model "pick" [0] == some (true, [allowing])
#guard observe fixtureLegacy.model "isKnown" [allowing] == some (true, [1])
#guard observe fixtureViaIR.model "isKnown" [folding] == some (true, [1])
#guard observe fixtureViaIR.model "isKnown" [reverting] == some (true, [0])
-- A dirty address argument is rejected by ABI decoding before the comparison.
#guard (observe fixtureViaIR.model "isKnown" [2 ^ 160 + allowing]).map (·.1) == some false

/--
error: ContractConstantChecks.sol:42:16: Identifier: [solidity-import:unsupported] unsupported numeric constant type enum EnumConstantRejection.Mode
closure: EnumConstantRejection.mode
MODE
-/
#guard_msgs in
solidity_import rejEnum from "Contracts/SolidityImportSmoke" entry "ContractConstantChecks.sol"
  using solc0824CancunViaIR
  contract EnumConstantRejection
  function mode()

end SolidityImportSmoke.ContractConstantChecks
