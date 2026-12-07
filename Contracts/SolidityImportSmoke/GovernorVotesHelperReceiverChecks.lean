import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Verity.Core.Model.DenoteByteExternalCalls

/-!
Smoke and Denote checks for issue #2838: typed interface calls on a helper's returned
interface (`token().getPastVotes(...)`, `token().getPastTotalSupply(...)`) in OpenZeppelin
`GovernorVotes` / `GovernorVotesQuorumFraction` shapes, across solc 0.8.34 (osaka) and
0.8.28 (cancun), both via-IR and legacy.
-/
namespace SolidityImportSmoke.GovernorVotesHelperReceiverChecks
open Compiler.CompilationModel Denote DenoteByteExternalCalls ByteExternalCall

solidity_profile profile0834ViaIR where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile profile0834Legacy where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile profile0828ViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile profile0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import imported0834ViaIR from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using profile0834ViaIR
  contract GovernorVotesHelperReceiver
  function setStorageToken(address)
  function setQuorumNumerator(uint256)
  function token()
  function storageToken()
  function getVotes(address,uint256)
  function getStorageVotes(address,uint256)
  function quorum(uint256)
  function storageQuorum(uint256)
  function checkedVotesOrder(bool,address,uint256)
  function checkedStorageVotesOrder(bool,address,uint256)
  function checkedPairOrder(bool,uint256)
  function checkedPokeOrder(bool,uint256)
  function checkedBumpOrder(bool,uint256)

solidity_import imported0834Legacy from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using profile0834Legacy
  contract GovernorVotesHelperReceiver
  function setStorageToken(address)
  function setQuorumNumerator(uint256)
  function token()
  function storageToken()
  function getVotes(address,uint256)
  function getStorageVotes(address,uint256)
  function quorum(uint256)
  function storageQuorum(uint256)
  function checkedVotesOrder(bool,address,uint256)
  function checkedStorageVotesOrder(bool,address,uint256)
  function checkedPairOrder(bool,uint256)
  function checkedPokeOrder(bool,uint256)
  function checkedBumpOrder(bool,uint256)

solidity_import imported0828ViaIR from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using profile0828ViaIR
  contract GovernorVotesHelperReceiver
  function setStorageToken(address)
  function setQuorumNumerator(uint256)
  function token()
  function storageToken()
  function getVotes(address,uint256)
  function getStorageVotes(address,uint256)
  function quorum(uint256)
  function storageQuorum(uint256)
  function checkedVotesOrder(bool,address,uint256)
  function checkedStorageVotesOrder(bool,address,uint256)
  function checkedPairOrder(bool,uint256)
  function checkedPokeOrder(bool,uint256)
  function checkedBumpOrder(bool,uint256)

solidity_import imported0828Legacy from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using profile0828Legacy
  contract GovernorVotesHelperReceiver
  function setStorageToken(address)
  function setQuorumNumerator(uint256)
  function token()
  function storageToken()
  function getVotes(address,uint256)
  function getStorageVotes(address,uint256)
  function quorum(uint256)
  function storageQuorum(uint256)
  function checkedVotesOrder(bool,address,uint256)
  function checkedStorageVotesOrder(bool,address,uint256)
  function checkedPairOrder(bool,uint256)
  function checkedPokeOrder(bool,uint256)
  function checkedBumpOrder(bool,uint256)

example := imported0834ViaIR.covered
example := imported0834Legacy.covered
example := imported0828ViaIR.covered
example := imported0828Legacy.covered

#guard imported0834ViaIR.report.functions.all (·.denoteCovered)
#guard imported0834Legacy.report.functions.all (·.denoteCovered)
#guard imported0828ViaIR.report.functions.all (·.denoteCovered)
#guard imported0828Legacy.report.functions.all (·.denoteCovered)

private def oracle := SolidityImport.Differential.oracle

private def wordBytes (w : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((w / (2 ^ (8 * (31 - i)))) % 256)

private def tokenGood : Nat := 0x1001
private def tokenReverts : Nat := 0x1002
private def tokenEmpty : Nat := 0x1003

private def customRevert : List UInt8 := [0xde, 0xad, 0xbe, 0xef]
private def errBadToken : List UInt8 := [0x74, 0x01, 0xd9, 0x31]
private def panicDivZero : List UInt8 := [0x4e, 0x48, 0x7b, 0x71] ++ wordBytes 0x12

private def calldataWord (calldata : List UInt8) (idx : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => acc * 256 + (calldata.getD (4 + 32 * idx + i) 0).toNat) 0

private def mockCalls : ByteCallEnvironment :=
  { gas := some 30000000
    adversary := some { (staticAdversary fun req _world =>
      if req.target == tokenGood then
        if req.kind == .staticcall then
          if req.calldata.length == 68 then
            -- getPastVotes(address,uint256)
            let acct := calldataWord req.calldata 0
            let tp := calldataWord req.calldata 1
            (true, wordBytes (acct * 3 + tp * 7 + 1), [])
          else
            -- getPastTotalSupply(uint256) or pair(uint256)
            let arg0 := calldataWord req.calldata 0
            (true, wordBytes (arg0 * 100 + 500) ++ wordBytes (arg0 + 1), [])
        else
          -- poke(uint256) or bump(uint256)
          let arg0 := calldataWord req.calldata 0
          (true, wordBytes (arg0 + 77), [])
      else if req.target == tokenReverts then
        (false, customRevert, [])
      else
        -- EOA / empty code
        (true, [], [])) with
        accepts := fun req world =>
          (req.kind == .staticcall || req.kind == .call) && req.value == 0 &&
          req.target != world.thisAddress.val } }

private def baseWorld (storageTok : Nat) (quorumNum : Nat) : Verity.ContractState :=
  let w0 := (Verity.defaultState.writePhysicalSlot 0 (.ofNat storageTok)).writePhysicalSlot
    1 (.ofNat quorumNum)
  { w0 with
    accountWorld := fun addr =>
      if addr.val == tokenGood || addr.val == tokenReverts then
        { (w0.accountWorld addr) with code := [0x60, 0x00] }
      else
        w0.accountWorld addr }

private def runModel (m : CompilationModel) (immTok : Nat) (storageTok : Nat) (quorumNum : Nat)
    (name : String) (args : List Nat) : Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← m.functions.find? (·.name == name)
  let imms : String → Verity.Core.Uint256 := fun k =>
    if k == "_token" then .ofNat immTok else .ofNat 0
  let r := denoteFunction oracle m fn
    { sender := 1, functionSelector := 0, args } (baseWorld storageTok quorumNum)
    (immutables := imms) (byteCalls := mockCalls)
  let words := if r.returnWords.isEmpty then r.returnValue.toList else r.returnWords
  return (r.success, r.revertData, words)

private def runAll4 (immTok storageTok quorumNum : Nat) (name : String) (args : List Nat)
    (expected : Option (Bool × Option (List UInt8) × List Nat)) : Bool :=
  [imported0834ViaIR.model, imported0834Legacy.model,
   imported0828ViaIR.model, imported0828Legacy.model].all fun m =>
    runModel m immTok storageTok quorumNum name args == expected

-- Immutable `token()` getter, `getVotes` (via unnamed `bytes memory` `_getVotes`), and `quorum`.
#guard runAll4 tokenGood tokenGood 4 "token" [] (some (true, none, [tokenGood]))
#guard runAll4 tokenGood tokenGood 4 "getVotes" [0xaa, 12]
  (some (true, none, [0xaa * 3 + 12 * 7 + 1]))
#guard runAll4 tokenGood tokenGood 4 "quorum" [10]
  (some (true, none, [((10 * 100 + 500) * 4) / 100]))

-- Storage `storageToken()` getter, `getStorageVotes`, and `storageQuorum`: good, reverting, EOA.
#guard runAll4 tokenGood tokenGood 10 "storageToken" [] (some (true, none, [tokenGood]))
#guard runAll4 tokenGood tokenGood 10 "getStorageVotes" [0xbb, 5]
  (some (true, none, [0xbb * 3 + 5 * 7 + 1]))
#guard runAll4 tokenGood tokenGood 10 "storageQuorum" [7]
  (some (true, none, [((7 * 100 + 500) * 10) / 100]))
#guard runAll4 tokenGood tokenReverts 10 "getStorageVotes" [0xbb, 5]
  (some (false, some customRevert, []))
#guard runAll4 tokenGood tokenEmpty 10 "getStorageVotes" [0xbb, 5]
  (some (false, some [], []))
#guard runAll4 tokenReverts tokenGood 4 "getVotes" [0xaa, 12]
  (some (false, some customRevert, []))
#guard runAll4 tokenEmpty tokenGood 4 "quorum" [10]
  (some (false, some [], []))

-- Receiver-before-argument evaluation order across single-return, multi-return, void, nonpayable:
-- when both `_tokenChecked(true)` and `100 / 0` revert, `BadToken()` fires before `Panic(0x12)`.
#guard runAll4 tokenGood tokenGood 4 "checkedVotesOrder" [1, 0xaa, 0]
  (some (false, some errBadToken, []))
#guard runAll4 tokenGood tokenGood 4 "checkedVotesOrder" [0, 0xaa, 0]
  (some (false, some panicDivZero, []))
#guard runAll4 tokenGood tokenGood 4 "checkedVotesOrder" [0, 0xaa, 5]
  (some (true, none, [0xaa * 3 + 20 * 7 + 1]))

#guard runAll4 tokenGood tokenGood 4 "checkedStorageVotesOrder" [1, 0xaa, 0]
  (some (false, some errBadToken, []))
#guard runAll4 tokenGood tokenEmpty 4 "checkedStorageVotesOrder" [0, 0xaa, 5]
  (some (false, some [], []))

#guard runAll4 tokenGood tokenGood 4 "checkedPairOrder" [1, 0]
  (some (false, some errBadToken, []))
#guard runAll4 tokenGood tokenGood 4 "checkedPairOrder" [0, 0]
  (some (false, some panicDivZero, []))
#guard runAll4 tokenGood tokenGood 4 "checkedPairOrder" [0, 5]
  (some (true, none, [20 * 100 + 500, 21]))

#guard runAll4 tokenGood tokenGood 4 "checkedPokeOrder" [1, 0]
  (some (false, some errBadToken, []))
#guard runAll4 tokenGood tokenGood 4 "checkedPokeOrder" [0, 0]
  (some (false, some panicDivZero, []))
#guard runAll4 tokenGood tokenGood 4 "checkedPokeOrder" [0, 5]
  (some (true, none, []))
#guard runAll4 tokenEmpty tokenGood 4 "checkedPokeOrder" [0, 5]
  (some (false, some [], []))

#guard runAll4 tokenGood tokenGood 4 "checkedBumpOrder" [1, 0]
  (some (false, some errBadToken, []))
#guard runAll4 tokenGood tokenGood 4 "checkedBumpOrder" [0, 0]
  (some (false, some panicDivZero, []))
#guard runAll4 tokenGood tokenGood 4 "checkedBumpOrder" [0, 5]
  (some (true, none, [97]))

-- Fail-closed control: stateful receiver helper in a binary expression stays rejected.
/--
error: GovernorVotesHelperReceiver.sol:119:16: BinaryOperation: [solidity-import:unsupported] stateful helper operands require explicit evaluation-order support
closure: GovernorVotesStatefulReceiverRejection.statefulInBinary
counter + _tokenStateful().getPastVotes(account, timepoint)
-/
#guard_msgs in
solidity_import rejStatefulReceiverBinary from "Contracts/SolidityImportSmoke"
  entry "GovernorVotesHelperReceiver.sol"
  using profile0834ViaIR
  contract GovernorVotesStatefulReceiverRejection
  function statefulInBinary(address,uint256)

end SolidityImportSmoke.GovernorVotesHelperReceiverChecks
