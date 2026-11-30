import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
Custom errors with `string` / `bytes` parameters (`CustomErrorDynamicSequence.sol`, issue #3029)
under five pinned profiles: the reporter's (solc 0.8.28, legacy, cancun, no optimizer, `ipfs`
metadata) and solc 0.8.34 / 0.8.38, via-IR and legacy. Every profile imports strictly and is
`denoteCovered`. Each expected observation (success and return or revert bytes, from a fresh
state) is the one solc's bytecode produced on Anvil for all six (solc 0.8.28 / 0.8.34 / 0.8.38,
legacy / via-IR) builds, which also equals `selector ++ abi.encode(args)` computed by `eth_abi`:
payload lengths 0, 1, 31, 32, 33 and 40, literal, calldata, memory, storage, `string.concat`
and `abi.encodePacked` arguments, scalars beside dynamic parameters, a checked scalar argument
that panics before the storage read, `require`, an internal helper and a modifier.
The rejections file pins every parameter type outside the slice.
-/
namespace SolidityImportSmoke.CustomErrorDynamicChecks
open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_profile reporterProfile where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

solidity_import reporter from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using reporterProfile
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)

#guard reporter.report.functions.all (·.denoteCovered)

solidity_profile viaIR34Profile where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import viaIR34 from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using viaIR34Profile
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)

#guard viaIR34.report.functions.all (·.denoteCovered)

solidity_profile legacy34Profile where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import legacy34 from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using legacy34Profile
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)

#guard legacy34.report.functions.all (·.denoteCovered)

solidity_profile viaIR38Profile where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import viaIR38 from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using viaIR38Profile
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)

#guard viaIR38.report.functions.all (·.denoteCovered)

solidity_profile legacy38Profile where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import legacy38 from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using legacy38Profile
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)

#guard legacy38.report.functions.all (·.denoteCovered)

/-- The bytes of an even-length hex string (`0` for a non-hex digit). -/
private def hx (hex : String) : List UInt8 :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go hex.toList

/-- Success and return or revert bytes of one call of `name` with ABI argument words `args`
from a fresh state (sender `0xf39f…2266`), or `none` when the model does not run. -/
private def observe (model : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × List UInt8) := do
  let fn ← model.functions.find? (·.name == name)
  let tx : DenoteTransaction :=
    { sender := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266, thisAddress := 0xc0de,
      functionSelector := 0, args }
  let world := withTransactionContext Verity.defaultState tx
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody SolidityImport.Differential.oracle (effectiveFields model) world
      bindings fn.body model.errors with
  | .ok r => some (r.success, r.data)
  | .error _ => none

private def models : List CompilationModel :=
  [reporter.model, viaIR34.model, legacy34.model, viaIR38.model, legacy38.model]

/-- Every profile's observation of `name args` is `expected`. -/
private def agrees (name : String) (args : List Nat) (expected : Bool × List UInt8) : Bool :=
  models.all fun model => observe model name args == some expected

-- rejectLiteral(uint256) [0]
#guard agrees "rejectLiteral" [0x0]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectLiteral(uint256) [1]
#guard agrees "rejectLiteral" [0x1]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000161000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectLiteral(uint256) [2]
#guard agrees "rejectLiteral" [0x2]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000001f6120726561736f6e206f66207468697274792d6f6e65206279746573" ++
    "21212100")))

-- rejectLiteral(uint256) [3]
#guard agrees "rejectLiteral" [0x3]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000206120726561736f6e206f66207468697274792d74776f206279746573" ++
    "21212121")))

-- rejectLiteral(uint256) [4]
#guard agrees "rejectLiteral" [0x4]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000216120726561736f6e206f66207468697274792d746872656520627974" ++
    "6573212121000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectLiteral(uint256) [5]
#guard agrees "rejectLiteral" [0x5]
  (false, (hx ("2a62609b00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000200ff0000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectPacked(uint256, address) [7, '0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266']
#guard agrees "rejectPacked" [0x7, 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266]
  (false, (hx ("2a62609b00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000003400000000000000000000000000000000000000000000000000000000" ++
    "00000007f39fd6e51aad88f6f4ce6ab8827279cfffb922660000000000000000" ++
    "00000000")))

-- rejectOrder(uint256, uint256) [0, 0]
#guard agrees "rejectOrder" [0x0, 0x0]
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000012")))

-- rejectOrder(uint256, uint256) [4, 1]
#guard agrees "rejectOrder" [0x4, 0x1]
  (false, (hx ("9754c6cf00000000000000000000000000000000000000000000000000000000" ++
    "0000001900000000000000000000000000000000000000000000000000000000" ++
    "00000060000000000000000000000000f39fd6e51aad88f6f4ce6ab8827279cf" ++
    "ffb9226600000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- viaModifier(uint256) [1]
#guard agrees "viaModifier" [0x1]
  (false, (hx ("a0eb4a6500000000000000000000000000000000000000000000000000000000" ++
    "0000004000000000000000000000000000000000000000000000000000000000" ++
    "0000008000000000000000000000000000000000000000000000000000000000" ++
    "000000086d6f6469666965720000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- viaModifier(uint256) [2]
#guard agrees "viaModifier" [0x2]
  (true, (hx ("0000000000000000000000000000000000000000000000000000000000000001")))

-- requireStorage(bool, uint256) [False, 1]
#guard agrees "requireStorage" [0x0, 0x1]
  (false, (hx ("9754c6cf00000000000000000000000000000000000000000000000000000000" ++
    "0000000100000000000000000000000000000000000000000000000000000000" ++
    "00000060000000000000000000000000f39fd6e51aad88f6f4ce6ab8827279cf" ++
    "ffb9226600000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- requireStorage(bool, uint256) [True, 1]
#guard agrees "requireStorage" [0x1, 0x1]
  (true, (hx ("0000000000000000000000000000000000000000000000000000000000000000")))

-- rejectCalldata(string) ['hi']
#guard agrees "rejectCalldata" [
    0x20,
    0x2,
    0x6869000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectBytes(bytes) [b'\x00\x01\x02\x03\x04\x05\x06\x07\x08\t\n\x0b\x0c\r\x0e\x0f\x10\x11\
#guard agrees "rejectBytes" [
    0x20,
    0x28,
    0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,
    0x2021222324252627000000000000000000000000000000000000000000000000]
  (false, (hx ("2a62609b00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "00000028000102030405060708090a0b0c0d0e0f101112131415161718191a1b" ++
    "1c1d1e1f20212223242526270000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectTwo(string, bytes) ['abc', b'\x01\x02']
#guard agrees "rejectTwo" [
    0x40,
    0x80,
    0x3,
    0x6162630000000000000000000000000000000000000000000000000000000000,
    0x2,
    0x102000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("a0eb4a6500000000000000000000000000000000000000000000000000000000" ++
    "0000004000000000000000000000000000000000000000000000000000000000" ++
    "0000008000000000000000000000000000000000000000000000000000000000" ++
    "0000000361626300000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000201020000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectMixed(uint256, string) [5, 'ok']
#guard agrees "rejectMixed" [
    0x5,
    0x40,
    0x2,
    0x6f6b000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("9754c6cf00000000000000000000000000000000000000000000000000000000" ++
    "0000000500000000000000000000000000000000000000000000000000000000" ++
    "00000060000000000000000000000000f39fd6e51aad88f6f4ce6ab8827279cf" ++
    "ffb9226600000000000000000000000000000000000000000000000000000000" ++
    "000000026f6b0000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectNarrow(uint8, bytes, bool) [7, b'\x01', True]
#guard agrees "rejectNarrow" [
    0x7,
    0x60,
    0x1,
    0x1,
    0x100000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("a8147b6100000000000000000000000000000000000000000000000000000000" ++
    "0000000700000000000000000000000000000000000000000000000000000000" ++
    "0000006000000000000000000000000000000000000000000000000000000000" ++
    "0000000100000000000000000000000000000000000000000000000000000000" ++
    "0000000101000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectConcat(string) ['xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx']
#guard agrees "rejectConcat" [
    0x20,
    0x20,
    0x7878787878787878787878787878787878787878787878787878787878787878]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002178787878787878787878787878787878787878787878787878787878" ++
    "7878787821000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- setMessage(string) ['']
#guard agrees "setMessage" [0x20, 0x0]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- setMessage(string) ['abc']
#guard agrees "setMessage" [
    0x20,
    0x3,
    0x6162630000000000000000000000000000000000000000000000000000000000]
  (true, (hx ("0000000000000000000000000000000000000000000000000000000000000003")))

-- requireMessage(bool, string) [False, 'no']
#guard agrees "requireMessage" [
    0x0,
    0x40,
    0x2,
    0x6e6f000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000026e6f0000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- requireMessage(bool, string) [True, 'no']
#guard agrees "requireMessage" [
    0x1,
    0x40,
    0x2,
    0x6e6f000000000000000000000000000000000000000000000000000000000000]
  (true, (hx ("0000000000000000000000000000000000000000000000000000000000000001")))

-- viaHelper(string) ['hhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhh']
#guard agrees "viaHelper" [
    0x20,
    0x21,
    0x6868686868686868686868686868686868686868686868686868686868686868,
    0x6800000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002168686868686868686868686868686868686868686868686868686868" ++
    "6868686868000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

-- rejectMemory(string) ['m']
#guard agrees "rejectMemory" [
    0x20,
    0x1,
    0x6d00000000000000000000000000000000000000000000000000000000000000]
  (false, (hx ("b427cbbb00000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000016d000000000000000000000000000000000000000000000000000000" ++
    "00000000")))

/-! `require(c, E(args))` evaluates the condition before the arguments
(`CustomErrorDynamicRequireOrder.sol`): a condition that writes `counter` and the storage
string `note` is seen by both arguments, on every profile and on Anvil. -/
solidity_import reporterOrder from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRequireOrder.sol"
  using reporterProfile
  contract CustomErrorDynamicRequireOrder
  function requireOrder()

solidity_import viaIR34Order from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRequireOrder.sol"
  using viaIR34Profile
  contract CustomErrorDynamicRequireOrder
  function requireOrder()

solidity_import legacy34Order from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRequireOrder.sol"
  using legacy34Profile
  contract CustomErrorDynamicRequireOrder
  function requireOrder()

solidity_import viaIR38Order from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRequireOrder.sol"
  using viaIR38Profile
  contract CustomErrorDynamicRequireOrder
  function requireOrder()

solidity_import legacy38Order from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicRequireOrder.sol"
  using legacy38Profile
  contract CustomErrorDynamicRequireOrder
  function requireOrder()

-- requireOrder(): Mixed(1, "after", sender)
#guard [reporterOrder.model, viaIR34Order.model, legacy34Order.model, viaIR38Order.model,
    legacy38Order.model].all fun model =>
  observe model "requireOrder" [] == some (false, (hx (
    "9754c6cf00000000000000000000000000000000000000000000000000000000" ++
    "0000000100000000000000000000000000000000000000000000000000000000" ++
    "00000060000000000000000000000000f39fd6e51aad88f6f4ce6ab8827279cf" ++
    "ffb9226600000000000000000000000000000000000000000000000000000000" ++
    "0000000561667465720000000000000000000000000000000000000000000000" ++
    "00000000")))

end SolidityImportSmoke.CustomErrorDynamicChecks
