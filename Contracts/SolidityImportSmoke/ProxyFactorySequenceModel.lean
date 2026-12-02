import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
import Compiler.Keccak.Sponge

namespace SolidityImportSmoke.ProxyFactorySequenceModel

open Compiler.CompilationModel
open Denote ByteExternalCall

solidity_import imported from "Contracts/SolidityImportSmoke" entry "ProxyFactorySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ProxyFactorySequence
  function setAuthority(address)
  function authority()
  function createProxy(«ITokenTarget.TokenConfig»,bytes32)
  function predictProxy(«ITokenTarget.TokenConfig»,bytes32)
  function isDeployed(address)
  function deployedCount()
  function encodeInitCallMemory(address,«ITokenTarget.TokenConfig»)
  function predictBetweenEncodes(address,«ITokenTarget.TokenConfig»,bytes32,uint256)
  function encodeComplexCall(uint8,address,«ITokenTarget.ComplexSchedule»,bytes)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

/-- `0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc` (ERC-1967 implementation slot). -/
private def implementationSlot : Nat :=
  0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc

private def hexBytes? (text : String) : Option Bytes := do
  let body := if text.startsWith "0x" then (text.drop 2).toString else text
  unless body.length % 2 == 0 do none
  let digits ← body.toList.mapM Compiler.Hex.hexCharToNat?
  return (List.range (digits.length / 2)).map fun i =>
    UInt8.ofNat (digits[2 * i]! * 16 + digits[2 * i + 1]!)

private def readWordBE (bs : Bytes) (off : Nat) : Option Nat :=
  if off + 32 ≤ bs.length then
    some <| (List.range 32).foldl (fun acc i => acc * 256 + (bs.getD (off + i) 0).toNat) 0
  else none

private def selectorBytes (sig : String) : Bytes :=
  let sel := (KeccakEngine.keccak256_selector sig).toNat
  [UInt8.ofNat ((sel / 2 ^ 24) % 256),
   UInt8.ofNat ((sel / 2 ^ 16) % 256),
   UInt8.ofNat ((sel / 2 ^ 8) % 256),
   UInt8.ofNat (sel % 256)]

private def errorStringRevert (msg : String) : Bytes :=
  let utf8 := msg.toUTF8.data.toList
  let padLen := (32 - utf8.length % 32) % 32
  selectorBytes "Error(string)" ++
    wordBytes 32 ++
    wordBytes utf8.length ++
    utf8 ++
    List.replicate padLen 0

private def keccakBytesNat (bs : Bytes) : Nat :=
  oracle.keccakMemorySlice (signatureMemory bs) 0 bs.length

/-- Decode `MockProxy` constructor tail `abi.encode(implementation, initData)` and
`ITokenTarget.initialize(authority_, TokenConfig(asset, name, symbol))`. -/
private def decodeProxyInit? (prefixCode initcode : Bytes) :
    Option (Nat × Bytes × Option (Nat × Nat × Bytes × Bytes)) := do
  unless initcode.length ≥ prefixCode.length do none
  unless initcode.take prefixCode.length == prefixCode do none
  let ctorArgs := initcode.drop prefixCode.length
  let implWord ← readWordBE ctorArgs 0
  guard (implWord < 2 ^ 160)
  let dataOff ← readWordBE ctorArgs 32
  guard (dataOff == 64)
  let dataLen ← readWordBE ctorArgs 64
  guard (96 + dataLen ≤ ctorArgs.length)
  let initData := (ctorArgs.drop 96).take dataLen
  if initData.isEmpty then
    return (implWord, [], none)
  let initSel := selectorBytes "initialize(address,(address,string,string))"
  guard (initData.length ≥ 4 && initData.take 4 == initSel)
  let payload := initData.drop 4
  let authWord ← readWordBE payload 0
  guard (authWord < 2 ^ 160)
  let cfgOff ← readWordBE payload 32
  guard (cfgOff == 64 && cfgOff + 96 ≤ payload.length)
  let tuple := payload.drop cfgOff
  let assetWord ← readWordBE tuple 0
  guard (assetWord < 2 ^ 160)
  let nameOff ← readWordBE tuple 32
  let symOff ← readWordBE tuple 64
  let nameLen ← readWordBE tuple nameOff
  guard (nameOff + 32 + nameLen ≤ tuple.length)
  let nameBytes := (tuple.drop (nameOff + 32)).take nameLen
  let symLen ← readWordBE tuple symOff
  guard (symOff + 32 + symLen ≤ tuple.length)
  let symBytes := (tuple.drop (symOff + 32)).take symLen
  return (implWord, initData, some (authWord, assetWord, nameBytes, symBytes))

/-- Pure responder modeling `MockProxy` + `MockImplementation.initialize` on `CREATE2`. -/
def respondProxyCreate2 (prefixCode runtimeCode : Bytes) (expectedImpl : Nat)
    (request : Request) (world : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if request.kind != .create2 || request.value != 0 then
    .revert [] []
  else
    match decodeProxyInit? prefixCode request.calldata with
    | none => .revert [] []
    | some (implAddr, initData, decoded?) =>
        if implAddr != expectedImpl then
          .revert [] []
        else if initData.isEmpty then
          .revert (selectorBytes "ProxyUninitialized()") []
        else
          let targetImplKey := Verity.StorageKey.contractSlot request.target implementationSlot
          match decoded? with
          | none => .revert [] [targetImplKey]
          | some (authAddr, assetAddr, nameBytes, symBytes) =>
              if authAddr == 0 then
                .revert (selectorBytes "ZeroAuthority()") [targetImplKey]
              else if symBytes.isEmpty then
                .revert (errorStringRevert "empty-symbol") [targetImplKey]
              else if assetAddr == 0xdead then
                .revert [] [targetImplKey]
              else
                let tag :=
                  Nat.xor (Nat.xor authAddr (keccakBytesNat nameBytes)) (keccakBytesNat symBytes)
                let targetTagKey := Verity.StorageKey.contractSlot request.target 0
                let updated := world.withStorageWords fun key =>
                  if key == targetImplKey then Verity.Core.Uint256.ofNat implAddr
                  else if key == targetTagKey then Verity.Core.Uint256.ofNat tag
                  else world.storageWords key
                .success updated runtimeCode [targetImplKey, targetTagKey]

theorem respondProxyCreate2_static_valid (prefixCode runtimeCode : Bytes) (expectedImpl : Nat)
    (request : Request) (world : Verity.ContractState) (hstatic : request.kind = .staticcall) :
    Response.valid request world
      (respondProxyCreate2 prefixCode runtimeCode expectedImpl request world) := by
  unfold respondProxyCreate2
  simp [hstatic, show (Kind.staticcall != Kind.create2) = true from rfl, Response.valid]

def acceptsProxyCreate2 (prefixCode : Bytes) (expectedImpl : Nat)
    (request : Request) (_world : Verity.ContractState) : Bool :=
  request.kind == .create2 && request.value == 0 &&
    match decodeProxyInit? prefixCode request.calldata with
    | some (implAddr, initData, decoded?) =>
        implAddr == expectedImpl && (initData.isEmpty || decoded?.isSome)
    | none => false

def configure (input : Lean.Json) : Except String Denote.ByteCallEnvironment := do
  let config ← input.getObjVal? "byteCallEnvironment"
  let program ← config.getObjValAs? String "program"
  unless program == "proxy-factory-responder-v1" do
    throw s!"unsupported proxy factory responder program {program}"
  let some gas := (← config.getObjValAs? String "gas").toNat?
    | throw "decimal CREATE2 gas required"
  let some implAddr := (← config.getObjValAs? String "implementation").toNat?
    | throw "decimal implementation address required"
  unless implAddr < 2 ^ 160 do throw "implementation address exceeds 160 bits"
  let some prefixCode := hexBytes? (← config.getObjValAs? String "proxyCreationCode")
    | throw "invalid hex proxyCreationCode"
  let some runtimeCode := hexBytes? (← config.getObjValAs? String "proxyRuntimeCode")
    | throw "invalid hex proxyRuntimeCode"
  return {
    gas := some gas
    adversary := some {
      accepts := acceptsProxyCreate2 prefixCode implAddr
      respond := respondProxyCreate2 prefixCode runtimeCode implAddr
      valid := by
        intro request world
        by_cases hstatic : request.kind = .staticcall
        · exact respondProxyCreate2_static_valid prefixCode runtimeCode implAddr request world hstatic
        · cases respondProxyCreate2 prefixCode runtimeCode implAddr request world <;>
            simp [Response.valid, hstatic]
    }
  }

end SolidityImportSmoke.ProxyFactorySequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ProxyFactorySequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ProxyFactorySequenceModel.model
        SolidityImportSmoke.ProxyFactorySequenceModel.oracle args
        (configure := SolidityImportSmoke.ProxyFactorySequenceModel.configure)
