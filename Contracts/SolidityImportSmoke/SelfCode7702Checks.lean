import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke, Denote `#guard`, and fail-closed located rejection checks for `address(this).code`
(issue #3107, EIP-7702 delegation designator check).
- Exact issue `#3107` reproduction (`DelegatedCheck.isDelegatedEoa`) on `solc 0.8.28+commit.7893614a`
  (`cancun`, legacy & via-IR) and `0.8.34` (`prague` & `cancun`, legacy & via-IR).
- `Denote` `#guard`s over `selfCode`: 23-byte `0xef0100 || impl` designator, empty code,
  wrong prefix (`0xef0101`), 22-byte and 24-byte malformed codes, `address(this) == self_`,
  ordinary EIP-3541 runtime bytecode, and extracting the 20-byte delegate address from `code[3..22]`.
- Located rejection for an alias of `address(this)` (`address self = address(this); self.code`).
-/
namespace SolidityImportSmoke.SelfCode7702Checks

open Compiler.CompilationModel Denote

solidity_profile solc0828CancunLegacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

solidity_profile solc0828CancunViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834PragueLegacy where
  evmVersion := "prague"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834PragueViaIR where
  evmVersion := "prague"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834CancunViaIR where
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import repro0828Legacy from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0828CancunLegacy
  contract DelegatedCheck
  function isDelegatedEoa()

solidity_import repro0828ViaIR from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0828CancunViaIR
  contract DelegatedCheck
  function isDelegatedEoa()

solidity_import repro0834PragueLegacy from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0834PragueLegacy
  contract DelegatedCheck
  function isDelegatedEoa()

solidity_import repro0834PragueViaIR from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0834PragueViaIR
  contract DelegatedCheck
  function isDelegatedEoa()

solidity_import repro0834CancunViaIR from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0834CancunViaIR
  contract DelegatedCheck
  function isDelegatedEoa()

solidity_import ext0834PragueViaIR from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0834PragueViaIR
  contract SelfCode7702Extended
  function isDelegatedEoa()
  function isDelegatedEoaParenPayable()
  function delegateTarget()
  function consistentEmptiness()
  function isNotEip3541()

solidity_import ext0828CancunLegacy from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0828CancunLegacy
  contract SelfCode7702Extended
  function isDelegatedEoa()
  function isDelegatedEoaParenPayable()
  function delegateTarget()
  function consistentEmptiness()
  function isNotEip3541()

private def addrBytes20 (addr : Nat) : List UInt8 :=
  (List.range 20).map fun i => UInt8.ofNat ((addr >>> (8 * (19 - i))) % 256)

private def eip7702Designator (impl : Nat) : List UInt8 :=
  [0xef, 0x01, 0x00] ++ addrBytes20 impl

private def eoaAddr : Nat := 0x0000000000000000000000000000000000007702
private def implAddr : Nat := 0x11223344556677889900aabbccddeeff00112233

private def evalWithSelfCode (model : CompilationModel) (fnName : String)
    (thisAddr selfImmutable : Nat) (selfCode : List UInt8) : Option (Bool × List Nat) := do
  let fn ← model.functions.find? (·.name == fnName)
  let thisA := Verity.Core.Address.ofNat thisAddr
  let base := { Verity.defaultState with thisAddress := thisA }
  let codeBytes : List (Fin 256) := selfCode.map fun b => Fin.ofNat 256 b.toNat
  let world := base.writeAccount thisA { base.accountWorld thisA with code := codeBytes }
  let imm : String → Verity.Core.Uint256 := fun name =>
    if name == "self_" then Verity.Core.Uint256.ofNat selfImmutable else 0
  let r := denoteFunction SolidityImport.Differential.oracle model fn
    { sender := 0xaaaa, thisAddress := thisAddr, functionSelector := 0, args := [] }
    world (immutables := imm)
  return (r.success, r.returnWords)

-- 23-byte 0xef0100 || impl at EOA (this != self_) -> true
#guard evalWithSelfCode repro0828Legacy.model "isDelegatedEoa" eoaAddr implAddr
    (eip7702Designator implAddr) == some (true, [1])
#guard evalWithSelfCode repro0834PragueViaIR.model "isDelegatedEoa" eoaAddr implAddr
    (eip7702Designator implAddr) == some (true, [1])
#guard evalWithSelfCode ext0834PragueViaIR.model "isDelegatedEoaParenPayable" eoaAddr implAddr
    (eip7702Designator implAddr) == some (true, [1])

-- Delegate address extraction from code[3..22]
#guard evalWithSelfCode ext0834PragueViaIR.model "delegateTarget" eoaAddr implAddr
    (eip7702Designator implAddr) == some (true, [implAddr])
#guard evalWithSelfCode ext0828CancunLegacy.model "delegateTarget" eoaAddr implAddr
    (eip7702Designator implAddr) == some (true, [implAddr])

-- Empty selfCode (construction / plain EOA) -> false
#guard evalWithSelfCode repro0828Legacy.model "isDelegatedEoa" eoaAddr implAddr [] ==
    some (true, [0])
#guard evalWithSelfCode ext0834PragueViaIR.model "delegateTarget" eoaAddr implAddr [] ==
    some (true, [0])
#guard evalWithSelfCode ext0834PragueViaIR.model "consistentEmptiness" eoaAddr implAddr [] ==
    some (true, [1])

-- Wrong prefix (0xef0101 || impl, 23 bytes) -> false
#guard evalWithSelfCode repro0834PragueViaIR.model "isDelegatedEoa" eoaAddr implAddr
    ([0xef, 0x01, 0x01] ++ addrBytes20 implAddr) == some (true, [0])
#guard evalWithSelfCode ext0834PragueViaIR.model "delegateTarget" eoaAddr implAddr
    ([0xef, 0x01, 0x01] ++ addrBytes20 implAddr) == some (true, [0])

-- Malformed 22-byte and 24-byte 0xef0100 codes -> false
#guard evalWithSelfCode repro0834PragueViaIR.model "isDelegatedEoa" eoaAddr implAddr
    ((eip7702Designator implAddr).take 22) == some (true, [0])
#guard evalWithSelfCode repro0834PragueViaIR.model "isDelegatedEoa" eoaAddr implAddr
    (eip7702Designator implAddr ++ [0x00]) == some (true, [0])

-- Direct call to impl (address(this) == self_) -> false even if code were 0xef0100 || impl
#guard evalWithSelfCode repro0834PragueViaIR.model "isDelegatedEoa" implAddr implAddr
    (eip7702Designator implAddr) == some (true, [0])

-- Ordinary EIP-3541 runtime bytecode (does not start with 0xef)
#guard evalWithSelfCode ext0834PragueViaIR.model "isDelegatedEoa" eoaAddr implAddr
    [0x60, 0x80, 0x60, 0x40] == some (true, [0])
#guard evalWithSelfCode ext0834PragueViaIR.model "isNotEip3541" eoaAddr implAddr
    [0x60, 0x80, 0x60, 0x40] == some (true, [1])
#guard evalWithSelfCode ext0834PragueViaIR.model "consistentEmptiness" eoaAddr implAddr
    [0x60, 0x80, 0x60, 0x40] == some (true, [1])

-- Compiled Yul codegen succeeds for both profiles
#guard (Compiler.CompilationModel.compile repro0828Legacy.model [0x1] .cancun).isOk
#guard (Compiler.CompilationModel.compile repro0834PragueViaIR.model [0x1] .prague).isOk
#guard (Compiler.CompilationModel.compile ext0834PragueViaIR.model
  (List.range ext0834PragueViaIR.model.functions.length) .prague).isOk

/--
error: SelfCode7702.sol:61:29: MemberAccess: [solidity-import:unsupported] code of an account that may be the executing contract is unsupported
closure: SelfCode7702AliasRejection.aliased
self.code
-/
#guard_msgs in
solidity_import rejAlias from "Contracts/SolidityImportSmoke" entry "SelfCode7702.sol"
  using solc0834PragueViaIR
  contract SelfCode7702AliasRejection
  function aliased()

end SolidityImportSmoke.SelfCode7702Checks
