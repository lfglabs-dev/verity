import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
External `try` statements with typed catch clauses (`TryCatchClauseSequence.sol`) run through
the imported model against an explicit byte-call adversary, under all four pinned profiles
(solc 0.8.34 and 0.8.38, via-IR and legacy). Each account answers every request with one raw
payload, as a success or a revert: well-formed and malformed `Error(string)` payloads (short
data, exactly four bytes, out-of-bounds, `2^64` and `2^64 - 1` offsets and lengths, aligned,
unaligned, zero and last-word offsets, trailing bytes, a 200-byte reason), `Panic(uint256)`
payloads (exactly 36 bytes, trailing bytes, 35 bytes, the selector alone), other selectors,
empty and three-byte data; one account has no code. Each expected observation (success, return
or revert bytes, the fixture's three storage words and its log count, from a fresh state) is
the one solc's bytecode produced on Anvil for that profile; all four profiles agree.
-/
namespace SolidityImportSmoke.TryCatchClauseChecks
open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_profile viaIR34Profile where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import viaIR34 from "Contracts/SolidityImportSmoke" entry "TryCatchClauseSequence.sol"
  using viaIR34Profile
  contract TryCatchClauseFixture
  function errorOrAll(address,uint256)
  function errorOnly(address,uint256)
  function panicOrBytes(address,uint256)
  function three(address,uint256)
  function unnamed(address,uint256)
  function viaHelper(address,uint256)
  function read()

solidity_profile legacy34Profile where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import legacy34 from "Contracts/SolidityImportSmoke" entry "TryCatchClauseSequence.sol"
  using legacy34Profile
  contract TryCatchClauseFixture
  function errorOrAll(address,uint256)
  function errorOnly(address,uint256)
  function panicOrBytes(address,uint256)
  function three(address,uint256)
  function unnamed(address,uint256)
  function viaHelper(address,uint256)
  function read()

solidity_profile viaIR38Profile where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import viaIR38 from "Contracts/SolidityImportSmoke" entry "TryCatchClauseSequence.sol"
  using viaIR38Profile
  contract TryCatchClauseFixture
  function errorOrAll(address,uint256)
  function errorOnly(address,uint256)
  function panicOrBytes(address,uint256)
  function three(address,uint256)
  function unnamed(address,uint256)
  function viaHelper(address,uint256)
  function read()

solidity_profile legacy38Profile where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import legacy38 from "Contracts/SolidityImportSmoke" entry "TryCatchClauseSequence.sol"
  using legacy38Profile
  contract TryCatchClauseFixture
  function errorOrAll(address,uint256)
  function errorOnly(address,uint256)
  function panicOrBytes(address,uint256)
  function three(address,uint256)
  function unnamed(address,uint256)
  function viaHelper(address,uint256)
  function read()

/-- The bytes of an even-length hex string (`0` for a non-hex digit). -/
private def hx (hex : String) : List UInt8 :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go hex.toList

private def self : Nat := 0xc0de
private def codeless : Nat := 0xd5

/-- Account `0xa000 + i` answers with payload `i`: `(reverts, bytes)`. -/
private def payloads : List (Bool × List UInt8) := [
  -- 0: success
  (false, (hx "000000000000000000000000000000000000000000000000000000000000002a")),
  -- 1: error
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 2: error-long
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000001f6120726561736f6e206f66207468697274792d6f6e65206279746573" ++
    "21212100"))),
  -- 3: error-empty
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 4: error-trailing
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "000000000102030405"))),
  -- 5: error-unaligned
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002100000000000000000000000000000000000000000000000000000000" ++
    "0000000003616263000000000000000000000000000000000000000000000000" ++
    "0000000000"))),
  -- 6: error-offset-zero
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000578797a31320000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 7: error-offset-out
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000006000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 8: error-offset-2^64
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000100000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 9: error-length-2^64
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000100000000" ++
    "0000000068690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 10: error-length-out
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002168690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 11: error-length-edge
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002068690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 12: error-0x43
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000"))),
  -- 13: error-0x43-offset-zero
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "000000"))),
  -- 14: error-0x44
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 15: selector-only
  (true, (hx "08c379a0")),
  -- 16: panic
  (true, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000011"))),
  -- 17: panic-trailing
  (true, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000032ff"))),
  -- 18: panic-short
  (true, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "000000"))),
  -- 19: panic-0x24-zero
  (true, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 20: panic-selector-only
  (true, (hx "4e487b71")),
  -- 21: other-selector
  (true, (hx ("deadbeef00000000000000000000000000000000000000000000000000000000" ++
    "00000001"))),
  -- 22: three-bytes
  (true, (hx "08c379")),
  -- 23: empty
  (true, (hx "")),
  -- 24: error-success
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 25: error-long-200
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000c878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878787878787878787878787878787878787878787878" ++
    "7878787878787878787878780000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 26: error-offset-edge
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000004000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 27: error-offset-2^64-1
  (true, (hx ("08c379a0000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff00000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 28: error-length-2^64-1
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "00000020000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff68690000000000000000000000000000000000000000000000000000" ++
    "00000000"))),
  -- 29: panic-long
  (true, (hx ("4e487b71ffffffffffffffffffffffffffffffffffffffffffffffffffffffff" ++
    "ffffffff00000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000"))),
  -- 30: error-0x43-offset-zero
  (true, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "000000"))),
  -- 31: panic-0x24-trailing-zero
  (true, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000000")))
]

private def account (index : Nat) : Nat := 0xa000 + index

private def environment : ByteCallEnvironment :=
  { gas := some 1000000
    adversary := some
      { respond := fun request world =>
          match (if request.target < 0xa000 then none else payloads[request.target - 0xa000]?) with
          | some (true, data) => .revert data []
          | some (false, data) => .success world data []
          | none => .success world [] []
        valid := by
          intro request world
          split <;> simp [Response.valid] } }

/-- Success, return or revert bytes, storage words 0..2 and the log count of one call of
`name` from a fresh state, or `none` when the model does not run. -/
private def observe (model : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × List UInt8 × Nat × Nat × Nat × Nat) := do
  let fn ← model.functions.find? (·.name == name)
  let tx : DenoteTransaction := { sender := 0x5e, thisAddress := self, functionSelector := 0, args }
  let world := (List.range payloads.length).foldl
    (fun world i => world.writeAccount (Verity.Core.Address.ofNat (account i)) { code := [0] })
    (withTransactionContext Verity.defaultState tx)
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody SolidityImport.Differential.oracle (effectiveFields model) world
      bindings fn.body model.errors environment with
  | .ok r => some (r.success, r.data, (r.world.readSlot 0).val, (r.world.readSlot 1).val,
      (r.world.readSlot 2).val, r.world.events.length)
  | .error _ => none

private def models : List CompilationModel :=
  [viaIR34.model, legacy34.model, viaIR38.model, legacy38.model]

/-- Every profile's observation of `name (target, 9)` is `expected`. -/
private def agrees (name : String) (target : Nat)
    (expected : Bool × List UInt8 × Nat × Nat × Nat × Nat) : Bool :=
  models.all fun model => observe model name [target, 9] == some expected

-- success
#guard agrees "errorOrAll" (account 0)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- success
#guard agrees "errorOnly" (account 0)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- success
#guard agrees "panicOrBytes" (account 0)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000002a"),
    1, 42,
    0, 0)
-- success
#guard agrees "three" (account 0)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000002a"),
    1, 0,
    0, 0)
-- success
#guard agrees "unnamed" (account 0)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- success
#guard agrees "viaHelper" (account 0)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    4, 1,
    0, 0)
-- error
#guard agrees "errorOrAll" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 2,
    0x7624778dedc75f8b322b9fa1632a610d40b85e106c7d9bf0e743a9ce291b9c6f, 1)
-- error
#guard agrees "errorOnly" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x7624778dedc75f8b322b9fa1632a610d40b85e106c7d9bf0e743a9ce291b9c6f, 0)
-- error
#guard agrees "panicOrBytes" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0x49d2600f42fbcdf217d850029c50ac66a943696c17733a59132837c50455fa69, 0)
-- error
#guard agrees "three" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bba"),
    1, 0,
    0xba13e17bb80e19a77bed5ac03c0ae6d26d89ee65c374cfcb99658dacf5ebfdc1, 0)
-- error
#guard agrees "unnamed" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error
#guard agrees "viaHelper" (account 1)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000066"),
    4, 102,
    0, 0)
-- error-long
#guard agrees "errorOrAll" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 31,
    0xb8f1ae84c9c9e23800396a47189a5c38fc0cee1a965cb19f3fa92a903eff299c, 1)
-- error-long
#guard agrees "errorOnly" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xb8f1ae84c9c9e23800396a47189a5c38fc0cee1a965cb19f3fa92a903eff299c, 0)
-- error-long
#guard agrees "panicOrBytes" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0x524cee89b2752a7c7a8e0f849a1be603ba5aa1ecf5010fe811752903df316ec8, 0)
-- error-long
#guard agrees "three" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bd7"),
    1, 0,
    0x5451258f94acc4244582ff3497a405b6c2ebf1012f13fe1ab28c2cdad1a15243, 0)
-- error-long
#guard agrees "unnamed" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-long
#guard agrees "viaHelper" (account 2)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000083"),
    4, 131,
    0, 0)
-- error-empty
#guard agrees "errorOrAll" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 1)
-- error-empty
#guard agrees "errorOnly" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 0)
-- error-empty
#guard agrees "panicOrBytes" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000814"),
    1, 0,
    0xb195b4954125f90d419cc2e7ed5c0327cc020458d4fa548ab95f743baed8d34c, 0)
-- error-empty
#guard agrees "three" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bb8"),
    1, 0,
    0x6e1540171b6c0c960b71a7020d9f60077f6af931a8bbf590da0223dacf75c7af, 0)
-- error-empty
#guard agrees "unnamed" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-empty
#guard agrees "viaHelper" (account 3)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000064"),
    4, 100,
    0, 0)
-- error-trailing
#guard agrees "errorOrAll" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 2,
    0x7624778dedc75f8b322b9fa1632a610d40b85e106c7d9bf0e743a9ce291b9c6f, 1)
-- error-trailing
#guard agrees "errorOnly" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x7624778dedc75f8b322b9fa1632a610d40b85e106c7d9bf0e743a9ce291b9c6f, 0)
-- error-trailing
#guard agrees "panicOrBytes" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000839"),
    1, 0,
    0x8811eb8f7d1886a446aaa726df1f0d4f2d733b1b30466f7f9fa39912820b7093, 0)
-- error-trailing
#guard agrees "three" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bba"),
    1, 0,
    0xba13e17bb80e19a77bed5ac03c0ae6d26d89ee65c374cfcb99658dacf5ebfdc1, 0)
-- error-trailing
#guard agrees "unnamed" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-trailing
#guard agrees "viaHelper" (account 4)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000066"),
    4, 102,
    0, 0)
-- error-unaligned
#guard agrees "errorOrAll" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 3,
    0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45, 1)
-- error-unaligned
#guard agrees "errorOnly" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45, 0)
-- error-unaligned
#guard agrees "panicOrBytes" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000835"),
    1, 0,
    0x3351929cddee5af177a57f2b0fffa79c5da36e08146e73dd94fec22097ed099, 0)
-- error-unaligned
#guard agrees "three" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bbb"),
    1, 0,
    0xe226884c11149b9842949a10403befa8f50d21af445f3cf128eda7a43057acea, 0)
-- error-unaligned
#guard agrees "unnamed" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-unaligned
#guard agrees "viaHelper" (account 5)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000067"),
    4, 103,
    0, 0)
-- error-offset-zero
#guard agrees "errorOrAll" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 1)
-- error-offset-zero
#guard agrees "errorOnly" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 0)
-- error-offset-zero
#guard agrees "panicOrBytes" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xf53a219bbd2016915f785d508003947bd90f75d945ac8e4399b0c77f0797fe55, 0)
-- error-offset-zero
#guard agrees "three" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bb8"),
    1, 0,
    0x6e1540171b6c0c960b71a7020d9f60077f6af931a8bbf590da0223dacf75c7af, 0)
-- error-offset-zero
#guard agrees "unnamed" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-offset-zero
#guard agrees "viaHelper" (account 6)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000064"),
    4, 100,
    0, 0)
-- error-offset-out
#guard agrees "errorOrAll" (account 7)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-offset-out
#guard agrees "errorOnly" (account 7)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000006000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-out
#guard agrees "panicOrBytes" (account 7)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xa11300325395f73fb32438c714b74a8a16feb82a4d551ef7de0d3aefff2b0229, 0)
-- error-offset-out
#guard agrees "three" (account 7)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0x931ea3ba48cb0552d821f317dc271cdc7f435a280b3ae893619aa2175369948e, 0)
-- error-offset-out
#guard agrees "unnamed" (account 7)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000006000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-out
#guard agrees "viaHelper" (account 7)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-offset-2^64
#guard agrees "errorOrAll" (account 8)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-offset-2^64
#guard agrees "errorOnly" (account 8)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000100000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-2^64
#guard agrees "panicOrBytes" (account 8)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xa26769675f2c97ffdf71ace520d3a248bf418a62644f599eb329d015ec846c52, 0)
-- error-offset-2^64
#guard agrees "three" (account 8)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0xbc3ac0daba4d97a0ddd511a8c0e2c79a7008ba204949b7ca99441e916d378164, 0)
-- error-offset-2^64
#guard agrees "unnamed" (account 8)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000100000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-2^64
#guard agrees "viaHelper" (account 8)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-length-2^64
#guard agrees "errorOrAll" (account 9)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-length-2^64
#guard agrees "errorOnly" (account 9)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000100000000" ++
    "0000000068690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-2^64
#guard agrees "panicOrBytes" (account 9)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xd20ba89d2c70136c225376aa41f8c94122e17bc91784d8df1d0dbc8891e9e00, 0)
-- error-length-2^64
#guard agrees "three" (account 9)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0x9d0aa4b56b3ff9580a017a7ffe74edc66c5bd14145200b8efbcab06a4f388b9, 0)
-- error-length-2^64
#guard agrees "unnamed" (account 9)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000100000000" ++
    "0000000068690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-2^64
#guard agrees "viaHelper" (account 9)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-length-out
#guard agrees "errorOrAll" (account 10)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-length-out
#guard agrees "errorOnly" (account 10)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002168690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-out
#guard agrees "panicOrBytes" (account 10)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xd7d3041e5f63bf195a9c50e808819e6535bb3344c84131d2bc00c27a3e7bf8c9, 0)
-- error-length-out
#guard agrees "three" (account 10)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0x94ecf90904c3a1872b679c41414f9dcce1c58c17a9b78c528935383c68fc29f, 0)
-- error-length-out
#guard agrees "unnamed" (account 10)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "0000002168690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-out
#guard agrees "viaHelper" (account 10)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-length-edge
#guard agrees "errorOrAll" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 32,
    0xcb4fb1714488d1532faed1ae0ec77df327985d6fd49629fbaed007878550d97a, 1)
-- error-length-edge
#guard agrees "errorOnly" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xcb4fb1714488d1532faed1ae0ec77df327985d6fd49629fbaed007878550d97a, 0)
-- error-length-edge
#guard agrees "panicOrBytes" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xa61e2747eb91e0767e55749f0db77e61ae8baf228a5318a6547c6c262f133417, 0)
-- error-length-edge
#guard agrees "three" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bd8"),
    1, 0,
    0x25936889e0350f344e00005351a5e3ec0975faeac5acd7d3b038e7daac4bd8a4, 0)
-- error-length-edge
#guard agrees "unnamed" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-length-edge
#guard agrees "viaHelper" (account 11)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000084"),
    4, 132,
    0, 0)
-- error-0x43
#guard agrees "errorOrAll" (account 12)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-0x43
#guard agrees "errorOnly" (account 12)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- error-0x43
#guard agrees "panicOrBytes" (account 12)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000813"),
    1, 0,
    0x35d9b8c35b81a5680e15cf431257a91d77a92ca1196c0fc0c0f1c6570af4b8ab, 0)
-- error-0x43
#guard agrees "three" (account 12)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013cb"),
    1, 0,
    0x37768f196929ab62edc3452fbd50df6d40360c06c53f4a86fb2e078834f136c, 0)
-- error-0x43
#guard agrees "unnamed" (account 12)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000002000000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- error-0x43
#guard agrees "viaHelper" (account 12)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-0x44
#guard agrees "errorOrAll" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 1)
-- error-0x44
#guard agrees "errorOnly" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 0)
-- error-0x44
#guard agrees "panicOrBytes" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000814"),
    1, 0,
    0xb195b4954125f90d419cc2e7ed5c0327cc020458d4fa548ab95f743baed8d34c, 0)
-- error-0x44
#guard agrees "three" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bb8"),
    1, 0,
    0x6e1540171b6c0c960b71a7020d9f60077f6af931a8bbf590da0223dacf75c7af, 0)
-- error-0x44
#guard agrees "unnamed" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-0x44
#guard agrees "viaHelper" (account 14)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000064"),
    4, 100,
    0, 0)
-- selector-only
#guard agrees "errorOrAll" (account 15)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- selector-only
#guard agrees "errorOnly" (account 15)
  (false, (hx "08c379a0"),
    0, 0,
    0, 0)
-- selector-only
#guard agrees "panicOrBytes" (account 15)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007d4"),
    1, 0,
    0xe4f058540505330ab028635e504b62b3436c24b084766631d783adadf19aaf9a, 0)
-- selector-only
#guard agrees "three" (account 15)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000138c"),
    1, 0,
    0x4d9df0c248536427898bccce3daa684403251453da2ed8d8492168a707687941, 0)
-- selector-only
#guard agrees "unnamed" (account 15)
  (false, (hx "08c379a0"),
    0, 0,
    0, 0)
-- selector-only
#guard agrees "viaHelper" (account 15)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic
#guard agrees "errorOrAll" (account 16)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic
#guard agrees "errorOnly" (account 16)
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000011")),
    0, 0,
    0, 0)
-- panic
#guard agrees "panicOrBytes" (account 16)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000003f9"),
    1, 17,
    0, 0)
-- panic
#guard agrees "three" (account 16)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000fa0"),
    1, 0,
    0, 0)
-- panic
#guard agrees "unnamed" (account 16)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000001b"),
    1, 0,
    0, 0)
-- panic
#guard agrees "viaHelper" (account 16)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic-trailing
#guard agrees "errorOrAll" (account 17)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic-trailing
#guard agrees "errorOnly" (account 17)
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000032ff")),
    0, 0,
    0, 0)
-- panic-trailing
#guard agrees "panicOrBytes" (account 17)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000041a"),
    1, 50,
    0, 0)
-- panic-trailing
#guard agrees "three" (account 17)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000fa0"),
    1, 0,
    0, 0)
-- panic-trailing
#guard agrees "unnamed" (account 17)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000003c"),
    1, 0,
    0, 0)
-- panic-trailing
#guard agrees "viaHelper" (account 17)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic-short
#guard agrees "errorOrAll" (account 18)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic-short
#guard agrees "errorOnly" (account 18)
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- panic-short
#guard agrees "panicOrBytes" (account 18)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007f3"),
    1, 0,
    0x4792dec62b7a7e5912ab1447a482227db8b9263192a1bc4289bf523f89e30c90, 0)
-- panic-short
#guard agrees "three" (account 18)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ab"),
    1, 0,
    0x596f0c2c20bcc3a5736c13defa03c4d9ae887c206a309a615f9036e615cdca96, 0)
-- panic-short
#guard agrees "unnamed" (account 18)
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- panic-short
#guard agrees "viaHelper" (account 18)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic-selector-only
#guard agrees "errorOrAll" (account 20)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic-selector-only
#guard agrees "errorOnly" (account 20)
  (false, (hx "4e487b71"),
    0, 0,
    0, 0)
-- panic-selector-only
#guard agrees "panicOrBytes" (account 20)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007d4"),
    1, 0,
    0xa9f00a918083a8c55de3203a8358ca5cfc5ebfe21e1d75b00e98820bb54fd25a, 0)
-- panic-selector-only
#guard agrees "three" (account 20)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000138c"),
    1, 0,
    0xb03077b6bfb24dea383aea5b81e128fd5fae7cc4ef9a1cec250609942d46f3bc, 0)
-- panic-selector-only
#guard agrees "unnamed" (account 20)
  (false, (hx "4e487b71"),
    0, 0,
    0, 0)
-- panic-selector-only
#guard agrees "viaHelper" (account 20)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- other-selector
#guard agrees "errorOrAll" (account 21)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- other-selector
#guard agrees "errorOnly" (account 21)
  (false, (hx ("deadbeef00000000000000000000000000000000000000000000000000000000" ++
    "00000001")),
    0, 0,
    0, 0)
-- other-selector
#guard agrees "panicOrBytes" (account 21)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007f4"),
    1, 0,
    0x5015302816248c6f75516fc7fd6ab611cf0df60f9d64427a5d5ab701ffbf57c7, 0)
-- other-selector
#guard agrees "three" (account 21)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ac"),
    1, 0,
    0x7bfa2a5e5164b402bc09952beed98ead74392ce3d2a9d6c76607c3c128e2a7ba, 0)
-- other-selector
#guard agrees "unnamed" (account 21)
  (false, (hx ("deadbeef00000000000000000000000000000000000000000000000000000000" ++
    "00000001")),
    0, 0,
    0, 0)
-- other-selector
#guard agrees "viaHelper" (account 21)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- three-bytes
#guard agrees "errorOrAll" (account 22)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- three-bytes
#guard agrees "errorOnly" (account 22)
  (false, (hx "08c379"),
    0, 0,
    0, 0)
-- three-bytes
#guard agrees "panicOrBytes" (account 22)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007d3"),
    1, 0,
    0x30dd9eaa4b79718cfde8e9da1142babea246c4a9e6ae930153d5fc69216ae0c, 0)
-- three-bytes
#guard agrees "three" (account 22)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000138b"),
    1, 0,
    0xcc28da5fd7f378c54ea1a622563f718022b2600fd390f6735eb6812e2f983786, 0)
-- three-bytes
#guard agrees "unnamed" (account 22)
  (false, (hx "08c379"),
    0, 0,
    0, 0)
-- three-bytes
#guard agrees "viaHelper" (account 22)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- empty
#guard agrees "errorOrAll" (account 23)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- empty
#guard agrees "errorOnly" (account 23)
  (false, (hx ""),
    0, 0,
    0, 0)
-- empty
#guard agrees "panicOrBytes" (account 23)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000007d0"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 0)
-- empty
#guard agrees "three" (account 23)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000001388"),
    1, 0,
    0x6e1540171b6c0c960b71a7020d9f60077f6af931a8bbf590da0223dacf75c7af, 0)
-- empty
#guard agrees "unnamed" (account 23)
  (false, (hx ""),
    0, 0,
    0, 0)
-- empty
#guard agrees "viaHelper" (account 23)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-success
#guard agrees "errorOrAll" (account 24)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- error-success
#guard agrees "errorOnly" (account 24)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- error-success
#guard agrees "panicOrBytes" (account 24)
  (true, (hx "08c379a000000000000000000000000000000000000000000000000000000000"),
    1, 0x8c379a000000000000000000000000000000000000000000000000000000000,
    0, 0)
-- error-success
#guard agrees "three" (account 24)
  (true, (hx "08c379a000000000000000000000000000000000000000000000000000000000"),
    1, 0,
    0, 0)
-- error-success
#guard agrees "unnamed" (account 24)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    1, 0,
    0, 0)
-- error-success
#guard agrees "viaHelper" (account 24)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000001"),
    4, 1,
    0, 0)
-- error-long-200
#guard agrees "errorOrAll" (account 25)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 200,
    0x3c3800defb6a25a70a2737e0716eeb5d270559ad3cad8f6abddac58802d7158e, 1)
-- error-long-200
#guard agrees "errorOnly" (account 25)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x3c3800defb6a25a70a2737e0716eeb5d270559ad3cad8f6abddac58802d7158e, 0)
-- error-long-200
#guard agrees "panicOrBytes" (account 25)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000008f4"),
    1, 0,
    0x379d5cf1d41b9406292fcd9302fb5089047e5cdd1025b46a49924e7af599513d, 0)
-- error-long-200
#guard agrees "three" (account 25)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000c80"),
    1, 0,
    0xb3d2aa35b60a9779b8c24f2cae4ef246ec092a510b9e8256815c32f3d55a169, 0)
-- error-long-200
#guard agrees "unnamed" (account 25)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-long-200
#guard agrees "viaHelper" (account 25)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000012c"),
    4, 300,
    0, 0)
-- error-offset-edge
#guard agrees "errorOrAll" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 1)
-- error-offset-edge
#guard agrees "errorOnly" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, 0)
-- error-offset-edge
#guard agrees "panicOrBytes" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xf57fea5f8011e5d61cb50cc2a2308580214d8310df4198e8761b3a3e94df2e37, 0)
-- error-offset-edge
#guard agrees "three" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000bb8"),
    1, 0,
    0x6e1540171b6c0c960b71a7020d9f60077f6af931a8bbf590da0223dacf75c7af, 0)
-- error-offset-edge
#guard agrees "unnamed" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000002"),
    1, 0,
    0x74a5fbcb419ab7dbacbb2c92a4e163730f0da5c72b911deecf4f05a6b327d0a4, 0)
-- error-offset-edge
#guard agrees "viaHelper" (account 26)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000064"),
    4, 100,
    0, 0)
-- error-offset-2^64-1
#guard agrees "errorOrAll" (account 27)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-offset-2^64-1
#guard agrees "errorOnly" (account 27)
  (false, (hx ("08c379a0000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff00000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-2^64-1
#guard agrees "panicOrBytes" (account 27)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0xa20f3943ad3660c913025637845eae222584be61c5b817322bb65afe215cd6a1, 0)
-- error-offset-2^64-1
#guard agrees "three" (account 27)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0xfe0f8a6a2d327628ed95d93bbb7cf6e6cbf249b37d7b2f7423049dd3990ae38d, 0)
-- error-offset-2^64-1
#guard agrees "unnamed" (account 27)
  (false, (hx ("08c379a0000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff00000000000000000000000000000000000000000000000000000000" ++
    "0000000268690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-offset-2^64-1
#guard agrees "viaHelper" (account 27)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-length-2^64-1
#guard agrees "errorOrAll" (account 28)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-length-2^64-1
#guard agrees "errorOnly" (account 28)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "00000020000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff68690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-2^64-1
#guard agrees "panicOrBytes" (account 28)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000834"),
    1, 0,
    0x732aaa96498f549031b0ab688d9c6292c73c21f8d259c63f1c7d1fba0ae11be5, 0)
-- error-length-2^64-1
#guard agrees "three" (account 28)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013ec"),
    1, 0,
    0x4bf8ea785c0fc9cdb95a725786b70d935227fe308d5bf931197c755247fe8559, 0)
-- error-length-2^64-1
#guard agrees "unnamed" (account 28)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "00000020000000000000000000000000000000000000000000000000ffffffff" ++
    "ffffffff68690000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- error-length-2^64-1
#guard agrees "viaHelper" (account 28)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic-long
#guard agrees "errorOrAll" (account 29)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic-long
#guard agrees "errorOnly" (account 29)
  (false, (hx ("4e487b71ffffffffffffffffffffffffffffffffffffffffffffffffffffffff" ++
    "ffffffff00000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000")),
    0, 0,
    0, 0)
-- panic-long
#guard agrees "panicOrBytes" (account 29)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000078f"),
    1, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0, 0)
-- panic-long
#guard agrees "three" (account 29)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000fa0"),
    1, 0,
    0, 0)
-- panic-long
#guard agrees "unnamed" (account 29)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000002d"),
    1, 0,
    0, 0)
-- panic-long
#guard agrees "viaHelper" (account 29)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- error-0x43-offset-zero
#guard agrees "errorOrAll" (account 13)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- error-0x43-offset-zero
#guard agrees "errorOnly" (account 13)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- error-0x43-offset-zero
#guard agrees "panicOrBytes" (account 13)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000813"),
    1, 0,
    0x46cffbce40c348db651133c1c38a90e55956791d9182c83356a667b6fc144eba, 0)
-- error-0x43-offset-zero
#guard agrees "three" (account 13)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000013cb"),
    1, 0,
    0x3b95400feba1e66416732534b257a7265d7062f3f2df5a9360ade0e4784e24eb, 0)
-- error-0x43-offset-zero
#guard agrees "unnamed" (account 13)
  (false, (hx ("08c379a000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "000000")),
    0, 0,
    0, 0)
-- error-0x43-offset-zero
#guard agrees "viaHelper" (account 13)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- panic-0x24-trailing-zero
#guard agrees "errorOrAll" (account 31)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000003"),
    1, 3,
    0, 1)
-- panic-0x24-trailing-zero
#guard agrees "errorOnly" (account 31)
  (false, (hx ("4e487b7100000000000000000000000000000000000000000000000000000000" ++
    "00000000")),
    0, 0,
    0, 0)
-- panic-0x24-trailing-zero
#guard agrees "panicOrBytes" (account 31)
  (true, (hx "00000000000000000000000000000000000000000000000000000000000003e8"),
    1, 0,
    0, 0)
-- panic-0x24-trailing-zero
#guard agrees "three" (account 31)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000fa0"),
    1, 0,
    0, 0)
-- panic-0x24-trailing-zero
#guard agrees "unnamed" (account 31)
  (true, (hx "000000000000000000000000000000000000000000000000000000000000000a"),
    1, 0,
    0, 0)
-- panic-0x24-trailing-zero
#guard agrees "viaHelper" (account 31)
  (true, (hx "0000000000000000000000000000000000000000000000000000000000000007"),
    4, 7,
    0, 0)
-- codeless
#guard agrees "errorOrAll" codeless
  (false, (hx ""),
    0, 0,
    0, 0)
-- codeless
#guard agrees "errorOnly" codeless
  (false, (hx ""),
    0, 0,
    0, 0)
-- codeless
#guard agrees "panicOrBytes" codeless
  (false, (hx ""),
    0, 0,
    0, 0)
-- codeless
#guard agrees "three" codeless
  (false, (hx ""),
    0, 0,
    0, 0)
-- codeless
#guard agrees "unnamed" codeless
  (false, (hx ""),
    0, 0,
    0, 0)
-- codeless
#guard agrees "viaHelper" codeless
  (false, (hx ""),
    0, 0,
    0, 0)

end SolidityImportSmoke.TryCatchClauseChecks
