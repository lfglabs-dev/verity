import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

namespace SolidityImportSmoke.FixedBytesStructRegistryChecks
open Compiler.CompilationModel Denote SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "FixedBytesStructRegistry.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FixedBytesStructRegistryFixture

#guard !imported.report.hasUnsupported
#guard imported.model.functions.length > 10

/-- A high-bit `bytes19` value (19 bytes) and its left-aligned ABI word. -/
private def key19 : Nat := 0x80112233445566778899aabbccddeeff001122
private def keyWord : Nat := key19 * 2 ^ 104

private def oracle : DenoteOracle := Differential.oracle

private def writeCall (name : String) (args : List Nat) (world : Verity.ContractState) :
    Option (Bool × List UInt8 × Verity.ContractState) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let tx : DenoteTransaction :=
    { sender := 5, thisAddress := 3, msgValue := 0, functionSelector := 0, args }
  let w := withTransactionContext world tx
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody oracle (effectiveFields imported.model) w bindings fn.body
      imported.model.errors with
  | .ok r => some (r.success, r.data, r.world)
  | .error _ => none

private def readCall (name : String) (args : List Nat) (world : Verity.ContractState) :
    Option (List Nat) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let bindings ← bindExternalParams 0 fn.bindingParams args
  runFunction oracle imported.model name world bindings

-- High-bit bytes19 mapping key: the left-aligned key word reaches the mapping slot; the
-- right-aligned word is a different slot and reads zero.
#guard (writeCall "setAccount" [keyWord, 0xa5] Verity.defaultState).map
    (fun (ok, _, w) => ok && readCall "getAccount" [keyWord] w == some [0xa5, 0xa6])
  == some true
#guard (writeCall "setAccount" [keyWord, 0xa5] Verity.defaultState).map
    (fun (_, _, w) =>
      let right := keyWord / 2 ^ 104
      readCall "getAccount" [right] w == none)
  == some true

-- A dirty low suffix in a bytes19 ABI argument (right-aligned request) is rejected before
-- the body: parameter binding refuses it, and the lowered body guard also has no return.
#guard (writeCall "setAccount" [keyWord + 1, 0xa5] Verity.defaultState).isNone
#guard (readCall "getAccount" [keyWord + 1] Verity.defaultState) == none

-- Fixed struct array in a direct storage struct: packed sibling stamp preserved on a member
-- write, and the header lanes (meta, stamp, count) survive an insert.
#guard (do
  let (_, _, w1) ← writeCall "seedRegistryStamps" [] Verity.defaultState
  let (_, _, w2) ← writeCall "setRegistryHeader" [0xbeef, 9] w1
  let (ok, data1, w3) ← writeCall "registryInsert" [0x1234] w2
  guard (ok && data1 == wordBytes 1)
  let entry := readCall "registryEntry" [1] w3
  let header := readCall "registryHeader" [] w3
  guard (entry == some [0, 7])
  guard (header == some [0xbeef, 1, 1])
  let (dupOk, dupData, w4) ← writeCall "registryInsert" [0x1234] w3
  guard (dupOk && dupData == wordBytes 0)
  let (ok2, data2, w5) ← writeCall "registryInsert" [0x5678] w4
  guard (ok2 && data2 == wordBytes 1 &&
    readCall "registryContains" [0x5678] w5 == some [1])
  guard (readCall "registryEntry" [1] w5 == some [0x5678, 7] &&
    readCall "registryEntry" [2] w5 == some [0, 7])
  guard (readCall "registryList" [] w5 == some [32, 2, 0x1234, 0x5678])
  let (ok3, _, w6) ← writeCall "registryClear" [] w5
  guard ok3
  guard (readCall "registryContains" [0x1234] w6 == some [0] &&
    readCall "lastTouched" [] w6 == some [0x5678] &&
    readCall "registryEntry" [1] w6 == some [0, 1] &&
    readCall "registryEntry" [2] w6 == some [0, 7] &&
    readCall "registryHeader" [] w6 == some [0xbeef, 1, 0])
  return true) == some true

-- Fixed struct array inside a mapped storage struct: full-element assignment sets target and
-- stamp together; mapped header preservation and membership work on non-first elements.
#guard (do
  let (_, _, w1) ← writeCall "setShardHeader" [7, 0x1234, 6] Verity.defaultState
  let (ok1, _, w2) ← writeCall "shardInsert" [7, 0xaa] w1
  let (ok2, _, w3) ← writeCall "shardInsert" [7, 0xbb] w2
  guard (ok1 && ok2)
  guard (readCall "shardContains" [7, 0xbb] w3 == some [1] &&
    readCall "shardContains" [7, 0xcc] w3 == some [0] &&
    readCall "shardEntry" [7, 1] w3 == some [0xbb, 0] &&
    readCall "shardEntry" [7, 2] w3 == some [0, 0] &&
    readCall "shardHeader" [7] w3 == some [0x1234, 1, 2] &&
    readCall "shardList" [7] w3 == some [32, 2, 0xaa, 0xbb])
  let (_, _, w4) ← writeCall "shardReset" [7, 1] w3
  guard (readCall "shardEntry" [7, 1] w4 == some [0, 1] &&
    readCall "shardList" [7] w4 == some [32, 2, 0xaa, 0])
  let (ok3, _, w5) ← writeCall "shardClear" [7] w4
  guard ok3
  guard (readCall "shardContains" [7, 0xaa] w5 == some [0] &&
    readCall "shardEntry" [7, 1] w5 == some [0, 1] &&
    readCall "shardHeader" [7] w5 == some [0x1234, 1, 0] &&
    readCall "lastTouched" [] w5 == some [0])
  return true) == some true

-- Bounds: indexing the fixed array at 10 reverts with Panic(0x32), and the body stores nothing.
#guard (writeCall "shardReset" [0, 10] Verity.defaultState).map
    (fun (ok, data, _) =>
      !ok && data == [0x4e, 0x48, 0x7b, 0x71] ++ wordBytes 0x32)
  == some true
#guard (do
  let (_, _, w1) ← writeCall "registryInsert" [0x11] Verity.defaultState
  return (readCall "registryEntry" [10] w1).isNone) == some true

-- Full set of 10 inserts succeeds; the 11th distinct element reverts TooMany().
#guard (do
  let targets := [0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa]
  let mut w := Verity.defaultState
  for t in targets do
    let (ok, _, w') ← writeCall "registryInsert" [t] w
    guard ok
    w := w'
  guard (readCall "registryList" [] w == some ([32, 10] ++ targets))
  let (ok11, data11, w11) ← writeCall "registryInsert" [0xb] w
  guard (!ok11 && data11.length == 4)
  guard (readCall "registryList" [] w11 == some ([32, 10] ++ targets))
  return true) == some true

-- Event with indexed bytes19 and address parameters plus a dynamic string data argument:
-- topics are the event selector then the left-aligned key word and the address; the
-- unindexed payload encodes the bytes4 word and the string.
#guard (writeCall "tag" [keyWord, 0x2233, 0x44556677 * 2 ^ 224] Verity.defaultState).map
    (fun (ok, _, w) =>
      ok && match w.events with
        | e :: _ =>
            e.name == "Tagged" &&
            (match e.indexedArgs with
             | [_selector, prefixWord, whoWord] =>
                 prefixWord == Verity.Core.Uint256.ofNat keyWord &&
                 whoWord == Verity.Core.Uint256.ofNat 0x2233
             | _ => false) &&
            e.args == [Verity.Core.Uint256.ofNat (0x44556677 * 2 ^ 224),
              Verity.Core.Uint256.ofNat 0x40, Verity.Core.Uint256.ofNat 2,
              Verity.Core.Uint256.ofNat (0x6f6b * 2 ^ 240)]
        | [] => false)
  == some true

-- The imported event declaration keeps the bytes19 parameter as an indexed bytesN(19) word.
#guard imported.model.events.any fun (e : EventDef) =>
  e.name == "Tagged" && e.params.any (fun (p : EventParam) =>
    p.name == "prefix" && p.kind == .indexed && p.ty == .bytesN 19)

end SolidityImportSmoke.FixedBytesStructRegistryChecks
