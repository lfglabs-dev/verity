import Compiler.ABI.Frame

namespace Compiler.ABI.FrameTest

open Compiler.ABI.Frame
open Compiler.CompilationModel
open Compiler.Yul

/-- True when every check passed; otherwise traces the label of the first failing check, which
`#guard` alone would not show. -/
private def passes : Except String Unit → Bool
  | .ok _ => true
  | .error msg => dbgTrace msg fun _ => false

private def expectTrue (label : String) (ok : Bool) : Except String Unit := do
  if !ok then
    throw s!"frame test failed: {label}"

private def takeFields : List FrameField :=
  [ { name := "offer", ty := .tuple [.address, .uint256, .tuple [.bytes32, .uint256]], source := .calldata }
  , { name := "units", ty := .uint256, source := .calldata }
  , { name := "ratifierData", ty := .bytes, source := .calldata, tailBytes := 96 } ]

private def sourceFields : List FrameField :=
  [ { name := "c", ty := .uint256, source := .calldata }
  , { name := "m", ty := .bytes32, source := .memory }
  , { name := "x", ty := .bytes32, source := .code }
  , { name := "s", ty := .uint256, source := .storage } ]

private def inlineFields : List FrameField :=
  [ { name := "pair", ty := .tuple [.uint256, .bytes32], source := .calldata }
  , { name := "amount", ty := .uint256, source := .calldata } ]

private def dynamicStorageFields : List FrameField :=
  [ { name := "blob", ty := .bytes, source := .storage, tailBytes := 64 } ]

private def dynamicMemoryFields : List FrameField :=
  [ { name := "payload", ty := .bytes, source := .memory, sourceOffset := 32, tailBytes := 64 } ]

private def runtimeDynamicMemoryLayout : FrameLayout :=
  runtimeSizedLayout
    [ { name := "payload", ty := .bytes, source := .memory, sourceBase := "payloadPtr" } ]
    (YulExpr.ident "payloadSize")

private def unpaddedDynamicFields : List FrameField :=
  [ { name := "payload", ty := .bytes, source := .calldata, tailBytes := 33 } ]

private def calldataLoadName? : YulExpr → Option String
  | .call "calldataload" [.ident name] => some name
  | .call "calldataload" [.call "add" [.ident name, _]] => some name
  | _ => none

private def hasExtcodecopy : List YulStmt → Bool :=
  fun stmts => stmts.any fun
    | .exprStmt (.call "extcodecopy" _) => true
    | _ => false

private def frameChecks : Except String Unit := do
  let takeLayout := layout takeFields
  expectTrue "nested struct supported" (supportsNestedStructs takeLayout)
  expectTrue "dynamic bytes/arrays force pointer mode" (takeLayout.mode == FramePassMode.pointer)
  expectTrue "Take frame passes pointer pair"
    ((loweredArgs "take" takeLayout).toOption.any (fun (args : List YulExpr) => args.length == 2))
  expectTrue "dynamic tail contributes to pointer payload size" (frameSizeBytes takeLayout == 320)
  expectTrue "dynamic tail contributes to allocated words" (frameAllocBytes takeLayout == 320)
  expectTrue "dynamic tail size is padded to full ABI words"
    (frameSizeBytes (layout unpaddedDynamicFields) == 128)
  expectTrue "dynamic calldata frames are not lowered with static tail sizes"
    (!layoutSourcesSupported takeLayout)
  let srcLayout := layout sourceFields
  expectTrue "calldata/memory/code/storage sources supported" (layoutSourcesSupported srcLayout)
  expectTrue "dynamic storage tails are rejected"
    (!layoutSourcesSupported (layout dynamicStorageFields))
  expectTrue "dynamic memory tails are rejected until runtime-sized ABI frames exist"
    (!layoutSourcesSupported (layout dynamicMemoryFields))
  expectTrue "runtime-sized dynamic memory layout records caller-provided size"
    (frameSizeExpr runtimeDynamicMemoryLayout == YulExpr.ident "payloadSize")
  expectTrue "runtime-sized dynamic memory layout is source-supported for CodeData-style copies"
    (layoutRuntimeSourcesSupported runtimeDynamicMemoryLayout)
  expectTrue "dynamic source frame is pointer mode" (srcLayout.mode == FramePassMode.pointer)
  expectTrue "code source spills through extcodecopy"
    ((spillPayloadToMemory "src" srcLayout).toOption.any hasExtcodecopy)
  let inlineNames := ((inlineArgs (layout inlineFields)).toOption.getD []).filterMap calldataLoadName?
  expectTrue "inline source words are indexed per field"
    (inlineNames == ["pair", "pair", "amount"])
  let manualCode : FrameLayout := { layout sourceFields with mode := .inlineWords }
  expectTrue "manual inline code arguments rejected" (inlineArgs manualCode).toOption.isNone
  expectTrue "manual inline code lowering rejected" (loweredArgs "code" manualCode).toOption.isNone
  expectTrue "manual inline code materialization rejected"
    (materializePayloadToMemory "code" manualCode).toOption.isNone
  expectTrue "dynamic storage typed spills rejected"
    (spillPayloadToMemory "storage" (layout dynamicStorageFields)).toOption.isNone
  let dynamicCode := layout [{ name := "code", ty := .bytes, source := .code }]
  expectTrue "dynamic code typed spills rejected"
    (spillPayloadToMemory "code" dynamicCode).toOption.isNone
  expectTrue "runtime-sized code pre-encoded copy supported"
    (materializeRuntimePayloadToMemoryWithPrefix "code" 0
      { dynamicCode with runtimeSize := some (.ident "size") }).toOption.isSome
  expectTrue "runtime-sized storage copy rejected"
    (materializeRuntimePayloadToMemoryWithPrefix "storage" 0
      { layout dynamicStorageFields with runtimeSize := some (.ident "size") }).toOption.isNone

#guard passes frameChecks

end Compiler.ABI.FrameTest
