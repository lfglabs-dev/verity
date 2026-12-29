import Compiler.ImportCheckMain

/-!
Unit tests for `Compiler.ImportCheckMain` contract/entrypoint discovery: verifies that
unsupported runtime special entrypoints (`receive()`, typed `fallback(bytes calldata)`, and
return-bearing `fallback()`) are recorded in `unsupportedSpecialRoots` and counted against
`status`/`unsupportedRoots` rather than silently skipped.
-/

namespace Compiler.ImportCheckMainTest

open Lean
open Compiler.ImportCheckMain

private def mkParam (ty : String) : Json :=
  Json.mkObj [("typeDescriptions", Json.mkObj [("typeString", Json.str ty)])]

private def mkFnNode (kind name vis : String) (params rets : Array Json := #[])
    (implemented : Bool := true) : Json :=
  Json.mkObj [
    ("nodeType", Json.str "FunctionDefinition"),
    ("kind", Json.str kind),
    ("name", Json.str name),
    ("visibility", Json.str vis),
    ("implemented", Json.bool implemented),
    ("body", if implemented then Json.mkObj [] else Json.null),
    ("parameters", Json.mkObj [("parameters", Json.arr params)]),
    ("returnParameters", Json.mkObj [("parameters", Json.arr rets)])
  ]

private def mkSources (contractName : String) (nodes : Array Json) : Json :=
  Json.mkObj [
    ("Test.sol", Json.mkObj [
      ("ast", Json.mkObj [
        ("nodes", Json.arr #[
          Json.mkObj [
            ("nodeType", Json.str "ContractDefinition"),
            ("contractKind", Json.str "contract"),
            ("abstract", Json.bool false),
            ("name", Json.str contractName),
            ("id", Json.num 1),
            ("linearizedBaseContracts", Json.arr #[Json.num 1]),
            ("nodes", Json.arr nodes)
          ]
        ])
      ])
    ])
  ]

-- Typed fallback beside an ordinary function: recorded as unsupported, never silently dropped.
private def typedFallbackAst : Json :=
  mkSources "TypedFallback" #[
    mkFnNode "fallback" "" "external" #[mkParam "bytes calldata"] #[mkParam "bytes memory"],
    mkFnNode "function" "id" "external" #[mkParam "uint256"] #[mkParam "uint256"]
  ]

#guard match discoverContractsFromSources "Test.sol" typedFallbackAst with
  | some #[dc] =>
      dc.roots == #[("id", #["uint256"])] &&
      dc.unsupportedSpecialRoots.size == 1 &&
      dc.unsupportedSpecialRoots[0]!.1 == "fallback(bytes)"
  | _ => false

-- Typed-fallback-only contract is still discovered so the CLI reports `unsupported` (never empty).
private def typedFallbackOnlyAst : Json :=
  mkSources "TypedFallbackOnly" #[
    mkFnNode "fallback" "" "external" #[mkParam "bytes calldata"] #[mkParam "bytes memory"]
  ]

#guard match discoverContractsFromSources "Test.sol" typedFallbackOnlyAst with
  | some #[dc] =>
      dc.roots.isEmpty &&
      dc.unsupportedSpecialRoots.size == 1 &&
      dc.unsupportedSpecialRoots[0]!.1 == "fallback(bytes)"
  | _ => false

-- `receive()` beside an ordinary function is recorded as an unsupported special root.
private def receiveAst : Json :=
  mkSources "WithReceive" #[
    mkFnNode "receive" "" "external",
    mkFnNode "function" "id" "external" #[mkParam "uint256"] #[mkParam "uint256"]
  ]

#guard match discoverContractsFromSources "Test.sol" receiveAst with
  | some #[dc] =>
      dc.roots == #[("id", #["uint256"])] &&
      dc.unsupportedSpecialRoots.size == 1 &&
      dc.unsupportedSpecialRoots[0]!.1 == "receive()"
  | _ => false

-- Parameterless `fallback()` without returns stays a regular supported root candidate.
private def plainFallbackAst : Json :=
  mkSources "PlainFallback" #[
    mkFnNode "fallback" "" "external"
  ]

#guard match discoverContractsFromSources "Test.sol" plainFallbackAst with
  | some #[dc] =>
      dc.roots == #[("fallback", #[])] &&
      dc.unsupportedSpecialRoots.isEmpty
  | _ => false

-- Merging unsupported special roots flips `supported` to `unsupported` and increments the count.
private def sampleSupported : ContractSurveyResult :=
  { entry := "Test.sol", contract := "TypedFallback", roots := #["id(uint256)"],
    status := "supported", supportedRoots := 1, unsupportedRoots := 0,
    messages := #[], elapsedMs := 1 }

#guard
  let merged := mergeUnsupportedSpecialRoots sampleSupported
    #[("fallback(bytes)", "only a parameterless fallback() is supported")]
  merged.status == "unsupported" &&
  merged.supportedRoots == 1 &&
  merged.unsupportedRoots == 1 &&
  merged.roots == #["id(uint256)", "fallback(bytes)"]

end Compiler.ImportCheckMainTest
