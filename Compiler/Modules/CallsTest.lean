import Compiler.Codegen
import Compiler.CompilationModel
import Compiler.CompilationModel.TrustSurface
import Compiler.Modules.Calls
import Compiler.Yul.PrettyPrint

namespace Compiler.Modules.CallsTest

open Compiler
open Compiler.CompilationModel

private def contains (haystack needle : String) : Bool :=
  let h := haystack.toList
  let n := needle.toList
  if n.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | c :: cs =>
          if (c :: cs).take n.length == n then true
          else go cs
    go h

/-- True when every check passed; otherwise traces the label of the first failing check, which
`#guard` alone would not show. -/
private def passes : Except String Unit → Bool
  | .ok _ => true
  | .error msg => dbgTrace msg fun _ => false

private def expectTrue (label : String) (ok : Bool) : Except String Unit := do
  if !ok then
    throw s!"✗ {label}"

private def selectorsFor (spec : CompilationModel) : List Nat :=
  List.range (spec.functions.filter (fun fn =>
    !fn.isInternal && fn.name != "fallback" && fn.name != "receive")).length

private def expectCompileErrorContains (label : String)
    (spec : CompilationModel) (needle : String) : Except String Unit := do
  match Compiler.CompilationModel.compile spec (selectorsFor spec) with
  | .ok _ => throw s!"✗ {label}: expected compile error containing '{needle}'"
  | .error err =>
      if !contains err needle then
        throw s!"✗ {label}: expected error containing '{needle}', got '{err}'"

private def expectCompileToYul (label : String) (spec : CompilationModel) :
    Except String String := do
  match Compiler.CompilationModel.compile spec (selectorsFor spec) with
  | .ok ir =>
      pure (Compiler.Yul.render (Compiler.emitYul ir))
  | .error err =>
      throw s!"✗ {label}: compile failed: {err}"

private def selfDelegateMulticallBytesSmokeSpec : CompilationModel := {
  name := "SelfDelegateMulticallBytesSmoke"
  fields := []
  «constructor» := none
  functions := [
    { name := "multicall"
      params := [
        { name := "calls", ty := ParamType.array ParamType.bytes }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Compiler.Modules.Calls.selfDelegateMulticallBytes "calls",
        Stmt.stop
      ]
    }
  ]
}

private def selfDelegateMulticallBytesBadAritySpec : CompilationModel := {
  name := "SelfDelegateMulticallBytesBadArity"
  fields := []
  «constructor» := none
  functions := [
    { name := "bad"
      params := [
        { name := "calls", ty := ParamType.array ParamType.bytes }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Stmt.ecm (Compiler.Modules.Calls.selfDelegateMulticallBytesModule "calls")
          [Expr.arrayLength "calls"],
        Stmt.stop
      ]
    }
  ]
}

private def selfDelegateMulticallBytesEmptyParamSpec : CompilationModel := {
  name := "SelfDelegateMulticallBytesEmptyParam"
  fields := []
  «constructor» := none
  functions := [
    { name := "bad"
      params := [
        { name := "calls", ty := ParamType.array ParamType.bytes }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Compiler.Modules.Calls.selfDelegateMulticallBytes "",
        Stmt.stop
      ]
    }
  ]
}

private def selfDelegateMulticallBytesViewRejectedSpec : CompilationModel := {
  name := "SelfDelegateMulticallBytesViewRejected"
  fields := []
  «constructor» := none
  functions := [
    { name := "multicall"
      params := [
        { name := "calls", ty := ParamType.array ParamType.bytes }
      ]
      returnType := none
      reentrancyTrusted := true
      isView := true
      body := [
        Compiler.Modules.Calls.selfDelegateMulticallBytes "calls",
        Stmt.stop
      ]
    }
  ]
}

private def dropAfterChars : List Char → List Char → Option (List Char)
  | hs, [] => some hs
  | [], _ :: _ => none
  | c :: cs, n =>
      if (c :: cs).take n.length == n then some ((c :: cs).drop n.length)
      else dropAfterChars cs n

private def appearsInOrderChars : List Char → List String → Bool
  | _, [] => true
  | hs, a :: rest =>
      match dropAfterChars hs a.toList with
      | some tail => appearsInOrderChars tail rest
      | none => false

private def appearsInOrder (haystack : String) (needles : List String) : Bool :=
  appearsInOrderChars haystack.toList needles

private def voidCallCodeCheckSmokeSpec : CompilationModel := {
  name := "VoidCallCodeCheckSmoke"
  fields := [{ name := "settled", ty := FieldType.uint256 }]
  «constructor» := none
  functions := [
    { name := "helperArg"
      isInternal := true
      isPure := true
      params := [{ name := "x", ty := ParamType.uint256 }]
      returnType := some FieldType.uint256
      body := [Stmt.return (Expr.add (Expr.param "x") (Expr.literal 1))]
    },
    { name := "bumpSettled"
      isInternal := true
      params := [{ name := "x", ty := ParamType.uint256 }]
      returnType := some FieldType.uint256
      body := [
        Stmt.setStorage "settled" (Expr.add (Expr.storage "settled") (Expr.param "x")),
        Stmt.return (Expr.storage "settled")
      ]
    },
    { name := "callVoid"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "x", ty := ParamType.uint256 }
      ]
      returnType := none
      reentrancyTrusted := true
      allowPostInteractionWrites := true
      body := [
        Compiler.Modules.Calls.noReturn
          (Expr.param "target") 0x98d078b4 [Expr.param "x"] false,
        Stmt.setStorage "settled" (Expr.literal 1),
        Stmt.stop
      ]
    },
    { name := "callVoidStatic"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "x", ty := ParamType.uint256 }
      ]
      returnType := none
      isView := true
      body := [
        Compiler.Modules.Calls.noReturn
          (Expr.param "target") 0x2c1c7731 [Expr.param "x"] true,
        Stmt.stop
      ]
    },
    { name := "callVoidWithHelperArg"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "x", ty := ParamType.uint256 }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Compiler.Modules.Calls.noReturn
          (Expr.param "target") 0x98d078b4
          [Expr.internalCall "helperArg" [Expr.param "x"]] false,
        Stmt.stop
      ]
    },
    { name := "callVoidStateReadBeforeMutatingHelper"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "x", ty := ParamType.uint256 }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Compiler.Modules.Calls.noReturn
          (Expr.param "target") 0x11223344
          [Expr.storage "settled",
           Expr.internalCall "bumpSettled" [Expr.param "x"],
           Expr.storage "settled"] false,
        Stmt.stop
      ]
    },
    { name := "abiVoid"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "payload", ty := ParamType.bytes }
      ]
      returnType := none
      reentrancyTrusted := true
      body := [
        Stmt.ecm
          (Compiler.Modules.Calls.abiCallModule
            0x629c55af [.bytesParam "payload"] (.words []) false)
          [Expr.param "target"],
        Stmt.stop
      ]
    },
    { name := "abiVoidStatic"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "payload", ty := ParamType.bytes }
      ]
      returnType := none
      isView := true
      body := [
        Stmt.ecm
          (Compiler.Modules.Calls.abiCallModule
            0x629c55af [.bytesParam "payload"] (.words []) true)
          [Expr.param "target"],
        Stmt.stop
      ]
    },
    { name := "abiWordReturn"
      params := [
        { name := "target", ty := ParamType.address },
        { name := "payload", ty := ParamType.bytes }
      ]
      returnType := some FieldType.uint256
      isView := true
      body := [
        Stmt.ecm
          (Compiler.Modules.Calls.abiCallModule
            0x12345678 [.bytesParam "payload"] (.words ["ret"]) true)
          [Expr.param "target"],
        Stmt.return (Expr.localVar "ret")
      ]
    }
  ]
}

private def callsChecks : Except String Unit := do
  let yul ←
    expectCompileToYul "self-delegate multicall bytes smoke spec" selfDelegateMulticallBytesSmokeSpec
  expectTrue "self-delegate multicall walks bytes[] calldata offsets"
    (contains yul "for {" &&
      contains yul "let __mc_i := 0" &&
      contains yul "lt(__mc_i, calls_length)" &&
      contains yul "let __mc_rel_offset := calldataload(add(calls_data_offset, mul(__mc_i, 32)))" &&
      contains yul "if lt(__mc_rel_offset, mul(calls_length, 32)) {" &&
      contains yul "if gt(__mc_rel_offset, sub(not(0), calls_data_offset)) {" &&
      contains yul "let __mc_head_offset := add(calls_data_offset, __mc_rel_offset)" &&
      contains yul "let __mc_data_size := calldataload(__mc_head_offset)" &&
      contains yul "let __mc_data_offset := add(__mc_head_offset, 32)")
  expectTrue "self-delegate multicall copies each bytes payload and delegatecalls address()"
    (contains yul "calldatacopy(__mc_ptr, __mc_data_offset, __mc_data_size)" &&
      contains yul "delegatecall(gas(), address(), __mc_ptr, __mc_data_size, 0, 0)")
  expectTrue "self-delegate multicall forwards revert returndata exactly"
    (contains yul "let __mc_rds := returndatasize()" &&
      contains yul "returndatacopy(0, 0, __mc_rds)" &&
      contains yul "revert(0, __mc_rds)")
  expectCompileErrorContains
    "self-delegate multicall ECM rejects invalid argument counts"
    selfDelegateMulticallBytesBadAritySpec
    "uses ECM 'selfDelegateMulticallBytes' with 1 arguments but it expects 0"
  expectCompileErrorContains
    "self-delegate multicall rejects empty parameter names"
    selfDelegateMulticallBytesEmptyParamSpec
    "selfDelegateMulticallBytes: arrayParam must be non-empty"
  expectCompileErrorContains
    "self-delegate multicall remains rejected from view functions"
    selfDelegateMulticallBytesViewRejectedSpec
    "function 'multicall' is marked view but writes state"
  let report := emitTrustReportJson [selfDelegateMulticallBytesSmokeSpec]
  expectTrue "self-delegate multicall trust report surfaces scoped multicall assumption without proxy boundary"
    (contains report "\"module\":\"selfDelegateMulticallBytes\"" &&
      contains report "\"assumption\":\"self_delegate_multicall_bytes_revert_bubbling\"" &&
      contains report "\"boundaryClass\":\"abiBoundary\"" &&
      contains report "\"notModeledProxyUpgradeability\":[]" &&
      ! (contains report "\"delegatecall\""))
  let thmAssumptions :=
    theoremAssumptionsFromUsedConstants
      ["Compiler.CompilationModel.DenoteExternalCalls.CallbackBounded",
       "Verity.ContractState.EVMHyp",
       "Verity.EVMHyp.msgSender_ne_zero"]
      "SelfDelegateMulticallBytesSmoke"
  let assumptionReport :=
    emitAssumptionReportJson
      [selfDelegateMulticallBytesSmokeSpec.withTheoremAssumptions "multicall" thmAssumptions]
  expectTrue "assumption report surfaces CallbackBounded and EVMHyp theorem assumptions (#2564)"
    (contains assumptionReport "\"name\":\"CallbackBounded\"" &&
      contains assumptionReport "\"assumption\":\"CallbackBounded\"" &&
      contains assumptionReport "\"boundaryClass\":\"callback\"" &&
      contains assumptionReport "\"name\":\"EVMHyp\"" &&
      contains assumptionReport "\"name\":\"msgSender_ne_zero\"" &&
      contains assumptionReport "\"assumption\":\"EVM facts assumed\"" &&
      contains assumptionReport "\"boundaryClass\":\"compilerIntrinsic\"")
  let voidYul ←
    expectCompileToYul "void call extcodesize check smoke spec (#3015)" voidCallCodeCheckSmokeSpec
  expectTrue "noReturnModule non-static checks extcodesize before encoding and calling (#3015)"
    (appearsInOrder voidYul [
      "let __ecnr_target := target",
      "if iszero(extcodesize(__ecnr_target)) {",
      "revert(0, 0)",
      "let __ecnr_ptr := mload(64)",
      "mstore(__ecnr_ptr, shl(224, 0x98d078b4))",
      "let __ecnr_success := call(gas(), __ecnr_target, 0, __ecnr_ptr, 36, 0, 0)"
    ])
  expectTrue "noReturnModule static checks extcodesize before encoding and staticcalling (#3015)"
    (appearsInOrder voidYul [
      "mstore(__ecnr_ptr, shl(224, 0x2c1c7731))",
      "let __ecnr_success := staticcall(gas(), __ecnr_target, __ecnr_ptr, 36, 0, 0)"
    ])
  expectTrue "noReturnModule hoists helper-call arguments before extcodesize check (#3015)"
    (appearsInOrder voidYul [
      "let __ecnr_arg0 := internal_helperArg(x)",
      "if iszero(extcodesize(__ecnr_target)) {",
      "mstore(add(__ecnr_ptr, 4), __ecnr_arg0)"
    ])
  expectTrue "noReturnModule hoists earlier state reads before mutating helper calls (#3015)"
    (appearsInOrder voidYul [
      "let __ecnr_arg0 := sload(0)",
      "let __ecnr_arg1 := internal_bumpSettled(x)",
      "if iszero(extcodesize(__ecnr_target)) {",
      "mstore(__ecnr_ptr, shl(224, 0x11223344))",
      "mstore(add(__ecnr_ptr, 4), __ecnr_arg0)",
      "mstore(add(__ecnr_ptr, 36), __ecnr_arg1)",
      "mstore(add(__ecnr_ptr, 68), sload(0))"
    ])
  let memGasYul ← match (Compiler.Modules.Calls.noReturnModule 0xaabbccdd 3 false).compile
      {}
      [Compiler.Yul.YulExpr.ident "target",
       Compiler.Yul.YulExpr.call "mload" [Compiler.Yul.YulExpr.call "mload" [Compiler.Yul.YulExpr.lit 64]],
       Compiler.Yul.YulExpr.call "keccak256" [Compiler.Yul.YulExpr.lit 0, Compiler.Yul.YulExpr.lit 32],
       Compiler.Yul.YulExpr.call "gas" []] with
    | .ok stmts => pure ("\n".intercalate (Compiler.Yul.ppStmts 0 stmts))
    | .error err => throw s!"noReturnModule mem/gas compile failed: {err}"
  expectTrue "noReturnModule hoists mload, keccak256, and gas before extcodesize (#3015)"
    (appearsInOrder memGasYul [
      "let __ecnr_target := target",
      "let __ecnr_arg0 := mload(mload(64))",
      "let __ecnr_arg1 := keccak256(0, 32)",
      "let __ecnr_arg2 := gas()",
      "if iszero(extcodesize(__ecnr_target)) {",
      "let __ecnr_ptr := mload(64)"
    ])
  expectTrue "abiCallModule empty-return checks extcodesize before encoding (call + staticcall, #3015)"
    (appearsInOrder voidYul [
      "let __abi_target := target",
      "if iszero(extcodesize(__abi_target)) {",
      "let __abi_ptr := mload(64)",
      "if iszero(call(gas(), __abi_target, 0, __abi_ptr, add(4, __abi_tail), 0, 0)) {",
      "if iszero(staticcall(gas(), __abi_target, __abi_ptr, add(4, __abi_tail), 0, 0)) {"
    ])
  expectTrue "abiCallModule non-empty return keeps returndatasize check without extcodesize"
    (contains voidYul "if lt(returndatasize(), 32) {" &&
      !(contains voidYul "if iszero(staticcall(gas(), __abi_target, __abi_ptr, add(4, __abi_tail), 0, 0)) {\n                returndatacopy(0, 0, returndatasize())\n                revert(0, returndatasize())\n            }\n        }\n        let ret := 0"))
  -- #3016: ReturnWordCheck compilation across withReturnModule, withReturnsModule, abiCallModule
  let renderModule (label : String) (m : Compiler.ECM.ExternalCallModule)
      (args : List Compiler.Yul.YulExpr) : Except String String :=
    match m.compile {} args with
    | .ok stmts => pure ("\n".intercalate (Compiler.Yul.ppStmts 0 stmts))
    | .error err => throw s!"{label} compile failed: {err}"
  let boolRetYul ← renderModule "withReturnModule bool"
    (Compiler.Modules.Calls.withReturnModule "ok" 0x11111111 0 false .bool)
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .bool reverts with empty data on gt(ok, 1) (#3016)"
    (appearsInOrder boolRetYul [
      "ok := mload(__ecwr_ptr)",
      "if gt(ok, 1) {",
      "revert(0, 0)"
    ])
  let addrRetYul ← renderModule "withReturnModule address"
    (Compiler.Modules.Calls.withReturnModule "a" 0x22222222 0 false (.uintBits 160))
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .uintBits 160 checks upper 96 bits zero (#3016)"
    (appearsInOrder addrRetYul [
      "a := mload(__ecwr_ptr)",
      "if iszero(eq(a, and(a, 0xffffffffffffffffffffffffffffffffffffffff))) {",
      "revert(0, 0)"
    ])
  let int8RetYul ← renderModule "withReturnModule int8"
    (Compiler.Modules.Calls.withReturnModule "v" 0x33333333 0 false (.intBits 8))
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .intBits 8 checks signextend(0, v) == v (#3016)"
    (appearsInOrder int8RetYul [
      "v := mload(__ecwr_ptr)",
      "if iszero(eq(v, signextend(0, v))) {",
      "revert(0, 0)"
    ])
  let bytes4RetYul ← renderModule "withReturnModule bytes4"
    (Compiler.Modules.Calls.withReturnModule "b" 0x44444444 0 false (.bytesLen 4))
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .bytesLen 4 checks trailing 28 bytes zero (#3016)"
    (appearsInOrder bytes4RetYul [
      "b := mload(__ecwr_ptr)",
      "if iszero(eq(b, and(b, 0xffffffff00000000000000000000000000000000000000000000000000000000))) {",
      "revert(0, 0)"
    ])
  let enumRetYul ← renderModule "withReturnModule enum"
    (Compiler.Modules.Calls.withReturnModule "st" 0x55555555 0 false (.enumMembers 3))
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .enumMembers 3 checks lt(st, 3) (#3016)"
    (appearsInOrder enumRetYul [
      "st := mload(__ecwr_ptr)",
      "if iszero(lt(st, 3)) {",
      "revert(0, 0)"
    ])
  let fullRetYul ← renderModule "withReturnModule uint256"
    (Compiler.Modules.Calls.withReturnModule "w" 0x66666666 0 false .none)
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnModule .none leaves full-width word unchecked (#3016)"
    (contains fullRetYul "w := mload(__ecwr_ptr)" &&
      !(contains fullRetYul "gt(w,") &&
      !(contains fullRetYul "signextend(") &&
      !(contains fullRetYul "and(w,"))
  let tupleRetYul ← renderModule "withReturnsModule tuple"
    (Compiler.Modules.Calls.withReturnsModule ["ok", "code", "who"] 0x77777777 0 false
      [.bool, .uintBits 8, .uintBits 160])
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "withReturnsModule validates every narrow tuple slot in order (#3016)"
    (appearsInOrder tupleRetYul [
      "ok := mload(add(__ecwrs_ptr, 0))",
      "if gt(ok, 1) {",
      "code := mload(add(__ecwrs_ptr, 32))",
      "if iszero(eq(code, and(code, 0xff))) {",
      "who := mload(add(__ecwrs_ptr, 64))",
      "if iszero(eq(who, and(who, 0xffffffffffffffffffffffffffffffffffffffff))) {"
    ])
  let abiWordRetYul ← renderModule "abiCallModule narrow words"
    (Compiler.Modules.Calls.abiCallModule 0x88888888 [.bytesParam "payload"] (.words ["ok", "who"]) true
      [.bool, .uintBits 160])
    [Compiler.Yul.YulExpr.ident "target"]
  expectTrue "abiCallModule .words validates narrow return words (#3016)"
    (appearsInOrder abiWordRetYul [
      "ok := mload(add(__abi_out, 0))",
      "if gt(ok, 1) {",
      "who := mload(add(__abi_out, 32))",
      "if iszero(eq(who, and(who, 0xffffffffffffffffffffffffffffffffffffffff))) {"
    ])
  match (Compiler.Modules.Calls.withReturnsModule ["a", "b"] 0x77777777 0 false [.bool]).compile
      {} [Compiler.Yul.YulExpr.ident "target"] with
  | .ok _ => throw "withReturnsModule should reject mismatched returnChecks length"
  | .error err =>
      expectTrue "withReturnsModule rejects mismatched returnChecks length"
        (contains err "expected 2 return checks, got 1")

#guard passes callsChecks

end Compiler.Modules.CallsTest
