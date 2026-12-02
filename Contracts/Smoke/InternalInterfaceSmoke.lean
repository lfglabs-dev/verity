import Contracts.Common

set_option linter.unusedVariables false

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract InternalHelperSmoke where
  storage

  function internal bump (x : Uint256) : Uint256 := do
    return (add x 1)

example :
    (InternalHelperSmoke.spec.functions).any (fun fn =>
      fn.name == "bump" && !fn.isInternal) = false := by
  decide

example :
    (InternalHelperSmoke.spec.functions).any (fun fn =>
      fn.name == "internal_bump" && fn.isInternal) = true := by
  decide

verity_contract TypedInterfaceCallSmoke where
  storage

  interfaces
    interface IERC20 where
      function balanceOf(Address) view returns (Uint256)
      function transfer(Address, Uint256) returns (Bool)
    end

  function readBalance (token : IERC20, owner : Address) : Uint256 := do
    let bal ← token.balanceOf owner
    return bal

  function readBalanceViaAlias (token : IERC20, owner : Address) : Uint256 := do
    let t := token
    let bal ← t.balanceOf owner
    return bal

  function reentrancy_trusted transferToken (token : IERC20, recipient : Address, amount : Uint256) : Bool := do
    let ok ← token.transfer recipient amount
    return ok

  function reentrancy_trusted transferTokenDiscard (token : IERC20, recipient : Address, amount : Uint256) : Unit := do
    let _ ← token.transfer recipient amount

example :
    (TypedInterfaceCallSmoke.spec.externals).any (fun ext =>
      ext.name == "IERC20.balanceOf") = true := by
  decide

example :
    (TypedInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "readBalance" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
              mod.name == "oracleSummary" &&
                mod.numArgs == 2 &&
                mod.resultVars == ["bal"] &&
                mod.summaryName == "IERC20.balanceOf" &&
                mod.summarySelector == some 0x70a08231 &&
                mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall &&
                mod.axioms == ["oracle_summary:IERC20.balanceOf"] &&
                mod.readsState &&
                !mod.writesState &&
                args.length == 2
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "readBalanceViaAlias" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
              mod.name == "oracleSummary" &&
                mod.numArgs == 2 &&
                mod.resultVars == ["bal"] &&
                mod.summaryName == "IERC20.balanceOf" &&
                mod.summarySelector == some 0x70a08231 &&
                mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall &&
                mod.axioms == ["oracle_summary:IERC20.balanceOf"] &&
                mod.readsState &&
                !mod.writesState &&
                args.length == 2
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "transferToken" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
                mod.name == "externalCallWithReturn" &&
                mod.numArgs == 3 &&
                mod.resultVars == ["ok"] &&
                mod.readsState &&
                mod.writesState &&
                args.length == 3
          | _ => false)) = true := by
  decide

verity_contract TypedInterfaceNestedFixedReturnSmoke where
  storage

  interfaces
    interface IPool where
      function fetch() returns (Tuple [FixedArray Uint256 2, Uint256])
      function submitFixed(FixedArray Uint256 2) returns (Uint256)
    end

  function fetchNested (pool : IPool) : Tuple [FixedArray Uint256 2, Uint256] := do
    let result ← pool.fetch
    return result

  function submitFixed (pool : IPool, values : FixedArray Uint256 2) : Uint256 := do
    let result ← pool.submitFixed values
    return result

private def nestedFixedResultAdversary :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ state => state
  result := fun _ _ => .success [7, 9, 11]
  gasUsed := fun _ _ => 0

private def fixedArgumentAdversary :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ state => state
  result := fun site _ => .success [site.calldata.getLast?.getD 0]
  gasUsed := fun _ _ => 0

example :
    ((TypedInterfaceNestedFixedReturnSmoke.fetchNested nestedFixedResultAdversary 1).run
      defaultState).getValue? = some (#[7, 9], 11) := by
  native_decide

example :
    ((TypedInterfaceNestedFixedReturnSmoke.submitFixed fixedArgumentAdversary 1 #[7, 9]).run
      defaultState).getValue? = some 9 := by
  native_decide

verity_contract OracleSummarySmoke where
  storage
    lastPrice : Uint256 := slot 0

  interfaces
    interface IOracle where
      function price() view returns (Uint256)
    end

  function allow_post_interaction_writes snapshotPrice (oracle : IOracle) : Uint256 := do
    let price ← oracle.price
    setStorage lastPrice price
    return price

def oracleReadUsesSummary : Bool :=
  (OracleSummarySmoke.spec.functions).any (fun fn =>
    fn.name == "snapshotPrice" &&
      fn.body.any (fun stmt =>
        match stmt with
        | Compiler.CompilationModel.Stmt.ecm mod args =>
            mod.name == "oracleSummary" &&
              mod.numArgs == 1 &&
              mod.resultVars == ["price"] &&
              mod.summaryName == "IOracle.price" &&
              mod.summarySelector == some 0xa035b1fe &&
              mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall &&
              mod.axioms == ["oracle_summary:IOracle.price"] &&
              !mod.axioms.contains "oracle_read_uint256_interface" &&
              mod.readsState &&
              !mod.writesState &&
              args.length == 1
        | _ => false))

example : oracleReadUsesSummary = true := by
  decide

example :
    let result := (OracleSummarySmoke.snapshotPrice .stub (23 : Address)).run defaultState
    result.getState.calls.map (·.kind) = [.staticcall] ∧
      result.getState.calls.map (·.target) = [23] := by
  decide

-- Void (no-`returns`) interface methods lower to the no-output `externalCallNoReturn` ECM:
-- a selector+args `call(...)` / `staticcall(...)` that reverts with empty data before the call
-- when `iszero(extcodesize(target))` (#3015), bubbles failure returndata, and performs no
-- `returndatasize` check or return decode on success. This is what real void callees (e.g. Aave V3
-- `supply`/`borrow`, ERC20 `approve` in OZ's no-return variant) need; the strict
-- `externalCallWithReturn` ECM would otherwise revert after the callee already ran. The selector is
-- computed from the params only, so a void method's canonical signature matches its non-void
-- counterpart exactly.
verity_contract VoidInterfaceCallSmoke where
  storage

  interfaces
    interface IPool where
      function supply(Address, Uint256, Address, Uint16)
      function balanceOf(Address) view returns (Uint256)
    end

  -- statement-position call to a void method → no-output ECM
  function doSupply (pool : IPool, asset : Address, amount : Uint256, onBehalfOf : Address) : Unit := do
    pool.supply asset amount onBehalfOf 0

  -- a non-void view method on the same interface still binds its single ABI-word result.
  function readBal (pool : IPool, owner : Address) : Uint256 := do
    let bal ← pool.balanceOf owner
    return bal

-- the void method is recorded as an external with no return type
example :
    (VoidInterfaceCallSmoke.spec.externals).any (fun ext =>
      ext.name == "IPool.supply" && ext.returns.isEmpty && ext.returnType.isNone) = true := by
  decide

-- `supply` lowers to the void ECM: `externalCallNoReturn`, no result vars, writes state,
-- 5 args (pool + asset, amount, onBehalfOf, referralCode).
example :
    (VoidInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "doSupply" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
              mod.name == "externalCallNoReturn" &&
                mod.numArgs == 5 &&
                mod.resultVars == [] &&
                mod.writesState &&
                args.length == 5
          | _ => false)) = true := by
  decide

-- the non-void view method on the same interface lowers through an oracle
-- summary and binds its single ABI-word result.
example :
    (VoidInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "readBal" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
                mod.name == "oracleSummary" &&
                mod.resultVars == ["bal"] &&
                mod.summaryName == "IPool.balanceOf" &&
                mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall &&
                args.length == 2
          | _ => false)) = true := by
  decide

verity_contract VoidViewInterfaceCallSmoke where
  storage

  interfaces
    interface IHook where
      function ping(Address) view
    end

  function pingHook (hook : IHook, account : Address) : Unit := do
    hook.ping account

example :
    (VoidViewInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "pingHook" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
              mod.name == "externalCallNoReturn" &&
                mod.numArgs == 2 &&
                mod.resultVars == [] &&
                mod.readsState &&
                !mod.writesState &&
                args.length == 2
          | _ => false)) = true := by
  decide

/--
error: interface call returns Verity.Macro.ValueType.uint256; bind it with `let ... ← ...`
-/
#guard_msgs in
verity_contract VoidCallBindNonVoidAsStmtRejected where
  storage

  interfaces
    interface IPool where
      function balanceOf(Address) view returns (Uint256)
    end

  function bad (pool : IPool, owner : Address) : Unit := do
    pool.balanceOf owner

/--
error: interface call 'b' binds a void method; call it as a statement, not `let ... ←`
-/
#guard_msgs in
verity_contract VoidCallLetBindVoidRejected where
  storage

  interfaces
    interface IPool where
      function supply(Address, Uint256, Address, Uint16)
    end

  function bad (pool : IPool, asset : Address, amount : Uint256, onBehalfOf : Address) : Unit := do
    let b ← pool.supply asset amount onBehalfOf 0
    pure ()

-- A `Bytes` parameter forwarded to a typed interface call is ABI-encoded with its tail
-- (`Compiler.Modules.Calls.abiCallModule`, test/InterfaceBytesCallSmoke.t.sol).
#guard_msgs in
verity_contract VoidCallBytesParamAccepted where
  storage

  interfaces
    interface IPool where
      function submit(Bytes)
    end

  function reentrancy_trusted good (pool : IPool, payload : Bytes) : Unit := do
    pool.submit payload

#guard_msgs in
verity_contract ReturnCallBytesParamAccepted where
  storage

  interfaces
    interface IPool where
      function submit(Bytes) returns (Uint256)
    end

  function reentrancy_trusted good (pool : IPool, payload : Bytes) : Uint256 := do
    let result ← pool.submit payload
    return result

/--
error: typed interface call 'IPool.submit' takes Bytes or returns (Bool, Bytes), so its parameters must be single-word values or Bytes; argument 2 has Verity.Macro.ValueType.tuple [Verity.Macro.ValueType.uint256, Verity.Macro.ValueType.uint256]. Other dynamic and composite ABI parameters require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract BytesWithCompositeParamRejected where
  storage

  interfaces
    interface IPool where
      function submit(Bytes, Tuple [Uint256, Uint256])
    end

  function bad (pool : IPool, payload : Bytes, pair : Tuple [Uint256, Uint256]) : Unit := do
    pool.submit payload pair

/--
error: typed interface call 'IPool.submit' takes a Bytes argument, which must be a Bytes parameter of this function, `emptyBytes` or `abiEncodeCall <selector> [items]`
-/
#guard_msgs in
verity_contract BytesArgNotParamRejected where
  storage

  interfaces
    interface IPool where
      function submit(Bytes)
      function fetch() returns (Tuple [Bool, Bytes])
    end

  function bad (pool : IPool) : Unit := do
    let (_, data) ← pool.fetch
    pool.submit data

/--
error: abiEncodeCall items must be single-word values, Bytes parameters or emptyBytes, got Verity.Macro.ValueType.array (Verity.Macro.ValueType.uint256)
-/
#guard_msgs in
verity_contract AbiEncodeCallArrayItemRejected where
  storage

  interfaces
    interface IPool where
      function submit(Bytes)
    end

  function bad (pool : IPool, xs : Array Uint256) : Unit := do
    pool.submit (abiEncodeCall 0x12345678 [xs])

/--
error: abiEncodeCall builds a Bytes argument of a typed interface call and is supported only there
-/
#guard_msgs in
verity_contract AbiEncodeCallOutsideCallRejected where
  storage

  function bad (x : Uint256) : Uint256 := do
    let payload := abiEncodeCall 0x12345678 [x]
    return x

/--
error: abiEncodeCall selector constant 'SEL' must be a numeric literal
-/
#guard_msgs in
verity_contract AbiEncodeCallComputedSelectorRejected where
  storage

  constants
    SEL : Uint256 := (add 1 2)

  interfaces
    interface IPool where
      function submit(Bytes)
    end

  function bad (pool : IPool, x : Uint256) : Unit := do
    pool.submit (abiEncodeCall SEL [x])

/--
error: bytesWord index must be a numeric literal
-/
#guard_msgs in
verity_contract BytesWordVariableIndexRejected where
  storage

  interfaces
    interface IPool where
      function fetch() returns (Bool, Bytes)
    end

  function bad (pool : IPool, k : Uint256) : Uint256 := do
    let (_, data) ← pool.fetch
    return bytesWord data k

/--
error: typed interface call 'IPool.submit' currently supports only static (single-word or composite) parameters; argument 1 has Verity.Macro.ValueType.string. Dynamic and composite ABI parameters require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract ReturnCallStringParamRejected where
  storage

  interfaces
    interface IPool where
      function submit(String) returns (Uint256)
    end

  function bad (pool : IPool, message : String) : Uint256 := do
    let result ← pool.submit message
    return result

/--
error: typed interface call 'IPool.submit' currently supports only static (single-word or composite) parameters; argument 1 has Verity.Macro.ValueType.array (Verity.Macro.ValueType.uint256). Dynamic and composite ABI parameters require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract ReturnCallArrayParamRejected where
  storage

  interfaces
    interface IPool where
      function submit(Array Uint256) returns (Uint256)
    end

  function bad (pool : IPool, amounts : Array Uint256) : Uint256 := do
    let result ← pool.submit amounts
    return result

-- Static composite (tuple) typed-interface parameters are supported since the
-- #1962 typed-interface ABI param guard widened the static fragment. A tuple passed
-- whole is ABI-encoded inline as its component words.
verity_contract ReturnCallTupleParamSmoke where
  storage

  interfaces
    interface IPool where
      function submit(Tuple [Uint256, Address]) returns (Uint256)
    end

  function reentrancy_trusted bad (pool : IPool, item : Tuple [Uint256, Address]) : Uint256 := do
    let result ← pool.submit item
    return result

-- Static nested-struct typed-interface parameters are supported since the
-- #1962 typed-interface ABI param guard widened the static fragment.
verity_contract ReturnCallNestedStructParamSmoke where
  storage

  struct Inner where
    amount : Uint256

  struct Outer where
    inner : Inner,
    owner : Address

  interfaces
    interface IPool where
      function submit(Outer) returns (Uint256)
    end

  function reentrancy_trusted bad (pool : IPool, item : Outer) : Uint256 := do
    let result ← pool.submit item
    return result

/- A view method with a static composite return is accepted by the interface
   declaration checks, but must not lower through the single-word oracle
   summary. -/

/--
error: typed interface view call 'IPool.fetch' can use the oracle summary only for one static ABI word; return has 2 static ABI words (Verity.Macro.ValueType.tuple [Verity.Macro.ValueType.uint256, Verity.Macro.ValueType.address]). ABI-frame typed-interface view returns are not implemented yet (#1982).
-/
#guard_msgs in
verity_contract ViewStaticCompositeReturnRejected where
  storage

  interfaces
    interface IPool where
      function fetch() view returns (Tuple [Uint256, Address])
    end

  function bad (pool : IPool) : Tuple [Uint256, Address] := do
    let result ← pool.fetch
    return result

/--
error: typed interface call 'IPool.submit' currently supports only static (single-word or composite) parameters; argument 1 has Verity.Macro.ValueType.string. Dynamic and composite ABI parameters require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract VoidCallStringParamRejected where
  storage

  interfaces
    interface IPool where
      function submit(String)
    end

  function bad (pool : IPool, message : String) : Unit := do
    pool.submit message

example :
    (TypedInterfaceCallSmoke.spec.functions).any (fun fn =>
      fn.name == "transferTokenDiscard" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod args =>
                mod.name == "externalCallWithReturn" &&
                mod.numArgs == 3 &&
                mod.resultVars == ["discard"] &&
                mod.readsState &&
                mod.writesState &&
                args.length == 3
          | _ => false)) = true := by
  decide

verity_contract TypedInterfaceSafeERC20Smoke where
  storage

  interfaces
    interface IERC20 where
      function transfer(Address, Uint256) returns (Bool)
      function transferFrom(Address, Address, Uint256) returns (Bool)
      function approve(Address, Uint256) returns (Bool)
    end

  function pushTokens (token : IERC20, toAddr : Address, amount : Uint256) : Unit := do
    safeTransfer token toAddr amount

  function pullTokens (token : IERC20, fromAddr : Address, toAddr : Address, amount : Uint256) : Unit := do
    safeTransferFrom token fromAddr toAddr amount

  function approveTokens (token : IERC20, spender : Address, amount : Uint256) : Unit := do
    safeApprove token spender amount

  function pushTokensLegacy (token : IERC20, toAddr : Address, amount : Uint256) : Unit := do
    legacyStringSafeTransfer token toAddr amount

  function pullTokensLegacy (token : IERC20, fromAddr : Address, toAddr : Address, amount : Uint256) : Unit := do
    legacyStringSafeTransferFrom token fromAddr toAddr amount

example :
    (TypedInterfaceSafeERC20Smoke.spec.functions).any (fun fn =>
      fn.name == "pushTokens" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod
              [Compiler.CompilationModel.Expr.param "token",
               Compiler.CompilationModel.Expr.param "toAddr",
               Compiler.CompilationModel.Expr.param "amount"] =>
              mod.name == "safeTransfer" &&
                mod.axioms == ["erc20_transfer_interface"] &&
                mod.resultVars == [] &&
                mod.writesState
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceSafeERC20Smoke.spec.functions).any (fun fn =>
      fn.name == "pullTokens" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod
              [Compiler.CompilationModel.Expr.param "token",
               Compiler.CompilationModel.Expr.param "fromAddr",
               Compiler.CompilationModel.Expr.param "toAddr",
               Compiler.CompilationModel.Expr.param "amount"] =>
              mod.name == "safeTransferFrom" &&
                mod.axioms == ["erc20_transferFrom_interface"] &&
                mod.resultVars == [] &&
                mod.writesState
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceSafeERC20Smoke.spec.functions).any (fun fn =>
      fn.name == "approveTokens" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod
              [Compiler.CompilationModel.Expr.param "token",
               Compiler.CompilationModel.Expr.param "spender",
               Compiler.CompilationModel.Expr.param "amount"] =>
              mod.name == "safeApprove" &&
                mod.axioms == ["erc20_approve_interface"] &&
                mod.resultVars == [] &&
                mod.writesState
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceSafeERC20Smoke.spec.functions).any (fun fn =>
      fn.name == "pushTokensLegacy" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod
              [Compiler.CompilationModel.Expr.param "token",
               Compiler.CompilationModel.Expr.param "toAddr",
               Compiler.CompilationModel.Expr.param "amount"] =>
              mod.name == "legacyStringSafeTransfer" &&
                mod.axioms == ["erc20_legacy_string_safe_transfer_interface"] &&
                mod.resultVars == [] &&
                mod.writesState
          | _ => false)) = true := by
  decide

example :
    (TypedInterfaceSafeERC20Smoke.spec.functions).any (fun fn =>
      fn.name == "pullTokensLegacy" &&
        fn.body.any (fun stmt =>
          match stmt with
          | Compiler.CompilationModel.Stmt.ecm mod
              [Compiler.CompilationModel.Expr.param "token",
               Compiler.CompilationModel.Expr.param "fromAddr",
               Compiler.CompilationModel.Expr.param "toAddr",
               Compiler.CompilationModel.Expr.param "amount"] =>
              mod.name == "legacyStringSafeTransferFrom" &&
                mod.axioms == ["erc20_legacy_string_safe_transferFrom_interface"] &&
                mod.resultVars == [] &&
                mod.writesState
          | _ => false)) = true := by
  decide

/--
error: interface name 'Clash' conflicts with an existing type name
-/
#guard_msgs in
verity_contract InterfaceTypeNameClashRejected where
  types
    Clash : Uint256

  storage

  interfaces
    interface Clash where
      function read() view returns (Uint256)
    end

  function noop (_item : Clash) : Unit := do
    pure ()

/- Regression for the Bugbot review on PR #1971 + #1982 progress:
   typed-interface externals still reject true dynamic return shapes
   (bytes, dynamic arrays) at declaration time. Static composites are
   now accepted on the return side as a step toward full ABI-frame
   typed-interface lowering. -/

/--
error: typed interface call 'IPool.fetch' currently supports only static (single-word or composite) returns; return 1 has Verity.Macro.ValueType.bytes. Dynamic and composite ABI returns require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract TypedInterfaceBytesReturnRejected where
  storage

  interfaces
    interface IPool where
      function fetch() returns (Bytes)
    end

  function bad (pool : IPool) : Unit := do
    let _payload ← pool.fetch
    pure ()

/--
error: typed interface call 'IPool.fetch' currently supports only static (single-word or composite) returns; return 1 has Verity.Macro.ValueType.array (Verity.Macro.ValueType.uint256). Dynamic and composite ABI returns require ABI-frame typed-interface lowering, which is not implemented yet (#1982).
-/
#guard_msgs in
verity_contract TypedInterfaceArrayReturnRejected where
  storage

  interfaces
    interface IPool where
      function fetch() returns (Array Uint256)
    end

  function bad (pool : IPool) : Unit := do
    let _payload ← pool.fetch
    pure ()

end Contracts.Smoke
