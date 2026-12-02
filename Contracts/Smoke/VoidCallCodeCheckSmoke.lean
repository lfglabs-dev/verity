import Contracts.Common
import Compiler.CheckContract

/-!
# Void typed-interface calls revert on code-less targets (#3015)

Statement-position void typed-interface calls (`noReturnModule` for static-word
signatures and `abiCallModule` with `.words []` for `Bytes`-bearing signatures,
both `call` and `view` `staticcall`) check `iszero(extcodesize(target))` and
revert with empty data before the call, matching `solc` 0.8. On-chain parity
against `solc` across EOAs, undeployed addresses, recording adapters, reverting
adapters, and fuzzed targets is checked in `test/VoidCallCodeCheckSmoke.t.sol`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract VoidCallCodeCheckSmoke where
  storage
    settled : Uint256 := slot 0
    lastValue : Uint256 := slot 1

  interfaces
    interface IVoidAdapter where
      function notify(Address, Uint256)
      function check(Address, Uint256) view
      function notifyBytes(Uint256, Bytes)
      function checkBytes(Uint256, Bytes) view
    end

  function reentrancy_trusted allow_post_interaction_writes settleAfterNotify
      (adapter : IVoidAdapter, account : Address, amount : Uint256) : Unit := do
    adapter.notify account amount
    setStorage settled 1
    setStorage lastValue amount

  function reentrancy_trusted allow_post_interaction_writes settleAfterCheck
      (adapter : IVoidAdapter, account : Address, amount : Uint256) : Unit := do
    adapter.check account amount
    setStorage settled 2
    setStorage lastValue amount

  function view probeCheckView
      (adapter : IVoidAdapter, account : Address, amount : Uint256) : Uint256 := do
    adapter.check account amount
    let s ← getStorage settled
    return (add s amount)

  function reentrancy_trusted allow_post_interaction_writes settleAfterNotifyBytes
      (adapter : IVoidAdapter, tag : Uint256, payload : Bytes) : Unit := do
    adapter.notifyBytes tag payload
    setStorage settled 3
    setStorage lastValue tag

  function reentrancy_trusted allow_post_interaction_writes settleAfterCheckBytes
      (adapter : IVoidAdapter, tag : Uint256, payload : Bytes) : Unit := do
    adapter.checkBytes tag payload
    setStorage settled 4
    setStorage lastValue tag

  function view probeCheckBytesView
      (adapter : IVoidAdapter, tag : Uint256, payload : Bytes) : Uint256 := do
    adapter.checkBytes tag payload
    let s ← getStorage settled
    return (add s tag)

  function view getSettled () : Uint256 := do
    let s ← getStorage settled
    return s

  function view getLastValue () : Uint256 := do
    let v ← getStorage lastValue
    return v

#check_contract VoidCallCodeCheckSmoke

theorem settleAfterNotify_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter account : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.settleAfterNotify ctx adapter account amount).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.settleAfterNotify, Contract.run, Bind.bind, Verity.bind, hcode]

theorem settleAfterCheck_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter account : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.settleAfterCheck ctx adapter account amount).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.settleAfterCheck, Contract.run, Bind.bind, Verity.bind, hcode]

theorem probeCheckView_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter account : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.probeCheckView ctx adapter account amount).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.probeCheckView, Contract.run, Bind.bind, Verity.bind, hcode]

theorem settleAfterNotifyBytes_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter : Address) (tag : Uint256) (payload : ByteArray)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.settleAfterNotifyBytes ctx adapter tag payload).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.settleAfterNotifyBytes, Contract.run, Bind.bind, Verity.bind, hcode]

theorem settleAfterCheckBytes_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter : Address) (tag : Uint256) (payload : ByteArray)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.settleAfterCheckBytes ctx adapter tag payload).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.settleAfterCheckBytes, Contract.run, Bind.bind, Verity.bind, hcode]

theorem probeCheckBytesView_reverts_of_no_code
    (ctx : ExecutableCallContext) (adapter : Address) (tag : Uint256) (payload : ByteArray)
    (s : ContractState) (hcode : s.codeSize adapter.toNat = 0) :
    (VoidCallCodeCheckSmoke.probeCheckBytesView ctx adapter tag payload).run s =
      .revert .empty s := by
  simp [VoidCallCodeCheckSmoke.probeCheckBytesView, Contract.run, Bind.bind, Verity.bind, hcode]

private def codedAdapterState : ContractState :=
  { Verity.defaultState with codeSize := fun raw => if raw = 0xada0 then 1 else 0 }

#guard
  match (VoidCallCodeCheckSmoke.settleAfterNotify .stub (Verity.wordToAddress 0xada0)
      (Verity.wordToAddress 0xbb) 42).run Verity.defaultState with
  | .revert payload s => payload.encode == [] && s.readSlot 0 == 0 && s.calls.isEmpty
  | .success _ _ => false

#guard
  match (VoidCallCodeCheckSmoke.settleAfterNotify .stub (Verity.wordToAddress 0xada0)
      (Verity.wordToAddress 0xbb) 42).run codedAdapterState with
  | .success () s => s.readSlot 0 == 1 && s.readSlot 1 == 42 && s.calls.length == 1
  | .revert _ _ => false

#guard
  match (VoidCallCodeCheckSmoke.probeCheckView .stub (Verity.wordToAddress 0xada0)
      (Verity.wordToAddress 0xbb) 42).run codedAdapterState with
  | .success v s => v == 42 && s.calls.map (·.kind) == [.staticcall]
  | .revert _ _ => false

end Contracts.Smoke
