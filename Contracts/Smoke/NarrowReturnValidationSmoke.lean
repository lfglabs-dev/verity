import Contracts.Common
import Compiler.CheckContract

/-!
# Narrow typed-interface return-word validation (#3016)

Typed-interface calls returning narrow static ABI types (`Bool`, `Address`,
`Uint8`, `Uint16`, `Uint128`, `Int8`, `Int128`, `Bytes4`, `Bytes16`, `enum` (`Phase`),
narrow `newtype`, and tuples / ABI-frame `Bytes`-argument calls with narrow
return leaves, including discarded `_` tuple slots) revert with empty data
(`revert(0, 0)`) when any raw 32-byte return word differs from its canonical
`solc` 0.8 ABI coder v2 encoding, before any post-call storage write commits.
Full-width `Uint256`, `Int256`, and `Bytes32` return words remain unchanged.
On-chain parity and fuzz tests against `solc` 0.8 are in
`test/NarrowReturnValidationSmoke.t.sol`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract NarrowReturnValidationSmoke where
  types
    MyU8 : Uint8
    MyAddr : Address

  enums
    enum Phase { Idle, Live, Done }

  storage
    settled : Uint256 := slot 0
    lastWord : Uint256 := slot 1

  interfaces
    interface INarrowCallee where
      function retBool() returns (Bool)
      function retBoolView() view returns (Bool)
      function retAddr() returns (Address)
      function retU8() returns (Uint8)
      function retU16() returns (Uint16)
      function retU128() returns (Uint128)
      function retI8() returns (Int8)
      function retI128() returns (Int128)
      function retB4() returns (Bytes4)
      function retB16() returns (Bytes16)
      function retNewtypeU8() returns (MyU8)
      function retNewtypeAddr() returns (MyAddr)
      function retUint256() returns (Uint256)
      function retBytes32() returns (Bytes32)
      function retTuple() returns (Bool, Uint8, Address)
      function retTupleView() view returns (Bool, Uint8, Address)
      function retTupleDiscard() returns (Bool, Uint256)
      function retBoolWithBytes(Bytes) returns (Bool)
      function retTupleWithBytes(Bytes) view returns (Bool, Address)
      function retEnum() returns (Phase)
      function retEnumView() view returns (Phase)
    end

  function reentrancy_trusted allow_post_interaction_writes callBool
      (callee : INarrowCallee) : Bool := do
    let ok ← callee.retBool
    if ok then
      setStorage settled 1
    else
      setStorage settled 2
    return ok

  function view callBoolView (callee : INarrowCallee) : Bool := do
    let ok ← callee.retBoolView
    return ok

  function reentrancy_trusted allow_post_interaction_writes callAddr
      (callee : INarrowCallee) : Address := do
    let a ← callee.retAddr
    setStorage settled 3
    setStorage lastWord (addressToWord a)
    return a

  function reentrancy_trusted allow_post_interaction_writes callU8
      (callee : INarrowCallee) : Uint8 := do
    let v ← callee.retU8
    setStorage settled 4
    setStorage lastWord v
    return v

  function reentrancy_trusted allow_post_interaction_writes callU16
      (callee : INarrowCallee) : Uint16 := do
    let v ← callee.retU16
    setStorage settled 5
    return v

  function reentrancy_trusted allow_post_interaction_writes callU128
      (callee : INarrowCallee) : Uint128 := do
    let v ← callee.retU128
    setStorage settled 6
    return v

  function reentrancy_trusted allow_post_interaction_writes callI8
      (callee : INarrowCallee) : Int8 := do
    let v ← callee.retI8
    setStorage settled 7
    return v

  function reentrancy_trusted allow_post_interaction_writes callI128
      (callee : INarrowCallee) : Int128 := do
    let v ← callee.retI128
    setStorage settled 8
    return v

  function reentrancy_trusted allow_post_interaction_writes callB4
      (callee : INarrowCallee) : Bytes4 := do
    let v ← callee.retB4
    setStorage settled 9
    return v

  function reentrancy_trusted allow_post_interaction_writes callB16
      (callee : INarrowCallee) : Bytes16 := do
    let v ← callee.retB16
    setStorage settled 10
    return v

  function reentrancy_trusted allow_post_interaction_writes callNewtypeU8
      (callee : INarrowCallee) : MyU8 := do
    let v ← callee.retNewtypeU8
    setStorage settled 12
    return v

  function reentrancy_trusted allow_post_interaction_writes callNewtypeAddr
      (callee : INarrowCallee) : Address := do
    let v ← callee.retNewtypeAddr
    setStorage settled 13
    return v

  function reentrancy_trusted allow_post_interaction_writes callUint256
      (callee : INarrowCallee) : Uint256 := do
    let v ← callee.retUint256
    setStorage settled 14
    setStorage lastWord v
    return v

  function reentrancy_trusted allow_post_interaction_writes callBytes32
      (callee : INarrowCallee) : Bytes32 := do
    let v ← callee.retBytes32
    setStorage settled 15
    return v

  function reentrancy_trusted allow_post_interaction_writes callTuple
      (callee : INarrowCallee) : Tuple [Bool, Uint8, Address] := do
    let (ok, code, who) ← callee.retTuple
    setStorage settled 16
    setStorage lastWord code
    return (ok, code, who)

  function view callTupleView
      (callee : INarrowCallee) : Tuple [Bool, Uint8, Address] := do
    let (ok, code, who) ← callee.retTupleView
    return (ok, code, who)

  function reentrancy_trusted allow_post_interaction_writes callTupleDiscard
      (callee : INarrowCallee) : Uint256 := do
    let (_, x) ← callee.retTupleDiscard
    setStorage settled 17
    setStorage lastWord x
    return x

  function reentrancy_trusted allow_post_interaction_writes callBoolWithBytes
      (callee : INarrowCallee, payload : Bytes) : Bool := do
    let ok ← callee.retBoolWithBytes payload
    setStorage settled 18
    return ok

  function view callTupleWithBytes
      (callee : INarrowCallee, payload : Bytes) : Tuple [Bool, Address] := do
    let (ok, who) ← callee.retTupleWithBytes payload
    return (ok, who)

  function reentrancy_trusted allow_post_interaction_writes callEnum
      (callee : INarrowCallee) : Phase := do
    let v ← callee.retEnum
    setStorage settled 19
    setStorage lastWord (toUint256 v)
    return v

  function view callEnumView (callee : INarrowCallee) : Phase := do
    let v ← callee.retEnumView
    return v

  function view getSettled () : Uint256 := do
    let s ← getStorage settled
    return s

  function view getLastWord () : Uint256 := do
    let v ← getStorage lastWord
    return v

#check_contract NarrowReturnValidationSmoke

private def fixedWordCtx (words : List Nat) : ExecutableCallContext :=
  ExecutableCallContext.ofAdversary {
    result := fun _ _ => .success words
    stateTransition := fun _ s => s
    gasUsed := fun _ _ => 0
  }

theorem callBool_reverts_of_dirty_word (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callBool (fixedWordCtx [2]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callBool, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS]

theorem callBoolView_reverts_of_dirty_word (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callBoolView (fixedWordCtx [2]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callBoolView, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalStaticCallContractWordsTo,
    commonExternalCall_apply, Core.Uint256.modulus, Core.UINT256_MODULUS]

theorem callAddr_reverts_of_dirty_upper_bits (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callAddr (fixedWordCtx [2 ^ 160]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callAddr, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS]

theorem callI8_reverts_of_dirty_sign_bits (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callI8 (fixedWordCtx [0x80]) callee).run s =
      .revert .empty s := by
  have hbad :
      ((Verity.Core.IntN.ofUint256 8 (Core.Uint256.ofNat 0x80)).toUint256 ==
        Core.Uint256.ofNat 0x80) = false := by decide
  simp [NarrowReturnValidationSmoke.callI8, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    hbad]

theorem callTuple_reverts_of_dirty_second_slot (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callTuple (fixedWordCtx [1, 256, 0x1234]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callTuple, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS]

theorem callBoolWithBytes_reverts_of_dirty_word (callee : Address) (payload : ByteArray)
    (s : ContractState) :
    (NarrowReturnValidationSmoke.callBoolWithBytes (fixedWordCtx [0xff]) callee payload).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callBoolWithBytes, fixedWordCtx,
    ExecutableCallContext.ofAdversary, Contract.run, Bind.bind, Verity.bind,
    externalCallAbiTo, commonExternalCall_apply, Core.Uint256.modulus, Core.UINT256_MODULUS]


theorem callEnum_reverts_of_out_of_range (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callEnum (fixedWordCtx [3]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callEnum, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS]

theorem callEnumView_reverts_of_out_of_range (callee : Address) (s : ContractState) :
    (NarrowReturnValidationSmoke.callEnumView (fixedWordCtx [3]) callee).run s =
      .revert .empty s := by
  simp [NarrowReturnValidationSmoke.callEnumView, fixedWordCtx,
    ExecutableCallContext.ofAdversary, Contract.run, Bind.bind, Verity.bind,
    externalStaticCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS]

/-! Canonical return words still succeed on the executable plane. -/

theorem callBool_succeeds_of_canonical_true (callee : Address) (s : ContractState) :
    ((NarrowReturnValidationSmoke.callBool (fixedWordCtx [1]) callee).run s).isSuccess =
      true := by
  have h10 : (1 : Core.Uint256) ≠ 0 := by decide
  simp [NarrowReturnValidationSmoke.callBool, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    ContractResult.isSuccess, Pure.pure, Verity.pure, setStorage, ExternalResult.fromWords, h10]

theorem callEnumView_succeeds_of_last_member (callee : Address) (s : ContractState) :
    ((NarrowReturnValidationSmoke.callEnumView (fixedWordCtx [2]) callee).run s).getValue? =
      some 2 := by
  simp [NarrowReturnValidationSmoke.callEnumView, fixedWordCtx,
    ExecutableCallContext.ofAdversary, Contract.run, Bind.bind, Verity.bind,
    externalStaticCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS, ContractResult.getValue?, Pure.pure,
    ExternalResult.fromWords]
  rfl

theorem callI8_succeeds_of_minus_one (callee : Address) (s : ContractState) :
    ((NarrowReturnValidationSmoke.callI8 (fixedWordCtx [2 ^ 256 - 1]) callee).run s).isSuccess =
      true := by
  have hok :
      (Verity.Core.IntN.ofUint256 8 (Core.Uint256.ofNat (2 ^ 256 - 1))).toUint256 =
        Core.Uint256.ofNat (2 ^ 256 - 1) := by decide
  simp only [Nat.reducePow, Nat.reduceSub] at hok
  simp [NarrowReturnValidationSmoke.callI8, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    hok, ContractResult.isSuccess, Pure.pure, Verity.pure, setStorage,
    ExternalResult.fromWords]

theorem callTuple_succeeds_of_canonical_words (callee : Address) (s : ContractState) :
    ((NarrowReturnValidationSmoke.callTuple (fixedWordCtx [1, 255, 0x1234]) callee).run
      s).isSuccess = true := by
  simp [NarrowReturnValidationSmoke.callTuple, fixedWordCtx, ExecutableCallContext.ofAdversary,
    Contract.run, Bind.bind, Verity.bind, externalCallContractWordsTo, commonExternalCall_apply,
    Core.Uint256.modulus, Core.UINT256_MODULUS, ContractResult.isSuccess, Pure.pure,
    Verity.pure, setStorage, ExternalResult.fromWords]

end Contracts.Smoke
