import Contracts.Common
import Compiler.CheckContract

namespace Contracts.Smoke

open Verity hiding pure bind
open Verity.EVM.Uint256

/-! Internal helpers that forward a `Bytes` parameter beside word arguments.

An internal helper with a `Bytes` parameter takes it as its two Yul words (data offset,
length), forwarded from a caller `Bytes` parameter. Its single-word parameters take any
expression, as for a helper without dynamic parameters: here an immutable interface
receiver, a local, a constant, and the caller's own parameters. The compiled calldata is
checked against Solidity's `abi.encodeCall` / `abi.encodeWithSelector` in
`test/InternalBytesHelperSmoke.t.sol`. -/
verity_contract InternalBytesHelperSmoke where
  storage

  constants
    fallbackKind : Uint8 := 5

  immutables
    venuesImm : Address := venuesArg
    safeImm : Address := safeArg

  interfaces
    interface IVenues where
      function counterparty(Uint8, Bytes) view returns (Address)
      function tokens(Uint8, Bytes) view returns (Tuple [Address, Address])
    end
    interface ISafe where
      function execTransactionFromModuleReturnData(Address, Uint256, Bytes, Uint8) returns (Tuple [Bool, Bytes])
    end

  constructor (venuesArg : Address, safeArg : Address) := do
    pure ()

  -- An interface receiver, a word, and a forwarded `Bytes`.
  function internal view venueCounterparty (v : IVenues, kind : Uint8, p : Bytes) :
      Address := do
    let cp ← v.counterparty kind p
    return cp

  function internal view venueTokens (v : IVenues, kind : Uint8, p : Bytes) :
      Tuple [Address, Address] := do
    let (tIn, tOut) ← v.tokens kind p
    return (tIn, tOut)

  -- `p` forwarded into a payload built in place; a failed inner call reverts with its data.
  function internal reentrancy_trusted venueSwapVia (safe : ISafe, venue : Address,
      kind : Uint8, p : Bytes, amt : Uint256) : Uint256 := do
    let (ok, ret) ← safe.execTransactionFromModuleReturnData venue 0
      (abiEncodeCall 0x8c973081 [kind, p, amt]) 0
    if !ok then
      revertBytes ret
    return bytesWord ret 0

  -- Immutable receivers, a constant, a local, and the entry's own `Bytes` parameter.
  -- (`allow_post_interaction_writes`: without it, the single-function CEI check reports a
  -- "state write after external call" for this sequence of helper calls, although the
  -- helpers write no storage.)
  function allow_post_interaction_writes reentrancy_trusted venueSwap (kind : Uint8, p : Bytes,
      amt : Uint256) : Tuple [Address, Address, Address, Uint256] := do
    let cp ← venueCounterparty venuesImm kind p
    let (tIn, tOut) ← venueTokens venuesImm fallbackKind p
    let val := add amt 1
    let out ← venueSwapVia safeImm venuesImm kind p val
    return (cp, tIn, tOut, out)

#check_contract InternalBytesHelperSmoke

/-! ### Executables: the journal carries the immutable targets and Solidity's calldata

Selectors from Foundry (`cast sig`): `counterparty(uint8,bytes)` is `0xbf27bce2`,
`tokens(uint8,bytes)` is `0xe094fa2a`, and
`execTransactionFromModuleReturnData(address,uint256,bytes,uint8)` is `0x5229073f`. -/

open Compiler.CompilationModel.DenoteExternalCalls (AdversaryModel)

private def venuesTarget : Nat := 0x7e
private def safeTarget : Nat := 0x5afe

/-- An adversary answering the safe with `abi.encode(flag, data)` and the venues with two
address words. -/
private def venueAdversary (flag : Bool) (data : List Nat) : AdversaryModel :=
  { AdversaryModel.stub with
    result := fun site _ =>
      if site.target == safeTarget then
        .success ([if flag then 1 else 0, 64, data.length] ++ abiBytesDataWords data)
      else .success [0xc0, 0x71] }

/-- The deployed state: the executable constructor does not write the immutables, so their
hidden slots are set directly. -/
private def deployedState : ContractState :=
  ((do
      setStorageAddr InternalBytesHelperSmoke.__verity_immutable_slot_venuesImm
        (Verity.wordToAddress venuesTarget)
      setStorageAddr InternalBytesHelperSmoke.__verity_immutable_slot_safeImm
        (Verity.wordToAddress safeTarget) : Contract Unit).run Verity.defaultState).getState

private def venueSwapRun (adv : AdversaryModel) (p : List Nat) :=
  InternalBytesHelperSmoke.venueSwap (ExecutableCallContext.ofAdversary adv) 2
    (byteArrayOfValues p) 9 deployedState

/-- The three calls of `venueSwap 2 p 9`: to the immutable venues with `kind` and with the
constant `fallbackKind`, then to the immutable safe with the local `val = 10` in the payload. -/
private def expectedCalls (p : List Nat) : List (Nat × List Nat) :=
  [ (venuesTarget, abiCallBytes 0xbf27bce2 [.word 2, .bytes (byteArrayOfValues p)])
  , (venuesTarget, abiCallBytes 0xe094fa2a [.word 5, .bytes (byteArrayOfValues p)])
  , (safeTarget, abiCallBytes 0x5229073f [.word venuesTarget, .word 0,
      .bytes (abiEncodeCall 0x8c973081 [.word 2, .bytes (byteArrayOfValues p), .word 10]),
      .word 0]) ]

#guard [0, 1, 32, 33].all fun n =>
  let p := List.range' 1 n
  match venueSwapRun (venueAdversary true (abiWordBytes 777)) p with
  | .success (cp, tIn, tOut, w) s =>
      cp == Verity.wordToAddress 0xc0 && tIn == Verity.wordToAddress 0xc0 &&
        tOut == Verity.wordToAddress 0x71 && w == 777 &&
        s.calls.map (fun (c : ExternalCall) => (c.target, c.calldata)) == expectedCalls p
  | .revert _ _ => false

-- A failed inner call (`ok = false`) reverts through `revertBytes` with the returned bytes.
#guard
  let reason := (List.range 33).map fun i => (0xd1 + i) % 256
  match venueSwapRun (venueAdversary false reason) (List.range' 1 33) with
  | .revert payload _ => payload.encode == reason.map UInt8.ofNat
  | .success _ _ => false

end Contracts.Smoke
