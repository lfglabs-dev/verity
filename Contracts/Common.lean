import Compiler.CompilationModel
import Compiler.Proofs.AbiEncoding
import Compiler.Proofs.MappingSlot
import Compiler.Keccak.MemorySlice
import Compiler.Selectors
import Verity.Core
import Verity.Core.Semantics
import Verity.Core.Model.ContractExternalCall
import Verity.Core.Model.DenoteFunctionCalls
import Verity.Core.Model.Denote
import Verity.EVM.Uint256
import Verity.Macro
import Verity.Proofs.Stdlib.UnfoldSet
import Verity.Stdlib.Math

namespace Contracts

abbrev UIntN := Verity.UIntN
abbrev IntN := Verity.IntN
abbrev BytesN := Verity.BytesN
abbrev Uint24 := Verity.UIntN 24
abbrev Uint32 := Verity.UIntN 32
abbrev Uint40 := Verity.UIntN 40
abbrev Uint48 := Verity.UIntN 48
abbrev Uint56 := Verity.UIntN 56
abbrev Uint64 := Verity.UIntN 64
abbrev Uint72 := Verity.UIntN 72
abbrev Uint80 := Verity.UIntN 80
abbrev Uint88 := Verity.UIntN 88
abbrev Uint96 := Verity.UIntN 96
abbrev Uint104 := Verity.UIntN 104
abbrev Uint112 := Verity.UIntN 112
abbrev Uint120 := Verity.UIntN 120
abbrev Uint128 := Verity.UIntN 128
abbrev Uint136 := Verity.UIntN 136
abbrev Uint144 := Verity.UIntN 144
abbrev Uint152 := Verity.UIntN 152
abbrev Uint160 := Verity.UIntN 160
abbrev Uint168 := Verity.UIntN 168
abbrev Uint176 := Verity.UIntN 176
abbrev Uint184 := Verity.UIntN 184
abbrev Uint192 := Verity.UIntN 192
abbrev Uint200 := Verity.UIntN 200
abbrev Uint208 := Verity.UIntN 208
abbrev Uint216 := Verity.UIntN 216
abbrev Uint224 := Verity.UIntN 224
abbrev Uint232 := Verity.UIntN 232
abbrev Uint240 := Verity.UIntN 240
abbrev Uint248 := Verity.UIntN 248
abbrev Int8 := Verity.IntN 8
abbrev Int16 := Verity.IntN 16
abbrev Int24 := Verity.IntN 24
abbrev Int32 := Verity.IntN 32
abbrev Int40 := Verity.IntN 40
abbrev Int48 := Verity.IntN 48
abbrev Int56 := Verity.IntN 56
abbrev Int64 := Verity.IntN 64
abbrev Int72 := Verity.IntN 72
abbrev Int80 := Verity.IntN 80
abbrev Int88 := Verity.IntN 88
abbrev Int96 := Verity.IntN 96
abbrev Int104 := Verity.IntN 104
abbrev Int112 := Verity.IntN 112
abbrev Int120 := Verity.IntN 120
abbrev Int128 := Verity.IntN 128
abbrev Int136 := Verity.IntN 136
abbrev Int144 := Verity.IntN 144
abbrev Int152 := Verity.IntN 152
abbrev Int160 := Verity.IntN 160
abbrev Int168 := Verity.IntN 168
abbrev Int176 := Verity.IntN 176
abbrev Int184 := Verity.IntN 184
abbrev Int192 := Verity.IntN 192
abbrev Int200 := Verity.IntN 200
abbrev Int208 := Verity.IntN 208
abbrev Int216 := Verity.IntN 216
abbrev Int224 := Verity.IntN 224
abbrev Int232 := Verity.IntN 232
abbrev Int240 := Verity.IntN 240
abbrev Int248 := Verity.IntN 248
abbrev Bytes1 := Verity.BytesN 1
abbrev Bytes2 := Verity.BytesN 2
abbrev Bytes3 := Verity.BytesN 3
abbrev Bytes4 := Verity.BytesN 4
abbrev Bytes5 := Verity.BytesN 5
abbrev Bytes6 := Verity.BytesN 6
abbrev Bytes7 := Verity.BytesN 7
abbrev Bytes8 := Verity.BytesN 8
abbrev Bytes9 := Verity.BytesN 9
abbrev Bytes10 := Verity.BytesN 10
abbrev Bytes11 := Verity.BytesN 11
abbrev Bytes12 := Verity.BytesN 12
abbrev Bytes13 := Verity.BytesN 13
abbrev Bytes14 := Verity.BytesN 14
abbrev Bytes15 := Verity.BytesN 15
abbrev Bytes16 := Verity.BytesN 16
abbrev Bytes17 := Verity.BytesN 17
abbrev Bytes18 := Verity.BytesN 18
abbrev Bytes19 := Verity.BytesN 19
abbrev Bytes20 := Verity.BytesN 20
abbrev Bytes21 := Verity.BytesN 21
abbrev Bytes22 := Verity.BytesN 22
abbrev Bytes23 := Verity.BytesN 23
abbrev Bytes24 := Verity.BytesN 24
abbrev Bytes25 := Verity.BytesN 25
abbrev Bytes26 := Verity.BytesN 26
abbrev Bytes27 := Verity.BytesN 27
abbrev Bytes28 := Verity.BytesN 28
abbrev Bytes29 := Verity.BytesN 29
abbrev Bytes30 := Verity.BytesN 30
abbrev Bytes31 := Verity.BytesN 31

open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

macro_rules
  | `(doElem| let _ := externalCall $name:ident [ $[$args:term],* ]) => do
      let fresh ← Lean.Macro.addMacroScope `_callResult
      let freshIdent := Lean.mkIdent fresh
      `(doElem| let $freshIdent : Uint256 := externalCall $name [ $[$args],* ])
  | `(doElem| let _ := externalCall $name:str [ $[$args:term],* ]) => do
      let fresh ← Lean.Macro.addMacroScope `_callResult
      let freshIdent := Lean.mkIdent fresh
      `(doElem| let $freshIdent : Uint256 := externalCall $name [ $[$args],* ])
  -- DSL ergonomics: rewrite `let _ := rhs` into a do-block-friendly form
  -- so that consumers can discard an external-call result naturally.
  -- (Without this rule the verity_contract function-body parser rejects
  -- `let _ := …` as an unsupported do element.)
  | `(doElem| let _ := $rhs:term) => do
      let fresh ← Lean.Macro.addMacroScope `_callResult
      let freshIdent := Lean.mkIdent fresh
      `(doElem| let $freshIdent := $rhs)
  | `(term| ecmCall $_moduleFactory:term $_args:term) =>
      `(term| do
          let _ := $_moduleFactory
          pure (0 : Uint256))
  | `(term| ecmDo $_module:term $_args:term) =>
      `(term| do
          let _ := $_module
          pure ())
  | `(doElem| ecmBind [ $[$names:ident],* ] $_module:term $_args:term) =>
      `(doElem| do
          let _ := $_module
          $[let $names := (0 : Uint256)]*
          pure ())
  | `(doElem| unsafe $_reason:str do $body:doSeq) =>
      `(doElem| do $body)
  | `(doElem| tryCatch $attempt:term (fun $name:ident => do $[$elems:doElem]*)) => do
      let tryCatchFn := Lean.mkIdentFrom attempt `_root_.Contracts.tryCatchWord
      `(doElem| $tryCatchFn:ident $attempt (fun $name => do $[$elems:doElem]*))
  | `(doElem| tryCatch $attempt:term (do $[$elems:doElem]*)) => do
      let tryCatchFn := Lean.mkIdentFrom attempt `_root_.Contracts.tryCatchWord
      `(doElem| $tryCatchFn:ident $attempt (fun _ => do $[$elems:doElem]*))
  | `(doElem| revert $errorName:ident($args,*)) => do
      let revertFn := Lean.mkIdentFrom errorName `_root_.Contracts.revertCustomError
      let encodeFn := Lean.mkIdentFrom errorName `_root_.Contracts.CustomErrorArg.toEncoded
      let encodedArgs ← args.getElems.mapM fun arg => `(term| $encodeFn:ident $arg)
      `(doElem| $revertFn:ident
          $(Lean.quote (toString errorName.getId))
          [ $[$encodedArgs],* ])
  | `(doElem| revertError $errorName:ident($args,*)) => do
      let revertFn := Lean.mkIdentFrom errorName `_root_.Contracts.revertCustomError
      let encodeFn := Lean.mkIdentFrom errorName `_root_.Contracts.CustomErrorArg.toEncoded
      let encodedArgs ← args.getElems.mapM fun arg => `(term| $encodeFn:ident $arg)
      `(doElem| $revertFn:ident
          $(Lean.quote (toString errorName.getId))
          [ $[$encodedArgs],* ])
  | `(doElem| requireError $cond:term $errorName:ident($args,*)) => do
      let requireFn := Lean.mkIdentFrom errorName `_root_.Contracts.requireCustomError
      let encodeFn := Lean.mkIdentFrom errorName `_root_.Contracts.CustomErrorArg.toEncoded
      let encodedArgs ← args.getElems.mapM fun arg => `(term| $encodeFn:ident $arg)
      `(doElem| $requireFn:ident
          $cond
          $(Lean.quote (toString errorName.getId))
          [ $[$encodedArgs],* ])
  | `(doElem| panic($code:term)) => do
      let panicFn := Lean.mkIdentFrom code `_root_.Contracts.revertPanicAs
      `(doElem| $panicFn:ident $code)
  | `(requireSomeUintError $optExpr:term $errorName:ident($args,*)) => do
      let requireFn := Lean.mkIdentFrom errorName `_root_.Contracts.requireSomeUintCustomError
      let encodeFn := Lean.mkIdentFrom errorName `_root_.Contracts.CustomErrorArg.toEncoded
      let encodedArgs ← args.getElems.mapM fun arg => `(term| $encodeFn:ident $arg)
      `($requireFn:ident
          $optExpr
          $(Lean.quote (toString errorName.getId))
          [ $[$encodedArgs],* ])
  | `(doElem| let $name:ident := arrayElement $values:term $index:term) => do
      let checked := Lean.mkIdentFrom name `_root_.Contracts.arrayElementChecked
      `(doElem| let $name ← $checked:ident $values $index)
  | `(doElem| let $pat:term := arrayElement $values:term $index:term) => do
      if pat.raw.getKind != `Lean.Parser.Term.tuple then
        Lean.Macro.throwUnsupported
      let checked := Lean.mkIdentFrom values `_root_.Contracts.arrayElementChecked
      `(doElem| let $pat:term ← $checked:ident $values $index)
  | `(doElem| let $name:ident := tload $offset:term) => do
      let load := Lean.mkIdentFrom name `_root_.Contracts.tload
      `(doElem| let $name ← $load:ident $offset)
  | `(doElem| let $pat:term := $rhs:term) => do
      if pat.raw.getKind != `Lean.Parser.Term.tuple then
        Lean.Macro.throwUnsupported
      match rhs.raw with
      | .node _ `Lean.Parser.Term.app args =>
          match args.getD 0 Lean.Syntax.missing with
          | .ident _ raw _ _ =>
              if raw.toString == "structMembers" || raw.toString == "structMembers2" then
                Lean.Macro.throwUnsupported
              else
                `(doElem| let $pat:term ← $rhs:term)
          | _ =>
              Lean.Macro.throwUnsupported
      | _ =>
          Lean.Macro.throwUnsupported


def bitAnd (a b : Uint256) : Uint256 := Verity.Core.Uint256.and a b
def bitOr (a b : Uint256) : Uint256 := Verity.Core.Uint256.or a b
def bitXor (a b : Uint256) : Uint256 := Verity.Core.Uint256.xor a b

abbrev Int256 := Verity.Core.Int256

abbrev toInt256 := Verity.toInt256
abbrev toUint256 := Verity.toUint256

/-- A custom-error argument as the EDSL reverts with it: its ABI type (for the
error signature), its ABI word when the type is static, and a text rendering. -/
structure CustomErrorEncoded where
  abiType : String
  word : Option Nat
  text : String

class CustomErrorArg (α : Type) where
  encode : α → String
  abiType : String
  /-- The ABI word of a static argument, as `encodeStaticCustomErrorArg` stores it;
  `none` for a dynamic type. -/
  abiWord : α → Option Nat

def CustomErrorArg.toEncoded {α : Type} [CustomErrorArg α] (value : α) : CustomErrorEncoded :=
  { abiType := CustomErrorArg.abiType α
    word := CustomErrorArg.abiWord value
    text := CustomErrorArg.encode value }

instance : CustomErrorArg Uint256 where
  encode value := toString (value : Nat)
  abiType := "uint256"
  abiWord value := some (value : Nat)

instance : CustomErrorArg Uint16 where
  encode value := toString value.toNat
  abiType := "uint16"
  abiWord value := some value.toNat

instance : CustomErrorArg (UIntN bits) where
  encode value := toString value.toNat
  abiType := s!"uint{bits}"
  abiWord value := some value.toNat

instance : CustomErrorArg (IntN bits) where
  encode value := toString value.toInt
  abiType := s!"int{bits}"
  abiWord value := some (value.toUint256 : Nat)

instance : CustomErrorArg (BytesN bytes) where
  encode value := toString value.toNat
  abiType := s!"bytes{bytes}"
  abiWord value := some (value.toUint256 : Nat)

instance : CustomErrorArg Nat where
  encode value := toString value
  abiType := "uint256"
  abiWord value := some (value % 2 ^ 256)

instance : CustomErrorArg Address where
  encode value := toString value.toNat
  abiType := "address"
  abiWord value := some value.toNat

instance : CustomErrorArg Bool where
  encode value := if value then "true" else "false"
  abiType := "bool"
  abiWord value := some (if value then 1 else 0)

instance : CustomErrorArg String where
  encode value := value
  abiType := "string"
  abiWord _ := none

instance : CustomErrorArg ByteArray where
  encode value := reprStr value.toList
  abiType := "bytes"
  abiWord _ := none

instance [CustomErrorArg α] : CustomErrorArg (Array α) where
  encode values := "[" ++ String.intercalate ", " (values.toList.map CustomErrorArg.encode) ++ "]"
  abiType := CustomErrorArg.abiType α ++ "[]"
  abiWord _ := none

instance [CustomErrorArg α] [CustomErrorArg β] : CustomErrorArg (α × β) where
  encode value := "(" ++ CustomErrorArg.encode value.1 ++ ", " ++ CustomErrorArg.encode value.2 ++ ")"
  abiType := "(" ++ CustomErrorArg.abiType α ++ "," ++ CustomErrorArg.abiType β ++ ")"
  abiWord _ := none

def formatCustomError (name : String) (args : List String) : String :=
  name ++ "(" ++ String.intercalate ", " args ++ ")"

/-- The revert payload of custom error `name(args)`: its 4-byte selector,
`keccak256("name(type,…)")`, and the static argument words, as the compiled
`revertWithCustomError` emits them. An argument of dynamic ABI type (`string`,
`bytes`, arrays, tuples) has no word encoding here, so such an error falls back
to its text rendering (`Error(string)`), which is not the on-chain payload. -/
def customErrorPayload (name : String) (args : List CustomErrorEncoded) :
    Verity.Core.RevertPayload :=
  match args.mapM (·.word) with
  | some words =>
      .custom (Compiler.keccak256_first_4_bytes
        (name ++ "(" ++ String.intercalate "," (args.map (·.abiType)) ++ ")")) words
  | none => .errorString (formatCustomError name (args.map (·.text)))

def revertCustomError (name : String) (args : List CustomErrorEncoded) : Contract Unit :=
  requireWith false (customErrorPayload name args)

def requireCustomError (condition : Bool) (name : String) (args : List CustomErrorEncoded) :
    Contract Unit :=
  if condition then pure () else revertCustomError name args

/-- Typed-error counterpart to `Verity.Stdlib.Math.requireSomeUint`. When the
optional value is `some`, the wrapper unwraps it. When `none`, the wrapper
reverts with the supplied custom error name and ABI-style argument list,
matching the revert payload emitted by `requireError`. The runtime helper is
named `requireSomeUintCustomError` rather than `requireSomeUintError` because
the latter is a reserved EDSL keyword (see `Verity/Macro/Syntax.lean`); the
fallback `return 0` is unreachable in real execution because the preceding
revert always returns. -/
def requireSomeUintCustomError (opt : Option Uint256) (name : String)
    (args : List CustomErrorEncoded) : Contract Uint256 := do
  match opt with
  | some value => return value
  | none => do
    let _ ← revertCustomError name args
    return 0

theorem statePreserving_revertCustomError (name : String) (args : List CustomErrorEncoded) :
    Verity.Specs.StatePreserving (revertCustomError name args) :=
  Verity.Specs.StatePreserving.requireWith _ _

theorem statePreserving_requireCustomError (condition : Bool) (name : String)
    (args : List CustomErrorEncoded) :
    Verity.Specs.StatePreserving (requireCustomError condition name args) :=
  Verity.Specs.StatePreserving.ite (Verity.Specs.StatePreserving.pure ())
    (statePreserving_revertCustomError name args)

theorem statePreserving_requireSomeUintCustomError (opt : Option Uint256) (name : String)
    (args : List CustomErrorEncoded) :
    Verity.Specs.StatePreserving (requireSomeUintCustomError opt name args) := by
  cases opt with
  | none =>
    exact Verity.Specs.StatePreserving.bind (statePreserving_revertCustomError name args)
      fun _ => Verity.Specs.StatePreserving.pure 0
  | some value => exact Verity.Specs.StatePreserving.pure value

-- `state_preserving` closure steps for the custom-error helpers (`requireError`,
-- `revertError`, `requireSomeUintError`).
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Contracts.statePreserving_requireSomeUintCustomError _ _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Contracts.statePreserving_revertCustomError _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| exact Contracts.statePreserving_requireCustomError _ _ _)

/-- Solidity-style explicit narrowing conversions. Unsigned and signed casts
keep the low `bits`; fixed-bytes casts interpret the ABI word as left-aligned. -/
def narrowUInt (bits : Nat) (value : Uint256) : UIntN bits :=
  Verity.Core.UIntN.ofUint256 bits value

def narrowInt (bits : Nat) (value : Uint256) : IntN bits :=
  Verity.Core.IntN.ofUint256 bits value

def narrowBytes (bytes : Nat) (value : Uint256) : BytesN bytes :=
  Verity.Core.BytesN.ofUint256 bytes value

/-- Checked narrow arithmetic used by executable models. The macro lowers the
same source forms to width-specific guards before the Yul arithmetic result. -/
def narrowAddPanic {bits : Nat} (a b : UIntN bits) : Contract (UIntN bits) := fun state =>
  if a.val + b.val < 2 ^ bits then
    ContractResult.success (Verity.Core.UIntN.ofNat bits (a.val + b.val)) state
  else
    ContractResult.revert (.panic 0x11) state

def narrowSubPanic {bits : Nat} (a b : UIntN bits) : Contract (UIntN bits) := fun state =>
  if b.val ≤ a.val then
    ContractResult.success (Verity.Core.UIntN.ofNat bits (a.val - b.val)) state
  else
    ContractResult.revert (.panic 0x11) state

def narrowMulPanic {bits : Nat} (a b : UIntN bits) : Contract (UIntN bits) := fun state =>
  if a.val * b.val < 2 ^ bits then
    ContractResult.success (Verity.Core.UIntN.ofNat bits (a.val * b.val)) state
  else
    ContractResult.revert (.panic 0x11) state

/-- Executable counterpart to the `Stmt.panicCode` model/IR surface. Reverts
unconditionally with Solidity's built-in `Panic(uint256)` payload, the bytes the
Yul lowering emits (`solidityPanicPayloadExpr`). -/
def revertPanic (code : Uint256) : Contract Unit :=
  revertWith (.panic code.val)

/-- Polymorphic executable counterpart used when a terminating panic appears in
an expression-valued generated body. Keep `revertPanic`'s public signature
source-compatible for direct callers. -/
def revertPanicAs {α : Type} (code : Uint256) : Contract α :=
  fun state => ContractResult.revert (.panic code.val) state

private def wordToSigned (value : Uint256) : Int :=
  (toInt256 value : Int)

private def signedToWord (value : Int) : Uint256 :=
  toUint256 (Verity.Core.Int256.ofInt value)

instance : CustomErrorArg Int256 where
  encode value := toString (value : Int)
  abiType := "int256"
  abiWord value := some (toUint256 value : Nat)

private def pow2 (n : Nat) : Nat := 2 ^ n

def sdiv (a b : Uint256) : Uint256 :=
  toUint256 (toInt256 a / toInt256 b)

def smod (a b : Uint256) : Uint256 :=
  toUint256 (toInt256 a % toInt256 b)

def slt (a b : Uint256) : Bool := wordToSigned a < wordToSigned b
def sgt (a b : Uint256) : Bool := wordToSigned a > wordToSigned b

def sar (shift value : Uint256) : Uint256 :=
  let shiftNat : Nat := shift
  if shiftNat >= 256 then
    if wordToSigned value < 0 then
      (Verity.Core.MAX_UINT256 : Uint256)
    else
      0
  else
    let divisor := Int.ofNat (pow2 shiftNat)
    signedToWord (Int.ediv (wordToSigned value) divisor)

def byte (index value : Uint256) : Uint256 :=
  Verity.Core.Uint256.byte index value

def signextend (byteIndex value : Uint256) : Uint256 :=
  let idx : Nat := byteIndex
  if idx >= 32 then
    value
  else
    let bitIndex := 8 * idx + 7
    let width := bitIndex + 1
    let lowMask := pow2 width - 1
    let lowBits := (value : Nat) % pow2 width
    let signSet := ((lowBits / pow2 bitIndex) % 2) == 1
    if signSet then
      ((lowBits + (Verity.Core.Uint256.modulus - lowMask - 1)) : Uint256)
    else
      (lowBits : Uint256)

abbrev mulDivDown := Verity.Stdlib.Math.mulDivDown
abbrev mulDivUp := Verity.Stdlib.Math.mulDivUp

abbrev wMulDown := Verity.Stdlib.Math.wMulDown
abbrev wDivUp := Verity.Stdlib.Math.wDivUp

def min (a b : Uint256) : Uint256 := if a <= b then a else b
def max (a b : Uint256) : Uint256 := if a >= b then a else b
def ite (cond : Prop) [Decidable cond] (thenVal elseVal : Uint256) : Uint256 :=
  if cond then thenVal else elseVal
def logicalAnd (a b : Uint256) : Uint256 := if a != 0 && b != 0 then 1 else 0
def logicalOr (a b : Uint256) : Uint256 := if a != 0 || b != 0 then 1 else 0
def logicalNot (a : Uint256) : Uint256 := if a == 0 then 1 else 0
def tryCatchWord (attempt : Uint256) (handler : String → Contract Unit) : Contract Unit :=
  if attempt == 0 then handler "" else pure ()
def calldatasize : Uint256 := 0
def returndataSize : Uint256 := 0
def calldataload (offset : Uint256) : Uint256 := offset
/-- Registry-mode executable calldata. Public `calldatasize`/`calldataload`
remain deterministic stubs; generated `*_registry` bodies use these so a
callback that branches on live calldata is registered. Byte offset 0 of the
word-list data region is `calldataload 4`, matching compiled dispatch.
`calldataload 0` (and unaligned loads overlapping the first four bytes)
observe `state.selector`, not a hard-coded 0. -/
def calldatasizeLive : Contract Uint256 := fun state =>
  ContractResult.success state.calldataSize state
def calldataloadLive (offset : Uint256) : Contract Uint256 := fun state =>
  ContractResult.success
    (Verity.Core.Uint256.ofNat
      (Compiler.CompilationModel.Denote.calldataloadWord
        state.selector state.calldata offset.val))
    state
/-- Deprecated pure placeholder (ignores memory); contract code lowers `mload` to
`mloadLive` on the executable path. Kept for downstream code that names it. -/
def mload (offset : Uint256) : Uint256 := offset
/-- `mload(offset)`: the word view of physical memory at `offset` (any offset). -/
def mloadLive (offset : Uint256) : Contract Uint256 := fun state =>
  ContractResult.success (state.memory offset.val) state
def tload (offset : Uint256) : Contract Uint256 := fun state =>
  ContractResult.success (state.transientStorage (offset : Nat)) state
def extcodesize (addr : Uint256) : Uint256 := addr
/-- Deprecated pure placeholder (`offset + size`); contract code lowers `keccak256` to
`keccak256Live` on the executable path. Kept for downstream code that names it. -/
def keccak256 (offset size : Uint256) : Uint256 := add offset size
/-- `keccak256(offset, size)`: Keccak-256 of the `size`-byte memory slice at `offset`
(`Compiler.Keccak.MemorySlice.keccak`, equal to the proof IR's model). -/
def keccak256Live (offset size : Uint256) : Contract Uint256 := fun state =>
  ContractResult.success
    (Verity.Core.Uint256.ofNat
      (Compiler.Keccak.MemorySlice.keccak (fun a => (state.memory a).val) offset.val size.val))
    state
def call (gas target value inOffset inSize outOffset outSize : Uint256) : Uint256 :=
  add gas (add target (add value (add inOffset (add inSize (add outOffset outSize)))))
def staticcall (gas target inOffset inSize outOffset outSize : Uint256) : Uint256 :=
  add gas (add target (add inOffset (add inSize (add outOffset outSize))))
def delegatecall (gas target inOffset inSize outOffset outSize : Uint256) : Uint256 :=
  add gas (add target (add inOffset (add inSize (add outOffset outSize))))
def ecrecover (hash v r sigS : Uint256) : Contract Address := fun state =>
  ContractResult.success
    (wordToAddress ((Verity.Env.ofWorld state).callOracle "ecrecover" [hash, v, r, sigS]))
    state
/-- CREATE2 of the `size`-byte initcode at memory `offset` with `salt`: returns the
EIP-1014 address `keccak256(0xff ‖ this ‖ salt ‖ keccak256(initcode))[12:]`
(`Verity.Core.Model.Create2.create2Address`), hashing the initcode exactly as
`keccak256Live` does. The deployment's own effects (the deployed code, its constructor)
are not modelled: a theorem about a successful caller holds for any deployed code. -/
def create2Live (_value offset size salt : Uint256) : Contract Uint256 := fun state =>
  let initcodeHash := Verity.Core.Uint256.ofNat
    (Compiler.Keccak.MemorySlice.keccak (fun a => (state.memory a).val) offset.val size.val)
  ContractResult.success
    (Verity.Core.Uint256.ofNat
      (Verity.Core.Model.Create2.create2Address salt initcodeHash state.thisAddress).val)
    state

/-- Length in bytes of a `Bytes` parameter (`bytesLength data` in contract code). -/
def bytesLength (data : ByteArray) : Uint256 := Verity.Core.Uint256.ofNat data.size

/-- The big-endian 32-byte word of `data` starting at byte `start` (zero-padded). -/
def byteArrayWordBE (data : ByteArray) (start : Nat) : Nat :=
  (List.range 32).foldl (fun acc j => acc * 256 + (data.get! (start + j)).toNat) 0

/-- `copyBytes data dest`: copy a `Bytes` parameter to memory at `dest`, exactly like the
compiled `calldatacopy(dest, data_offset, data_length)`, byte by byte in physical memory. -/
def copyBytes (data : ByteArray) (dest : Uint256) : Contract Unit := fun state =>
  ContractResult.success ()
    (state.copyPhysicalMemory (fun i => ⟨(data.get! i).toNat, UInt8.toNat_lt _⟩)
      dest.val 0 data.size)

/-- Deprecated no-op; contract code lowers `calldatacopy` to `calldatacopyLive`. -/
def calldatacopy (_destOffset _sourceOffset _size : Uint256) : Contract Unit := pure ()
/-- `calldatacopy(dest, src, size)`: the calldata bytes
(`Compiler.CompilationModel.DynamicAbi.calldataByte`) copied into physical memory. -/
def calldatacopyLive (destOffset sourceOffset size : Uint256) : Contract Unit := fun state =>
  ContractResult.success ()
    (state.copyPhysicalMemory
      (fun i => ⟨Compiler.CompilationModel.DynamicAbi.calldataByte state.selector state.calldata i,
        Nat.mod_lt _ (by decide)⟩)
      destOffset.val sourceOffset.val size.val)
def returndataCopy (_destOffset _sourceOffset _size : Uint256) : Contract Unit := pure ()
/-- `returndatacopy(0, 0, returndatasize())` then `revert(0, returndatasize())`: the call
reverts with the last call's returndata bytes, as the compiled code and the model
(`Stmt.revertReturndata`, `Denote.returndataRevertBytes`) do. -/
def revertReturndata : Contract Unit := fun state =>
  ContractResult.revert
    (.raw (state.rawReturndata.getD
      (Compiler.CompilationModel.Denote.returndataRevertBytes state.returndata))) state

@[simp] theorem revertReturndata_run (state : ContractState) :
    revertReturndata.run state =
      ContractResult.revert
        (.raw (state.rawReturndata.getD
          (Compiler.CompilationModel.Denote.returndataRevertBytes state.returndata)))
        state := rfl

/-- `returndatacopy(0, 0, returndatasize())` then `return(0, returndatasize())`: the call ends
successfully with the last call's returndata bytes, any length, recorded in `rawReturn`, as the
compiled code and the model (`Stmt.returnReturndata`, `DenoteState.observedReturnBytes`) do.
`verity_contract` admits it only as the last statement of a `Unit` function, so nothing runs
after it. -/
def returnReturndata : Contract Unit := fun state =>
  ContractResult.success ()
    { state with
      rawReturn := some (state.rawReturndata.getD
        (Compiler.CompilationModel.Denote.returndataRevertBytes state.returndata)) }

@[simp] theorem returnReturndata_run (state : ContractState) :
    returnReturndata.run state =
      ContractResult.success ()
        { state with
          rawReturn := some (state.rawReturndata.getD
            (Compiler.CompilationModel.Denote.returndataRevertBytes state.returndata)) } := rfl

/-- `revert(0, 0)`: the call reverts with empty revert data, as the compiled code and the model
(`Stmt.revertEmpty`) do. It journals no external call. -/
def revertEmpty : Contract Unit := fun state =>
  ContractResult.revert (.raw []) state

@[simp] theorem revertEmpty_run (state : ContractState) :
    revertEmpty.run state = ContractResult.revert (.raw []) state := rfl
/-- Executable length surface for `arrayLength`: dynamic ABI values that
carry a length word (`bytes`, `string`, `T[]`). Deliberately not
instantiated for word types: `Bytes32` is a reducible abbrev of `Uint256`,
so an instance there would make `arrayLength` typecheck (and return 32)
for arbitrary words. -/
class ArrayLength (α : Type) where
  size : α → Nat
instance : ArrayLength ByteArray where
  size := ByteArray.size
instance : ArrayLength String where
  size := String.utf8ByteSize
instance {α : Type} : ArrayLength (Array α) where
  size := Array.size
def arrayLength {α : Type} [ArrayLength α] (values : α) : Uint256 := ArrayLength.size values
/-- Total pure read, `default` out of range. A `verity_contract` body never runs it: the macro
rewrites every `arrayElement xs i` there to `arrayElementChecked xs i`, which reverts out of
range like the compiled checked read. -/
def arrayElement {α : Type} [Inhabited α] (values : Array α) (index : Uint256) : α :=
  values.getD (index : Nat) (Inhabited.default : α)
def abiHeadWord {α : Type} [Inhabited α] (_value : α) (_wordOffset : Uint256) : Uint256 := 0
def abiEncode {α : Type} [Inhabited α] (_value : α) : Uint256 := 0
def arrayElementChecked {α : Type} (values : Array α) (index : Uint256) : Contract α := fun state =>
  if h : (index : Nat) < values.size then
    ContractResult.success (values[(index : Nat)]'h) state
  else
    ContractResult.revert "Array index out of bounds" state
/-- `mulDiv512Down a b c` as a contract body runs it: the floor quotient when
`mulDiv512Down? a b c` is `some`, else a revert with empty data (zero divisor or quotient
above `MAX_UINT256`), like the compiled helper's `revert(0, 0)`. The macro rewrites every
`mulDiv512Down a b c` in a `verity_contract` body to this action. -/
def mulDiv512DownChecked (a b c : Uint256) : Contract Uint256 := fun state =>
  match Verity.Stdlib.Math.mulDiv512Down? a b c with
  | some q => ContractResult.success q state
  | none => ContractResult.revert (.raw []) state
/-- `mulDiv512Up a b c` as a contract body runs it: the ceil quotient when
`mulDiv512Up? a b c` is `some`, else a revert with empty data, like
`mulDiv512DownChecked`. -/
def mulDiv512UpChecked (a b c : Uint256) : Contract Uint256 := fun state =>
  match Verity.Stdlib.Math.mulDiv512Up? a b c with
  | some q => ContractResult.success q state
  | none => ContractResult.revert (.raw []) state
/-- A memory array of `len` zero words (`let arr : Array T ← allocArray len`; `T` defaults to
`Uint256`, and the zero word of an address or a bool is `default`). -/
def allocArray {α : Type} [Inhabited α] (len : Uint256) : Contract (Array α) :=
  pure (Array.replicate (len : Nat) (Inhabited.default : α))
/-- `values` with element `index` set to `value`, reverting out of bounds like the compiled
bounds check. The macro rebinds the memory-array local to the result
(`arr ← setMemoryArrayElement arr i v`), so later reads and `returnArray` see the write. -/
def setMemoryArrayElement {α : Type} (values : Array α) (index : Uint256) (value : α) :
    Contract (Array α) := fun state =>
  if (index : Nat) < values.size then
    ContractResult.success (values.setIfInBounds (index : Nat) value) state
  else
    ContractResult.revert "Array index out of bounds" state
def returnArray {α : Type} (values : Array α) : Contract (Array α) := pure values
def returnValues (_values : List Uint256) : Contract Unit := pure ()
def returnBytes {α : Type} (value : α) : Contract α := pure value
def returnStorageWords {α : Type} (_slots : Array α) : Contract (Array Uint256) := pure #[]
def returnCodeData {α : Type} [Inhabited α] (_pointer : Address) : Contract α :=
  pure (Inhabited.default : α)

inductive EventArg where
  | word (value : Contract Uint256)
  | dynamicArray (length : Contract Uint256)
  /-- An ABI literal argument's encoded data words (`Compiler.CompilationModel.abiLitWords`);
  only `emitEncoded` records them in full. -/
  | encoded (words : List Nat)

namespace EventArg

def toWord : EventArg → Contract Uint256
  | .word value => value
  | .dynamicArray length => length
  | .encoded words => pure (Core.Uint256.ofNat (words.headD 0))

/-- The words an argument contributes to an event: one, or an ABI literal's whole encoding. -/
def toWords : EventArg → Contract (List Uint256)
  | .encoded words => pure (words.map Core.Uint256.ofNat)
  | arg => do pure [← arg.toWord]

end EventArg

/-- A word an ABI literal leaf stands for (`emit E [[⟨target, action, [sel]⟩], …]`). -/
class AbiLitLeafWord (α : Type) where
  abiLitLeafWord : α → Nat

instance : AbiLitLeafWord Nat := ⟨id⟩
instance : AbiLitLeafWord Uint256 := ⟨fun w => w.val⟩
instance : AbiLitLeafWord Address := ⟨fun a => (addressToWord a).val⟩
instance : AbiLitLeafWord Bool := ⟨fun b => if b then 1 else 0⟩

@[simp] theorem abiLitLeafWord_nat (n : Nat) : AbiLitLeafWord.abiLitLeafWord n = n := rfl
@[simp] theorem abiLitLeafWord_uint256 (w : Uint256) : AbiLitLeafWord.abiLitLeafWord w = w.val := rfl
@[simp] theorem abiLitLeafWord_address (a : Address) :
    AbiLitLeafWord.abiLitLeafWord a = (addressToWord a).val := rfl

instance : Coe Uint256 EventArg where
  coe value := EventArg.word (pure value)

instance : Coe Uint16 EventArg where
  coe value := EventArg.word (pure value.toUint256)

instance : Coe Bool EventArg where
  coe value := EventArg.word (pure (if value then 1 else 0))

instance (α : Type) : CoeTC (Array α) EventArg where
  coe values := EventArg.dynamicArray (pure values.size)

instance (α : Type) : CoeTC (Contract (Array α)) EventArg where
  coe values := EventArg.dynamicArray (do
    let array ← values
    pure array.size)

def emit (name : String) (args : List EventArg) : Contract Unit := do
  let words ← args.mapM EventArg.toWord
  emitEvent name words

/-- `emit` for an event with ABI literal arguments: records every argument's words, a literal's
whole encoding included, in order. -/
def emitEncoded (name : String) (args : List EventArg) : Contract Unit := do
  let words ← args.mapM EventArg.toWords
  emitEvent name words.flatten

attribute [verity_unfold_simps] emit EventArg.toWord emitEncoded EventArg.toWords
def setPackedStorage {α : Type} (rootSlot : StorageSlot α) (wordOffset : Nat)
    (word : Uint256) : Contract Unit := fun state =>
  let targetSlot := (rootSlot.slot + wordOffset) % Compiler.Constants.evmModulus
  ContractResult.success ()
    ((state.writeSlot targetSlot word).writeAddrSlot targetSlot (wordToAddress word))
def rawLog (topics : List Uint256) (dataOffset dataSize : Uint256) : Contract Unit := fun state =>
  if topics.length > 4 then
    ContractResult.revert s!"rawLog supports at most 4 topics, got {topics.length}" state
  else
    ContractResult.success () { state with
      events := state.events ++
        [{ name := s!"log{topics.length}", args := [dataOffset, dataSize], indexedArgs := topics }]
    }
/-- `mstore(offset, value)`: the 32 big-endian bytes of `value` at `offset..offset+32` in
physical memory; the word view `memory` is recomputed, so overlapping reads are exact. -/
def mstore (offset value : Uint256) : Contract Unit := fun state =>
  ContractResult.success () (state.writePhysicalMemoryValue offset.val value)
def returndataSizeLive : Contract Uint256 := fun state =>
  ContractResult.success (Core.Uint256.ofNat state.returndataSize) state
def returndataCopyLive (destOffset sourceOffset size : Uint256) : Contract Unit := fun state =>
  match state.rawReturndata with
  | some bytes =>
      if sourceOffset.val + size.val <= bytes.length then
        ContractResult.success ()
          (state.copyPhysicalMemory (Compiler.CompilationModel.Denote.rawPhysicalByte bytes)
            destOffset.val sourceOffset.val size.val)
      else
        ContractResult.revert "returndatacopy out of bounds" state
  | none =>
      if sourceOffset.val + size.val <= 32 * state.returndata.length then
        ContractResult.success ()
          (state.copyPhysicalMemory
            (Compiler.CompilationModel.DenoteMemory.wordListByte state.returndata)
            destOffset.val sourceOffset.val size.val)
      else
        ContractResult.revert "returndatacopy out of bounds" state

/-- Installing a new physical memory changes only memory, which a `view` may write. -/
theorem viewPreservesState_installPhysicalMemory (s : ContractState)
    (m : Compiler.CompilationModel.DenoteMemory.Memory) :
    Verity.Specs.viewPreservesState s (s.installPhysicalMemory m) := by
  cases s
  exact ⟨Verity.Specs.sameAllStorage_rfl _, Verity.Specs.sameContext_rfl _, rfl, rfl⟩

/-- A step that, when it succeeds, only installs a new physical memory. -/
theorem statePreserving_of_installPhysicalMemory {α : Type} {c : Contract α}
    (h : ∀ s a s', c s = ContractResult.success a s' → ∃ m, s' = s.installPhysicalMemory m) :
    Verity.Specs.StatePreserving c := by
  intro s a s' hc
  obtain ⟨m, rfl⟩ := h s a s' hc
  exact viewPreservesState_installPhysicalMemory s m

theorem statePreserving_mstore (offset value : Uint256) :
    Verity.Specs.StatePreserving (mstore offset value) :=
  statePreserving_of_installPhysicalMemory fun _ _ _ h => by
    cases h
    exact ⟨_, rfl⟩

theorem statePreserving_calldatacopyLive (destOffset sourceOffset size : Uint256) :
    Verity.Specs.StatePreserving (calldatacopyLive destOffset sourceOffset size) :=
  statePreserving_of_installPhysicalMemory fun _ _ _ h => by
    cases h
    exact ⟨_, rfl⟩

theorem statePreserving_returndataCopyLive (destOffset sourceOffset size : Uint256) :
    Verity.Specs.StatePreserving (returndataCopyLive destOffset sourceOffset size) :=
  statePreserving_of_installPhysicalMemory fun s _ _ h => by
    unfold returndataCopyLive at h
    split at h <;> split at h <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- Writing a memory-array element (a Lean value) leaves the state unchanged. -/
theorem statePreserving_setMemoryArrayElement {α : Type} (values : Array α)
    (index : Uint256) (value : α) :
    Verity.Specs.StatePreserving (setMemoryArrayElement values index value) :=
  Verity.Specs.StatePreserving.of_success_eq fun _ _ _ h => by
    unfold setMemoryArrayElement at h
    split at h
    · injection h with _ hs
      exact hs.symm
    · cases h

macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_setMemoryArrayElement _ _ _)

-- `state_preserving` closure steps for the memory writers: a `view` may write memory. They
-- match at reducible transparency: a failed match must not unfold the goal's computation
-- into byte memory.
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_mstore _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_calldatacopyLive _ _ _)
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_returndataCopyLive _ _ _)

def tstore (offset value : Uint256) : Contract Unit := fun state =>
  ContractResult.success () (state.writeTransient (offset : Nat) value)
/-- Canonical journal-word encoding for executable external-call arguments.
Scalars occupy one word. Dynamic values start with their element/byte count
and retain every recursively encoded element, making equal-length content
mutations observable without claiming byte-for-byte EVM ABI layout. -/
class ExternalArg (α : Type) where
  toWords : α → List Uint256
class ExternalResult (α : Type) where
  fromWord : Uint256 → α
  wordCount : Nat := 1
  fromWords : List Uint256 → α := fun words =>
    fromWord (words.head?.getD 0)
  validWords : List Uint256 → Bool := fun _ => true
/-- Aggregate/no-result executable stubs have no single-word decoding. Keep
their historical inhabited default; concrete scalar decoders below have the
normal higher priority and therefore return the journaled stub word. -/
instance (priority := 100) [Inhabited α] : ExternalResult α where
  fromWord _ := Inhabited.default
instance : ExternalArg Uint256 where
  toWords value := [value]
instance : ExternalArg Uint16 where
  toWords value := [value.toUint256]
instance : ExternalArg (UIntN bits) where
  toWords value := [value.toUint256]
instance : ExternalArg (IntN bits) where
  toWords value := [value.toUint256]
instance : ExternalArg (BytesN bytes) where
  toWords value := [value.toUint256]
instance : ExternalArg Int256 where
  toWords value := [value.word]
instance : ExternalArg Address where
  toWords value := [value.toNat]
instance : ExternalArg Bool where
  toWords value := [if value then 1 else 0]
instance : ExternalArg Nat where
  toWords value := [value]
instance [ExternalArg α] [ExternalArg β] : ExternalArg (α × β) where
  toWords value := ExternalArg.toWords value.1 ++ ExternalArg.toWords value.2
/-- Canonical first-word projection used when a word-like source expression
is consumed by an executable helper whose Lean API takes `Uint256`. -/
def externalArgWord {α : Type} [ExternalArg α] (value : α) : Uint256 :=
  (ExternalArg.toWords value).head?.getD 0

/-- Address view of the canonical external-argument word. -/
def externalArgAddress {α : Type} [ExternalArg α] (value : α) : Address :=
  wordToAddress (externalArgWord value)
/-- Executable counterpart of the model's direct dynamic-parameter
`data_offset, length` abstraction. The executable plane has no calldata
pointer, so its canonical synthetic data offset is zero. -/
def externalDynamicArgWords {α : Type} [ArrayLength α] (value : α) : List Uint256 :=
  [0, ArrayLength.size value]
instance [ExternalArg α] : ExternalArg (Array α) where
  toWords values := values.size :: (values.toList.flatMap ExternalArg.toWords)
instance : ExternalArg ByteArray where
  toWords bytes := bytes.size :: (bytes.data.toList.map (fun byte => (byte.toNat : Uint256)))
instance : ExternalArg String where
  toWords value := ExternalArg.toWords value.toUTF8
instance : ExternalResult Uint256 where
  fromWord value := value
instance : ExternalResult Uint16 where
  fromWord value := Verity.wordToUint16 value
  validWords words := decide ((words.head?.getD 0).val < 65536)
instance : ExternalResult (UIntN bits) where
  fromWord value := Verity.Core.UIntN.ofUint256 bits value
  validWords words := bits ≥ 256 || decide ((words.head?.getD 0).val < 2 ^ bits)
instance : ExternalResult (IntN bits) where
  fromWord value := Verity.Core.IntN.ofUint256 bits value
  validWords words :=
    bits == 0 || bits ≥ 256 ||
      let w := words.head?.getD 0
      (Verity.Core.IntN.ofUint256 bits w).toUint256 == w
instance : ExternalResult (BytesN bytes) where
  fromWord value := Verity.Core.BytesN.ofUint256 bytes value
  validWords words :=
    bytes ≥ 32 ||
      let w := words.head?.getD 0
      (Verity.Core.BytesN.ofUint256 bytes w).toUint256 == w
instance : ExternalResult Int256 where
  fromWord value := toInt256 value
instance : ExternalResult Address where
  fromWord value := wordToAddress value
  validWords words := decide ((words.head?.getD 0).val < 2 ^ 160)
instance : ExternalResult Bool where
  fromWord value := value != 0
  validWords words := decide ((words.head?.getD 0).val < 2)
instance [ExternalResult α] [ExternalResult β] : ExternalResult (α × β) where
  wordCount := ExternalResult.wordCount (α := α) + ExternalResult.wordCount (α := β)
  fromWord value :=
    (ExternalResult.fromWord value, ExternalResult.fromWord 0)
  fromWords words :=
    let leftCount := ExternalResult.wordCount (α := α)
    (ExternalResult.fromWords (words.take leftCount),
      ExternalResult.fromWords (words.drop leftCount))
  validWords words :=
    let leftCount := ExternalResult.wordCount (α := α)
    ExternalResult.validWords (α := α) (words.take leftCount) &&
      ExternalResult.validWords (α := β) (words.drop leftCount)
instance [ExternalResult α] : ExternalResult (Array α) where
  fromWord value := #[ExternalResult.fromWord value]
  fromWords words :=
    let width := ExternalResult.wordCount (α := α)
    if width == 0 then #[] else
      (List.range (words.length / width)).toArray.map fun i =>
        ExternalResult.fromWords (words.drop (i * width) |>.take width)
  validWords words :=
    let width := ExternalResult.wordCount (α := α)
    if width == 0 then true else
      (List.range (words.length / width)).all fun i =>
        ExternalResult.validWords (α := α) (words.drop (i * width) |>.take width)

namespace Call

/-- First-class external-call result used by executable contract wrappers.
    The compilation-model path lowers `callResult` binds to the same low-level
    try-call wrapper as `tryExternalCall`, while executable tests can inspect
    success and payload as one value. -/
structure Result (α : Type) where
  success : Bool
  returndata : α
  deriving Repr, BEq

namespace Result

def failed (result : Result α) : Bool :=
  !result.success

def payload (result : Result α) : α :=
  result.returndata

end Result

end Call

/-- Deterministic executable stand-in for a linked external call's return
word. Public (not `private`) so specs and tests can state the executable
plane's in-band results and journal entries verbatim. -/
def externalCallStubWord (name : String) (args : List Uint256) : Uint256 :=
  Core.Uint256.ofNat
    (Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stubWord
      name (args.map (fun word => (word : Nat))))

/-- Executable success bit for a linked external call: every linked callee
succeeds except the reserved name `"fail"`, which lets tests exercise the
failure path of `callResult`/`tryExternalCall`. -/
def externalCallStubSuccess (name : String) : Bool :=
  name != "fail"

/-- The journal entry recorded by the EDSL executable plane for one linked
external call. Linked externals are name-keyed (the target address is bound
at link time), so the callee identity lives in `name` and `siteId`/`target`
are zero; the journal position records call order. `calldata` is the exact
argument-word list in call order, so a call with omitted, reordered, or
altered arguments journals a different entry. -/
def linkedCallEntry (name : String) (argWords : List Uint256)
    (control : ExternalCallControl := .success)
    (returndata : List Nat := []) (siteId : Nat := 0) : ExternalCall :=
  { siteId := siteId
    kind := .call
    target := 0
    value := 0
    calldata := argWords.map (fun w => (w : Nat))
    control := control
    returndata := returndata
    name := name }

/-- Address- and value-keyed journal entry for the ETH-aware bind. -/
def linkedCallEntryTo (name : String) (target : Address) (value : Uint256)
    (argWords : List Uint256)
    (control : ExternalCallControl := .success)
    (returndata : List Nat := []) : ExternalCall :=
  { linkedCallEntry name argWords control returndata with
    target := target.toNat
    value := value.val }

/-- Model call site corresponding to one executable linked-call crossing. -/
def linkedCallSite (name : String) (argWords : List Uint256)
    (returnArity : Nat := 0) (kind : Compiler.CompilationModel.DenoteExternalCalls.CallKind := .call)
    (target : Nat := 0) (value : Nat := 0) (stubPrefix : List Nat := [])
    (siteId : Nat := 0) :
    Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
  { siteId, kind, target, value
    calldata := argWords.map (fun word => (word : Nat))
    name, returnArity, stubPrefix, gas := 0 }

/-- Append one entry to the `ContractState.calls` journal. This is the sole
observable-effect primitive of the executable linked-call family; a
subsequent monadic revert rolls the entry back through `Contract.run`'s
snapshot semantics, matching EVM top-level revert observability. -/
def recordLinkedCall (entry : ExternalCall) : Contract Unit := fun state =>
  ContractResult.success () { state with calls := state.calls ++ [entry] }

private abbrev AdversaryModel :=
  Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel
private abbrev ExternalCallResult :=
  Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult

/-- Executable linked-call environment. Link resolution stays separate from
`AdversaryModel`, preserving its ordered decision boundary. -/
structure ExecutableCallContext where
  adversary : AdversaryModel
  resolve : String → Nat → Option Compiler.CompilationModel.DenoteFunctionCalls.LinkedExternal

/-- Bind an explicit adversary while pinning every resolved linked call to
`target = 0` and `value = 0`. This is the registry/executable convenience
boundary: the adversary is live, but link-time callee address and ETH value
are the zero defaults. Callers that need a real target or nonzero value must
supply `resolve` themselves (`ofCallEnv` or a custom context). -/
def ExecutableCallContext.ofAdversary (adv : AdversaryModel) : ExecutableCallContext :=
  { adversary := adv
    resolve := fun _ fallbackSiteId =>
      some { target := 0, value := 0, siteId := fallbackSiteId } }

def ExecutableCallContext.stub : ExecutableCallContext :=
  ExecutableCallContext.ofAdversary .stub

instance : Coe AdversaryModel ExecutableCallContext where
  coe := ExecutableCallContext.ofAdversary

instance : Coe ExecutableCallContext AdversaryModel where
  coe := ExecutableCallContext.adversary

def ExecutableCallContext.ofCallEnv
    (env : Compiler.CompilationModel.DenoteFunctionCalls.CallEnv) : ExecutableCallContext :=
  { adversary := env.adversary
    resolve := fun name _ => env.resolve name }
/-- What a caller re-raises when a typed call it does not catch fails: the
callee's returndata as the post-call buffer holds it, exactly what
`revertReturndata` would copy (the compiled call step forwards the same
buffer): the adversary's exact revert bytes (`post.rawReturndata`) when it gives
them, else the big-endian bytes of its returndata words. -/
def failedCallPayload (post : ContractState) (returndata : List Nat) :
    Verity.Core.RevertPayload :=
  .raw (post.rawReturndata.getD
    (Compiler.CompilationModel.Denote.returndataRevertBytes returndata))

def externalCallResultWord (result : ExternalCallResult) : Uint256 :=
  Core.Uint256.ofNat (result.returndata.head?.getD 0)

/-- Common external calls use the canonical journaled source-level boundary
(`Verity.Core.Model.ContractExternalCall.externalCall`). -/
def commonExternalCall (adv : AdversaryModel)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) :
    Contract ExternalCallResult :=
  Compiler.CompilationModel.DenoteExternalCalls.externalCall adv site

private def resolvedLinkedCall (ctx : ExecutableCallContext) (name : String)
    (args : List Uint256) (arity : Nat)
    (kind : Compiler.CompilationModel.DenoteExternalCalls.CallKind)
    (fallbackSiteId : Nat) : Contract ExternalCallResult := fun state =>
  match ctx.resolve name fallbackSiteId with
  | none => ContractResult.success (.failure []) state
  | some link =>
      let value := if kind == .call then link.value else 0
      match Compiler.CompilationModel.DenoteFunctionCalls.debitSelfBalance state value with
      | none => ContractResult.success (.failure []) { state with returndata := [] }
      | some paid =>
          match (commonExternalCall ctx.adversary
              { linkedCallSite name args arity kind link.target value [] link.siteId with
                gas := paid.selfBalance.val }).run paid with
          | .success result post =>
              match result with
              | .success _ => .success result post
              | .failure _ | .revert _ =>
                  .success result
                    { state with
                      calls := post.calls
                      returndata := post.returndata
                      rawReturndata := post.rawReturndata }
          | .revert message _ => .revert message state

/-- Word `i` of a call's calldata: the memory word at `inOffset + 32 i` with its bytes at or
past `inSize` zeroed, i.e. its low `8 * (32 - kept)` bits cleared, `kept` the bytes of word `i`
below `inSize` (`evmCalldata`). -/
def evmCalldataWord (state : ContractState) (inOffset inSize i : Nat) : Nat :=
  let cut : Nat := 8 * (32 - Nat.min 32 (inSize - 32 * i))
  (state.memory (inOffset + 32 * i)).val / 2 ^ cut * 2 ^ cut

/-- The calldata a raw call sends: exactly the `inSize` memory bytes at `inOffset`, as
32-byte big-endian words with the last one zero-padded (the callee sees nothing past
`inSize`). Over physical memory these are the physical bytes
(`Contracts.ProofKit.evmCalldataWord_byte_physical`). -/
def evmCalldata (state : ContractState) (inOffset inSize : Uint256) : List Nat :=
  (List.range ((inSize.val + 31) / 32)).map (evmCalldataWord state inOffset.val inSize.val)

/-- EVM call output: the first `min outSize (32 * data.length)` returndata bytes. -/
private def evmWriteOutput (state : ContractState) (outOffset outSize : Uint256)
    (data : List Nat) : ContractState :=
  state.copyPhysicalMemory (Compiler.CompilationModel.DenoteMemory.wordListByte data)
    outOffset.val 0 (min outSize.val (32 * data.length))

/-- Executable result of a raw mutable EVM call, with `applyRawCall`'s control flow:
calldata is exactly the `inSize` caller-memory bytes (`evmCalldata`), value is debited
before the adversary runs, successful returndata bytes are copied to the output region
(`evmWriteOutput`, physical memory), and an unfunded call returns bit 0 with an empty
buffer without invoking the adversary. -/
def evmCallWords (adv : AdversaryModel)
    (gas target value inOffset inSize outOffset outSize : Uint256) :
    Contract Uint256 := fun state =>
  match Compiler.CompilationModel.DenoteFunctionCalls.debitSelfBalance state value.val with
  | none =>
      ContractResult.success 0 { state with returndata := [] }
  | some paid =>
      let site : Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
        { siteId := target.val, kind := .call, target := target.val
          value := value.val, calldata := evmCalldata state inOffset inSize
          gas := gas.val }
      match (commonExternalCall adv site).run paid with
      | .success (.success data) post =>
          ContractResult.success 1 (evmWriteOutput post outOffset outSize data)
      | .success (.failure _) post | .success (.revert _) post =>
          ContractResult.success 0
            { state with calls := post.calls, returndata := post.returndata }
      | .revert message _ => ContractResult.revert message state

def evmStaticCallWords (adv : AdversaryModel)
    (gas target inOffset inSize outOffset outSize : Uint256) : Contract Uint256 :=
  fun state =>
    let site : Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
      { siteId := target.val, kind := .staticcall, target := target.val
        value := 0, calldata := evmCalldata state inOffset inSize, gas := gas.val }
    match (commonExternalCall adv site).run state with
    | .success (.success data) post =>
        ContractResult.success 1 (evmWriteOutput post outOffset outSize data)
    | .success (.failure _) post | .success (.revert _) post =>
        ContractResult.success 0
          { state with calls := post.calls, returndata := post.returndata }
    | .revert message _ => ContractResult.revert message state

def evmDelegateCallWords (adv : AdversaryModel)
    (gas target inOffset inSize outOffset outSize : Uint256) : Contract Uint256 :=
  fun state =>
    let site : Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
      { siteId := target.val, kind := .delegatecall, target := target.val
        value := 0, calldata := evmCalldata state inOffset inSize, gas := gas.val }
    match (commonExternalCall adv site).run state with
    | .success (.success data) post =>
        ContractResult.success 1 (evmWriteOutput post outOffset outSize data)
    | .success (.failure _) post | .success (.revert _) post =>
        ContractResult.success 0
          { state with calls := post.calls, returndata := post.returndata }
    | .revert message _ => ContractResult.revert message state

@[simp] theorem commonExternalCall_apply (adv : AdversaryModel)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite)
    (state : ContractState) :
    commonExternalCall adv site state =
      ContractResult.success (adv.result site state)
        { (Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled adv site
            { world := state, gasRemaining := site.gas }).state.world with
          returndata := (adv.result site state).returndata.map
            Compiler.CompilationModel.Denote.wordNormalize
          rawReturndata := adv.rawReturndataAfter site state } := rfl

/-- Expression-position projection used only by non-window `.stub` bodies.
Generated window-opening calls hoist to `externalCallContractWords` so the
adversary observes the live caller state. -/
def externalCallWords {α : Type} [ExternalResult α] (name : String) (args : List Uint256)
    (adv : AdversaryModel := .stub) (arity : Nat := 1) (siteId : Nat := 0) : α :=
  match commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId) defaultState with
  | .success (.success returndata) _ =>
      ExternalResult.fromWord (Core.Uint256.ofNat (returndata.head?.getD 0))
  | .success (.failure _) _ | .success (.revert _) _ =>
      ExternalResult.fromWord (externalCallStubWord name args)
  | .revert _ _ => ExternalResult.fromWord (externalCallStubWord name args)

def externalCallContractWords {α : Type} [ExternalResult α]
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract α := fun state =>
  match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        .success (ExternalResult.fromWords
          ((returndata.take arity).map Core.Uint256.ofNat)) post
      else
        .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalCallContractWordsResolved {α : Type} [ExternalResult α]
    (name : String) (args : List Uint256) (ctx : ExecutableCallContext)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract α := fun state =>
  match (resolvedLinkedCall ctx name args arity .call siteId).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        .success (ExternalResult.fromWords
          ((returndata.take arity).map Core.Uint256.ofNat)) post
      else .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalStaticCallContractWords {α : Type} [ExternalResult α]
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract α := fun state =>
  match (commonExternalCall adv
      (linkedCallSite name args arity .staticcall 0 0 [] siteId)).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        .success (ExternalResult.fromWords
          ((returndata.take arity).map Core.Uint256.ofNat)) post
      else
        .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalStaticCallContractWordsResolved {α : Type} [ExternalResult α]
    (name : String) (args : List Uint256) (ctx : ExecutableCallContext)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract α := fun state =>
  match (resolvedLinkedCall ctx name args arity .staticcall siteId).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        .success (ExternalResult.fromWords
          ((returndata.take arity).map Core.Uint256.ofNat)) post
      else .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

/-- Typed-interface variant whose callee is supplied by the interface value.
Reverts with empty data when any narrow return word violates `ExternalResult.validWords` (#3016). -/
def externalCallContractWordsTo {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : AdversaryModel := .stub) (arity : Nat := 1) (siteId : Nat := 0) :
    Contract α := fun state =>
  match (commonExternalCall adv
      (linkedCallSite name args arity .call target.toNat 0 [] siteId)).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        let words := (returndata.take arity).map Core.Uint256.ofNat
        if ExternalResult.validWords (α := α) words then
          .success (ExternalResult.fromWords words) post
        else .revert .empty state
      else .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalStaticCallContractWordsTo {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : AdversaryModel := .stub) (arity : Nat := 1) (siteId : Nat := 0) :
    Contract α := fun state =>
  match (commonExternalCall adv
      (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId)).run state with
  | .success (.success returndata) post =>
      if arity ≤ returndata.length then
        let words := (returndata.take arity).map Core.Uint256.ofNat
        if ExternalResult.validWords (α := α) words then
          .success (ExternalResult.fromWords words) post
        else .revert .empty state
      else .revert "external call returned malformed data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalCallEffectWords
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (siteId : Nat := 0) : Contract Unit :=
  Verity.bind (commonExternalCall adv (linkedCallSite name args 0 .call 0 0 [] siteId)) fun result =>
    match result with
    | .success _ => pure ()
    | .failure data | .revert data => fun state =>
        ContractResult.revert (failedCallPayload state data) state

def externalCallEffectWordsResolved (name : String) (args : List Uint256)
    (ctx : ExecutableCallContext) (siteId : Nat := 0) : Contract Unit :=
  Verity.bind (resolvedLinkedCall ctx name args 0 .call siteId) fun result =>
    match result with
    | .success _ => pure ()
    | .failure data | .revert data => fun state =>
        ContractResult.revert (failedCallPayload state data) state

def externalStaticCallEffectWords
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (siteId : Nat := 0) : Contract Unit :=
  Verity.bind (commonExternalCall adv
      (linkedCallSite name args 0 .staticcall 0 0 [] siteId)) fun result =>
    match result with
    | .success _ => pure ()
    | .failure data | .revert data => fun state =>
        ContractResult.revert (failedCallPayload state data) state

def externalStaticCallEffectWordsResolved (name : String) (args : List Uint256)
    (ctx : ExecutableCallContext) (siteId : Nat := 0) : Contract Unit :=
  Verity.bind (resolvedLinkedCall ctx name args 0 .staticcall siteId) fun result =>
    match result with
    | .success _ => pure ()
    | .failure data | .revert data => fun state =>
        ContractResult.revert (failedCallPayload state data) state

def externalCallEffectWordsTo (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel := .stub) (siteId : Nat := 0) :
    Contract Unit := fun state =>
  if state.codeSize target.toNat = 0 then
    ContractResult.revert .empty state
  else
    match (commonExternalCall adv
        (linkedCallSite name args 0 .call target.toNat 0 [] siteId)).run state with
    | .success (.success _) post => ContractResult.success () post
    | .success (.failure data) post | .success (.revert data) post =>
        ContractResult.revert (failedCallPayload post data) state
    | .revert message _ => ContractResult.revert message state

def externalStaticCallEffectWordsTo (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel := .stub) (siteId : Nat := 0) :
    Contract Unit := fun state =>
  if state.codeSize target.toNat = 0 then
    ContractResult.revert .empty state
  else
    match (commonExternalCall adv
        (linkedCallSite name args 0 .staticcall target.toNat 0 [] siteId)).run state with
    | .success (.success _) post => ContractResult.success () post
    | .success (.failure data) post | .success (.revert data) post =>
        ContractResult.revert (failedCallPayload post data) state
    | .revert message _ => ContractResult.revert message state

@[simp] theorem externalCallEffectWordsTo_no_code_reverts (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel) (siteId : Nat) (s : ContractState)
    (hcode : s.codeSize target.toNat = 0) :
    externalCallEffectWordsTo name target args adv siteId s = .revert .empty s := by
  simp [externalCallEffectWordsTo, hcode]

@[simp] theorem externalStaticCallEffectWordsTo_no_code_reverts (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel) (siteId : Nat) (s : ContractState)
    (hcode : s.codeSize target.toNat = 0) :
    externalStaticCallEffectWordsTo name target args adv siteId s = .revert .empty s := by
  simp [externalStaticCallEffectWordsTo, hcode]

theorem externalCallEffectWordsTo_code_of_success (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel) (siteId : Nat) (s s' : ContractState)
    (h : externalCallEffectWordsTo name target args adv siteId s = .success () s') :
    s.codeSize target.toNat ≠ 0 := by
  intro hzero
  rw [externalCallEffectWordsTo_no_code_reverts name target args adv siteId s hzero] at h
  cases h

theorem externalStaticCallEffectWordsTo_code_of_success (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel) (siteId : Nat) (s s' : ContractState)
    (h : externalStaticCallEffectWordsTo name target args adv siteId s = .success () s') :
    s.codeSize target.toNat ≠ 0 := by
  intro hzero
  rw [externalStaticCallEffectWordsTo_no_code_reverts name target args adv siteId s hzero] at h
  cases h

theorem statePreserving_externalStaticCallEffectWordsTo (name : String) (target : Address)
    (args : List Uint256) (adv : AdversaryModel) (siteId : Nat) :
    Verity.Specs.StatePreserving (externalStaticCallEffectWordsTo name target args adv siteId) := by
  intro s _ s' h
  unfold externalStaticCallEffectWordsTo at h
  by_cases hcode : s.codeSize target.toNat = 0
  · simp [hcode] at h
  · simp only [hcode, ite_false, Contract.run, commonExternalCall_apply,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
      (show (linkedCallSite name args 0 .staticcall target.toNat 0 [] siteId).kind = .staticcall
        from rfl)] at h
    cases hres : adv.result (linkedCallSite name args 0 .staticcall target.toNat 0 [] siteId) s with
    | failure _ => simp only [hres] at h; cases h
    | «revert» _ => simp only [hres] at h; cases h
    | success _ =>
        simp only [hres] at h
        injection h with _ hs'
        subst hs'
        exact ⟨Verity.Specs.sameAllStorage_rfl _, Verity.Specs.sameContext_rfl _, rfl, rfl⟩

macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_externalStaticCallEffectWordsTo _ _ _ _ _)

/-! ### ABI-frame typed-interface calls (`Bytes` arguments, `(Bool, Bytes)` returns)

A typed-interface call whose method takes a `Bytes` argument, or returns
`(Bool, Bytes)`, journals its exact Solidity calldata: the 4-byte selector
followed by the standard ABI head/tail encoding of its arguments
(`Compiler.Proofs.AbiEncoding.abiEncodeArgs`), as a list of byte values
(`abiCallBytes`). The compiled call (`Compiler.Modules.Calls.abiCallModule`)
sends the same bytes; that link is the `external_call_abi_interface`
assumption, like every typed-interface call module.

The executable plane's returndata stays word-granular (the adversary answers a
list of words, as for every other call); a `(Bool, Bytes)` return is decoded
from those words' bytes with Solidity's checks (`decodeBoolBytes?`). -/

/-- One argument of an ABI-encoded call: a static word or a dynamic `bytes`. -/
inductive AbiCallArg where
  | word (value : Uint256)
  | bytes (value : ByteArray)

/-- Big-endian 32-byte encoding of a word, reduced modulo `2^256`. -/
def abiWordBytes (value : Nat) : List Nat :=
  (List.range 32).map fun i => value / 256 ^ (31 - i) % 256

/-- The big-endian word of the 32 bytes of `bytes` starting at `offset`; bytes
past the end read as zero. -/
def abiReadWord (bytes : List Nat) (offset : Nat) : Nat :=
  (List.range 32).foldl (fun acc j => acc * 256 + bytes.getD (offset + j) 0) 0

/-- The ABI data words of a byte string: 32-byte chunks, the last one
right-zero-padded (`AbiEncoding.AbiBytes.dataWords`). -/
def abiBytesDataWords (bytes : List Nat) : List Nat :=
  (List.range ((bytes.length + 31) / 32)).map fun i => abiReadWord bytes (32 * i)

/-- The byte values of a `ByteArray`. -/
def byteArrayValues (data : ByteArray) : List Nat :=
  data.data.toList.map UInt8.toNat

/-- A `ByteArray` from byte values (each reduced modulo 256). -/
def byteArrayOfValues (bytes : List Nat) : ByteArray :=
  ⟨(bytes.map UInt8.ofNat).toArray⟩

/-- The argument as an `AbiEncoding.AbiArg`: a word is a `uint256` head, a
`bytes` value its length and packed data words. -/
def AbiCallArg.toAbiArg : AbiCallArg → Compiler.Proofs.AbiEncoding.AbiArg
  | .word value => .scalar .uint256 value.val
  | .bytes value =>
      .bytes { byteLength := value.size
               dataWords := abiBytesDataWords (byteArrayValues value) }

/-- Solidity's `abi.encodeWithSelector(selector, args...)`, as byte values: the
low four bytes of `selector`, then the head/tail ABI encoding of `args`. -/
def abiCallBytes (selector : Nat) (args : List AbiCallArg) : List Nat :=
  (abiWordBytes selector).drop 28 ++
    (Compiler.Proofs.AbiEncoding.abiEncodeArgs (args.map AbiCallArg.toAbiArg)).flatMap
      abiWordBytes

/-- `abiEncodeCall selector [items]` in contract code: the `Bytes` value
`abi.encodeWithSelector(selector, items...)`. -/
def abiEncodeCall (selector : Nat) (args : List AbiCallArg) : ByteArray :=
  byteArrayOfValues (abiCallBytes selector args)

/-- `emptyBytes` in contract code: Solidity's `""` as a `bytes` argument. -/
def emptyBytes : ByteArray := ByteArray.empty

/-- The selector named by a word: the word itself when below `2^32`, else its
high four bytes (a `bytes4` selector stored left-aligned in a `Bytes32`). -/
def abiSelectorOfWord (word : Nat) : Nat :=
  if word < 2 ^ 32 then word else word / 2 ^ 224

/-- Decode a Solidity `(bool, bytes)` return from returndata bytes with solc's
checks: at least two head words, a boolean word in `{0, 1}`, an offset below
`2^64` whose length word fits, a length below `2^64` whose data fits. Any
failure is `none` (the compiled call reverts with empty data). -/
def decodeBoolBytesFromBytes? (data : List Nat) : Option (Bool × ByteArray) :=
  let size := data.length
  let flag := abiReadWord data 0
  let offset := abiReadWord data 32
  let length := abiReadWord data offset
  if size < 64 then none
  else if 1 < flag then none
  else if 2 ^ 64 - 1 < offset then none
  else if size < offset + 32 then none
  else if 2 ^ 64 - 1 < length then none
  else if size < offset + 32 + length then none
  else some (flag == 1, byteArrayOfValues ((data.drop (offset + 32)).take length))

/-- `decodeBoolBytesFromBytes?` over the adversary's word-granular returndata. -/
def decodeBoolBytes? (returndata : List Nat) : Option (Bool × ByteArray) :=
  decodeBoolBytesFromBytes? (returndata.flatMap abiWordBytes)

/-- `bytesWord data k` in contract code: the big-endian word of `data` at byte
offset `32 * k`, zero-padded past the end. -/
def bytesWord (data : ByteArray) (index : Uint256) : Uint256 :=
  Core.Uint256.ofNat (abiReadWord (byteArrayValues data) (32 * index.val))

/-- `revertBytes data` in contract code reverts with exactly `data` as revert
data, as the compiled `revert(ptr, len)` does (`test/InterfaceBytesCallSmoke.t.sol`). -/
def revertBytes (data : ByteArray) : Contract Unit := fun state =>
  ContractResult.revert (.raw data.data.toList) state

/-- The call site of an ABI-frame typed call: `calldata` is `abiCallBytes`. -/
def abiCallSite (name : String) (target : Address) (selector : Nat)
    (args : List AbiCallArg) (isStatic : Bool) (returnArity siteId : Nat) :
    Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
  { siteId, kind := if isStatic then .staticcall else .call, target := target.toNat
    value := 0, calldata := abiCallBytes selector args, name, returnArity
    stubPrefix := [], gas := 0 }

/-- ABI-frame typed call with static word returns (`arity` words, decoded as
`α`); `arity = 0` is a call without return, which reverts with empty data
before the call when `state.codeSize target.toNat = 0` (#3015). A failed call
reverts. -/
def externalCallAbiTo {α : Type} [ExternalResult α]
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool := false) (arity : Nat := 1)
    (siteId : Nat := 0) : Contract α := fun state =>
  if arity = 0 ∧ state.codeSize target.toNat = 0 then
    .revert .empty state
  else
    match (commonExternalCall ctx.adversary
        (abiCallSite name target selector args isStatic arity siteId)).run state with
    | .success (.success returndata) post =>
        if arity ≤ returndata.length then
          let words := (returndata.take arity).map Core.Uint256.ofNat
          if ExternalResult.validWords (α := α) words then
            .success (ExternalResult.fromWords words) post
          else .revert .empty state
        else .revert "external call returned malformed data" state
    | .success (.failure _) _ | .success (.revert _) _ =>
        .revert "external call failed" state
    | .revert message _ => .revert message state

/-- ABI-frame typed call returning Solidity `(bool, bytes)`: the adversary's
returndata is decoded by `decodeBoolBytes?`; malformed returndata or a failed
call reverts. -/
def externalCallAbiBoolBytesTo
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool := false) (siteId : Nat := 0) :
    Contract (Bool × ByteArray) := fun state =>
  match (commonExternalCall ctx.adversary
      (abiCallSite name target selector args isStatic 0 siteId)).run state with
  | .success (.success returndata) post =>
      match decodeBoolBytes? returndata with
      | some decoded => .success decoded post
      | none => .revert "external call returned malformed data" state
  | .success (.failure _) _ | .success (.revert _) _ =>
      .revert "external call failed" state
  | .revert message _ => .revert message state

/-- One ABI-frame call appends exactly one journal entry, whose calldata is the
call's ABI bytes, `abiCallBytes selector args`. -/
theorem abiCallSite_journal (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel)
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (isStatic : Bool) (returnArity siteId : Nat) (s : ContractState) :
    let site := abiCallSite name target selector args isStatic returnArity siteId
    ((commonExternalCall adv site).run s).snd.calls =
        s.calls ++ [Compiler.CompilationModel.DenoteExternalCalls.journalEntry site
          (adv.result site s)] ∧
      (Compiler.CompilationModel.DenoteExternalCalls.journalEntry site
          (adv.result site s)).calldata = abiCallBytes selector args :=
  ⟨Compiler.CompilationModel.DenoteExternalCalls.externalCall_calls _ _ _, rfl⟩

/-- A successful `externalCallAbiBoolBytesTo` leaves exactly one new journal
entry, carrying the ABI bytes of the call and its target. -/
theorem externalCallAbiBoolBytesTo_journal
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool) (siteId : Nat)
    (s s' : ContractState) (v : Bool × ByteArray)
    (h : externalCallAbiBoolBytesTo name target selector args ctx isStatic siteId s =
      .success v s') :
    ∃ entry, s'.calls = s.calls ++ [entry] ∧
      entry.calldata = abiCallBytes selector args ∧ entry.target = target.toNat := by
  unfold externalCallAbiBoolBytesTo at h
  have hj := abiCallSite_journal ctx.adversary name target selector args isStatic 0 siteId s
  dsimp only at hj
  revert h
  generalize hrun : (commonExternalCall ctx.adversary
    (abiCallSite name target selector args isStatic 0 siteId)).run s = r
  rw [hrun] at hj
  intro h
  rcases r with ⟨res, post⟩ | ⟨_, _⟩
  · rcases res with data | _ | _
    · cases hdec : decodeBoolBytes? data with
      | none => simp [hdec] at h
      | some decoded =>
          simp only [hdec, ContractResult.success.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨_, hj.1, hj.2, rfl⟩
    · cases h
    · cases h
  · cases h

@[simp] theorem externalCallAbiTo_void_no_code_reverts {α : Type} [ExternalResult α]
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool) (siteId : Nat) (s : ContractState)
    (hcode : s.codeSize target.toNat = 0) :
    externalCallAbiTo (α := α) name target selector args ctx isStatic 0 siteId s =
      .revert .empty s := by
  simp [externalCallAbiTo, hcode]

theorem externalCallAbiTo_code_of_void_success {α : Type} [ExternalResult α]
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool) (siteId : Nat)
    (s s' : ContractState) (v : α)
    (h : externalCallAbiTo name target selector args ctx isStatic 0 siteId s = .success v s') :
    s.codeSize target.toNat ≠ 0 := by
  intro hzero
  rw [externalCallAbiTo_void_no_code_reverts name target selector args ctx isStatic siteId s hzero]
    at h
  cases h

theorem statePreserving_externalCallAbiTo_static {α : Type} [ExternalResult α]
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (arity siteId : Nat) :
    Verity.Specs.StatePreserving
      (externalCallAbiTo (α := α) name target selector args ctx true arity siteId) := by
  intro s _ s' h
  unfold externalCallAbiTo at h
  by_cases hguard : arity = 0 ∧ s.codeSize target.toNat = 0
  · simp [hguard] at h
  · simp only [hguard, ite_false, Contract.run, commonExternalCall_apply,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
      (show (abiCallSite name target selector args true arity siteId).kind = .staticcall
        from rfl)] at h
    cases hres : ctx.adversary.result (abiCallSite name target selector args true arity siteId) s with
    | failure _ => simp only [hres] at h; cases h
    | «revert» _ => simp only [hres] at h; cases h
    | success data =>
        simp only [hres] at h
        by_cases harity : arity ≤ data.length
        · simp only [harity, ite_true] at h
          by_cases hvalid : ExternalResult.validWords (α := α)
              ((data.take arity).map Core.Uint256.ofNat) = true
          · simp only [hvalid, ite_true, ContractResult.success.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨Verity.Specs.sameAllStorage_rfl _, Verity.Specs.sameContext_rfl _, rfl, rfl⟩
          · simp only [hvalid] at h
            cases h
        · simp only [harity, ite_false] at h
          cases h

macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| with_reducible exact Contracts.statePreserving_externalCallAbiTo_static _ _ _ _ _ _ _)

/-- A successful `externalCallAbiTo` leaves exactly one new journal entry,
carrying the ABI bytes of the call and its target. -/
theorem externalCallAbiTo_journal {α : Type} [ExternalResult α]
    (name : String) (target : Address) (selector : Nat) (args : List AbiCallArg)
    (ctx : ExecutableCallContext) (isStatic : Bool) (arity siteId : Nat)
    (s s' : ContractState) (v : α)
    (h : externalCallAbiTo name target selector args ctx isStatic arity siteId s =
      .success v s') :
    ∃ entry, s'.calls = s.calls ++ [entry] ∧
      entry.calldata = abiCallBytes selector args ∧ entry.target = target.toNat := by
  unfold externalCallAbiTo at h
  split at h; · cases h
  have hj := abiCallSite_journal ctx.adversary name target selector args isStatic arity siteId s
  dsimp only at hj
  revert h
  generalize hrun : (commonExternalCall ctx.adversary
    (abiCallSite name target selector args isStatic arity siteId)).run s = r
  rw [hrun] at hj
  intro h
  rcases r with ⟨res, post⟩ | ⟨_, _⟩
  · rcases res with data | _ | _ <;> try cases h
    dsimp only at h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨_, hj.1, hj.2, rfl⟩
  · cases h

/-! ### Faithful responders for `deferred` linked contracts (G15)

A `linked_contracts name : IFace := deferred` binding keeps the ABI external
call in the executable plane, answered by the threaded `ExecutableCallContext`.
`withViewLinks` is the faithful responder for static (view) typed calls: the
selected call sites are answered by running a linked Verity body in a view hop
(`Contract.hopCallView`) at the call-site target, so the caller observes
exactly the words the linked body returns and keeps its own storage. -/

/-- Answer selected `staticcall` sites by running a linked body in a view hop.
`links site.name target = some body` selects the site (`site.name` is the typed
interface name `"IFace.method"`, `target` the call-site target address, so one
interface called on different addresses can be answered by different bodies); `body` receives the site calldata words
(the ABI-flattened arguments) and returns the ABI result words. A reverting
body answers `.revert []` and its payload's exact bytes (`revertBytes`), which the
caller re-raises. Every other site (mutable calls, unlinked names) is
answered by `base`. State transition and gas stay `base`'s (a static call never
commits a transition). -/
def _root_.Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) : AdversaryModel :=
  { base with
    result := fun site state =>
      match site.kind, links site.name (Verity.Core.Address.ofNat site.target) with
      | .staticcall, some body =>
          match Contract.hopCallView (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success words _ => .success (words.map Core.Uint256.val)
          | .revert _ _ => .revert []
      | _, _ => base.result site state
    revertBytes := fun site state =>
      match site.kind, links site.name (Verity.Core.Address.ofNat site.target) with
      | .staticcall, some body =>
          match Contract.hopCallView (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success _ _ => none
          | .revert payload _ => some payload.encode
      | _, _ => base.revertBytes site state }

/-- Context-level `withViewLinks`: link resolution is unchanged. -/
def ExecutableCallContext.withViewLinks (ctx : ExecutableCallContext)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) :
    ExecutableCallContext :=
  { ctx with adversary := ctx.adversary.withViewLinks links }

@[simp] theorem ExecutableCallContext.withViewLinks_adversary (ctx : ExecutableCallContext)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) :
    (ctx.withViewLinks links).adversary = ctx.adversary.withViewLinks links := rfl

/-- Adapt a single-word typed view body (e.g. a generated `B.value`) to a link. -/
def viewLinkWord (body : Contract Uint256) : List Uint256 → Contract (List Uint256) :=
  fun _ => Verity.bind body fun v => Verity.pure [v]

private theorem uint256_ofNat_val (w : Uint256) : Core.Uint256.ofNat w.val = w := by
  apply Core.Uint256.ext
  exact Nat.mod_eq_of_lt w.isLt

private theorem address_ofNat_toNat (a : Address) : Verity.Core.Address.ofNat a.toNat = a := by
  apply Verity.Core.Address.ext
  exact Nat.mod_eq_of_lt a.isLt

private theorem map_ofNat_val (ws : List Uint256) :
    (ws.map Core.Uint256.val).map Core.Uint256.ofNat = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, uint256_ofNat_val, ih]

private theorem linkedCallSite_calldata_ofNat (name : String) (args : List Uint256)
    (arity : Nat) (kind : Compiler.CompilationModel.DenoteExternalCalls.CallKind) (target value : Nat) (pre : List Nat) (siteId : Nat) :
    (linkedCallSite name args arity kind target value pre siteId).calldata.map
      Core.Uint256.ofNat = args := by
  induction args with
  | nil => rfl
  | cons w ws ih =>
      simp only [linkedCallSite] at ih ⊢
      simpa [uint256_ofNat_val] using ih

private theorem linkedCallSite_proj (name : String) (args : List Uint256)
    (arity : Nat) (kind : Compiler.CompilationModel.DenoteExternalCalls.CallKind) (target value : Nat) (pre : List Nat) (siteId : Nat) :
    (linkedCallSite name args arity kind target value pre siteId).kind = kind ∧
    (linkedCallSite name args arity kind target value pre siteId).name = name ∧
    (linkedCallSite name args arity kind target value pre siteId).target = target :=
  ⟨rfl, rfl, rfl⟩

/-- Fidelity of `withViewLinks` (G15). For a static typed call whose name is
linked to `body`, if the view hop of `body args` into `target` succeeds with
`words` and the declared arity fits, the typed call returns exactly the decoding
of the first `arity` hop words, and the caller's storage is unchanged. -/
theorem externalStaticCallContractWordsTo_withViewLinks {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (words : List Uint256) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCallView target (body args) s = ContractResult.success words s')
    (harity : arity ≤ words.length)
    (hvalid : ExternalResult.validWords (α := α) (words.take arity) = true := by rfl) :
    ∃ post,
      (externalStaticCallContractWordsTo (α := α) name target args
          (base.withViewLinks links) arity siteId).run s =
        ContractResult.success (ExternalResult.fromWords (words.take arity)) post ∧
      post.storageWords = s.storageWords := by
  have hres :
      (base.withViewLinks links).result
          (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s =
        .success (words.map Core.Uint256.val) := by
    simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
      linkedCallSite_calldata_ofNat, (linkedCallSite_proj ..).1, (linkedCallSite_proj ..).2.1,
      (linkedCallSite_proj ..).2.2, hlink, address_ofNat_toNat, hhop]
  refine ⟨{ (Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled
      (base.withViewLinks links)
      (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId)
      { world := s, gasRemaining := 0 }).state.world with
      returndata := (words.map Core.Uint256.val).map
        Compiler.CompilationModel.Denote.wordNormalize
      rawReturndata := none }, ?_, ?_⟩
  · have hlen : arity ≤ (words.map Core.Uint256.val).length := by simpa using harity
    simp only [externalStaticCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
      ite_eq_left hlen, ← List.map_take, map_ofNat_val, hvalid, ite_true,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded]
    rfl
  · rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled_world,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall_staticcall_world _ _ _ rfl]

/-- A reverting linked view body makes the typed static call revert with the
caller state restored (the ABI path treats a callee revert as a failed call),
re-raising the linked body's payload bytes exactly. -/
theorem externalStaticCallContractWordsTo_withViewLinks_revert {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (msg : Verity.Core.RevertPayload) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCallView target (body args) s = ContractResult.revert msg s') :
    (externalStaticCallContractWordsTo (α := α) name target args
        (base.withViewLinks links) arity siteId).run s =
      ContractResult.revert (.raw msg.encode) s := by
  have hres :
      (base.withViewLinks links).result
          (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s =
        .revert [] := by
    simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
      linkedCallSite_calldata_ofNat, (linkedCallSite_proj ..).1, (linkedCallSite_proj ..).2.1,
      (linkedCallSite_proj ..).2.2, hlink, address_ofNat_toNat, hhop]
  have hraw :
      (base.withViewLinks links).revertBytes
          (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s =
        some msg.encode := by
    simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks,
      linkedCallSite_calldata_ofNat, (linkedCallSite_proj ..).1, (linkedCallSite_proj ..).2.1,
      (linkedCallSite_proj ..).2.2, hlink, address_ofNat_toNat, hhop]
  simp only [externalStaticCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
    failedCallPayload,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded, hraw]
  rfl

/-! ### Mutable linked responders for `deferred` bindings

`withLinks` extends `withViewLinks` to state-changing typed calls. A selected
`.call` site runs the linked body in `Contract.hopCall` at the call-site
target (CALL-shaped frame: `sender := caller`, `thisAddress := target`,
`msgValue := 0`; storage namespaced per target). On success the site answers
`.success words` and the committed transition is the post-hop state (callee
writes parked under the target's namespace, caller context restored); the
journaled call boundary then appends exactly one entry for the site. A
reverting body answers `.revert []` with its payload's bytes as `revertBytes`,
so the caller rolls back to the pre-call state and the typed call re-raises the
linked body's payload bytes exactly (the ABI path treats a callee revert as a
failed call). Selected `.staticcall` sites behave
exactly as under `withViewLinks`. -/

/-- Answer selected typed call sites (`links site.name target = some body`) by
running `body` at the runtime target: `.staticcall` in `Contract.hopCallView`,
`.call` in `Contract.hopCall` (commit on success, rollback on revert). Every
other site (delegatecalls, unlinked names/targets) is answered by `base`. -/
def _root_.Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) : AdversaryModel :=
  { base with
    stateTransition := fun site state =>
      match site.kind, links site.name (Verity.Core.Address.ofNat site.target) with
      | .call, some body =>
          match Contract.hopCall (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success _ post => post
          | .revert _ _ => state
      | _, _ => base.stateTransition site state
    result := fun site state =>
      match site.kind, links site.name (Verity.Core.Address.ofNat site.target) with
      | .staticcall, some body =>
          match Contract.hopCallView (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success words _ => .success (words.map Core.Uint256.val)
          | .revert _ _ => .revert []
      | .call, some body =>
          match Contract.hopCall (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success words _ => .success (words.map Core.Uint256.val)
          | .revert _ _ => .revert []
      | _, _ => base.result site state
    revertBytes := fun site state =>
      match site.kind, links site.name (Verity.Core.Address.ofNat site.target) with
      | .staticcall, some body =>
          match Contract.hopCallView (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success _ _ => none
          | .revert payload _ => some payload.encode
      | .call, some body =>
          match Contract.hopCall (Verity.Core.Address.ofNat site.target)
              (body (site.calldata.map Core.Uint256.ofNat)) state with
          | .success _ _ => none
          | .revert payload _ => some payload.encode
      | _, _ => base.revertBytes site state }

/-- Context-level `withLinks`: link resolution is unchanged. -/
def ExecutableCallContext.withLinks (ctx : ExecutableCallContext)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) :
    ExecutableCallContext :=
  { ctx with adversary := ctx.adversary.withLinks links }

@[simp] theorem ExecutableCallContext.withLinks_adversary (ctx : ExecutableCallContext)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256))) :
    (ctx.withLinks links).adversary = ctx.adversary.withLinks links := rfl

/-- Adapt a state-changing body without return values (e.g. a generated
`Token.mint to amount`) to a link answering no words. -/
def linkUnit (body : Contract Unit) : List Uint256 → Contract (List Uint256) :=
  fun _ => Verity.bind body fun _ => Verity.pure []

/-- Adapt a single-word state-changing body to a link. -/
def linkWord (body : Contract Uint256) : List Uint256 → Contract (List Uint256) :=
  viewLinkWord body

private theorem withLinks_call_result
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (hlink : links name target = some body) :
    (base.withLinks links).result (linkedCallSite name args arity .call target.toNat 0 [] siteId) s =
        (match Contract.hopCall target (body args) s with
          | .success words _ => .success (words.map Core.Uint256.val)
          | .revert _ _ => .revert []) ∧
    (base.withLinks links).stateTransition
        (linkedCallSite name args arity .call target.toNat 0 [] siteId) s =
        (match Contract.hopCall target (body args) s with
          | .success _ post => post
          | .revert _ _ => s) := by
  constructor <;>
    simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      linkedCallSite_calldata_ofNat, (linkedCallSite_proj ..).1, (linkedCallSite_proj ..).2.1,
      (linkedCallSite_proj ..).2.2, hlink, address_ofNat_toNat]

private theorem withLinks_call_revertBytes
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (hlink : links name target = some body) :
    (base.withLinks links).revertBytes
        (linkedCallSite name args arity .call target.toNat 0 [] siteId) s =
      (match Contract.hopCall target (body args) s with
        | .success _ _ => none
        | .revert payload _ => some payload.encode) := by
  simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
    linkedCallSite_calldata_ofNat, (linkedCallSite_proj ..).1, (linkedCallSite_proj ..).2.1,
    (linkedCallSite_proj ..).2.2, hlink, address_ofNat_toNat]

/-- Fidelity of `withLinks` for a state-changing typed call with results. If
the call is linked to `body` and the hop of `body args` into `target`
succeeds with `words` and post-hop state `s'`, the typed call returns the
decoding of the first `arity` words and commits `s'` (callee writes under the
target's namespace), with exactly one journal entry appended to the caller's
pre-call journal and the hop words as returndata. -/
theorem externalCallContractWordsTo_withLinks {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (words : List Uint256) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCall target (body args) s = ContractResult.success words s')
    (harity : arity ≤ words.length)
    (hvalid : ExternalResult.validWords (α := α) (words.take arity) = true := by rfl) :
    (externalCallContractWordsTo (α := α) name target args
        (base.withLinks links) arity siteId).run s =
      ContractResult.success (ExternalResult.fromWords (words.take arity))
        { s' with
          calls := s.calls ++
            [Compiler.CompilationModel.DenoteExternalCalls.journalEntry
              (linkedCallSite name args arity .call target.toNat 0 [] siteId)
              (.success (words.map Core.Uint256.val))]
          returndata := (words.map Core.Uint256.val).map
            Compiler.CompilationModel.Denote.wordNormalize
          rawReturndata := none } := by
  obtain ⟨hres, htr⟩ := withLinks_call_result base links name target args arity siteId s body hlink
  simp only [hhop] at hres htr
  have hlen : arity ≤ (words.map Core.Uint256.val).length := by simpa using harity
  simp only [externalCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
    ite_eq_left hlen, ← List.map_take, map_ofNat_val, hvalid, ite_true,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall, (linkedCallSite_proj ..).1, htr,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded]
  rfl

/-- A reverting linked mutable body makes the typed call revert with the
caller state restored (callee writes rolled back), re-raising the linked body's
payload bytes exactly. -/
theorem externalCallContractWordsTo_withLinks_revert {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (msg : Verity.Core.RevertPayload) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCall target (body args) s = ContractResult.revert msg s') :
    (externalCallContractWordsTo (α := α) name target args
        (base.withLinks links) arity siteId).run s =
      ContractResult.revert (.raw msg.encode) s := by
  obtain ⟨hres, _⟩ := withLinks_call_result base links name target args arity siteId s body hlink
  have hraw := withLinks_call_revertBytes base links name target args arity siteId s body hlink
  simp only [hhop] at hres hraw
  simp only [externalCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
    failedCallPayload,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded, hraw]
  rfl

/-- Fidelity of `withLinks` for a state-changing typed call without results
(`t.mint to amount`) when the target holds deployed code (`s.codeSize target.toNat ≠ 0`):
a successful linked hop commits its post state `s'` with one journal entry appended. -/
theorem externalCallEffectWordsTo_withLinks
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (words : List Uint256) (s' : ContractState)
    (hcode : s.codeSize target.toNat ≠ 0)
    (hlink : links name target = some body)
    (hhop : Contract.hopCall target (body args) s = ContractResult.success words s') :
    (externalCallEffectWordsTo name target args (base.withLinks links) siteId).run s =
      ContractResult.success ()
        { s' with
          calls := s.calls ++
            [Compiler.CompilationModel.DenoteExternalCalls.journalEntry
              (linkedCallSite name args 0 .call target.toNat 0 [] siteId)
              (.success (words.map Core.Uint256.val))]
          returndata := (words.map Core.Uint256.val).map
            Compiler.CompilationModel.Denote.wordNormalize
          rawReturndata := none } := by
  obtain ⟨hres, htr⟩ := withLinks_call_result base links name target args 0 siteId s body hlink
  simp only [hhop] at hres htr
  simp only [externalCallEffectWordsTo, hcode, ite_false, Contract.run, commonExternalCall_apply,
    hres, Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall, (linkedCallSite_proj ..).1, htr,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded]
  rfl

/-- A reverting linked mutable effect body on a deployed target (`s.codeSize target.toNat ≠ 0`)
makes the typed call revert with the caller state restored, re-raising the linked body's
payload bytes exactly. -/
theorem externalCallEffectWordsTo_withLinks_revert
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (msg : Verity.Core.RevertPayload) (s' : ContractState)
    (hcode : s.codeSize target.toNat ≠ 0)
    (hlink : links name target = some body)
    (hhop : Contract.hopCall target (body args) s = ContractResult.revert msg s') :
    (externalCallEffectWordsTo name target args (base.withLinks links) siteId).run s =
      ContractResult.revert (.raw msg.encode) s := by
  obtain ⟨hres, _⟩ := withLinks_call_result base links name target args 0 siteId s body hlink
  have hraw := withLinks_call_revertBytes base links name target args 0 siteId s body hlink
  simp only [hhop] at hres hraw
  simp only [externalCallEffectWordsTo, hcode, ite_false, Contract.run, commonExternalCall_apply,
    hres, failedCallPayload,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded, hraw]
  rfl

/-- On static sites `withLinks` answers exactly as `withViewLinks`. -/
theorem withLinks_result_staticcall
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hkind : site.kind = .staticcall) :
    (base.withLinks links).result site s = (base.withViewLinks links).result site s := by
  simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks, hkind]
  cases links site.name (Verity.Core.Address.ofNat site.target) <;> rfl

/-- On static sites `withLinks` supplies the same revert bytes as `withViewLinks`. -/
theorem withLinks_revertBytes_staticcall
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hkind : site.kind = .staticcall) :
    (base.withLinks links).revertBytes site s =
      (base.withViewLinks links).revertBytes site s := by
  simp only [Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withViewLinks, hkind]
  cases links site.name (Verity.Core.Address.ofNat site.target) <;> rfl

/-- Fidelity of `withLinks` for static typed calls (same as
`externalStaticCallContractWordsTo_withViewLinks`). -/
theorem externalStaticCallContractWordsTo_withLinks {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (words : List Uint256) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCallView target (body args) s = ContractResult.success words s')
    (harity : arity ≤ words.length)
    (hvalid : ExternalResult.validWords (α := α) (words.take arity) = true := by rfl) :
    ∃ post,
      (externalStaticCallContractWordsTo (α := α) name target args
          (base.withLinks links) arity siteId).run s =
        ContractResult.success (ExternalResult.fromWords (words.take arity)) post ∧
      post.storageWords = s.storageWords := by
  have hres := withLinks_result_staticcall base links
    (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s rfl
  have hraw := withLinks_revertBytes_staticcall base links
    (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s rfl
  obtain ⟨post, hrun, hpost⟩ := externalStaticCallContractWordsTo_withViewLinks (α := α) base links
    name target args arity siteId s body words s' hlink hhop harity hvalid
  refine ⟨post, ?_, hpost⟩
  rw [← hrun]
  simp only [externalStaticCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter, hraw,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall, (linkedCallSite_proj ..).1]

/-- A reverting linked view body makes the typed static call revert with the
caller state restored, re-raising the linked body's payload bytes exactly. -/
theorem externalStaticCallContractWordsTo_withLinks_revert {α : Type} [ExternalResult α]
    (base : AdversaryModel)
    (links : String → Address → Option (List Uint256 → Contract (List Uint256)))
    (name : String) (target : Address) (args : List Uint256) (arity siteId : Nat)
    (s : ContractState) (body : List Uint256 → Contract (List Uint256))
    (msg : Verity.Core.RevertPayload) (s' : ContractState)
    (hlink : links name target = some body)
    (hhop : Contract.hopCallView target (body args) s = ContractResult.revert msg s') :
    (externalStaticCallContractWordsTo (α := α) name target args
        (base.withLinks links) arity siteId).run s =
      ContractResult.revert (.raw msg.encode) s := by
  have hres := withLinks_result_staticcall base links
    (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s rfl
  have hraw := withLinks_revertBytes_staticcall base links
    (linkedCallSite name args arity .staticcall target.toNat 0 [] siteId) s rfl
  rw [← externalStaticCallContractWordsTo_withViewLinks_revert (α := α) base links name target
    args arity siteId s body msg s' hlink hhop]
  simp only [externalStaticCallContractWordsTo, Contract.run, commonExternalCall_apply, hres,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter, hraw,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall, (linkedCallSite_proj ..).1]

def failedExternalResult {α : Type} [ExternalResult α] [Inhabited α] : List Nat → α
  | [] => Inhabited.default
  | words => ExternalResult.fromWords (words.map Core.Uint256.ofNat)

def callResultWords {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract (Call.Result α) :=
  fun state =>
    match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run state with
    | .success (.success returndata) post =>
        if returndata.length = arity then
          .success { success := true, returndata := failedExternalResult returndata } post
        else
          .revert "external call returned malformed data" state
    | .success (.failure returndata) post | .success (.revert returndata) post =>
        .success { success := false, returndata := failedExternalResult returndata } post
    | .revert message _ => .revert message state

def callResultWordsResolved {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (ctx : ExecutableCallContext)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract (Call.Result α) := fun state =>
  match (resolvedLinkedCall ctx name args arity .call siteId).run state with
  | .success (.success returndata) post =>
      if returndata.length = arity then
        .success { success := true, returndata := failedExternalResult returndata } post
      else .revert "external call returned malformed data" state
  | .success (.failure returndata) post | .success (.revert returndata) post =>
      .success { success := false, returndata := failedExternalResult returndata } post
  | .revert message _ => .revert message state

def tryExternalCallWords {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (adv : AdversaryModel := .stub)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract (Bool × α) :=
  fun state =>
    match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run state with
    | .success (.success returndata) post =>
        if returndata.length = arity then
          .success (true, failedExternalResult returndata) post
        else
          .revert "external call returned malformed data" state
    | .success (.failure returndata) post | .success (.revert returndata) post =>
        .success (false, failedExternalResult returndata) post
    | .revert message _ => .revert message state

def tryExternalCallWordsResolved {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (ctx : ExecutableCallContext)
    (arity : Nat := 1) (siteId : Nat := 0) : Contract (Bool × α) := fun state =>
  match (resolvedLinkedCall ctx name args arity .call siteId).run state with
  | .success (.success returndata) post =>
      if returndata.length = arity then
        .success (true, failedExternalResult returndata) post
      else .revert "external call returned malformed data" state
  | .success (.failure returndata) post | .success (.revert returndata) post =>
      .success (false, failedExternalResult returndata) post
  | .revert message _ => .revert message state

/-- Extract the target address word (as `Nat`) for an `ExternalCallModule`
from its runtime word arguments according to `mod.targetArg`, else the module's
constant callee `mod.fixedTarget` (a precompile address), else 0. -/
def ecmTargetWord (mod : Compiler.ECM.ExternalCallModule) (args : List Uint256) : Nat :=
  match mod.targetArg with
  | some i => (args.getD i 0).val
  | none => mod.fixedTarget.getD 0

/-- Extract the ETH value word (as `Nat`, in wei) transferred by an
`ExternalCallModule` from its runtime word arguments according to
`mod.valueArg` (zero for `.staticcall` modules). -/
def ecmValueWord (mod : Compiler.ECM.ExternalCallModule) (args : List Uint256) : Nat :=
  if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then 0
  else
    match mod.valueArg with
    | some i => (args.getD i 0).val
    | none => 0

/-- What a failed ECM call reverts with: the module's own payload when it has one
(`failurePayload`, such as `.empty` for a precompile's `revert(0, 0)`), else the callee's
returndata as `failedCallPayload` re-raises it. -/
def ecmFailedPayload (mod : Compiler.ECM.ExternalCallModule) (post : ContractState)
    (returndata : List Nat) : Verity.Core.RevertPayload :=
  mod.failurePayload.getD (failedCallPayload post returndata)

/-- What an ECM call the contract cannot fund reverts with: on the EVM the call fails with
empty returndata, so a bubbling module reverts with no bytes. -/
def ecmUnfundedPayload (mod : Compiler.ECM.ExternalCallModule) : Verity.Core.RevertPayload :=
  mod.failurePayload.getD (.raw [])

/-- Mutable ECM executable crossing: consults the caller adversary instead of
the no-op `ecmCall` syntax fallback. When the module specifies `targetArg` or
`valueArg`, the call site carries those runtime arguments and `selfBalance` is
debited via `debitSelfBalance` before invoking `commonExternalCall` (reverting
on insufficient balance and rolling back the debit if the call fails). -/
def ecmCallTypedWords {α : Type} [ExternalResult α]
    (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat := 0) : Contract α := fun state =>
  let kind := if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then
    Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
  else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call
  let target := ecmTargetWord mod args
  let value := ecmValueWord mod args
  match Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance state target value with
  | none => .revert (ecmUnfundedPayload mod) state
  | some paid =>
      match (commonExternalCall adv
          (linkedCallSite mod.summaryName args mod.resultVars.length kind target value [] siteId)).run paid with
      | .success (.success returndata) post =>
          if returndata.length = mod.resultVars.length then
            .success (ExternalResult.fromWords (returndata.map Core.Uint256.ofNat)) post
          else .revert "ECM returned malformed data" state
      | .success (.failure data) post | .success (.revert data) post =>
          .revert (ecmFailedPayload mod post data) state
      | .revert message _ => .revert message state

def ecmCallWords (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat := 0) : Contract Uint256 :=
  ecmCallTypedWords mod adv args siteId

def ecmCallPairWords (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat := 0) : Contract (Uint256 × Uint256) :=
  ecmCallTypedWords mod adv args siteId

def ecmDoWords (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat := 0) : Contract Unit :=
  ecmCallTypedWords (α := Unit) mod adv args siteId

def externalCallBind {α : Type} [ExternalArg α]
    (names : List String) (name : String) (args : List α)
    (adv : AdversaryModel := .stub) (siteId : Nat := 0) : Contract Unit := fun state =>
  let words := args.flatMap ExternalArg.toWords
  match (commonExternalCall adv (linkedCallSite name words names.length .call 0 0 [] siteId)).run state with
  | .success (.success returndata) post =>
      if names.length = returndata.length then .success () post
      else .revert "external call returned insufficient data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def externalCallBindResolved {α : Type} [ExternalArg α]
    (names : List String) (name : String) (args : List α)
    (ctx : ExecutableCallContext) (siteId : Nat := 0) : Contract Unit := fun state =>
  let words := args.flatMap ExternalArg.toWords
  match (resolvedLinkedCall ctx name words names.length .call siteId).run state with
  | .success (.success returndata) post =>
      if names.length = returndata.length then .success () post
      else .revert "external call returned insufficient data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

/-- Linked bind with explicit target and ETH value. Debits `selfBalance`
    only on success; insufficient balance or a failing stub reverts the
    pre-call world (including the journal). Callee state lives in
    `Verity.MultiContract`, not in this single-world stub. -/
def externalCallBindTo {α : Type} [ExternalArg α]
    (target : Address) (value : Uint256)
    (names : List String) (name : String) (args : List α)
    (adv : AdversaryModel := .stub) : Contract Unit :=
  fun state =>
    if value ≤ state.selfBalance then
      let argWords := args.flatMap ExternalArg.toWords
      let debited := { state with selfBalance := state.selfBalance - value }
      match (commonExternalCall adv
          (linkedCallSite name argWords names.length .call target.toNat value.val)).run debited with
      | .success (.success returndata) post =>
          if names.length = returndata.length then ContractResult.success () post
          else ContractResult.revert "external call returned insufficient data" state
      | .success (.failure data) post | .success (.revert data) post =>
          ContractResult.revert (failedCallPayload post data) state
      | .revert message _ => ContractResult.revert message state
    else
      ContractResult.revert "insufficient balance" state

/-! ### Run laws for the executable linked-call family

Successful primitives append exactly one journal entry, so a duplicated,
omitted, reordered, or argument-altered call is observably different at
`ContractState.calls`. A failing `externalCallBind` reverts, and `Contract.run`
rolls its failure entry back with the rest of the call state. All laws are
definitional (`rfl`). -/

@[simp] theorem recordLinkedCall_run (entry : ExternalCall) (s : ContractState) :
    (recordLinkedCall entry).run s =
      ContractResult.success () { s with calls := s.calls ++ [entry] } := rfl

@[simp] theorem externalCallBind_adv_apply {α : Type} [ExternalArg α]
    (adv : AdversaryModel) (names : List String) (name : String)
    (args : List α) (s : ContractState) :
    (externalCallBind names name args adv (siteId := 0)) s =
      match (commonExternalCall adv
          (linkedCallSite name (args.flatMap ExternalArg.toWords) names.length .call 0 0 [] 0)).run s with
      | .success (.success returndata) post =>
          if names.length = returndata.length then ContractResult.success () post
          else ContractResult.revert "external call returned insufficient data" s
      | .success (.failure data) post | .success (.revert data) post =>
          ContractResult.revert (failedCallPayload post data) s
      | .revert message _ => ContractResult.revert message s := rfl

theorem externalCallBindTo_adv_apply {α : Type} [ExternalArg α]
    (adv : AdversaryModel)
    (target : Address) (value : Uint256)
    (names : List String) (name : String) (args : List α) (s : ContractState) :
    externalCallBindTo target value names name args adv s =
      if value ≤ s.selfBalance then
        let debited := { s with selfBalance := s.selfBalance - value }
        match (commonExternalCall adv
            (linkedCallSite name (args.flatMap ExternalArg.toWords) names.length
              .call target.toNat value.val)).run debited with
        | .success (.success returndata) post =>
            if names.length = returndata.length then ContractResult.success () post
            else ContractResult.revert "external call returned insufficient data" s
        | .success (.failure data) post | .success (.revert data) post =>
            ContractResult.revert (failedCallPayload post data) s
        | .revert message _ => ContractResult.revert message s
      else ContractResult.revert "insufficient balance" s := rfl

theorem callResultWords_adv_run {α : Type} [ExternalResult α] [Inhabited α]
    (adv : AdversaryModel) (name : String) (args : List Uint256) (s : ContractState)
    (arity : Nat := 1) (siteId : Nat := 0) :
    callResultWords (α := α) name args adv arity siteId s =
      match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run s with
      | .success (.success returndata) post =>
          if returndata.length = arity then
            .success { success := true, returndata := failedExternalResult returndata } post
          else
            .revert "external call returned malformed data" s
      | .success (.failure returndata) post | .success (.revert returndata) post =>
          .success { success := false, returndata := failedExternalResult returndata } post
      | .revert message _ => .revert message s := rfl

theorem tryExternalCallWords_adv_run {α : Type} [ExternalResult α] [Inhabited α]
    (adv : AdversaryModel) (name : String) (args : List Uint256) (s : ContractState)
    (arity : Nat := 1) (siteId : Nat := 0) :
    tryExternalCallWords (α := α) name args adv arity siteId s =
      match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run s with
      | .success (.success returndata) post =>
          if returndata.length = arity then
            .success (true, failedExternalResult returndata) post
          else
            .revert "external call returned malformed data" s
      | .success (.failure returndata) post | .success (.revert returndata) post =>
          .success (false, failedExternalResult returndata) post
      | .revert message _ => .revert message s := rfl

theorem externalCallContractWords_adv_run {α : Type} [ExternalResult α]
    (adv : AdversaryModel) (name : String) (args : List Uint256) (s : ContractState)
    (arity : Nat := 1) (siteId : Nat := 0) :
    externalCallContractWords (α := α) name args adv arity siteId s =
      match (commonExternalCall adv (linkedCallSite name args arity .call 0 0 [] siteId)).run s with
      | .success (.success returndata) post =>
          if arity ≤ returndata.length then
            ContractResult.success
              (ExternalResult.fromWords
                ((returndata.take arity).map Core.Uint256.ofNat)) post
          else
            ContractResult.revert "external call returned malformed data" s
      | .success (.failure data) post | .success (.revert data) post =>
          ContractResult.revert (failedCallPayload post data) s
      | .revert message _ => ContractResult.revert message s := rfl

/-! The PR1 `.stub` laws retain their original names and observable results;
the post-state now also exposes the canonical EIP-211 returndata buffer. -/

@[simp] theorem externalCallBind_run {α : Type} [ExternalArg α]
    (names : List String) (name : String) (args : List α) (s : ContractState) :
    (externalCallBind names name args).run s =
      if externalCallStubSuccess name then
        ContractResult.success ()
          { s with
            calls := s.calls ++
              [linkedCallEntry name (args.flatMap ExternalArg.toWords) .success
                (names.map fun _ =>
                  (externalCallStubWord name (args.flatMap ExternalArg.toWords) : Nat))]
            returndata := (names.map fun _ =>
              (externalCallStubWord name (args.flatMap ExternalArg.toWords) : Nat))
            rawReturndata := none }
      else ContractResult.revert (.raw []) s := by
  by_cases h : name = "fail" <;>
    simp [Contract.run, externalCallBind, commonExternalCall,
      Compiler.CompilationModel.DenoteExternalCalls.externalCall,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
      Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
      Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
      Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
      externalCallStubSuccess, linkedCallSite, linkedCallEntry, externalCallStubWord,
      failedCallPayload, Compiler.CompilationModel.Denote.returndataRevertBytes, h]

theorem externalCallBindTo_run {α : Type} [ExternalArg α]
    (target : Address) (value : Uint256)
    (names : List String) (name : String) (args : List α) (s : ContractState) :
    (externalCallBindTo target value names name args).run s =
      if value ≤ s.selfBalance then
        if externalCallStubSuccess name then
          ContractResult.success ()
            { s with
              selfBalance := s.selfBalance - value
              calls := s.calls ++
                [linkedCallEntryTo name target value (args.flatMap ExternalArg.toWords)
                  .success
                  (names.map fun _ =>
                    (externalCallStubWord name (args.flatMap ExternalArg.toWords) : Nat))]
              returndata := (names.map fun _ =>
                (externalCallStubWord name (args.flatMap ExternalArg.toWords) : Nat))
              rawReturndata := none }
        else ContractResult.revert (.raw []) s
      else ContractResult.revert "insufficient balance" s := by
  by_cases hbal : value ≤ s.selfBalance
  · by_cases h : name = "fail" <;>
      simp [Contract.run, externalCallBindTo, commonExternalCall,
        Compiler.CompilationModel.DenoteExternalCalls.externalCall,
        Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
        Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
        Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
        Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
        Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
        Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
        Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
        Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,
        Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
        Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
        Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
        externalCallStubSuccess, linkedCallSite, linkedCallEntryTo, linkedCallEntry,
        externalCallStubWord, failedCallPayload,
        Compiler.CompilationModel.Denote.returndataRevertBytes, hbal, h]
  · simp [Contract.run, externalCallBindTo, hbal]

@[simp] theorem callResultWords_run {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (s : ContractState) :
    (callResultWords (α := α) name args).run s =
      ContractResult.success
        { success := externalCallStubSuccess name
          returndata :=
            if externalCallStubSuccess name then
              ExternalResult.fromWords [externalCallStubWord name args]
            else Inhabited.default }
        { s with
          calls := s.calls ++
            [linkedCallEntry name args
              (if externalCallStubSuccess name then .success else .failure)
              (if externalCallStubSuccess name then
                [(externalCallStubWord name args : Nat)]
              else [])]
          returndata := (if externalCallStubSuccess name then
            [(externalCallStubWord name args : Nat)] else [])
          rawReturndata := none } := by
  by_cases h : name = "fail" <;>
    simp [callResultWords, commonExternalCall,
      Compiler.CompilationModel.DenoteExternalCalls.externalCall,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
      Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
      Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
      Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,

      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
      Contract.run,    Bind.bind, Pure.pure,
      linkedCallSite, linkedCallEntry,
      externalCallStubSuccess, externalCallStubWord,
      failedExternalResult, h]

@[simp] theorem tryExternalCallWords_run {α : Type} [ExternalResult α] [Inhabited α]
    (name : String) (args : List Uint256) (s : ContractState) :
    (tryExternalCallWords (α := α) name args).run s =
      ContractResult.success
        (externalCallStubSuccess name,
          if externalCallStubSuccess name then
            ExternalResult.fromWords [externalCallStubWord name args]
          else Inhabited.default)
        { s with
          calls := s.calls ++
            [linkedCallEntry name args
              (if externalCallStubSuccess name then .success else .failure)
              (if externalCallStubSuccess name then
                [(externalCallStubWord name args : Nat)]
              else [])]
          returndata := (if externalCallStubSuccess name then
            [(externalCallStubWord name args : Nat)] else [])
          rawReturndata := none } := by
  by_cases h : name = "fail" <;>
    simp [tryExternalCallWords, commonExternalCall,
      Compiler.CompilationModel.DenoteExternalCalls.externalCall,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
      Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
      Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
      Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
      Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,

      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
      Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
      Contract.run,    Bind.bind, Pure.pure,
      linkedCallSite, linkedCallEntry,
      externalCallStubSuccess, externalCallStubWord,
      failedExternalResult, h]

private def erc20ReadStubWord (name : String) (args : List Uint256) : Uint256 :=
  externalCallStubWord name args

@[simp] theorem erc20ReadStubWord_eq (name : String) (args : List Uint256) :
    erc20ReadStubWord name args = externalCallStubWord name args := rfl
macro_rules
  | `(term| externalCall $name:ident [ $[$args:term],* ]) =>
      `(externalCallWords $(Lean.quote (toString name.getId))
          (List.flatten [ $[ExternalArg.toWords $args],* ]))
  | `(term| externalCall $name:str [ $[$args:term],* ]) =>
      `(externalCallWords $name (List.flatten [ $[ExternalArg.toWords $args],* ]))
  | `(term| callResult $name:str [ $[$args:term],* ]) =>
      `(callResultWords $name (List.flatten [ $[ExternalArg.toWords $args],* ]))
  | `(term| callResult $name:ident [ $[$args:term],* ]) =>
      `(callResultWords $(Lean.quote (toString name.getId))
          (List.flatten [ $[ExternalArg.toWords $args],* ]))
  | `(term| tryExternalCall $name:str [ $[$args:term],* ]) =>
      `(tryExternalCallWords $name (List.flatten [ $[ExternalArg.toWords $args],* ]))
  | `(term| tryExternalCall $name:ident [ $[$args:term],* ]) =>
      `(tryExternalCallWords $(Lean.quote (toString name.getId))
          (List.flatten [ $[ExternalArg.toWords $args],* ]))
-- `getMappingWord` / `setMappingWord` / `getMappingN` / `setMappingN` are the
-- hashed-slot executable accessors defined after `StorageKey` below.

def structMember {κ α : Type} [Inhabited α] (_field : String) (_key : κ) (_member : String) :
    Contract α := pure (Inhabited.default : α)
def structMember2 {κ₁ κ₂ α : Type} [Inhabited α]
    (_field : String) (_key1 : κ₁) (_key2 : κ₂) (_member : String) : Contract α :=
  pure (Inhabited.default : α)
def structMembers {κ α : Type} [Inhabited α]
    (_field : String) (_key : κ) (_members : List String) : α := (Inhabited.default : α)
def structMembers2 {κ₁ κ₂ α : Type} [Inhabited α]
    (_field : String) (_key1 : κ₁) (_key2 : κ₂) (_members : List String) : α :=
  (Inhabited.default : α)
def setStructMember {κ α : Type} (_field : String) (_key : κ) (_member : String) (_value : α) :
    Contract Unit := pure ()
def setStructMember2 {κ₁ κ₂ α : Type}
    (_field : String) (_key1 : κ₁) (_key2 : κ₂) (_member : String) (_value : α) : Contract Unit := pure ()
def erc20WriteEntry (name : String) (token : Address) (args : List Uint256) : ExternalCall :=
  { linkedCallEntry name args with target := token.toNat }

def erc20ReadEntry (name : String) (token : Address) (args : List Uint256)
    (result : Uint256) : ExternalCall :=
  { linkedCallEntry name args .success [(result : Nat)] with
      kind := .staticcall
      target := token.toNat }

def erc20Read (adv : AdversaryModel) (name : String) (token : Address)
    (args : List Uint256) : Contract Uint256 := fun state =>
  match (commonExternalCall adv
      (linkedCallSite name args 1 .staticcall token.toNat 0
        [Verity.addressToWord token])).run state with
  | .success (.success [word]) post =>
      .success (Core.Uint256.ofNat word) post
  | .success (.success _) _ =>
      .revert "external call returned invalid data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

def erc20Write (adv : AdversaryModel) (name : String) (token : Address)
    (args : List Uint256) : Contract Unit := fun state =>
  match (commonExternalCall adv
      (linkedCallSite name args 0 .call token.toNat)).run state with
  | .success (.success returndata) post =>
      match returndata with
      | [] =>
          if post.codeSize token.toNat = 0 then
            .revert "external call target has no code" state
          else .success () post
      | [word] =>
          if Core.Uint256.ofNat word = (1 : Uint256) then .success () post
          else .revert "external call returned false or invalid data" state
      | _ => .revert "external call returned false or invalid data" state
  | .success (.failure data) post | .success (.revert data) post =>
      .revert (failedCallPayload post data) state
  | .revert message _ => .revert message state

/-- Legacy string-error ERC-20 writes require code at the target, but accept
any nonempty returndata whose first normalized EVM word is true. -/
def erc20WriteLegacy (adv : AdversaryModel) (name : String) (token : Address)
    (args : List Uint256) : Contract Unit := fun state =>
  if state.codeSize token.toNat = 0 then
    .revert "external call target has no code" state
  else
    match (commonExternalCall adv
        (linkedCallSite name args 0 .call token.toNat)).run state with
    | .success (.success returndata) post =>
        match returndata with
        | [] => .success () post
        | word :: _ =>
            if Core.Uint256.ofNat word = (1 : Uint256) then .success () post
            else .revert "external call returned false or invalid data" state
    | .success (.failure data) post | .success (.revert data) post =>
        .revert (failedCallPayload post data) state
    | .revert message _ => .revert message state

def safeTransfer (token toAddr : Address) (amount : Uint256) (adv : AdversaryModel := .stub) : Contract Unit :=
  erc20Write adv "safeTransfer" token [Verity.addressToWord toAddr, amount]
def safeTransferFrom (token fromAddr toAddr : Address) (amount : Uint256)
    (adv : AdversaryModel := .stub) : Contract Unit :=
  erc20Write adv "safeTransferFrom" token
    [Verity.addressToWord fromAddr, Verity.addressToWord toAddr, amount]
def safeApprove (token spender : Address) (amount : Uint256) (adv : AdversaryModel := .stub) : Contract Unit :=
  erc20Write adv "safeApprove" token [Verity.addressToWord spender, amount]
def legacyStringSafeTransfer (token toAddr : Address) (amount : Uint256)
    (adv : AdversaryModel := .stub) : Contract Unit :=
  erc20WriteLegacy adv "legacyStringSafeTransfer" token [Verity.addressToWord toAddr, amount]
def legacyStringSafeTransferFrom (token fromAddr toAddr : Address) (amount : Uint256)
    (adv : AdversaryModel := .stub) : Contract Unit :=
  erc20WriteLegacy adv "legacyStringSafeTransferFrom" token
    [Verity.addressToWord fromAddr, Verity.addressToWord toAddr, amount]

@[simp] theorem safeTransfer_adv_run (adv : AdversaryModel) (token toAddr : Address)
    (amount : Uint256) (s : ContractState) :
    (safeTransfer token toAddr amount adv).run s =
      (erc20Write adv "safeTransfer" token [Verity.addressToWord toAddr, amount]).run s := rfl

@[simp] theorem safeTransferFrom_adv_run (adv : AdversaryModel) (token fromAddr toAddr : Address) (amount : Uint256)
    (s : ContractState) :
    (safeTransferFrom token fromAddr toAddr amount adv).run s =
      (erc20Write adv "safeTransferFrom" token
        [Verity.addressToWord fromAddr, Verity.addressToWord toAddr, amount]).run s := rfl

@[simp] theorem safeApprove_adv_run (adv : AdversaryModel) (token spender : Address) (amount : Uint256)
    (s : ContractState) :
    (safeApprove token spender amount adv).run s =
      (erc20Write adv "safeApprove" token [Verity.addressToWord spender, amount]).run s := rfl

theorem erc20Write_stub_run (name : String) (token : Address)
    (args : List Uint256) (s : ContractState) (h : name ≠ "fail")
    (hcode : s.codeSize token.toNat ≠ 0) :
    (erc20Write .stub name token args).run s =
      ContractResult.success ()
        { s with
          calls := s.calls ++ [erc20WriteEntry name token args]
          returndata := []
          rawReturndata := none } := by
  simp [erc20Write, commonExternalCall,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
    Compiler.CompilationModel.DenoteExternalCalls.externalCall,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
    Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
    Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
    Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
    Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
    Contract.run, linkedCallSite, erc20WriteEntry, linkedCallEntry, h, hcode]

@[simp] theorem safeTransfer_run (token toAddr : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize token.toNat ≠ 0) :
    (safeTransfer token toAddr amount).run s =
      ContractResult.success ()
        { s with
          calls := s.calls ++
            [erc20WriteEntry "safeTransfer" token
              [Verity.addressToWord toAddr, amount]]
          returndata := []
          rawReturndata := none } := by
  simpa [safeTransfer] using
    erc20Write_stub_run "safeTransfer" token [Verity.addressToWord toAddr, amount] s (by decide) hcode

@[simp] theorem safeTransferFrom_run (token fromAddr toAddr : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize token.toNat ≠ 0) :
    (safeTransferFrom token fromAddr toAddr amount).run s =
      ContractResult.success ()
        { s with
          calls := s.calls ++
            [erc20WriteEntry "safeTransferFrom" token
              [Verity.addressToWord fromAddr, Verity.addressToWord toAddr, amount]]
          returndata := []
          rawReturndata := none } := by
  simpa [safeTransferFrom] using erc20Write_stub_run "safeTransferFrom" token
    [Verity.addressToWord fromAddr, Verity.addressToWord toAddr, amount] s (by decide) hcode

@[simp] theorem safeApprove_run (token spender : Address) (amount : Uint256)
    (s : ContractState) (hcode : s.codeSize token.toNat ≠ 0) :
    (safeApprove token spender amount).run s =
      ContractResult.success ()
        { s with
          calls := s.calls ++
            [erc20WriteEntry "safeApprove" token
              [Verity.addressToWord spender, amount]]
          returndata := []
          rawReturndata := none } := by
  simpa [safeApprove] using
    erc20Write_stub_run "safeApprove" token [Verity.addressToWord spender, amount] s (by decide) hcode

def balanceOf (token owner : Address) (adv : AdversaryModel := .stub) : Contract Uint256 :=
  erc20Read adv "balanceOf" token [Verity.addressToWord owner]
def allowance (token owner spender : Address) (adv : AdversaryModel := .stub) : Contract Uint256 :=
  erc20Read adv "allowance" token
    [Verity.addressToWord owner, Verity.addressToWord spender]
def totalSupply (token : Address) (adv : AdversaryModel := .stub) : Contract Uint256 :=
  erc20Read adv "totalSupply" token []

@[simp] theorem balanceOf_adv_run (adv : AdversaryModel) (token owner : Address) (s : ContractState) :
    (balanceOf token owner adv).run s =
      (erc20Read adv "balanceOf" token [Verity.addressToWord owner]).run s := rfl

@[simp] theorem allowance_adv_run (adv : AdversaryModel) (token owner spender : Address)
    (s : ContractState) :
    (allowance token owner spender adv).run s =
      (erc20Read adv "allowance" token
        [Verity.addressToWord owner, Verity.addressToWord spender]).run s := rfl

@[simp] theorem totalSupply_adv_run (adv : AdversaryModel) (token : Address) (s : ContractState) :
    (totalSupply token adv).run s = (erc20Read adv "totalSupply" token []).run s := rfl

theorem erc20Read_stub_run (name : String) (token : Address)
    (args : List Uint256) (s : ContractState) (h : name ≠ "fail") :
    (erc20Read .stub name token args).run s =
      let result := erc20ReadStubWord name (Verity.addressToWord token :: args)
      ContractResult.success result
        { s with
          calls := s.calls ++ [erc20ReadEntry name token args result]
          returndata := [(result : Nat)]
          rawReturndata := none } := by
  simp [erc20Read, commonExternalCall,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.succeeded,
    Compiler.CompilationModel.DenoteExternalCalls.externalCall,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
    Compiler.CompilationModel.DenoteExternalCalls.denoteCall,
    Compiler.CompilationModel.DenoteExternalCalls.chargedGas,
    Compiler.CompilationModel.DenoteExternalCalls.journalEntry,
    Compiler.CompilationModel.DenoteExternalCalls.CallKind.toJournal,
    Compiler.CompilationModel.DenoteExternalCalls.CallControl.toJournal,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.control,
    Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.returndata,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub,
    Contract.run,    Bind.bind, Pure.pure,
    linkedCallSite,  erc20ReadStubWord, externalCallStubWord,
    erc20ReadEntry, linkedCallEntry, h]

@[simp] theorem balanceOf_run (token owner : Address) (s : ContractState) :
    (balanceOf token owner).run s =
      let result := erc20ReadStubWord "balanceOf"
        [Verity.addressToWord token, Verity.addressToWord owner]
      ContractResult.success result
        { s with
          calls := s.calls ++
            [erc20ReadEntry "balanceOf" token [Verity.addressToWord owner] result]
          returndata := [(result : Nat)]
          rawReturndata := none } := by
  simpa [balanceOf] using erc20Read_stub_run "balanceOf" token
    [Verity.addressToWord owner] s (by decide)

@[simp] theorem allowance_run (token owner spender : Address) (s : ContractState) :
    (allowance token owner spender).run s =
      let result := erc20ReadStubWord "allowance"
        [Verity.addressToWord token, Verity.addressToWord owner,
          Verity.addressToWord spender]
      ContractResult.success result
        { s with
          calls := s.calls ++
            [erc20ReadEntry "allowance" token
              [Verity.addressToWord owner, Verity.addressToWord spender] result]
          returndata := [(result : Nat)]
          rawReturndata := none } := by
  simpa [allowance] using erc20Read_stub_run "allowance" token
    [Verity.addressToWord owner, Verity.addressToWord spender] s (by decide)

@[simp] theorem totalSupply_run (token : Address) (s : ContractState) :
    (totalSupply token).run s =
      let result := erc20ReadStubWord "totalSupply" [Verity.addressToWord token]
      ContractResult.success result
        { s with
          calls := s.calls ++ [erc20ReadEntry "totalSupply" token [] result]
          returndata := [(result : Nat)]
          rawReturndata := none } := by
  simpa [totalSupply] using erc20Read_stub_run "totalSupply" token [] s (by decide)
/-- Run `body` `count` times, like the compiled `Stmt.forEach` loop (the index is not passed;
contract code gets it through the macro's `forEach`). -/
def forEach (_name : String) (count : Uint256) (body : Contract Unit) : Contract Unit :=
  (List.range count.val).forM (fun _ => body)
/-- Run `body` once per element of `indices`, in order, threading the loop state: the
executable of a contract `forEach`/`forEachSetBit` (`Verity/Macro/Translate.lean`). -/
def loopList {σ : Type} (indices : List Nat) (init : σ) (body : Nat → σ → Contract σ) :
    Contract σ :=
  List.foldlM (m := Contract) (fun acc i => body i acc) init indices

theorem statePreserving_loopList {σ : Type} (indices : List Nat) (init : σ)
    {body : Nat → σ → Contract σ} (h : ∀ i acc, Verity.Specs.StatePreserving (body i acc)) :
    Verity.Specs.StatePreserving (loopList indices init body) :=
  Verity.Specs.StatePreserving.foldlM (fun acc i => h i acc) indices init

-- `state_preserving` closure step for `loopList` (a `forEach` threading `let mut` locals).
macro_rules
  | `(tactic| state_preserving_step) =>
    `(tactic| refine Contracts.statePreserving_loopList _ _ fun _ _ => ?_)
/-- The set bits of `bitmap`, highest first: the order the compiled `Stmt.forEachSetBit` loop
visits them (`255 - clz`, or an index counting down from 255). -/
def setBitsDesc (bitmap : Uint256) : List Nat :=
  (List.range 256).reverse.filter (fun j => bitmap.val.testBit j)
def blockTimestamp : Contract Uint256 := Verity.blockTimestamp
def blockNumber : Contract Uint256 := Verity.blockNumber
def blobbasefee : Contract Uint256 := Verity.blobbasefee
def baseFee : Contract Uint256 := Verity.baseFee
def gasPrice : Contract Uint256 := Verity.gasPrice
def contractAddress : Contract Address := Verity.contractAddress
def chainid : Contract Uint256 := Verity.chainid

class StorageKey (α : Type) where
  toWord : α → Nat

instance : StorageKey Uint256 where
  toWord key := key.val

instance : StorageKey Address where
  toWord key := key.toNat

/-- Solidity `bytesN` keys hash the value left-aligned in the 32-byte word
(`keccak256(abi.encode(key, slot))`), which is how the compiled code loads a
`bytesN` parameter. -/
instance {n : Nat} : StorageKey (BytesN n) where
  toWord key := (Verity.Core.BytesN.toUint256 key).val

class StorageWord (α : Type) where
  fromWord : Uint256 → α
  toWord : α → Uint256

instance : StorageWord Uint256 where
  fromWord word := word
  toWord word := word

instance : StorageWord Uint16 where
  fromWord word := Verity.wordToUint16 word
  toWord value := value.toUint256

instance : StorageWord Bool where
  fromWord word := word != 0
  toWord value := Verity.boolToWord value

instance : StorageWord Address where
  fromWord word := Verity.wordToAddress word
  toWord addr := Verity.addressToWord addr

def structSlot (baseSlot : Nat) (key : Nat) (wordOffset : Nat) : Nat :=
  (Compiler.Proofs.abstractMappingSlot baseSlot key + wordOffset) % Compiler.Constants.evmModulus

def structSlot2 (baseSlot : Nat) (key1 key2 : Nat) (wordOffset : Nat) : Nat :=
  (Compiler.Proofs.abstractMappingSlot (Compiler.Proofs.abstractMappingSlot baseSlot key1) key2 + wordOffset) %
    Compiler.Constants.evmModulus

private def packedMask (width : Nat) : Nat :=
  2 ^ width - 1

private def decodePackedWord (word : Uint256) (offset width : Nat) : Uint256 :=
  Verity.Core.Uint256.and (Verity.Core.Uint256.shr offset word) (packedMask width)

private def encodePackedWord (current value : Uint256) (offset width : Nat) : Uint256 :=
  let mask := packedMask width
  let shiftedMask := Verity.Core.Uint256.shl offset mask
  let packedValue := Verity.Core.Uint256.and value mask
  let cleared := Verity.Core.Uint256.and current (Verity.Core.Uint256.not shiftedMask)
  Verity.Core.Uint256.or cleared (Verity.Core.Uint256.shl offset packedValue)

/-- Read struct member word `wordOffset` of `mapping[key]` at `baseSlot` from the
    hashed mapping-chain channel (`StorageKey.mapChain baseSlot [key] wordOffset`). -/
def structMemberAt {κ α : Type} [StorageKey κ] [StorageWord α]
    (baseSlot : Nat) (wordOffset : Nat) (packed : Option (Nat × Nat)) (key : κ) :
    Contract α :=
  fun state =>
    let raw := state.readMapChain baseSlot [StorageKey.toWord key] wordOffset
    let word := match packed with
      | none => raw
      | some (offset, width) => decodePackedWord raw offset width
    ContractResult.success (StorageWord.fromWord word) state

def structMember2At {κ₁ κ₂ α : Type} [StorageKey κ₁] [StorageKey κ₂] [StorageWord α]
    (baseSlot : Nat) (wordOffset : Nat) (packed : Option (Nat × Nat)) (key1 : κ₁) (key2 : κ₂) :
    Contract α :=
  fun state =>
    let raw := state.readMapChain baseSlot
      [StorageKey.toWord key1, StorageKey.toWord key2] wordOffset
    let word := match packed with
      | none => raw
      | some (offset, width) => decodePackedWord raw offset width
    ContractResult.success (StorageWord.fromWord word) state

def setStructMemberAt {κ α : Type} [StorageKey κ] [StorageWord α]
    (baseSlot : Nat) (wordOffset : Nat) (packed : Option (Nat × Nat)) (key : κ) (value : α) :
    Contract Unit :=
  fun state =>
    let keys := [StorageKey.toWord key]
    let word := StorageWord.toWord value
    let stored :=
      match packed with
      | none => word
      | some (offset, width) =>
          encodePackedWord (state.readMapChain baseSlot keys wordOffset) word offset width
    ContractResult.success () (state.writeMapChain baseSlot keys wordOffset stored)

def setStructMember2At {κ₁ κ₂ α : Type} [StorageKey κ₁] [StorageKey κ₂] [StorageWord α]
    (baseSlot : Nat) (wordOffset : Nat) (packed : Option (Nat × Nat)) (key1 : κ₁) (key2 : κ₂)
    (value : α) : Contract Unit :=
  fun state =>
    let keys := [StorageKey.toWord key1, StorageKey.toWord key2]
    let word := StorageWord.toWord value
    let stored :=
      match packed with
      | none => word
      | some (offset, width) =>
          encodePackedWord (state.readMapChain baseSlot keys wordOffset) word offset width
    ContractResult.success () (state.writeMapChain baseSlot keys wordOffset stored)

/-! ### Hashed mapping channel (symbolic keys; Solidity keccak layout as interpretation)

Nested mappings (`getMappingN` / `setMappingN`), word-offset mapping words
(`getMappingWord` / `setMappingWord`) and struct mappings (`structMemberAt`,
`structMember2At`, `setStructMemberAt`, `setStructMember2At`, `structMembers`
destructuring) execute on a dedicated symbolic channel of `ContractState`:
the word lives under `StorageKey.mapChain baseSlot keyWords wordOffset`
(`ContractState.readMapChain` / `writeMapChain`), and transient chains under
`StorageKey.transientMapChain baseSlot keyWords`
(`readTransientMapChain` / `writeTransientMapChain`). Key words are the ABI
words of the keys (`MappingKeyWord.word`, `StorageKey.toWord`). Two entries are
independent iff their `(baseSlot, keyWords, wordOffset)` differ, and the channel
never touches the scalar `.slot` channel, so non-aliasing — between keys,
struct members, fields, or a mapping entry and a plain scalar slot — is
constructor injectivity, with no keccak assumption
(`ContractState.readMapChain_writeMapChain`, `readMapChain_writeSlot`,
`storage_writeMapChain`, ...).

The Solidity slot the compiler emits for each entry is an interpretation,
`Compiler.Proofs.mappingChainSlotLocation` (related to the executable channel in
`Compiler.Proofs.Storage.HashedMappingLayout`), and is kept here for layout
statements (`mappingChainSlot`, `structSlot`, `structSlot2`):

* `mapping(k => v)` at base slot `p` stores `v` at `keccak256(k ‖ p)`
  (`Compiler.Proofs.abstractMappingSlot`, i.e. `solidityMappingSlot`);
* nesting folds left, so `mapping(k₁ => mapping(k₂ => v))` lands at
  `keccak256(k₂ ‖ keccak256(k₁ ‖ p))` (`abstractNestedMappingSlot`);
* struct members and `getMappingWord` add their word offset modulo `2^256`
  (`mappingSlotLocation` / `nestedMappingSlotLocation`).

The model plane (`readFieldWord` with `DenoteOracle.mappingSlot :=
abstractMappingSlot`) reads the flat `.slot` channel at those locations; the
executable plane agrees with it under the coherence relation of
`HashedMappingLayout`, exactly as the `.map` / `.mapUint` / `.map2` shadows
relate to it in `Compiler.Proofs.Storage.MappingCoherence`. The macro routes
`getMappingN` / `setMappingN` on a `transient` field to
`getTransientMappingN` / `setTransientMappingN`.

This channel is disjoint from the constructor-keyed `storageMap` /
`storageMapUint` / `storageMap2` channels behind `getMapping`,
`getMappingUint` and `getMapping2`. A field must be accessed through one
family consistently; the macro already fixes the family per storage type. -/

@[simp] theorem StorageKey.toWord_address (key : Address) :
    StorageKey.toWord key = key.toNat := rfl
@[simp] theorem StorageKey.toWord_uint256 (key : Uint256) :
    StorageKey.toWord key = key.val := rfl
@[simp] theorem StorageKey.toWord_bytesN {n : Nat} (key : BytesN n) :
    StorageKey.toWord key = (Verity.Core.BytesN.toUint256 key).val := rfl

/-- Distinct `bytesN` keys (`n ≤ 32`) have distinct key words: left-aligning
an `8n`-bit payload never overflows the 256-bit word. -/
theorem StorageKey.toWord_bytesN_injective {n : Nat} (hn : n ≤ 32) :
    Function.Injective (StorageKey.toWord : BytesN n → Nat) := by
  have hfit : ∀ key : BytesN n, key.val * 2 ^ (8 * (32 - n)) < Verity.Core.Uint256.modulus :=
    fun key => by
      have hpow : 2 ^ (8 * n) * 2 ^ (8 * (32 - n)) = Verity.Core.Uint256.modulus := by
        rw [← Nat.pow_add]; show _ = 2 ^ 256; congr 1; omega
      exact hpow ▸ Nat.mul_lt_mul_of_pos_right key.isLt (Nat.two_pow_pos _)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [StorageKey.toWord, Verity.Core.BytesN.toUint256, Verity.Core.Uint256.val_ofNat,
    Nat.mod_eq_of_lt (hfit ⟨a, ha⟩), Nat.mod_eq_of_lt (hfit ⟨b, hb⟩)] at h
  cases Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  rfl
@[simp] theorem StorageWord.fromWord_uint256 (word : Uint256) :
    StorageWord.fromWord (α := Uint256) word = word := rfl
@[simp] theorem StorageWord.toWord_uint256 (word : Uint256) :
    StorageWord.toWord word = word := rfl

/-- One word of a hashed-mapping key path. `getMappingN` / `setMappingN` take
a `List MappingKeyWord`, so `[owner, epoch]` may mix `Address`, `Uint256`,
`Bytes32` and `BytesN n` keys (Solidity `mapping(address => mapping(uint256 => uint256))`);
each element is coerced through `StorageKey.toWord`. -/
structure MappingKeyWord where
  word : Nat
  deriving Repr, DecidableEq

instance : Coe Address MappingKeyWord where
  coe key := ⟨StorageKey.toWord key⟩

/-- Also covers `Bytes32` (an abbreviation of `Uint256`). -/
instance : Coe Uint256 MappingKeyWord where
  coe key := ⟨StorageKey.toWord key⟩

/-- `CoeOut`: the width `n` is fixed by the source type. -/
instance {n : Nat} : CoeOut (BytesN n) MappingKeyWord where
  coe key := ⟨StorageKey.toWord key⟩

/-- Key words of a hashed-mapping key path (the symbolic `mapChain` key path). -/
abbrev MappingKeyWord.words (keys : List MappingKeyWord) : List Nat :=
  keys.map MappingKeyWord.word

@[simp] theorem MappingKeyWord.words_nil : MappingKeyWord.words [] = [] := rfl
@[simp] theorem MappingKeyWord.words_cons (key : MappingKeyWord) (keys : List MappingKeyWord) :
    MappingKeyWord.words (key :: keys) = key.word :: MappingKeyWord.words keys := rfl

@[simp] theorem MappingKeyWord.word_ofAddress (key : Address) :
    (key : MappingKeyWord).word = key.toNat := rfl
@[simp] theorem MappingKeyWord.word_ofUint256 (key : Uint256) :
    (key : MappingKeyWord).word = key.val := rfl
@[simp] theorem MappingKeyWord.word_ofBytesN {n : Nat} (key : BytesN n) :
    (key : MappingKeyWord).word = (Verity.Core.BytesN.toUint256 key).val := rfl

/-- Key words are injective per key type, so key-path inequality reduces to key
inequality (`[↑user, ↑epoch]` vs `[↑user', ↑epoch']`). -/
@[simp] theorem MappingKeyWord.address_word_eq_iff (a b : Address) :
    a.toNat = b.toNat ↔ a = b :=
  ⟨Verity.Core.Address.toNat_injective a b, fun h => h ▸ rfl⟩

@[simp] theorem MappingKeyWord.uint256_word_eq_iff (a b : Uint256) :
    a.val = b.val ↔ a = b :=
  ⟨Verity.Core.Uint256.ext, fun h => h ▸ rfl⟩

/-- Layout (interpretation only): Solidity slot of a nested-mapping value, folding
`keccak256(key ‖ slot)` left-to-right over the key path. The empty path is the
base slot itself. The executable plane does not read or write this slot; see
`mappingChainSlot_eq_location`. -/
def mappingChainSlot (baseSlot : Nat) (keys : List MappingKeyWord) : Nat :=
  keys.foldl (fun acc key => Compiler.Proofs.abstractMappingSlot acc key.word) baseSlot

@[simp] theorem mappingChainSlot_nil (baseSlot : Nat) :
    mappingChainSlot baseSlot [] = baseSlot := rfl

@[simp] theorem mappingChainSlot_cons (baseSlot : Nat) (key : MappingKeyWord)
    (keys : List MappingKeyWord) :
    mappingChainSlot baseSlot (key :: keys) =
      mappingChainSlot (Compiler.Proofs.abstractMappingSlot baseSlot key.word) keys := rfl

/-- One key is the plain Solidity mapping slot. -/
theorem mappingChainSlot_single (baseSlot : Nat) (key : MappingKeyWord) :
    mappingChainSlot baseSlot [key] = Compiler.Proofs.abstractMappingSlot baseSlot key.word := rfl

/-- Two keys agree with the proof model's nested-mapping slot. -/
theorem mappingChainSlot_pair (baseSlot : Nat) (key1 key2 : MappingKeyWord) :
    mappingChainSlot baseSlot [key1, key2] =
      Compiler.Proofs.abstractNestedMappingSlot baseSlot key1.word key2.word := rfl

/-- A non-empty key path's slot is the interpretation of `mapChain baseSlot keys 0`. -/
theorem mappingChainSlot_eq_location (baseSlot : Nat) (key : MappingKeyWord)
    (keys : List MappingKeyWord) :
    mappingChainSlot baseSlot (key :: keys) =
      Compiler.Proofs.mappingChainSlotLocation baseSlot
        (MappingKeyWord.words (key :: keys)) 0 := by
  rw [MappingKeyWord.words_cons, Compiler.Proofs.mappingChainSlotLocation_zero]
  unfold mappingChainSlot
  rw [← List.map_cons, List.foldl_map]
  rfl

/-- Struct-member slots are the interpretation of `mapChain baseSlot [key] wordOffset`. -/
theorem structSlot_eq_location (baseSlot key wordOffset : Nat) :
    structSlot baseSlot key wordOffset =
      Compiler.Proofs.mappingChainSlotLocation baseSlot [key] wordOffset := rfl

theorem structSlot2_eq_location (baseSlot key1 key2 wordOffset : Nat) :
    structSlot2 baseSlot key1 key2 wordOffset =
      Compiler.Proofs.mappingChainSlotLocation baseSlot [key1, key2] wordOffset := rfl

/-- Struct-member slots are the compiler's `mappingSlotLocation`. -/
theorem structSlot_eq_mappingSlotLocation (baseSlot key wordOffset : Nat) :
    structSlot baseSlot key wordOffset =
      Compiler.Proofs.mappingSlotLocation baseSlot key wordOffset := rfl

/-- Nested struct-member slots are the compiler's `nestedMappingSlotLocation`. -/
theorem structSlot2_eq_nestedMappingSlotLocation (baseSlot key1 key2 wordOffset : Nat) :
    structSlot2 baseSlot key1 key2 wordOffset =
      Compiler.Proofs.nestedMappingSlotLocation baseSlot key1 key2 wordOffset := rfl

/-- Adjacent struct words never alias (`n % 2^256 ≠ (n + 1) % 2^256`); no keccak
reasoning involved. -/
theorem mod_ne_succ_mod (n M : Nat) (hM : 1 < M) : n % M ≠ (n + 1) % M := by
  intro h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hM] at h
  have hlt : n % M < M := Nat.mod_lt _ (by omega)
  generalize n % M = r at h hlt
  rcases Nat.lt_or_ge (r + 1) M with hc | hc
  · rw [Nat.mod_eq_of_lt hc] at h
    omega
  · have hr : r + 1 = M := by omega
    rw [hr, Nat.mod_self] at h
    omega

theorem structSlot_ne_succ (baseSlot key wordOffset : Nat) :
    structSlot baseSlot key wordOffset ≠ structSlot baseSlot key (wordOffset + 1) := by
  unfold structSlot
  rw [← Nat.add_assoc]
  exact mod_ne_succ_mod _ _ (by decide)

/-- Read the nested-mapping word under `keys` of `field` (`mapChain field.slot keys 0`). -/
def getMappingN {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord) :
    Contract Uint256 :=
  fun state =>
    ContractResult.success (state.readMapChain field.slot (MappingKeyWord.words keys) 0) state

/-- Write the nested-mapping word under `keys` of `field` (`mapChain field.slot keys 0`). -/
def setMappingN {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord) (value : Uint256) :
    Contract Unit :=
  fun state =>
    ContractResult.success () (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value)

/-- `getMappingN` for a `transient` mapping chain (EIP-1153 channel). -/
def getTransientMappingN {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord) :
    Contract Uint256 :=
  fun state =>
    ContractResult.success
      (state.readTransientMapChain field.slot (MappingKeyWord.words keys)) state

/-- `setMappingN` for a `transient` mapping chain (EIP-1153 channel). -/
def setTransientMappingN {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord)
    (value : Uint256) : Contract Unit :=
  fun state =>
    ContractResult.success ()
      (state.writeTransientMapChain field.slot (MappingKeyWord.words keys) value)

/-- Read word `wordOffset` of the value stored under `key` (`mapChain field.slot [key] wordOffset`;
    Solidity slot `keccak256(key ‖ slot) + wordOffset`). -/
def getMappingWord (field : StorageSlot (Uint256 → Uint256)) (key wordOffset : Uint256) :
    Contract Uint256 :=
  fun state =>
    ContractResult.success (state.readMapChain field.slot [key.val] wordOffset.val) state

/-- Write word `wordOffset` of the value stored under `key`. -/
def setMappingWord (field : StorageSlot (Uint256 → Uint256)) (key wordOffset value : Uint256) :
    Contract Unit :=
  fun state =>
    ContractResult.success () (state.writeMapChain field.slot [key.val] wordOffset.val value)

@[simp] theorem getMappingN_run {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord)
    (state : ContractState) :
    (getMappingN field keys).run state =
      ContractResult.success (state.readMapChain field.slot (MappingKeyWord.words keys) 0) state :=
  rfl

@[simp] theorem setMappingN_run {α : Type} (field : StorageSlot α) (keys : List MappingKeyWord)
    (value : Uint256) (state : ContractState) :
    (setMappingN field keys value).run state =
      ContractResult.success ()
        (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value) := rfl

@[simp] theorem getTransientMappingN_run {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (state : ContractState) :
    (getTransientMappingN field keys).run state =
      ContractResult.success
        (state.readTransientMapChain field.slot (MappingKeyWord.words keys)) state := rfl

@[simp] theorem setTransientMappingN_run {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (value : Uint256) (state : ContractState) :
    (setTransientMappingN field keys value).run state =
      ContractResult.success ()
        (state.writeTransientMapChain field.slot (MappingKeyWord.words keys) value) := rfl

@[simp] theorem getMappingWord_run (field : StorageSlot (Uint256 → Uint256))
    (key wordOffset : Uint256) (state : ContractState) :
    (getMappingWord field key wordOffset).run state =
      ContractResult.success (state.readMapChain field.slot [key.val] wordOffset.val) state := rfl

@[simp] theorem setMappingWord_run (field : StorageSlot (Uint256 → Uint256))
    (key wordOffset value : Uint256) (state : ContractState) :
    (setMappingWord field key wordOffset value).run state =
      ContractResult.success () (state.writeMapChain field.slot [key.val] wordOffset.val value) :=
  rfl

@[simp] theorem structMemberAt_run {κ α : Type} [StorageKey κ] [StorageWord α]
    (baseSlot wordOffset : Nat) (key : κ) (state : ContractState) :
    (structMemberAt (α := α) baseSlot wordOffset none key).run state =
      ContractResult.success
        (StorageWord.fromWord (state.readMapChain baseSlot [StorageKey.toWord key] wordOffset))
        state := rfl

@[simp] theorem setStructMemberAt_run {κ α : Type} [StorageKey κ] [StorageWord α]
    (baseSlot wordOffset : Nat) (key : κ) (value : α) (state : ContractState) :
    (setStructMemberAt baseSlot wordOffset none key value).run state =
      ContractResult.success ()
        (state.writeMapChain baseSlot [StorageKey.toWord key] wordOffset
          (StorageWord.toWord value)) := rfl

@[simp] theorem structMember2At_run {κ₁ κ₂ α : Type} [StorageKey κ₁] [StorageKey κ₂]
    [StorageWord α] (baseSlot wordOffset : Nat) (key1 : κ₁) (key2 : κ₂) (state : ContractState) :
    (structMember2At (α := α) baseSlot wordOffset none key1 key2).run state =
      ContractResult.success
        (StorageWord.fromWord (state.readMapChain baseSlot
          [StorageKey.toWord key1, StorageKey.toWord key2] wordOffset))
        state := rfl

@[simp] theorem setStructMember2At_run {κ₁ κ₂ α : Type} [StorageKey κ₁] [StorageKey κ₂]
    [StorageWord α] (baseSlot wordOffset : Nat) (key1 : κ₁) (key2 : κ₂) (value : α)
    (state : ContractState) :
    (setStructMember2At baseSlot wordOffset none key1 key2 value).run state =
      ContractResult.success ()
        (state.writeMapChain baseSlot [StorageKey.toWord key1, StorageKey.toWord key2] wordOffset
          (StorageWord.toWord value)) := rfl

/-- Writing then reading the same key path returns the written word. -/
theorem getMappingN_setMappingN_same {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (value : Uint256) (state : ContractState) :
    (Verity.bind (setMappingN field keys value) fun _ => getMappingN field keys).run state =
      ContractResult.success value
        (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value) := by
  simp [Contract.run, Verity.bind, setMappingN, getMappingN]

/-- Writing one key path leaves every other key path of any hashed field unchanged
    (key-path inequality; no keccak reasoning). -/
theorem getMappingN_setMappingN_other {α β : Type} (field : StorageSlot α)
    (field' : StorageSlot β) (keys keys' : List MappingKeyWord) (value : Uint256)
    (state : ContractState)
    (h : field'.slot ≠ field.slot ∨ MappingKeyWord.words keys' ≠ MappingKeyWord.words keys) :
    (Verity.bind (setMappingN field keys value) fun _ => getMappingN field' keys').run state =
      ContractResult.success (state.readMapChain field'.slot (MappingKeyWord.words keys') 0)
        (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value) := by
  have hne : Verity.StorageKey.mapChain field'.slot (MappingKeyWord.words keys') 0 ≠
      .mapChain field.slot (MappingKeyWord.words keys) 0 := by
    intro hk
    simp only [Verity.StorageKey.mapChain.injEq] at hk
    rcases h with h | h
    · exact h hk.1
    · exact h hk.2.1
  simp only [Contract.run, Verity.bind, setMappingN, getMappingN]
  rw [ContractState.readMapChain_writeMapChain_of_ne _ hne]

/-- Hashed-mapping writes never touch a scalar slot, and scalar writes never touch
    a hashed-mapping entry (constructor inequality, no keccak reasoning). -/
theorem storage_setMappingN {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (value : Uint256) (state : ContractState) (n : Nat) :
    (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value).storage n =
      state.storage n := by
  simp

/-- Transient chains do not touch persistent storage or persistent hashed entries,
and vice versa (constructor injectivity of `StorageKey`, no hash reasoning). -/
theorem storage_setTransientMappingN {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (value : Uint256) (state : ContractState) (n : Nat) :
    (state.writeTransientMapChain field.slot (MappingKeyWord.words keys) value).storage n =
      state.storage n := by
  simp

theorem transientStorage_setMappingN {α : Type} (field : StorageSlot α)
    (keys : List MappingKeyWord) (value : Uint256) (state : ContractState) (n : Nat) :
    (state.writeMapChain field.slot (MappingKeyWord.words keys) 0 value).transientStorage n =
      state.transientStorage n := by
  simp

/-! ### Value-bearing ECM unfolding, `selfBalance` debit, and solvency laws (#2561) -/

@[simp] theorem ecmTargetWord_callWithValueModule
    (target value inOffset inSize : Uint256) :
    ecmTargetWord Compiler.Modules.Calls.callWithValueModule
      [target, value, inOffset, inSize] = target.val := rfl

@[simp] theorem ecmValueWord_callWithValueModule
    (target value inOffset inSize : Uint256) :
    ecmValueWord Compiler.Modules.Calls.callWithValueModule
      [target, value, inOffset, inSize] = value.val := rfl

@[simp] theorem ecmTargetWord_callWithValueBytesModule
    (bytesParam : String) (target value : Uint256) :
    ecmTargetWord (Compiler.Modules.Calls.callWithValueBytesModule bytesParam)
      [target, value] = target.val := rfl

@[simp] theorem ecmValueWord_callWithValueBytesModule
    (bytesParam : String) (target value : Uint256) :
    ecmValueWord (Compiler.Modules.Calls.callWithValueBytesModule bytesParam)
      [target, value] = value.val := rfl

@[simp] theorem ecmTargetWord_bubblingValueCallNoOutputModule
    (target value inOffset inSize : Uint256) :
    ecmTargetWord Compiler.Modules.Calls.bubblingValueCallNoOutputModule
      [target, value, inOffset, inSize] = target.val := rfl

@[simp] theorem ecmValueWord_bubblingValueCallNoOutputModule
    (target value inOffset inSize : Uint256) :
    ecmValueWord Compiler.Modules.Calls.bubblingValueCallNoOutputModule
      [target, value, inOffset, inSize] = value.val := rfl

theorem ecmCallTypedWords_apply {α : Type} [ExternalResult α]
    (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat) (s : ContractState) :
    (ecmCallTypedWords (α := α) mod adv args siteId).run s =
      let kind := if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then
        Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
      else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call
      let target := ecmTargetWord mod args
      let value := ecmValueWord mod args
      match Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s target value with
      | none => ContractResult.revert (ecmUnfundedPayload mod) s
      | some paid =>
          match (commonExternalCall adv
              (linkedCallSite mod.summaryName args mod.resultVars.length kind target value [] siteId)).run paid with
          | .success (.success returndata) post =>
              if returndata.length = mod.resultVars.length then
                ContractResult.success (ExternalResult.fromWords (returndata.map Core.Uint256.ofNat)) post
              else ContractResult.revert "ECM returned malformed data" s
          | .success (.failure data) post | .success (.revert data) post =>
              ContractResult.revert (ecmFailedPayload mod post data) s
          | .revert message _ => ContractResult.revert message s := by
  change (match ecmCallTypedWords (α := α) mod adv args siteId s with
    | .success a s' => ContractResult.success a s'
    | .revert msg _ => ContractResult.revert msg s) = _
  dsimp only [ecmCallTypedWords]
  cases Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s
      (ecmTargetWord mod args) (ecmValueWord mod args) with
  | none => rfl
  | some paid =>
      dsimp only
      cases (commonExternalCall adv
          (linkedCallSite mod.summaryName args mod.resultVars.length
            (if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then
              Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
            else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call)
            (ecmTargetWord mod args) (ecmValueWord mod args) [] siteId)).run paid with
      | «revert» _ _ => rfl
      | success res post =>
          cases res with
          | failure _ => rfl
          | «revert» _ => rfl
          | success returndata =>
              dsimp only
              by_cases h : returndata.length = mod.resultVars.length <;>
                simp only [h, ite_true, ite_false]

@[simp] theorem ecmDoWords_callWithValueModule
    (adv : AdversaryModel) (target value inOffset inSize : Uint256)
    (siteId : Nat) (s : ContractState) :
    (ecmDoWords Compiler.Modules.Calls.callWithValueModule adv
        [target, value, inOffset, inSize] siteId).run s =
      match Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s target.val value.val with
      | none => ContractResult.revert (.raw []) s
      | some paid =>
          match (commonExternalCall adv
              (linkedCallSite "callWithValue" [target, value, inOffset, inSize] 0 .call
                target.val value.val [] siteId)).run paid with
          | .success (.success returndata) post =>
              if returndata.length = 0 then ContractResult.success () post
              else ContractResult.revert "ECM returned malformed data" s
          | .success (.failure data) post | .success (.revert data) post =>
              ContractResult.revert (failedCallPayload post data) s
          | .revert message _ => ContractResult.revert message s := by
  rw [ecmDoWords, ecmCallTypedWords_apply]
  rfl

/-- When the caller cannot fund `ecmValueWord mod args`, `ecmCallTypedWords`
reverts with `ecmUnfundedPayload mod` (no bytes for a bubbling module, as the failed EVM
call returns none) and leaves the pre-call state unchanged. -/
theorem ecmCallTypedWords_revert_of_lt_selfBalance {α : Type} [ExternalResult α]
    (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat) (s : ContractState)
    (hlt : s.selfBalance.val < ecmValueWord mod args) :
    (ecmCallTypedWords (α := α) mod adv args siteId).run s =
      ContractResult.revert (ecmUnfundedPayload mod) s := by
  rw [ecmCallTypedWords_apply]
  simp only [Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_none_of_lt s
    (ecmTargetWord mod args) (ecmValueWord mod args) hlt]

/-- Under `.stub`, `ecmDoWords callWithValueModule` debits `selfBalance` by
`value` on distinct targets (`target ≠ s.thisAddress`), preserves `selfBalance`
on self-calls (`target = s.thisAddress`), and reverts with no bytes on insufficient
balance, as the failed EVM call bubbles empty returndata. -/
theorem ecmDoWords_callWithValueModule_stub_run
    (target value inOffset inSize : Uint256) (s : ContractState) :
    (ecmDoWords Compiler.Modules.Calls.callWithValueModule .stub
        [target, value, inOffset, inSize] 0).run s =
      if value ≤ s.selfBalance then
        ContractResult.success ()
          { s with
            selfBalance :=
              if Verity.Core.Address.ofNat target.val == s.thisAddress then
                s.selfBalance
              else
                s.selfBalance - value
            calls := s.calls ++
              [Compiler.CompilationModel.DenoteExternalCalls.journalEntry
                (linkedCallSite "callWithValue" [target, value, inOffset, inSize] 0 .call
                  target.val value.val [] 0)
                (.success [])]
            returndata := []
            rawReturndata := none }
      else
        ContractResult.revert (.raw []) s := by
  by_cases hbal : value ≤ s.selfBalance
  · have hbal' : value.val ≤ s.selfBalance.val := hbal
    by_cases hself : Verity.Core.Address.ofNat target.val = s.thisAddress
    · rw [ecmDoWords_callWithValueModule,
        Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_self s target.val value.val hbal' hself,
        ite_eq_left hbal]
      simp [hself]
      rfl
    · rw [ecmDoWords_callWithValueModule,
        Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_of_ne s target.val value.val hbal' hself,
        ite_eq_left hbal, uint256_ofNat_val]
      simp [hself]
      rfl
  · have hbal' : s.selfBalance.val < value.val := Nat.lt_of_not_ge hbal
    rw [ecmDoWords_callWithValueModule,
      Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_none_of_lt s target.val value.val hbal',
      ite_eq_right hbal]

private theorem debitEcmSelfBalance_eq_some_selfBalance_val
    (s paid : ContractState) (target value : Nat)
    (hne : Verity.Core.Address.ofNat target ≠ s.thisAddress)
    (hdeb : Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s target value = some paid) :
    value ≤ s.selfBalance.val ∧ paid.selfBalance.val = s.selfBalance.val - value := by
  have hbal : value ≤ s.selfBalance.val := by
    by_contra hnot
    have hnone := Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_none_of_lt
      s target value (Nat.lt_of_not_ge hnot)
    rw [hnone] at hdeb; cases hdeb
  have hsome := Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_of_ne s target value hbal hne
  rw [hsome] at hdeb
  cases Option.some.inj hdeb.symm
  have hval_lt : value < Core.Uint256.modulus := Nat.lt_of_le_of_lt hbal s.selfBalance.isLt
  have hofNat : (Core.Uint256.ofNat value).val = value := by
    simp [Core.Uint256.val_ofNat, Nat.mod_eq_of_lt hval_lt]
  have hbal_u : (Core.Uint256.ofNat value).val ≤ s.selfBalance.val := by omega
  exact ⟨hbal, (Core.Uint256.subNoWrap hbal_u).trans (by omega)⟩

/-- If the adversary never increases `selfBalance` across a call transition,
then any successful `ecmDoWords` execution to a distinct target
(`target ≠ s.thisAddress`) requires `value ≤ s.selfBalance` and leaves
`s'.selfBalance + value ≤ s.selfBalance`. -/
theorem ecmDoWords_selfBalance_le (mod : Compiler.ECM.ExternalCallModule)
    (adv : AdversaryModel) (args : List Uint256) (siteId : Nat) (s s' : ContractState)
    (hne : Verity.Core.Address.ofNat (ecmTargetWord mod args) ≠ s.thisAddress)
    (hadv : ∀ site w, (adv.stateTransition site w).selfBalance.val ≤ w.selfBalance.val)
    (hrun : (ecmDoWords mod adv args siteId).run s = ContractResult.success () s') :
    ecmValueWord mod args ≤ s.selfBalance.val ∧
      s'.selfBalance.val + ecmValueWord mod args ≤ s.selfBalance.val := by
  rw [ecmDoWords, ecmCallTypedWords_apply] at hrun
  dsimp only at hrun
  cases hdeb : Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s
      (ecmTargetWord mod args) (ecmValueWord mod args) with
  | none => rw [hdeb] at hrun; cases hrun
  | some paid =>
      rw [hdeb] at hrun
      obtain ⟨hbal, hpaid_bal⟩ := debitEcmSelfBalance_eq_some_selfBalance_val s paid
        (ecmTargetWord mod args) (ecmValueWord mod args) hne hdeb
      simp only [Contract.run, commonExternalCall_apply] at hrun
      revert hrun
      by_cases hstat : mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall
      · simp only [hstat, ite_true]
        cases hres : adv.result (linkedCallSite mod.summaryName args mod.resultVars.length .staticcall
            (ecmTargetWord mod args) (ecmValueWord mod args) [] siteId) paid with
        | failure _ | «revert» _ => intro h; cases h
        | success data =>
            by_cases hlen : data.length = mod.resultVars.length
            · simp only [ite_eq_left hlen, ContractResult.success.injEq, true_and]
              rintro rfl
              simp only [Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
                Compiler.CompilationModel.DenoteExternalCalls.denoteCall, linkedCallSite]
              exact ⟨hbal, by omega⟩
            · simp only [ite_eq_right hlen]; intro h; cases h
      · simp only [hstat, Bool.false_eq_true, ite_false]
        set site := linkedCallSite mod.summaryName args mod.resultVars.length .call
          (ecmTargetWord mod args) (ecmValueWord mod args) [] siteId
        have hkind : site.kind = .call := rfl
        cases hres : adv.result site paid with
        | failure _ | «revert» _ => intro h; cases h
        | success data =>
            by_cases hlen : data.length = mod.resultVars.length
            · simp only [ite_eq_left hlen, ContractResult.success.injEq, true_and]
              rintro rfl
              simp only [Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
                Compiler.CompilationModel.DenoteExternalCalls.denoteCall, hkind, hres]
              have hle := hadv site paid
              exact ⟨hbal, by omega⟩
            · simp only [ite_eq_right hlen]; intro h; cases h

private theorem debitEcmSelfBalance_some_inv (spec : Verity.Core.Reentrancy.ReentrancySpec)
    (s : ContractState) (target value : Nat) (hInv : spec.Inv s)
    (hbal : value ≤ s.selfBalance.val)
    (hDebited : value ≤ s.selfBalance.val →
      spec.Inv { s with selfBalance := s.selfBalance - (value : Core.Uint256) }) :
    ∃ paid,
      Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s target value = some paid ∧
      spec.Inv paid := by
  by_cases hself : Verity.Core.Address.ofNat target = s.thisAddress
  · exact ⟨s, Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_self s target value hbal hself, hInv⟩
  · exact ⟨_, Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_of_ne s target value hbal hself, hDebited hbal⟩

/-- Under a `CallbackBounded` adversary for `spec`, `ecmDoWords` preserves
`spec.Inv` whenever `spec.Inv` is insensitive to `calls`/`returndata`/`rawReturndata`
updates, holds on `s`, and holds on the pre-call debited world. -/
theorem ecmDoWords_callbackBounded_preserves (spec : Verity.Core.Reentrancy.ReentrancySpec)
    (mod : Compiler.ECM.ExternalCallModule) (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat) (s : ContractState)
    (hbound : Compiler.CompilationModel.DenoteExternalCalls.CallbackBounded
      (Compiler.CompilationModel.DenoteExternalCalls.EntrypointRegistry.ofList spec.entrypoints) adv)
    (hframe : ∀ w c r b, spec.Inv w →
      spec.Inv { w with calls := c, returndata := r, rawReturndata := b })
    (hInv : spec.Inv s)
    (hDebited : ecmValueWord mod args ≤ s.selfBalance.val →
      spec.Inv { s with selfBalance := s.selfBalance - (ecmValueWord mod args : Core.Uint256) }) :
    spec.Inv ((ecmDoWords mod adv args siteId).run s).snd := by
  rw [ecmDoWords, ecmCallTypedWords_apply]; dsimp only
  by_cases hbal : ecmValueWord mod args ≤ s.selfBalance.val
  · obtain ⟨paid, hdeb, hpaid_inv⟩ := debitEcmSelfBalance_some_inv spec s
      (ecmTargetWord mod args) (ecmValueWord mod args) hInv hbal hDebited
    rw [hdeb]; dsimp only; simp only [Contract.run, commonExternalCall_apply]
    set kind := if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then
      Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
    else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call
    set site := linkedCallSite mod.summaryName args mod.resultVars.length kind
      (ecmTargetWord mod args) (ecmValueWord mod args) [] siteId
    cases hres : adv.result site paid with
    | failure _ | «revert» _ => exact hInv
    | success data =>
        by_cases hlen : data.length = mod.resultVars.length
        · simp only [ite_eq_left hlen, ContractResult.snd]
          exact hframe
            (Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv site
              { world := paid, gasRemaining := site.gas }).state.world _ _ _
            (hbound.denoteCall_preserves spec site { world := paid, gasRemaining := site.gas } hpaid_inv)
        · simp only [ite_eq_right hlen]; exact hInv
  · rw [Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_none_of_lt s
      (ecmTargetWord mod args) (ecmValueWord mod args) (Nat.lt_of_not_ge hbal)]
    exact hInv

private theorem debitEcmSelfBalance_some_inv_pred (Inv : ContractState → Prop)
    (s : ContractState) (target value : Nat) (hInv : Inv s)
    (hbal : value ≤ s.selfBalance.val)
    (hDebited : value ≤ s.selfBalance.val →
      Inv { s with selfBalance := s.selfBalance - (value : Core.Uint256) }) :
    ∃ paid,
      Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance s target value = some paid ∧
      Inv paid := by
  by_cases hself : Verity.Core.Address.ofNat target = s.thisAddress
  · exact ⟨s, Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_self s target value hbal hself, hInv⟩
  · exact ⟨_, Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_some_of_ne s target value hbal hself, hDebited hbal⟩

/-- Generated-registry counterpart of `ecmDoWords_callbackBounded_preserves` (#2564):
under `CallbackBounded entrypoints adv` and `RegistryPreserves Inv entrypoints adv`,
`ecmDoWords` preserves `Inv` whenever `Inv` is insensitive to
`calls`/`returndata`/`rawReturndata` updates, holds on `s`, and holds on the pre-call
debited world. -/
theorem ecmDoWords_callbackBounded_preserves_registry
    (Inv : ContractState → Prop)
    (entrypoints : Compiler.CompilationModel.DenoteExternalCalls.EntrypointRegistry)
    (mod : Compiler.ECM.ExternalCallModule) (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat) (s : ContractState)
    (hbound : Compiler.CompilationModel.DenoteExternalCalls.CallbackBounded entrypoints adv)
    (hregistry : Compiler.CompilationModel.DenoteExternalCalls.RegistryPreserves Inv entrypoints adv)
    (hframe : ∀ w c r b, Inv w →
      Inv { w with calls := c, returndata := r, rawReturndata := b })
    (hInv : Inv s)
    (hDebited : ecmValueWord mod args ≤ s.selfBalance.val →
      Inv { s with selfBalance := s.selfBalance - (ecmValueWord mod args : Core.Uint256) }) :
    Inv ((ecmDoWords mod adv args siteId).run s).snd := by
  rw [ecmDoWords, ecmCallTypedWords_apply]; dsimp only
  by_cases hbal : ecmValueWord mod args ≤ s.selfBalance.val
  · obtain ⟨paid, hdeb, hpaid_inv⟩ := debitEcmSelfBalance_some_inv_pred Inv s
      (ecmTargetWord mod args) (ecmValueWord mod args) hInv hbal hDebited
    rw [hdeb]; dsimp only; simp only [Contract.run, commonExternalCall_apply]
    set kind := if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then
      Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
    else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call
    set site := linkedCallSite mod.summaryName args mod.resultVars.length kind
      (ecmTargetWord mod args) (ecmValueWord mod args) [] siteId
    cases hres : adv.result site paid with
    | failure _ | «revert» _ => exact hInv
    | success data =>
        by_cases hlen : data.length = mod.resultVars.length
        · simp only [ite_eq_left hlen, ContractResult.snd]
          exact hframe
            (Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv site
              { world := paid, gasRemaining := site.gas }).state.world _ _ _
            (hbound.denoteCall_preserves_registry Inv entrypoints hregistry site
              { world := paid, gasRemaining := site.gas } hpaid_inv)
        · simp only [ite_eq_right hlen]; exact hInv
  · rw [Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance_none_of_lt s
      (ecmTargetWord mod args) (ecmValueWord mod args) (Nat.lt_of_not_ge hbal)]
    exact hInv

/-- Success-result form of `ecmDoWords_callbackBounded_preserves_registry` (#2564),
shaped directly for `LockedInv` body proofs inside `guarded_preserves_of_locked_body`. -/
theorem ecmDoWords_callbackBounded_preserves_registry_of_success
    (Inv : ContractState → Prop)
    (entrypoints : Compiler.CompilationModel.DenoteExternalCalls.EntrypointRegistry)
    (mod : Compiler.ECM.ExternalCallModule) (adv : AdversaryModel) (args : List Uint256)
    (siteId : Nat) (s s' : ContractState)
    (hbound : Compiler.CompilationModel.DenoteExternalCalls.CallbackBounded entrypoints adv)
    (hregistry : Compiler.CompilationModel.DenoteExternalCalls.RegistryPreserves Inv entrypoints adv)
    (hframe : ∀ w c r b, Inv w →
      Inv { w with calls := c, returndata := r, rawReturndata := b })
    (hInv : Inv s)
    (hDebited : ecmValueWord mod args ≤ s.selfBalance.val →
      Inv { s with selfBalance := s.selfBalance - (ecmValueWord mod args : Core.Uint256) })
    (hrun : (ecmDoWords mod adv args siteId).run s = ContractResult.success () s') :
    Inv s' := by
  have hpres := ecmDoWords_callbackBounded_preserves_registry Inv entrypoints mod adv args
    siteId s hbound hregistry hframe hInv hDebited
  simpa [hrun, ContractResult.snd] using hpres

/-! #### Pull-payment Vault solvency across `ecmDo (Calls.callWithValueModule)` (#2561)

Slot `0` tracks total `owed` ETH. `vaultWithdraw` follows Checks-Effects-Interactions:
1. Check `amount ≤ owed`
2. Effect: `owed := owed - amount`
3. Interaction: `ecmDoWords Calls.callWithValueModule adv [recipient, amount, 0, 0]`

Because `ecmDoWords` debits `selfBalance` by `amount` *before* invoking
`commonExternalCall adv`, the state handed to the reentrant adversary at the
call window already satisfies `owed ≤ selfBalance`. Any `CallbackBounded`
adversary whose callbacks preserve `vaultSolvencyInv` therefore preserves
solvency across the entire withdrawal. -/

/-- Vault solvency invariant: `owed` (slot `0`) never exceeds `selfBalance`. -/
@[reducible] def vaultSolvencyInv (s : ContractState) : Prop :=
  (s.storage 0).val ≤ s.selfBalance.val

/-- Pull-payment `withdraw` implemented via `ecmDoWords Calls.callWithValueModule`. -/
def vaultWithdraw (recipient : Address) (amount : Uint256)
    (adv : AdversaryModel := .stub) : Contract Unit := do
  let owed ← getStorage ⟨0⟩
  require (amount ≤ owed) "exceeds owed"
  setStorage ⟨0⟩ (owed - amount)
  ecmDoWords Compiler.Modules.Calls.callWithValueModule adv
    [Verity.addressToWord recipient, amount, 0, 0]

private theorem vaultSolvencyInv_writeSlot_sub (s : ContractState) (amount : Uint256)
    (hInv : vaultSolvencyInv s) (hamt : amount.val ≤ (s.storage 0).val) :
    vaultSolvencyInv (s.writeSlot 0 (s.storage 0 - amount)) := by
  dsimp [vaultSolvencyInv]
  simp only [ContractState.storage_writeSlot_same]
  have hsub : (s.storage 0 - amount).val = (s.storage 0).val - amount.val :=
    Core.Uint256.subNoWrap hamt
  have hInv' : (s.storage 0).val ≤ s.selfBalance.val := hInv
  have hbal_eq : (s.writeSlot 0 (s.storage 0 - amount)).selfBalance = s.selfBalance := rfl
  omega

private theorem vaultSolvencyInv_writeSlot_sub_debit (s : ContractState) (amount : Uint256)
    (hInv : vaultSolvencyInv s) (hamt : amount.val ≤ (s.storage 0).val)
    (hbal : amount.val ≤ s.selfBalance.val) :
    vaultSolvencyInv { s.writeSlot 0 (s.storage 0 - amount) with
      selfBalance := (s.writeSlot 0 (s.storage 0 - amount)).selfBalance -
        Core.Uint256.ofNat amount.val } := by
  change (s.storage 0 - amount).val ≤ (s.selfBalance - Core.Uint256.ofNat amount.val).val
  rw [uint256_ofNat_val]
  have hsub_owed : (s.storage 0 - amount).val = (s.storage 0).val - amount.val :=
    Core.Uint256.subNoWrap hamt
  have hsub_bal : (s.selfBalance - amount).val = s.selfBalance.val - amount.val :=
    Core.Uint256.subNoWrap hbal
  have hInv' : (s.storage 0).val ≤ s.selfBalance.val := hInv
  omega

/-- `vaultWithdraw` preserves `vaultSolvencyInv` against any `CallbackBounded`
adversary for any `ReentrancySpec` whose invariant is `vaultSolvencyInv`. -/
theorem vaultWithdraw_callbackBounded_preserves_solvency
    (spec : Verity.Core.Reentrancy.ReentrancySpec) (hspec : spec.Inv = vaultSolvencyInv)
    (recipient : Address) (amount : Uint256) (adv : AdversaryModel)
    (hbound : Compiler.CompilationModel.DenoteExternalCalls.CallbackBounded
      (Compiler.CompilationModel.DenoteExternalCalls.EntrypointRegistry.ofList spec.entrypoints) adv)
    (s : ContractState) (hInv : vaultSolvencyInv s) :
    vaultSolvencyInv ((vaultWithdraw recipient amount adv).run s).snd := by
  unfold vaultWithdraw
  simp only [Contract.run, Bind.bind, Verity.bind, getStorage, setStorage, require,
    ContractState.readSlot]
  by_cases hreq : decide (amount ≤ s.storage 0) = true
  · simp only [hreq, ite_true]
    have hamt : amount.val ≤ (s.storage 0).val := of_decide_eq_true hreq
    set s₁ : ContractState := s.writeSlot 0 (s.storage 0 - amount)
    have hs₁_inv : spec.Inv s₁ := hspec ▸ vaultSolvencyInv_writeSlot_sub s amount hInv hamt
    have hs₁_deb :
        ecmValueWord Compiler.Modules.Calls.callWithValueModule
          [Verity.addressToWord recipient, amount, 0, 0] ≤ s₁.selfBalance.val →
        spec.Inv { s₁ with selfBalance := s₁.selfBalance -
          (ecmValueWord Compiler.Modules.Calls.callWithValueModule
            [Verity.addressToWord recipient, amount, 0, 0] : Core.Uint256) } := by
      intro hbal; rw [hspec]
      simp only [ecmValueWord_callWithValueModule] at hbal ⊢
      exact vaultSolvencyInv_writeSlot_sub_debit s amount hInv hamt hbal
    have hframe : ∀ w c r b, spec.Inv w →
        spec.Inv { w with calls := c, returndata := r, rawReturndata := b } := by
      intro w c r b hw; rw [hspec] at hw ⊢; exact hw
    have hpres := ecmDoWords_callbackBounded_preserves spec
      Compiler.Modules.Calls.callWithValueModule adv
      [Verity.addressToWord recipient, amount, 0, 0] 0 s₁ hbound hframe hs₁_inv hs₁_deb
    rw [hspec] at hpres
    cases hecm : ecmDoWords Compiler.Modules.Calls.callWithValueModule adv
        [Verity.addressToWord recipient, amount, 0, 0] 0 s₁ with
    | success u s₂ => simp only [Contract.run, hecm, ContractResult.snd] at hpres ⊢; exact hpres
    | «revert» msg s₂ => simp only [ContractResult.snd]; exact hInv
  · simp only [hreq, Bool.false_eq_true, ite_false, ContractResult.snd]
    exact hInv

/-- Soundness witness (#2561): a buggy withdrawal that omits the `owed` update
before `ecmDoWords Calls.callWithValueModule` violates `vaultSolvencyInv` because
`ecmDoWords` debits `selfBalance`. -/
example :
    let s₀ : ContractState := ({ defaultState with selfBalance := 10 }).writeSlot 0 10
    let buggyWithdraw : Contract Unit :=
      ecmDoWords Compiler.Modules.Calls.callWithValueModule .stub [1, 10, 0, 0] 0
    vaultSolvencyInv s₀ ∧ ¬ vaultSolvencyInv ((buggyWithdraw.run s₀).snd) := by
  decide

end Contracts
