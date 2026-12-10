import Compiler.Proofs.SolidityImport.SolAST.Syntax
import Compiler.Proofs.SolidityImport.Solcore.Runtime
import Compiler.Proofs.SolidityImport.Solcore.WordAlignment

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST

open Compiler.CompilationModel (PackedBits ErrorDef)
open Compiler.CompilationModel.Denote (DenoteOracle)
open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (SolcoreExecState SolcoreFrameSnapshot)

/-!
# Stage 1 Certified Solidity AST (`SolAST`) Fuel-Indexed Evaluator

Defines the big-step functional operational semantics of `SolAST` with strict
`solc 0.8.35 --via-ir` left-to-right evaluation order:
- `SolTxEnv`, `SolState`, `SolOutcome`, `ExprOutcome`, and `AssumedSemantics`.
- Checked and unchecked two's-complement / unsigned modular arithmetic matching
  Solidity 0.8 `Panic(0x11)` and `Panic(0x12)` revert encodings.
- Sub-word packed storage reads/writes aligned with `Denote.packedWordWrite`.
- Mutual fuel-indexed evaluators `evalExpr`, `evalExprList`, `evalStmt`,
  `evalStmtList`, `evalInternalCall`, and external entry wrapper `evalEntry`.
- Core structural and stepping `@[simp]` lemmas (fully mechanized).
-/

/-! ## 1. Runtime Environments, States, Outcomes, and Assumed Oracle -/

/-- Immutable transaction and block context (10 EVM env words + selector + immutables). -/
structure SolTxEnv where
  msgSender : Word := Word.zero
  msgValue : Word := Word.zero
  thisAddress : Word := Word.zero
  txOrigin : Word := Word.zero
  blockTimestamp : Word := Word.zero
  blockNumber : Word := Word.zero
  chainId : Word := Word.zero
  baseFee : Word := Word.zero
  gasPrice : Word := Word.zero
  selfBalance : Word := Word.zero
  selector : Nat := 0
  immutables : String → Word := fun _ => Word.zero

/-- Complete `SolAST` evaluation state threading `SolcoreExecState`, `SolTxEnv`,
    and lexical `unchecked { ... }` mode. -/
structure SolState where
  exec : SolcoreExecState
  txEnv : SolTxEnv
  inUnchecked : Bool := false

/-- Statement/entry evaluation outcome distinguishing fall-through continuation,
    explicit return, revert with ABI bytes + rollback checkpoint, and fuel exhaustion. -/
inductive SolOutcome where
  | cont (st : SolState)
  | ret (vals : List Word) (st : SolState)
  | rev (bytes : List UInt8) (checkpoint : SolcoreFrameSnapshot)
  | outOfFuel

/-- Expression evaluation outcome (multi-word for tuples / internal calls). -/
inductive ExprOutcome where
  | ok (vals : List Word) (st : SolState)
  | rev (bytes : List UInt8) (cp : SolcoreFrameSnapshot)
  | outOfFuel

/-- Single-word expression evaluation outcome. -/
inductive ExprWordOutcome where
  | ok (val : Word) (st : SolState)
  | rev (bytes : List UInt8) (cp : SolcoreFrameSnapshot)
  | outOfFuel

/-- Project a multi-word `ExprOutcome` to a single word (failing closed on arity mismatch). -/
def ExprOutcome.toOne : ExprOutcome → ExprWordOutcome
  | .ok [w] st => .ok w st
  | .ok _ st => .rev [] st.exec.checkpoint
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

@[simp] theorem ExprOutcome.toOne_ok_singleton (w : Word) (st : SolState) :
    (ExprOutcome.ok [w] st).toOne = .ok w st := rfl

@[simp] theorem ExprOutcome.toOne_rev (bytes : List UInt8) (cp : SolcoreFrameSnapshot) :
    (ExprOutcome.rev bytes cp).toOne = .rev bytes cp := rfl

@[simp] theorem ExprOutcome.toOne_outOfFuel :
    ExprOutcome.outOfFuel.toOne = .outOfFuel := rfl

/-! ### External-call environment

A high-level external call (`SolStmt.extCall`) is evaluated by SolAST itself: target and
arguments, the code-size check, the ABI encoding of the calldata, revert pass-through and
the decoding of the returned words with the ABI decoder's validation. What the *callee* does
is the explicit environment `ExtCallEnv`: it answers a request, given the caller's state, with
the returned bytes and, for a state-changing call, the caller-side world to adopt afterwards
(the callee may re-enter the caller, so the caller's own storage, transient storage and log
journal after the call are the environment's, as SolidCore's `adoptWorld` adopts them). -/

/-- A message call as the callee sees it (value-free: solc's `{value: v}` is not imported). -/
structure ExtRequest where
  isStatic : Bool
  caller : Nat
  target : Nat
  calldata : List UInt8
  deriving Repr, DecidableEq

/-- The caller-side part of the world after a successful state-changing call. -/
structure ExtPost where
  world : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.WorldState
  transientStorage : Word → Word
  journal : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.TransactionJournal

/-- The environment's answer: success with return data and the post-call caller world, or
    failure (revert or exceptional halt) with the exact revert bytes (empty for a halt). -/
inductive ExtResponse where
  | success (data : List UInt8) (post : ExtPost)
  | failure (data : List UInt8)

/-- Explicit meaning of external calls: the callee's answer and the code size of accounts. -/
structure ExtCallEnv where
  call : ExtRequest → SolState → ExtResponse
  codeSize : Nat → SolState → Nat

/-- An environment in which every call fails with empty data (the default). -/
def ExtCallEnv.failing : ExtCallEnv where
  call := fun _ _ => .failure []
  codeSize := fun _ _ => 0

/-- Explicit semantic oracle for `AssumedTag`-delimited inline assembly, external
    calls, dynamic ABI codecs, and loops, and the external-call environment of
    `SolStmt.extCall`. -/
structure AssumedSemantics where
  evalExpr : AssumedTag → List Word → SolState → (List Word × SolState) ⊕ List UInt8
  evalStmt : AssumedTag → List Word → List String → SolState → SolOutcome
  ext : ExtCallEnv := ExtCallEnv.failing

/-! ## 2. Pure Environment, Arithmetic, Cast, and Packed Storage Helpers -/

/-- Canonical `Word` encoding of `Bool` (`1` for `true`, `0` for `false`). -/
def wordOfBool (b : Bool) : Word :=
  if b then Word.ofNatModulo 1 else Word.zero

@[simp] theorem wordOfBool_true : wordOfBool true = Word.ofNatModulo 1 := rfl
@[simp] theorem wordOfBool_false : wordOfBool false = Word.zero := rfl

/-- Read an EVM transaction/block environment word from `SolTxEnv`. -/
def evalEnvVar (txEnv : SolTxEnv) : SolEnvVar → Word
  | .msgSender => txEnv.msgSender
  | .msgValue => txEnv.msgValue
  | .thisAddress => txEnv.thisAddress
  | .txOrigin => txEnv.txOrigin
  | .blockTimestamp => txEnv.blockTimestamp
  | .blockNumber => txEnv.blockNumber
  | .chainId => txEnv.chainId
  | .baseFee => txEnv.baseFee
  | .gasPrice => txEnv.gasPrice
  | .selfBalance => txEnv.selfBalance

/-- Minimum signed integer `-2^(bits - 1)` for `intN bits`. -/
def signedMinInt (bits : Nat) : Int :=
  -Int.ofNat (2 ^ (bits - 1))

/-- Maximum signed integer `2^(bits - 1) - 1` for `intN bits`. -/
def signedMaxInt (bits : Nat) : Int :=
  Int.ofNat (2 ^ (bits - 1)) - 1

/-- True iff `z` fits in two's-complement `intN bits` (`0 < bits ≤ 256`). -/
def signedIntFits (bits : Nat) (z : Int) : Bool :=
  decide (0 < bits ∧ bits ≤ 256 ∧ signedMinInt bits ≤ z ∧ z ≤ signedMaxInt bits)

/-- Checked/unchecked Solidity 0.8 addition (`Panic(0x11)` on overflow). -/
def checkedAdd (ty : SolType) (checked : Bool) (lhs rhs : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean lhs
      let b := (SolType.uintN bits).clean rhs
      if checked then
        if 0 < bits ∧ bits ≤ 256 ∧ a.val + b.val < 2 ^ bits then
          .ok ((SolType.uintN bits).clean (a.add b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.add b))
  | .intN bits =>
      let a := (SolType.intN bits).clean lhs
      let b := (SolType.intN bits).clean rhs
      if checked then
        if signedIntFits bits ((a.toInt256 : Int) + (b.toInt256 : Int)) then
          .ok ((SolType.intN bits).clean (a.add b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.intN bits).clean (a.add b))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 subtraction (`Panic(0x11)` on underflow/overflow). -/
def checkedSub (ty : SolType) (checked : Bool) (lhs rhs : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean lhs
      let b := (SolType.uintN bits).clean rhs
      if checked then
        if 0 < bits ∧ bits ≤ 256 ∧ b.val ≤ a.val then
          .ok ((SolType.uintN bits).clean (a.sub b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.sub b))
  | .intN bits =>
      let a := (SolType.intN bits).clean lhs
      let b := (SolType.intN bits).clean rhs
      if checked then
        if signedIntFits bits ((a.toInt256 : Int) - (b.toInt256 : Int)) then
          .ok ((SolType.intN bits).clean (a.sub b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.intN bits).clean (a.sub b))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 multiplication (`Panic(0x11)` on overflow). -/
def checkedMul (ty : SolType) (checked : Bool) (lhs rhs : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean lhs
      let b := (SolType.uintN bits).clean rhs
      if checked then
        if 0 < bits ∧ bits ≤ 256 ∧ a.val * b.val < 2 ^ bits then
          .ok ((SolType.uintN bits).clean (a.mul b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.mul b))
  | .intN bits =>
      let a := (SolType.intN bits).clean lhs
      let b := (SolType.intN bits).clean rhs
      if checked then
        if signedIntFits bits ((a.toInt256 : Int) * (b.toInt256 : Int)) then
          .ok ((SolType.intN bits).clean (a.mul b))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.intN bits).clean (a.mul b))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 division (`Panic(0x12)` on zero divisor in both
    checked and unchecked mode; `Panic(0x11)` on signed `MIN_INT / -1` when checked). -/
def checkedDiv (ty : SolType) (checked : Bool) (lhs rhs : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean lhs
      let b := (SolType.uintN bits).clean rhs
      if b.val = 0 then
        .error (Denote.panicBytes 0x12)
      else if checked ∧ ¬ (0 < bits ∧ bits ≤ 256) then
        .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.udiv b))
  | .intN bits =>
      let a := (SolType.intN bits).clean lhs
      let b := (SolType.intN bits).clean rhs
      if b.val = 0 then
        .error (Denote.panicBytes 0x12)
      else if checked then
        if ¬ (0 < bits ∧ bits ≤ 256) ∨
            ((a.toInt256 : Int) = signedMinInt bits ∧ (b.toInt256 : Int) = -1) then
          .error (Denote.panicBytes 0x11)
        else
          .ok ((SolType.intN bits).clean (a.sdiv b))
      else
        .ok ((SolType.intN bits).clean (a.sdiv b))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 modulo (`Panic(0x12)` on zero divisor in both
    checked and unchecked mode; `MIN_INT % -1 == 0` does not overflow). -/
def checkedMod (ty : SolType) (checked : Bool) (lhs rhs : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean lhs
      let b := (SolType.uintN bits).clean rhs
      if b.val = 0 then
        .error (Denote.panicBytes 0x12)
      else if checked ∧ ¬ (0 < bits ∧ bits ≤ 256) then
        .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.umod b))
  | .intN bits =>
      let a := (SolType.intN bits).clean lhs
      let b := (SolType.intN bits).clean rhs
      if b.val = 0 then
        .error (Denote.panicBytes 0x12)
      else if checked ∧ ¬ (0 < bits ∧ bits ≤ 256) then
        .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.intN bits).clean (a.smod b))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 unary negation (`Panic(0x11)` on `MIN_INT`). -/
def checkedNeg (ty : SolType) (checked : Bool) (arg : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .intN bits =>
      let a := (SolType.intN bits).clean arg
      if checked then
        if ¬ (0 < bits ∧ bits ≤ 256) ∨ (a.toInt256 : Int) = signedMinInt bits then
          .error (Denote.panicBytes 0x11)
        else
          .ok ((SolType.intN bits).clean (Word.zero.sub a))
      else
        .ok ((SolType.intN bits).clean (Word.zero.sub a))
  | .uintN bits =>
      let a := (SolType.uintN bits).clean arg
      if checked then
        if 0 < bits ∧ bits ≤ 256 ∧ a.val = 0 then
          .ok Word.zero
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (Word.zero.sub a))
  | _ => .error []

/-- Checked/unchecked Solidity 0.8 exponentiation (`Panic(0x11)` on overflow). -/
def checkedExp (ty : SolType) (checked : Bool) (base exp : Word) : Except (List UInt8) Word :=
  match ty.base with
  | .uintN bits =>
      let a := (SolType.uintN bits).clean base
      if checked then
        if ¬ (0 < bits ∧ bits ≤ 256) then
          .error (Denote.panicBytes 0x11)
        else if exp.val = 0 ∨ a.val ≤ 1 then
          .ok ((SolType.uintN bits).clean (a.pow exp))
        else if exp.val < bits ∧ a.val ^ exp.val < 2 ^ bits then
          .ok ((SolType.uintN bits).clean (a.pow exp))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.uintN bits).clean (a.pow exp))
  | .intN bits =>
      let a := (SolType.intN bits).clean base
      let la : Int := (a.toInt256 : Int)
      if checked then
        if ¬ (0 < bits ∧ bits ≤ 256) then
          .error (Denote.panicBytes 0x11)
        else if exp.val = 0 then
          if signedIntFits bits 1 then .ok ((SolType.intN bits).clean (a.pow exp))
          else .error (Denote.panicBytes 0x11)
        else if la = 0 ∨ la = 1 then
          if signedIntFits bits la then .ok ((SolType.intN bits).clean (a.pow exp))
          else .error (Denote.panicBytes 0x11)
        else if la = -1 then
          let res : Int := if exp.val % 2 = 0 then 1 else -1
          if signedIntFits bits res then .ok ((SolType.intN bits).clean (a.pow exp))
          else .error (Denote.panicBytes 0x11)
        else if exp.val < bits ∧ signedIntFits bits (la ^ exp.val) then
          .ok ((SolType.intN bits).clean (a.pow exp))
        else
          .error (Denote.panicBytes 0x11)
      else
        .ok ((SolType.intN bits).clean (a.pow exp))
  | _ => .error []

/-- Pure unary operator evaluation. -/
def evalPureUnOp (op : SolUnOp) (ty : SolType) (checked : Bool) (arg : Word) :
    Except (List UInt8) Word :=
  match op with
  | .neg => checkedNeg ty checked arg
  | .bitNot => .ok (ty.clean ((ty.clean arg).bitNot))
  | .logNot => .ok (wordOfBool ((ty.clean arg).val == 0))

/-- Pure non-short-circuit binary operator evaluation (`logAnd`/`logOr` also have
    non-short-circuit fallbacks here, while `evalExpr` short-circuits them directly). -/
def evalPureBinOp (op : SolBinOp) (ty : SolType) (checked : Bool) (lhs rhs : Word) :
    Except (List UInt8) Word :=
  match op with
  | .add => checkedAdd ty checked lhs rhs
  | .sub => checkedSub ty checked lhs rhs
  | .mul => checkedMul ty checked lhs rhs
  | .div => checkedDiv ty checked lhs rhs
  | .mod => checkedMod ty checked lhs rhs
  | .exp => checkedExp ty checked lhs rhs
  | .bitAnd => .ok (ty.clean ((ty.clean lhs).bitAnd (ty.clean rhs)))
  | .bitOr => .ok (ty.clean ((ty.clean lhs).bitOr (ty.clean rhs)))
  | .bitXor => .ok (ty.clean ((ty.clean lhs).bitXor (ty.clean rhs)))
  | .shl => .ok (ty.clean ((ty.clean lhs).shiftLeft rhs))
  | .shr =>
      if ty.isSigned then
        .ok (ty.clean ((ty.clean lhs).shiftArithmeticRight rhs))
      else
        .ok (ty.clean ((ty.clean lhs).shiftRight rhs))
  | .eq => .ok (wordOfBool (ty.clean lhs == ty.clean rhs))
  | .neq => .ok (wordOfBool (ty.clean lhs != ty.clean rhs))
  | .lt =>
      let a := ty.clean lhs
      let b := ty.clean rhs
      if ty.isSigned then
        .ok (wordOfBool (decide ((a.toInt256 : Int) < (b.toInt256 : Int))))
      else
        .ok (wordOfBool (decide (a.val < b.val)))
  | .le =>
      let a := ty.clean lhs
      let b := ty.clean rhs
      if ty.isSigned then
        .ok (wordOfBool (decide ((a.toInt256 : Int) ≤ (b.toInt256 : Int))))
      else
        .ok (wordOfBool (decide (a.val ≤ b.val)))
  | .gt =>
      let a := ty.clean lhs
      let b := ty.clean rhs
      if ty.isSigned then
        .ok (wordOfBool (decide ((b.toInt256 : Int) < (a.toInt256 : Int))))
      else
        .ok (wordOfBool (decide (b.val < a.val)))
  | .ge =>
      let a := ty.clean lhs
      let b := ty.clean rhs
      if ty.isSigned then
        .ok (wordOfBool (decide ((b.toInt256 : Int) ≤ (a.toInt256 : Int))))
      else
        .ok (wordOfBool (decide (b.val ≤ a.val)))
  | .logAnd => .ok (wordOfBool ((lhs.val != 0) && (rhs.val != 0)))
  | .logOr => .ok (wordOfBool ((lhs.val != 0) || (rhs.val != 0)))

/-- Explicit Solidity 0.8.35 type conversion (`Panic(0x21)` on out-of-range enum cast,
    alignment shifts between right-aligned `uintN`/`address` and left-aligned `bytesN`). -/
def evalCast (fromTy toTy : SolType) (w : Word) : Except (List UInt8) Word :=
  let cleanIn := fromTy.clean w
  match fromTy.base, toTy.base with
  | .bytesN n, .uintN _ =>
      .ok (toTy.clean (cleanIn.shiftRight (Word.ofNatModulo (8 * (32 - n)))))
  | .bytesN n, .address =>
      .ok (toTy.clean (cleanIn.shiftRight (Word.ofNatModulo (8 * (32 - n)))))
  | .uintN _, .bytesN n =>
      .ok (toTy.clean (cleanIn.shiftLeft (Word.ofNatModulo (8 * (32 - n)))))
  | .address, .bytesN n =>
      .ok (toTy.clean (cleanIn.shiftLeft (Word.ofNatModulo (8 * (32 - n)))))
  | _, .enumTy maxVal =>
      if cleanIn.val ≤ maxVal then
        .ok cleanIn
      else
        .error (Denote.panicBytes 0x21)
  | _, _ =>
      .ok (toTy.clean cleanIn)

/-- Extract a packed subfield from a 256-bit storage word (`raw >> offset & mask`). -/
def packedReadWord (raw : Word) (packed : Option PackedBits) : Word :=
  match packed with
  | none => raw
  | some pb =>
      (raw.shiftRight (Word.ofNatModulo pb.offset)).bitAnd
        (Word.ofNatModulo (Denote.packedMaskNat pb))

/-- Splice a value into a 256-bit storage word, aligned with `Denote.packedWordWrite`. -/
def packedWriteWord (current val : Word) (packed : Option PackedBits) : Word :=
  match packed with
  | none => val
  | some pb => Word.ofNatModulo (Denote.packedWordWrite current.val val.val pb)

@[simp] theorem packedReadWord_none (raw : Word) :
    packedReadWord raw none = raw := rfl

@[simp] theorem packedWriteWord_none (current val : Word) :
    packedWriteWord current val none = val := rfl

/-! ### External-call encoding and decoding (solc ABI v2, static types) -/

/-- The four selector bytes, big-endian. -/
def selectorBytes (selector : Nat) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat (selector / 256 ^ (3 - i) % 256)

/-- Calldata of a call: selector, then each argument word cleaned at its type. -/
def extCalldata (spec : ExtCallSpec) (argWords : List Word) : List UInt8 :=
  selectorBytes spec.selector ++
    (List.zipWith SolType.clean spec.argTys argWords).flatMap fun w => Denote.wordBytes w.val

/-- Big-endian value of the 32 bytes at `32 * i` (missing bytes count as absent, so callers
    check the length first). -/
def abiWordAt (data : List UInt8) (i : Nat) : Word :=
  Word.ofNatModulo
    (((data.drop (32 * i)).take 32).foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- solc's decoder for static return types: fewer than `32 * |retTys|` bytes, or a word outside
    its type's range, reverts with empty data; extra bytes are ignored. Measured:
    `test/SolAstExternalCalls.t.sol` (`testShortReturn`, `testLongReturn`,
    `testRangeValidation`). -/
def decodeReturn (retTys : List SolType) (data : List UInt8) : Option (List Word) :=
  if data.length < 32 * retTys.length then none
  else
    let ws := (List.range retTys.length).map (abiWordAt data)
    if (List.zipWith SolType.inRange retTys ws).all id then some ws else none

/-- Bind call results to locals (empty names are skipped). -/
def bindOuts (exec : SolcoreExecState) : List String → List Word → SolcoreExecState
  | n :: ns, w :: ws => bindOuts (if n.isEmpty then exec else exec.setLocal n w) ns ws
  | _, _ => exec

/-- Adopt the caller-side world the environment returns after a state-changing call. -/
def ExtPost.adopt (post : ExtPost) (st : SolState) : SolState :=
  { st with exec := { st.exec with
      world := post.world, transientStorage := post.transientStorage, journal := post.journal } }

/-- `outs = I(target).f(args)` once target and arguments are evaluated, as solc 0.8.35
    compiles it: code-size check iff no return values; request with the encoded calldata;
    failure passes the callee's revert bytes through; success adopts the post-call world
    (a static call keeps the caller state) and decodes the return words. -/
def evalExtCall (env : ExtCallEnv) (st : SolState) (outs : List String) (spec : ExtCallSpec)
    (targetWord : Word) (argWords : List Word) : SolOutcome :=
  let target := targetWord.val % 2 ^ 160
  if spec.checksCode && env.codeSize target st == 0 then .rev [] st.exec.checkpoint
  else
    let req : ExtRequest :=
      { isStatic := spec.isStatic, caller := st.txEnv.thisAddress.val, target
        calldata := extCalldata spec argWords }
    match env.call req st with
    | .failure data => .rev data st.exec.checkpoint
    | .success data post =>
        let st' := if spec.isStatic then st else post.adopt st
        match decodeReturn spec.retTys data with
        | none => .rev [] st'.exec.checkpoint
        | some ws => .cont { st' with exec := bindOuts st'.exec outs ws }

/-! ## 3. Frame Parameter / Return / Modifier Preparation Helpers -/

/-- Check parameter count and `SolType.inRange` on every parameter word. -/
def paramsInRange : List SolParam → List Word → Bool
  | [], [] => true
  | p :: ps, w :: ws => p.ty.inRange w && paramsInRange ps ws
  | _, _ => false

@[simp] theorem paramsInRange_nil : paramsInRange [] [] = true := rfl

@[simp] theorem paramsInRange_cons (p : SolParam) (ps : List SolParam) (w : Word) (ws : List Word) :
    paramsInRange (p :: ps) (w :: ws) = (p.ty.inRange w && paramsInRange ps ws) := rfl

/-- Zero-initialize named return variables in `exec.locals`. -/
def initNamedReturns (exec : SolcoreExecState) : List SolParam → SolcoreExecState
  | [] => exec
  | r :: rs =>
      let exec' := if r.name.isEmpty then exec else exec.setLocal r.name Word.zero
      initNamedReturns exec' rs

/-- Bind function parameters in `exec.locals` (skipping unnamed parameters). -/
def bindParams (exec : SolcoreExecState) : List SolParam → List Word → SolcoreExecState
  | [], _ => exec
  | _, [] => exec
  | p :: ps, v :: vs =>
      let exec' := if p.name.isEmpty then exec else exec.setLocal p.name (p.ty.clean v)
      bindParams exec' ps vs

/-- Bind optional tuple target names left-to-right. -/
def bindTupleLocals (exec : SolcoreExecState) : List (Option String) → List Word → SolcoreExecState
  | [], _ => exec
  | _, [] => exec
  | none :: ns, _ :: vs => bindTupleLocals exec ns vs
  | some name :: ns, v :: vs => bindTupleLocals (exec.setLocal name v) ns vs

/-- Read current values of return declarations on function fall-through / `return;`. -/
def collectNamedReturnWords (exec : SolcoreExecState) (returns : List SolParam) : List Word :=
  returns.map fun r =>
    if r.name.isEmpty then Word.zero else r.ty.clean (exec.getLocal r.name)

mutual
/-- Substitute `.placeholder` (`_`) with `.block inner` for nested modifier composition. -/
def substPlaceholder (inner : List SolStmt) : SolStmt → SolStmt
  | .placeholder => .block inner
  | .block ss => .block (substPlaceholderList inner ss)
  | .uncheckedBlock ss => .uncheckedBlock (substPlaceholderList inner ss)
  | .ifStmt cond t e => .ifStmt cond (substPlaceholderList inner t) (substPlaceholderList inner e)
  | s => s

def substPlaceholderList (inner : List SolStmt) : List SolStmt → List SolStmt
  | [] => []
  | s :: rest => substPlaceholder inner s :: substPlaceholderList inner rest
end

/-- Lower modifier parameter bindings to local declaration statements. -/
def modifierParamDecls (params : List SolParam) (args : List SolExpr) : Option (List SolStmt) :=
  if params.length != args.length then
    none
  else
    some ((params.zip args).map fun (p, a) =>
      if p.name.isEmpty then .exprStmt a else .declLocal p.name p.ty (some a))

/-- Inline inner modifiers around `fnBody` when multiple modifiers are stacked. -/
def inlineModifiers (c : SolContract) : List SolModifierCall → List SolStmt → Option (List SolStmt)
  | [], body => some body
  | mc :: rest, body => do
      let inner ← inlineModifiers c rest body
      let modDef ← c.findMod? mc.modName
      let decls ← modifierParamDecls modDef.params mc.args
      pure (decls ++ substPlaceholderList inner modDef.body)

/-- Prepare `(outerStmts, innerBody?)` for executing `fn.modifiers` around `fn.body`.
    - When `fn.modifiers = []`, runs `(fn.body, none)` directly.
    - When `fn.modifiers = mc :: rest`, runs `mc`'s body with `innerBody = some inner`
      so `.placeholder` executes `inner` via `evalStmt`'s `innerBody` parameter. -/
def prepareModifiedBody (c : SolContract) :
    List SolModifierCall → List SolStmt → Option (List SolStmt × Option (List SolStmt))
  | [], fnBody => some (fnBody, none)
  | mc :: rest, fnBody => do
      let inner ← inlineModifiers c rest fnBody
      let modDef ← c.findMod? mc.modName
      let decls ← modifierParamDecls modDef.params mc.args
      pure (decls ++ modDef.body, some inner)

/-! ## 4. Fuel-Indexed Mutual Evaluator -/

mutual

/-- Evaluate a `SolExpr` in strict left-to-right (`via-IR`) order. -/
def evalExpr (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (st : SolState) (e : SolExpr) : ExprOutcome :=
  match e with
  | .lit val ty =>
      .ok [ty.clean val] st
  | .var name ty =>
      .ok [ty.clean (st.exec.getLocal name)] st
  | .immutable name ty =>
      .ok [ty.clean (st.txEnv.immutables name)] st
  | .env v =>
      .ok [evalEnvVar st.txEnv v] st
  | .erc7201Root slotConst _ =>
      .ok [slotConst] st
  | .topSlot slotConst _ =>
      .ok [slotConst] st
  | .mapIndex baseSlot key _ _ =>
      match (evalExpr fuel c oracle assumed st baseSlot).toOne with
      | .ok slotWord st1 =>
          match (evalExpr fuel c oracle assumed st1 key).toOne with
          | .ok keyWord st2 =>
              .ok [Word.ofNatModulo (oracle.mappingSlot slotWord.val keyWord.val)] st2
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .structFieldSlot baseSlot wordOffset _ =>
      match (evalExpr fuel c oracle assumed st baseSlot).toOne with
      | .ok slotWord st1 =>
          .ok [Word.ofNatModulo (slotWord.val + wordOffset)] st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .storageRead slotExpr packed ty =>
      match (evalExpr fuel c oracle assumed st slotExpr).toOne with
      | .ok slotWord st1 =>
          let raw := st1.exec.sload slotWord
          .ok [ty.clean (packedReadWord raw packed)] st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .unOp op ty checked arg =>
      match (evalExpr fuel c oracle assumed st arg).toOne with
      | .ok argWord st1 =>
          let effChecked := checked && !st1.inUnchecked
          match evalPureUnOp op ty effChecked argWord with
          | .ok res => .ok [res] st1
          | .error bytes => .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .binOp .logAnd _ _ lhs rhs =>
      match (evalExpr fuel c oracle assumed st lhs).toOne with
      | .ok wL st1 =>
          if wL.val = 0 then
            .ok [Word.zero] st1
          else
            match (evalExpr fuel c oracle assumed st1 rhs).toOne with
            | .ok wR st2 => .ok [wordOfBool (wR.val != 0)] st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .binOp .logOr _ _ lhs rhs =>
      match (evalExpr fuel c oracle assumed st lhs).toOne with
      | .ok wL st1 =>
          if wL.val ≠ 0 then
            .ok [Word.ofNatModulo 1] st1
          else
            match (evalExpr fuel c oracle assumed st1 rhs).toOne with
            | .ok wR st2 => .ok [wordOfBool (wR.val != 0)] st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .binOp op ty checked lhs rhs =>
      match (evalExpr fuel c oracle assumed st lhs).toOne with
      | .ok wL st1 =>
          match (evalExpr fuel c oracle assumed st1 rhs).toOne with
          | .ok wR st2 =>
              let effChecked := checked && !st2.inUnchecked
              match evalPureBinOp op ty effChecked wL wR with
              | .ok res => .ok [res] st2
              | .error bytes => .rev bytes st2.exec.checkpoint
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .cast fromTy toTy arg =>
      match (evalExpr fuel c oracle assumed st arg).toOne with
      | .ok argWord st1 =>
          match evalCast fromTy toTy argWord with
          | .ok res => .ok [res] st1
          | .error bytes => .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .cond condE thenE elseE =>
      match (evalExpr fuel c oracle assumed st condE).toOne with
      | .ok wC st1 =>
          if wC.val ≠ 0 then
            evalExpr fuel c oracle assumed st1 thenE
          else
            evalExpr fuel c oracle assumed st1 elseE
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .internalCall callee args retTys =>
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords stArgs =>
          match fuel with
          | 0 => .outOfFuel
          | fuel' + 1 => evalInternalCall fuel' c oracle assumed stArgs callee argWords retTys
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .assumedExpr tag args retTys =>
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords stArgs =>
          match assumed.evalExpr tag argWords stArgs with
          | .inl (retWords, stPost) =>
              if retWords.length == retTys.length then
                .ok (List.zipWith SolType.clean retTys retWords) stPost
              else
                .rev [] stPost.exec.checkpoint
          | .inr revBytes =>
              .rev revBytes stArgs.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
termination_by (fuel, 0, sizeOf e)

/-- Evaluate a list of scalar expressions strictly left-to-right, threading `SolState`. -/
def evalExprList (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (st : SolState) (es : List SolExpr) : ExprOutcome :=
  match es with
  | [] => .ok [] st
  | e :: rest =>
      match (evalExpr fuel c oracle assumed st e).toOne with
      | .ok w st1 =>
          match evalExprList fuel c oracle assumed st1 rest with
          | .ok ws st2 => .ok (w :: ws) st2
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
termination_by (fuel, 0, sizeOf es)

/-- Evaluate a single `SolStmt` with optional `innerBody` for modifier `.placeholder`. -/
def evalStmt (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (innerBody : Option (List SolStmt))
    (st : SolState) (s : SolStmt) : SolOutcome :=
  match s with
  | .skip =>
      .cont st
  | .block stmts =>
      evalStmtList fuel c oracle assumed innerBody st stmts
  | .uncheckedBlock stmts =>
      let savedUnchecked := st.inUnchecked
      match evalStmtList fuel c oracle assumed innerBody { st with inUnchecked := true } stmts with
      | .cont st1 => .cont { st1 with inUnchecked := savedUnchecked }
      | .ret vals st1 => .ret vals { st1 with inUnchecked := savedUnchecked }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .declLocal name ty none =>
      .cont { st with exec := st.exec.setLocal name (ty.clean Word.zero) }
  | .declLocal name ty (some initExpr) =>
      match (evalExpr fuel c oracle assumed st initExpr).toOne with
      | .ok w st1 => .cont { st1 with exec := st1.exec.setLocal name (ty.clean w) }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .assignLocal name ty rhs =>
      match (evalExpr fuel c oracle assumed st rhs).toOne with
      | .ok w st1 => .cont { st1 with exec := st1.exec.setLocal name (ty.clean w) }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .assignTuple names rhs =>
      match evalExpr fuel c oracle assumed st rhs with
      | .ok vals st1 =>
          if vals.length == names.length then
            .cont { st1 with exec := bindTupleLocals st1.exec names vals }
          else
            .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .storageWrite slotExpr packed ty rhs =>
      -- `solc 0.8.35` (legacy and via-IR) evaluates the right-hand side first, then the
      -- left-hand side's slot (mapping keys left to right), then writes. Measured: for
      -- `m[k()].b = v()` the trace is `v, k`, and when both revert `v`'s error is returned.
      match (evalExpr fuel c oracle assumed st rhs).toOne with
      | .ok valWord st1 =>
          match (evalExpr fuel c oracle assumed st1 slotExpr).toOne with
          | .ok slotWord st2 =>
              let current := st2.exec.sload slotWord
              let updated := packedWriteWord current (ty.clean valWord) packed
              .cont { st2 with exec := st2.exec.sstore slotWord updated }
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .ifStmt cond thenBr elseBr =>
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            evalStmtList fuel c oracle assumed innerBody st1 thenBr
          else
            evalStmtList fuel c oracle assumed innerBody st1 elseBr
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .reqEmpty cond =>
      -- `solc 0.8.35`: `require(c)` and `revert()` revert with empty data (measured), unlike
      -- `require(c, "")`, which reverts with `Error("")`.
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then .cont st1 else .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .reqString cond msg =>
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            .cont st1
          else
            .rev (Denote.errorStringBytes msg) st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .reqError cond errName args =>
      -- `solc 0.8.35` (legacy and via-IR) evaluates `cond`, then the error arguments
      -- (even when `cond` holds), then tests `cond`.
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          match evalExprList fuel c oracle assumed st1 args with
          | .ok argWords st2 =>
              if condWord.val ≠ 0 then
                .cont st2
              else
                let bytes :=
                  (Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD []
                .rev bytes st2.exec.checkpoint
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .revertError errName args =>
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 =>
          let bytes :=
            (Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD []
          .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .assertStmt cond =>
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            .cont st1
          else
            .rev (Denote.panicBytes 0x01) st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .emitEvent eventName args =>
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 =>
          let nameHash :=
            Word.ofNatModulo (Denote.oracleBytesHash oracle eventName.toUTF8.data.toList)
          .cont { st1 with exec := st1.exec.emitLog argWords nameHash }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .exprStmt e =>
      match evalExpr fuel c oracle assumed st e with
      | .ok _ st1 => .cont st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .returnStmts vals =>
      match evalExprList fuel c oracle assumed st vals with
      | .ok retWords st1 => .ret retWords st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .placeholder =>
      match innerBody with
      | none => .rev [] st.exec.checkpoint
      | some body =>
          match fuel with
          | 0 => .outOfFuel
          | fuel' + 1 => evalStmtList fuel' c oracle assumed none st body
  | .assumedStmt tag args outLocals =>
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 => assumed.evalStmt tag argWords outLocals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
  | .extCall outs spec target args =>
      -- solc evaluates the target, then the arguments left to right.
      match evalExprList fuel c oracle assumed st (target :: args) with
      | .ok (targetWord :: argWords) st1 =>
          evalExtCall assumed.ext st1 outs spec targetWord argWords
      | .ok [] st1 => .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
termination_by (fuel, 1, sizeOf s)

/-- Sequentially evaluate a list of statements, threading `.cont` states. -/
def evalStmtList (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (innerBody : Option (List SolStmt))
    (st : SolState) (ss : List SolStmt) : SolOutcome :=
  match ss with
  | [] => .cont st
  | s :: rest =>
      match evalStmt fuel c oracle assumed innerBody st s with
      | .cont st1 => evalStmtList fuel c oracle assumed innerBody st1 rest
      | .ret vals st1 => .ret vals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel
termination_by (fuel, 1, sizeOf ss)

/-- Execute an internal call in a fresh local variable frame:
    binds callee parameters, zero-initializes named returns, runs modifiers + body
    with `inUnchecked := false`, and restores caller `locals` & `inUnchecked` on return
    while preserving updated `world`, `transientStorage`, `memory`, `journal`,
    and `checkpoint`. -/
def evalInternalCall (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (stCaller : SolState)
    (callee : String) (argWords : List Word) (retTys : List SolType) : ExprOutcome :=
  match c.findFn? callee with
  | none => .rev [] stCaller.exec.checkpoint
  | some fn =>
      if argWords.length != fn.params.length || fn.returns.length != retTys.length then
        .rev [] stCaller.exec.checkpoint
      else
        match prepareModifiedBody c fn.modifiers fn.body with
        | none => .rev [] stCaller.exec.checkpoint
        | some (outerStmts, innerBody?) =>
            let freshExec : SolcoreExecState := { stCaller.exec with locals := fun _ => none }
            let withReturns := initNamedReturns freshExec fn.returns
            let withParams := bindParams withReturns fn.params argWords
            let calleeSt : SolState :=
              { exec := withParams
                txEnv := stCaller.txEnv
                inUnchecked := false }
            match evalStmtList fuel c oracle assumed innerBody? calleeSt outerStmts with
            | .cont stEnd =>
                let retWords := collectNamedReturnWords stEnd.exec fn.returns
                let restoredSt : SolState :=
                  { exec := { stEnd.exec with locals := stCaller.exec.locals }
                    txEnv := stCaller.txEnv
                    inUnchecked := stCaller.inUnchecked }
                .ok (List.zipWith SolType.clean retTys retWords) restoredSt
            | .ret vals stEnd =>
                let rawWords :=
                  if vals.isEmpty && !fn.returns.isEmpty then
                    collectNamedReturnWords stEnd.exec fn.returns
                  else
                    vals
                if rawWords.length != retTys.length then
                  .rev [] stEnd.exec.checkpoint
                else
                  let restoredSt : SolState :=
                    { exec := { stEnd.exec with locals := stCaller.exec.locals }
                      txEnv := stCaller.txEnv
                      inUnchecked := stCaller.inUnchecked }
                  .ok (List.zipWith SolType.clean retTys rawWords) restoredSt
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
termination_by (fuel, 2, 0)

end

/-- Convenience single-word expression evaluator. -/
def evalExprOne (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (st : SolState) (e : SolExpr) : ExprWordOutcome :=
  (evalExpr fuel c oracle assumed st e).toOne

/-- External entry-point evaluator for a `SolFunction`:
    1. Reverts with empty data if `!fn.isPayable` and `st.txEnv.msgValue ≠ Word.zero`.
    2. Reverts with empty data if `argWords.length != fn.params.length` or any argument
       violates `SolType.inRange`.
    3. Initializes a clean local frame with zero-initialized named returns and bound
       parameters, wraps `fn.modifiers` around `fn.body`, and normalizes normal completion
       to `.ret`. -/
def evalEntry (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (fn : SolFunction) (argWords : List Word)
    (st : SolState) : SolOutcome :=
  if !fn.isPayable && st.txEnv.msgValue != Word.zero then
    .rev [] st.exec.checkpoint
  else if !paramsInRange fn.params argWords then
    .rev [] st.exec.checkpoint
  else
    match prepareModifiedBody c fn.modifiers fn.body with
    | none => .rev [] st.exec.checkpoint
    | some (outerStmts, innerBody?) =>
        let freshExec : SolcoreExecState := { st.exec with locals := fun _ => none }
        let withReturns := initNamedReturns freshExec fn.returns
        let withParams := bindParams withReturns fn.params argWords
        let entrySt : SolState :=
          { exec := withParams
            txEnv := st.txEnv
            inUnchecked := false }
        let retTys := fn.returns.map (·.ty)
        match evalStmtList fuel c oracle assumed innerBody? entrySt outerStmts with
        | .cont stEnd =>
            let retWords := collectNamedReturnWords stEnd.exec fn.returns
            .ret (List.zipWith SolType.clean retTys retWords) stEnd
        | .ret vals stEnd =>
            let rawWords :=
              if vals.isEmpty && !fn.returns.isEmpty then
                collectNamedReturnWords stEnd.exec fn.returns
              else
                vals
            if rawWords.length != retTys.length then
              .rev [] stEnd.exec.checkpoint
            else
              .ret (List.zipWith SolType.clean retTys rawWords) stEnd
        | .rev bytes cp => .rev bytes cp
        | .outOfFuel => .outOfFuel

/-! ## 5. Core Structural and Stepping `@[simp]` Lemmas -/

/-! ### Statement-List Structural Lemmas -/

@[simp] theorem evalStmtList_nil
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) :
    evalStmtList fuel c oracle assumed innerBody st [] = .cont st := by
  rw [evalStmtList]

@[simp] theorem evalStmtList_cons
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (s : SolStmt) (rest : List SolStmt) :
    evalStmtList fuel c oracle assumed innerBody st (s :: rest) =
      match evalStmt fuel c oracle assumed innerBody st s with
      | .cont st1 => evalStmtList fuel c oracle assumed innerBody st1 rest
      | .ret vals st1 => .ret vals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmtList]

@[simp] theorem evalStmtList_append_cont
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt))
    {st stMid : SolState} {s1 : List SolStmt} (s2 : List SolStmt)
    (h1 : evalStmtList fuel c oracle assumed innerBody st s1 = .cont stMid) :
    evalStmtList fuel c oracle assumed innerBody st (s1 ++ s2) =
      evalStmtList fuel c oracle assumed innerBody stMid s2 := by
  induction s1 generalizing st with
  | nil =>
      rw [evalStmtList_nil] at h1
      injection h1 with hEq
      subst hEq
      rfl
  | cons s rest ih =>
      rw [List.cons_append, evalStmtList_cons]
      rw [evalStmtList_cons] at h1
      cases hStep : evalStmt fuel c oracle assumed innerBody st s with
      | cont st1 =>
          rw [hStep] at h1
          exact ih h1
      | ret vals st1 =>
          rw [hStep] at h1
          cases h1
      | rev bytes cp =>
          rw [hStep] at h1
          cases h1
      | outOfFuel =>
          rw [hStep] at h1
          cases h1

/-! ### Expression Stepping Lemmas -/

@[simp] theorem evalExprList_nil
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) :
    evalExprList fuel c oracle assumed st [] = .ok [] st := by
  rw [evalExprList]

@[simp] theorem evalExprList_cons
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (e : SolExpr) (rest : List SolExpr) :
    evalExprList fuel c oracle assumed st (e :: rest) =
      match (evalExpr fuel c oracle assumed st e).toOne with
      | .ok w st1 =>
          match evalExprList fuel c oracle assumed st1 rest with
          | .ok ws st2 => .ok (w :: ws) st2
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExprList]

@[simp] theorem evalExpr_lit
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (val : Word) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.lit val ty) = .ok [ty.clean val] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_var
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (name : String) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.var name ty) =
      .ok [ty.clean (st.exec.getLocal name)] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_immutable
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (name : String) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.immutable name ty) =
      .ok [ty.clean (st.txEnv.immutables name)] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_env
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (v : SolEnvVar) :
    evalExpr fuel c oracle assumed st (.env v) = .ok [evalEnvVar st.txEnv v] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_erc7201Root
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (slotConst : Word) (structName : String) :
    evalExpr fuel c oracle assumed st (.erc7201Root slotConst structName) =
      .ok [slotConst] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_topSlot
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (slotConst : Word) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.topSlot slotConst ty) =
      .ok [slotConst] st := by
  rw [evalExpr]

@[simp] theorem evalExpr_mapIndex
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (baseSlot key : SolExpr) (keyTy valTy : SolType) :
    evalExpr fuel c oracle assumed st (.mapIndex baseSlot key keyTy valTy) =
      match (evalExpr fuel c oracle assumed st baseSlot).toOne with
      | .ok slotWord st1 =>
          match (evalExpr fuel c oracle assumed st1 key).toOne with
          | .ok keyWord st2 =>
              .ok [Word.ofNatModulo (oracle.mappingSlot slotWord.val keyWord.val)] st2
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]

@[simp] theorem evalExpr_structFieldSlot
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (baseSlot : SolExpr) (wordOffset : Nat) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.structFieldSlot baseSlot wordOffset ty) =
      match (evalExpr fuel c oracle assumed st baseSlot).toOne with
      | .ok slotWord st1 => .ok [Word.ofNatModulo (slotWord.val + wordOffset)] st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]

@[simp] theorem evalExpr_storageRead
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (slotExpr : SolExpr) (packed : Option PackedBits) (ty : SolType) :
    evalExpr fuel c oracle assumed st (.storageRead slotExpr packed ty) =
      match (evalExpr fuel c oracle assumed st slotExpr).toOne with
      | .ok slotWord st1 =>
          .ok [ty.clean (packedReadWord (st1.exec.sload slotWord) packed)] st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]

/-! ### Statement Stepping Lemmas -/

@[simp] theorem evalStmt_skip
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) :
    evalStmt fuel c oracle assumed innerBody st .skip = .cont st := by
  rw [evalStmt]

@[simp] theorem evalStmt_declLocal
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (name : String) (ty : SolType) (init : Option SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.declLocal name ty init) =
      match init with
      | none => .cont { st with exec := st.exec.setLocal name Word.zero }
      | some initExpr =>
          match (evalExpr fuel c oracle assumed st initExpr).toOne with
          | .ok w st1 => .cont { st1 with exec := st1.exec.setLocal name (ty.clean w) }
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel := by
  cases init with
  | none =>
      rw [evalStmt]
      simp [SolType.clean_zero]
  | some initExpr =>
      rw [evalStmt]

@[simp] theorem evalStmt_assignLocal
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (name : String) (ty : SolType) (rhs : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.assignLocal name ty rhs) =
      match (evalExpr fuel c oracle assumed st rhs).toOne with
      | .ok w st1 => .cont { st1 with exec := st1.exec.setLocal name (ty.clean w) }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_storageWrite
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (slotExpr : SolExpr) (packed : Option PackedBits) (ty : SolType) (rhs : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.storageWrite slotExpr packed ty rhs) =
      match (evalExpr fuel c oracle assumed st rhs).toOne with
      | .ok valWord st1 =>
          match (evalExpr fuel c oracle assumed st1 slotExpr).toOne with
          | .ok slotWord st2 =>
              let current := st2.exec.sload slotWord
              let updated := packedWriteWord current (ty.clean valWord) packed
              .cont { st2 with exec := st2.exec.sstore slotWord updated }
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_ifStmt
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (cond : SolExpr) (thenBr elseBr : List SolStmt) :
    evalStmt fuel c oracle assumed innerBody st (.ifStmt cond thenBr elseBr) =
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            evalStmtList fuel c oracle assumed innerBody st1 thenBr
          else
            evalStmtList fuel c oracle assumed innerBody st1 elseBr
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_assertStmt
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (cond : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.assertStmt cond) =
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            .cont st1
          else
            .rev (Denote.panicBytes 0x01) st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_revertError
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (errName : String) (args : List SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.revertError errName args) =
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 =>
          let bytes :=
            (Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD []
          .rev bytes st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_returnStmts
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (vals : List SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.returnStmts vals) =
      match evalExprList fuel c oracle assumed st vals with
      | .ok retWords st1 => .ret retWords st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

@[simp] theorem evalStmt_extCall
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (outs : List String) (spec : ExtCallSpec) (target : SolExpr) (args : List SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.extCall outs spec target args) =
      match evalExprList fuel c oracle assumed st (target :: args) with
      | .ok (targetWord :: argWords) st1 =>
          evalExtCall assumed.ext st1 outs spec targetWord argWords
      | .ok [] st1 => .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]

/-! ### Entry-Point Lemmas -/

@[simp] theorem evalEntry_nonpayable_nonzero_reverts
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fn : SolFunction) (argWords : List Word) (st : SolState)
    (hNonPayable : fn.isPayable = false)
    (hNonZero : st.txEnv.msgValue ≠ Word.zero) :
    evalEntry fuel c oracle assumed fn argWords st = .rev [] st.exec.checkpoint := by
  have hBne : (st.txEnv.msgValue != Word.zero) = true := bne_iff_ne.mpr hNonZero
  simp [evalEntry, hNonPayable, hBne]

end Compiler.Proofs.SolidityImport.SolAST
