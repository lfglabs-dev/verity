import Contracts.Smoke.UnalignedMemorySmoke
import Compiler.Proofs.IRGeneration.IRInterpreter
import Verity.Core.Model.DenoteFunctionCalls

/-!
# Unaligned copies: the proof IR and the model against the EVM byte layout

Executable regression checks that the proof IR's `calldatacopy` / `returndatacopy`
(`Compiler.Proofs.IRGeneration.execIRStmts`) and the model's raw call
(`Compiler.CompilationModel.DenoteFunctionCalls.evalExprCall`) agree with EVM memory when
copies are not on one 32-byte grid. The reference is `UnalignedMemory.RefMem`, an explicit
byte array, independent of `IRState` and `ContractState` memory.

- `irCalldatacopy`: `mstore p a; calldatacopy(p+3, 36, 37)`, then `mload` and `keccak256`.
- `irReturndatacopy`: `mstore p a; returndatacopy(p+5, 3, 40)`, then `mload` and `keccak256`.
- `modelRawCall`: a `staticcall` whose input frame starts at `p+2` (37 bytes) and whose
  echoed output lands at `p+70` (33 bytes): the callee's calldata and the output region.
-/

namespace Contracts.Smoke.IRMemoryCopy

open Contracts.Smoke.UnalignedMemory
open Compiler.Proofs.IRGeneration
open Compiler.Yul

/-! ## Proof IR -/

/-- The caller's EVM returndata bytes (the IR keeps `callerWords` as its buffer). -/
def returndataBytes : List UInt8 := callerWords.flatMap (beBytes 32)

/-- IR state with the caller's calldata and a three-word returndata buffer. -/
def irState : IRState :=
  { IRState.initial 0 with
    selector := callerSelector, calldata := callerWords, returndata := callerWords }

/-- Run `stmts` in the IR and read the variables `names` afterwards. -/
def irRun (stmts : List YulStmt) (names : List String) : Option (List Nat) :=
  match execIRStmts 64 irState stmts with
  | .continue post => names.mapM post.getVar
  | _ => none

/-- `mstore(p, a)`. -/
def storeA : YulStmt := .exprStmt (.call "mstore" [.lit p, .lit a])

/-- `let x := mload(offset)`. -/
def loadInto (x : String) (offset : Nat) : YulStmt := .let_ x (.call "mload" [.lit offset])

/-- `let h := keccak256(offset, size)`. -/
def hashInto (x : String) (offset size : Nat) : YulStmt :=
  .let_ x (.call "keccak256" [.lit offset, .lit size])

/-- `name(dest, source, size)` for a copy builtin. -/
def copyStmt (name : String) (dest source size : Nat) : YulStmt :=
  .exprStmt (.call name [.lit dest, .lit source, .lit size])

-- Instrument check: an aligned whole-word `calldatacopy` already agrees with the reference.
#guard irRun [storeA, copyStmt "calldatacopy" p 36 64, loadInto "x" p, loadInto "y" (p + 32)]
    ["x", "y"] ==
  let ref := ((RefMem.zero 1024).mstore p a).calldatacopy callerCalldataBytes p 36 64
  some [ref.mload p, ref.mload (p + 32)]

/-- IR: `mstore p a; calldatacopy(p+3, 36, 37)`, then `mload(p)`, `mload(p+3)`,
`mload(p+35)` and `keccak256(p, 80)`. -/
def irCalldatacopy : Option (List Nat) :=
  irRun [storeA, copyStmt "calldatacopy" (p + 3) 36 37, loadInto "w" p,
    loadInto "x" (p + 3), loadInto "y" (p + 35), hashInto "h" p 80] ["w", "x", "y", "h"]

/-- EVM: the same instructions on byte memory. -/
def irCalldatacopyRef : List Nat :=
  let ref := ((RefMem.zero 1024).mstore p a).calldatacopy callerCalldataBytes (p + 3) 36 37
  [ref.mload p, ref.mload (p + 3), ref.mload (p + 35), ref.keccak p 80]

#guard irCalldatacopy == some irCalldatacopyRef

/-- IR: `mstore p a; returndatacopy(p+5, 3, 40)`, then `mload(p)`, `mload(p+5)`,
`mload(p+37)` and `keccak256(p, 96)`. -/
def irReturndatacopy : Option (List Nat) :=
  irRun [storeA, copyStmt "returndatacopy" (p + 5) 3 40, loadInto "w" p,
    loadInto "x" (p + 5), loadInto "y" (p + 37), hashInto "h" p 96] ["w", "x", "y", "h"]

/-- EVM: the same instructions on byte memory. -/
def irReturndatacopyRef : List Nat :=
  let ref := ((RefMem.zero 1024).mstore p a).calldatacopy returndataBytes (p + 5) 3 40
  [ref.mload p, ref.mload (p + 5), ref.mload (p + 37), ref.keccak p 96]

#guard irReturndatacopy == some irReturndatacopyRef

/-! ## Model raw call -/

open Compiler.CompilationModel.DenoteFunctionCalls

/-- Echo environment: the callee returns its calldata words. -/
def echoEnv : CallEnv :=
  { oracle := { mappingSlot := fun _ _ => 0, keccakMemorySlice := fun _ _ _ => 0 }
    adversary := echoAdversary
    resolve := fun _ => none }

/-- Caller memory: `a` at `p` and `c` at `p + 32`, written physically. -/
def callerWorld : Verity.ContractState :=
  (Verity.defaultState.writePhysicalMemoryValue p (Verity.Core.Uint256.ofNat a)
    ).writePhysicalMemoryValue (p + 32) (Verity.Core.Uint256.ofNat c)

/-- Model: `staticcall` with input `[p+2, p+39)` and output `[p+70, p+103)`; returns the
callee's calldata words, then the caller's `mload` at `p+70` and `p+72`. -/
def modelRawCall : Option (List Nat × List Nat) :=
  let lit := Compiler.CompilationModel.Expr.literal
  (evalExprCall echoEnv [] { world := callerWorld, bindings := [] }
    (.staticcall (lit 0) (lit 9) (lit (p + 2)) (lit 37) (lit (p + 70)) (lit 33))).map
    fun (_, post) =>
      ((post.world.calls.getLast?.map (·.calldata)).getD [],
        [p + 70, p + 72].map fun k => (post.world.memory k).val)

/-- EVM: the callee receives the 37 bytes at `p+2`, and echoes them; the first 33 land at
`p+70`. -/
def modelRawCallRef : List Nat × List Nat :=
  let caller := ((RefMem.zero 1024).mstore p a).mstore (p + 32) c
  let input := caller.slice (p + 2) 37
  let echoed := (wordsOf input).flatMap (beBytes 32)
  let out := caller.calldatacopy echoed (p + 70) 0 33
  (wordsOf input, [out.mload (p + 70), out.mload (p + 72)])

#guard modelRawCall == some modelRawCallRef

end Contracts.Smoke.IRMemoryCopy
