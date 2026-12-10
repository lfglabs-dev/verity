import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Examples.ImportedFlaggedCore
import Contracts.SolidityImportSmoke.SolAstCert.Flagged

/-!
# Direct example: enum constants, administrative key steps, members after a fixed array

`Contracts/SolidityImportSmoke/SolAstCert/Flagged.sol`, imported by the real `solidity_import`
(`flaggedImp.model`) and lowered by SolidCore's front end (`ImportedFlaggedCore.core`,
`#guard`-checked).

* `hasFirst(g, i)` / `hasFourth(g, i)`: the enum constant `Kind.First` / `Kind.Fourth` passed to
  a helper lowers to `enumFromUInt 3 (word k)` (`exprOK_enumFit`: the constant's width bounds it
  by the largest member, so the conversion cannot fail); the helper's bit test reads the constant
  through the callee's parameter (`EnvW.bits` of a constant is its own width); the entry's
  `bits` mapping is five slots after the struct's start (`stepN` over a fixed array of words).
* `ownerOf(id) returns (address owner)`: the model returns `owner & (2^160 - 1)` (`namedOneB`
  accepts the importer's cleanup mask of a linked named return).
-/

namespace VeritySolidCore.Direct.Examples.Flagged

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedFlaggedCore
open Contracts.SolidityImportSmoke.SolAstCert.Flagged

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((flaggedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields flaggedImp.model) flaggedImp.model.errors core
  core.table flaggedImp.model.events true none

def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)
def certN (n : String) : DFnCert := genFnN st (body n) (coreFn n)

theorem hasFirst_gen :
    chkFn st (cert "hasFirst") (body "hasFirst") (coreFn "hasFirst") = true := by
  decide +kernel
theorem hasFourth_gen :
    chkFn st (cert "hasFourth") (body "hasFourth") (coreFn "hasFourth") = true := by
  decide +kernel
theorem ownerOf_gen :
    chkFnN st (certN "ownerOf") (body "ownerOf") (coreFn "ownerOf") = true := by
  decide +kernel

/-! ## End to end -/

theorem hasFirst_params :
    (cert "hasFirst").params.map (fun l => (l.m, l.bits)) = [("group", 32), ("id", 32)] := by
  decide +kernel
theorem hasFirst_assume : (cert "hasFirst").assume.errors.isEmpty = true ∧
    (cert "hasFirst").assume.events.isEmpty = true ∧
    (cert "hasFirst").assume.imms.isEmpty = true ∧
    (cert "hasFirst").assume.reverts = false := by
  decide +kernel

/-- **`hasFirst(group, id)`**, direct: both read the same storage word and test its bit 0.
    Assumed: the related inputs and the mapping Keccak. -/
theorem flagged_hasFirst_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {g i : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hg : lookupValue bindings "group" = g) (hg' : g < 2 ^ 32)
    (hi : lookupValue bindings "id" = i) (hi' : i < 2 ^ 32)
    (hcd : world.calldata[0]? = some g ∧ world.calldata[1]? = some i)
    (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields flaggedImp.model) flaggedImp.model.errors
      flaggedImp.model.events (body "hasFirst") core core.table (coreFn "hasFirst") world
      bindings bc imm ctx cs [Value.word g, Value.word i] :=
  directCert_sound (ws := [g, i]) hasFirst_gen hS hEnv hV0 hL
    (hasFirst_params ▸ ⟨hg, hg', hi, hi', trivial⟩)
    (fun j hj => by
      have : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases this with rfl | rfl
      · exact hcd.1
      · exact hcd.2)
    (fun _ => hK) (forall_mem_of_isEmpty hasFirst_assume.1)
    (fun h => absurd h (by rw [hasFirst_assume.2.2.2]; decide))
    (forall_mem_of_isEmpty hasFirst_assume.2.2.1)
    (forall_mem_of_isEmpty hasFirst_assume.2.1)

/-! ## Mutants (each rejected by the checker) -/

/-- The model tests bit 1 for `Kind.First` (its statement 13 is `t5 := shl(0, 1)`). -/
def firstBitOne : List MStmt :=
  (body "hasFirst").set 13 (.letVar "_verity_slice_tmp_5" (.shl (.literal 1) (.literal 1)))

theorem mutant_enum_bit_rejected :
    chkFn st (genFn st firstBitOne (coreFn "hasFirst")) firstBitOne (coreFn "hasFirst") =
      false := by
  decide +kernel

/-- The model reads the `bits` mapping four slots after the entry (the fixed array counted
    as three words; statement 9 is `mstore(32, t0 + 5)`). -/
def firstOffsetFour : List MStmt :=
  (body "hasFirst").set 9
    (.mstore (.literal 32) (.add (.localVar "_verity_slice_tmp_0") (.literal 4)))

theorem mutant_member_offset_rejected :
    chkFn st (genFn st firstOffsetFour (coreFn "hasFirst")) firstOffsetFour (coreFn "hasFirst") =
      false := by
  decide +kernel

/-- The model returns the owner masked to 128 bits. -/
def ownerNarrow : List MStmt :=
  (body "ownerOf").dropLast ++
    [.returnValues [.bitAnd (.localVar "owner") (.literal (2 ^ 128 - 1))]]

theorem mutant_owner_mask_rejected :
    chkFnN st (genFnN st ownerNarrow (coreFn "ownerOf")) ownerNarrow (coreFn "ownerOf") =
      false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Flagged
