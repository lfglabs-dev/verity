import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Examples.ImportedRosteredCore
import Contracts.SolidityImportSmoke.SolAstCert.Rostered

set_option maxRecDepth 100000

/-!
# Direct example: struct members passed as `storage` arguments

`Contracts/SolidityImportSmoke/SolAstCert/Rostered.sol`, imported by the real `solidity_import`
(`rosteredImp.model`) and lowered by SolidCore's front end (`ImportedRosteredCore.core`,
`#guard`-checked).

* `isGlobal(v)`: `_roster().global.contains(v)`. SolidCore declares `_ic_arg_0 = $[0]` (a pointer
  to the struct member at word offset 0) and passes it to the library function `contains(Set
  storage, uint32)`, whose parameter is then linked as a pointer (`ArgSrc.ptr`); the model inlines
  `contains` and hashes `v ‖ raw_slot + 4` (the member's `_positions` after a `uint256[4]`).
* `isMember(id, v)` / `isBanned(id, v)`: the accessor `_group(id)` returns a pointer into a
  mapping (bound to the model's Keccak temporary `t`); the set members sit at word offsets 1 and
  6 of the entry, so the argument pointer is `t + 1` / `t + 6` (`stmtOK_aliasMember`, linked at
  word offset `slot = 1`/`6` from `t`; it shadows the accessor's argument temporary), and the
  model's slot expression `(t + 1) + 4` is checked against the callee's path (`rootExprOK`).
-/

namespace VeritySolidCore.Direct.Examples.Rostered

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedRosteredCore
open Contracts.SolidityImportSmoke.SolAstCert.Rostered

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((rosteredImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields rosteredImp.model) rosteredImp.model.errors core
  core.table rosteredImp.model.events true none

def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)

theorem isGlobal_gen :
    chkFn st (cert "isGlobal") (body "isGlobal") (coreFn "isGlobal") = true := by
  decide +kernel
theorem isMember_gen :
    chkFn st (cert "isMember") (body "isMember") (coreFn "isMember") = true := by
  decide +kernel
theorem isBanned_gen :
    chkFn st (cert "isBanned") (body "isBanned") (coreFn "isBanned") = true := by
  decide +kernel

/-! ## End to end -/

theorem isMember_params :
    (cert "isMember").params.map (fun l => (l.m, l.bits)) = [("id", 32), ("value", 32)] := by
  decide +kernel
theorem isMember_assume : (cert "isMember").assume.errors.isEmpty = true ∧
    (cert "isMember").assume.events.isEmpty = true ∧
    (cert "isMember").assume.imms.isEmpty = true ∧
    (cert "isMember").assume.reverts = false := by
  decide +kernel

/-- **`isMember(id, v)`**, direct: both read the same position word of the group's `members`
    set and compare it with zero. Assumed: the related inputs and the mapping Keccak. -/
theorem rostered_isMember_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {g v : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hg : lookupValue bindings "id" = g) (hg' : g < 2 ^ 32)
    (hv : lookupValue bindings "value" = v) (hv' : v < 2 ^ 32)
    (hcd : world.calldata[0]? = some g ∧ world.calldata[1]? = some v)
    (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields rosteredImp.model) rosteredImp.model.errors
      rosteredImp.model.events (body "isMember") core core.table (coreFn "isMember") world
      bindings bc imm ctx cs [Value.word g, Value.word v] :=
  directCert_sound (ws := [g, v]) isMember_gen hS hEnv hV0 hL
    (isMember_params ▸ ⟨hg, hg', hv, hv', trivial⟩)
    (fun j hj => by
      have : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases this with rfl | rfl
      · exact hcd.1
      · exact hcd.2)
    (fun _ => hK) (forall_mem_of_isEmpty isMember_assume.1)
    (fun h => absurd h (by rw [isMember_assume.2.2.2]; decide))
    (forall_mem_of_isEmpty isMember_assume.2.2.1)
    (forall_mem_of_isEmpty isMember_assume.2.1)

/-! ## Mutants (each rejected by the checker) -/

/-- The model hashes with the `banned` set's base (offset 6) in `isMember` (statement 9 is the
    `mstore(32, (t + 1) + 4)` of the position lookup). -/
def memberAsBanned : List MStmt :=
  (body "isMember").set 9 (.mstore (.literal 32)
    (.add (.add (.localVar "_verity_slice_tmp_0") (.literal 6)) (.literal 4)))

theorem mutant_member_offset_rejected :
    chkFn st (genFn st memberAsBanned (coreFn "isMember")) memberAsBanned (coreFn "isMember") =
      false := by
  decide +kernel

/-- The model takes `_positions` one word early (inside the `uint256[4]` of values). -/
def positionsEarly : List MStmt :=
  (body "isMember").set 9 (.mstore (.literal 32)
    (.add (.add (.localVar "_verity_slice_tmp_0") (.literal 1)) (.literal 3)))

theorem mutant_positions_offset_rejected :
    chkFn st (genFn st positionsEarly (coreFn "isMember")) positionsEarly (coreFn "isMember") =
      false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Rostered
