import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.Examples.ImportedRegistryCore
import Contracts.SolidityImportSmoke.SolAstCert.Registry

/-!
# The imported registry, by the direct checker

`Contracts/SolidityImportSmoke/SolAstCert/Registry.sol`, imported by the real `solidity_import`
macro; SolidCore's lowering is `#guard`-checked against its front end. Certificates come from
the untrusted generator and are checked by `decide +kernel`.

* `balanceOf(group, who)`: `_account(group, who).balance`. SolidCore keeps the accessor as a
  framed call returning a storage pointer through its named return (`return;` after the
  pointer is assigned from a path), the model inlines the slot computation.
* `isActive(group, who)`: a member at a word offset past a nested struct.
* `myFlags(group)`: the key is `_sender()`, a callee returning `msg.sender`.
* `isPaused()`: a `bool` helper over a `uint16` word: `config & HALT_MASK != 0` with the
  constant folded on the model side and kept as `uint16` casts and a constant ternary by
  SolidCore.
* `owner()`: an immutable.
* `low(x)`: `uint64(x)`, the model's mask.
-/

namespace VeritySolidCore.Direct.Examples.Registry

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedRegistryCore
open Contracts.SolidityImportSmoke.SolAstCert.Registry

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((registryImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields registryImp.model) registryImp.model.errors core
  core.table registryImp.model.events true none

/-- The generated certificate of a function. -/
def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)

theorem balanceOf_gen :
    chkFn st (cert "balanceOf") (body "balanceOf") (coreFn "balanceOf") = true := by
  decide +kernel

theorem isActive_gen :
    chkFn st (cert "isActive") (body "isActive") (coreFn "isActive") = true := by
  decide +kernel

theorem myFlags_gen : chkFn st (cert "myFlags") (body "myFlags") (coreFn "myFlags") = true := by
  decide +kernel

theorem isPaused_gen :
    chkFn st (cert "isPaused") (body "isPaused") (coreFn "isPaused") = true := by
  decide +kernel

theorem owner_gen : chkFn st (cert "owner") (body "owner") (coreFn "owner") = true := by
  decide +kernel

theorem low_gen : chkFn st (cert "low") (body "low") (coreFn "low") = true := by
  decide +kernel

/-! ## End to end: `balanceOf(group, who)` -/

theorem balanceOf_params : (cert "balanceOf").params.map (fun l => (l.m, l.bits)) =
    [("group", 256), ("who", 160)] := by decide +kernel

theorem balanceOf_imms : (cert "balanceOf").assume.imms = [("OWNER", 160)] := by decide +kernel

/-- **`balanceOf(group, who)`**, direct: for every storage, `group` and `who` (an address), the
    model's frame result is SolidCore's. The accessor returns a storage pointer to a struct in
    a nested mapping; `hImm` relates the contract's one immutable (satisfied by building
    SolidCore's immutables from the model's). -/
theorem registry_balanceOf_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {g w : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hg : lookupValue bindings "group" = g) (hg' : g < 2 ^ 256)
    (hw : lookupValue bindings "who" = w) (hw' : w < 2 ^ 160)
    (hcd : world.calldata[0]? = some g ∧ world.calldata[1]? = some w)
    (hK : MappingKeccakAgrees oracle) (hImm : ImmAgrees ctx cs imm "OWNER" 160) :
    DirectAgrees oracle (effectiveFields registryImp.model) registryImp.model.errors
      registryImp.model.events
      (body "balanceOf") core core.table (coreFn "balanceOf") world bindings bc imm ctx cs
      [Value.word g, Value.word w] :=
  directCert_sound (ws := [g, w]) balanceOf_gen hS hEnv hV0 hL
    (balanceOf_params ▸ ⟨hg, hg', hw, hw', trivial⟩)
    (fun i hi => by
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · exact hcd.1
      · exact hcd.2)
    (fun _ => hK) (forall_mem_of_isEmpty (by decide +kernel))
    (fun h => absurd h (by decide +kernel))
    (fun ib hib => by
      rw [balanceOf_imms, List.mem_singleton] at hib
      subst hib; exact hImm)
    (forall_mem_of_isEmpty (by decide +kernel))

/-! ## Mutants: the checker rejects them -/

open Compiler.CompilationModel (Expr Stmt) in
/-- Storage-pointer callee: the inlined accessor's caller reads the member after `balance`. -/
theorem mutant_ptr_member_rejected :
    chkFn st (cert "balanceOf") ((body "balanceOf").set 9 (.letVar "_verity_slice_tmp_2"
      (.bitAnd (.storageArrayElement "_verity_raw_storage"
        (.add (.localVar "_verity_slice_tmp_1") (.literal 2)))
        (.literal 340282366920938463463374607431768211455)))) (coreFn "balanceOf") = false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Bitwise operators and casts: the model tests bit 1 instead of `HALT_MASK`. -/
theorem mutant_bit_rejected :
    chkFn st (cert "isPaused") ((body "isPaused").set 3 (.letVar "_verity_slice_tmp_2"
      (.logicalNot (.logicalNot (.logicalNot (.eq (.bitAnd (.bitAnd
        (.localVar "_verity_slice_tmp_1") (.literal 2)) (.literal 65535)) (.literal 0)))))))
      (coreFn "isPaused") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Immutables: the model truncates the immutable address to 128 bits. -/
theorem mutant_immutable_rejected :
    chkFn st (cert "owner") ((body "owner").set 0 (.letVar "_verity_slice_tmp_0"
      (.bitAnd (.immutable "OWNER") (.literal 340282366920938463463374607431768211455))))
      (coreFn "owner") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Environment-word callee: the model keys the mapping by `address(this)`. -/
theorem mutant_sender_rejected :
    chkFn st (cert "myFlags") ((body "myFlags").set 5 (.mstore (.literal 0) .contractAddress))
      (coreFn "myFlags") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Narrowing conversion: the model masks to 32 bits for `uint64(x)`. -/
theorem mutant_cast_rejected :
    chkFn st (cert "low") ((body "low").set 0 (.letVar "_verity_slice_tmp_0"
      (.bitAnd (.param "x") (.literal 4294967295)))) (coreFn "low") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Registry
