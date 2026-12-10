import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Examples.ImportedGuardedCore
import Contracts.SolidityImportSmoke.SolAstCert.Guarded

/-!
# Direct example: guards folded into the model's `ite`, named and captured returns

`Contracts/SolidityImportSmoke/SolAstCert/Guarded.sol`, imported by the real `solidity_import`
(`guardedImp.model`) and lowered by SolidCore's front end (`ImportedGuardedCore.core`,
`#guard`-checked).

* `narrow(x)` / `narrowPlus(x)`: the library helper `toU32` (`if (v > max) revert
  Overflowed(32, v); return uint32(v);`). SolidCore keeps the helper as a framed call whose body
  is `ifElse c (block [revert …]) skip` then `return`; the importer inlines it as
  `t := 0; ite c [requireError …; t := 0] [… t := v & mask]` (`stmtListOK_iteMerge`; the returned
  temporary is rebound by `assignVar`, `exprOK_asg`; the caller keeps the 32-bit range).
* `named(x) returns (uint256 r) { r = x; }`: SolidCore falls through and collects `r`; the model
  ends with `return r` (`chkFnN`, `directCert_soundN`).
* `captured(x)`: a modifier around `return 7;` lowers to `captureReturn [_ret0] (block [return 7])`
  (`stmtOK_captureLit`), then SolidCore collects `_ret0`.
-/

namespace VeritySolidCore.Direct.Examples.Guarded

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedGuardedCore
open Contracts.SolidityImportSmoke.SolAstCert.Guarded

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((guardedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields guardedImp.model) guardedImp.model.errors core
  core.table guardedImp.model.events true none

def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)
def certN (n : String) : DFnCert := genFnN st (body n) (coreFn n)

theorem narrow_gen : chkFn st (cert "narrow") (body "narrow") (coreFn "narrow") = true := by
  decide +kernel
theorem narrowPlus_gen :
    chkFn st (cert "narrowPlus") (body "narrowPlus") (coreFn "narrowPlus") = true := by
  decide +kernel
theorem named_gen : chkFnN st (certN "named") (body "named") (coreFn "named") = true := by
  decide +kernel
theorem captured_gen :
    chkFnN st (certN "captured") (body "captured") (coreFn "captured") = true := by
  decide +kernel

/-! ## End to end -/

theorem narrow_params :
    (cert "narrow").params.map (fun l => (l.m, l.bits)) = [("x", 256)] := by decide +kernel
theorem narrow_assume : (cert "narrow").assume.errors = [("Overflowed", [256, 256])] ∧
    (cert "narrow").assume.events.isEmpty = true ∧ (cert "narrow").assume.imms.isEmpty = true ∧
    (cert "narrow").assume.reverts = true ∧ (cert "narrow").assume.mappings = false := by
  decide +kernel

/-- **`narrow(x)`**, direct: both return `x` when `x < 2^32`, and otherwise both revert with
    the same `Overflowed(32, x)` bytes. Assumed: the related inputs, the context's error table
    is the contract's, and the error's selector agrees (`ErrorAgrees`, one Keccak fact). -/
theorem guarded_narrow_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {x : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields) (hb : lookupValue bindings "x" = x)
    (hx : x < 2 ^ 256) (hcd : world.calldata[0]? = some x)
    (hE : ErrorAgrees (DCtx.mk oracle (effectiveFields guardedImp.model) guardedImp.model.errors
      core ctx core.table {} [] [] [] false false) "Overflowed" [256, 256])
    (hErr : ctx.errorDecls = core.errorDecls) :
    DirectAgrees oracle (effectiveFields guardedImp.model) guardedImp.model.errors
      guardedImp.model.events (body "narrow")
      core core.table (coreFn "narrow") world bindings bc imm ctx cs [Value.word x] :=
  directCert_sound (ws := [x]) narrow_gen hS hEnv hV0 hL
    (narrow_params ▸ ⟨hb, hx, trivial⟩)
    (fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hcd)
    (fun h => absurd h (by rw [narrow_assume.2.2.2.2]; decide))
    (fun e he => by
      rw [narrow_assume.1] at he
      simp only [List.mem_singleton] at he
      subst he; exact hE)
    (fun _ => hErr)
    (forall_mem_of_isEmpty narrow_assume.2.2.1)
    (forall_mem_of_isEmpty narrow_assume.2.1)

theorem named_params :
    (certN "named").params.map (fun l => (l.m, l.bits)) = [("x", 256)] := by decide +kernel
theorem named_assume : (certN "named").assume.errors.isEmpty = true ∧
    (certN "named").assume.events.isEmpty = true ∧ (certN "named").assume.imms.isEmpty = true ∧
    (certN "named").assume.reverts = false ∧ (certN "named").assume.mappings = false := by
  decide +kernel

/-- **`named(x) returns (uint256 r)`**, direct: SolidCore's collected named return is the
    model's returned word. No assumption beyond the related inputs. -/
theorem guarded_named_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {x : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields) (hb : lookupValue bindings "x" = x)
    (hx : x < 2 ^ 256) (hcd : world.calldata[0]? = some x) :
    DirectAgrees oracle (effectiveFields guardedImp.model) guardedImp.model.errors
      guardedImp.model.events (body "named")
      core core.table (coreFn "named") world bindings bc imm ctx cs [Value.word x] :=
  directCert_soundN (ws := [x]) named_gen hS hEnv hV0 hL
    (named_params ▸ ⟨hb, hx, trivial⟩)
    (fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hcd)
    (fun h => absurd h (by rw [named_assume.2.2.2.2]; decide))
    (forall_mem_of_isEmpty named_assume.1)
    (fun h => absurd h (by rw [named_assume.2.2.2.1]; decide))
    (forall_mem_of_isEmpty named_assume.2.2.1)
    (forall_mem_of_isEmpty named_assume.2.1)

/-! ## Mutants (each rejected by the checker) -/

/-- The `else` branch of a model `ite`. -/
def elseOf : MStmt → List MStmt
  | .ite _ _ e => e
  | _ => []

/-- The model's guard compares with `2^32 - 2`. -/
def narrowLooser : List MStmt :=
  .letVar "_verity_slice_tmp_0" (.gt (.param "x") (.literal 4294967294)) :: (body "narrow").drop 1

theorem mutant_guard_bound_rejected :
    chkFn st (genFn st narrowLooser (coreFn "narrow")) narrowLooser (coreFn "narrow") = false := by
  decide +kernel

/-- The model's guard does not revert. -/
def narrowNoRevert : List MStmt :=
  (body "narrow").take 2 ++
    [.ite (.localVar "_verity_slice_tmp_0") [.assignVar "_verity_slice_tmp_2" (.literal 0)]
      (((body "narrow")[2]?.map elseOf).getD [])] ++ (body "narrow").drop 3

theorem mutant_guard_no_revert_rejected :
    chkFn st (genFn st narrowNoRevert (coreFn "narrow")) narrowNoRevert (coreFn "narrow") =
      false := by
  decide +kernel

/-- The model returns `0` instead of the named return. -/
def namedZero : List MStmt := (body "named").dropLast ++ [.returnValues [.literal 0]]

theorem mutant_named_zero_rejected :
    chkFnN st (genFnN st namedZero (coreFn "named")) namedZero (coreFn "named") = false := by
  decide +kernel

/-- The model returns `8` where SolidCore captures `7`. -/
def capturedEight : List MStmt := (body "captured").dropLast ++ [.returnValues [.literal 8]]

theorem mutant_captured_value_rejected :
    chkFnN st (genFnN st capturedEight (coreFn "captured")) capturedEight (coreFn "captured") =
      false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Guarded
