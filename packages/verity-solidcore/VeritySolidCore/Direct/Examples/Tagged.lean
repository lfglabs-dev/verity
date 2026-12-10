import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Examples.ImportedTaggedCore
import Contracts.SolidityImportSmoke.SolAstCert.Tagged

set_option maxRecDepth 100000

/-!
# Direct certificates: fixed-size bytes returns, a falling-through named return

The Verity model is the real `solidity_import` output for `Tagged.sol` (`taggedImp.model`);
SolidCore's side is its own front end's lowering of the same source (`ImportedTaggedCore.core`).

* `isConsuming() returns (bytes4)`: SolidCore returns `this.isConsuming.selector` (a
  right-aligned `Value.word k`, `k < 2^32`, ABI-encoded as `k * 2^224`) or `0` from an
  `if`/`else`; the model assigns the left-aligned `k * 2^224` in an `ite`, masks it with the
  `bytes4` cleanup mask and returns it after the `ite` (`stmtOK_itePost`, `stmtOK_return1FB`,
  `exprOK_maskWord`).
* `tagSlot() returns (bytes32)`: a modifier's check, then `captureReturn [_ret0] (return k)` of a
  `bytes32` constant (`captureLitFB`; `chkFnN`).
* `tokenOf(id) returns (address token)`: the named return falls through after
  `require(token != 0, NotSet(id))`; the callee `_token` has a falling-through named return too.
* `decimalsOf(id)`: the public `tokenOf` is called for its check only; the model's copy of its
  result is a dead `let` before the namespaced storage read (dead model `let`s at entry).
-/

namespace VeritySolidCore.Direct.Examples.Tagged

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedTaggedCore
open Contracts.SolidityImportSmoke.SolAstCert.Tagged

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((taggedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields taggedImp.model) taggedImp.model.errors core
  core.table taggedImp.model.events true none

def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)
def certN (n : String) : DFnCert := genFnN st (body n) (coreFn n)

theorem isConsuming_gen :
    chkFn st (cert "isConsuming") (body "isConsuming") (coreFn "isConsuming") = true := by
  decide +kernel
theorem tagSlot_gen :
    chkFnN st (certN "tagSlot") (body "tagSlot") (coreFn "tagSlot") = true := by
  decide +kernel
theorem tokenOf_gen :
    chkFnN st (certN "tokenOf") (body "tokenOf") (coreFn "tokenOf") = true := by
  decide +kernel
/-- Concrete certificate for `decimalsOf` (checked by `#guard` against `genFn` so kernel
    `decide +kernel` checks `chkFn` directly without re-running generator search in the kernel). -/
def certDecimalsOf : DFnCert :=
  { guards := some [], fmp := true, void := false
    params := [{ m := "id", c := "id", bits := 256, fb32 := false }]
    rets := [.uintN 256]
    assume := { mappings := true, errors := [("NotSet", [256])], reverts := false,
                events := [], imms := [("SELF", 160)] }
    body := .block (.cons 0 (.selfCleanup 0) (.cons 0 .skip (.exit (.block
      (.cons 13 (.block
        (.cons 0 (.declAlias (.localVar "id") (.cleanup (.local 0)))
        (.cons 0 .declNone
        (.cons 13 (.callNamed "token" 160 [.loc { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false }]
          (.block (.cons 0 (.selfCleanup 0) (.cons 0 .skip (.cons 13 (.block
            (.cons 0 .declNone
            (.cons 11 (.block
              (.cons 0 (.declAlias (.localVar "id") (.cleanup (.local 0)))
              (.cons 0 .declNone
              (.cons 11 (.callNamed "token" 160 [.loc { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false }]
                (.block (.cons 0 (.selfCleanup 0) (.cons 0 .skip (.cons 11 (.block
                  (.cons 0 .aliasDecl
                  (.cons 3 (.callPtr "raw_slot"
                    (.struct [.packedScalar 0 20 false .address,
                              .packedScalar 20 1 false .bool,
                              .mapping .uint256 (.struct [.packedScalar 0 20 false .address,
                                                          .packedScalar 20 1 false .uint256])])
                    [] (.block (.cons 0 .skip (.cons 3 (.block (.dlet (.dlet (.cons 1 .aliasAssignSlot .nil)))) .nil))))
                  (.cons 0 (.aliasFrom 0)
                  (.cons 8 (.assignBind (.letT (.asgT (.letT (.letT (.packed "_verity_raw_storage" 0 20
                    (.member0 (.mapping 0 (.member (.root 0)) (.loc 0))))))))) .nil))))) .nil)))))
              (.cons 0 .assignAlias .nil)))))
            (.cons 0 .assignAlias
            (.cons 2 (.require (.letT (.cmp .ne 0 (.mask 160 (.local 0)) (.lit 1)))) .nil))))) .nil)))))
        .nil))))
      (.cons 0 .aliasDecl
      (.cons 2 (.callPtr "raw_slot_1"
        (.struct [.packedScalar 0 20 false .address,
                  .packedScalar 20 1 false .bool,
                  .mapping .uint256 (.struct [.packedScalar 0 20 false .address,
                                              .packedScalar 20 1 false .uint256])])
        [] (.block (.cons 0 .skip (.cons 2 (.block (.dlet (.cons 1 .aliasAssignSlot .nil))) .nil))))
      (.cons 0 (.aliasFrom 0)
      (.exit (.ret1 (.letT (.cleanup (.mask 8 (.letT (.packed "_verity_raw_storage" 20 1
        (.member0 (.mapping 0 (.member (.root 0)) (.loc 0)))))))))))))))))) }

#guard reprStr (genFn st (body "decimalsOf") (coreFn "decimalsOf")) == reprStr certDecimalsOf

theorem decimalsOf_gen :
    chkFn st certDecimalsOf (body "decimalsOf") (coreFn "decimalsOf") = true := by
  decide +kernel

/-! ## End to end -/

theorem isConsuming_assume : (cert "isConsuming").params = [] ∧
    (cert "isConsuming").assume.errors.isEmpty = true ∧
    (cert "isConsuming").assume.events.isEmpty = true ∧
    (cert "isConsuming").assume.imms = [("SELF", 160)] ∧
    (cert "isConsuming").assume.reverts = false ∧ (cert "isConsuming").assume.mappings = false := by
  decide +kernel

/-- **`isConsuming() returns (bytes4)`**, direct: both return the same ABI word, the selector
    left-aligned (or zero), for every storage. Assumed: the contract's immutable agrees. -/
theorem tagged_isConsuming_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields) (hImm : ImmAgrees ctx cs imm "SELF" 160) :
    DirectAgrees oracle (effectiveFields taggedImp.model) taggedImp.model.errors
      taggedImp.model.events (body "isConsuming") core core.table (coreFn "isConsuming") world
      bindings bc imm ctx cs [] :=
  directCert_sound (ws := []) isConsuming_gen hS hEnv hV0 hL
    (by rw [isConsuming_assume.1]; trivial) (fun _ h => nomatch h)
    (fun h => absurd h (by rw [isConsuming_assume.2.2.2.2.2]; decide))
    (forall_mem_of_isEmpty isConsuming_assume.2.1)
    (fun h => absurd h (by rw [isConsuming_assume.2.2.2.2.1]; decide))
    (fun ib hib => by
      rw [isConsuming_assume.2.2.2.1, List.mem_singleton] at hib
      subst hib; exact hImm)
    (forall_mem_of_isEmpty isConsuming_assume.2.2.1)

theorem tagSlot_assume : (certN "tagSlot").params = [] ∧
    (certN "tagSlot").assume.errors = [("WrongContext", [])] ∧
    (certN "tagSlot").assume.events.isEmpty = true ∧
    (certN "tagSlot").assume.imms = [("SELF", 160)] ∧
    (certN "tagSlot").assume.reverts = true ∧ (certN "tagSlot").assume.mappings = false := by
  decide +kernel

/-- **`tagSlot() onlyDirect returns (bytes32)`**, direct: both revert with `WrongContext()`
    when called through another address, and otherwise return the same `bytes32` word.
    Assumed: the immutable agrees, the context's error table is the contract's, and the error's
    selector agrees. -/
theorem tagged_tagSlot_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields) (hImm : ImmAgrees ctx cs imm "SELF" 160)
    (hE : ErrorAgrees (DCtx.mk oracle (effectiveFields taggedImp.model) taggedImp.model.errors
      core ctx core.table {} [] [] [] false false) "WrongContext" [])
    (hErr : ctx.errorDecls = core.errorDecls) :
    DirectAgrees oracle (effectiveFields taggedImp.model) taggedImp.model.errors
      taggedImp.model.events (body "tagSlot") core core.table (coreFn "tagSlot") world
      bindings bc imm ctx cs [] :=
  directCert_soundN (ws := []) tagSlot_gen hS hEnv hV0 hL
    (by rw [tagSlot_assume.1]; trivial) (fun _ h => nomatch h)
    (fun h => absurd h (by rw [tagSlot_assume.2.2.2.2.2]; decide))
    (fun e he => by
      rw [tagSlot_assume.2.1, List.mem_singleton] at he
      subst he; exact hE)
    (fun _ => hErr)
    (fun ib hib => by
      rw [tagSlot_assume.2.2.2.1, List.mem_singleton] at hib
      subst hib; exact hImm)
    (forall_mem_of_isEmpty tagSlot_assume.2.2.1)

/-! ## Mutants (each rejected by the checker) -/

/-- The model's `ite` choosing the returned selector (statement 4 of `isConsuming`). -/
def selIte (k : Nat) : MStmt :=
  .ite (.localVar "_verity_slice_tmp_1") [.assignVar "_verity_slice_tmp_2" (.literal k)]
    [.assignVar "_verity_slice_tmp_2" (.literal 0)]

/-- The model returns the selector right-aligned (`k`, not `k * 2^224`). -/
def selRight : List MStmt := (body "isConsuming").set 4 (selIte 1160258881)

theorem mutant_bytes4_alignment_rejected :
    chkFn st (genFn st selRight (coreFn "isConsuming")) selRight (coreFn "isConsuming") =
      false := by
  decide +kernel

/-- The model swaps the branches of the `ite`. -/
def selSwapped : List MStmt :=
  (body "isConsuming").set 4 (.ite (.localVar "_verity_slice_tmp_1")
    [.assignVar "_verity_slice_tmp_2" (.literal 0)]
    [.assignVar "_verity_slice_tmp_2" (.literal (1160258881 * 2 ^ 224))])

theorem mutant_branches_swapped_rejected :
    chkFn st (genFn st selSwapped (coreFn "isConsuming")) selSwapped (coreFn "isConsuming") =
      false := by
  decide +kernel

/-- The model returns another `bytes32` constant. -/
def slotOff : List MStmt :=
  (body "tagSlot").set 2 (.returnValues [.literal
    4571138686231280203577981559202443081408138550197391429010353456301722822906])

theorem mutant_bytes32_constant_rejected :
    chkFnN st (genFnN st slotOff (coreFn "tagSlot")) slotOff (coreFn "tagSlot") = false := by
  decide +kernel

/-- The model reads `decimals` one byte too high (statement 16 is the packed lane read). -/
def decimalsHigh : List MStmt :=
  (body "decimalsOf").set 16 (.letVar "_verity_slice_tmp_6" (.bitAnd (.shr (.literal 168)
    (.storageArrayElement "_verity_raw_storage" (.localVar "_verity_slice_tmp_5")))
    (.literal 255)))

#guard chkFn st (genFn st decimalsHigh (coreFn "decimalsOf")) decimalsHigh (coreFn "decimalsOf") == false

theorem mutant_packed_lane_rejected :
    chkFn st certDecimalsOf decimalsHigh (coreFn "decimalsOf") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Tagged
