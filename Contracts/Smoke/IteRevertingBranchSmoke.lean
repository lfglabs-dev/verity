import Contracts.Common

/-!
# An `if`-expression runs only its taken branch

In the EDSL, `if c then a else b` evaluates one branch, and `arrayElement xs i` reverts when
`i` is out of range, like the compiled checked read. The branch-free select
`add(mul(iszero(iszero(c)), a), mul(iszero(c), b))` evaluates both branches, so an
out-of-range read in the untaken branch would revert on chain. A conditional with a branch
that can revert therefore lowers to `Stmt.ite` assigning the local.
- `pick xs i`: `1` when `i = 0`, else element `i - 1`; `pick [] 0` returns `1`, `pick [] 1`
  reverts.
- `pickPlusOne xs i`: the same through `let mut` and a reassignment.
- `element xs i`: an array read nested in an expression reverts out of range.
- `select a b c`: a conditional over plain words keeps the branch-free select.
- `IteRevertingBranchNestedRejected`: a reverting conditional nested in a larger expression
  (here `return if ...`) is rejected at elaboration.

`test/IteRevertingBranchSmoke.t.sol` checks the compiled contract.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

verity_contract IteRevertingBranchSmoke where
  storage

  function pick (xs : Array Uint256, i : Uint256) : Uint256 := do
    let v := if i == 0 then 1 else arrayElement xs (sub i 1)
    return v

  function pickPlusOne (xs : Array Uint256, i : Uint256) : Uint256 := do
    let mut v := 0
    v := if i == 0 then 1 else add (arrayElement xs (sub i 1)) 1
    return v

  function element (xs : Array Uint256, i : Uint256) : Uint256 := do
    return add (arrayElement xs i) 0

  function select (a : Uint256, b : Uint256, c : Uint256) : Uint256 := do
    let v := if c == 0 then a else b
    return v

example : ((IteRevertingBranchSmoke.pick #[] 0).run Verity.defaultState).getValue? = some 1 := by
  decide +kernel

example : ((IteRevertingBranchSmoke.pick #[] 1).run Verity.defaultState).getValue? = none := by
  decide +kernel

example : ((IteRevertingBranchSmoke.pick #[7] 1).run Verity.defaultState).getValue? = some 7 := by
  decide +kernel

example :
    ((IteRevertingBranchSmoke.pickPlusOne #[] 0).run Verity.defaultState).getValue? = some 1 := by
  decide +kernel

example :
    ((IteRevertingBranchSmoke.pickPlusOne #[] 1).run Verity.defaultState).getValue? = none := by
  decide +kernel

/-- An out-of-range `arrayElement` reverts in the EDSL, as the compiled checked read does. -/
example : (IteRevertingBranchSmoke.element #[5] 1).run Verity.defaultState =
    ContractResult.revert "Array index out of bounds" Verity.defaultState := by
  rfl

/-- `pick` lowers its conditional to statement control flow; `select` keeps `Expr.ite`. -/
example : IteRevertingBranchSmoke.pick_modelBody =
    [ Compiler.CompilationModel.Stmt.letVar "v" (Compiler.CompilationModel.Expr.literal 0)
    , Compiler.CompilationModel.Stmt.ite
        (Compiler.CompilationModel.Expr.eq (Compiler.CompilationModel.Expr.param "i")
          (Compiler.CompilationModel.Expr.literal 0))
        [Compiler.CompilationModel.Stmt.assignVar "v" (Compiler.CompilationModel.Expr.literal 1)]
        [Compiler.CompilationModel.Stmt.assignVar "v"
          (Compiler.CompilationModel.Expr.arrayElement "xs"
            (Compiler.CompilationModel.Expr.sub (Compiler.CompilationModel.Expr.param "i")
              (Compiler.CompilationModel.Expr.literal 1)))]
    , Compiler.CompilationModel.Stmt.return (Compiler.CompilationModel.Expr.localVar "v") ] := by
  rfl

example : IteRevertingBranchSmoke.select_modelBody =
    [ Compiler.CompilationModel.Stmt.letVar "v"
        (Compiler.CompilationModel.Expr.ite
          (Compiler.CompilationModel.Expr.eq (Compiler.CompilationModel.Expr.param "c")
            (Compiler.CompilationModel.Expr.literal 0))
          (Compiler.CompilationModel.Expr.param "a") (Compiler.CompilationModel.Expr.param "b"))
    , Compiler.CompilationModel.Stmt.return (Compiler.CompilationModel.Expr.localVar "v") ] := by
  rfl

/-- error: a conditional whose branches can revert (arrayElement, mulDiv512Down/Up) must be
the whole right-hand side of `let x := if ...`, `let mut x := if ...` or `x := if ...`, which
lowers to statement control flow; expression lowering evaluates both branches -/
#guard_msgs in
verity_contract IteRevertingBranchNestedRejected where
  storage
  function bad (xs : Array Uint256, flag : Bool) : Uint256 := do
    return if flag then arrayElement xs 0 else 0

end Contracts.Smoke
