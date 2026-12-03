import Contracts.Common
import Contracts.Smoke.MultiArgIntrinsicSmoke
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
# Intrinsic wrapper calls lower to the intrinsic

`verity_intrinsic NAME … semantics := S` generates a Lean wrapper `NAME := S`. Inside a
`verity_contract` body, calling the wrapper is the same as the explicit form
`intrinsic_<fork> "NAME" lowering args`: the compiled code runs the declared Yul lowering
under the declared `min_fork`, and the EDSL meaning of both spellings is `S`. The compiled
code never contains `S` itself (a wrapper whose model is `0` once compiled to `let g := 0`).
- `IntrinsicWrapperCallSmoke.wrapperGas`: same-module `template` intrinsic, emits `gas()`.
- `IntrinsicWrapperCallSmoke.wrapperAddPair`: `addPair`, declared in
  `Contracts.Smoke.MultiArgIntrinsicSmoke` (Osaka `verbatim`), emits `verbatim_2i_1o` and
  records `min_fork := osaka`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256
open Compiler.CompilationModel

verity_intrinsic intrWrapGas (tag : Uint256) : Uint256
  where pure;
        yul := [template (tag) -> g := [ g := gas() ]];
        min_fork := cancun;
        semantics := (fun _ => (0 : Verity.Core.Uint256));
        obligation [intr_wrap_gas := assumed "toy model of GAS for the wrapper-call smoke"]

verity_contract IntrinsicWrapperCallSmoke where
  storage

  function wrapperGas () : Uint256 := do
    let g := intrWrapGas 1
    return g

  function wrapperAddPair (a : Uint256, b : Uint256) : Uint256 := do
    return (addPair a b)

  -- The fork-less explicit form takes `min_fork` from a declaration in another module.
  function explicitAddPair (a : Uint256, b : Uint256) : Uint256 := do
    return (intrinsic "addPair" (Verity.Core.Intrinsics.YulLowering.verbatim 2 1 "01") [a, b])

/-- The rendered Yul of `IntrinsicWrapperCallSmoke` compiled for `fork`, if it compiles. -/
def intrinsicWrapperCallYulAt (fork : Verity.Core.Intrinsics.HardFork) : Option String :=
  match Compiler.CompilationModel.compile IntrinsicWrapperCallSmoke.spec [0, 1, 2] fork with
  | .ok contract => some (Compiler.Yul.render (Compiler.emitYul contract))
  | .error _ => none

private def yulMentions (yul needle : String) : Bool :=
  (yul.splitOn needle).length > 1

#guard match intrinsicWrapperCallYulAt .osaka with
  | some yul => yulMentions yul "gas()" && yulMentions yul "verbatim_2i_1o"
  | none => false

-- Both spellings of `addPair` keep its declared lowering and `min_fork := osaka`.
#guard ["wrapperAddPair", "explicitAddPair"].all fun fnName =>
  match IntrinsicWrapperCallSmoke.spec.functions.find? (·.name == fnName) with
  | some { body := [.return (.intrinsic "addPair" (.verbatim 2 1 "01") .osaka
      [.param "a", .param "b"])], .. } => true
  | _ => false

-- The EDSL meaning of the explicit form is the declaration's `semantics`; the lowering
-- argument only affects compilation.
example :
    (intrinsic_cancun "intrWrapGas"
        (Verity.Core.Intrinsics.YulLowering.builtin "gas") [7] : Uint256) =
      intrWrapGas 7 := rfl

example :
    (intrinsic_osaka "addPair"
        (Verity.Core.Intrinsics.YulLowering.verbatim 2 1 "01") [7, 35] : Uint256) = 42 := by
  decide

end Contracts.Smoke
