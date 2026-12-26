import Compiler.Codegen
import Compiler.Proofs.IRGeneration.Expr
import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanNativeHarness

namespace Compiler.SimpleStorageNativeWitness

open Compiler.Proofs.IRGeneration

/-- Computed native lowering witness for the generated `simpleStorage` runtime.

Lowering success is proved structurally from the generic native-lowering
totality theorem, so the witness depends only on the standard Lean axioms.
Theorem modules consume only the resulting equality. -/
theorem lowerRuntimeContractNative_ok :
    ∃ nativeContract,
      Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
        (Compiler.emitYul simpleStorageIRContract).runtimeCode = .ok nativeContract := by
  rw [Compiler.Proofs.YulGeneration.Backends.Native.lowerRuntimeContractNative_emitYul_noMapping_noInternals_noFallback_noReceive
    simpleStorageIRContract rfl rfl rfl rfl]
  rcases Compiler.Proofs.YulGeneration.Backends.Native.lowerStmtsNative_ok_of_yulStmtsContainFuncDef_false
      [Compiler.CodegenCommon.initFreeMemoryPointer,
        Compiler.CodegenCommon.buildSwitch simpleStorageIRContract.functions none none] rfl
    with ⟨dispatcher, hLower⟩
  exact ⟨_, by rw [hLower]⟩

/-- The concrete lowered native contract for `simpleStorage`.

Keeping this definition executable lets downstream concrete proofs reduce the
generated dispatcher instead of reasoning through an opaque `Classical.choose`
witness. The accompanying theorem below proves that the fallback arm is not
used for the generated runtime. -/
def nativeContract : EvmYul.Yul.Ast.YulContract :=
  match
    Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
      (Compiler.emitYul simpleStorageIRContract).runtimeCode with
  | .ok nativeContract => nativeContract
  | .error _ => { dispatcher := .Block [], functions := ∅ }

@[simp] theorem lowerRuntimeContractNative_eq :
    Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
      (Compiler.emitYul simpleStorageIRContract).runtimeCode =
        .ok nativeContract :=
  by
    rcases lowerRuntimeContractNative_ok with ⟨lowered, hLower⟩
    unfold nativeContract
    rw [hLower]

end Compiler.SimpleStorageNativeWitness
