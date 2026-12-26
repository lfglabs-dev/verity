import Compiler.Codegen
import Compiler.Proofs.IRGeneration.Expr
import Compiler.Proofs.YulGeneration.Backends.EvmYulLeanNativeHarness

/-!
Computed native lowering witness for the G3 minimal ERC-4626 Vault IR
fixture.

Mirrors `Compiler/SimpleStorageNativeWitness.lean`: lowering success is proved
structurally from the generic native-lowering totality theorem, so the witness
depends only on the standard Lean axioms.
-/

namespace Compiler.VaultMinimalNativeWitness

open Compiler.Proofs.IRGeneration

theorem lowerRuntimeContractNative_ok :
    ∃ nativeContract,
      Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
        (Compiler.emitYul vaultMinimalIRContract).runtimeCode = .ok nativeContract := by
  rw [Compiler.Proofs.YulGeneration.Backends.Native.lowerRuntimeContractNative_emitYul_noMapping_noInternals_noFallback_noReceive
    vaultMinimalIRContract rfl rfl rfl rfl]
  rcases Compiler.Proofs.YulGeneration.Backends.Native.lowerStmtsNative_ok_of_yulStmtsContainFuncDef_false
      [Compiler.CodegenCommon.initFreeMemoryPointer,
        Compiler.CodegenCommon.buildSwitch vaultMinimalIRContract.functions none none] rfl
    with ⟨dispatcher, hLower⟩
  exact ⟨_, by rw [hLower]⟩

def nativeContract : EvmYul.Yul.Ast.YulContract :=
  match
    Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
      (Compiler.emitYul vaultMinimalIRContract).runtimeCode with
  | .ok nativeContract => nativeContract
  | .error _ => { dispatcher := .Block [], functions := ∅ }

@[simp] theorem lowerRuntimeContractNative_eq :
    Compiler.Proofs.YulGeneration.Backends.lowerRuntimeContractNative
      (Compiler.emitYul vaultMinimalIRContract).runtimeCode =
        .ok nativeContract :=
  by
    rcases lowerRuntimeContractNative_ok with ⟨lowered, hLower⟩
    unfold nativeContract
    rw [hLower]

end Compiler.VaultMinimalNativeWitness
