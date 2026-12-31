import Lake
open Lake DSL

package «verity-core» where
  version := v!"1.0.0"

-- Mathlib- and `evmyul`-free consumer surface (`Verity.Core`, `Verity.EVM.*`,
-- `Verity.Stdlib.*`, `Verity.Macro`, `Compiler.CompilationModel`, and
-- `Compiler.SolidityImport.Import`). Every declared glob and its full
-- transitive import closure is dependency-free and validated by
-- `scripts/check_verity_core_package.py`.
@[default_target]
lean_lib «Verity» where
  srcDir := "../.."
  globs := #[
    .one `Verity.Core,
    .one `Verity.Core.AccountState,
    .one `Verity.Core.Address,
    .one `Verity.Core.ByteMemory,
    .one `Verity.Core.FiniteSet,
    .one `Verity.Core.Int256,
    .one `Verity.Core.Intrinsics,
    .one `Verity.Core.Invariant,
    .one `Verity.Core.NarrowTypes,
    .one `Verity.Core.Panic,
    .one `Verity.Core.Reentrancy,
    .one `Verity.Core.RevertPayload,
    .one `Verity.Core.Semantics,
    .one `Verity.Core.StorageAttr,
    .one `Verity.Core.Uint16,
    .one `Verity.Core.Uint256,
    .one `Verity.Core.Model.ByteExternalCall,
    .one `Verity.Core.Model.ByteMemoryRoundtrip,
    .one `Verity.Core.Model.CallProgramRollback,
    .one `Verity.Core.Model.CallbackBridge,
    .one `Verity.Core.Model.CodeData,
    .one `Verity.Core.Model.Constants,
    .one `Verity.Core.Model.Create2Opcode,
    .one `Verity.Core.Model.Create2ParentGas,
    .one `Verity.Core.Model.Denote,
    .one `Verity.Core.Model.DenoteBlockHash,
    .one `Verity.Core.Model.DenoteCreate2,
    .one `Verity.Core.Model.DenoteExternalCalls,
    .one `Verity.Core.Model.DenoteExternalCode,
    .one `Verity.Core.Model.DynamicAbi,
    .one `Verity.Core.Model.ECM,
    .one `Verity.Core.Model.Identifier,
    .one `Verity.Core.Model.InitCodeExecution,
    .one `Verity.Core.Model.NonReentrantGuard,
    .one `Verity.Core.Model.PhysicalMemory,
    .one `Verity.Core.Model.ProofStatus,
    .one `Verity.Core.Model.SummaryBridge,
    .one `Verity.Core.Model.Types,
    .submodules `Verity.Core.Model.Yul,
    .submodules `Verity.EVM,
    .submodules `Verity.Stdlib,
    .andSubmodules `Verity.Macro,
    .one `Verity.Specs.Common,
    .one `Verity.Specs.StatePreserving,
    .one `Verity.Specs.StatePreservingTactic,
    .one `Verity.Proofs.Stdlib.UnfoldSet
  ]

@[default_target]
lean_lib «Compiler» where
  srcDir := "../.."
  globs := #[
    .andSubmodules `Compiler.ABI,
    .one `Compiler.Codegen,
    .one `Compiler.CodegenCommon,
    .andSubmodules `Compiler.CompilationModel,
    .one `Compiler.Constants,
    .one `Compiler.ECM,
    .one `Compiler.Hex,
    .one `Compiler.IR,
    .one `Compiler.Json,
    .one `Compiler.Keccak.Circuit,
    .one `Compiler.Keccak.CircuitData,
    .one `Compiler.Keccak.Sponge,
    .andSubmodules `Compiler.Modules,
    .one `Compiler.ProofStatus,
    .one `Compiler.Selectors,
    .submodules `Compiler.Sha256,
    .one `Compiler.SolidityImport.AbiEncoding,
    .one `Compiler.SolidityImport.AbiLowering,
    .one `Compiler.SolidityImport.AbiMemoryDecode,
    .one `Compiler.SolidityImport.AbiRootLowering,
    .one `Compiler.SolidityImport.AbiSchema,
    .one `Compiler.SolidityImport.Access,
    .one `Compiler.SolidityImport.AstIndex,
    .one `Compiler.SolidityImport.Coverage,
    .one `Compiler.SolidityImport.ExprHelpers,
    .one `Compiler.SolidityImport.FoundryRemappings,
    .one `Compiler.SolidityImport.HostSha256,
    .one `Compiler.SolidityImport.Import,
    .one `Compiler.SolidityImport.InlineAssemblyShims,
    .one `Compiler.SolidityImport.Legacy,
    .one `Compiler.SolidityImport.LibraryCallGuard,
    .submodules `Compiler.SolidityImport.Lowering,
    .one `Compiler.SolidityImport.Profile,
    .one `Compiler.SolidityImport.Quote,
    .one `Compiler.SolidityImport.Report,
    .one `Compiler.SolidityImport.SolidityAbi,
    .one `Compiler.SolidityImport.SourceDigest,
    .one `Compiler.SolidityImport.StorageLayout,
    .one `Compiler.SolidityImport.TransportBarriers,
    .one `Compiler.SolidityImport.TypesAndRecords,
    .one `Compiler.SolidityImport.YulBufferMcopy,
    .one `Compiler.SolidityImport.YulByteStore,
    .andSubmodules `Compiler.Yul
  ]
  -- `Compiler/SolidityImport/Import.c` is ~64 MB; clang/gcc `-O3`/`-O1` exceeds 60m
  -- on that single TU, while `-O0` compiles in ~28s and still runs natively (#3042).
  moreLeancArgs := #["-O0"]
